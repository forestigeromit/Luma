#include "cas.h"
#include "formkey.h"

/* Forms are encoded by the ordinary parser syntax, with no side table. */
static bool alpha(char c) { return (c>='a'&&c<='z') || (c>='A'&&c<='Z'); }
static bool digit(char c) { return c>='0' && c<='9'; }
static int mate(const char *s,int p,int step) {
    int depth=step;
    for(p+=step;p>=0 && s[p];p+=step) {
        if(s[p]=='(' || s[p]=='[') depth++;
        if(s[p]==')' || s[p]==']') depth--;
        if(!depth) return p;
    }
    return -1;
}
static int name_start(const char *s,int open) {
    int i=open;
    while(i && alpha(s[i-1])) i--;
    return open-i>1?i:open; /* x(...) denotes implicit multiplication */
}
static bool group(const char *s,int i) {
    return i>=0 && s[i]=='(' && (!i || s[i-1]!='^') && name_start(s,i)==i;
}
#ifdef CAS_GIII
/* No mode bit: a following digit or group immediately turns the same
   byte back into an infix operator. An initial sign starts a number.
   Callers have already skipped nested fields and matched delimiters. */
int form_limit_side(const char *s,int start,int end) {
    while(end>start && (s[end-1]==' ' || s[end-1]=='\t')) end--;
    if(end<=start || (s[end-1]!='+' && s[end-1]!='-')) return -1;
    int sign=--end;
    while(end>start && (s[end-1]==' ' || s[end-1]=='\t')) end--;
    if(end<=start) return -1;
    char c=s[end-1];
    if(c=='.') return end>start+1 && digit(s[end-2])?sign:-1;
    return digit(c) || alpha(c) || c==')' || c==']' || c=='!'?sign:-1;
}
bool form_subscript(const char *s,int open) {
    if(open<=0 || s[open]!='[') return false;
    while(open && s[open-1]==' ') open--;
    if(!open) return false;
    char c=s[open-1];
    return alpha(c) || digit(c) || c=='.' || c==')' || c==']' || c=='!';
}
bool form_indexed(const char *s,int power,int *start,int *end) {
    if(power<2 || s[power-1]!=')' || strncmp(s+power,"^(1/(",5)) return false;
    int a=mate(s,power-1,-1);
    if(!group(s,a)) return false;
    int b=mate(s,power+4,1);
    if(b<0 || s[b]!=')' || s[b+1]!=')') return false;
    *start=a;
    *end=b+1;
    return true;
}
#endif
/* Return the numerator's '(' given the denominator's '('. */
static int fraction(const char *s,int i) {
    if(i<3 || s[i]!='(' || s[i-1]!='/' || s[i-2]!=')') return -1;
    int a=mate(s,i-2,-1);
    return group(s,a)?a:-1;
}
#ifdef CAS_GIII
bool form_fraction(const char *s,int slash) {
    /* A shared parenthesis in (a)/(b)/(c) or (a)/(b)^(1/(c))
       remains reachable from another form. Do not hide it. */
    int l=fraction(s,slash+1),a,b;
    if(l<0 || fraction(s,l)>=0) return false;
    int r=mate(s,slash+1,1);
    return r>=0 && !(s[r+1]=='/' && s[r+2]=='(') && !form_indexed(s,r+1,&a,&b);
}
#endif
static int atom_start(const char *s,int end) {
    int start=end, i=end;
    while(i) {
        while(i && s[i-1]=='!') i--;
        if(!i) break;
        char c=s[i-1];
        if(c==')' || c==']') {
            i=mate(s,i-1,-1);
            if(i<0) break;
#ifdef CAS_GIII
            /* Consume all postfix indices, then the original operand. */
            if(c==']' && form_subscript(s,i)) {
                while(i && s[i-1]==' ') i--;
                continue;
            }
#endif
            int a=fraction(s,i);
            if(a>=0) i=a;
            else if(s[i]=='(') i=name_start(s,i);
        } else if(alpha(c)) {
            while(i && alpha(s[i-1])) i--;
        } else if(digit(c) || c=='.') {
            while(i && (digit(s[i-1]) || s[i-1]=='.')) i--;
            int j=i;
            if(j && (s[j-1]=='+' || s[j-1]=='-')) j--;
            if(j>1 && (s[j-1]=='e' || s[j-1]=='E') && digit(s[j-2])) {
                i=j-1;
                while(i && (digit(s[i-1]) || s[i-1]=='.')) i--;
            }
        } else break;
        start=i;
        if(i && (s[i-1]=='-' || s[i-1]=='+')) i--;
        if(!i || s[i-1]!='^') break;
        i--;
    }
    return start;
}
#ifdef CAS_GIII
bool form_insert(char *s,int *pos,int kind) {
    return form_type(s,pos,kind,NULL);
}
bool form_revert(char *s,int *pos,FormUndo *undo) {
    if(!undo || !undo->after) return false;
    int a=undo->first,b=undo->end,r=undo->after;
    undo->after=0;
    if(a>=0) memmove(s+a,s+a+1,b-a);
    memmove(s+b,s+r,strlen(s+r)+1);
    *pos=b;
    return true;
}
/* The evaluator frees the result tree before returning. Use the exact
   literal when it round-trips. A long factorial would be parsed as a
   double, and a printed approximate result has lost low digits. In
   those cases and for symbolic expressions keep the complete source. */
static bool exact_number(const char *s) {
    if(*s=='-') s++;
    const char *p=s;
    while(digit(*s)) s++;
    if(s==p || s-p>18) return false;
    if(*s=='/') {
        p=++s;
        while(digit(*s)) s++;
        if(s==p || s-p>10) return false;
    }
    return !*s;
}
bool form_chain(char *s,int *pos,const char *exact,const char *token,int kind,FormUndo *undo) {
    /* A successful assignment leaves a live reference even if its
       value is a large matrix. Never repeat a:=a+1 on continuation. */
    const char *value=s;
    int n=strlen(s);
    bool wrap=true;
    if(!strcmp(s,"clear()") || !n) return false;
    if(!strncmp(s+1,":=",2)) { n=1; wrap=false; }
    else if(exact && exact_number(exact)) {
        value=exact;
        n=strlen(value);
        wrap=*value=='-' || strchr(value,'/');
    }
    if(!token) {
        if(kind==FORM_FRAC) { wrap=true; token="/()"; }
        else if(kind==FORM_POWER) token="^()";
        else if(kind==FORM_SQUARE) token="^(2)";
        else if(kind==FORM_FACTORIAL) token="!";
        else return false;
    }
    int end=n+2*wrap,after=end+strlen(token);
    if(after>=CAS_INPUT) return false;
    memmove(s+wrap,value,n);
    if(wrap) { s[0]='('; s[n+1]=')'; }
    strcpy(s+end,token);
    *pos=after-(kind==FORM_FRAC || kind==FORM_POWER);
    *undo=(FormUndo){wrap?0:-1,n,after};
    return true;
}
bool form_type(char *s,int *pos,int kind,FormUndo *undo) {
    if(undo) undo->after=0;
#else
bool form_insert(char *s,int *pos,int kind) {
#endif
    int p=*pos,len=(int)strlen(s),start=p;
    if(p<0 || p>len) return false;
#ifdef CAS_GIII
    if(kind==FORM_NROOT) {
        /* Prefix entry starts in the small index. A preceding atom is
           already the index, so continue directly in the radicand. */
        if(len+9>=CAS_INPUT) return false;
        start=atom_start(s,p);
        memmove(s+p+9,s+p,len-p+1);
        memmove(s+start+7,s+start,p-start);
        memcpy(s+start,"()^(1/(",7);
        memcpy(s+p+7,"))",2);
        *pos=start+(p==start?7:1);
        return true;
    }
#endif
    const char *tail;
    if(kind==FORM_FRAC) {
        start=atom_start(s,p);
        tail=start==p?"()/()":")/()";
    } else if(kind==FORM_POWER || kind==FORM_SQUARE || kind==FORM_FACTORIAL) {
        /* An exited power, indexed radical or stacked fraction is one
           displayed operand. Keep the parser's ordinary right association
           when typing INSIDE the superscript, or in a raw power chain. */
        int open=p && s[p-1]==')'?mate(s,p-1,-1):-1;
        int a=fraction(s,open);
        if(a>=0) start=a;
#ifdef CAS_GIII
        else if(open>0 && s[open-1]=='^') {
            /* A group right after '/' can be the base of a power
               in the denominator. Never capture its numerator. */
            int base=open>1 && s[open-2]==')'?mate(s,open-2,-1):-1;
            if(!group(s,base)) base=atom_start(s,open-1);
            if(base<open-1) start=base;
        }
#endif
        if(kind==FORM_SQUARE) tail=start==p?"^(2)":")^(2)";
        else if(kind==FORM_FACTORIAL) tail=start==p?"!":")!";
        else tail=start==p?"^()":")^()";
    } else if(kind==FORM_ROOT) tail="sqrt()";
    else return false;
    int wrap=start<p, n=(int)strlen(tail)+wrap;
    if(len+n>=CAS_INPUT) return false;
    memmove(s+p+n,s+p,len-p+1);
    if(wrap) {
        memmove(s+start+1,s+start,p-start);
        s[start]='(';
    }
    memcpy(s+p+wrap,tail,n-wrap);
    if(kind==FORM_SQUARE || kind==FORM_FACTORIAL) *pos=p+n;
    else *pos=p+(kind==FORM_FRAC && !wrap?1:n-1);
#ifdef CAS_GIII
    if(undo && wrap && kind!=FORM_FRAC) *undo=(FormUndo){start,p,p+n};
#endif
    return true;
}

/* Scan innermost first so arrows also work in a nested numerator.
   Positions are indices of the opening and closing delimiters. */
typedef struct { int start,open,den,close,index; } Form;
static bool form_at(const char *s,int i,Form *f) {
    if(s[i]!='(') return false;
    f->open=i;
    f->den=0;
    f->index=0;
    if(i && s[i-1]=='^') {
#ifdef CAS_GIII
        if(form_indexed(s,i-1,&f->start,&f->close)) return false;
#endif
        f->start=i-1;
    } else if(i>=4 && !memcmp(s+i-4,"sqrt",4)) f->start=i-4;
    else {
        if(!group(s,i)) return false;
        int end=mate(s,i,1);
#ifdef CAS_GIII
        if(end>=0 && form_indexed(s,end+1,&f->start,&f->close) && f->start==i) {
            f->index=end+6; /* skip the radicand's ')' and "^(1/(" */
            return true;
        }
#endif
        if(end<0 || s[end+1]!='/' || s[end+2]!='(') return false;
        f->start=i;
        f->den=end+2;
    }
    f->close=mate(s,f->den?f->den:i,1);
    return f->close>=0;
}
#ifdef CAS_GIII
/* Keep the exact parser names in the buffer while printing the
   unabbreviated labels. The editor moves over the name in one step. */
const char *form_plot_name(const char *s,int length) {
    static const struct { const char *name,*label; } graphs[]={
        {"draw","Draw"},{"plot","Plot"},{"polar","Polar"},{"implicit","Cartesian implicit"},{"ipolar","Polar implicit"},
        {"param","Parametric"},{"sphere","Spherical"},
        {"cyl","Cylindrical"},{"surf","Surface"},{"curve","Curve"}
    };
    if(length<3 || length>8) return NULL;
    for(unsigned i=0;i<sizeof graphs/sizeof *graphs;i++) {
        const char *name=graphs[i].name;
        if((*s|32)==*name && !strncmp(s+1,name+1,length-1) && !name[length])
            return graphs[i].label;
    }
    return NULL;
}

/* Same command syntax as the parser; empty slots remain editable. */
const char *call_form(const char *sample) {
    static const char *const forms[]={
        "diff(,)","prod(,,,)","limit(,,)","sum(,,,)","residue(,,)","taylor(,,,)",
        "laurent(,,,)","seriescoef(,,,)","fourier(,,,)","ft(,,)","laplace(,,)",
        "ift(,,)","ilaplace(,,)","idft()","ifourier(,,)",
        "risch(,)","piece(,,)","gcd(,)","lcm(,)","mod(,)","rem(,)","log(,)",
        "max(,)","min(,)","psi(,)","charpoly(,)","eigvecs(,)","pgcd(,,)","roots(,)","realroots(,)","param(,)","surf(,,)","curve(,,)",
        "simplify()","conj()","re()","im()","at(,,)","dft([,])","draw()","plot()","implicit()","ipolar()","polar()","sphere()","cyl()"
    };
    const char *p=strchr(sample,'(');
    if(!p) return NULL;
    size_t n=p-sample+1;
    /* Count this call's arguments only. A nested comma or a later
       expression cannot turn an indefinite integral into a definite one. */
    int k=p-sample,d=0,arity=1;
    for(int j=k+1;sample[j];j++) {
        char c=sample[j];
        if(c=='(' || c=='[') d++;
        if(c==')' || c==']') { if(!d) break; d--; }
        if(!d && c==',') arity++;
    }
    if(!strncmp(sample,"dat(",4)) return arity==4?"dat(,,,)":"dat(,,)";
    if(!strncmp(sample,"diff(",5) && arity==3) return "diff(,,)";
    if(!strncmp(sample,"int(",4)) return arity==4?"int(,,,)":"int(,)";
    if(!strncmp(sample,"delta(",6) && arity==2) return "delta(,)";
    if(!strncmp(sample,"csolve(",7)) return p[1]=='['?"csolve([,],[,])":"csolve(,)";
    if(!strncmp(sample,"solve(",6)) return p[1]=='['?"solve([,],[,])":"solve(,)";
    if(!strncmp(sample,"jordan(",7) && arity==2) return "jordanpj()";
    for(unsigned i=0;i<sizeof forms/sizeof *forms;i++)
        if(!strncmp(sample,forms[i],n)) return forms[i];
    return NULL;
}

/* Retain only four function arguments and a single matrix column.
   Even a very wide row needs no per-column stack or heap storage. */
static int fields(const char *s,int i,int cursor,int *column,int *end,int *b) {
    int n=0;
    char close=s[i]=='['?']':')';
    while(s[++i]) {
        if(s[i]=='[' || s[i]=='(') {
            i=mate(s,i,1);
            if(i<0) return 0;
        } else if(s[i]==',' || s[i]==')' || s[i]==']') {
            n++;
            if(n<=4) b[n]=i;
            if(!*column && i>=cursor) *column=n;
            if(n==*column) *end=i;
            b[0]=i;
            if(s[i]!=',') return s[i]==close?n:0;
        }
    }
    return 0;
}
/* A rectangular literal has no caret between adjacent brackets. */
static int grid_bounds(const char *s,int start) {
    if(start<0 || s[start]!='[' || s[start+1]!='[' || form_subscript(s,start)) return -1;
    int cols=0;
    for(int i=start+1;s[i]=='['; ) {
        int k=0,end=0,b[5];
        if(s[i+1]=='[') return -1;
        int n=fields(s,i,i+1,&k,&end,b);
        if(!n || s[b[0]]!=']' || (cols && n!=cols)) return -1;
        cols=n;
        if(s[b[0]+1]==']') return b[0]+2;
        if(s[b[0]+1]!=',') return -1;
        i=b[0]+2;
    }
    return -1;
}
static int grid_start(const char *s,int p) {
    if(p<2 || s[p-2]!=']' || s[p-1]!=']') return -1;
    int i=mate(s,p-1,-1);
    return grid_bounds(s,i)==p?i:-1;
}
/* DEL in the first empty slot removes a blank template. Once edited,
   matrix brackets and separators are navigated without erasing them. */
static bool undo_template(char *s,int *pos) {
    int p=*pos;
    int i=s[p-1]=='['?p-2:grid_start(s,p);
    int end=grid_bounds(s,i);
    if(end>0) {
        for(int j=i;j<end;j++) if(!strchr("[],",s[j])) {
            *pos=p-2;
            return true;
        }
        *pos=i;
        memmove(s+i,s+end,strlen(s+end)+1);
        return true;
    }
    int open=s[p-1]==')'?mate(s,p-1,-1):p-1-(s[p-1]=='[');
    if(open<0 || s[open]!='(') return false;
    int start=name_start(s,open);
    if(start==open) return false;
    const char *form=call_form(s+start);
    if(!form || strncmp(s+start,form,strlen(form))) return false;
    *pos=start;
    memmove(s+start,s+start+strlen(form),strlen(s+start+strlen(form))+1);
    return true;
}

/* With cut!=NULL this is backspace. A template with its original
   placeholders can be removed. Never erase a structural separator. */
static bool field_move(const char *s,int i,int *pos,int dir,int *cut) {
    int p=*pos;
    if((i>=p && (dir!=FORM_RIGHT || i>p+8)) || (s[i]!='[' && s[i]!='(')) return false;
    bool row=s[i]=='[';
    if(row && form_subscript(s,i)) {
        if(!cut && dir!=FORM_UP) return false;
        int stop=mate(s,i,1);
        if(stop<0 || s[stop]!=']') return false;
        if(cut && (p==stop+1 || p==i+1)) {
            if(stop==i+1) { *pos=i; *cut=stop+1; }
            else *pos=p-1;
            return true;
        }
        if(!cut && p>i && p<=stop) { *pos=i; return true; }
        return false;
    }
    if(row && cut && i<p && s[i+1]!='[' && strchr("[,]",s[p-1])) {
        /* The DFT and solve templates have one or two flat lists.
           Preserve their delimiters without giving them matrix arrows. */
        int first=i;
        if(i>=2 && s[i-1]==',' && s[i-2]==']') first=mate(s,i-2,-1);
        if((first>=4 && !memcmp(s+first-4,"dft(",4)) ||
           (first>=6 && !memcmp(s+first-6,"solve(",6))) {
            int stop=mate(s,i,1);
            if(stop>=0 && (p==i+1 || p==stop+1 || (p<=stop && s[p-1]==','))) {
                *pos=p-1; return true;
            }
        }
    }
    if(row && (i>=p || s[i+1]=='[' || !i ||
       (s[i-1]!='[' && (i<2 || s[i-2]!=']' || s[i-1]!=',')))) return false;
    int a=row?i:name_start(s,i);
    bool integral=(i-a==3 && !memcmp(s+a,"int",3)) || (i-a==5 && !memcmp(s+a,"risch",5));
    bool bounds=integral || (i-a==3 && !memcmp(s+a,"sum",3)) ||
                (i-a==4 && !memcmp(s+a,"prod",4));
    int start=a+(s[a]=='i');
    bool transform=(i-start==2 && !memcmp(s+start,"ft",2)) ||
                   (i-start==7 && !memcmp(s+start,"laplace",7));
    bool derivative=i-a==4 && !memcmp(s+a,"diff",4);
    bool single=i-a==3 && (!memcmp(s+a,"abs",3) || !memcmp(s+a,"exp",3) ||
                           !memcmp(s+a,"det",3) || !memcmp(s+a,"inv",3));
    bool impulse=i-a==5 && !memcmp(s+a,"delta",5);
    bool cases=i-a==5 && !memcmp(s+a,"piece",5);
    bool limit=i-a==5 && !memcmp(s+a,"limit",5);
    bool point_diff=i-a==3 && !memcmp(s+a,"dat",3);
    bool point=point_diff || (i-a==2 && !memcmp(s+a,"at",2)) || (i-a==7 && !memcmp(s+a,"residue",7));
    bool base=i-a==3 && !memcmp(s+a,"log",3);
    bool ordinary=!point && !transform && !row && !bounds && !cases &&
                  !limit && !derivative && !single && !base && !impulse;
    if(ordinary && ((!cut && !form_plot_name(s+a,i-a)) || a==i ||
                    (i-a==4 && !memcmp(s+a,"sqrt",4)))) return false;
    if(i>=p && a!=p) return false;
    int b[5]={0},k=0,end=0;
    int n=fields(s,i,p,&k,&end,b);
    if(!n) return false;
    if(!row) {
        if(base && n!=2) {
            if(!cut) return false;
            ordinary=true;
        }
        bool extra=((derivative || integral) && n==3) || ((limit || point_diff) && n==4);
        if(!ordinary && !extra && !((single || impulse) && n==1)
           && !((derivative || integral || base || impulse) && n==2)
           && !((cases || limit || transform || point) && n==3) && !(bounds && n==4)) return false;
        /* DEL just after an empty optional comma restores the
           original two- or three-slot template. */
        if(cut && extra && p==b[n] && s[p-1]==',') {
            *pos=p-1; *cut=p; return true;
        }
        if(cut && !ordinary && !base && (p==i+1 || p==b[0]+1)) {
            if(b[0]==i+n) {
                *pos=a; *cut=b[0]+1; return true;
            }
        }
        if(dir==FORM_RIGHT && p==a) { *pos=i+1; return true; }
        if(dir==FORM_LEFT && p==i+1) { *pos=a; return true; }
        if(!cut && dir==FORM_RIGHT && p==b[0]) { *pos=p+1; return true; }
        if(!cut && dir==FORM_LEFT && p==b[0]+1) { *pos=p-1; return true; }
        if(cut) {
            if(p==b[0]+1) { *pos=p-1; return true; }
            for(int t=1;t<=n && t<=4;t++) if(p==b[t]+1) { *pos=p-1; return true; }
            return false;
        }
    }
    if(!k) return false;
    if(row) {
        int first=i;
        while(first>=2 && s[first-1]==',' && s[first-2]==']')
            first=mate(s,first-2,-1);
        if(first<1 || s[first]!='[' || s[first-1]!='[') return false;
        /* In a ragged or unfinished list the delimiters are visible.
           Keep every such position reachable and removable. */
        if(grid_bounds(s,first-1)<0) return false;
        if(cut && k>1 && s[p-1]==',') { *pos=p-1; return true; }
        if(dir==FORM_UP || dir==FORM_DOWN) {
            int next;
            if(dir==FORM_UP) {
                if(i<2 || memcmp(s+i-2,"],[",3)) return false;
                next=mate(s,i-2,-1);
            } else {
                if(strncmp(s+b[0],"],[",3)) return false;
                next=b[0]+2;
            }
            if(next<0 || fields(s,next,0,&k,&end,b)!=n) return false;
            *pos=end;
        } else if(dir==FORM_LEFT && k==1 && p==i+1) *pos=i-(s[i-1]==','?2:1);
        else if(dir==FORM_RIGHT && p==b[0] && s[p+1]==']') *pos=p+2;
        else if(dir==FORM_RIGHT && p==b[0] && !strncmp(s+p,"],[",3)) *pos=p+3;
        else return false;
    } else if(point_diff) {
        if(dir==FORM_UP && n==4 && (k==1 || k==2)) *pos=b[4];
        else if(dir==FORM_UP && k>1) *pos=b[1];
        else if(dir==FORM_DOWN && k==4) *pos=b[1];
        else if(dir==FORM_DOWN && k==1) *pos=b[2];
        else if(dir==FORM_DOWN && k==2) *pos=b[3];
        else return false;
    } else if(point && n==3) {
        if(dir==FORM_DOWN && k==1) *pos=b[3];
        else if(dir==FORM_UP && k>=2) *pos=b[1];
        else return false;
    } else if(transform && n==3) {
        if(dir==FORM_DOWN && k==1) *pos=b[2];
        else if(dir==FORM_UP && k>=2) *pos=b[1];
        else return false;
    } else if(base) {
        if(dir==FORM_DOWN && k==1) *pos=b[2];
        else if(dir==FORM_UP && k==2) *pos=b[1];
        else return false;
    } else if(derivative && n==2 && digit(s[b[1]+1])) {
        if(dir==FORM_UP && k==1) *pos=b[2];
        else if(dir==FORM_DOWN && k==2) *pos=b[1];
        else return false;
    } else if(derivative && n==2) {
        if(dir==FORM_DOWN && k==1) *pos=b[2];
        else if(dir==FORM_UP && k==2) *pos=b[1];
        else return false;
    } else if(derivative && n==3) {
        if(dir==FORM_DOWN && k==1) *pos=b[2];
        else if(dir==FORM_UP && k!=3) *pos=b[3];
        else if(dir==FORM_DOWN && k==3) *pos=b[1];
        else return false;
    } else if(integral && n==3) {
        if(dir==FORM_DOWN && k!=3) *pos=b[3];
        else if(dir==FORM_UP && k==3) *pos=b[1];
        else return false;
    } else if((bounds && n==4) || limit) {
        if(dir==FORM_DOWN && limit && n==3 && k==3) {
            int side=form_limit_side(s,b[2]+1,b[3]);
            if(side<0 || p<=side) return false;
            *pos=side;
        } else if(dir==FORM_DOWN && k!=3) *pos=b[3];
        else if(dir==FORM_UP && bounds && k!=4) *pos=b[4];
        else if(dir==FORM_UP && limit && k>=3) *pos=b[1];
        else return false;
    } else if(cases && n==3) {
        /* A whole nested fallback shares the displayed columns.
           Move by one row and stay in the same column while possible. */
        bool down=dir==FORM_DOWN && k!=3;
        if(!down && !(dir==FORM_UP && k==3)) return false;
        *pos=down?b[3]:b[2];
        int start=b[2]+1;
        if(!strncmp(s+start,"piece(",6)) {
            int child[5],col=0;
            if(fields(s,start+5,p,&col,&end,child)==3 && child[0]+1==b[3]) {
                if(down) *pos=child[k];
                else if(p>=start+6 && col==1) *pos=b[1];
            }
        }
    } else return false;
    return true;
}
#endif
bool form_move(const char *s,int *pos,int dir) {
    int p=*pos;
#ifdef CAS_GIII
    if(dir==FORM_DOWN && form_subscript(s,p)) {
        int end=mate(s,p,1);
        if(end>p && s[end]==']') { *pos=end; return true; }
    }
    /* Walk argument separators once, in source order. A bound is a
       regular argument here; only UP/DOWN use the displayed geometry.
       The enclosing operation must never intercept a nested comma. */
    if(dir==FORM_RIGHT && s[p]==',') { *pos=p+1; return true; }
    if(dir==FORM_LEFT && p && s[p-1]==',') { *pos=p-1; return true; }
    if(dir==FORM_RIGHT && !strncmp(s+p,":=",2)) {
        *pos=p+2; return true;
    }
    if(dir==FORM_LEFT && p>=2 && !memcmp(s+p-2,":=",2)) {
        *pos=p-2; return true;
    }
    if(dir==FORM_RIGHT && !strncmp(s+p,"pi",2) && (!p || !alpha(s[p-1])) && !alpha(s[p+2])) {
        *pos=p+2; return true;
    }
    if(dir==FORM_LEFT && p>=2 && !memcmp(s+p-2,"pi",2) && (p==2 || !alpha(s[p-3])) && !alpha(s[p])) {
        *pos=p-2; return true;
    }
    if(dir==FORM_RIGHT && s[p]=='[' && grid_bounds(s,p)>0) { *pos=p+2; return true; }
    if(dir==FORM_LEFT && grid_start(s,p)>=0) { *pos=p-2; return true; }
#endif
    /* Nothing to the right can contain the cursor. Only right-arrow
       entry may look ahead, up to the opening delimiter of laplace(...).
       Do not rescan a long sum on every digit or operator. */
    if(dir==FORM_LEFT && (!p || !strchr("([)]",s[p-1]))) return false;
    int first=p-1;
    if(dir==FORM_RIGHT) {
        if(!s[p] || (!alpha(s[p]) && !strchr("()^,]",s[p]))) return false;
        while(first<p+8 && s[first+1]) first++;
    }
    Form f;
    for(int i=first;i>=0;i--) {
#ifdef CAS_GIII
        if(field_move(s,i,pos,dir,NULL)) return true;
#endif
        if(!form_at(s,i,&f)) continue;
#ifdef CAS_GIII
        /* Shared parentheses in a/b/c or a/b^(1/c) are visible. Never
           skip the opening of a second fraction or an indexed root. */
        if(f.den && ((dir==FORM_RIGHT && p==f.den-2) ||
                     (dir==FORM_LEFT && p==f.den+1)) &&
           !form_fraction(s,f.den-1)) continue;
        if(f.index) {
            /* Screen order is index then radicand, unlike source order. */
            int top=f.close-1,body=f.index-6;
            if(dir==FORM_RIGHT && p==i) *pos=f.index;
            else if(dir==FORM_RIGHT && p==top) *pos=i+1;
            else if(dir==FORM_RIGHT && p==body) *pos=f.close+1;
            else if(dir==FORM_LEFT && p==f.close+1) *pos=body;
            else if(dir==FORM_LEFT && p==i+1) *pos=top;
            else if(dir==FORM_LEFT && p==f.index) *pos=i;
            else if(dir==FORM_UP && p>i && p<=body) *pos=top;
            else if(dir==FORM_DOWN && p>=f.index && p<=top) *pos=body;
            else continue;
            return true;
        }
#endif
        if(dir==FORM_RIGHT && p==f.start) *pos=f.open+1;
        else if(dir==FORM_RIGHT && p==f.close) *pos=p+1;
        else if(dir==FORM_LEFT && p==f.open+1) *pos=f.start;
        else if(dir==FORM_LEFT && p==f.close+1) *pos=p-1;
        else if(!f.den) continue;
        else if(dir==FORM_RIGHT && p==f.den-2) *pos=p+3;
        else if(dir==FORM_LEFT && p==f.den+1) *pos=p-3;
        else if(dir==FORM_DOWN && p>f.open && p<=f.den-2) *pos=f.close;
        else if(dir==FORM_UP && p>f.den && p<=f.close) *pos=f.den-2;
        else continue;
        return true;
    }
    return false;
}
bool form_delete(char *s,int *pos) {
#ifdef CAS_GIII
    if(*pos>=2 && !memcmp(s+*pos-2,"pi",2) && (*pos==2 || !alpha(s[*pos-3])) && !alpha(s[*pos])) {
        memmove(s+*pos-2,s+*pos,strlen(s+*pos)+1); *pos-=2; return true;
    }
    if(*pos>=3 && !memcmp(s+*pos-3,"Ans",3)) {
        memmove(s+*pos-3,s+*pos,strlen(s+*pos)+1); *pos-=3; return true;
    }
#endif
    int p=*pos;
#ifdef CAS_GIII
    if(p && (s[p-1]=='[' || s[p-1]==']' || s[p-1]=='(' || s[p-1]==')') &&
       undo_template(s,pos)) return true;
    if(!p || !strchr("([,)]",s[p-1])) return false;
#else
    if(!p || !strchr("(,)]",s[p-1])) return false;
#endif
    if(s[p-1]=='(' && s[p]==')' && name_start(s,p-1)<p-1) {
        *pos=name_start(s,p-1);
        memmove(s+*pos,s+p+1,strlen(s+p+1)+1);
        return true;
    }
    Form f;
    for(int i=p-1;i>=0;i--) {
#ifdef CAS_GIII
        int cut=0;
        if(field_move(s,i,pos,FORM_LEFT,&cut)) {
            if(cut) memmove(s+*pos,s+cut,strlen(s+cut)+1);
            return true;
        }
#endif
        if(!form_at(s,i,&f)) continue;
        bool after=p==f.close+1;
        if(!after && p!=i+1 && (!f.den || p!=f.den+1) && (!f.index || p!=f.index)) continue;
        int a=i+1,b=f.close;
#ifdef CAS_GIII
        if(f.index) {
            if(f.index==b-1) b=f.index-6;
            else if(a==f.index-6) { a=f.index; b--; }
            else return form_move(s,pos,FORM_LEFT);
        } else
#endif
        if(f.den && f.den+1==b) b=f.den-2;
        else if(f.den && a==f.den-2) a=f.den+1;
        else if(a!=b) return form_move(s,pos,FORM_LEFT);
        /* Undo a wrapper without deleting the surviving operand. */
        memmove(s+f.start,s+a,b-a);
        *pos=f.start+b-a;
        memmove(s+*pos,s+f.close+1,strlen(s+f.close+1)+1);
        return true;
    }
    return false;
}
