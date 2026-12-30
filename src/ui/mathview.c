/* Screen-only layout. Never evaluate the input to display it: 1+1 must
   remain 1+1, and an empty slot or an unfinished sum is valid while editing. */
#include "mathview.h"
#ifdef CAS_GIII
#include "formkey.h"
#include "plotitems.h"
#endif
#include <gint/display.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

enum { TEXT=1, GROUP, BARS, ROOT, EXP, ROW, FRAC, SUP, DIFF, INTG, SUM, LIM,
       POINT_DIFF, STACK, MATRIX, HOLE, CASES, GRID, DIGITS, LOGBASE, FLOW, IMPULSE, TRANSFORM, INVERSE, EVALUATE, RESIDUE, SUBSCRIPT, LIMIT_SIDE };
#ifdef CAS_GIII
typedef uint16_t Id;
enum { VIEW_HEIGHT=64 };
#else
typedef uint8_t Id;
enum { VIEW_HEIGHT=53 };
#endif
typedef struct {
#ifdef CAS_GIII
    int l,r,w,up,down;
    uint8_t kind,small;
#else
    uint16_t l,r,w;
    uint8_t up,down,kind,small;
#endif
    Id a,b;
} Box;
#ifdef CAS_GIII
typedef struct { int l,r,to; } Jump;
#endif
typedef struct {
#ifdef CAS_GIII
    Jump jump[2];
#endif
    const char *s;
    Box *boxes;
    int count,cap;
    int pos,cx,cy,ch;
    bool ink,overflow,hole;
} Layout;
static Layout g;

static int max(int a,int b) { return a>b?a:b; }
static int min(int a,int b) { return a<b?a:b; }
static int height(Box *b) { return b->up+1+b->down; }
static Box *box(Id i) { return g.boxes+i; }

static void bits(int x,int y,const uint8_t *data,int rows) {
    if(!g.ink || x>127 || x< -7) return;
    for(int j=0;j<rows;j++) for(int i=0;i<7;i++)
        if(data[j]&(64>>i)) dpixel(x+i,y+j,C_BLACK);
}
static void line(int a,int b,int c,int d) {
    if(g.ink) dline(a,b,c,d,C_BLACK);
}
static void label(int x,int y,const char *s,int size) {
    if(g.ink && x<128 && x+6*size>0)
        dtext_opt(x,y-3,C_BLACK,C_NONE,DTEXT_LEFT,DTEXT_TOP,s,size);
}
static void caret(int at,int x,int y,int half) {
    if(!g.ink && !g.hole && at==g.pos) { g.cx=x; g.cy=y; g.ch=half; }
}
static bool number(char c) { return c>='0' && c<='9'; }
static bool letter(char c) { return (c>='a' && c<='z') || (c>='A' && c<='Z'); }
static bool exponent_marker(int i,int end) {
    const char *s=g.s;
    if(!i || (s[i]!='e' && s[i]!='E') || !number(s[i-1])) return false;
    int j=i+1;
    if(j<end && (s[j]=='+' || s[j]=='-')) j++;
    return j<end && number(s[j]);
}
#include "symbols.h"
#ifdef CAS_GIII
/* The key determines the glyph. ALPHA emits E/I for ordinary
   variables. Only a literal exponent, function name or reserved
   word can consume a lower-case constant as part of its spelling.
   A neighbouring variable or constant never restyles it. */
static bool special_atom(int i,int end) {
    const char *p=g.s+i;
    if(*p=='E' || *p=='I') return !exponent_marker(i,end);
    if((*p!='e' && *p!='i') || exponent_marker(i,end)) return false;
    if(*p=='i' && end-i>=3 && !memcmp(p,"inf",3)) return false;
    if((!i || !letter(p[-1])) && !letter(p[1])) return true;
    int l=i,r=i+1;
    while(l && i-l<13 && letter(g.s[l-1])) l--;
    while(r<end && r-i<14 && letter(g.s[r])) r++;
    if(g.s[r]=='(') return false;
    const char *s=g.s+l;
    return !((r-l==6 && (!memcmp(s,"nodiag",6) || !memcmp(s,"noreal",6))) ||
             (r-l==8 && !memcmp(s,"diverges",8)) ||
             (r-l==10 && !memcmp(s,"nosolution",10)));
}
static void compact_letter(char c,int x,int y) {
    static const uint8_t imaginary[]={16,0,112,16,32,72,48};
    static const uint8_t small_euler[]={24,36,68,120,64,68,56};
    if(c=='i') bits(x,y-3,imaginary,7);
    else if(c=='e') bits(x,y-3,small_euler,7);
    else {
        if(c=='I' || c=='E') c+='a'-'A';
        /* gint peeks at the next byte even for a one-letter label. */
        char text[2]={c,0};
        label(x,y,text,1);
    }
}

/* The same boxed coordinates appear in definition panels, the live
   expression and recalled graph commands. */
void entry_axis(int x,int y,char c)
{
    static const char axes[]="XYQPRUVT";
    static const uint8_t glyph[][5]={
        {19,10,4,10,25},{9,9,7,1,14},{14,17,31,17,14},{4,14,21,14,4},
        {0,11,12,8,8},{0,17,17,19,13},{0,17,17,10,4},{8,30,8,9,6}};
    const char *axis=strchr(axes,c);
    if(x>127 || x<-9 || !axis || !c) return;
    dline(x+1,y-4,x+7,y-4,C_BLACK); dline(x+1,y+4,x+7,y+4,C_BLACK);
    dline(x,y-3,x,y+3,C_BLACK); dline(x+8,y-3,x+8,y+3,C_BLACK);
    for(int j=0;j<5;j++) for(int i=0;i<5;i++)
        if(glyph[axis-axes][j]&(16>>i)) dpixel(x+2+i,y+j-2,C_BLACK);
}
#endif

static int text_run(int l,int r,bool small,int x,int y,bool paint) {
    int start=x;
#ifdef CAS_GIII
    if(r-l>=3) {
        const char *name=g.s[r]=='('?form_plot_name(g.s+l,r-l):NULL;
        if(name) {
            int n=strlen(name),w=9+6*n;
            if(paint) {
                const Item *it=plot_item(g.s+l,r-l);
                if(it) bits(x,y-3,it->icon,7);
                label(x+9,y,name,n);
                for(int i=l;i<=r;i++) caret(i,x+w*(i-l)/(r-l),y,4);
            }
            return w;
        }
        const uint8_t *glyph=math_glyph(g.s+l,r-l);
        if(glyph) {
            if(paint) {
                bits(x,y-3,glyph,7);
                for(int i=l;i<=r;i++) caret(i,x+8*(i-l)/(r-l),y,4);
            }
            return 8;
        }
    }
#endif
    for(int i=l;i<r;i++) {
        const char *p=g.s+i;
        char c=*p;
        if(paint) caret(i,x,y,small?4:5);
#ifdef CAS_GIII
        if(strchr("XYQPRUVT",c) && (c!='P' || !letter(p[1]) || p[1]<'a')) {
            if(paint && g.ink) entry_axis(x,y,c);
            x+=10;
        } else if(special_atom(i,r)) {
            if(paint) {
                if(c=='e') bits(x,y-3,euler,7);
                else compact_letter(c,x,y);
            }
            x+=c=='e'?8:6;
        } else if(i+1<r && p[1]=='=' && (c=='<' || c=='>' || c=='!')) {
            if(paint) {
                caret(i+1,x+4,y,4);
                if(c=='!') {
                    line(x+1,y-1,x+7,y-1); line(x+1,y+1,x+7,y+1);
                    line(x+2,y+3,x+6,y-3);
                } else {
                    int a=x+(c=='<'?1:7),b=x+(c=='<'?7:1);
                    line(a,y-1,b,y-3); line(a,y-1,b,y+1);
                    line(x+1,y+3,x+7,y+3);
                }
            }
            i++; x+=9;
        } else
#endif
        if(c=='p' && i+2<=r && p[1]=='i' && (i+2==r || !letter(p[2])
#ifdef CAS_GIII
           || (g.s[r]!='(' && strncmp(p,"piece",5))
#endif
           )) {
            if(paint) { bits(x,y-3,pi_symbol,7); caret(i+1,x+4,y,4); }
            i++; x+=8;
        } else if(c=='i' && i+3<=r && !memcmp(p,"inf",3)) {
            static const uint8_t inf[]={54,73,73,73,54};
            if(paint) {
                bits(x,y-2,inf,5);
                caret(i+1,x+3,y,4); caret(i+2,x+5,y,4);
            }
            i+=2; x+=8;
        } else if(c=='d' && i+5<=r && !memcmp(p,"delta",5)) {
            if(paint) {
                bits(x,y-3,delta_symbol,7);
                for(int j=1;j<5;j++) caret(i+j,x+j+1,y,4);
            }
            i+=4; x+=8;
        } else if(c=='*' || c=='+' || c=='-' || c=='=') {
            int a=(c=='=' && !small)?3:2, mid=x+a+1;
            if(paint) {
                if(c=='*') {
                    line(mid-2,y-2,mid+2,y+2); line(mid-2,y+2,mid+2,y-2);
                } else if(c=='=') {
                    line(mid-a,y-1,mid+a,y-1); line(mid-a,y+1,mid+a,y+1);
                } else {
                    line(mid-a,y,mid+a,y);
                    if(c=='+') line(mid,y-a,mid,y+a);
                }
            }
            x+=2*a+4;
        } else {
            if(paint) label(x,y,p,1);
            x+=6;
        }
    }
    if(paint) caret(r,x,y,small?4:5);
    return x-start;
}
static Id make(int k,int l,int r,int size,Id a,Id b,int w,int up,int down) {
    int maxheight=sizeof(box(0)->up)==1?200:INT32_MAX;
    if(g.count>=g.cap || up>maxheight || down>maxheight) { g.overflow=true; return 0; }
    Id id=++g.count;
    *box(id)=(Box){l,r,w,up,down,k,size,a,b};
    return id;
}
static Id leaf(int l,int r,int small) {
    int h=small?3:4;
#ifdef CAS_GIII
    /* Local coordinates keep their nine scanlines even inside a
       fraction, matrix or script. Leave one clear row at each rule. */
    if(small) for(int i=l;i<r;i++)
        if(strchr("XYQPRUVT",g.s[i])) { h=4; break; }
#endif
    return make(l==r?HOLE:TEXT,l,r,small,0,0,
                l==r?8:text_run(l,r,small,0,0,false),h,h);
}
static Id row(Id a,Id b) {
    Box *u=box(a),*v=box(b);
    return make(ROW,u->l,v->r,0,a,b,u->w+v->w,
                max(u->up,v->up),max(u->down,v->down));
}
static int closing(int l,int r) {
    int depth=0;
    for(int i=l;i<r;i++) {
        char c=g.s[i];
        if(c=='(' || c=='[') depth++;
        if((c==')'||c==']') && --depth==0)
            return c==(g.s[l]=='('?')':']')?i:r;
    }
    return r;
}
static Id layout(int l,int r,int small,int depth,bool strip);

#ifdef CAS_GIII
/* piece(test,yes,no) keeps source positions in the three child boxes.
   An empty test or arm thus has a caret, just like an empty numerator. */
static Id piece_box(int l,int open,int r,int small,int depth) {
    /* Share one brace across the ordered fallback chain. The rows are
       siblings, so a long list of branches uses no extra layout stack. */
    Id first=0,prev=0;
    int width=0,test=0,h=1,mid=0,tail=l;
    for(;;) {
        int sep[2],n=0;
        for(int i=open+1;i<r-1;i++) {
            if(g.s[i]=='(' || g.s[i]=='[') i=closing(i,r-1);
            else if(g.s[i]==',' && n<2) sep[n++]=i;
            else if(g.s[i]==',' || g.s[i]==')' || g.s[i]==']') { n=0; break; }
        }
        if(n!=2) {
            if(!first) return 0;
            /* The fallback may start with piece(...) but have a
               suffix such as +4. Lay out that entire field normally. */
            r++;
            break;
        }
        Id cond=layout(open+1,sep[0],1,depth+1,false);
        Id yes=layout(sep[0]+1,sep[1],small,depth+1,false);
        Box *a=box(yes),*c=box(cond);
        int up=max(a->up,c->up),down=max(a->down,c->down);
        width=max(width,a->w);
        test=max(test,c->w);
        h+=up+down+6;
        Id arms=make(STACK,tail,r,small,yes,0,width,up,down);
        Id part=make(CASES,tail,r,small,arms,cond,0,0,0);
        if(!part) return 0;
        if(prev) box(prev)->b=part;
        else { first=part; mid=h-3; }
        prev=arms;
        tail=sep[1]+1;
        if(strncmp(g.s+tail,"piece(",6)) break;
        open=tail+5;
        r--;
    }
    Id no=layout(tail,r-1,small,depth+1,false);
    if(!no) return 0;
    box(prev)->b=no;
    h+=height(box(no))+1;
    Box *root=box(first),*head=box(root->a);
    if(root->a!=prev) { mid=h/2; test+=27; }
    head->w=max(width,box(no)->w);
    root->w=head->w+max(24,test)+17;
    root->up=mid;
    root->down=h-mid-1;
    return first;
}
#endif

/* A binary operator at the lowest precedence breaks the row. An explicit
   power starts at the first caret, division at the last multiplicative op. */
static int split(int l,int r) {
    int best=20,cut=-1;
    for(int i=l;i<r;i++) {
        char c=g.s[i];
        /* A juxtaposed factor has the same precedence as '*'. In 1/2x the
           x must stay outside the denominator. Keep 1e-3 as one literal. */
        if(i>l && (c=='(' || letter(c)) && (number(g.s[i-1]) || g.s[i-1]==')'
#ifdef CAS_GIII
           /* The parser treats a single letter followed by '(' as a
              product, not a call. Thus 1/x(x+1) ends the denominator at x. */
           || g.s[i-1]==']' || g.s[i-1]=='!' ||
           (c=='(' && letter(g.s[i-1]) && (i==l+1 || !letter(g.s[i-2])))
#endif
           )) {
            if(!exponent_marker(i,r) && best>=4) { best=4; cut=i; }
        }
        if(c=='(' || c=='[') {
            int end=closing(i,r);
#ifdef CAS_GIII
            /* A trailing index binds more tightly than a power. Its
               contents, including commas, belong to the lower row. */
            if(best>5 && i>l && end>=r-1 && form_subscript(g.s,i)) cut=i;
#endif
            i=end;
            continue;
        }
        int p=0;
        if(c==',') p=1;
        else if(c=='=' || c=='<' || c=='>') p=2;
        else if(c=='+' || c=='-') {
            if(i==l || strchr("+-*/^=<>:,",g.s[i-1])) continue;
            if(i>=l+2 && exponent_marker(i-1,r)) continue;
            p=3;
        } else if(c=='*'||c=='/') p=4;
        else if(c=='^') p=5;
#ifdef CAS_GIII
        /* Addition and comma-separated lists display in lexical order.
           Split near the middle so long rows keep natural fractions. */
        if(p==best && (p==1 || p==3) &&
           abs(2*i-l-r)>=abs(2*cut-l-r)) continue;
#endif
        if(p && (p<best || (p==best && p!=5))) { best=p; cut=i; }
    }
    return cut;
}
static Id group(int l,int r,int small,int depth,int kind) {
    Id a=layout(l+1,r-1,small,depth+1,false);
    Box *u=box(a);
    int pad=u->kind==MATRIX?0:1;
    return make(kind,l,r,small,a,0,u->w+(kind==BARS?6:10),u->up+pad,u->down+pad);
}
/* Layout of notation with limits above and below an operator. */
static Id calculus(int l,int open,int r,int small,int depth) {
    int kind=!strncmp(g.s+l,"diff(",5)?DIFF:
             !strncmp(g.s+l,"int(",4)?INTG:
#ifdef CAS_GIII
             (!strncmp(g.s+l,"ft(",3) || !strncmp(g.s+l,"laplace(",8) ||
              !strncmp(g.s+l,"ift(",4) || !strncmp(g.s+l,"ilaplace(",9))?TRANSFORM:
             !strncmp(g.s+l,"prod(",5)?SUM:
             !strncmp(g.s+l,"risch(",6)?INTG:
             !strncmp(g.s+l,"dat(",4)?POINT_DIFF:
             !strncmp(g.s+l,"at(",3)?EVALUATE:
             !strncmp(g.s+l,"residue(",8)?RESIDUE:
#endif
             !strncmp(g.s+l,"sum(",4)?SUM:
             !strncmp(g.s+l,"limit(",6)?LIM:0;
    if(!kind) return 0;
    int p[5]={open+1},n=1;
    for(int i=open+1;i<r-1;i++) {
        if(g.s[i]=='('||g.s[i]=='[') i=closing(i,r-1);
        else if(g.s[i]==',') {
            if(n==4) return 0;
            p[n++]=i+1;
        }
    }
#ifdef CAS_GIII
    /* Keep a literal direction separate from the endpoint. Never
       silently reinterpret an invalid or symbolic fourth argument. */
    if(kind==LIM && n==4) {
        int j=p[3];
        if(g.s[j]=='-' || g.s[j]=='+') j++;
        if(j!=r-1 && (j!=r-2 || g.s[j]!='1')) return 0;
    }
    if((kind==DIFF && n!=2 && n!=3) || (kind==LIM && n<3)) return 0;
#else
    if((kind==DIFF && n!=2) || (kind==LIM && n!=3)) return 0;
#endif
    if((kind==INTG && n!=2 && n!=3 && n!=4) || (kind==SUM && n!=4)) return 0;
    p[n]=r;
    bool order=false;
#ifdef CAS_GIII
    /* A blank second field is the variable in a first derivative.
       Only an actual number selects the shorthand diff(f,n) in x. */
    order=kind==DIFF && n==2 && number(g.s[p[1]]);
    if(order) for(int i=p[1];i<r-1;i++) if(!number(g.s[i])) return 0;
    if(kind==POINT_DIFF && n<3) return 0;
    if((kind==EVALUATE || kind==RESIDUE) && n!=3) return 0;
    if(kind==TRANSFORM) {
        if(n!=3) return 0;
        for(int i=1;i<=2;i++)
            if(p[i+1]-p[i]!=1 && (p[i+1]-p[i]!=2 || !letter(g.s[p[i]]))) return 0;
        Id body=layout(p[0],p[1]-1,small,depth+1,false);
        Box *u=box(body);
        int h=g.s[l]=='i'?10:6;
        Id op=make(kind,p[1],p[2],0,0,0,22,h,12);
        return make(kind,l,r,small,op,body,u->w+32,max(h,u->up+1),max(12,u->down+1));
    }
#endif
    if(!order && p[2]-p[1]!=1 && (p[2]-p[1]!=2 || !letter(g.s[p[1]]))) return 0;
    Id f=layout(p[0],p[1]-1,small,depth+1,false);
    int low_end=n>=3?p[3]-1:0;
#ifdef CAS_GIII
    int side=kind==LIM && n==3?form_limit_side(g.s,p[2],low_end):-1;
    if(side>=0) low_end=side;
#endif
    Id low=order?layout(p[1],r-1,1,depth+1,false):n>=3?layout(p[2],low_end,1,depth+1,false):0;
    Id high=n==4?layout(p[3],r-1,1,depth+1,false):0;
#ifdef CAS_GIII
    if(side>=0) high=make(LIMIT_SIDE,side,r-1,1,0,0,10,3,3);
#endif
    Box *u=box(f),*v=box(low),*w=box(high);
    if(kind==POINT_DIFF) {
        int dw=17+(high?w->w:0),dh=high?8+height(w):9;
        Id d=make(DIFF,l,p[1],small,high,0,dw,dh,dh);
        int top=max(dh,u->up+1),bottom=max(dh,u->down+1);
        Id body=make(DIFF,l,r,small,d,f,dw+u->w+10,top,bottom);
        int tail=16+v->w;
        Id op=make(POINT_DIFF,l,p[1],small,low,0,tail,4,5+height(v));
        return make(POINT_DIFF,l,r,small,op,body,tail+box(body)->w+3,
                    top+1,max(bottom+1,5+height(v)));
    }
    if(kind==EVALUATE || kind==RESIDUE) {
        int w=kind==EVALUATE?16+v->w:max(20,14+v->w);
        Id op=make(kind,l,p[1],small,low,0,w,4,5+height(v));
        return make(kind,l,r,small,op,f,w+u->w+3,u->up+1,max(u->down+1,5+height(v)));
    }
    int opw=kind==DIFF?17:kind==LIM?max(20,16+v->w):
            kind==INTG?12+max(v->w,w->w):max(13,max(13+v->w,w->w));
    int up=kind==DIFF?9:kind==LIM?4:high?7+height(w):7;
    int down=kind==DIFF?9:kind==LIM?5+height(v):low?7+height(v):7;
#ifdef CAS_GIII
    if(kind==DIFF && low) {
        opw+=v->w;
        up=down=8+height(v);
    }
    if(kind==LIM && high) {
        bool sign=g.s[w->l]=='+' || g.s[w->l]=='-';
        opw+=w->kind!=LIMIT_SIDE && sign && w->l+1==r-1?17:13;
        down+=5;
    }
#endif
    Id op=make(kind,l,order?0:p[1],small,low,high,opw,up,down);
    int pad=kind==DIFF?10:kind==INTG?14:3;
    return make(kind,l,r,small,op,f,opw+u->w+pad,
                max(up,u->up+1),max(down,u->down+1));
}

/* Bracketed rectangular lists. Link the cell boxes row by row, then assign
   one shared width to every cell in each column. */
#ifdef CAS_GIII
/* Large rectangular input reuses a bounded part of the existing layout
   arena. Reserve slots for the largest cell layout, independently
   of the number of cells. Plain digits and empty fields need no slots. */
static void paint(Id id,int x,int y);
static Id grid(int l,int r,Box *view,int x,int top,int depth) {
    int cols=0,rows=0,w=8,up=3,down=3;
    int first=view?view->l:g.count,last=first;
    int limit=view?view->r:min(first+48,g.cap-2);
    int cell=view?view->w:0;
    for(int i=l+1;i<r-1;) {
        if(g.s[i]!='[') return 0;
        int stop=closing(i,r-1);
        if(stop>=r-1 || g.s[stop]!=']' || stop==r-3) return 0;
        int n=0,y=top;
        if(view) y+=3+view->up+(height(view)+4)*rows;
        for(int j=i+1;j<=stop;) {
            if(g.s[j]=='[') return 0;
            int k=j;
            bool formula=false;
            while(k<stop && g.s[k]!=',') {
                char c=g.s[k];
                if(c=='[' && !form_subscript(g.s,k)) return 0;
                if(c=='(' || c=='[' || c=='^' || c=='/') formula=true;
                if(c=='(' || c=='[') k=closing(k,stop);
                if(k>=stop) return 0;
                k++;
            }
            if(!view || (!g.ink && g.pos>=j && g.pos<=k) ||
               (g.ink && y+view->down>=0 && y-view->up<VIEW_HEIGHT &&
                x+5+n*cell<=127 && x+5+(n+1)*cell>=0)) {
                Id id=0;
                /* The range [first+1,limit] never overlaps the matrix
                   descriptor, siblings, or another matrix's scratch.
                   Lists in a cell keep the plain text fallback. */
                if(formula && limit>first) {
                    for(int h=j;h<k;h++)
                        if(g.s[h]=='[' && !form_subscript(g.s,h)) { formula=false; break; }
                }
                if(formula && limit>first) {
                    int saved=g.count,cap=g.cap;
                    g.count=first; g.cap=limit;
                    id=layout(j,k,1,depth+1,false);
                    if(g.overflow) id=0;
                    else last=max(last,g.count);
                    g.count=saved; g.cap=cap; g.overflow=false;
                }
                int width=id?box(id)->w:k==j?8:text_run(j,k,1,0,0,false);
                int a=x+5+n*cell+(cell-5-width)/2;
                if(!view) {
                    w=max(w,width);
                    if(id) { up=max(up,box(id)->up); down=max(down,box(id)->down); }
                } else if(id) paint(id,a,y);
                else if(k>j) text_run(j,k,1,a,y,true);
                else {
                    line(a+1,y-3,a+6,y-3); line(a+1,y+3,a+6,y+3);
                    line(a+1,y-3,a+1,y+3); line(a+6,y-3,a+6,y+3);
                    caret(j,a+4,y,3);
                    if(!g.ink && g.pos==j) g.hole=true;
                }
            }
            n++; j=k+1;
        }
        if(cols && n!=cols) return 0;
        cols=n; rows++;
        if(stop+1<r-1 && g.s[stop+1]!=',') return 0;
        i=stop+2;
    }
    if(view || !cols || cols>(INT32_MAX-5)/(w+5) ||
       rows>(INT32_MAX-2)/(up+down+5)) return 0;
    g.count=last;
    Id shape=make(STACK,first,last,depth,0,0,w+5,up,down);
    int h=(up+down+5)*rows+2;
    return make(GRID,l,r,1,shape,0,5+cols*(w+5),h/2,h-h/2);
}
#define LAYOUT_SIDE 10
#else
#define LAYOUT_SIDE 6
#endif
static Id matrix(int l,int r,int depth) {
    int widths[LAYOUT_SIDE]={0},cols=0,rows=0,hh=0;
    Id first=0,tail=0;
    for(int i=l+1;i<r-1;) {
        if(g.s[i]!='[' || rows==LAYOUT_SIDE) return 0;
        int stop=closing(i,r-1);
        if(stop>=r-1 || g.s[stop]!=']' || stop==r-3) return 0;
        int j=i+1,n=0;
        Id cells=0,prev=0;
        int up=0,down=0;
        while(j<=stop) {
            if(n==LAYOUT_SIDE || g.s[j]=='[') return 0;
            int k=j;
            while(k<stop && g.s[k]!=',') {
                if(g.s[k]=='[') {
#ifdef CAS_GIII
                    if(!form_subscript(g.s,k)) return 0;
#else
                    return 0;
#endif
                }
                if(g.s[k]=='(' || g.s[k]=='[') k=closing(k,stop);
                if(k>=stop) return 0;
                k++;
            }
            Id a=layout(j,k,1,depth+1,false);
            Id c=make(ROW,j,k,1,a,0,0,0,0);
            if(g.overflow) return 0;
            if(prev) box(prev)->b=c; else cells=c;
            prev=c;
            widths[n]=max(widths[n],box(a)->w);
            up=max(up,box(a)->up); down=max(down,box(a)->down);
            n++; j=k+1;
        }
        if(cols && cols!=n) return 0;
        cols=n;
        Id h=make(STACK,i,stop+1,1,cells,0,0,up,down);
        if(g.overflow) return 0;
        if(tail) box(tail)->b=h; else first=h;
        tail=h; rows++; hh+=up+down+3;
        if(stop+1<r-1 && g.s[stop+1]!=',') return 0;
        i=stop+2;
    }
    if(!first || hh>185) return 0;
    int ww=5;
    for(int k=0;k<cols;k++) ww+=widths[k]+5;
    for(Id h=first;h;h=box(h)->b) {
        int col=0;
        for(Id c=box(h)->a;c;c=box(c)->b) box(c)->w=widths[col++];
    }
    return make(MATRIX,l,r,1,first,0,ww,hh/2,hh-hh/2);
}
#ifdef CAS_GIII
/* Chained indices share a baseline even when the first one is tall. */
static int sub_top(Box *base) {
    while(base->kind==SUBSCRIPT) base=box(base->a);
    return max(2,base->down-2);
}
#endif
static Id layout(int l,int r,int small,int depth,bool strip) {
    if(g.overflow) return 0;
#ifdef CAS_GIII
    /* The assignment template has a slot before the colon as well
       as an expression or a matrix after the equals sign. */
    if(l==0 && r>=2 && g.s[0]==':' && g.s[1]=='=') {
        Id name=leaf(0,0,small),op=leaf(0,2,small);
        return row(row(name,op),layout(2,r,small,depth+1,false));
    }
    if(r-l==1 && (g.s[l]=='[' || g.s[l]=='('))
        return row(leaf(l,r,small),leaf(r,r,small));
    if(r-l==1 && g.s[l]==',')
        return row(row(leaf(l,l,small),leaf(l,r,small)),leaf(r,r,small));
#endif
    if(r-l<2 || depth>13) return leaf(l,r,small);
    const char *s=g.s;
    if(s[l]=='(' && closing(l,r)==r-1) {
        if(strip) return layout(l+1,r-1,small,depth+1,false);
        return group(l,r,small,depth,GROUP);
    }
    if(s[l]=='[' && s[l+1]=='[' && s[r-1]==']' && closing(l,r)==r-1) {
#ifdef CAS_GIII
        /* A single cell has no other visible row or column. Keep both
           bracket pairs, including the empty slot in manually typed [[]]. */
        if(closing(l+1,r-1)==r-2) {
            int i=l+2;
            for(;i<r-2 && s[i]!=',';i++)
                if(s[i]=='(' || s[i]=='[') i=closing(i,r-2);
            if(i>=r-2) return group(l,r,small,depth,GROUP);
        }
#endif
        int saved=g.count;
        Id m=matrix(l,r,depth);
        if(m) return m;
        g.count=saved;
#ifdef CAS_GIII
        g.overflow=false;
        m=grid(l,r,NULL,0,0,depth);
        if(m) return m;
#endif
    }
    int j=split(l,r);
    if(j>=0) {
        char k=s[j];
#ifdef CAS_GIII
        if(k=='[') {
            int end=closing(j,r);
            Id a=layout(l,j,small,depth+1,false);
            Id b=layout(j+1,end,1,depth+1,false);
            Box *u=box(a),*v=box(b);
            return make(SUBSCRIPT,l,r,end<r,a,b,u->w+v->w+(end<r?10:5),
                        u->up,max(u->down,sub_top(u)+height(v)));
        }
        if(k=='=' && j>l && strchr("<>!",s[j-1])) {
            Id a=layout(l,j-1,small,depth+1,false);
            Id b=layout(j+1,r,small,depth+1,false);
            return row(row(a,leaf(j-1,j+1,small)),b);
        }
        int start,end;
        if(k=='^' && form_indexed(s,j,&start,&end) && end==r-1 && start>=l) {
            Id body=layout(start+1,j-1,small,depth+1,false);
            Id index=layout(j+5,r-2,1,depth+1,false);
            Box *u=box(body),*v=box(index);
            Id root=make(ROOT,start,r,small,body,index,u->w+11+max(0,v->w-2),
                         max(u->up+2,height(v)+2),u->down+1);
            return start==l?root:row(layout(l,start,small,depth+1,false),root);
        }
#endif
        if(k=='(' || letter(k)) {
            Id a=layout(l,j,small,depth+1,false);
            Id b=layout(j,r,small,depth+1,false);
            return row(a,b);
        }
        bool hide=k=='/';
#ifdef CAS_GIII
        /* Template arrows skip the two enclosing pairs. A hand-written
           1/(x+1) or (x+1)/2 still has editable positions OUTSIDE its
           parentheses. Keep those delimiters until editing ends. */
        if(hide && g.pos>=0) hide=form_fraction(s,j);
#endif
        Id a=layout(l,j,small || k=='/',depth+1,hide);
        Id b=layout(j+1,r,small || k=='/' || k=='^',depth+1,hide || k=='^');
        Box *u=box(a),*v=box(b);
        if(k=='/') return make(FRAC,l,r,small,a,b,max(u->w,v->w)+4,
                               height(u)+1,height(v)+1);
        if(k=='^') return make(SUP,l,r,small,a,b,u->w+v->w+1,
                              u->up+height(v)-1,u->down);
        if(k=='*' && j>l && number(s[j-1]) && j+1<r && letter(s[j+1]) && g.pos<0)
            return row(a,b);
        return row(row(a,leaf(j,j+1,small)),b);
    }
    if((s[l]=='-'||s[l]=='+') && l+1<r)
        return row(leaf(l,l+1,small),layout(l+1,r,small,depth+1,false));
    for(int i=l;i<r;i++) if(s[i]=='(' || s[i]=='[') {
        int end=closing(i,r);
        if(end<r-1) {
            Id u=layout(l,end+1,small,depth+1,false);
            return row(u,layout(end+1,r,small,depth+1,false));
        }
        if(end==r)
            return row(leaf(l,i+1,small),layout(i+1,r,small,depth+1,false));
        if(i==l) return group(l,r,small,depth,GROUP);
        if(i-l==5 && i+2==r && !memcmp(s+l,"clear",5))
            return leaf(l,r,small);
        if(i-l==4 && !memcmp(s+l,"sqrt",4)) {
            Id a=layout(i+1,r-1,small,depth+1,false);
            Box *u=box(a);
            return make(ROOT,l,r,small,a,0,u->w+11,u->up+2,u->down+1);
        }
#ifdef CAS_GIII
        if(i-l==3 && !memcmp(s+l,"inv",3)) {
            Id a=group(i,r,small,depth,GROUP);
            Box *u=box(a);
            return make(INVERSE,l,r,small,a,0,u->w+12,u->up+6,u->down);
        }
#endif
        if(i-l==3 && (!memcmp(s+l,"abs",3) || !memcmp(s+l,"det",3))) {
            Id a=group(i,r,small,depth,BARS);
            box(a)->l=l;
            return a;
        }
        if(i-l==3 && !memcmp(s+l,"exp",3)) {
            Id a=layout(i+1,r-1,1,depth+1,false);
            return make(EXP,l,r,small,a,0,box(a)->w+8,3+height(box(a)),4);
        }
#ifdef CAS_GIII
        /* delta(u,n) is a derivative with respect to its argument.
           A short prime is unambiguous for the first two derivatives. */
        if(i-l==5 && !memcmp(s+l,"delta",5)) {
            for(int j=i+1;j<r-1;j++) {
                if(s[j]=='(' || s[j]=='[') j=closing(j,r-1);
                else if(s[j]==',') {
                    Id a=layout(i+1,j,small,depth+1,false);
                    Id b=layout(j+1,r-1,1,depth+1,false);
                    Box *u=box(a),*v=box(b);
                    bool prime=g.pos<0 && v->r==v->l+1 && (s[j+1]=='1' || s[j+1]=='2');
                    return make(IMPULSE,l,r,prime,a,b,18+u->w+(prime?5:v->w+8),
                                max(u->up+1,prime?7:4+height(v)),max(4,u->down+1));
                }
            }
        }
        if(i-l==3 && !memcmp(s+l,"log",3)) {
            int comma=0;
            for(int j=i+1;j<r-1;j++) {
                if(s[j]=='(' || s[j]=='[') j=closing(j,r-1);
                else if(s[j]==',') { if(comma) { comma=0; break; } comma=j; }
            }
            if(comma) {
                Id a=layout(i+1,comma,small,depth+1,false);
                Id b=layout(comma+1,r-1,1,depth+1,false);
                Box *u=box(a),*v=box(b);
                return make(LOGBASE,l,r,small,a,b,29+u->w+v->w,
                            max(3,u->up+1),max(u->down+1,3+height(v)));
            }
        }
        if(i-l==5 && !memcmp(s+l,"piece",5)) {
            Id cases=piece_box(l,i,r,small,depth);
            if(cases) return cases;
        }
#endif
        Id op=calculus(l,i,r,small,depth);
        if(op) return op;
        return row(leaf(l,i,small),group(i,r,small,depth,GROUP));
    }
    return leaf(l,r,small);
}
static void bracket(int x,int top,int bottom,int side,bool square) {
    int s=side;
    if(square) {
        line(x,top,x,bottom); line(x,top,x+2*s,top); line(x,bottom,x+2*s,bottom);
    } else {
        line(x,top+2,x,bottom-2);
        line(x,top+2,x+2*s,top); line(x,bottom-2,x+2*s,bottom);
    }
}
static void paint(Id id,int x,int y);
static void variable(int pos,int x,int y) {
    if(letter(g.s[pos])) {
#ifdef CAS_GIII
        compact_letter(g.s[pos],x,y);
#else
        label(x,y,g.s+pos,1);
#endif
        caret(pos,x,y,4); caret(pos+1,x+6,y,4);
    } else {
        line(x,y-3,x+4,y-3); line(x,y+3,x+4,y+3);
        line(x,y-3,x,y+3); line(x+4,y-3,x+4,y+3);
        caret(pos,x+3,y,3);
    }
}
static void paint_calc(Box *q,int x,int y) {
    Box *op=box(q->a),*f=box(q->b);
    Box *lo=box(op->a),*hi=box(op->b);
    int w=op->w,kind=q->kind;
    int dx=x+w;
#ifdef CAS_GIII
    if(kind==RESIDUE || kind==EVALUATE || kind==POINT_DIFF) {
        int t=y+5+lo->up;
        if(kind==RESIDUE) {
            label(x+(w-18)/2,y,"Res",3);
            paint(q->b,dx+3,y);
        } else {
            paint(q->b,x,y); x+=f->w+2;
            line(x,y-f->up-1,x,y+f->down+1); x+=3;
        }
        if(kind!=POINT_DIFF || g.ink) variable(op->r,x,t);
        label(x+6,t,"=",1);
        paint(op->a,x+12,t);
        return;
    }
    if(kind==TRANSFORM) {
        int inv=g.s[q->l]=='i';
        bits(x+(inv?2:6),y-5,g.s[q->l+inv]=='f'?fourier:laplace,9);
        if(inv) label(x+10,y-7,"-1",2);
        variable(op->l,x,y+9); variable(op->r,x+15,y+9);
        line(x+6,y+9,x+13,y+9);
        line(x+11,y+7,x+13,y+9); line(x+11,y+11,x+13,y+9);
        bracket(dx,y-f->up-1,y+f->down+1,1,true);
        paint(q->b,dx+5,y);
        bracket(dx+9+f->w,y-f->up-1,y+f->down+1,-1,true);
        return;
    }
#endif
    if(kind==DIFF) {
        label(x+4,y-5,"d",1);
        int den=y+5;
#ifdef CAS_GIII
        if(op->a) {
            /* Render the same order twice but keep just one editable
               box. Its cursor and arrow targets belong to the top d. */
            paint(op->a,x+10,y-9-lo->down);
            if(g.ink) paint(op->a,x+13,y+2+lo->up);
            den+=height(lo)-1;
        }
#endif
        line(x,y,x+w-4,y);
        label(x+1,den,"d",1);
        if(op->r) variable(op->r,x+7,den);
        else label(x+7,den,"x",1);
        bracket(dx,y-f->up-1,y+f->down+1,1,false);
        paint(q->b,dx+5,y);
        bracket(dx+9+f->w,y-f->up-1,y+f->down+1,-1,false);
        return;
    }
    if(kind==INTG) {
        line(x+4,y-5,x+4,y+5);
        line(x+4,y-5,x+6,y-7); line(x+6,y-7,x+8,y-7);
        line(x+4,y+5,x+2,y+7); line(x+2,y+7,x,y+7);
        if(op->b) paint(op->b,x+10,y-7-hi->down);
        if(op->a) paint(op->a,x+8,y+7+lo->up);
        label(dx+f->w+2,y,"d",1); variable(op->r,dx+f->w+8,y);
    } else if(kind==SUM) {
        int a=x+w/2-5;
        line(a,y-5,a+9,y-5);
        if(g.s[q->l]=='p') {
            for(int u=a+2;u<=a+7;u+=5) {
                line(u,y-5,u,y+5); line(u-1,y+5,u+1,y+5);
            }
        } else {
            line(a,y+5,a+9,y+5);
            line(a,y-5,a+5,y); line(a+5,y,a,y+5);
            line(a+9,y-5,a+9,y-3); line(a+9,y+5,a+9,y+3);
        }
        paint(op->b,x+(w-hi->w)/2,y-7-hi->down);
        a=x+(w-lo->w-12)/2;
        variable(op->r,a,y+7+lo->up); label(a+6,y+7+lo->up,"=",1);
        paint(op->a,a+12,y+7+lo->up); dx+=3;
    } else {
        label(x+(w-18)/2,y,"lim",3);
        int a=x+(w-lo->w-16)/2,t=y+5+lo->up;
#ifdef CAS_GIII
        if(op->b) {
            int p=hi->l,z=hi->r;
            bool sign=g.s[p]=='-' || g.s[p]=='+';
            int b=x+17+lo->w,c=y+8;
            /* The suffix shares its left caret with the endpoint.
               In the legacy fourth field a bare sign still needs a 1. */
            if(z>p) {
                line(b+1,c,b+7,c);
                if(g.s[p]!='-') line(b+4,c-3,b+4,c+3);
                caret(p,b,c,4);
                if(hi->kind==LIMIT_SIDE) {
                    if(g.pos>p && g.pos<=z) caret(g.pos,b+10,c,4);
                } else {
                    if(sign) caret(p+1,b+9,c,4);
                    if(sign && p+1==z) variable(z,b+10,c);
                    else caret(z,b+(sign?12:9),c,4);
                }
            } else paint(op->b,b,c);
            a=x; t+=5;
        }
#endif
        variable(op->r,a,t);
        line(a+6,t,a+13,t); line(a+11,t-2,a+13,t); line(a+11,t+2,a+13,t);
        paint(op->a,a+16,t); dx+=3;
    }
    paint(q->b,dx,y);
}
#ifdef CAS_GIII
/* During the existing caret pass, inner slots supersede outer ones.
   Store indices, never pointers into the temporary layout. For raw
   delimiters the far end is the baseline AFTER the whole expression;
   land inside the group or at the start of the unwrapped operand. */
static void jump(Box *q,Box *from,Box *to,bool up) {
    if(g.ink) return;
    /* The caret at either boundary of a fraction can enter its rows
       even in a sum, radical or function argument. A boundary is only
       a fallback: an enclosing numerator, bound or matrix cell may
       already own that same insertion point. */
    bool edge=q->kind==FRAC &&
              ((g.pos==q->r && from->r<q->r) ||
               (g.pos==q->l && from->l>q->l && (!g.pos || to->l>q->l)));
    if(!edge && (g.pos<from->l || g.pos>from->r)) return;
    int p=to->r;
    if(p==q->r && q->kind!=SUBSCRIPT) p=to->kind==GROUP?p-1:to->l;
    if(p==g.pos) return;
    if(!edge) g.jump[up]=(Jump){q->l,q->r,p};
    else if(!g.jump[up].r) g.jump[up]=(Jump){0,INT32_MAX,p};
}
bool math_move(const char *input,int *cursor,int direction) {
    int next=*cursor;
    bool moved=form_move(input,&next,direction);
    if((direction==FORM_UP || direction==FORM_DOWN) && g.pos==*cursor && g.s==input) {
        Jump j=g.jump[direction==FORM_UP];
        /* Prefer a more local matrix cell, bound, root index, etc.
           Never jump out of a visible slot to an enclosing template. */
        if(j.r && (!moved || next<j.l || next>j.r)) {
            *cursor=j.to;
            return true;
        }
    }
    if(moved) *cursor=next;
    return moved;
}
#endif
static void paint(Id id,int x,int y) {
    if(!id) return;
    Box *q=box(id),*u=box(q->a),*v=box(q->b);
    int top=y-q->up,bottom=y+q->down,w=q->w;
    if(g.ink && (x>127 || x+w<0 || top>63 || bottom<0)) return;
    /* A partially edited delimiter or a position in a collapsed
       command name may have no glyph. Anchor it to the smallest
       enclosing box until an actual glyph or blank overrides it. */
    if(!g.ink && !g.hole && g.pos>q->l && g.pos<q->r)
        caret(g.pos,x,y,4);
    caret(q->l,x,y,5);
    switch(q->kind) {
    case ROW:
        paint(q->a,x,y); paint(q->b,x+u->w,y); break;
    case HOLE:
        line(x+1,y-3,x+6,y-3); line(x+1,y+3,x+6,y+3);
        line(x+1,y-3,x+1,y+3); line(x+6,y-3,x+6,y+3);
        caret(q->l,x+4,y,3);
#ifdef CAS_GIII
        /* An empty operand of a trailing slash or power shares its
           position with the entire expression's right edge. */
        if(!g.ink && g.pos==q->l) g.hole=true;
#endif
        return;
    case TEXT:
        text_run(q->l,q->r,q->small,x,y,true); return;
    case GROUP: {
        bool square=g.s[q->l]=='[';
        bracket(x+1,top,bottom,1,square); bracket(x+w-2,top,bottom,-1,square);
        paint(q->a,x+5,y);
        break;
    }
    case BARS:
        line(x,top,x,bottom); line(x+w-2,top,x+w-2,bottom);
        paint(q->a,x+3,y); break;
    case FRAC:
#ifdef CAS_GIII
        jump(q,u,v,false); jump(q,v,u,true);
#endif
        line(x,y,x+w-2,y);
        paint(q->a,x+(w-u->w)/2,y-2-u->down);
        paint(q->b,x+(w-v->w)/2,y+2+v->up);
        break;
    case SUP:
#ifdef CAS_GIII
        jump(q,u,v,true);
        if(g.pos!=q->r) jump(q,v,u,false);
#endif
        paint(q->a,x,y);
        paint(q->b,x+u->w,y-u->up-v->down); break;
    case ROOT: {
        int a=x;
#ifdef CAS_GIII
        if(q->b) {
            paint(q->b,x,y-3-v->down);
            a+=max(0,v->w-2);
            top=y-u->up-2;
        }
#endif
        line(a,y+1,a+2,y);
        line(a+2,y,a+5,bottom);
        line(a+5,bottom,a+8,top); line(a+8,top,x+w-2,top);
        paint(q->a,a+10,y); break;
    }
    case EXP:
#ifdef CAS_GIII
        bits(x,y-3,euler,7);
#else
        label(x,y,"e",1);
#endif
        paint(q->a,x+8,y-4-u->down); break;
#ifdef CAS_GIII
    case SUBSCRIPT: {
        jump(q,u,v,false); jump(q,v,u,true);
        int a=x+u->w,h=y+sub_top(u);
        paint(q->a,x,y);
        bracket(a+1,h-1,h+height(v),1,true);
        paint(q->b,a+5,h+v->up);
        if(!q->small) {
            /* Until ] arrives, the final position is inside the index. */
            if(!g.ink && g.pos==q->r) g.hole=true;
            return;
        }
        bracket(x+w-2,h-1,h+height(v),-1,true);
        break;
    }
    case INVERSE:
        paint(q->a,x,y);
        line(x+u->w+1,top+3,x+u->w+5,top+3);
        label(x+u->w+6,top+3,"1",1); break;
    case IMPULSE: {
        jump(q,u,v,true); jump(q,v,u,false);
        text_run(q->l,q->l+5,true,x,y,true);
        int a=x+8;
        if(q->small) {
            line(a,y-7,a-1,y-4);
            if(g.s[v->l]=='2') line(a+3,y-7,a+2,y-4);
            a+=5;
        } else {
            int h=y-4-v->down;
            bracket(a+1,h-v->up,h+v->down,1,false);
            paint(q->b,a+4,h);
            bracket(a+v->w+6,h-v->up,h+v->down,-1,false);
            a+=v->w+8;
        }
        bracket(a+1,y-u->up-1,y+u->down+1,1,false);
        paint(q->a,a+5,y);
        bracket(a+8+u->w,y-u->up-1,y+u->down+1,-1,false);
        break;
    }
    case LOGBASE: {
        label(x,y,"log",3);
        paint(q->b,x+18,y+4+v->up);
        int a=x+19+v->w;
        bracket(a+1,y-u->up-1,y+u->down+1,1,false);
        paint(q->a,a+5,y);
        bracket(a+8+u->w,y-u->up-1,y+u->down+1,-1,false);
        break;
    }
    case FLOW: {
        int t=top;
        for(Id i=q->a;i && t<=63;i=box(i)->b) {
            Box *part=box(box(i)->a);
            int left=max(x,14-max(0,part->w-110));
            paint(box(i)->a,left,t+part->up);
            t+=height(part)+3;
        }
        break;
    }
    case DIGITS:
        for(int row=max(0,(-top-8)/9);row*18<q->r && top+9*row<64;row++) {
            int start=18*row,end=min(start+18,q->r),base=top+9*row+4;
            int part=start;
            for(int i=start;i<end;i++) if(special_atom(i,q->r)) {
                if(part<i) label(x+6*(part-start),base,g.s+part,i-part);
                compact_letter(g.s[i],x+6*(i-start),base);
                part=i+1;
            }
            if(part<end) label(x+6*(part-start),base,g.s+part,end-part);
        }
        break;
    case GRID:
        bracket(x,top,bottom,1,true); bracket(x+w-2,top,bottom,-1,true);
        grid(q->l,q->r,u,x,top,u->small);
        break;
    case CASES: {
        int t=top+1;
        /* Align ordinary cases and all editing slots. For a wide answer
           put each short value's guard on the first screen instead of
           pushing it past the end of the longest sibling. */
        bool wide=g.pos<0 && q->w>112;
        bool chain=box(u->b)->kind==CASES;
        line(x+5,top,x+2,top+3); line(x+2,top+3,x+2,y-2);
        line(x+2,y-2,x,y); line(x,y,x+2,y+2);
        line(x+2,y+2,x+2,bottom-3); line(x+2,bottom-3,x+5,bottom);
        Box *part=q;
        for(;;) {
            Box *arm=box(part->a);
            int base=t+arm->up;
            if(part!=q) {
                caret(part->l,x+7,base,5);
                caret(part->r,x+w-1,base,5);
            }
            int column=wide?min(u->w,max(42,box(arm->a)->w)):u->w;
            int cond=x+column+16;
            paint(arm->a,x+8,base);
            if(chain) {
                if(part==q) label(cond+12,base,"if",2);
                else label(cond,base,"elif",4);
            }
            paint(part->b,cond+(chain?27:0),base);
            t+=height(arm)+5;
            part=box(arm->b);
            if(part->kind!=CASES) {
                paint(arm->b,x+8,t+part->up);
                if(wide) cond=x+min(u->w,max(42,part->w))+16;
                label(cond,t+part->up,"else",4);
                break;
            }
        }
        break;
    }
#endif
    case MATRIX: {
        bracket(x,top,bottom,1,true); bracket(x+w-2,top,bottom,-1,true);
        int t=top+1;
        for(Id h=q->a;h;h=box(h)->b) {
            int px=x+5,py=t+box(h)->up;
            for(Id c=box(h)->a;c;c=box(c)->b) {
                Box *cell=box(c);
                paint(cell->a,px+(cell->w-box(cell->a)->w)/2,py);
                px+=cell->w+5;
            }
            t+=height(box(h))+2;
        }
        break;
    }
    default:paint_calc(q,x,y); break;
    }
    caret(q->r,x+w,y,5);
}

static void direction(int x,int y,int dx,int dy) {
    line(x,y,x-2*dx+2*dy,y-2*dy+2*dx);
    line(x,y,x-2*dx-2*dy,y-2*dy-2*dx);
}

#ifdef CAS_GIII
/* A long symbolic sum is easier to page as complete terms. Only break
   at binary top-level signs. Keep an oversized term intact so it can
   still be scrolled horizontally with its fractions and powers. */
static Id flow_result(int m) {
    Id first=0,last=0,line=0;
    int start=0,width=0,up=0,h=0;
    for(int i=0;i<=m;i++) {
        if(i<m) {
            char c=g.s[i];
            if(c=='(' || c=='[') {
                i=closing(i,m);
                if(i==m) return 0;
                continue;
            }
            if(c!='+' && c!='-') continue;
            if(i==start || strchr("+-*/^=<>:,",g.s[i-1])) continue;
            if(i>1 && exponent_marker(i-1,m)) continue;
        }
        if(i==m && !start) return 0;
        /* A binary sign belongs on the baseline. Letting layout parse
           it as a unary sign could move it into the numerator. */
        Id next=layout(start+(start!=0),i,0,0,false);
        if(start) next=row(leaf(start,start+1,0),next);
        if(g.overflow) return 0;
        if(line && box(line)->w+box(next)->w<=108) next=row(line,next);
        else if(line) {
            Id link=make(STACK,0,0,0,line,0,0,0,0);
            if(!link) return 0;
            if(last) box(last)->b=link;
            else { first=link; up=box(line)->up; }
            last=link;
            width=max(width,box(line)->w);
            h+=height(box(line))+3;
        }
        line=next;
        start=i;
    }
    if(!last || g.overflow) return 0;
    box(last)->b=make(STACK,0,0,0,line,0,0,0,0);
    h+=height(box(line));
    return make(FLOW,0,m,0,first,0,max(width,box(line)->w),up,h-up-1);
}
#endif

static Id result_layout(int m) {
#ifdef CAS_GIII
    /* Extremely large symbolic results are read a screenful at a time,
       without building a box tree or traversing off-screen terms. */
    if(m>65535) return make(DIGITS,0,m,1,0,0,108,4,9*((m+17)/18)-5);
    if(m>18) {
        int n=0;
        while(n<m && number(g.s[n])) n++;
        if(n==m) return make(DIGITS,0,m,1,0,0,108,4,9*((m+17)/18)-5);
    }
    if(m>=48) {
        int saved=g.count;
        Id lines=flow_result(m);
        if(lines || g.overflow) return lines;
        g.count=saved;
    }
#endif
    return layout(0,m,0,0,false);
}

/* The editable line and the journal share the exact same natural
   layout. Each is released before allocating the next pair. */
static void layout_pair(const char *input,const char *answer,int cursor,bool error,
                        Box *fallback,Id *question,Id *result) {
    int n=strlen(input),m=answer?strlen(answer):0;
    g.pos=cursor;
#ifdef CAS_GIII
    g.jump[0].r=g.jump[1].r=0;
#endif
    g.cx=g.cy=0; g.ch=5;
    g.ink=false; g.overflow=false; g.hole=false;
    g.s=input;
    Id a=0,b=0;
#ifdef CAS_GIII
    int ceiling=min((n+m)*3+8,65535);
    g.cap=min(ceiling,128);
#else
    int ceiling=min((n+m)*3+8,240);
    g.cap=ceiling;
#endif
    for(;;) {
        g.boxes=calloc(g.cap+1,sizeof(Box));
        if(!g.boxes) break;
        g.s=input;
        g.count=0;
        a=b=0;
        g.overflow=false;
        if(n) {
#ifdef CAS_GIII
            /* A recalled overlay is one read-only command. Break only
               between complete plots, never inside their arguments. */
            if(!m && cursor<0 && form_plot_name(input,strcspn(input,"("))) {
                a=flow_result(n);
                if(!a && !g.overflow) g.count=0;
            }
#endif
            if(!a && !g.overflow) a=layout(0,n,0,0,false);
        }
        g.s=answer;
        if(m && !error) b=result_layout(m);
#ifndef CAS_GIII
        /* Use the small face for the question when it lets both the
           integrand and the primitive fit on the same screen. */
        if(a && b && !g.overflow &&
           (box(a)->w>119 || height(box(a))+height(box(b))>VIEW_HEIGHT-3)) {
            g.count=0;
            g.s=input; a=layout(0,n,1,0,false);
            g.s=answer; b=result_layout(m);
        }
#endif
        if(!g.overflow || g.count<g.cap || g.cap==ceiling) break;
        free(g.boxes);
        g.cap=min(ceiling,g.cap*2);
    }
    if(!g.boxes || g.overflow) {
        free(g.boxes);
        g.boxes=fallback;
        g.cap=2; g.count=0; g.overflow=false;
        g.s=input;
        if(n) a=leaf(0,n,1);
        g.s=answer;
        if(m && !error) {
#ifdef CAS_GIII
            if(m>72) b=make(DIGITS,0,m,1,0,0,108,4,9*((m+17)/18)-5);
            else
#endif
            b=leaf(0,m,1);
        }
    }
    *question=a; *result=b;
}
static void equals(int eq,int y,bool approximate) {
    if(approximate) {
        static const uint8_t approx[]={49,78,0,49,78};
        bits(eq,y-2,approx,5);
    } else {
        line(eq,y-1,eq+6,y-1); line(eq,y+1,eq+6,y+1);
    }
}
#ifdef CAS_GIII
/* Compact read-only bounds. The selected value is edited at full size
   below the range rows, so even a nested fraction fits the editor. */
void entry_preview(const char *s,int x,int y,int width)
{
    if(!*s) { dline(x,y+3,x+width-2,y+3,C_BLACK); return; }
    g.s=s;
    g.ink=true;
    int n=strlen(s);
    if(n>width/5 || text_run(0,n,true,0,0,false)>width) {
        for(int j=0;j<3;j++) dpixel(x+3*j,y+2,C_BLACK);
    } else text_run(0,n,true,x,y,true);
}
/* Keep jump destinations from the active editor, as in math_view. */
void entry_draw(const char *s,int pos,int left,int top,int bottom,Scroll *scroll)
{
    int room=bottom-top+1;
    if(room<1) return;
    Box fallback[3]={{0}};
    Id a,b;
    layout_pair(s,NULL,pos,false,fallback,&a,&b);
    Box *v=box(a);
    int y=top+(a?max(1,(room-height(v))/2)+v->up:room/2);
    int dx=max(0,v->w+left-119),dy=max(0,height(v)+2-room);
    int sx=scroll?min(dx,max(0,scroll->x)):0;
    int sy=scroll?min(dy,max(0,scroll->y)):0;
    g.s=s;
    if(pos>=0) {
        paint(a,0,y);
        if(!g.hole && (!pos || !s[pos])) { g.cx=pos?v->w:0; g.cy=y; }
        sx=min(dx,max(0,g.cx+left-110));
        sy=min(dy,max(0,g.cy+g.ch-bottom+1));
    }
    if(scroll) {
        scroll->x=sx; scroll->y=sy;
        scroll->max_x=dx; scroll->max_y=dy;
    }
    struct dwindow old=dwindow_set((struct dwindow){left+3,top,125,bottom+1});
    g.ink=true;
    /* A blank definition is a line, not a slot inside a template. */
    if(a) paint(a,left+5-sx,y-sy);
    if(pos>=0) line(left+4+g.cx-sx,g.cy-sy-g.ch,left+4+g.cx-sx,g.cy-sy+g.ch);
    dwindow_set(old);
    if(sx) direction(left,top+room/2,-1,0);
    if(sx<dx) direction(127,top+room/2,1,0);
    if(sy) direction(125,top,0,-1);
    if(sy<dy) direction(125,bottom,0,1);
    if(g.boxes!=fallback) free(g.boxes);
    g.boxes=NULL;
}
#endif

#ifndef CAS_GIII
void math_view(const char *input,const char *answer,int cursor,
               bool approximate,bool error,Scroll *scroll) {
    if(answer && !*answer) answer=NULL;
    int n=strlen(input),m=answer?strlen(answer):0;
    Box fallback[3]={{0}};
    Id a,b;
    layout_pair(input,answer,cursor,error,fallback,&a,&b);
    Box *u=box(a),*v=box(b);
    int ih=height(u),oh=error?9:height(v);
    int maxin=max(0,u->w-119);
    int maxout=max(0,(error?m*6:v->w)-110);
    int gap=max(2,min(8,VIEW_HEIGHT-2-ih-oh));
    int top=answer?max(1,(VIEW_HEIGHT-ih-oh-gap)/3):max(2,(30-ih)/2);
#ifdef CAS_GIII
    /* A blank line has the same nine-pixel body as an ordinary digit.
       Plain rows have 12-pixel baselines, plus one pixel per separator.
       Only consume history space when the active block reaches the edge. */
    if(!a) ih=9;
    gap=3;
    int demand=ih+(answer?oh+gap:0);
    int room=VIEW_HEIGHT-demand-4;
    scroll->preview=scroll->fit && room>=13?scroll->fit(scroll->preview,room):0;
    top=scroll->preview+2;
    if(demand>VIEW_HEIGHT-4) { top=1; gap=2; }
#endif
    int iy=top+(a?u->up:4);
    int oy=top+ih+gap+(error?4:v->up);
    int sx=0,sy=0,ox=0;
    g.s=input;
    if(cursor>=0) {
        if(a) paint(a,0,iy);
        else g.cy=iy;
        if(!g.hole && cursor==0) { g.cx=0; g.cy=iy; }
        if(!g.hole && cursor==n && n) { g.cx=u->w; g.cy=iy; }
        /* Pan only when the caret reaches a margin. Retain the viewport
           while moving back through a long expression or nested slots. */
        int dx=max(0,g.cx-114),dy=max(0,g.cy+g.ch-(VIEW_HEIGHT-2));
        sx=min(maxin,max(dx,min(scroll->x,max(0,g.cx-5))));
        sy=min(max(0,top+ih+1-VIEW_HEIGHT),max(dy,min(scroll->y,max(0,g.cy-g.ch-1))));
        scroll->x=sx; scroll->y=sy;
        scroll->max_x=maxin; scroll->max_y=max(0,top+ih+1-VIEW_HEIGHT);
    } else {
        scroll->max_x=max(maxin,maxout);
        scroll->max_y=max(0,top+ih+(answer?gap+oh:0)-VIEW_HEIGHT);
        if(scroll->y<0) scroll->y=min(scroll->max_y,max(0,top+ih+gap-1));
        scroll->x=min(scroll->max_x,max(scroll->x,0));
        scroll->y=min(scroll->max_y,max(scroll->y,0));
        sx=min(scroll->x,maxin); ox=min(scroll->x,maxout);
        sy=scroll->y;
    }
    struct dwindow old=dwindow_set((struct dwindow){3,0,125,VIEW_HEIGHT});
    g.ink=true;
    paint(a,5-sx,iy-sy);
    if(cursor>=0) {
        int x=4+g.cx-sx,y=g.cy-sy;
        line(x,y-g.ch,x,y+g.ch);
    }
    if(answer) {
        if(error) label(5-ox,oy-sy,answer,m);
        else {
            int x=max(14,124-v->w)-ox;
            int y=oy-sy;
            /* The sign belongs to the fixed left margin, outside the
               scrolled formula. Do not paint it over the question. */
            int fixed=oy;
            if(scroll->max_y) fixed=oh>=VIEW_HEIGHT?VIEW_HEIGHT/2:
                min(oy,max(4,VIEW_HEIGHT-1-v->down));
            if(top+ih+gap-sy<=fixed-2) equals(4,fixed,approximate);
            g.s=answer;
            dwindow_set((struct dwindow){13,0,125,VIEW_HEIGHT});
            paint(b,x,y);
        }
    }
    dwindow_set(old);
    if(sx) direction(0,iy-sy,-1,0);
    if(maxin>sx) direction(127,iy-sy,1,0);
    int marker=oy-sy;
#ifdef CAS_GIII
    if(v->kind==FLOW) marker=max(4,min(VIEW_HEIGHT-4,marker));
#endif
    if(ox) direction(0,marker,-1,0);
    if(maxout>ox) direction(127,marker,1,0);
    if(sy) direction(125,0,0,-1);
    if(sy<scroll->max_y) direction(125,VIEW_HEIGHT-1,0,1);
    if(g.boxes!=fallback) free(g.boxes);
    g.boxes=NULL;
}

#endif
#ifdef CAS_GIII
/* The baseline belongs to the formula, not to its visible rectangle.
   y is the start of the row in screen coordinates. The body starts
   at y+2, the reverse-video band spans body height + 2. */
static void row_ink(Id id,const char *s,bool result,bool approximate,int y,
                    int sx,bool marked) {
    Box *v=box(id);
    int h=height(v),lo=max(y+1,0),end=min(y+h+3,VIEW_HEIGHT);
    if(end<=lo) return;
    int x=result?max(14,124-v->w):5;
    int cy=y+2+v->up;
    int limit=max(0,v->w-(result?110:119));
    int marker=min(max(cy,lo+3),end-4);
    struct dwindow old=dwindow_set((struct dwindow){3,lo,125,end});
    if(result) {
        /* Pin the sign to its own column and keep it within its row. */
        int eq=h+2>64?32:cy;
        if(end-lo>=7) equals(4,max(lo+3,min(end-4,eq)),approximate);
        dwindow_set((struct dwindow){13,lo,125,end});
    }
    g.s=s; paint(id,x-sx,cy);
    dwindow_set(old);
    if(end-lo>=7) {
        if(sx) direction(0,marker,-1,0);
        if(sx<limit) direction(127,marker,1,0);
    }
    if(marked) drect(0,lo,127,end-1,C_INVERT);
}

/* The last scanline is the separator. Match the clipping contract
   of row_ink for a single oversized answer filling the preview. */
void math_repin(int space,bool approximate) {
    if(space>1) drect(4,0,10,space-2,C_WHITE);
    if(space>=8) equals(4,min(32,space-5),approximate);
}
void math_rule(int y) {
    if((unsigned)y<VIEW_HEIGHT) dline(1,y,126,y,C_BLACK);
}
static void prompt(int y) {
    int b=y+2;
    line(4,b,9,b); line(4,b+8,9,b+8);
    line(4,b,4,b+8); line(9,b,9,b+8);
}
static void release_boxes(Box *fallback) {
    if(g.boxes!=fallback) free(g.boxes);
    g.boxes=NULL;
}
void math_draft(const char *s,int pos,int y,const Scroll *scroll) {
    if(y>=64) return;
    Layout current=g;
    Box fallback[3]={{0}};
    Id a,b;
    if(*s) {
        layout_pair(s,NULL,pos,false,fallback,&a,&b);
        g.ink=true;
        row_ink(a,s,false,false,y,scroll->x,false);
        release_boxes(fallback);
    } else { g.ink=true; prompt(y); }
    g=current;
}
void math_view(const char *input,const char *answer,int cursor,
               bool approximate,bool error,Scroll *scroll) {
    if(answer && !*answer) answer=NULL;
    Box fallback[3]={{0}};
    Id a,b;
    layout_pair(input,answer,cursor,error,fallback,&a,&b);
    Box *u=box(a),*v=box(b);
    int ih=a?height(u):9,oh=error?9:height(v);
    int block=ih+4+(answer?oh+3:0);
    int tail=answer && !error?13:0;
    int room=max(0,64-block-tail);
    int prev=scroll->fit?scroll->fit(scroll->preview,room):0;
    scroll->preview=prev;
    int mx=max(0,u->w-119),my=max(0,block+tail-64);
    int ox=answer?max(0,(error?(int)strlen(answer)*6:v->w)-110):0;
    if(cursor>=0) {
        int cy=2+(a?u->up:4);
        g.s=input;
        if(a) paint(a,0,cy);
        else g.cy=cy;
        if(!g.hole && cursor==0) { g.cx=0; g.cy=cy; }
        if(!g.hole && cursor && !input[cursor]) { g.cx=u->w; g.cy=cy; }
        scroll->x=min(mx,max(max(0,g.cx-114),min(scroll->x,max(0,g.cx-5))));
        scroll->y=min(my,max(max(0,g.cy+g.ch-(error?50:62)),min(scroll->y,max(0,g.cy-g.ch-1))));
    } else {
        scroll->x=min(max(mx,ox),max(scroll->x,0));
        if(scroll->y<0) scroll->y=error?min(my,ih+3):my;
        scroll->y=min(my,max(0,scroll->y));
    }
    scroll->max_x=max(mx,ox); scroll->max_y=my;
    int y=prev-scroll->y;
    scroll->bottom=y+block;
    g.ink=true;
    if(a) row_ink(a,input,false,false,y,min(mx,scroll->x),false);
    if(cursor>=0) {
        int cx=4+g.cx-scroll->x,cy=y+g.cy;
        int lo=max(0,cy-g.ch+g.hole),hi=min(63,cy+g.ch-g.hole);
        struct dwindow old=dwindow_set((struct dwindow){3,0,125,64});
        if(g.hole) dline(cx,cy-g.ch,cx,cy+g.ch,C_BLACK);
        else dline(cx,lo,cx,hi,C_INVERT);
        dwindow_set(old);
        extern void ui_blink(int,int,int);
        ui_blink(cx,lo,hi);
    }
    if(answer) {
        if(error) {
            /* The diagnostic has its own fixed left margin. A tall
               input scrolls behind the last twelve rows, with the
               caret kept entirely in the editable area above. */
            int top=min(52,y+ih+4);
            drect(0,top,127,63,C_WHITE);
            label(5,top+5,answer,strlen(answer));
        } else {
            row_ink(b,answer,true,approximate,y+ih+3,min(ox,scroll->x),false);
            math_rule(y+block-1);
            /* A successful EXE focuses the next line. Its 13 rows
               include the same margins as an empty command at boot.
               A deliberate scroll into the result may hide that line. */
            if(y+block+tail<=VIEW_HEIGHT) {
                int top=y+block+1;
                line(4,top,4,top+10);
                extern void ui_blink(int,int,int);
                ui_blink(4,top,top+10);
            }
        }
    }
    if(scroll->y) direction(125,0,0,-1);
    if(scroll->y<my) direction(125,63,0,1);
    release_boxes(fallback);
}
int math_span(const char *input,const char *answer,int *last) {
    Layout current=g;
    Box fallback[3]={{0}};
    Id a,b;
    layout_pair(input,answer,-1,false,fallback,&a,&b);
    *last=b?height(box(b))+3:0;
    int h=height(box(a))+4+*last;
    release_boxes(fallback);
    g=current;
    return h;
}
bool math_history(const char *input,const char *answer,bool approx,
                  int selected,int top,int room,Scroll *pan,int qx,int ax) {
    Layout current=g;
    Box fallback[3]={{0}};
    Id a,b;
    layout_pair(input,answer,-1,false,fallback,&a,&b);
    int q=height(box(a))+3,h=q+1+(b?height(box(b))+3:0);
    int qlimit=max(0,box(a)->w-119),alimit=max(0,box(b)->w-110);
    if(pan) {
        pan->max_x=selected==1?alimit:qlimit;
        pan->x=min(pan->max_x,max(0,pan->x));
        if(selected==1) ax=pan->x;
        else qx=pan->x;
    }
    g.ink=true;
    row_ink(a,input,false,false,top,min(qlimit,qx),selected==2);
    if(b) row_ink(b,answer,true,approx,top+q,min(alimit,ax),selected==1);
    if(pan && pan->max_y) {
        if(pan->y) direction(125,0,0,-1);
        if(pan->y<pan->max_y) direction(125,63,0,1);
    }
    release_boxes(fallback);
    g=current;
    return h<=room || room>=64;
}
#endif
