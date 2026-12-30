#include "integrate.h"
#include <stdlib.h>

/* Build a number backwards. 11 characters suffice for any signed int
   including INT_MIN. No signed negation of INT_MIN. */
static char *integer_digits(char *end,unsigned n,unsigned base) {
    do {
        *--end="0123456789abcdef"[n%base];
        n/=base;
    } while(n);
    return end;
}
static char *cas_integer_text(char *end,int n) {
    char *p=integer_digits(end,n<0?0u-(unsigned)n:(unsigned)n,10);
    if(n<0) *--p='-';
    return p;
}
#ifdef TARGET_FX9860G
#include <gint/config.h>
/* Only override dprint for the audited monochrome SDK. A different gint
   or -DLUMA_SYSTEM_DPRINT resolves it from the SDK archive as usual. */
#if GINT_HW_FX && GINT_RENDER_MONO && GINT_HASH == 0xbadbd0f && !defined(LUMA_SYSTEM_DPRINT)
#include <gint/display.h>
#include <stdarg.h>
#include <stdint.h>
/* Supply gint's dprint entry point before its static archive. Luma uses
   %d, %2d, %c. The monochrome gint exception screen also needs %03x
   and %08x. Keep those diagnostics without pulling in stdio. */
void dprint(int x,int y,int fg,const char *fmt,...) {
    char out[512],*p=out,tmp[11],*end=tmp+sizeof tmp;
    bool diagnostic=false;
    va_list ap;
    va_start(ap,fmt);
    while(*fmt && p<out+sizeof out-1) {
        char ch=*fmt++;
        if(ch=='%' && *fmt) {
            char pad=*fmt=='0'?'0':' ';
            if(pad=='0') fmt++;
            int width=(*fmt>='0'&&*fmt<='9')?*fmt++-'0':0;
            if(!*fmt) break;
            ch=*fmt++;
            if(ch=='d'||ch=='x') {
                /* gint passes uint32_t for PC, TEA, TRA and code.
                   Its only decimal argument, TRA, follows PC and
                   has already been shifted right by two. */
                if(ch=='x') diagnostic=true;
                char *a;
                if(diagnostic) {
                    uint32_t v=va_arg(ap,uint32_t);
                    a=integer_digits(end,v,ch=='x'?16:10);
                }
                else a=cas_integer_text(end,va_arg(ap,int));
                while(end-a<width) *--a=pad;
                while(a<end && p<out+sizeof out-1) *p++=*a++;
                continue;
            }
            if(ch=='c') ch=(char)va_arg(ap,int);
            else if(ch!='%') break;
        }
        *p++=ch;
    }
    va_end(ap);
    *p=0;
    dtext(x,y,fg,out);
}
#endif
#endif

typedef struct {
    char *p;
    int rem,cap;
    char **extra;
#ifdef CAS_GIII
    bool compact,precise,binary_sign;
#endif
} Writer;
static bool approximate;
bool cas_approx(void) { return approximate; }
#ifdef CAS_GIII
/* If growing a large string fails, drop the partial output and count
   remaining bytes. A second pass can then reserve exactly one buffer. */
static void ensure(Writer *w,int count) {
    if(w->rem>count) return;
    int len=w->cap-w->rem;
    if(count>=CAS_OUTPUT-len || !w->extra) fail("Output limit");
    int cap=w->cap*2;
    if(cap<len+count+1) cap=len+count+1;
    if(cap>CAS_OUTPUT) cap=CAS_OUTPUT;
    bool first=*w->extra==NULL;
    char *s=realloc(*w->extra,cap);
    if(!s) {
        free(*w->extra);
        *w->extra=NULL;
        w->p=NULL;
        w->cap=CAS_OUTPUT;
        w->rem=CAS_OUTPUT-len;
        return;
    }
    if(first) memcpy(s,w->p-len,len);
    *w->extra=s;
    w->cap=cap;
    w->p=s+len;
    w->rem=cap-len;
}
#endif
static void emit(Writer *w,char c) {
#ifdef CAS_GIII
    /* Only a binary + or - may absorb a following unary minus.
       Parentheses, scientific notation, and endpoint directions are
       emitted normally. The length-only pass makes the same decision. */
    if(w->binary_sign) {
        if(c=='-') {
            if(w->p) w->p[-1]=w->p[-1]=='+'?'-':'+';
            return;
        }
        w->binary_sign=false;
    }
    if(w->rem<=1) ensure(w,1);
    if(!w->p) { w->rem--; return; }
#endif
    if(w->rem<=1) fail("Output limit");
    *w->p++=c;
    w->rem--;
}
static void text(Writer *w,const char *s) {
    while(*s) emit(w,*s++);
}
static void decimal(Writer *w,int n) {
    char s[12];s[11]=0;
    text(w,cas_integer_text(s+11,n));
}
/* Print a standalone factorial exactly without a general-purpose bignum heap. */
static void factorial(Writer *w,int n) {
#ifdef CAS_GIII
    /* Use the largest of the two decimal bases that keeps limb*m+carry
       in uint32_t. No global buffers or 64-bit division in this loop. */
    int mem=scratch_mark(),size=1;
    int step=n<=42949?5:4;
    int cap=CAS_OUTPUT/step+1;
    if(n<=99999 && 5*n/step+1<cap) cap=5*n/step+1;
    uint32_t *a=scratch(cap*sizeof(*a));
    a[0]=1;
    for(int m=2;m<=n;m++) {
        tick();
        uint32_t carry=0;
        for(int i=0;i<size;i++) {
            uint32_t t=a[i]*m+carry;
            if(step==5) { carry=t/100000; a[i]=t%100000; }
            else { carry=t/10000; a[i]=t%10000; }
            if((i&4095)==4095) tick();
        }
        while(carry) {
            if(size==cap) fail("Output limit");
            if(step==5) { a[size++]=carry; break; }
            a[size++]=carry%10000;
            carry/=10000;
        }
    }
    int digits=step*(size-1)+1;
    for(uint32_t top=a[size-1];top>=10;top/=10) digits++;
    ensure(w,digits);
    decimal(w,a[--size]);
    while(size) {
        unsigned v=a[--size];
        char buf[5];
        for(int i=step-1;i>=0;i--) { buf[i]='0'+v%10; v/=10; }
        for(int i=0;i<step;i++) emit(w,buf[i]);
    }
    scratch_release(mem);
#else
    uint8_t b[310]={1};
    int size=1;
    for(int m=2;m<=n;m++) {
        int c=0;
        for(int i=0;i<size;i++) { c+=m*b[i]; b[i]=c%10; c/=10; }
        while(c) { b[size++]=c%10; c/=10; }
    }
    while(size) emit(w,'0'+b[--size]);
#endif
}
#ifdef CAS_GIII
static E shown_degrees(E a) {
    E turn=integer(180),p=cas_pi();
    if(op(a)==MUL) {
        E t=left(a),u=right(a);
        if((op(t)==NUM || op(t)==REAL) && op(u)==MUL && left(u)==p)
            return mul(mul(turn,t),right(u));
        if(t==p && op(u)==DIV && op(right(u))==NUM && !isint(right(u),0))
            return right(u)==turn?left(u):divide(left(u),divide(right(u),turn));
    }
    return mul(turn,divide(a,p));
}
#endif
#ifdef CAS_GIII
static void write_expr(Writer *,E,int);
/* A coefficient represented in decimal limbs is a single number on
   screen. Check every link before emitting any part of the integer. */
static __attribute__((noinline)) bool decimal_chain(Writer *w,E e) {
    E limbs[28];
    int n=cas_chunks712(e,limbs);
    if(n) {
        int first=n-1;
        while(n) {
            int64_t t=cas_chunk_value(e,limbs,--n);
            char out[16];
            int k=0;
            do { out[k++]='0'+t%10; t/=10; } while(t || (n!=first && k<16));
            while(k) emit(w,out[--k]);
        }
        return true;
    }
    return false;
}
static void write_extrema(Writer *w,E f,int k) {
    if(op(f)!=k) { write_expr(w,f,0); return; }
    tick();
    write_extrema(w,left(f),k);
    emit(w,',');
    write_extrema(w,right(f),k);
}
#endif
static void write_expr(Writer *w,E e,int min) {
    tick();
    int k=op(e), p=prec(k);
    E a=left(e),b=right(e);
#ifdef CAS_GIII
    if((k==BIGLIT || (k==ADD && op(a)==MUL && op(right(a))==WIDE) ||
        (k==MUL && op(b)==WIDE)) && decimal_chain(w,e)) return;
#endif
    if(k==NUM && den(e)!=1) p=3;
    else if((k==NUM || k==REAL) && scalar(e)<0) p=4;
    if(p<min) emit(w,'(');
#ifdef CAS_GIII
    if(k==WIDE) {
        int64_t n=num64(e);
        if(n<0) {
            if(min>4) emit(w,'(');
            emit(w,'-'); n=-n;
        }
        char digits[20]; int i=0;
        do { digits[i++]='0'+n%10; n/=10; } while(n);
        while(i) emit(w,digits[--i]);
        if(num64(e)<0 && min>4) emit(w,')');
        return;
    }
#endif
    if(k==NUM) {
        decimal(w,num(e));
        if(den(e)!=1) { emit(w,'/'); decimal(w,den(e)); }
    } else if(k==REAL) {
        approximate=true;
        char s[24];
#ifdef CAS_GIII
        if(w->precise) cas_integral_decimal(s,scalar(e));
        else
#endif
        cas_decimal(s,scalar(e));
        text(w,s);
    } else if(k==VAR) {
        char c=letter(e);
        emit(w,c=='e'?'E':c=='i'?'I':c);
    }
#ifdef CAS_GIII
    else if(k==MIN_FN || k==MAX_FN) {
        text(w,op_name(k)); emit(w,'(');
        write_extrema(w,e,k);
        emit(w,')');
    }
    else if(k==SOLUTION_TABLE || k==GAMMA_UPPER || k==GAMMA_STAR || k==PSI720) {
        text(w,op_name(k)); emit(w,'('); write_expr(w,a,0); emit(w,','); write_expr(w,b,0); emit(w,')');
    }
    else if(k==SUBSCRIPT) {
        write_expr(w,a,7); emit(w,'['); write_expr(w,b,0); emit(w,']');
    }
    else if(k==DIRAC || k==STEP) {
        text(w,op_name(k)); emit(w,'('); write_expr(w,a,0);
        if(k==DIRAC && !isint(b,0)) { emit(w,','); write_expr(w,b,0); }
        emit(w,')');
    }
    else if(k==EULERG || k==NO_DIAG || k==DIVERGES || k==NO_REAL || k==NO_SOLUTION) text(w,op_name(k));
    else if((k>=ERF_FN && k<=ZETA_FN) || (k>=CONJ_FN && k<=IM_FN)) {
        text(w,op_name(k)); emit(w,'(');
        write_expr(w,a,0); emit(w,')');
    }
#endif
    else if(k>=PI && k<=INF) text(w,op_name(k));
    else if(k==NEG) { emit(w,'-'); write_expr(w,a,4); }
#ifdef CAS_GIII
    /* Undo the input scaling when an answer is shown or copied. An
       internally generated angle has no such factor, so its displayed
       expression must explicitly change units when pasted back. */
    else if(k==MUL && isint(a,180) && op(b)==DIV && op(right(b))==PI &&
            op(left(b))>=ASIN && op(left(b))<=ATAN && cas_degrees()) {
        text(w,op_name(op(left(b)))); emit(w,'(');
        write_expr(w,left(left(b)),0); emit(w,')');
    } else if(k>=SIN && k<=TAN && cas_degrees()) {
        int saved=mark();
        text(w,op_name(k)); emit(w,'(');
        write_expr(w,shown_degrees(a),0);
        emit(w,')');
        rewind_pool(saved);
    } else if(k>=ASIN && k<=ATAN && cas_degrees()) {
        text(w,"(pi*"); text(w,op_name(k)); emit(w,'(');
        write_expr(w,a,0); text(w,")/180)");
    }
#endif
    else if(k>=ADD && k<=NE) {
        write_expr(w,a,p+(k==POW));
        text(w,op_name(k));
        bool wrap=k==DIV || k==SUB || (k==MUL && op(b)==DIV);
#ifdef CAS_GIII
        /* Finite wave sums are read back by matching their signed
           coefficient trees. Preserve their internal grouping. */
        w->binary_sign=!w->compact && (k==ADD || k==SUB);
        /* L - sum(...) must remain a single subtree on re-entry.
           Otherwise the parser associates (a + L) - sum(...). */
        if(k==ADD && op(b)==SUB && op(left(b))==POLE_TRACE) wrap=true;
#endif
        write_expr(w,b,p+wrap);
#ifdef CAS_GIII
    } else if(k==SUM_MOMENT || k==RAY_VALUE) {
        write_expr(w,a,min);
    } else if(k==ALG_ROOT) {
        text(w,"rootof("); write_expr(w,a,0); emit(w,',');
        decimal(w,abs(num(left(b)))); emit(w,')');
    } else if(k==POLE_TRACE) {
        text(w,"rootsum(");
        write_expr(w,left(b),0); emit(w,','); write_expr(w,a,0);
        for(E p=right(b);p;p=right(p)) { emit(w,','); write_expr(w,left(p),0); }
        emit(w,')');
    } else if(k==FINITE_SUM || k==FINITE_PRODUCT) {
        bool old=w->compact;
        w->compact=true;
        text(w,k==FINITE_SUM?"sum(":"prod(");
        write_expr(w,a,0); emit(w,',');
        write_expr(w,left(b),0); emit(w,',');
        write_expr(w,left(right(b)),0); emit(w,',');
        write_expr(w,right(right(b)),0); emit(w,')');
        w->compact=old;
#endif
    } else if(k==ROOTSUM) {
        text(w,"rootsum(");
        write_expr(w,left(b),0); emit(w,',');
        E q=right(b);
        write_expr(w,op(q)==PAIR?left(q):q,0); emit(w,',');
        write_expr(w,a,0); emit(w,')');
    } else if(k==LIST) {
        emit(w,'[');
        for(E t=e;t;t=right(t)) {
            if(t!=e) emit(w,',');
            write_expr(w,left(t),0);
        }
        emit(w,']');
#ifdef CAS_GIII
    } else if(k==FACT && !w->compact && (op(a)==NUM || op(a)==REAL || op(a)==WIDE)) {
        /* Each factor from 100 on contributes at least two digits.
           Bound the conversion before narrowing to the limb loop's int. */
        if(scalar(a)>CAS_OUTPUT/2+99) fail("Output limit");
#else
    } else if(k==FACT && (op(a)==NUM || op(a)==REAL)) {
#endif
        factorial(w,(int)scalar(a));
    } else if(k==FACT) {
        write_expr(w,a,6);
        emit(w,'!');
    } else if(k>=SIN && k<=PIECE) {
        text(w,op_name(k)); emit(w,'(');
        write_expr(w,a,0);
        if(k==PIECE) {
            emit(w,','); write_expr(w,left(b),0);
            emit(w,','); write_expr(w,right(b),0);
        }
        emit(w,')');
    } else fail("Empty result");
    if(p<min) emit(w,')');
}
void render_text(E e,char *out,int size,char **extra) {
    approximate=false;
    Writer w={.p=out,.rem=size,.cap=size,.extra=extra};
#ifdef CAS_GIII
    w.precise=cas_integral_digits && (op(e)==REAL ||
             (contains_kind(e,IMAG) && !contains_kind(e,VAR)));
#endif
    write_expr(&w,e,0);
#ifdef CAS_GIII
    if(!w.p) {
        int n=w.cap-w.rem+1;
        *extra=malloc(n);
        if(!*extra) fail("Output memory");
        w=(Writer){.p=*extra,.rem=n,.cap=n,.precise=w.precise};
        write_expr(&w,e,0);
    }
#endif
    *w.p=0;
}
void render_expr(E e,char *out,int size) {
    render_text(e,out,size,NULL);
}

#ifdef CAS_GIII
typedef struct { const char *input; char *text; const char *saved,*shown; } AnswerView;
static void render_alternate(void *context) {
    AnswerView *v=context;
    E f=v->saved?parse_saved_answer(v->saved):cas_answer();
    /* The live register keeps a compact trace for exact operations.
       Display the same constants as when selecting its saved expansion. */
    if(!v->saved && contains_kind(f,ROOTSUM))
        f=parse_saved_answer(v->shown);
    E other=cas_other_form(f,v->input);
    if(!other || other==f) return;
    v->text=malloc(32);
    if(v->text) render_text(cas_case_view(other),v->text,32,&v->text);
}
/* This runs inside the engine's usual cancellation and allocation
   guard. Nothing materialized for the display is pinned in Ans. */
static char *alternate(const char *input,const char *answer,const char *saved,
                       bool angle,bool precise,bool *decimal) {
    if(!strcmp(input,"clear()")) return NULL;
    AnswerView v={input,NULL,saved,answer};
    char err[2];
    bool before=approximate,digits=cas_integral_digits,prior=cas_degrees();
    if(saved) {
        cas_set_units(angle,cas_fourier_mode(),cas_dft_mode());
        cas_integral_digits=precise;
    }
    bool ok=cas_task(render_alternate,&v,err,sizeof err);
    if(saved) cas_set_units(prior,cas_fourier_mode(),cas_dft_mode());
    cas_integral_digits=digits;
    *decimal=approximate;
    approximate=before;
    if(!ok || (v.text && !strcmp(v.text,answer))) {
        free(v.text);
        return NULL;
    }
    return v.text;
}
char *cas_answer_view(const char *input,const char *answer,bool *decimal) {
    return alternate(input,answer,NULL,false,false,decimal);
}
char *cas_history_view(const char *input,const char *answer,bool angle,bool precise,bool *decimal) {
    return alternate(input,answer,answer,angle,precise,decimal);
}
#endif
