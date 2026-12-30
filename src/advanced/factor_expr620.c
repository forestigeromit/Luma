/* Factor expression trees in a formal polynomial ring. Functions and
   repeated additive blocks remain opaque generators. Their independence
   is never assumed: only exact identities survive substitution. */
#include "qfield.h"
#ifdef CAS_GIII
#include <limits.h>
extern E power_factors(int,E,E,bool);
extern int rational_factor(const E *,int,E *);
extern bool cas_primary_split(QPoly *,QPoly *);

#include "factor_form.h"
enum { LIMIT=4096 };
typedef FormalTerm Term;
#define ONE integer(1)
#define ZERO integer(0)

static int gcd(int a,int b)
{
    while(b) { int t=a%b;a=b;b=t; }
    return a;
}
static int degree(const Term *t,E u)
{
    for(int i=0;i<t->len;i++) if(t->a[i].u==u) return t->a[i].n;
    return 0;
}

/* exp(n*u) and positive rational bases raised to n*u represent
   integer powers. Never split a fractional power over a product. */
static bool read_term(Term *t,E f,int n)
{
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==NEG) {
        if(n&1) t->c=neg(t->c);
        return read_term(t,a,n);
    }
    if(k==MUL) return read_term(t,a,n) && read_term(t,b,n);
    if(k==NUM) {
        if(n>31) return false;
        t->c=mul(t->c,cas_pow_int(f,n));
        return op(t->c)==NUM && num(t->c);
    }
    if(k==POW && cas_exact_den(b)==1 && num(b)>0) {
        if(num(b)>LIMIT/n) return false;
        return read_term(t,a,n*num(b));
    }
    if(k==EXP || (k==POW && cas_exact_num(a)>0)) {
        E phase=k==EXP?a:b;
        /* Simplification can turn q*q^u into q^(u+1). */
        if(k==POW && (op(b)==ADD || op(b)==SUB) && cas_exact_den(right(b))==1) {
            int offset=num(right(b));
            if(offset< -30 || offset>30) return false;
            E c=cas_pow_int(a,op(b)==SUB?-offset:offset);
            if(op(c)!=NUM || !read_term(t,c,n)) return false;
            phase=left(b); f=power(a,phase);
        }
        if(op(phase)==MUL && cas_exact_den(left(phase))==1) {
            int m=num(left(phase));
            if(!m || m>LIMIT/n || m< -LIMIT/n) return false;
            E u=right(phase);
            if(m<0) { m=-m;u=neg(u); }
            f=k==EXP?unary(EXP,u):power(a,u);
            n*=m;
        }
    }
    for(int i=0;i<t->len;i++) if(t->a[i].u==f) {
        if(n>LIMIT-t->a[i].n) return false;
        t->a[i].n+=n;
        return true;
    }
    if(t->len==FORM_FACTORS) return false;
    t->a[t->len++]=(FormPower){f,n};
    return true;
}
static bool collect(FormSum *s,E f,bool negative,E sibling)
{
    int k=op(f);
    if((k==ADD || k==SUB) && !(sibling && depends(sibling,f)))
        return collect(s,left(f),negative,right(f)) &&
               collect(s,right(f),negative!=(k==SUB),left(f));
    if(k==NEG) return collect(s,left(f),!negative,sibling);
    if(s->n>=FORM_TERMS) return false;
    Term *t=&s->t[s->n++];
    t->len=0;t->c=integer(negative?-1:1);
    return read_term(t,f,1);
}

/* On a common positive base, rational multiples of one exponent
   lie on an integer lattice. Translate Laurent powers to nonnegative
   indices, retaining the least power as a nonvanishing prefactor. */
static E phase(E f,E *u,E *base)
{
    if(op(f)==EXP) { *base=ONE; *u=left(f); }
    else if(op(f)==POW && cas_exact_num(left(f))>0 && !isint(left(f),1)) {
        *base=left(f); *u=right(f);
    } else return 0;
    E c=ONE;
    for(;;) {
        E a=left(*u),b=right(*u);
        if(op(*u)==NEG) { c=neg(c); *u=a; }
        else if(op(*u)==MUL && op(a)==NUM) { c=mul(c,a); *u=b; }
        else if(op(*u)==DIV && cas_exact_num(b)) { c=divide(c,b); *u=a; }
        else return c;
    }
}
static E exponential(E b,E u) { return isint(b,1)?unary(EXP,u):power(b,u); }
static __attribute__((noinline)) E lattice(FormSum *s)
{
    E base=0,anchor=0;
    int d=1,lo=0,hi=0,exponents[FORM_TERMS];
    for(int pass=0;pass<2;pass++) {
        bool pos=false,negated=false;
        for(int i=0;i<s->n;i++) {
            Term *t=s->t+i;
            int degree=0,len=0;
            for(int j=0;j<t->len;j++) {
                FormPower a=t->a[j];
                E u=0,b=0,r=phase(a.u,&u,&b);
                if(!r || (base && (b!=base || u!=anchor))) {
                    if(pass) t->a[len++]=a;
                    continue;
                }
                if(op(r)!=NUM) return 0;
                base=b;anchor=u;
                if(!pass) {
                    int m=den(r)/gcd(d,den(r));
                    if(m>LIMIT/d) return ONE;
                    d*=m;
                    pos|=num(r)>0;negated|=num(r)<0;
                } else {
                    int64_t n=(int64_t)num(r)*(d/den(r))*a.n;
                    if(n>LIMIT || n< -LIMIT) return 0;
                    degree+=(int)n;
                }
            }
            if(pass) {
                t->len=len;
                exponents[i]=degree;
                if(degree<lo) lo=degree;
                if(degree>hi) hi=degree;
            }
        }
        if(!pass && d==1 && !(pos && negated)) return ONE;
    }
    if(hi-lo>LIMIT) return 0;
    E atom=exponential(base,mul(rat(1,d),anchor));
    for(int i=0;i<s->n;i++) if(exponents[i]!=lo) {
        Term *t=s->t+i;
        if(t->len==FORM_FACTORS) return 0;
        t->a[t->len++]=(FormPower){atom,exponents[i]-lo};
    }
    return lo?exponential(base,mul(rat(lo,d),anchor)):ONE;
}

/* Numerical content and minimum multiplicities over a subset of
   summands. Division only touches rational numbers, never a generator. */
static void common(Term *p,const FormSum *s,unsigned mask)
{
    int g=0,h=1;
    bool first=true;
    for(int i=0;i<s->n;i++) if(mask&(1u<<i)) {
        const Term *t=s->t+i;
        int a=num(t->c),b=den(t->c);
        if(a==INT_MIN) { g=h=1; }
        else g=gcd(g,a<0?-a:a);
        if(h) {
            int d=h/gcd(h,b);
            h=d>INT_MAX/b?0:d*b;
        }
        if(first) { *p=*t;first=false; }
        else for(int j=0;j<p->len;j++) {
            int d=degree(t,p->a[j].u);
            if(d<p->a[j].n) p->a[j].n=d;
        }
    }
    p->c=h?rat(g,h):ONE;
    for(int i=0;i<s->n;i++) if((mask&(1u<<i)) && op(divide(s->t[i].c,p->c))!=NUM) {
        p->c=ONE;break;
    }
}
static void remove_content(Term *t,const Term *p)
{
    t->c=divide(t->c,p->c);
    int j=0;
    for(int i=0;i<t->len;i++) {
        FormPower v=t->a[i];
        v.n-=degree(p,v.u);
        if(v.n) t->a[j++]=v;
    }
    t->len=j;
}
static E monomial(const Term *t,int stride,E c)
{
    for(int i=0;i<t->len;i++) if(t->a[i].n)
        c=mul(c,cas_pow_int(t->a[i].u,t->a[i].n/stride));
    return c;
}
static E sum_expr(const FormSum *s,unsigned mask)
{
    E y=ZERO;
    for(int i=0;i<s->n;i++) if(mask&(1u<<i))
        y=add(y,monomial(&s->t[i],1,s->t[i].c));
    return y;
}

/* Verify a grouping by pairing every residual term, up to exactly
   one common rational ratio. No ordering of the factors is required. */
static bool same_monomial(const Term *a,const Term *b)
{
    if(a->len!=b->len) return false;
    for(int j=0;j<a->len;j++) if(degree(b,a->a[j].u)!=a->a[j].n) return false;
    return true;
}
static __attribute__((noinline)) E group(FormSum *s,unsigned mask,unsigned other)
{
    Term a,b;
    common(&a,s,mask);common(&b,s,other);
    E ratio=0;
    for(int i=0;i<s->n;i++) if(mask&(1u<<i)) {
        tick();
        Term u=s->t[i];
        remove_content(&u,&a);
        int j=0;
        for(;j<s->n;j++) if(other&(1u<<j)) {
            Term v=s->t[j];
            remove_content(&v,&b);
            if(!same_monomial(&u,&v)) continue;
            E r=divide(v.c,u.c);
            if(op(r)!=NUM || (ratio && ratio!=r)) continue;
            ratio=r;other^=1u<<j;
            break;
        }
        if(j==s->n) return 0;
    }
    if(other || !ratio) return 0;
    for(int i=0;i<s->n;i++) if(mask&(1u<<i)) remove_content(s->t+i,&a);
    return mul(add(monomial(&a,1,a.c),monomial(&b,1,mul(b.c,ratio))),sum_expr(s,mask));
}

static E homogeneous(const QPoly *q,E u,E v)
{
    E f=ZERO;
    for(int i=q->d;i>=0;i--) if(!isint(q->c[i],0)) {
        E t=mul(q->c[i],cas_pow_int(u,i));
        f=add(f,mul(t,cas_pow_int(v,q->d-i)));
    }
    return f;
}

/* Factor a homogeneous binary form by dehomogenizing over Q. A
   proposed factor is accepted only after exact coefficient division.
   The restored expression has no division by v, so v=0 stays valid. */
static E split(QPoly *q,E u,E v)
{
    E product=ONE;
    while(q->d>=2) {
        tick();
        if(scratch_available()<2500) return 0;
        QPoly h;
        h.d=rational_factor(q->c,q->d,h.c);
        if(h.d && h.d<q->d) {
            if(!qp_div(q,q,&h)) return 0;
        } else if(!cas_primary_split(q,&h)) break;
        product=mul(product,homogeneous(&h,u,v));
    }
    return isint(product,1)?0:mul(product,homogeneous(q,u,v));
}

static E combine(int opn,E u,E v)
{
    if((op(u)==ADD || op(u)==SUB) && (op(v)==ADD || op(v)==SUB)) {
        E a=left(u),b=op(u)==SUB?neg(right(u)):right(u);
        E c=left(v),d=op(v)==SUB?neg(right(v)):right(v);
        if(a==d || b==c) { E t=c;c=d;d=t; }
        if(a==c || b==d || (op(b)==NUM && op(d)==NUM))
            return add(binary(opn,a,c),binary(opn,b,d));
    }
    return binary(opn,u,v);
}

/* Find terms U^n and V^n at the extremes of a generator's exponent.
   Check every exponent vector against U^j V^(n-j), including all
   generators that appear only in the middle of the sum. */
static __attribute__((noinline)) E substitute(const FormSum *s)
{
    const Term *l=NULL,*h=NULL;
    E key=0;
    int high=0;
    for(int i=0;i<s->n;i++) if(s->t[i].len) { key=s->t[i].a[0].u;break; }
    if(!key) return 0;
    for(int i=0;i<s->n;i++) {
        int j=degree(&s->t[i],key);
        if(!j) l=&s->t[i];
        if(j>high) { high=j;h=&s->t[i]; }
    }
    if(!l || !h) return 0;
    int n=0;
    for(int i=0;i<h->len;i++) {
        if(degree(l,h->a[i].u)) return 0;
        n=gcd(n,h->a[i].n);
    }
    for(int i=0;i<l->len;i++) n=gcd(n,l->a[i].n);
    if(n<2) return 0;
    E u=monomial(h,n,ONE),v=monomial(l,n,ONE);
    if(s->n==2 && (h->c==l->c || h->c==neg(l->c))) {
        bool plus=h->c==l->c;
        if(plus && !(n&(n-1))) return 0;
        if(n>64 && (n&(n-1))) {
            int j=16;
            while(j>1 && (n%j || (plus && !(j&1)))) j--;
            if(j==1) return 0;
            u=cas_pow_int(u,n/j);
            v=cas_pow_int(v,n/j);
            n=j;
        }
        if(n==2) return mul(h->c,mul(combine(SUB,u,v),combine(ADD,u,v)));
        return mul(h->c,power_factors(n,u,v,plus));
    }
    if(n>ROOT_DEG) return 0;
    QPoly q;
    q.d=n;
    for(int i=0;i<=n;i++) q.c[i]=ZERO;
    for(int i=0;i<s->n;i++) {
        const Term *t=s->t+i;
        int j=degree(t,key)*n;
        if(j%high) return 0;
        j/=high;
        int count=(j?h->len:0)+(j<n?l->len:0);
        if(count!=t->len) return 0;
        for(int k=0;k<t->len;k++) {
            E b=t->a[k].u;
            if(n*t->a[k].n!=j*degree(h,b)+(n-j)*degree(l,b)) return 0;
        }
        q.c[j]=add(q.c[j],t->c);
        if(op(q.c[j])!=NUM) return 0;
    }
    if(isint(q.c[n],0) || isint(q.c[0],0)) return 0;
    return split(&q,u,v);
}

static E factor(E f,int depth)
{
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    if(!depth) return 0;
    if(k==MUL || k==NEG || (k==POW && cas_exact_den(b)==1 && num(b)>0)) {
        E p=factor(a,depth-1),q=k==MUL?factor(b,depth-1):0;
        if(!p && !q) return 0;
        return k==NEG?neg(p):binary(k,p?p:a,q?q:b);
    }
    if(k!=ADD && k!=SUB) return 0;
    if(op(a)==DIV && op(b)==DIV && right(a)==right(b)) {
        E p=binary(k,left(a),left(b)),q=factor(p,depth-1);
        return node(DIV,q?q:p,right(a));
    }
    if(scratch_available()<sizeof(FormSum)+2600) return 0;
    int mem=scratch_mark();
    FormSum *s=scratch(sizeof *s);s->n=0;
    E out=0;
    if(collect(s,f,false,0) && s->n>1) {
        unsigned all=(1u<<s->n)-1;
        E front=lattice(s);
        if(!front) { scratch_release(mem);return 0; }
        Term c;
        common(&c,s,all);
        E lead=mul(front,monomial(&c,1,c.c));
        for(int i=0;i<s->n;i++) remove_content(&s->t[i],&c);
        out=substitute(s);
        if(!out && s->n>=4 && !(s->n&1)) {
            for(int i=0;i<s->t[0].len && !out;i++) {
                E x=s->t[0].a[i].u;
                unsigned mask=0;
                for(int j=0;j<s->n;j++) if(degree(&s->t[j],x)) mask|=1u<<j;
                if(mask!=all) out=group(s,mask,all^mask);
            }
        }
        if(!out && s->n>=3) out=cas_split_form(s);
        if(!isint(lead,1)) out=mul(lead,out?out:sum_expr(s,all));
    }
    scratch_release(mem);
    return out;
}

enum { SPECIAL=1, OTHER=2, BLOCK=4 };
static int kinds(E f,E x,int depth,int *budget)
{
    if(depth<=0 || --*budget<0) return -1;
    int k=op(f);
    if(k==VAR) return f==x?0:OTHER;
    if(k==NUM) return 0;
    if(k==PI || k==EULER) return SPECIAL;
    if((k<ADD || k>NEG) && (k<SIN || k>FACT)) return -1;
    E a=left(f),b=right(f);
    int flags=kinds(a,x,depth-1,budget);
    if(b) flags|=kinds(b,x,depth-1,budget);
    if(k>=SIN || (k==POW && (cas_exact_den(b)!=1 || num(b)<=0)) ||
       (k==DIV && op(b)!=NUM)) flags|=SPECIAL;
    if((k==POW || k==MUL) && (op(a)==ADD || op(a)==SUB || op(b)==ADD || op(b)==SUB))
        flags|=BLOCK;
    return flags;
}

E cas_factor_expr620(E f,E x)
{
    int budget=240;
    int flags=kinds(f,x,24,&budget);
    if(flags<0 || (!(flags&SPECIAL) && (!(flags&OTHER) ||
       (!(flags&BLOCK) && depends(f,x))))) return 0;
    /* A pair (x+y)^n and (x-y)^n has a smaller ordinary expansion
       for low n. Leave the existing rational polynomial path intact. */
    if(!(flags&SPECIAL) && (op(f)==ADD || op(f)==SUB)) {
        E a=left(f),b=right(f);
        if(op(a)==POW && op(b)==POW && right(a)==right(b) &&
           cas_exact_num(right(a))<=10 && left(left(a))==left(left(b)) &&
           right(left(a))==right(left(b)) && op(left(a))!=op(left(b))) return 0;
    }
    CasCheckpoint frame=cas_checkpoint();
    E y=factor(f,5);
    if(y && !contains_kind(y,REAL)) return retain_expr(frame.pool,y);
    cas_rewind(frame.mem,frame.pool);
    /* A product of function blocks can already be in factored form. */
    if((flags&SPECIAL) && (op(f)==MUL ||
       (op(f)==POW && cas_exact_num(right(f))>0 && den(right(f))==1))) return f;
    return 0;
}
#endif
