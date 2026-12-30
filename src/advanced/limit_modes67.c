/* t -> 0+, Y=1/t. A rational phase splits uniquely as
   P(Y) + c + h(t), P(0)=h(0)=0, with h analytic at zero.
   Collect the finite singular and constant terms of the amplitude
   times exp(i*h); this also handles phases that approach one another. */
#include "qfield.h"
#include "wave.h"

enum { ORDER=9 };
typedef struct { E re[ORDER],im[ORDER],p,c; } Term;
static E z(void) { return integer(0); }

/* No cancelled branch or undefined denominator can be used as evidence
   of oscillation. Rational denominators must be nonzero as functions. */
static __attribute__((noinline)) bool rational(E f,E x,bool nonzero) {
    QFrac q;
    return qf_read(f,x,&q) && (!nonzero || !qp_zero(&q.p));
}
static bool admissible(E f,E x) {
    tick();
    int k=op(f);
    if(k==NUM || k==PI || f==x) return true;
    E a=left(f),b=right(f);
    if(k==SIN || k==COS) return admissible(a,x) && !contains_kind(a,SIN) && !contains_kind(a,COS);
    if(k==POW) return cas_exact_den(b)==1 &&
        (num(b)>0?admissible(a,x):rational(a,x,true));
    if(k==NEG) return admissible(a,x);
    if(k==DIV) return rational(b,x,true) && admissible(a,x);
    return k>=ADD && k<=MUL && admissible(a,x) && admissible(b,x);
}

/* Coefficients from t^-lo to t^hi. Division is by a power series
   with a nonzero constant term after extracting the pole. */
static bool coefficients(E f,E x,E *out,int lo,int hi) {
    QFrac q;
    if(!qf_read(f,x,&q)) return false;
    int d=0;
    while(d<q.q.d && !num(q.q.c[d])) d++;
    if(d>lo || !num(q.q.c[d])) return false;
    for(int i=-lo;i<=hi;i++) {
        E a=qp_at(&q.p,d+i);
        for(int j=1;d+j<=q.q.d && j<=i+lo;j++) {
            E t=mul(q.q.c[d+j],out[i-j]);
            if(op(t)!=NUM || op(a=sub(a,t))!=NUM) return false;
        }
        if(op(out[i]=divide(a,q.q.c[d]))!=NUM) return false;
    }
    return true;
}
static E sum(E a,E b,E c) {
    if(!a || !b || !c) return 0;
    E m=mul(b,c);
    return op(m)==NUM && op(a=add(a,m))==NUM?a:0;
}
static __attribute__((noinline)) bool collect(Term *t,int *n,Mode m,E x) {
    E h[ROOT_DEG+ORDER],*u=h+ROOT_DEG,a[ORDER],b[ORDER];
    if(!isint(m.v,0) || !coefficients(m.a,x,a+ORDER-1,ORDER-1,0) ||
       !coefficients(m.b,x,b+ORDER-1,ORDER-1,0)) return false;
    /* Compute h only through the actual pole order. Otherwise a
       coefficient too large to store at an irrelevant order could
       defeat a proof involving only the constant term. */
    int first=0;
    while(first<ORDER && !num(a[first]) && !num(b[first])) first++;
    if(first==ORDER) return true;
    if(!coefficients(m.u,x,u,ROOT_DEG,ORDER-1-first)) return false;
    /* A canonical handle for P; x here is a formal indeterminate. */
    QPoly p;
    p.d=ROOT_DEG; p.c[0]=z();
    for(int j=1;j<=p.d;j++) p.c[j]=u[-j];
    E key=qp_expr(&p,x);
    int i=0;
    while(i<*n && (t[i].p!=key || t[i].c!=u[0])) i++;
    t+=i;
    if(i==*n) {
        (*n)++;
        t->p=key; t->c=u[0];
        for(int j=0;j<ORDER;j++) t->re[j]=t->im[j]=z();
    }
    /* E'=i*h'*E, E(0)=1. Keep both components rational throughout. */
    E re[ORDER],im[ORDER];
    for(int j=0;j<ORDER-first;j++) {
        E r=integer(!j),s=z();
        for(int k=1;k<=j;k++) {
            E v=mul(u[k],rat(k,j));
            if(op(v)!=NUM) return false;
            r=sum(r,neg(v),im[j-k]);
            s=sum(s,v,re[j-k]);
        }
        if(!r || !s) return false;
        re[j]=r; im[j]=s;
        for(int k=j+first;k<ORDER;k++) {
            t->re[k]=sum(sum(t->re[k],r,a[k-j]),neg(s),b[k-j]);
            t->im[k]=sum(sum(t->im[k],s,a[k-j]),r,b[k-j]);
            if(!t->re[k] || !t->im[k]) return false;
        }
    }
    return true;
}
static E decide(E f,E x) {
    if(!admissible(f,x)) return 0;
    if(contains_kind(f,PI)) {
        extern E risch_periodic65(E,E);
        f=risch_periodic65(f,x);
        if(!f) return 0;
        if(op(f)==NUM) return f;
    }
    Series *s=curve_expand(f);
    if(!s) return 0;
    if(!s->n) return z();
    Term *terms=scratch_try(s->n*sizeof *terms);
    if(!terms) return 0;
    int n=0;
    for(int i=0;i<s->n;i++) if(!collect(terms,&n,s->t[i],x)) return 0;
    /* For distinct polynomials P the modes exp(i*P(Y)) are orthogonal
       in the limiting interval average (integration by parts). Distinct
       rational shifts cannot cancel over Q(i), by Lindemann-Weierstrass.
       Thus any moving mode has positive limiting variance. At a growing
       scale a zero-mean real leading sum also takes BOTH signs bounded
       away from zero: otherwise its boundedness forces mean square zero. */
    for(int j=0;j<ORDER;j++) {
        bool wave=false,mean=false;
        E value=z();
        for(int i=0;i<n;i++) {
            Term *t=terms+i;
            E r=t->re[j],b=t->im[j];
            if(!num(r) && !num(b)) continue;
            if(!isint(t->p,0)) { wave=true; continue; }
            mean=true;
            E c=t->c;
            if(num(c)<0) { c=neg(c); b=neg(b); }
            value=add(value,sub(mul(r,unary(COS,c)),mul(b,unary(SIN,c))));
        }
        if(wave && (!mean || j==ORDER-1)) return fail("No limit");
        if(wave) return 0;
        if(j==ORDER-1) return value;
        if(mean) {
            if(op(value)!=NUM || !num(value)) return 0;
            E inf=node(INF,0,0);
            return num(value)<0?neg(inf):inf;
        }
    }
    return 0;
}
E limit_modes67(E f,E x) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    /* A continuous real function with no extended limit cannot gain
       one under exp or abs (use the intermediate value theorem for
       abs). The same holds for a nonzero constant divided by it:
       isolated zeros can be approached from within the domain. */
    int k=op(f);
    bool reciprocal=k==DIV && op(left(f))==NUM && num(left(f));
    E y=decide(reciprocal?right(f):k==ABS || k==EXP?left(f):f,x);
    if(y && reciprocal) y=isint(y,0)?0:divide(left(f),y);
    if(y && (k==EXP || k==ABS)) y=unary(k,y);
    scratch_release(mem);
    return retain_expr(saved,y);
}
