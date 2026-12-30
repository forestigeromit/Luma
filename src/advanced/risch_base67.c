/* Real powers with constant base. Never introduce a complex logarithm,
   or silently assume a free parameter is positive. */
#include "qfield.h"

static bool eligible(E f,E x) {
    return op(f)==POW && cas_exact_num(left(f))>0 &&
           !isint(left(f),1) && depends(right(f),x);
}

/* Normalize a rational base to a primitive rational >1 raised to a signed
   integer power. This identifies commensurate exponential generators
   exactly, including reciprocals, without factoring a large integer. */
static int root(int n,int k) {
    if(n==1) return 1;
    int lo=2,hi=n<46340?n:46340;
    while(lo<=hi) {
        int m=(lo+hi)/2;
        int64_t p=1;
        for(int j=0;j<k && p<=n;j++) p*=m;
        if(p==n) return m;
        if(p>n) hi=m-1;
        else lo=m+1;
    }
    return 0;
}
static E rate(E a) {
    if(op(a)==SQRT) return divide(rate(left(a)),integer(2));
    if(op(a)!=NUM) return unary(LOG,a);
    int n=num(a),d=den(a),c=1;
    if(n<d) { n=d; d=num(a); c=-1; }
    for(int j=2;j<=30 && n>=(1<<j);j++) {
        int u=root(n,j);
        if(!u) continue;
        int v=root(d,j);
        if(v) { n=u; d=v; c*=j; j--; }
    }
    return mul(integer(c),unary(LOG,rat(n,d)));
}
static E rewrite(E f,E x) {
    tick();
    int k=op(f);
    if(k<ADD || k>ABS || (k>=EQ && k<=NE)) return f;
    E a=rewrite(left(f),x),b=right(f)?rewrite(right(f),x):0;
    if(k==POW && !depends(a,x) && depends(b,x) && cas_strict_sign(a)>0)
        return unary(EXP,mul(rate(a),b));
    if(a==left(f) && b==right(f)) return f;
    return b?binary(k,a,b):unary(k,a);
}
E risch_power_exp(E f,E x) {
    if(!contains_kind(f,POW) || contains_kind(f,IMAG) || contains_kind(f,REAL)) return 0;
    E g=rewrite(f,x);
    return g!=f && !contains_kind(g,REAL)?g:0;
}

static int degree(const QFrac *a) { return a->p.d>a->q.d?a->p.d:a->q.d; }

/* Decide P a^Q, P,Q in Q(x), a rational >0 other than 1. Put L=log a,
   D=(1/Q') d/dx. Liouville projection requires (D+L)y=R=P/Q'
   with rational y. No pole of y is possible away from those of P,Q
   (use y'+L Q'y=P), so solutions lie in some finite-dimensional space
   with a fixed rational denominator and bounded numerator degree.
   L is transcendental (Hermite-Lindemann); linear elimination therefore
   gives a solution over Q(L) in the same space. Its expansion at L=infinity
   has coefficients R,-DR,D^2 R,..., so these span a finite D-invariant
   space. Every eigenvalue is zero: dlog h=c dQ is impossible for c!=0
   because dQ has a higher-order pole, possibly at infinity. Hence D is
   nilpotent there and R must be a polynomial in Q. Its rational-map degree
   is then a multiple of deg Q and drops by exactly deg Q at each step.
   Only exact violations are obstructions. Exhausted QFrac limits defer. */
static E reduce_power(E p,E t,bool inverse,E x,bool *proved) {
    QFrac q,d,r;
    if(!qf_read(right(t),x,&q) || !degree(&q) || !qf_deriv(&d,&q) ||
       !qf_read(p,x,&r) || !qf_op(&r,DIV,&r,&d)) return 0;
    int k=degree(&q);
    E L=unary(LOG,left(t)),y=integer(0);
    if(inverse) L=neg(L);
    for(int j=1;;j++) {
        int n=degree(&r);
        if(n%k) { *proved=true; return 0; }
        E u=divide(qf_expr(&r,x),cas_pow_int(L,j));
        y=(j&1)?add(y,u):sub(y,u);
        if(!n) return inverse?divide(y,t):mul(y,t);
        if(!qf_deriv(&r,&r) || !qf_op(&r,DIV,&r,&d)) return 0;
        if(degree(&r)!=n-k) { *proved=true; return 0; }
    }
}
/* Isolate a single exponential factor anywhere in the multiplicative
   tree. If another variable power is present the Q(x) check rejects it. */
static E split(E f,E x,E *t,bool *inverse,bool divisor) {
    tick();
    int k=op(f);
    if(eligible(f,x)) {
        *t=f;
        *inverse=divisor;
        return integer(1);
    }
    if(k!=NEG && k!=MUL && k!=DIV) return f;
    E a=split(left(f),x,t,inverse,divisor),b=right(f);
    if(!*t && b) b=split(b,x,t,inverse,divisor!=(k==DIV));
    if(!*t) return f;
    return b?binary(k,a,b):neg(a);
}
E risch_power_poly(E f,E x,bool *proved) {
    E t=0;
    bool inverse=false;
    E p=split(f,x,&t,&inverse,false);
    return t?reduce_power(p,t,inverse,x,proved):0;
}

