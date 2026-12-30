/* Real improper integrals of (d+e*x^2)/(a*x^4+b*x^2+c).
   Keep all exceptional parameter loci, including cancellation at a
   real root. No principal values are taken. */
#include "integrate.h"
#ifdef CAS_GIII
#define Z integer(0)
#define BAD node(DIVERGES,0,0)
static E mag(E u) { return unary(ABS,u); }
static E rootmag(E u) { return unary(SQRT,mag(u)); }
static E sq(E u) { return power(u,integer(2)); }
static E ifzero(E u,E yes,E no) { return piece(node(EQ,u,Z),yes,no); }
static E scale(E m,E weight,E bottom)
{
    E p=mul(m,weight);
    if(op(p)==DIV && isint(right(p),2))
        return divide(left(p),mul(integer(2),bottom));
    return divide(p,bottom);
}
static E signum(E u)
{
    int s=cas_strict_sign(u);
    return s?integer(s):divide(u,mag(u)); /* only on the nonzero branch */
}
static bool possible(E v) { return !cas_strict_sign(v); }

/* The quadratic case at a=0 needs e=0 for decay at infinity.
   At c=0 the factor x^2 must first cancel at the origin (d=0). */
static E quadratic(E m,E p,E q,E top,E other)
{
    E pq=mul(p,q);
    if(!possible(other) || isint(pq,0) || cas_strict_sign(pq)<0) return BAD;
    E value=scale(m,mul(top,signum(p)),rootmag(pq));
    return ifzero(other,piece(node(GT,pq,Z),value,BAD),BAD);
}

/* For ac>0 set s=sign(a) and scale x=(c/a)^(1/4) y. The moments
   with numerators 1 and y^2 coincide by inversion. For their sum,
   u=y-1/y reduces the integral to a Cauchy kernel. If the width
   vanishes we have a repeated positive root in x^2; below it two
   positive roots. A nonzero linear numerator cannot cancel both. */
static E same_sign(E m,E a,E b,E c,E ac,E d,E e)
{
    E s=signum(a),linear=mul(s,b),edge=mul(integer(2),rootmag(ac));
    E width=add(linear,edge);
    if(isint(width,0) || numeric(width,0,0)<=0) return BAD;
    E weight=add(divide(d,rootmag(c)),divide(e,rootmag(a)));
    E value=scale(m,mul(s,weight),unary(SQRT,width));
    return piece(node(GT,linear,neg(edge)),value,BAD);
}

/* Opposite signs imply exactly one positive root in z=x^2.
   It is removable precisely when -d/e>0 and Q(-d/e)=0. The
   remaining denominator is a*(x^2+c*e/(a*d)), with c*e/(a*d)>0. */
static E unlike_sign(E m,E a,E b,E c,E ac,E d,E e)
{
    E de=mul(d,e);
    if(isint(de,0) || cas_strict_sign(de)>0) return BAD;
    E resultant=sub(add(mul(a,sq(d)),mul(c,sq(e))),mul(b,de));
    if(!possible(resultant)) return BAD;
    E top=mul(mul(signum(a),e),mag(d));
    E value=scale(m,top,rootmag(mul(ac,de)));
    return piece(node(LT,de,Z),ifzero(resultant,value,BAD),BAD);
}

static E evaluate(E m,E a,E b,E c,E d,E e)
{
    E ac=mul(a,c),out=BAD;
    bool lead=possible(a),tail=possible(c);
    if(!isint(ac,0)) {
        int s=cas_strict_sign(ac);
        E positive=s<0?BAD:same_sign(m,a,b,c,ac,d,e);
        E negative=s>0?BAD:unlike_sign(m,a,b,c,ac,d,e);
        out=piece(node(GT,ac,Z),positive,negative);
    }
    if(tail) out=ifzero(c,quadratic(m,a,b,e,d),out);
    if(lead) out=ifzero(a,quadratic(m,b,c,d,e),out);
    if(possible(d) && possible(e)) out=ifzero(add(mag(d),mag(e)),Z,out);
    if(lead && tail && possible(b))
        out=ifzero(add(add(mag(a),mag(b)),mag(c)),node(NO_REAL,0,0),out);
    return out;
}

E cas_quartic620(E f,E x,E lo,E hi)
{
    bool left_ray=op(lo)==NEG && op(left(lo))==INF,right_ray=op(hi)==INF;
    if((!left_ray && !isint(lo,0)) || (!right_ray && !isint(hi,0)) ||
       (!left_ray && !right_ray)) return 0;
    bool negative=op(f)==NEG;
    E r=negative?left(f):f,factor=integer(1);
    if(op(r)==MUL) {
        factor=left(r); r=right(r);
        if(op(r)!=DIV && !(op(r)==POW && isint(right(r),-1))) {
            E t=r;r=factor;factor=t;
        }
    }
    E p=left(r),q=right(r);
    if(op(r)==POW && isint(q,-1)) { q=p;p=integer(1); }
    else if(op(r)!=DIV) return 0;
    int n=polynomial_order(p,x),h=polynomial_order(factor,x);
    if(n<0 || n>2 || h<0 || h>2-n || polynomial_order(q,x)!=4 ||
       !cas_sum_parameters(f,x) || contains_kind(f,IMAG) || contains_kind(f,INF) ||
       contains_kind(f,PIECE) || cas_has_signal(f)) return 0;
    CasCheckpoint frame=cas_checkpoint();
    p=mul(factor,p);
    int k;
    E *u=cas_dense_poly(p,x,&n),*v=cas_dense_poly(q,x,&k);
    if((n && !isint(u[1],0)) || k!=4 || !isint(v[1],0) || !isint(v[3],0)) {
        cas_rewind(frame.mem,frame.pool);
        return 0;
    }
    E a=v[4],b=v[2],c=v[0],d=u[0],e=n==2?u[2]:Z;
    scratch_release(frame.mem);
    E value=0;
    /* Preserve previously supported binomial Mellin integrals and
       their signed infinite endpoints. */
    if(isint(b,0)) value=cas_param_tail(negative?left(f):f,x,lo,hi);
    if(!value) {
        E m=left_ray && right_ray?cas_pi():divide(cas_pi(),integer(2));
        value=evaluate(m,a,b,c,d,e);
    }
    if(op(value)==NO_REAL || op(value)==DIVERGES) return cas_branch_error(op(value));
    return retain_expr(frame.pool,negative?neg(value):value);
}
#endif
