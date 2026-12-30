/* Real finite intervals with affine numerator and a moving quadratic.
   Substitution must not turn a pole test into a principal value. */
#include "integrate.h"

/* Only real coefficients defined for all finite assignments. In particular
   the branches below cannot conceal a free parameter in a denominator. */
static bool regular(E f) {
    tick();
    int k=op(f);
    if(k<ADD) return k==NUM || k==VAR || k==PI || k==EULER;
    E a=left(f),b=right(f);
    if(k==DIV) return op(b)==NUM && num(b) && regular(a);
    if(k==POW) return cas_exact_den(b)==1 && num(b)>0 && regular(a);
    if(k==NEG || k==ABS) return regular(a);
    return (k==ADD || k==SUB || k==MUL) && regular(a) && regular(b);
}

/* 1 = nonnegative, 2 = strictly positive, 0 = unknown. */
static int lower(E f) {
    int k=op(f);
    if(k==NUM) return num(f)>0?2:!num(f);
    if(k==ABS || (k==POW && cas_exact_den(right(f))==1 &&
       num(right(f))>0 && !(num(right(f))&1))) return 1;
    if(k!=ADD && k!=MUL) return 0;
    int a=lower(left(f)),b=lower(right(f));
    if(!a || !b) return 0;
    return k==ADD?(a>b?a:b):(a<b?a:b);
}
static E test(E a,int k,E yes,E no) {
    return piece(node(k,a,integer(0)),yes,no);
}
static E ratio(E u,E v) {
    if(u==v) return integer(0);
    return node(LOG,isint(u,0)?node(DIV,v,u):divide(v,u),0);
}

/* The order of the two roots is immaterial. A signed square root
   preserves exact cancellations both for w^2 and -w^2. */
static E root(E t) {
    return op(t)==POW && isint(right(t),2)?left(t):unary(SQRT,t);
}
static E either_zero(E m,E n,E bad) {
    return test(m,EQ,test(n,EQ,integer(0),bad),bad);
}

/* A log term with pole y=0. A vanishing residue removes just this
   pole, even at an endpoint. The other log still needs its own check. */
static E single(E u,E v,E residue,E scale,E removed,E bad) {
    E z=integer(0);
    if(residue==z) return z;
    E failpole=test(residue,EQ,removed,bad);
    if(u==z || v==z) return failpole;
    return test(mul(u,v),GT,mul(divide(residue,scale),ratio(u,v)),failpole);
}
static E two_roots(E u,E v,E m,E n,E d,E bad) {
    E r=root(neg(d)),p=mul(m,r),s=cas_scale(2,r);
    /* A close rational convergent can round to the same binary64
       value as a radical. Independently require the original rational
       numerator root to satisfy the quadratic as well. */
    E removed=integer(0);
    if(contains_kind(r,SQRT) && !isint(m,0) && !isint(n,0)) {
        E residual=add(mul(n,n),mul(d,mul(m,m)));
        removed=test(residual,EQ,removed,bad);
    }
    E a=single(sub(u,r),sub(v,r),add(p,n),s,removed,bad);
    E b=single(add(u,r),add(v,r),sub(p,n),s,removed,bad);
    if(a==bad || b==bad) return bad;
    return add(a,b);
}
static E repeated(E u,E v,E m,E n,E bad) {
    E check=either_zero(m,n,bad);
    if(isint(u,0) || isint(v,0)) return check;
    E one=integer(1);
    E delta=sub(node(DIV,one,u),node(DIV,one,v));
    return test(mul(u,v),GT,add(mul(m,ratio(u,v)),mul(n,delta)),check);
}
static E no_roots(E u,E v,E m,E n,E d) {
    E a=add(mul(u,u),d),b=add(mul(v,v),d),two=integer(2);
    E y=mul(divide(m,two),ratio(a,b));
    if(isint(n,0)) return y;
    /* For d=w^2 both arctangents can use signed w, since atan is odd. */
    E r=root(d);
    E delta=sub(unary(ATAN,divide(v,r)),unary(ATAN,divide(u,r)));
    return add(y,mul(divide(n,r),delta));
}

/* Avoid creating spurious discriminant branches when a completed
   square is followed by several additional constants. Remove exactly
   one term from c, keeping the other summands in their original order. */
static E remove_center(E a,E c,E target) {
    if(mul(a,c)==target) return integer(0);
    int k=op(c);
    if(k!=ADD && k!=SUB) return 0;
    E x=left(c),y=right(c),r=remove_center(a,x,target);
    if(r) return k==ADD?add(r,y):sub(r,y);
    r=remove_center(a,y,k==ADD?target:neg(target));
    return !r?0:k==ADD?add(x,r):sub(x,r);
}

/* y=a*x+b/2, d=a*c-b^2/4. With n=a*B-A*b/2 the new integrand
   is (A*y+n)/(a*(y^2+d)). No parameter division enters a pole test. */
static E quadratic(E l,E h,E A,E B,E a,E b,E c,E bad) {
    E k=divide(b,integer(2)),center=mul(k,k);
    E rest=isint(k,0)?c:remove_center(a,c,center);
    E d=rest?mul(a,rest):sub(mul(a,c),center);
    E u=add(mul(a,l),k),v=add(mul(a,h),k),n=sub(mul(a,B),mul(A,k));
    if(contains_kind(d,REAL) || contains_kind(n,REAL)) return 0;
    int pos=lower(d),negated=lower(neg(d));
    E y;
    if(pos==2) y=no_roots(u,v,A,n,d);
    else if(negated==2) y=two_roots(u,v,A,n,d,bad);
    else {
        y=repeated(u,v,A,n,bad);
        if(!isint(d,0)) {
            if(!pos) y=test(d,LT,two_roots(u,v,A,n,d,bad),y);
            if(!negated) y=test(d,GT,no_roots(u,v,A,n,d),y);
        }
    }
    return y==bad?bad:divide(y,a);
}

/* Degeneration to a linear, constant or identically zero denominator. */
static E linear(E l,E h,E A,E B,E b,E c,E bad) {
    E span=sub(h,l),out=node(NO_REAL,0,0);
    if(!isint(c,0)) {
        E mean=add(B,mul(A,divide(add(l,h),integer(2))));
        out=test(c,NE,divide(mul(span,mean),c),out);
    }
    if(isint(b,0)) return out;
    E u=add(mul(b,l),c),v=add(mul(b,h),c);
    E log=single(u,v,sub(mul(B,b),mul(A,c)),mul(b,b),integer(0),bad);
    E value=log==bad?bad:add(mul(divide(A,b),span),log);
    return test(b,NE,value,out);
}
static bool reciprocal(E e) {
    return op(e)==POW && isint(right(e),-1);
}
E cas_moving_quad711(E f,E x,E l,E h) {
    E p0=left(f),q0=right(f);
    if(reciprocal(f)) { q0=p0; p0=integer(1); }
    else if(op(f)==MUL && reciprocal(q0)) q0=left(q0);
    else if(op(f)==MUL && reciprocal(p0)) { E t=left(p0); p0=q0; q0=t; }
    else if(op(f)!=DIV) return 0;
    if(!regular(p0) || !regular(q0) || !regular(l) || !regular(h) ||
       polynomial_order(q0,x)!=2) return 0;
    int n=polynomial_order(p0,x);
    if(n<0 || n>1) return 0;
    CasCheckpoint cp=cas_checkpoint();
    E *p=cas_dense_poly(p0,x,&n),A=n?p[1]:integer(0),B=p[0];
    E *q=cas_dense_poly(q0,x,&n);
    E a=n==2?q[2]:integer(0),b=n?q[1]:integer(0),c=q[0];
    E bad=node(DIVERGES,0,0),y=0;
    /* Only the pole branch needs to distinguish zero width. At a regular
       coincident endpoint keep the analytic formula for differentiation. */
    if(!cas_strict_sign(subst(q0,x,l)) && !cas_strict_sign(subst(q0,x,h)))
        bad=piece(node(EQ,l,h),integer(0),bad);
    if(!isint(a,0)) y=quadratic(l,h,A,B,a,b,c,bad);
    if(y && !cas_strict_sign(a)) y=test(a,NE,y,linear(l,h,A,B,b,c,bad));
    scratch_release(cp.mem);
    if(y) return retain_expr(cp.pool,y);
    rewind_pool(cp.pool);
    return 0;
}
