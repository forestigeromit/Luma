/* Polygamma ψ^(n)(z), with n=0 denoting the logarithmic derivative.
   Preserve the argument instead of replacing unevaluated exact values
   with floating point. */
#include "integrate.h"

static E closed(int n,E z) {
    int q=den(z),m=num(z);
    if(q==1 && m<=0) return fail("Gamma pole");
    if(n>12 || m>21 || m< -19 || q>2) return 0;
    int mark0=mark();
    E c=integer(1),sum=integer(0);
    for(int j=2;j<=n;j++) c=cas_scale(j,c);
    if(n&1) c=neg(c);
    /* ψ^(n)(z+1)-ψ^(n)(z) = (-1)^n n!/z^(n+1). */
    int start=m<1?m:1,end=m<1?1:m;
    for(int j=start;j<end;j+=q) {
        E v=cas_pow_int(rat(q,j),n+1);
        if(op(v)!=NUM || op(sum=add(sum,v))!=NUM) goto hold;
    }
    if(m<1) sum=neg(sum);
    E value;
    if(n) {
        if(isint(sum,0) && (n==1 || n==3 || n==5)) {
            E p=cas_pow_int(cas_pi(),n+1);
            if(n==1) return divide(p,integer(q==1?6:2));
            if(n==3) return q==1?divide(p,integer(15)):p;
            return mul(q==1?rat(8,63):integer(8),p);
        }
        E zeta=zeta_integer(n+1);
        if(q==2) zeta=cas_scale((1<<(n+1))-1,zeta);
        value=isint(sum,0)?mul(neg(c),zeta):mul(c,sub(sum,zeta));
    } else {
        value=sub(sum,node(EULERG,0,0));
        if(q==2) value=sub(value,cas_scale(2,unary(LOG,integer(2))));
    }
    if(!contains_kind(value,REAL)) return value;
hold:
    rewind_pool(mark0);
    return 0;
}
E cas_psi720(E n,E z) {
    if(!cas_scalar_input(n) || !cas_scalar_input(z)) return fail("Need scalar");
    if(contains_kind(n,IMAG) || contains_kind(n,INF)) return fail("Need integer order");
    if(op(n)==REAL && scalar(n)>=0 && scalar(n)<=32 && scalar(n)==floor(scalar(n)))
        n=integer((int)scalar(n));
    if(cas_exact_den(n)!=1 || num(n)<0) {
        if(!contains_kind(n,VAR)) return fail("Need integer order");
        return node(PSI720,n,z);
    }
    int k=num(n);
    extern E cas_exact_cx629(E);
    z=cas_exact_cx629(z);
    if(op(z)==INF) return k?integer(0):z;
    if(contains_kind(z,INF)) return fail("Limit domain");
    if(op(z)==NUM) {
        E r=closed(k,z);
        if(r) return r;
    }
    if(op(z)==REAL || op(z)==WIDE) {
        double d=scalar(z);
        if(d<=0 && d==floor(d)) return fail("Gamma pole");
        if(op(z)==REAL) return real(apply_real(PSI720,k,d));
    }
    return node(PSI720,n,z);
}

/* Keep every nonpositive integer on the original path out of a
   primitive difference. This check includes translated arguments. */
static void poles(E f,E x,E lo,E hi) {
    if(op(f)==PSI720 && depends(right(f),x)) {
        E arg=right(f);
        if(polynomial_order(arg,x)!=1 || contains_kind(arg,IMAG)) return;
        double a=numeric(arg,x,numeric(lo,0,0)),b=numeric(arg,x,numeric(hi,0,0));
        if(isnan(a) || isnan(b)) return;
        double p=ceil(fmin(a,b));
        if(p<=0 && p<=fmax(a,b)) fail("Pole in interval");
        return;
    }
    if(op(f)<ADD || op(f)==PIECE) return;
    poles(left(f),x,lo,hi);
    if(right(f)) poles(right(f),x,lo,hi);
}
E cas_psi_interval720(E f,E x,E lo,E hi) {
    if(op(f)!=PSI720){ poles(f,x,lo,hi);return 0; }
    E m=left(f),arg=right(f);
    if(depends(m,x) || cas_exact_den(m)!=1 || num(m)<0 || contains_kind(arg,IMAG) ||
       polynomial_order(arg,x)!=1) return 0;
    E d=diff(arg,x);
    int s=cas_strict_sign(d);
    if(!s) return 0;
    if(s<0) { E t=lo;lo=hi;hi=t;d=neg(d); }
    E l=contains_kind(lo,INF)?0:subst(arg,x,lo);
    if(!l) return fail("Pole in interval");
    int k=num(m);
    if(contains_kind(hi,INF)) {
        double a=numeric(l,0,0);
        if(a<0) return fail("Pole in interval");
        E inf=node(INF,0,0),bad=node(DIVERGES,0,0);
        E atzero=k%2?inf:k?neg(inf):bad;
        if(a==0) return op(atzero)==DIVERGES?fail("Diverges"):atzero;
        E y=k<2?inf:neg(divide(binary(PSI720,integer(k-1),l),d));
        return isnan(a)?piece(node(GT,l,integer(0)),y,
                    piece(node(EQ,l,integer(0)),atzero,bad)):y;
    }
    E h=subst(arg,x,hi);
    if(l==h) return integer(0);
    double a=numeric(l,0,0),b=numeric(h,0,0);
    if(!isfinite(a) || !isfinite(b)) return fail("Need real bounds");
    poles(f,x,lo,hi);
    E r;
    if(!k) r=cas_log_abs(divide(unary(GAMMA_FN,h),unary(GAMMA_FN,l)));
    else {
        E n=integer(k-1);
        r=sub(binary(PSI720,n,h),binary(PSI720,n,l));
    }
    extern E cas_simple_terms710(E);
    return divide(cas_simple_terms710(r),d);
}
