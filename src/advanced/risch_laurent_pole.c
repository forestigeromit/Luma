#include "qfield.h"
static E one(void) { return integer(1); }
static E two(void) { return integer(2); }

/* x=2u^2/(1-u^4), 0<u<1.  With v=u^2 and n=m+2 the
   differential is 2^(1-m) u^(-2m-2)(1+v^2)(1-v^2)^(m-1) du.
   Merge adjacent binomial coefficients; each integrated exponent
   4j-2m-1 is odd and nonzero. Split 2^m between the variable powers
   so no large integer constants are expanded, even on re-entry. */
static E ratio_v(E x) {
    return divide(x,add(one(),unary(SQRT,add(power(x,two()),one()))));
}
static E odd_row(E v,E j,E m) {
    E d=sub(m,j),twice=integer64(2*num64(m)),q=cas_scale(4,j);
    E c=divide(cas_sum_factorial(m),mul(unary(FACT,j),unary(FACT,d)));
    E a=divide(mul(c,sub(twice,q)),mul(m,sub(q,add(twice,one()))));
    E b=divide(mul(a,power(rat(-1,2),j)),power(two(),d));
    return mul(b,power(v,divide(sub(q,add(twice,one())),two())));
}
/* The conic routine has already proved v in (0,1) and x=P(v)/Q(v).
   Recognize the rational differential, not a particular input tree.
   Here v = X/(1+sqrt(1+X^2)), X = -2*x/P_1. */
E cas_odd_pole(const QFrac *r,const QFrac *g,E a,E b,E x) {
    E n=right(b);
    if(op(b)!=POW || left(b)!=x || cas_exact_den(n)!=1 || num(n)<15 ||
       op(a)!=NUM || r->p.d!=1 || !isint(r->p.c[0],0) ||
       r->q.d!=2 || !isint(r->q.c[0],-1) || !isint(r->q.c[1],0) ||
       !isint(r->q.c[2],1) || g->p.d!=3 || !isint(g->p.c[0],0) ||
       g->p.c[1]!=g->p.c[3] || !isint(g->p.c[2],0) || g->q.d!=6) return 0;
    for(int i=0;i<=6;i++)
        if(!isint(g->q.c[i],(int[]){-1,0,3,0,-3,0,1}[i])) return 0;
    E c=divide(integer(-2),r->p.c[1]),scale=mul(a,divide(g->p.c[1],integer(-8)));
    if(op(c)!=NUM || op(scale)!=NUM) return 0;
    E X=mul(c,x);
    E m=integer(num(n)-2);
    for(const char *s="jklmnprstuvwxyzabcdfghoq";*s;s++) {
        E j=var(*s);
        if(j!=x && lookup(*s)==j) {
            E u=cas_finite_sum(odd_row(ratio_v(X),j,m),j,integer(0),m);
            return mul(scale,mul(power(c,n),u));
        }
    }
    return 0;
}

/* Require exactly the same normalized tree, not only the exponent. */
E cas_odd_arg(E body,E j,E lo,E m) {
    if(op(body)!=MUL || op(right(body))!=POW || !isint(lo,0) ||
       cas_exact_den(m)!=1 || num(m)<13 || num(m)>INT32_MAX-2) return 0;
    E v=left(right(body));
    if(op(right(right(body)))!=DIV || op(left(body))!=DIV ||
       op(right(left(body)))!=POW || !isint(left(right(left(body))),2) ||
       depends(v,j) || body!=odd_row(v,j,m)) return 0;
    return v;
}
E cas_odd_diff(E f,E x) {
    E a=right(f),b=right(a),m=right(b);
    E v=cas_odd_arg(left(f),left(a),left(b),m);
    E w=op(v)==NEG?left(v):v;
    if(!w || x==left(a) || op(w)!=DIV) return 0;
    E X=v==w?left(w):neg(left(w));
    if(v!=ratio_v(X)) return 0;
    E y=divide(unary(SQRT,mul(X,right(w))),power(X,integer(num(m)+2)));
    return mul(diff(X,x),y);
}

/* With t=1/x and W=sqrt(t+sqrt(1+t^2)), F(t)=F(0)-int s^(m-1)W(s)ds.
   The partial fractions of m!/[z(z+1)...(z+m)] at z=-m/2-1/4
   give the constant. Expand W(t(1-h))/W(t) using its differential
   equation (1+s^2)W''+s W'-W/4=0. It is analytic in |h|<=1 and
   bounded by 2 there, so the beta weights bound the tail. */
double cas_odd_value(double v,int m) {
    if(!(v>0 && v<=1)) return NAN;
    double c=m%2?2./3:-4./15;
    for(int i=m%2?1:2;i<m;i+=2) {
        tick();
        c*=-4.*i*(i+1)/((2.*i+5)*(2.*i+3));
    }
    double t=(1-v*v)/(2*v),q=(1-v*v)/(1+v*v),u=q*q;
    double a=1,b=-q*.5,w=1,y=1;
    for(int i=0;i<160;i++) {
        w*=(i+1.)/(m+i+1.);
        y+=b*w;
        if(w<1e-19) break;
        double h=u*((2*i+1)*(i+1)*b-(i*i-.25)*a)/((i+1)*(i+2));
        a=b; b=h;
    }
    return c-pow(t,m)*y/(m*sqrt(v));
}

