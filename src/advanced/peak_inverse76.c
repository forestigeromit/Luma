/* Monotone non-affine peaks with a certified inverse chart. On the
   indicated real intervals each supported g has at most one zero.
   Given g(x)=u(x)-c, J(z)=|(u^{-1})'(c+z)| on the real axis denotes
   the analytic continuation with its sign fixed, not a complex modulus.
   The tests below ensure |J|<=32 on |z|<=1/32. */
#include "integrate.h"
static bool inverse(E u,E x,double l,double h,double c,double *j,double *beta){
    if(l<0 || h>3 || cas_degrees()) return false;
    int k=op(u);
    double z=c*c;
    if(k==ADD && (left(u)==x || right(u)==x)){
        E v=left(u)==x?right(u):left(u);
        if(left(v)!=x) return false;
        if(op(v)==POW && isint(right(v),2) && c>=0 && c<=3){
            double a=1+4*c;
            *j=1/sqrt(a); *beta=6/(a*a);
            return true;
        }
        /* On [0,1], r+sin(r)=c has derivative >1.5. On the
           circle |x-r|=1/8 the nonlinear part has modulus <1/64
           (|sin(x)|<2). Rouche's theorem gives a unique simple
           inverse on the disk above, with derivative <1. */
        if(op(v)!=SIN || h>1 || c<=0 || c>=1.85) return false;
        double r=c/2;
        for(int i=0;i<6;i++) r-=(r+sin(r)-c)/(1+cos(r));
        double d=cos(r),a=1+d;
        *j=1/a;
        *beta=(1.5*(1-d*d)/a+.5*d)/(a*a*a);
        return true;
    }
    if(k==EXP && op(left(u))==POW && left(left(u))==x &&
       isint(right(left(u)),2) && c>=1.1 && c<=4){
        /* J=1/(2t sqrt(log t)); |t|>=1.1-1/32 on the disk. */
        double w=log(c);
        *j=.5/(c*sqrt(w)); *beta=(1+.75/w+.375/(w*w))/z;
        return true;
    }
    if(left(u)!=x) return false;
    if(k==SIN || k==COS){
        if(h>1.55 || fabs(c)>.8) return false;
        *j=1/sqrt(1-z); *beta=(.5+z)/((1-z)*(1-z));
    }else if(k==TANH && fabs(c)<=.8){
        *j=1/(1-z); *beta=(1+3*z)/((1-z)*(1-z));
    }else if(k==ATAN && fabs(c)<=1.2){
        double v=cos(c);
        *j=1/(v*v); *beta=3*(*j)-2;
    }else if(k==EXP && c>=1 && c<=4){
        *j=1/c; *beta=1/z;
    }else if(k==LOG && fabs(c)<=2){
        *j=exp(c); *beta=.5;
    }else if(k==SQRT && c>=.0625 && c<=2){
        *j=2*c; *beta=0;
    }else if(k==POW && cas_exact_den(right(u))==1 &&
             num(right(u))>=2 && num(right(u))<=6 && c>=.0625 && c<=3){
        double a=1./num(right(u));
        *j=a*pow(c,a-1); *beta=(a-1)*(a-2)/(2*z);
    }else return false;
    return true;
}

extern double cas_shift76(E,E,E);
extern double cas_peak_area76(double,double,double,int);

/* Use an exact root expression when an endpoint can differ from
   the centre by less than one floating-point ulp. A rounded root
   cannot certify even which side of the peak an endpoint lies on. */
static E centre(E u,E x,E c){
    int k=op(u);
    if(op(c)==REAL){
        double d=scalar(c)*1048576.;
        if(d!=floor(d) || fabs(d)>INT32_MAX) return 0;
        c=rat((int)d,1048576);
    }
    if(k==ADD){
        E v=left(u)==x?right(u):left(u);
        if(op(v)==SIN && op(c)==ADD){
            E r=left(c),t=right(c);
            if(op(r)==SIN && left(r)==t) return t;
            if(op(t)==SIN && left(t)==r) return r;
        }
        if(op(v)!=POW) return 0;
        return divide(sub(unary(SQRT,add(integer(1),cas_scale(4,c))),integer(1)),integer(2));
    }
    if(k==EXP){
        E y=unary(LOG,c);
        return left(u)==x?y:unary(SQRT,y);
    }
    if(k==SIN) return c==rat(1,2)?divide(cas_pi(),integer(6)):unary(ASIN,c);
    if(k==COS) return c==rat(1,2)?divide(cas_pi(),integer(3)):unary(ACOS,c);
    if(k==TANH) return divide(unary(LOG,divide(add(integer(1),c),sub(integer(1),c))),integer(2));
    if(k==ATAN) return unary(TAN,c);
    if(k==LOG) return op(c)==LOG?left(c):unary(EXP,c);
    if(k==SQRT) return power(c,integer(2));
    if(k==POW) return power(c,rat(1,num(right(u))));
    return 0;
}

/* The local inverse chart is increasing in the signed variable
   z=sign(u')*(u(x)-c), including the decreasing cosine chart.
   Work with the tangent coordinate (x-r)/J(0). The support is
   restricted to a neighbourhood where the Jacobian variation is
   negligible. A remote endpoint is clipped at the edge of the chart. */
static double endpoint(E t,E r,double signed_gap,double scale,double jac){
    if(fabs(signed_gap)>.016) return copysign(scale/64,signed_gap);
    if(!r || op(r)==REAL) return NAN;
    if(t==r) return 0;
    if(op(r)!=NUM && !depends(t,r)) return NAN;
    double delta=cas_shift76(integer(1),t,neg(r));
    if(!delta && fabs(signed_gap)<1e-12) return NAN;
    return delta*scale/jac;
}

/* alpha=J'(0)/J(0), using the increasing coordinate z. */
static double linear(E u,E x,double c,double r){
    switch(op(u)){
    case ADD:{
        E v=left(u)==x?right(u):left(u);
        if(op(v)==POW) return -2/(1+4*c);
        double a=1+cos(r);
        return sin(r)/(a*a);
    }
    case EXP:return left(u)==x?-1/c:-(1+.5/log(c))/c;
    case SIN:return c/(1-c*c);
    case COS:return -c/(1-c*c);
    case TANH:return 2*c/(1-c*c);
    case ATAN:return 2*tan(c);
    case LOG:return 1;
    case SQRT:return 1/c;
    default:return (1./num(right(u))-1)/c;
    }
}

/* At t=scale*(x-root)/J(0), the scaled transformed endpoint is
   t-alpha*t^2/(2*scale)+O(t^3/scale^2). Include both this shift
   and the first-order Jacobian. The primitive is integral(t*K)
   minus t^2*K/2 for the even kernel K. */
static double correction(double t,int p){
    if(fabs(t)>1e8) return 0;
    double z=t*t;
    if(!p) return -.5*(1+z)*exp(-z);
    return -.5*((1+z)/(p-1)+z)*pow(1+z,-p);
}

static double partial(E u,E x,E c,E lo,E hi,double a,double b,double scale,int p,double j){
    if(op(u)==COS) {a=-a;b=-b;}
    if((a>.016 && b>.016) || (a<-.016 && b<-.016)) return NAN;
    E r=centre(u,x,c);
    if(scale<(p==1?1.e22:1.e12)){
        if((fabs(a)<1e-14 && lo!=r)||(fabs(b)<1e-14 && hi!=r)) return INFINITY;
        return NAN;
    }
    double l=endpoint(lo,r,a,scale,j),h=endpoint(hi,r,b,scale,j);
    if(!isfinite(l) || !isfinite(h)) return INFINITY;
    double width=h-l;
    if(fabs(width)<.05*fabs(l) && fabs(l)<32)
        width=cas_shift76(integer(1),hi,neg(lo))*scale/j;
    if(!width || !isfinite(width)) return INFINITY;
    if(width<0){ double temp=l;l=h;h=temp; width=-width;j=-j; }
    if(l>8 || h< -8) return INFINITY;
    double value=cas_peak_area76(l,h,width,p);
    if(!(value>0) || !isfinite(value)) return INFINITY;
    /* For a distant endpoint the omitted Cauchy tails are O(1/scale),
       and even smaller for all other kernels. Do not use this estimate
       for a tiny off-centre answer dominated by that remainder. */
    if((l< -32 || h>32) && p==1 && value*scale<1.e18) return INFINITY;
    if(p!=1 && scale<1e19){
        double alpha=linear(u,x,numeric(c,0,0),numeric(r,0,0));
        double first;
        if(width<1e-5){
            double t=.5*(l+h);
            first=value*t*t*t*(p?p/(1+t*t):1);
        }else first=correction(h,p)-correction(l,p);
        value+=alpha*first/scale;
    }
    return j*value;
}

double cas_inverse_peak76(E g,E x,E lo,E hi,double scale,int p){
    double l=numeric(lo,0,0),h=numeric(hi,0,0);
    if(!(scale>=(p==0?1.e7:p==1?1.e22:1.e12))) return NAN;
    E u=g,v=integer(0);
    if(op(g)==ADD || op(g)==SUB){
        u=left(g);v=right(g);
        if(depends(v,x)){E t=u;u=v;v=t;}
        if(depends(v,x)) return NAN;
        if(op(g)==ADD) v=neg(v);
    }
    double c=numeric(v,0,0),j,beta;
    if(!isfinite(c) || !inverse(u,x,fmin(l,h),fmax(l,h),c,&j,&beta) || !(j>=.0625))
        return NAN;
    /* At the open log endpoint the kernel decays to zero. */
    double a=l==0 && op(u)==LOG?-INFINITY:numeric(u,x,l)-c;
    double b=h==0 && op(u)==LOG?-INFINITY:numeric(u,x,h)-c;
    if(!((a<-.016 && b>.016) || (b<-.016 && a>.016)))
        return partial(u,x,v,lo,hi,a,b,scale,p,j);
    if(l>h) j=-j;
    /* With e=1/scale keep |z|<=1/64 and extend even moments to
       the line. The odd part cancels. Cauchy's coefficient bound
       gives 64*(32z)^4 after the quadratic term, or 64*(32z)^2
       after the constant. Gaussian error < 6e-21 (including tails).
       Rational p>=2 has second moment <= pi/2, error < 2e-19.
       For p=1 bound the truncated second moment by e/32.
       Outside the chart the scaled integral is <= 3*64^(2p)*e^(2p-1);
       the omitted model tail is <= 2*j*64^(2p-1)*e^(2p-1)/(2p-1). */
    if(!p) return 1.7724538509055160273*j*(1+.5*beta/(scale*scale));
    double y=3.14159265358979323846*j;
    for(int i=1;i<p;i++) y*=1-.5/i;
    return y;
}
