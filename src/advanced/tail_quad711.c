/* Positive tails of an integer power of a real quadratic. */
#include "qfield.h"

static double half(int m) {
    return 1.57079632679489661923*cas_central_value(m,1);
}

/* Evaluate (1+z^2)^(-m). Keep the low part of 1+z*z: rounding the
   base first would amplify its error up to m times. */
static double scale(double z,double x,int m) {
    double h=134217729.*z;
    h-=h-z;
    double l=z-h,a=1+x;
    double e=((h*h-x)+2*h*l)+l*l;
    e+=x>1?(x-a)+1:(1-a)+x;
    return pow(a,-m)*(1-m*(e/a));
}

double cas_tail_quad711(double z,int n) {
    if(n<2 || n>4096 || isnan(z)) return NAN;
    int m=n-1;
    double w=fabs(z);
    if(w>1e110) return z>0?0:2*half(m);
    double x=w*w;
    if(n*x<=1) {
        /* In the centre the binomial series is alternating and
           decreasing. Here the positive tail is still > 0.15 of half. */
        double sum=1,term=1;
        for(int k=1;k<=64;k++) {
            term*=(-x*(m+k))/k;
            double add=term/(2*k+1);
            sum+=add;
            if(fabs(add)<2e-17) break;
        }
        return half(m)-z*sum;
    }
    /* Put v=w/sqrt(1+w^2), p=2n-1. Integration by parts for
       I_k=int_v^1 (t-v)^k (1-t^2)^(n-3/2) dt gives
       k(1-v^2) I_{k-1} = (p+2k)v I_k + (p+k) I_{k+1}.
       Thus I_0=(1+w^2)^(1-n)/(pw + p/((p+2)w + 2(p+1)/...)).
       Consecutive convergents bracket the answer. Track reciprocal
       denominator ratios and their signed differences without overflow. */
    double p=2*n-1,r=1/(p*w),sum=r,step=r;
    for(int k=1;k<=512;k++) {
        double a=k*(p+k-1)*r;
        r=1/((p+2*k)*w+a);
        step*=-a*r;
        sum+=step;
        if(fabs(step)<1e-16*sum) break;
    }
    double t=scale(w,x,m)*sum;
    return z>0?t:2*half(m)-t;
}
