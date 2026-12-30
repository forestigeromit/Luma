/* Tricomi's entire incomplete gamma, DLMF 8.2.6, restricted to
   s>0 and real z. For either sign use a series with positive terms.
   For z well past the maximum density the complementary probability
   is small, so direct subtraction from 1 is safe. */
#include "integrate.h"
#include <float.h>
extern double cas_gamma_tail74(double,double);

double cas_gamma_scaled76(double s,double z,double factor) {
    if(!(s>0) || !isfinite(s) || !isfinite(z) || s>170) return NAN;
    double g=tgamma(s+1);
    if(z==0) return factor/g;
    double y=0;
    if(z>s+1) {
        double p=1-cas_gamma_tail74(s,z)/tgamma(s);
        if(!(p>0)) return NAN;
        /* Multiply before either half can underflow. */
        double h=pow(z,-.5*s);
        y=(factor*h)*(p*h);
    } else {
        double term=1/g,sum=term,err=0;
        for(int k=1;k<=4096;k++) {
            if(!(k&31)) tick();
            if(z<0) term*=(-z/k)*((s+(k-1))/(s+k));
            else term*=z/(s+k);
            double add=term-err,total=sum+add;
            if(!isfinite(total)) return NAN;
            err=(total-sum)-add;
            sum=total;
            if(k>fabs(z) && term<=DBL_EPSILON*sum){
                y=factor*(z>0?exp(-z)*sum:sum);
                break;
            }
        }
    }
    return isfinite(y) && fabs(y)>=DBL_MIN?y:NAN;
}
double cas_gamma_star76(double s,double z) {
    return cas_gamma_scaled76(s,z,1);
}

/* A positive tail may be much smaller than the last subnormal.
   Keep the power of ten symbolic in the alternate display. The
   mantissa comes from integrating by parts at the remote endpoint;
   if the last exponent is positive the omitted integral is bounded
   by the corresponding geometric majorant. */
E cas_tiny_tail76(E f) {
    double scale=1;
    while(op(f)==MUL || op(f)==DIV || op(f)==NEG){
        E a=left(f),b=right(f);
        if(op(f)==NEG) scale=-scale;
        else if(op(f)==DIV) scale/=numeric(b,0,0);
        else if(contains_kind(a,GAMMA_UPPER)) scale*=numeric(b,0,0);
        else { scale*=numeric(a,0,0); a=b; }
        f=a;
    }
    if(op(f)!=GAMMA_UPPER || !isfinite(scale) || !scale) return 0;
    double s=numeric(left(f),0,0),x=numeric(right(f),0,0);
    if(!(x>=700 && x<2.e9 && fabs(s)<=64)) return 0;
    double term=1,sum=1;
    for(int k=1;k<=32;k++){
        term*=(s-k)/x;
        sum+=term;
        if(fabs(term)<1.e-17) break;
    }
    double offset=(s-1)*log(x)+log(sum)+log(fabs(scale));
    if(offset-x> -703) return 0;
    double n=floor((offset-x)/2.302585092994045684);
    double v=exp(((-x-n*2.30258464813232421875)-n*4.4486172146526797e-7)+offset);
    if(v>=9.9999999995){v*=.1;n++;}
    else if(v<.99999999995){v*=10;n--;}
    return node(MUL,real(copysign(v,scale)),node(POW,integer(10),integer((int)n)));
}
