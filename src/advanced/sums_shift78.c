#include "integrate.h"

const double cas_nodes78[]={
        .12523340851146891547,.36783149899818019375,.58731795428661744730,
        .76990267419430468704,.90411725637047485668,.98156063424671925069};
const double cas_weights78[]={
        .24914704581340278500,.23349253653835480876,.20316742672306592175,
        .16007832854334622633,.10693932599531843096,.04717533638651182719};

/* Integral of a shifted Bertrand tail in t=log(n). Keep a-1 separate
   so exponents just above one retain their exact distance to the pole. */
static double shifted(double t,const int *h,double d,double b,double c)
{
    double u=exp(-t),z=-d*t;
    if(h[0]) z-=(1+d)*log1p(h[0]*u);
    if(b) z-=b*log(t+log1p(h[1]*u));
    if(c) z-=c*log(log(t+log1p(h[2]*u)));
    return exp(z);
}

/* For t>=log(max h)+40, every h/n is below exp(-40). With all
   exponents bounded by 96 the whole remaining positive tail differs
   from the unshifted one by less than 1e-15 relative. Return that
   cutoff in log(log(n)), or zero when the tail is negligible. */
double cas_shift_integral78(double *y,const int *h,double d,double b,double c,int *quota)
{
    double last=40+log(fmax(h[0],fmax(h[1],h[2])));
    double t=exp(*y),sum=0,err=0;
    while(t<last){
        if(*quota<12) return NAN;
        *quota-=12;
        tick();
        /* A decreasing bound on all terms of the log derivative
           except -d gives both a step size and a tail majorant. */
        double q=h[0]*exp(-t);
        double r=(1+d)*q/(1+q)+(fabs(b)+fabs(c)/log(t))/t;
        if(d>r && shifted(t,h,d,b,c)<=2e-15*(d-r)*sum){
            *y=0;
            return sum;
        }
        double step=fmin(last-t,4/fmax(4,d+r));
        double half=.5*step,mid=t+half,z=0;
        for(int j=0;j<6;j++){
            double delta=half*cas_nodes78[j];
            z+=cas_weights78[j]*(shifted(mid-delta,h,d,b,c)+shifted(mid+delta,h,d,b,c));
        }
        double part=half*z-err,next=sum+part;
        if(!isfinite(next)) return NAN;
        err=(next-sum)-part;
        sum=next;
        t+=step;
    }
    *y=log(last);
    return sum;
}
