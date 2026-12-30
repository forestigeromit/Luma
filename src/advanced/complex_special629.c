/* Complex continuations used by numeric scalar evaluation. All iterations
   have a finite budget. No expression nodes or tables of samples are kept. */
#include "integrate.h"
#include <float.h>
#include "literal733.h"

typedef CasRoot Z;
static const double pi=3.14159265358979323846;
static Z plus(Z a,Z b) { return (Z){a.x+b.x,a.y+b.y}; }
static Z minus(Z a,Z b) { return (Z){a.x-b.x,a.y-b.y}; }
static Z times(Z a,Z b) { return (Z){a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x}; }
static Z scale(Z a,double x) { return (Z){x*a.x,x*a.y}; }
static Z iz(Z a) { return (Z){-a.y,a.x}; }
static Z polar(double r,double t) { return (Z){r*cos(t),r*sin(t)}; }
static bool valid(Z a) { return isfinite(a.x) && isfinite(a.y); }
static double mag(Z a) { return fabs(a.x)+fabs(a.y); }
static Z inverse(Z a)
{
    double m=fmax(fabs(a.x),fabs(a.y));
    double x=a.x/m,y=a.y/m,h=x*x+y*y;
    return (Z){(x/h)/m,(-y/h)/m};
}
static void accumulate(Z *s,Z *c,Z a)
{
    a=minus(a,*c);
    Z b=plus(*s,a);
    *c=minus(minus(b,*s),a);
    *s=b;
}

/* Sum w^n / (n! (p*n+q)), selecting even or odd n for cosine
   and sine integrals. Directly summing the odd terms also preserves
   the cubic zero of Fresnel S at the origin. */
static bool series(Z w,int p,int q,int parity,Z *out)
{
    Z term={1,0},s={0,0},c={0,0};
    double r=hypot(w.x,w.y);
    for(int n=0;n<=1080;n++) {
        if(!(n&15)) tick();
        int d=p*n+q;
        if(d && (parity<0 || parity==(n&1))) {
            Z v=scale(term,1./d);
            accumulate(&s,&c,v);
            if(n>r+3 && mag(v)<=1.e-18*mag(s)) {
                *out=parity==1?(Z){s.y,-s.x}:s;
                return valid(*out);
            }
        }
        term=times(term,scale(w,1./(n+1)));
    }
    return false;
}

/* Principal Ci. First use odd symmetry for Si, or continue Ci
   around the logarithmic cut to the side determined by Im z.
   On the imaginary axis the real Ei calls have no lateral jump. */
extern bool cas_ei623(CasRoot,CasRoot *);
static bool circular(Z z,bool sine,Z *v)
{
    double r=hypot(z.x,z.y);
    if(r<=4) {
        if(!series(iz(z),1,0,sine,v)) return false;
        if(!sine) *v=plus(*v,(Z){.57721566490153286061+log(r),atan2(z.y,z.x)});
        return valid(*v);
    }
    /* Subtracting Ei jumps would erase an imaginary component
       below one ulp of pi. The quadratic correction at these y is
       below the rounding error of the real part. */
    if(fabs(z.y)<1.e-9 && fabs(z.x)<1.e12) {
        double y=z.y*(sine?sin(z.x):cos(z.x))/z.x;
        if(!sine && z.x<0) y+=copysign(pi,z.y);
        *v=(Z){special_value(sine?SINT:CINT,z.x),y};
        return valid(*v);
    }
    bool left=z.x<0;
    if(left) z=scale(z,-1);
    Z a,b;
    if(!cas_ei623(iz(z),&a) || !cas_ei623(scale(iz(z),-1),&b)) return false;
    if(sine) {
        *v=(Z){.5*(a.y-b.y)-(z.x?.5*pi:0),.5*(b.x-a.x)};
        if(left) *v=scale(*v,-1);
    } else {
        *v=scale(plus(a,b),.5);
        if(left) v->y-=copysign(pi,z.y);
        if(!z.x) v->y+=copysign(.5*pi,z.y);
    }
    return valid(*v);
}

/* Lentz iteration for H(w)=exp(w) Gamma(1/2,w) / sqrt(w).
   This is used away from the cut, after direct summation ceases
   to be well-conditioned. A stalled fraction is never accepted. */
static bool half_tail(Z w,Z *v)
{
    Z c={1.e60,0},d=inverse(plus(w,(Z){.5,0})),s=d;
    for(int n=1;n<=180;n++) {
        if(!(n&7)) tick();
        double a=-n*(n-.5);
        Z b=plus(w,(Z){2*n+.5,0});
        d=inverse(plus(b,scale(d,a)));
        c=plus(b,scale(inverse(c),a));
        Z ratio=times(c,d);
        s=times(s,ratio);
        if(fabs(ratio.x-1)+fabs(ratio.y)<2.e-15) { *v=s; return valid(s); }
    }
    return false;
}

/* prefactor * integral_0^1 exp(w*t^2) dt. The principal square
   root in the incomplete Gamma formula supplies an exact limiting
   constant in each sector, avoiding spurious residual components. */
static bool quadratic(Z w,double phase,Z prefactor,Z lead,Z *out)
{
    double r=hypot(w.x,w.y);
    if(!isfinite(r) || w.x>708) return false;
    if(w.x< -745) { *out=lead; return true; }
    Z s;
    if(r<4 || r-w.x<=4) {
        if(!series(w,2,1,-1,&s)) return false;
        *out=times(prefactor,s);
    } else {
        if(fabs(phase)>1.e5 || !half_tail(scale(w,-1),&s)) return false;
        *out=minus(lead,times(times(prefactor,s),polar(.5*exp(w.x),phase)));
    }
    return valid(*out);
}

static bool error_function(Z z,bool imaginary,Z *v)
{
    /* erfi(z)=-i erf(i z). */
    if(imaginary) z=iz(z);
    Z w={ (z.y-z.x)*(z.y+z.x),-2*z.x*z.y };
    if(!quadratic(w,w.y,scale(z,1.12837916709551257),(Z){copysign(1,z.x),0},v))
        return false;
    if(imaginary) *v=(Z){v->y,-v->x};
    return true;
}
/* The residual of a split product preserves low phase bits
   before multiplying the reduced difference of squares by pi/2. */
static double square_mod4(double x)
{
    double c=134217729.*x,h=c-(c-x),l=x-h,p=x*x;
    return fmod(p,4.)+fmod(((h*h-p)+2*h*l)+l*l,4.);
}

static bool fresnel(Z z,bool sine,Z *v)
{
    Z w={-pi*z.x*z.y,(.5*pi)*(z.x-z.y)*(z.x+z.y)};
    if(hypot(w.x,w.y)<=4) {
        if(!series(w,2,1,sine,v)) return false;
        *v=times(z,*v);
        return valid(*v);
    }
    if(!z.x) {
        double y=special_value(sine?FRESNEL_S:FRESNEL_C,z.y);
        *v=(Z){0,sine?-y:y};
        return valid(*v);
    }
    if(!valid(w) || fabs(w.x)>708 || fabs(w.y)>1.e120) return false;
    Z a,b;
    double u=copysign(.5,z.x+z.y),t=copysign(.5,z.x-z.y);
    double phase=.5*pi*(square_mod4(z.x)-square_mod4(z.y));
    if(!quadratic(w,phase,z,(Z){u,u},&a) ||
       !quadratic(scale(w,-1),-phase,z,(Z){t,-t},&b)) return false;
    *v=sine?(Z){.5*(a.y-b.y),.5*(b.x-a.x)}:scale(plus(a,b),.5);
    return valid(*v);
}

/* Bernoulli numbers B2,...,B26 shared by both asymptotic formulas. */
static const double bernoulli[]={
    1./6,-1./30,1./42,-1./30,5./66,-691./2730,7./6,-3617./510,
    43867./798,-174611./330,854513./138,-236364091./2730,8553103./6
};

/* Shift to Re z >= 14 before using Stirling. Preserve the unit
   factors of the recurrence separately: a near-pole phase should
   not be reconstructed by subtracting large multiples of pi. */
static bool gamma_z(Z z,Z *v)
{
    if(fabs(z.x)>256 || fabs(z.y)>512) return false;
    Z phase={1,0};
    double offset=0,c=0;
    while(z.x<14) {
        tick();
        double r=hypot(z.x,z.y);
        if(r<DBL_MIN) return false;
        phase=times(phase,(Z){z.x/r,-z.y/r});
        double y=log(r)-c,t=offset+y;
        c=(t-offset)-y; offset=t;
        z.x++;
    }
    Z a=inverse(z),b=times(a,a),tail={0,0};
    for(int j=1;j<=8;j++) {
        tail=plus(tail,scale(a,bernoulli[j-1]/(2*j*(2*j-1))));
        a=times(a,b);
    }
    Z l={log(hypot(z.x,z.y)),atan2(z.y,z.x)};
    Z w=minus(times((Z){z.x-.5,z.y},l),z);
    double r=exp((w.x-offset)+(.91893853320467274178+tail.x));
    if(!(r>=DBL_MIN) || !isfinite(r)) return false;
    *v=times(phase,polar(r,w.y+tail.y));
    return valid(*v);
}

/* Euler-Maclaurin on Re s >= -1/2. Choose the split beyond |Im s|
   so successive tail terms decrease rapidly. For the left half-plane
   use the functional equation with a reduced sine near trivial zeros. */
static bool zeta_right(Z s,Z *v)
{
    int n=20+(int)ceil(fabs(s.y));
    Z sum={0,0},c={0,0},w;
    for(int j=1;j<=n;j++) {
        if(!(j&7)) tick();
        double t=log((double)j);
        w=polar(exp(-s.x*t),-s.y*t);
        if(j<n) accumulate(&sum,&c,w);
    }
    Z a=inverse((Z){s.x-1,s.y});
    accumulate(&sum,&c,times(w,plus((Z){.5,0},scale(a,n))));
    Z p=scale(times(w,s),.5/n);
    for(int j=1;j<=13;j++) {
        Z term=scale(p,bernoulli[j-1]);
        accumulate(&sum,&c,term);
        if(j>=4 && mag(term)<=1.e-16*(1+mag(sum))) {
            /* Near a nontrivial zero the residual can be smaller
               than the error in the finite oscillatory sum. */
            if(mag(sum)<=32*DBL_EPSILON*n) return false;
            *v=sum;
            return valid(sum);
        }
        Z f={s.x+2*j-1,s.y},g={s.x+2*j,s.y};
        p=scale(times(p,times(f,g)),1./((2*j+1)*(2*j+2)*n*n));
    }
    return false;
}
static bool zeta_z(Z s,Z *v)
{
    if(fabs(s.y)>256 || s.x< -160) return false;
    if(s.x>=.5 || (s.x>=-.5 && fabs(s.y)<16)) return zeta_right(s,v);
    Z t={1-s.x,-s.y},a,g;
    if(!gamma_z(t,&g) || !zeta_right(t,&a)) return false;
    int n=(int)round(.5*s.x);
    double d=s.x-2*n,y=.5*pi*s.y;
    Z h={sin(.5*pi*d)*cosh(y),fabs(d)==1?0:cos(.5*pi*d)*sinh(y)};
    Z b=polar((n%2?-1:1)*exp(s.x*log(2*pi))/pi,s.y*log(2*pi));
    *v=times(times(b,g),times(h,a));
    return valid(*v);
}

bool cas_complex_special629(int k,CasRoot z,CasRoot *out)
{
    if(!valid(z) || k<ERF_FN || k>ZETA_FN) return false;
    if(!z.y) {
        *out=(Z){special_value(k,z.x),0};
        return valid(*out);
    }
    if(k==EINT) return cas_ei623(z,out);
    if(k==SINT || k==CINT) return circular(z,k==SINT,out);
    if(k==ERF_FN || k==ERFI_FN) return error_function(z,k==ERFI_FN,out);
    if(k==FRESNEL_C || k==FRESNEL_S) return fresnel(z,k==FRESNEL_S,out);
    return k==GAMMA_FN?gamma_z(z,out):zeta_z(z,out);
}

/* Euler-Maclaurin on the shifted Hurwitz series. Take the finite
   part at n=0 (the logarithm) before adding the common tail. */
static Z psi_power(Z z,int n) {
    Z v={1,0};
    for(;n;n>>=1,z=times(z,z)) if(n&1) v=times(v,z);
    return v;
}
static Z psi_right(int n,Z z,double fac) {
    Z sum={0,0},c={0,0};
    while(z.x<12+n){
        tick();
        accumulate(&sum,&c,psi_power(inverse(z),n+1));
        z.x++;
    }
    static const double bern[]={1./6,-1./30,1./42,-1./30,5./66,-691./2730,7./6,-3617./510};
    Z u=inverse(z),u2=times(u,u),p=psi_power(u,n),v=times(p,u);
    if(n) accumulate(&sum,&c,scale(p,1./n));
    accumulate(&sum,&c,scale(v,.5));
    double a=(n+1)*.5;
    v=times(v,u);
    for(int k=0;k<8;k++){
        accumulate(&sum,&c,scale(v,bern[k]*a));
        v=times(v,u2);
        int j=2*k+2;
        a*=((n+j)*(n+j+1.))/((j+1.)*(j+2.));
    }
    Z y=scale(sum,n%2?fac:-fac);
    return n?y:plus(y,(Z){log(hypot(z.x,z.y)),atan2(z.y,z.x)});
}
/* Derivatives of pi*cot(pi*z). Recenter real parts before evaluating
   sin and cos. Seed c' separately to retain exponentially small terms. */
static Z cot_diff(int n,Z z,double fac) {
    double h=z.x-round(z.x),y=pi*fabs(z.y),e=exp(-2*y);
    double r,s,a=-expm1(-2*y),b=1+e;
    if(fabs(h)>.25){
        double x=pi*(.5-fabs(h));
        r=h<0?-cos(x):cos(x);s=sin(x);
    } else { r=sin(pi*h);s=cos(pi*h); }
    /* On the far imaginary axis the first Fourier term alone is
       representable. Scale it before exp() can underflow. */
    if(n && y>320) {
        double v=exp((n+1)*log(2*pi)-2*y);
        Z p={2*r*s,r*r-s*s};
        for(int j=0;j<(n&3);j++) p=iz(p);
        if(z.y<0) p.y=-p.y;
        return scale(p,v);
    }
    Z v=inverse((Z){r*b,s*a});
    Z c[33];
    c[0]=scale(times((Z){s*b,-r*a},v),pi);
    if(n) c[1]=scale(times(v,v),-4*pi*pi*e);
    for(int j=1;j<n;j++){
        tick();
        Z sum={0,0};
        for(int t=0;t<=j;t++) sum=plus(sum,times(c[t],c[j-t]));
        c[j+1]=scale(sum,-1./(j+1));
    }
    Z result=scale(c[n],fac);
    if(z.y<0) result.y=-result.y;
    return result;
}
/* Extract a small displacement before adding it to the integer.
   An exact rational can otherwise round to the pole itself. */
static double displacement(E arg,double x) {
    Rate q;
    if(arg && lit_read733(arg,&q)) {
        int64_t t=q.n%q.d;
        if(t>q.d/2) t-=q.d;
        if(t<-(q.d/2)) t+=q.d;
        return (double)t/q.d;
    }
    if(arg && (op(arg)==ADD || op(arg)==SUB)){
        E a=left(arg),b=right(arg);
        if(cas_exact_den(a)!=1 && op(arg)==ADD){E t=a;a=b;b=t;}
        if(cas_exact_den(a)==1 && (op(b)==NUM || (op(b)==DIV &&
           cas_exact_den(left(b))==1 && (op(right(b))==WIDE || cas_exact_den(right(b))==1)))) {
            double d=op(b)==NUM?scalar(b):scalar(left(b))/scalar(right(b));
            if(fabs(d)<.5) return op(arg)==SUB?-d:d;
        }
    }
    return x-round(x);
}
bool cas_complex_psi720(double order,Z z,E arg,Z *out) {
    double h=z.x<.5?displacement(arg,z.x):0;
    if(!valid(z) || !(order>=0 && order<=32) || order!=floor(order) ||
       (!z.y && z.x<=0 && !h)) return false;
    int n=(int)order;
    double fac=1;
    for(int j=2;j<=n;j++) fac*=j;
    if(z.x>=.5) *out=psi_right(n,z,fac);
    else {
        Z w=psi_right(n,(Z){1-z.x,-z.y},fac);
        *out=minus(n%2?scale(w,-1):w,cot_diff(n,(Z){h,z.y},fac));
    }
    if(!z.y) out->y=0;
    return valid(*out);
}
