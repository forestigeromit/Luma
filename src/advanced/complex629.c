/* Principal complex elementary values for approximation and S<->D.
   Arguments arrive in radians. The expression layer owns unit conversion
   and real-axis powers (including real roots with odd denominators). */
#include "integrate.h"

typedef CasRoot Z;
static const double pi=3.141592653589793238462643383279502884;
static bool finite_pair(Z a) { return isfinite(a.x) && isfinite(a.y); }

/* log|a+ib| remains finite even when the modulus overflows. */
static double log_radius(double a,double b) {
    a=fabs(a); b=fabs(b);
    if(a<b) { double t=a;a=b;b=t; }
    if(!a) return -INFINITY;
    b/=a;
    return log(a)+.5*log1p(b*b);
}

bool cas_cpow629(Z a,Z b,Z *out) {
    if(!a.x && !a.y) {
        if(b.x<=0 || b.y) return false;
        *out=(Z){0,0}; return true;
    }
    double u=log_radius(a.x,a.y),v=atan2(a.y?a.y:0.,a.x);
    double r=exp(b.x*u-b.y*v),t=b.x*v+b.y*u;
    /* Exact quarter turns on the imaginary unit, including i^(1+i). */
    if(!a.x && fabs(a.y)==1 && fabs(b.x)<2147483648. && b.x==(int)b.x) {
        int q=((int)b.x*(int)a.y)%4;
        if(q<0) q+=4;
        *out=(Z){q==0?r:q==2?-r:0,q==1?r:q==3?-r:0};
    } else *out=(Z){r*cos(t),r*sin(t)};
    return finite_pair(*out);
}

/* Evaluate tan(x+iy) using cos(x)^2+sinh(y)^2 near a pole.
   For large |y| divide by exp(2|y|) first. */
static Z tangent(double x,double y) {
    double c=cos(x),s=sin(x),b=fabs(y);
    if(b>18) {
        double t=exp(-2*b);
        double d=(1-t)*(1-t)+4*t*c*c;
        return (Z){4*t*c*s/d,copysign((1-t*t)/d,y)};
    }
    double h=sinh(y),d=hypot(c,h);
    if(!d) return (Z){NAN,NAN};
    return (Z){(s*(c/d))/d,(cosh(y)*(h/d))/d};
}

/* sin(u+iv)=x+iy. With A=(|z+1|+|z-1|)/2 we have
   sin(u)=x/A and cosh(v)=A. Evaluate A-|x| via rationalized
   differences when |x|>=1 to avoid losing the distance to the cut. */
static Z inverse_sine(double x,double y,bool cosine) {
    double a=fabs(x),b=fabs(y),u,v;
    if(a>1e150 || b>1e150) {
        u=atan2(x,b);
        if(cosine) u=atan2(b,x);
        v=log_radius(a,b)+.69314718055994530942;
    } else if(!b) {
        double t=fmin(1.,a);
        u=cosine?acos(copysign(t,x)):asin(copysign(t,x));
        v=a<=1?0:asinh(sqrt((a-1)*(a+1)));
    } else {
        double p=hypot(a+1,b),q=hypot(a-1,b),h=.5*(p+q);
        double w=.5*(b/(p+a+1)+b/(q+fabs(1-a)));
        double c=sqrt((h+a)*(fmax(0.,1-a)+b*w));
        u=cosine?atan2(c,x):atan2(x,c);
        v=a<1?asinh(h*(b/c)):asinh(sqrt((h+1)*(a-1+b*w)));
    }
    return (Z){u,copysign(v,y)*(cosine?-1:1)};
}
static Z inverse_tangent(double x,double y) {
    double a=fabs(x),b=fabs(y);
    if(!a && b==1) return (Z){NAN,NAN};
    double u=.5*atan2(2*x,(1-b)*(1+b)-x*x);
    double r=hypot(a,b-1);
    double v=r<1e-140?.5*(log_radius(a,b+1)-log_radius(a,b-1)):
                       .25*log1p(4*(b/r)/r);
    if(a>1e150 || b>1e150) u=copysign(pi/2,x);
    return (Z){u,copysign(v,y)};
}

bool cas_complex_unary629(int k,Z z,Z *out) {
    double x=z.x,y=z.y;
    Z v;
    switch(k) {
    case ABS: v=(Z){hypot(x,y),0}; break;
    case LOG:
        if(!x && !y) return false;
        v=(Z){log_radius(x,y),atan2(y?y:0.,x)}; break;
    case SIN: v=(Z){sin(x)*cosh(y),cos(x)*sinh(y)}; break;
    case COS: v=(Z){cos(x)*cosh(y),-sin(x)*sinh(y)}; break;
    case TAN: v=tangent(x,y); break;
    case ASIN: case ACOS: v=inverse_sine(x,y,k==ACOS); break;
    case ATAN: v=inverse_tangent(x,y); break;
    case SINH: v=(Z){sinh(x)*cos(y),cosh(x)*sin(y)}; break;
    case COSH: v=(Z){cosh(x)*cos(y),sinh(x)*sin(y)}; break;
    case TANH: { Z w=tangent(y,x);v=(Z){w.y,w.x};break; }
    default: return false;
    }
    *out=v;
    return finite_pair(v);
}

extern bool cas_complex_special629(int,Z,Z *);
static const double quarter=1.57079632679489661923;
/* Only exact multiples of a representable quarter turn are snapped.
   Never zero an arbitrary small imaginary part after evaluation. */
static int turn(double t) {
    if(!(fabs(t)<=1.e7)) return -1;
    int n=(int)floor(t/quarter+.5);
    return n*quarter==t?(n&3):-1;
}
Z cas_unit720(int n) {
    static const signed char c[]={1,0,-1,0,1};
    return (Z){c[n],c[(5-n)&3]};
}
bool cas_wave720(int k,Z a,Z *out) {
    if(k==EXP) {
        double r=exp(a.x);
        int n=turn(a.y);
        Z u=n>=0?cas_unit720(n):(Z){cos(a.y),sin(a.y)};
        *out=(Z){r*u.x,r*u.y};
    } else if(k==SQRT) {
        double t=sqrt(.5*hypot(a.x,a.y)+.5*fabs(a.x));
        *out=!t?(Z){0,0}:a.x>=0?(Z){t,a.y/(2*t)}:
             (Z){fabs(a.y)/(2*t),a.y<0?-t:t};
    } else if(k==ABS) *out=(Z){hypot(a.x,a.y),0};
    else if(k==CONJ_FN) *out=(Z){a.x,-a.y};
    else if(k==RE_FN || k==IM_FN) *out=(Z){k==RE_FN?a.x:a.y,0};
    else if(k==SIN || k==COS || k==SINH || k==COSH) {
        bool hyp=k==SINH || k==COSH;
        int n=turn(hyp?a.y:a.x);
        if(n<0) return cas_complex_unary629(k,a,out);
        Z u=cas_unit720(n);
        double h=hyp?a.x:a.y;
        double c=cosh(h),s=sinh(h);
        if(k==SIN) *out=(Z){u.y*c,u.x*s};
        if(k==COS) *out=(Z){u.x*c,-u.y*s};
        if(k==SINH) *out=(Z){u.x*s,u.y*c};
        if(k==COSH) *out=(Z){u.x*c,u.y*s};
    } else {
        if(k==TAN || k==TANH) {
            double t=k==TAN?a.x:a.y;
            int n=turn(t);
            if(n>=0) {
                double h=tanh(k==TAN?a.y:a.x);
                if(n&1) { if(!h) return false; h=1/h; }
                *out=k==TAN?(Z){0,h}:(Z){h,0};
                return finite_pair(*out);
            }
        }
        if(k>=ERF_FN && k<=ZETA_FN) return cas_complex_special629(k,a,out);
        return cas_complex_unary629(k,a,out);
    }
    return finite_pair(*out);
}
