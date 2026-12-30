/* Keep a narrow positive denominator in shifted form. Expanding
   1+B*(x-r)^2 into powers of x loses the 1 at B*r^2 ~ 2^53 and
   can corrupt a primitive considerably earlier. */
#include "integrate.h"
#include <float.h>
/* 0 unknown, 1 regular positive factor, 2 potentially narrow. */
static int narrow_form(E f,E x,double l,double h){
    if(op(f)==POW && cas_exact_den(right(f))==1 && num(right(f))>0)
        f=left(f);
    if(op(f)!=ADD) return false;
    E a=left(f),b=right(f);
    if(depends(a,x)){E t=a;a=b;b=t;}
    if(depends(a,x) || !depends(b,x)) return false;
    double floor=numeric(a,0,0),k=1;
    if(!isfinite(floor) || floor<=0) return false;
    if(op(b)==MUL){
        E u=left(b),v=right(b);
        if(depends(u,x)){E t=u;u=v;v=t;}
        if(depends(u,x)) return false;
        k=numeric(u,0,0);b=v;
    }else if(op(b)==DIV && !depends(right(b),x)){
        k=1/numeric(right(b),0,0);b=left(b);
    }
    if(!(k>0) || !isfinite(k) || op(b)!=POW ||
       cas_exact_den(right(b))!=1 || num(right(b))<2 ||
       num(right(b))%2) return false;
    E g=left(b);
    if(polynomial_order(g,x)<1) {
        /* Avoid expanding a shifted square in a transcendental
           coordinate, too. Its small positive floor can be lost
           before a rational primitive even reaches the endpoints.
           Accept only everywhere regular charts on real inputs. */
        if(op(g)==ADD || op(g)==SUB) {
            E u=left(g),v=right(g);
            if(depends(v,x)) { E w=u;u=v;v=w; }
            if(depends(v,x) || !isfinite(numeric(v,0,0))) return false;
            g=u;
        }
        if(op(g)!=ATAN && op(g)!=SINH && op(g)!=COSH &&
           op(g)!=TANH && op(g)!=EXP) return false;
        if(polynomial_order(left(g),x)!=1) return false;
    }
    double m=fmax(numeric(b,x,l),numeric(b,x,h));
    m=fmax(m,numeric(b,x,0));
    return k*m>1e8*floor?2:1;
}

/* Positive, integrable peaks can be integrated independently. This
   keeps both centres in local coordinates even when they overlap. */
static bool peak(E f,E x,double l,double h){
    if(op(f)==ADD) return peak(left(f),x,l,h) && peak(right(f),x,l,h);
    if(op(f)==DIV && !depends(left(f),x) && numeric(left(f),0,0)>0)
        return narrow_form(right(f),x,l,h)==2;
    while(op(f)==MUL){
        E a=left(f),b=right(f);
        if(depends(a,x)){E t=a;a=b;b=t;}
        if(depends(a,x) || !(numeric(a,0,0)>0)) return false;
        f=b;
    }
    if(op(f)!=EXP) return false;
    E v=left(f);
    double rate=1;
    while(op(v)==NEG || op(v)==MUL){
        if(op(v)==NEG){rate=-rate;v=left(v);continue;}
        E a=left(v),b=right(v);
        if(depends(a,x)){E t=a;a=b;b=t;}
        if(depends(a,x)) return false;
        rate*=numeric(a,0,0);v=b;
    }
    return rate<0 && isfinite(rate) && op(v)==POW && isint(right(v),2) &&
           polynomial_order(left(v),x)==1 &&
           -rate*fmax(numeric(v,x,l),numeric(v,x,h))>1.e8;
}
static double separate(E f,E x,double l,double h){
    tick();
    if(op(f)!=ADD) return scalar(quadrature(f,x,l,h));
    double a=separate(left(f),x,l,h);
    return a+separate(right(f),x,l,h);
}
E cas_peak_sum74(E f,E x,double l,double h){
    if(!isfinite(l) || !isfinite(h) || l>=h || !peak(f,x,l,h)) return 0;
    return real(separate(f,x,l,h));
}

static bool positive_factor(E f,E x,double l,double h,bool *found) {
    if(op(f)==MUL)
        return positive_factor(left(f),x,l,h,found) && positive_factor(right(f),x,l,h,found);
    int t=narrow_form(f,x,l,h);
    if(t==2) *found=true;
    return t>0;
}

static bool safe(E f,E x,double l,double h,bool *found){
    tick();
    if(!depends(f,x)) return isfinite(numeric(f,0,0));
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==DIV && positive_factor(b,x,l,h,found)){
        return safe(a,x,l,h,found);
    }
    if(k==POW && cas_exact_den(b)==1 && num(b)<0 && narrow_form(a,x,l,h)==2){
        *found=true;
        return true;
    }
    if(k==NEG) return safe(a,x,l,h,found);
    if(k==ADD || k==SUB || k==MUL || (k==DIV && !depends(b,x) && numeric(b,0,0)!=0))
        return safe(a,x,l,h,found) && safe(b,x,l,h,found);
    return polynomial_order(f,x)>=0;
}

bool cas_narrow74(E f,E x,double l,double h){
    bool found=false;
    return isfinite(l) && isfinite(h) && l<h && contains_kind(f,POW) &&
           safe(f,x,l,h,&found) && found;
}

/* Evaluate g(r+d)-g(r) without subtracting rounded ordinates. Limit
   this to shallow, smooth compositions. A different centre or a
   nonsmooth operation must fall back to the regular evaluator. */
static double delta(E f,E x,double r,double d,int depth){
    if(f==x) return d;
    if(depth>8) return NAN;
    if(!depends(f,x)) return 0;
    E a=left(f),b=right(f);
    int k=op(f);
    double p=delta(a,x,r,d,depth+1);
    if(!isfinite(p)) return NAN;
    if(k==NEG) return -p;
    if(k==ADD || k==SUB || k==MUL || k==DIV){
        double q=delta(b,x,r,d,depth+1);
        if(k==ADD) return p+q;
        if(k==SUB) return p-q;
        double u=numeric(a,x,r),v=numeric(b,x,r);
        if(k==MUL) return p*(v+q)+u*q;
        return (p-u*q/v)/(v+q);
    }
    double u=numeric(a,x,r);
    switch(k){
    case EXP:return exp(u)*expm1(p);
    case LOG:return log1p(p/u);
    case SQRT:return p/(sqrt(u+p)+sqrt(u));
    case SIN:return 2*cos(u+.5*p)*sin(.5*p);
    case COS:return -2*sin(u+.5*p)*sin(.5*p);
    case TAN:return sin(p)/(cos(u)*cos(u+p));
    case SINH:return 2*sinh(.5*p)*cosh(u+.5*p);
    case COSH:return 2*sinh(.5*p)*sinh(u+.5*p);
    /* tan((asin(v)-asin(u))/2)=(v-u)/(cos(asin(v))+cos(asin(u))). */
    case ASIN:case ACOS:
        return (k==ASIN?2:-2)*atan2(p,sqrt((1-u)*(1+u))+sqrt((1-u-p)*(1+u+p)));
    case ATAN:return atan2(p,1+u*(u+p));
    case TANH:return tanh(p)/(1+tanh(p)*tanh(u))/cosh(u)/cosh(u);
    case POW:{
        int n=cas_exact_num(b);
        if(cas_exact_den(b)!=1 || n<1 || n>32) {
            if(!depends(b,x) && u && p/u> -1)
                return numeric(f,x,r)*expm1(numeric(b,0,0)*log1p(p/u));
            if(!depends(a,x) && u>0)
                return numeric(f,x,r)*expm1(log(u)*delta(b,x,r,d,depth+1));
            return NAN;
        }
        double z=1,v=1;
        for(int j=1;j<n;j++){v*=u;z=z*(u+p)+v;}
        return p*z;
    }
    default:return NAN;
    }
}

double cas_peak_delta74(E f,E x,double r,double d){
    if(fabs(d)<=fabs(r)*.005) return delta(f,x,r,d,0);
    return numeric(f,x,r+d);
}

bool cas_peak_root74(E f,E x,double r,bool interior,E endpoint){
    if(!r || !isfinite(r) || (op(f)!=ADD && op(f)!=SUB)) return false;
    double h=fabs(r)*0x1p-24;
    double a=numeric(f,x,r-h),b=numeric(f,x,r+h);
    if(!isfinite(a) || !isfinite(b) || (a<0)==(b<0)) return false;
    double d=delta(f,x,r,h,0),y=numeric(f,x,r);
    if(!(isfinite(d) && d && fabs(y)<=0x1p-25*fabs(d) &&
         fabs((b-a)-2*d)<=.001*fabs(d))) return false;
    if(interior) return true;
    /* A nearby root just outside the interval cannot stand in for
       an endpoint. Require exact cancellation at the bound. */
    if(op(x)!=VAR || !endpoint || op(endpoint)!=NUM || contains_kind(f,REAL)) return false;
    int saved=mark();
    E z=subst(f,x,endpoint);
    bool exact=isint(z,0);
    rewind_pool(saved);
    return exact;
}
