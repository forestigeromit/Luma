/* Real powers near the endpoints of a power series. */
#include "integrate.h"
static const double pi=3.14159265358979323846;

/* Remove the simple pole before a floating-point conversion of
   (d+1)/d can lose digits of the small difference from one. */
static double regular(double h)
{
    return .57721566490153286061+h*(.072815845483676725-.004845181596436159*h);
}
double cas_zeta_ratio76(E p)
{
    double gap=((double)num(p)-den(p))/den(p);
    if(!gap) return NAN;
    if(fabs(gap)<1e-4) return 1/gap+regular(gap);
    return zeta_value(scalar(p));
}

/* Sum n^s q^n, s>0, by periodizing t^s exp(-lambda*t) on t>=0.
   Its transform is Gamma(v)/(lambda+i*w)^v, v=1+s. The frequencies
   are 2*pi*j for q positive, (2*j+1)*pi for q negative. Separate
   the zero frequency, then expand each conjugate pair in lambda/w.
   The resulting zeta series is absolutely convergent for lambda<d.
   No analytic continuation of a divergent endpoint is used here. */
double cas_power_edge76(double q,double s,int m,double lambda,int *quota)
{
    if(!(lambda>0 && lambda<.4 && s>0 && s<=64 && m>=1 && m<=64)) return NAN;
    /* Once the start lies well beyond the peak, subtracting a long
       prefix can cancel the entire tail. The absolute term ratio is
       already below one and decreases monotonically here. */
    if(m*lambda>s+4) {
        double term=pow(q,m)*pow(m,s),sum=0,err=0;
        for(int j=m;*quota>0;j++) {
            (*quota)--;
            if(!(j&15)) tick();
            double a=term-err,next=sum+a;
            err=(next-sum)-a;
            sum=next;
            double r=q*pow(1+1./j,s);
            term*=r;
            if(fabs(term)<=2e-15*fabs(sum)*(1-fabs(r))) return sum;
        }
        return NAN;
    }
    const bool alt=q<0;
    double d=alt?pi:2*pi,v=1+s,h=lambda/d;
    int n=(int)(s+.5);
    double t=(pi*.5)*(s-n),sn=sin(t),cs=cos(t);
    double u=1,total=0,err=0;
    for(int j=0;;j++) {
        if(j>128 || *quota<=0) return NAN;
        if(!(j&7)) tick();
        (*quota)--;
        double order=v+j,co;
        switch((n+j)&3) {
        case 0:co=-sn; break;
        case 1:co=-cs; break;
        case 2:co=sn; break;
        default:co=cs; break;
        }
        double w;
        if(!j && s<1e-4)
            w=-(pi*.5)*(t?sin(t)/t:1)*(1+s*regular(s));
        else w=co*zeta_value(order);
        if(alt) w*=1-pow(2,-order);
        double a=(j&1?-u:u)*w-err,next=total+a;
        err=(next-total)-a;
        total=next;
        double r=order*h/(j+1);
        u*=r;
        /* Successive majorant ratios decrease and zeta(v+j)<=2
           for j>=1. A zero cosine does not terminate the expansion. */
        if(r<1 && 2*u<=2e-16*fabs(total)*(1-r)) break;
    }
    double answer=2*total*pow(d,-v);
    if(!alt) answer+=pow(lambda,-v);
    answer*=tgamma(v);
    for(int k=1;k<m;k++) answer-=pow(q,k)*pow((double)k,s);
    return answer;
}

/* Ordinary moments of high order near q=-1 lose most of their
   significant digits when alternating polynomial terms cancel. */
E cas_edge_moment76(E p,E q,E x,E lo,int degree)
{
    if(degree<1 || degree>64 || cas_exact_den(lo)!=1 ||
       num(lo)<0 || num(lo)>64 || !(op(q)==REAL || op(q)==NUM)) return 0;
    double value=scalar(q);
    if(!(value<-.75 && value>-1)) return 0;
    if(p!=x && !(op(p)==POW && left(p)==x && isint(right(p),degree))) return 0;
    int m=num(lo)?num(lo):1;
    if(op(q)==NUM) {
        if(value>-.99 || degree<4) return 0;
        E body=node(DIV,node(POW,q,x),node(POW,x,integer(-degree)));
        return node(FINITE_SUM,body,node(PAIR,x,node(PAIR,integer(m),node(INF,0,0))));
    }
    int quota=128;
    double r=cas_power_edge76(value,degree,m,-log(-value),&quota);
    return isfinite(r)?real(r):0;
}

bool cas_replay_series76(E f,E x,E y)
{
    if(contains_kind(y,ZETA_FN) && contains_kind(y,LOG)) return true;
    if(op(f)!=MUL && op(f)!=DIV) return false;
    E p=right(f);
    if(op(f)==MUL && op(left(f))==POW && left(left(f))==x) p=left(f);
    return op(p)==POW && left(p)==x && cas_exact_den(right(p))==1 &&
           (num(right(p))>=2 || num(right(p))<=-2);
}

/* Recognize C/(n log(n)^p) and its alternating counterpart from n>=2.
   The integral test gives p>1. In the alternating series the terms
   eventually decrease to zero for every real p. */
static E log_order(E v,E j)
{
    if(op(v)!=MUL || (left(v)!=j && right(v)!=j)) return 0;
    E t=left(v)==j?right(v):left(v),h=op(t)==POW || op(t)==SQRT?left(t):t;
    if(op(h)!=LOG || left(h)!=j) return 0;
    return op(t)==POW?right(t):op(t)==SQRT?rat(1,2):integer(1);
}

E cas_log_order76(E f,E j)
{
    if(op(f)!=DIV) return 0;
    return log_order(right(f),j);
}

E cas_log_sum76(E f,E x,E lo,E hi)
{
    if(op(f)!=DIV || cas_exact_den(lo)!=1 || contains_kind(f,IMAG)) return 0;
    E top=left(f),v=right(f),one=integer(1);
    if(op(top)==DIV && right(top)==x) { v=mul(x,v); top=left(top); }
    E p=log_order(v,x);
    if(!p || depends(p,x)) return 0;
    bool alt=false;
    E c=top;
    if(depends(top,x)) {
        if(op(top)!=POW || !isint(left(top),-1)) return 0;
        E arg=right(top);
        if(polynomial_order(arg,x)!=1) return 0;
        E slope=diff(arg,x),shift=subst(arg,x,integer(0));
        if(cas_exact_den(slope)!=1 || cas_exact_den(shift)!=1) return 0;
        alt=num(slope)%2!=0;
        c=integer(num(shift)%2?-1:1);
    }
    if(num(lo)<1) return fail("Logarithmic pole");
    if(num(lo)==1) return fail("Divide by zero");
    E value=node(DIVERGES,0,0);
    if(alt || !(numeric(p,0,0)<=1)) {
        E sign=alt?node(POW,integer(-1),x):one;
        if(op(p)==REAL && fabs(scalar(p)-1)<1e-5){
            extern E cas_log_power77(E,E);
            v=mul(x,cas_log_power77(unary(LOG,x),p));
        }
        E body=node(DIV,sign,v);
        E held=node(FINITE_SUM,body,node(PAIR,x,node(PAIR,lo,hi)));
        E y=mul(c,held);
        value=!alt && contains_kind(p,VAR)?piece(node(GT,p,one),y,value):y;
    }
    extern E cas_series_zero73(E,E);
    value=cas_series_zero73(c,value);
    return op(value)==DIVERGES?fail("Divergent series"):value;
}

/* On the non-alternating tail Euler-Maclaurin uses the exact
   integral log(N)^(1-p)/(p-1). For u=1/log(N), define A_r by
   f^(r)=(-1)^r f(N) N^-r A_r(u), f(N)=1/(N log(N)^p).
   A_{r+1}=(r+1+p*u)A_r+u^2 A'_r. */
double cas_log_tail76(E exponent,double p,double m,bool alt,int *quota)
{
    if(!isfinite(p) || p>512 || !(m>=2) || m>INT32_MAX) return NAN;
    if(alt) {
        enum { N=64 };
        if(p< -12 || *quota<N) return NAN;
        *quota-=N;
        int mem=scratch_mark();
        double *a=scratch(N*sizeof(double)),sum=0,step=fmod(m,2)?-.5:.5;
        for(int j=0;j<N;j++) a[j]=pow(log(m+j),-p)/(m+j);
        for(int n=N;n>0;n--,step*=.5) {
            tick();
            sum+=step*a[0];
            for(int j=1;j<n;j++) a[j-1]-=a[j];
        }
        scratch_release(mem);
        return sum;
    }
    if(!(p>1)) return NAN;
    double gap=op(exponent)==NUM?((double)num(exponent)-den(exponent))/den(exponent):p-1;
    double total=0,err=0;
    while(m<64 || m<2*p) {
        if(*quota<=0) return NAN;
        (*quota)--;
        tick();
        double y=pow(log(m),-p)/m-err,next=total+y;
        err=(next-total)-y;
        total=next;
        m++;
    }
    double l=log(m),a[8]={1},scale=pow(l,-p)/m;
    double tail=pow(l,-gap)/gap+.5*scale;
    static const double weights[]={1./12,-1./720,1./30240,-1./1209600};
    for(int r=1;r<=7;r++) {
        for(int i=r;i>0;i--) a[i]=r*a[i]+(p+i-1)*a[i-1];
        a[0]*=r;
        scale/=m;
        if(r%2) {
            double v=a[r];
            for(int i=r;i>0;i--) v=v/l+a[i-1];
            tail+=weights[r/2]*scale*v;
        }
    }
    return total+tail;
}
