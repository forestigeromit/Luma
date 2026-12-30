/* Bertrand series C/((k+h)^a log(k+j)^b log(log(k+l))^c), with optional
   alternating sign. Classify the original real tail before evaluating
   any numerical approximation. */
#include "integrate.h"

typedef struct {
    E x,weight,p[3];
    int shift[3];
    unsigned levels,inverse,grouped;
    bool alternating;
} Bertrand;

static E zero(void){ return integer(0); }
static E one(void){ return integer(1); }
static bool whole(E f){ return cas_exact_den(f)==1; }

static bool read_factor(Bertrand *s,E f,bool inverse)
{
    tick();
    int k=op(f);
    E u=left(f),v=right(f);
    if(!depends(f,s->x)){
        s->weight=binary(inverse?DIV:MUL,s->weight,f);
        return true;
    }
    if(k==NEG){
        s->weight=neg(s->weight);
        return read_factor(s,u,inverse);
    }
    if(k==MUL || k==DIV)
        return read_factor(s,u,inverse) && read_factor(s,v,inverse!=(k==DIV));
    if(k==POW && isint(u,-1)){
        if(polynomial_order(v,s->x)!=1) return false;
        E slope=diff(v,s->x),offset=subst(v,s->x,zero());
        if(!whole(slope) || !whole(offset)) return false;
        if(num(slope)%2) s->alternating=!s->alternating;
        if(num(offset)%2) s->weight=neg(s->weight);
        return true;
    }
    E base=k==POW || k==SQRT?u:f;
    E exponent=k==POW?v:k==SQRT?rat(1,2):one();
    if(depends(exponent,s->x)) return false;
    /* (k log k)^p and similar grouped factors may be distributed
       only when every base is positive throughout the interval. */
    if((k==POW || k==SQRT) && (op(base)==MUL || op(base)==DIV)){
        Bertrand inner={.x=s->x,.weight=one(),.p={zero(),zero(),zero()}};
        if(!read_factor(&inner,base,true) || inner.alternating ||
           !isint(inner.weight,1) || !inner.levels || (s->levels&inner.levels))
            return false;
        s->grouped|=inner.levels;
        s->levels|=inner.levels;
        if(!inverse) exponent=neg(exponent);
        for(int i=0;i<3;i++) if(inner.levels&(1u<<i)){
            s->p[i]=mul(exponent,inner.p[i]);
            s->shift[i]=inner.shift[i];
        }
        return true;
    }
    int level=0;
    while(op(base)==LOG && level<2){base=left(base);level++;}
    if(s->levels&(1u<<level)) return false;
    if(base!=s->x){
        if(polynomial_order(base,s->x)!=1 || !isint(diff(base,s->x),1)) return false;
        E h=subst(base,s->x,zero());
        if(!whole(h)) return false;
        s->shift[level]=num(h);
    }
    s->levels|=1u<<level;
    if(inverse) s->inverse|=1u<<level;
    s->p[level]=inverse?exponent:neg(exponent);
    return true;
}

/* An alternating series needs decay to zero, which also implies
   eventual monotonicity for these powers. A positive series needs
   integrable decay. Compare exponents lexicographically against
   (0,0,0) and (1,1,1) respectively. */
static E classify(const Bertrand *s,E value)
{
    E bound=integer(!s->alternating),bad=node(DIVERGES,0,0),result=bad;
    for(int i=2;i>=0;i--){
        E p=s->p[i];
        if(result!=bad) result=piece(node(EQ,p,bound),result,bad);
        result=piece(node(GT,p,bound),value,result);
    }
    extern E cas_series_zero73(E,E);
    result=cas_series_zero73(s->weight,result);
    return op(result)==DIVERGES?fail("Divergent series"):result;
}

/* A short decimal print of 1.00000000001 is 1. Keep its distance
   from the critical exponent visible inside a retained series so
   re-entering the answer does not cross a convergence boundary. */
E cas_log_power77(E base,E p)
{
    if(op(p)==REAL){
        double d=scalar(p)-1;
        if(!d) return base;
        if(fabs(d)<1e-5)
            return node(POW,base,node(d<0?SUB:ADD,one(),real(fabs(d))));
    }
    return power(base,p);
}

/* Share the canonical body with continuous boundary limits.
   Rebuild from limiting powers to avoid evaluating removable
   singularities in the original exponents at the endpoint. */
E cas_log_den741(E x,const E *p,const int *shift,int origin)
{
    E denom=one();
    for(int i=0;i<3;i++) if(!isint(p[i],0)){
        int64_t h=(int64_t)shift[i]-origin;
        if(h>INT32_MAX) return 0;
        E base=h?add(x,integer((int)h)):x;
        for(int j=0;j<i;j++) base=unary(LOG,base);
        denom=mul(denom,cas_log_power77(base,p[i]));
    }
    return denom;
}

E cas_bertrand77(E f,E x,E lo,E hi)
{
    if(!whole(lo) || contains_kind(f,IMAG) || contains_kind(f,INF)) return 0;
    Bertrand s={.x=x,.weight=one(),.p={zero(),zero(),zero()}};
    if(!read_factor(&s,f,false) || !(s.levels&6)) return 0;
    /* Each level has its own first term. Do not skip a zero numerator
       before checking the other factors or before testing their domain. */
    int64_t n=num(lo),t=n+s.shift[2];
    if(((s.levels&4) && t<2) || ((s.levels&2) && n+s.shift[1]<1))
        return fail("Logarithmic pole");
    bool skip=false,unknown=false;
    for(int i=0;i<2;i++) if((s.levels&(1u<<i)) && n+s.shift[i]<=i){
        if(s.grouped&(1u<<i)) return 0;
        double power=numeric(s.p[i],0,0);
        if((s.inverse&(1u<<i)) || power>0) return fail("Divide by zero");
        if(!(power<0) || n+s.shift[i]<i) unknown=true;
        skip=true;
    }
    if((s.levels&4) && t==2){
        /* log(log(2)) is negative. The first real power cannot be
           inferred from eventual positivity. */
        E c=s.p[2];
        if((s.grouped&4) || contains_kind(c,VAR)) return 0;
        if(!(op(c)==NUM && den(c)%2) &&
           !(op(c)==REAL && floor(scalar(c))==scalar(c))) return fail("Need real power");
    }
    if(unknown) return 0;
    /* Use the smallest shift as the new origin. All residual shifts
       are nonnegative, including when the user started at a negative k. */
    int origin=INT32_MAX;
    for(int i=0;i<3;i++) if((s.levels&(1u<<i)) && s.shift[i]<origin) origin=s.shift[i];
    n+=origin;
    if(skip) n++;
    if(n<1 || n>INT32_MAX) return 0;
    lo=integer((int)n);
    if(s.alternating && origin%2) s.weight=neg(s.weight);
    E denom=cas_log_den741(x,s.p,s.shift,origin);
    if(!denom) return 0;
    E sign=s.alternating?node(POW,integer(-1),x):one();
    E body=node(DIV,sign,denom);
    E held=node(FINITE_SUM,body,node(PAIR,x,node(PAIR,lo,hi)));
    return classify(&s,mul(s.weight,held));
}

/* Only recognize the canonical, positively indexed binder here.
   Do not inspect or evaluate user coefficients as part of this hook. */
bool cas_log_args77(E body,E x,E *p,int *h)
{
    if(op(body)!=DIV || !contains_kind(right(body),LOG)) return false;
    E sign=left(body);
    if(!isint(sign,1) && !(op(sign)==POW && isint(left(sign),-1) && right(sign)==x))
        return false;
    Bertrand s={.x=x,.weight=one(),.p={zero(),zero(),zero()}};
    if(!read_factor(&s,right(body),true) || !isint(s.weight,1) || s.alternating) return false;
    for(int j=0;j<3;j++){
        if(s.shift[j]<0) return false;
        p[j]=s.p[j];
        h[j]=s.shift[j];
    }
    return true;
}

static double gap(E p,double v)
{
    return op(p)==NUM?((double)num(p)-den(p))/den(p):v-1;
}

/* After y=log(log(x)), integrate exp(-A exp(y)-B y) y^-c,
   A=a-1, B=b-1. At A=0, take another log to keep the range
   bounded even when B is extremely small. At A=B=0 the integral
   is elementary. An increasing lower bound on the negative log
   derivative bounds the remaining integral at the upper cutoff. */
static double kernel(double t,double a,double b,double c)
{
    return exp(-a*exp(t)-b*t-(c?c*log(t):0));
}

static double tail_integral(double y,const E *p,double a,double b,double c,int *quota)
{
    extern const double cas_nodes78[],cas_weights78[];
    a=gap(p[0],a);
    b=gap(p[1],b);
    if(a==0){
        double d=gap(p[2],c);
        if(b==0) return d>0?pow(y,-d)/d:NAN;
        a=b;b=d;c=0;y=log(y);
    }
    if(!(a>0)) return NAN;
    double total=0,err=0;
    for(;;){
        if(*quota<12 || !(y<100)) return NAN;
        *quota-=12;
        tick();
        double t=a*exp(y),v=fabs(c)/y;
        double rate=t+b-v;
        if(rate>0 && kernel(y,a,b,c)<=2e-15*rate*total) return total;
        /* Resolve the exponential over each 12-point Gaussian panel.
           The change of the exponent is at most 4 over a panel. */
        double h=fmin(.25,2/(1.65*t+fabs(b)+v)),mid=y+h;
        double z=0;
        for(int j=0;j<6;j++){
            double d=h*cas_nodes78[j];
            z+=cas_weights78[j]*(kernel(mid+d,a,b,c)+kernel(mid-d,a,b,c));
        }
        double term=h*z-err,next=total+term;
        if(!isfinite(next)) return NAN;
        err=(next-total)-term;
        total=next;
        y+=2*h;
    }
}

/* Taylor coefficients at x=N*(1+t). For H=log(1+G), the relation
   (1+G) H'=G' gives each coefficient using only its predecessors. */
static void log_series(double *h,const double *g,double level)
{
    h[0]=0;
    for(int n=1;n<=7;n++){
        double d=0;
        for(int j=1;j<n;j++) d+=j*h[j]*g[n-j];
        h[n]=(g[n]-d/n)/level;
    }
}

static double endpoint(double m,double a,double b,double c,bool alt,const int *h)
{
    static const double ordinary[]={-1./12,1./120,-1./252,1./240};
    static const double alternating[]={-.25,.125,-.25,17./16};
    const double *weights=alt?alternating:ordinary;
    int mem=scratch_mark();
    double *u=scratch(32*sizeof(double)),*v=u+8,*w=v+8,*d=w+8;
    for(int j=1;j<=7;j++) u[j]=(j%2?1.:-1.)/j;
    log_series(v,u,log(m+h[2]));
    log_series(w,v,log(log(m+h[2])));
    if(h[1]!=h[2]) log_series(v,u,log(m+h[1]));
    /* Convert each local expansion at m+h to the common scale m. */
    double r=m/(m+h[0]),s=m/(m+h[1]),t=m/(m+h[2]);
    for(int i=1;i<=7;i++){
        a*=r;b*=s;c*=t;
        u[i]=-(a*u[i]+b*v[i]+c*w[i])*i;
    }
    d[0]=1;
    double sum=.5,scale=1;
    for(int n=1;n<=7;n++){
        double t=0;
        for(int j=1;j<=n;j++) t+=u[j]*d[n-j];
        d[n]=t/n;
        scale/=m;
        if(n%2) sum+=scale*d[n]*weights[n/2];
    }
    scratch_release(mem);
    return sum;
}

static double term(double n,double a,double b,double c,const int *h)
{
    double l=log(n+h[0]),ll=b?log(h[0]==h[1]?l:log(n+h[1])):0;
    double z=c?(b && h[1]==h[2]?ll:log(log(n+h[2]))):1;
    return exp(-a*l-b*ll-(c?c*log(fabs(z)):0));
}

/* Euler-Maclaurin for positive terms; the alternating endpoint
   coefficients come from 1/(1+exp(t)). Both use derivatives through
   order seven, beyond an explicit, compensated prefix. */
double cas_log_value77(const E *p,const int *h,double a,double b,double c,
                       double m,bool alt,int *quota)
{
    if(!(m>=1 && m<=INT32_MAX) || (b && m+h[1]<2) || (c && m+h[2]<2) ||
       !isfinite(a) || !isfinite(b) || !isfinite(c) ||
       fabs(a)>96 || fabs(b)>96 || fabs(c)>96) return NAN;
    int bound=!alt;
    if(a<bound || (a==bound && (b<bound || (b==bound && c<=bound)))) return NAN;
    double total=0,err=0,size=0;
    if(m+h[2]==2 && c!=0){
        E power=p[2];
        if(!(op(power)==NUM && den(power)%2) && floor(c)!=c) return NAN;
        bool odd=op(power)==NUM?num(power)%2!=0:fmod(c,2)!=0;
        total=(odd!=(alt && (int)m%2)?-1:1)*term(m,a,b,c,h);
        size=fabs(total);
        m++;
    }
    double cutoff=fmax(128,8*(fabs(a)+fabs(b)+fabs(c)));
    for(;m<cutoff;m++){
        if(*quota<=0) return NAN;
        (*quota)--;
        if(!((int)m&15)) tick();
        double t=term(m,a,b,c,h);
        size+=t;
        double part=(alt && (int)m%2?-t:t)-err,next=total+part;
        err=(next-total)-part;
        total=next;
    }
    double end=term(m,a,b,c,h)*endpoint(m,a,b,c,alt,h);
    if(alt) total+=(int)m%2?-end:end;
    else {
        extern double cas_shift_integral78(double *,const int *,double,double,double,int *);
        double y=log(log(m));
        if(h[0] || h[1] || h[2])
            total+=cas_shift_integral78(&y,h,gap(p[0],a),b,c,quota);
        if(y>0) total+=tail_integral(y,p,a,b,c,quota);
        total+=end;
    }
    if(!isfinite(total) || size>1e5*fmax(1,fabs(total))) return NAN;
    return total;
}
