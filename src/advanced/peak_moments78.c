/* Narrow affine densities with a polynomial weight, on finite intervals.
   Integrate in t = scale*(m*x+c); never reconstruct x near the peak.
   A signed odd moment across zero is the integral on the *unmatched*
   flank alone, even if both complete half moments round to the same
   number. For a rational tail invert t first to keep 0 <= t <= 1. */
#include "integrate.h"
#include <float.h>
extern double cas_shift76(E,E,E);
extern double cas_peak_area76(double,double,double,int);
extern double cas_gamma_tail74(double,double);
extern double cas_gamma_scaled76(double,double,double);

static double ip(double x,int n) {
    double v=1;
    while(n) {
        if(n&1) v*=x;
        if(!(n/=2)) break;
        x*=x;
    }
    return v;
}

/* Short intervals have a smooth bounded integrand. Keep the width
   separate, including when a+d == a in binary64 arithmetic. */
static double local(double a,double d,int n,int p,int q) {
    static const double u[]={.09501250983763744,.2816035507792589,.4580167776572274,
        .6178762444026438,.755404408355003,.8656312023878318,.9445750230732326,.9894009349916499};
    static const double w[]={.1894506104550685,.1826034150449236,.16915651939500254,
        .14959598881657673,.12462897125553387,.09515851168249278,.06225352393864789,.027152459411754095};
    double area=0;
    int count=d>.5?4:d>.25?2:1;
    for(int i=0;i<count;i++){
        tick();
        double h=d/(2*count),mid=a+(2*i+1)*h;
        for(int j=0;j<8;j++) for(int k=-1;k<=1;k+=2){
            double t=mid+k*h*u[j];
            area+=w[j]*ip(t,n)*(p?1/ip(1+t*t,p):exp(-ip(t,q)));
        }
    }
    return area*(d/(2*count));
}
static double flank(double a,double b,double d,int n,int p,int q) {
    if(!(d>0)) return d==0?0:NAN;
    if(p){
        if(b<=1) return local(a,d,n,p,q);
        int other=2*p-2-n;
        if(a>=1) return local(1/b,(d/b)/a,other,p,q);
        return local(a,1-a,n,p,q)+local(1/b,(b-1)/b,other,p,q);
    }
    if(!n && q==2) return cas_peak_area76(a,b,d,0);
    double lo=ip(a,q),hi=ip(b,q);
    if(lo>1100) return 0;
    if(hi-lo<=.5 || b<=1) return local(a,d,n,0,q);
    double s=(n+1.)/q;
    /* Below the mode, subtract lower tails. Above it, subtract
       upper tails. The close-endpoint case was handled above. */
    if(hi<s+1){
        double r=cas_gamma_scaled76(s,hi,ip(b,n+1));
        double l=a?cas_gamma_scaled76(s,lo,ip(a,n+1)):0;
        return (r-l)*tgamma(s)/q;
    }
    double l=lo<s+1?tgamma(s)*(1-cas_gamma_scaled76(s,lo,ip(a,n+1))):cas_gamma_tail74(s,lo);
    return (l-cas_gamma_tail74(s,hi))/q;
}

typedef struct {
    E base,weight,second;
    double scale,amp,extra;
    int p,q,budget,exp10;
} Density;
static double scalar_part(E *v,E x){
    double w=1;
    for(;;){
        int k=op(*v);
        if(k==NEG){w=-w;*v=left(*v);continue;}
        if(k!=MUL && k!=DIV) return w;
        E a=left(*v),b=right(*v);
        if(k==MUL && depends(b,x)){E z=a;a=b;b=z;}
        if(depends(b,x)) return w;
        double n=numeric(b,0,0);
        w*=k==MUL?n:1/n; *v=a;
    }
}
/* Only exp(-K*u^q), exp(-K*abs(u)), and (A+K*u^2)^(-p)
   with positive constants are accepted. */
static bool kernel(Density *r,E v,E x,int p){
    double k=1,base=1;
    if(p){
        if(op(v)!=ADD || p>12 || r->base) return false;
        E a=left(v),b=right(v);
        if(depends(a,x)){E z=a;a=b;b=z;}
        if(depends(a,x)) return false;
        base=numeric(a,0,0);
        if(!(base>0) || !isfinite(base)) return false;
        v=b;
    } else k=-1;
    k*=scalar_part(&v,x)/base;
    if(!(k>0) || !isfinite(k)) return false;
    int q=0;
    if(!p && op(v)==ABS) q=1;
    if(op(v)==POW && cas_exact_den(right(v))==1) q=num(right(v));
    if(q!=2 && (p || (q!=1 && q!=4 && q!=6 && q!=8))) return false;
    if(q==1 && op(v)!=ABS) return false;
    v=left(v);
    if(polynomial_order(v,x)!=1) return false;
    double scale=q==1?k:q==2?sqrt(k):pow(k,1./q);
    if(r->base) {
        if(r->second || r->p || q!=2 || r->q!=2) return false;
        r->second=v; r->extra=scale;return true;
    }
    r->amp/=ip(base,p); r->p=p; r->q=q;
    r->base=v;r->scale=scale;
    return true;
}
static bool read_density(Density *r,E f,E x,bool inv){
    if(--r->budget<0) return false;
    if(!depends(f,x)){
        double a=numeric(f,0,0);
        if(!a || !isfinite(a)) return false;
        r->amp*=inv?1/a:a;return true;
    }
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==MUL || k==DIV)
        return read_density(r,a,x,inv) && read_density(r,b,x,inv!=(k==DIV));
    if(k==NEG){r->amp=-r->amp;return read_density(r,a,x,inv);}
    if(!inv && k==EXP) return kernel(r,a,x,0);
    if(inv){
        int p=1;
        if(k==POW && cas_exact_den(b)==1 && num(b)>0){p=num(b);f=a;}
        return kernel(r,f,x,p);
    }
    if(k==POW && cas_exact_den(b)==1 && num(b)<0 && num(b)>=-12)
        return kernel(r,a,x,-num(b));
    if(r->weight) return false;
    r->weight=f;
    return true;
}

/* Combine two positive Gaussians by orthogonal projection onto the
   line of their standardized coordinates. Perpendicular distance is
   computed from the two shifts, independently of either endpoint. */
extern E *cas_peak_line78(E,E,int *);
static double separation(E m,E c,E slope,E offset){
    /* Peel explicit displacements before multiplying either centre by
       a slope. Otherwise cancellation of the rational origins can erase
       a displacement smaller than the available mantissa. */
    double k=numeric(slope,0,0)/numeric(m,0,0),delta=0;
    for(int j=0;j<2;j++){
        E *p=j?&offset:&c;
        for(int i=0;i<8 && (op(*p)==ADD || op(*p)==SUB);i++){
            double u=numeric(right(*p),0,0);
            if(!(fabs(u)<.01*fabs(numeric(left(*p),0,0)))) break;
            delta+=(j?1:-k)*(op(*p)==ADD?u:-u);
            *p=left(*p);
        }
    }
    if(m==slope) return delta+cas_shift76(integer(1),offset,neg(c));
    return delta+cas_shift76(m,offset,neg(mul(slope,c)))/numeric(m,0,0);
}
/* Strip an explicitly shared endpoint before rounding.  If only
   one side was written as a shifted bound, put it first. */
static double gap(E u,E v){
    if(u==v) return 0;
    if((op(u)==SUB || op(u)==ADD) && left(u)==v)
        return (op(u)==SUB?-1:1)*numeric(right(u),0,0);
    if((op(v)==SUB || op(v)==ADD) && left(v)==u)
        return (op(v)==SUB?1:-1)*numeric(right(v),0,0);
    if(op(u)==op(v) && (op(u)==ADD || op(u)==SUB) && left(u)==left(v))
        return (op(u)==SUB?-1:1)*cas_shift76(integer(1),right(u),neg(right(v)));
    return cas_shift76(integer(1),u,neg(v));
}
/* Return exp(t^2) times the Gaussian tail.  The continued
   fraction stays in range for t far outside the visible peak. */
static double scaled_tail(double t) {
    if(t<4) return exp(t*t)*cas_peak_area76(t,40,40-t,0);
    double d=0;
    for(int i=56;i>0;i--) d=.5*i/(t+d);
    return .5/(t+d);
}
static double joined(Density *r,E x,E lo,E hi,E m,E c,double rate,double a,double b) {
    int order;
    E *s=cas_peak_line78(r->second,x,&order);
    if(order!=1 || r->weight) return NAN;
    double g=r->extra*numeric(s[1],0,0),h=hypot(rate,g);
    if(!(fabs(g)>1.e4) || !isfinite(h)) return NAN;
    double u=rate/h,v=g/h;
    double off=separation(m,c,s[1],s[0])*r->extra*u;
    if(!isfinite(off) || fabs(off)>2000) return NAN;
    double l=a*u+cas_shift76(s[1],lo,s[0])*r->extra*v;
    double t=b*u+cas_shift76(s[1],hi,s[0])*r->extra*v;
    double d=t-l;
    if(fabs(d)<.05*fabs(l)) d=gap(hi,lo)*h;
    if(!isfinite(l) || !isfinite(t) || !d || !isfinite(d)) return NAN;
    if(d<0){double z=t;t=l;l=z;d=-d;r->amp=-r->amp;}
    if(t<=0){double z=t;t=-l;l=-z;}
    double area,loss=off*off;
    if(l<=0) area=cas_peak_area76(l,t,d,0);
    else {
        if(l>2000) return NAN;
        loss+=l*l;
        double change=d*(l+t);
        if(change>.5) area=scaled_tail(l)-exp(-change)*scaled_tail(t);
        else {
            /* The residual decays by at most exp(1/2). */
            double u=-2*l*d,v=-2*d*d,z=1,y=u,sum=1+.5*y;
            for(int i=2;i<=30;i++){
                double term=(u*y+v*z)/i;
                z=y; y=term; sum+=y/(i+1);
            }
            area=d*sum;
        }
    }
    if(!(area>0)) return NAN;
    double result=(r->amp/h)*area*exp(-loss);
    if(isfinite(result) && fabs(result)>1e-300) return result;
    double offset=log(fabs(r->amp))-log(h)+log(area);
    int n=(int)floor((offset-loss)/2.302585092994045684);
    double y=exp(((-loss-n*2.30258464813232421875)-n*4.4486172146526797e-7)+offset);
    r->exp10=n;
    return copysign(y,r->amp);
}
static double measured(Density *r,E x,E lo,E hi,bool *zero){
    int order,n=0;
    E *s=cas_peak_line78(r->base,x,&order);
    if(order!=1) return NAN;
    E m=s[1],c=s[0];
    double rate=r->scale*numeric(m,0,0);
    if(!(fabs(rate)>1.e4) || !isfinite(rate)) return NAN;
    double a=cas_shift76(m,lo,c)*r->scale,b=cas_shift76(m,hi,c)*r->scale;
    if(!isfinite(a) || !isfinite(b)) return NAN;
    if(r->second) return joined(r,x,lo,hi,m,c,rate,a,b);
    bool absolute=false;
    double factor=1;
    if(r->weight){
        E w=r->weight;
        n=1;
        if(op(w)==POW && cas_exact_den(right(w))==1){
            n=num(right(w));w=left(w);
        }
        /* In the reciprocal chart the exponent is 2*p-2-n.
           Every nonnegative exponent fits through p=12, even though
           n can exceed 16. */
        if(n<1 || (r->p ? n>2*r->p-2 : n>22)) return NAN;
        if(op(w)==ABS){absolute=true;w=left(w);}
        if(w!=r->base){
            if(polynomial_order(w,x)!=1) return NAN;
            E *t=cas_peak_line78(w,x,&order);
            if(order!=1 || !isint(sub(mul(m,t[0]),mul(c,t[1])),0)) return NAN;
            factor=numeric(t[1],0,0)/numeric(m,0,0);
            if(absolute) factor=fabs(factor);
        }
    }
    double width=b-a;
    if(fabs(width)<.05*fabs(a)) width=rate*gap(hi,lo);
    if(!isfinite(width) || !width) return NAN;
    if(width<0){double tmp=a;a=b;b=tmp;rate=-rate;width=-width;}
    bool odd=(n&1)&&!absolute;
    if(b<=0 || (odd && -a>b)){
        double tmp=-a;a=-b;b=tmp;
        if(odd) rate=-rate;
    }
    if(odd && a<0){
        /* Odd moments on [-a,b] only see the part past min(a,b). */
        a=-a;
        width=b-a;
        if(width<1e-5*b){
            if(((op(lo)==SUB && op(hi)==ADD) || (op(hi)==SUB && op(lo)==ADD))
               && left(lo)==left(hi) && isint(add(mul(m,left(lo)),c),0)){
                E u=op(lo)==ADD?right(lo):right(hi);
                E v=op(lo)==SUB?right(lo):right(hi);
                if(u==v){*zero=true;return 0;}
                width=fabs(rate*gap(u,v));
            }else{
                E total=binary(ADD,binary(MUL,m,binary(ADD,lo,hi)),cas_scale(2,c));
                if(isint(total,0)){*zero=true;return 0;}
                if(op(total)==NUM) width=fabs(scalar(total))*r->scale;
                else if(width<1e-8*b) return NAN;
            }
            if(!width) return NAN;
        }
    }
    double area=a<0?flank(0,-a,-a,n,r->p,r->q)+flank(0,b,b,n,r->p,r->q)
                   :flank(a,b,width,n,r->p,r->q);
    if(!(area>0) || !isfinite(area)) return NAN;
    double y=r->amp/rate;
    for(int i=0;i<n;i++) y*=factor/r->scale;
    y*=area;
    if(!isfinite(y) || !y)
        y=copysign(exp(log(fabs(r->amp))-log(fabs(rate))+n*(log(fabs(factor))-log(r->scale))+log(area)),
                 ((factor<0 && (n&1))?-1:1)*copysign(1,r->amp)*copysign(1,rate));
    return y;
}

E cas_moment78(E f,E x,E lo,E hi) {
    if(op(f)==ADD || op(f)==SUB || scratch_available()<2048 ||
       (!contains_kind(f,POW) && !contains_kind(f,ABS))) return 0;
    CasCheckpoint old=cas_checkpoint();
    Density r={.amp=1,.budget=32};
    bool zero=false;
    double value=NAN;
    if(read_density(&r,f,x,false) && r.base && isfinite(r.amp) && r.amp &&
       (r.weight || r.second || (!r.p && r.q>2)))
        value=measured(&r,x,lo,hi,&zero);
    cas_rewind(old.mem,old.pool);
    if(zero) return integer(0);
    if(r.exp10 && value && isfinite(value))
        return node(MUL,real(value),node(POW,integer(10),integer(r.exp10)));
    return isfinite(value) && value?real(value):0;
}

