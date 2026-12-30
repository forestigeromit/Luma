/* Oscillatory quadrature with exact endpoint phases where available.
   The phase is factored from the envelope. Decline unknown shape,
   unresolved poles, and remainders beyond the precision target. */
#include "integrate.h"

typedef struct { double re,im; } Pair;
typedef struct { double a,b,c,d,e,h; } Envelope;
static const double pi=3.14159265358979323846;
static bool wave(E t) { return op(t)==SIN || op(t)==COS; }
static bool poly(E f,E x,double *p) {
    int n=polynomial_order(f,x);
    if(n<0 || n>2) return false;
    E *a=cas_dense_poly(f,x,&n);
    for(int i=0;i<=2;i++) {
        p[i]=i>n?0:numeric(a[i],0,0);
        if(!isfinite(p[i])) return false;
    }
    return true;
}
static Pair direction(E phase,E x,double t) {
    if(fabs(t)<1e9 && t==floor(t)) {
        E b=subst(phase,x,integer((int)t));
        E turns=cas_pi_turns(b);
        if(turns && op(turns)==NUM)
            return (Pair){numeric(unary(COS,b),0,0),numeric(unary(SIN,b),0,0)};
    }
    double r=numeric(phase,x,t);
    return (Pair){cos(r),sin(r)};
}
enum { TERMS=28 };
/* For A(x)=exp(a*x^2+b*x+c)/(d*x^2+e*x+h), |A^(n)| is bounded
   by n!/r^n times a disk maximum. Integrate that upper bound over
   the requested interval before relying on the endpoint expansion. */
static bool bounded(const Envelope *p,double w,double l,double h) {
    double r=1;
    if(p->d) {
        double d2=p->h/p->d-.25*(p->e/p->d)*(p->e/p->d);
        if(!(d2>0)) return false;
        r=.75*sqrt(d2);
    }
    if(p->a>0) return false;
    if(p->a<0) r=fmin(r,1/sqrt(-p->a));
    else if(p->b) r=fmin(r,1/fabs(p->b));
    if(!(fabs(r*w)>40)) return false;
    double bound;
    if(p->a<0) {
        /* Enlarge the peak by r on both sides in the real direction.
           The imaginary displacement contributes at most exp(-a*r^2). */
        bound=exp(p->c-.25*p->b*p->b/p->a-p->a*r*r)*(2*r+sqrt(-pi/p->a));
    } else if(p->b) {
        double end=p->b>0?h:l;
        if(!isfinite(end)) return false;
        bound=exp(p->c+p->b*end+r*fabs(p->b))/fabs(p->b);
    } else {
        if(!isfinite(l) || !isfinite(h)) return false;
        bound=exp(p->c)*(h-l);
    }
    if(p->d) {
        double d2=p->h/p->d-.25*(p->e/p->d)*(p->e/p->d);
        bound/=fabs(p->d)*(d2-r*r);
    } else bound/=fabs(p->h);
    if(!isfinite(bound)) return false;
    for(int i=1;i<=TERMS;i++) bound*=i/fabs(w*r);
    return bound<2e-21;
}
/* Integrate by parts n times. Compute normalized Taylor coefficients
   from the two quadratic polynomials, without repeated symbolic diff. */
static double endpoint(const Envelope *p,E u,E x,double w,double t,bool sine) {
    if(!isfinite(t)) return 0;
    double q=(p->d*t+p->e)*t+p->h,k=2*p->a*t+p->b,d=2*p->d*t+p->e;
    double e=exp((p->a*t+p->b)*t+p->c),em=0,v=e/q,vm=0;
    Pair angle=direction(u,x,t);
    double s=sine?-angle.re:angle.im,c=sine?angle.im:angle.re;
    double scale=1/w,sum=0,comp=0;
    for(int j=0;j<TERMS;j++) {
        tick();
        double term=scale*v*((j&1)?c:s);
        if(j&2) term=-term;
        double a=term-comp,y=sum+a;
        comp=(y-sum)-a;
        sum=y;
        double next=(k*e+2*p->a*em)/(j+1);
        em=e; e=next;
        next=(e-d*v-p->d*vm)/q;
        vm=v; v=next;
        scale*=(j+1)/w;
    }
    return sum;
}
static E linear(E f,E d,E g,E x,double l,double h) {
    E u=left(f);
    double a[3]={0},q[3]={1,0,0};
    if((!d && !g) || (g && (op(g)!=EXP || !poly(left(g),x,a))) ||
       (d && (!poly(d,x,q) || !q[2]))) return 0;
    double w=numeric(diff(u,x),0,0);
    Envelope p={a[2],a[1],a[0],q[2],q[1],q[0]};
    if(!isfinite(w) || !bounded(&p,w,l,h)) return 0;
    double y=endpoint(&p,u,x,w,h,op(f)==SIN)-endpoint(&p,u,x,w,l,op(f)==SIN);
    return isfinite(y)?real(y):0;
}
extern double cas_fresnel_end(double,double,bool,bool);
/* Integral from 0 to t of exp(b*x+i*a*x^2). A finite endpoint
   uses unit-interval moments I_j. Integration by parts lowers the
   index by two. On a decaying ray the gamma moments obey the same
   recurrence without the boundary exponential. */
static double moment(double a,double b,double t,bool sine) {
    if(!t) return 0;
    if(isinf(t)) {
        if(!(b<0) || b*b>4*fabs(a)) return NAN;
        double base=sqrt(pi/(8*fabs(a)));
        Pair c[2]={{base,a>0?base:-base},{0,b/(2*a)}};
        double sum=0;
        for(int j=0;j<56;j++) {
            if(!(j&7)) tick();
            Pair z=c[j&1];
            sum+=sine?z.im:z.re;
            double factor=b*b/(2*a*(j+2));
            c[j&1]=(Pair){-z.im*factor,z.re*factor};
        }
        return sum;
    }
    double v=a*t*t,r=b*t;
    if(r< -4 || r>20 || fabs(v)<48 || !isfinite(v)) return NAN;
    double n=sqrt(fabs(v)/(pi/2)),scale=1;
    Pair e={cos(v),sin(v)},c[2]={
        {cas_fresnel_end(n,fabs(v),false,false)/n,
         cas_fresnel_end(n,fabs(v),true,false)/(v<0?-n:n)},
        {e.im/(2*v),(1-e.re)/(2*v)}
    };
    double sum=0;
    for(int j=0;j<=92;j++) {
        if(!(j&7)) tick();
        Pair z=c[j&1];
        sum+=scale*(sine?z.im:z.re);
        c[j&1]=(Pair){(e.im-(j+1)*z.im)/(2*v),((j+1)*z.re-e.re)/(2*v)};
        scale*=r/(j+1);
        if(fabs(scale)<1e-21) break;
    }
    return sum*t;
}
extern double cas_monomial620(double,double,int,bool);
static E core(E f,E x,double l,double h) {
    E d=0,g=0;
    if(op(f)==DIV) { d=right(f); f=left(f); }
    if(op(f)==MUL) {
        g=left(f); f=right(f);
        if(wave(g)) { E t=g; g=f; f=t; }
    }
    if(!wave(f)) return 0;
    E u=left(f);
    int n=polynomial_order(u,x);
    if(n==1) return linear(f,d,g,x,l,h);
    if(d || n<2 || n>24 || (g && (n!=2 || op(g)!=EXP))) return 0;
    E *q=cas_dense_poly(u,x,&n);
    if(n<2) return 0;
    for(int i=0;i<n;i++) if(!isint(q[i],0)) return 0;
    double a=numeric(q[n],0,0);
    if(!a || !isfinite(a)) return 0;
    bool sine=op(f)==SIN;
    double y;
    if(!g) {
        if(n==2 || !isfinite(l) || !isfinite(h)) return 0;
        y=cas_monomial620(a,h,n,sine)-cas_monomial620(a,l,n,sine);
    } else {
        double p[3];
        if(!poly(left(g),x,p) || p[2] || !p[1] || l<0) return 0;
        y=exp(p[0])*(moment(a,p[1],h,sine)-moment(a,p[1],l,sine));
    }
    return isfinite(y)?real(y):0;
}
E cas_osc_numeric620(E f,E x,double l,double h) {
    if((!contains_kind(f,SIN) && !contains_kind(f,COS)) ||
        contains_kind(f,IMAG) || cas_sum_parameters(f,x)) return 0;
    CasCheckpoint frame=cas_checkpoint();
    E y=core(f,x,l,h);
    scratch_release(frame.mem);
    return retain_expr(frame.pool,y);
}
