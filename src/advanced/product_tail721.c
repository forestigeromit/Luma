/* Rational infinite products with nonsplitting factors. Work on
   log(P/Q) only to the right of all possible zeros. Never project
   away a pole by reducing P and Q by their polynomial gcd. */
#include "qfield.h"
#include "product64.h"

enum { TERMS=32, SPAN=4096 };
static double at(const QPoly *p,int x) {
    double y=scalar(p->c[p->d]),u=fabs(y);
    for(int i=p->d;i--;){
        double c=scalar(p->c[i]);
        y=y*x+c;
        u=u*fabs((double)x)+fabs(c);
    }
    if(fabs(y)>1e-4*u) return y;
    /* A near-zero value must not make an integer pole look finite.
       Reevaluate the short Horner chain in exact arithmetic. */
    int saved=mark();
    E t=p->c[p->d],v=integer(x);
    for(int i=p->d;i--;) {
        t=cas_add_mul(p->c[i],v,t);
        if(op(t)!=NUM && op(t)!=WIDE) {rewind_pool(saved);return NAN;}
    }
    y=scalar(t);
    rewind_pool(saved);
    return y;
}
static double norm(const QPoly *p,int k) {
    double r=4./k,u=0;
    for(int i=0;i<p->d;i++) u=r*(u+fabs(scalar(p->c[i])));
    return u/fabs(scalar(p->c[p->d]));
}
/* Euler-Maclaurin for K^s zeta(s,K). On the alternating
   lattice use 2 M(K/2)-M(K) and cancel the common pole first. */
static double moment(double s,double k,bool alt,double delta) {
    static const double c[]={1./12,-1./720,1./30240,-1./1209600,
        1./47900160,-691./1307674368000.,1./74724249600.,
        -3617./10670622842880000.};
    double z=alt?.5:k/delta+.5,t=s/k;
    for(int j=0;j<8;j++) {
        z+=t*c[j]*(alt?(1<<(2*j+2))-1:1);
        t*=((s+2*j+1)*(s+2*j+2))/(k*k);
    }
    return z;
}
/* With z=K/k the two normalized polynomials are within 1/4 of
   unity on |z|<=4, so log(P/Q) is analytic there and bounded
   by 2 log(4/3). The sum of omitted terms is bounded by
   2 log(4/3) * (1+K/32) / (3 * 4^32). */
static double logtail(const QPoly *p,const QPoly *q,int k) {
    int mem=scratch_mark();
    double *a=scratch((2*TERMS+2)*sizeof(double)),*b=a+TERMS+1;
    double den[9],r=1./scalar(q->c[q->d]);
    int n=p->d;
    for(int j=1;j<=n;j++){
        r/=k;
        den[j]=r*scalar(q->c[n-j]);
        a[j]=r*(scalar(p->c[n-j])-scalar(q->c[n-j]));
    }
    a[1]=b[1]=0;
    double y=0;
    for(int j=2;j<=TERMS;j++){
        tick();
        double t=j<=n?a[j]:0;
        for(int i=1;i<=n && i<j;i++) t-=a[j-i]*den[i];
        a[j]=t;
        double v=0;
        for(int i=2;i<=j-2;i++) v+=i*b[i]*a[j-i];
        b[j]=t-v/j;
        y+=b[j]*moment(j,k,false,j-1);
    }
    scratch_release(mem);
    return y;
}
E cas_product_tail721(E f,E x,E lo) {
    if(cas_exact_den(lo)!=1 || num(lo)<-SPAN || num(lo)>1000000 ||
       !cas_product_simple(f,x)) return 0;
    QPoly p,q;
    if(!rational_parts(f,x,p.c,&p.d,q.c,&q.d) || (p.d<3 && q.d<3) ||
       p.d>8 || q.d>8 || isint(q.c[q.d],0) || isint(p.c[p.d],0)) return 0;
    E u=p.c[p.d],v=q.c[q.d];
    int k=num(lo)>64?num(lo):64;
    while(norm(&q,k)>.25 || norm(&p,k)>.25) {
        if(k>SPAN/2) return 0;
        k*=2;
    }
    int direction=p.d-q.d;
    if(!direction) {
        E ratio=divide(u,v);
        if(op(ratio)!=NUM) return 0;
        int64_t absnum=num(ratio);
        if(absnum<0) absnum=-absnum;
        direction=(absnum>den(ratio))-(absnum<den(ratio));
        if(!direction) {
            E drift=sub(divide(p.c[p.d-1],u),divide(q.c[q.d-1],v));
            if(op(drift)!=NUM) return 0;
            direction=num(drift)<0?-1:!isint(drift,0) || !isint(ratio,1);
        }
    }
    double s=0,e=0;int sign=1;
    for(int i=num(lo);i<k;i++) {
        tick();
        double a=at(&p,i),b=at(&q,i);
        if(!b) return fail("Divide by zero");
        if(!isfinite(b) || !isfinite(a)) return 0;
        if(!a) direction=-1;
        if(direction) continue;
        if((a<0)!=(b<0)) sign=-sign;
        double w=(fabs(a)-fabs(b))/fabs(b);
        double t=(fabs(w)<.5?log1p(w):log(fabs(a/b)))-e;
        double r=s+t;e=(r-s)-t;s=r;
    }
    if(direction<0) return integer(0);
    if(direction>0) return fail("Divergent product");
    if(u!=v) return 0;
    s+=logtail(&p,&q,k);
    if(!isfinite(s) || fabs(s)>700) return 0;
    return real(sign*exp(s));
}

/* Expand P(k)/Q(k) at infinity in powers of K/k. All possible poles
   precede K by the bound on Q. The original factored denominator is
   evaluated before each division in the prefix. This also covers poles
   so close that the separate polygamma values lose all precision. */
static bool coefficients(QPoly *p,E f,E x) {
    int d=polynomial_order(f,x);
    if(d<0 || d>ROOT_DEG) return false;
    int mem=scratch_mark();
    E *a=cas_dense_poly(f,x,&d);
    if(!a) return false;
    for(int i=0;i<=d;i++) {
        if(op(a[i])!=NUM && op(a[i])!=WIDE && op(a[i])!=REAL) return false;
        p->c[i]=a[i];
    }
    p->d=d;
    scratch_release(mem);
    return true;
}
E cas_rational_tail722(E a,E b,E x,E lo,bool alt) {
    QPoly p,q;
    if(num(lo)<0 || num(lo)>1000000 ||
       !coefficients(&p,a,x) || !coefficients(&q,b,x) || p.d+2-alt>q.d ||
       !scalar(q.c[q.d])) return 0;
    int k=num(lo)>128?num(lo):128;
    while(norm(&q,k)>.25) {
        if(k>SPAN/2) return 0;
        k*=2;
    }
    double sum=0,err=0;
    for(int j=num(lo);j<k;j++) {
        tick();
        double v=numeric(b,x,j),u=numeric(a,x,j);
        if(!isfinite(v) || !isfinite(u)) return 0;
        if(!v) {
            if(!at(&q,j)) return fail("Divide by zero");
            return 0;
        }
        double w=(alt && j%2?-u:u)/v-err;
        double t=sum+w;
        err=(t-sum)-w;
        sum=t;
    }
    /* Solve the triangular coefficient system. Stop at 32 orders
       beyond the numerator rather than truncating its leading term. */
    int m=TERMS+q.d;
    double *c=scratch((m+1)*sizeof(double));
    double *den=scratch((q.d+1)*sizeof(double));
    double r=1./scalar(q.c[q.d]);
    for(int i=1;i<=m;i++){
        tick();
        r/=k;
        if(i<=q.d) den[i]=r*scalar(q.c[q.d-i]);
        double val=i<=q.d && i+p.d>=q.d?r*scalar(p.c[q.d-i]):0;
        for(int j=1;j<=q.d && j<i;j++) val-=den[j]*c[i-j];
        c[i]=val;
        if(val) {
            double u=moment(i,k,alt,i-1);
            double w=(alt && k%2?-u:u)*val-err;
            double t=sum+w;
            err=(t-sum)-w;
            sum=t;
        }
    }
    return isfinite(sum)?real(sum):0;
}

/* Shifted real powers with a positive first argument. Pair consecutive
   alternating terms at the tail analytically, without subtracting two
   singular zeta values at p=1. */
double cas_shift_zeta722(E order,double p,double t,double slope,bool alt,int *quota) {
    if(!isfinite(p) || p<=!alt || p>96 || !(t>0) || !(slope>0)) return NAN;
    double sum=0,err=0,sign=1;
    while(t<128) {
        if(--*quota<0) return NAN;
        tick();
        double w=sign*pow(slope*t,-p)-err;
        double z=sum+w;
        err=(z-sum)-w;
        sum=z;
        t++;
        if(alt) sign=-sign;
    }
    double delta=p-1;
    if(op(order)==NUM && !alt) delta=((double)num(order)-den(order))/den(order);
    double m=moment(p,t,alt,delta);
    return sum+sign*m*pow(slope*t,-p);
}
