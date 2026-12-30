/* Finite, strictly positive narrow peaks. Keep the shift intact:
   expanding (u*x+v)^q before rescaling can erase the entire floor. */
#include "integrate.h"
#include <float.h>
#include "literal733.h"
#define SPI 1.7724538509055160273
#define PI0 3.14159265358979323846

/* Short literals reach the chart either by digit-at-a-time parsing
   or by converting an exact ratio for scientific notation. Require
   a bit-for-bit match to one of these operations. */
static bool literal(double y,double n,double scale){
    y=fabs(y); n=fabs(n);
    double z=floor(n/scale),w=1;
    n-=z*scale;
    while(scale>1){
        scale/=10; w*=.1;
        double d=floor(n/scale);
        n-=d*scale; z+=d*w;
    }
    return z==y;
}
static E coordinate(E f,bool exact) {
    if(op(f)!=REAL) return f;
    double v=scalar(f),k=1;
    for(int i=0;fabs(v)*k<1.e15;++i){
        double n=round(v*k);
        if(v==n/k || (i<=15 && literal(v,n,k))){
            E a=integer64((int64_t)n);
            /* Use the same decimal division as scientific input.
               A binary residual would create a false strip here. */
            if(i>15) return node(DIV,a,node(POW,integer(10),integer(i)));
            return cas_input_ratio713(a,integer64((int64_t)k));
        }
        if(i==(exact?307:15)) break;
        k=i<15?k*10:pow(10,i+1);
    }
    return f;
}

/* Evaluate m*t+c. Peel off small explicit displacements before the
   addition: a bound r +/- 1/10^42 may round to the centre r. */
extern double cas_peak_sum76(E,double);
static double shift(E m,E t,E c,int depth){
    double s=numeric(m,0,0),a=numeric(t,0,0),b=numeric(c,0,0);
    double d=s*a+b;
    bool nested=op(t)==ADD || op(t)==SUB || op(t)==DIV || op(t)==POW ||
                op(c)==ADD || op(c)==SUB || op(c)==DIV || op(c)==POW;
    if(depth>6 || !a || !b || fabs(d)>.25*fabs(b))
        return nested?cas_peak_sum76(node(ADD,node(MUL,m,t),c),d):d;
    if(op(t)==NEG) return shift(neg(m),left(t),c,depth+1);
    if(op(c)==NEG) return -shift(neg(m),t,left(c),depth+1);
    if(op(t)==ADD || op(t)==SUB){
        E v=left(t),u=right(t);
        if(op(t)==ADD && fabs(numeric(v,0,0))<fabs(numeric(u,0,0))) {E z=v;v=u;u=z;}
        if(fabs(numeric(u,0,0))<.1*fabs(a))
            return shift(m,v,c,depth+1)+(op(t)==ADD?s:-s)*cas_peak_sum76(u,numeric(u,0,0));
    }
    if(op(c)==ADD || op(c)==SUB){
        E v=left(c),u=right(c);
        if(op(c)==ADD && fabs(numeric(v,0,0))<fabs(numeric(u,0,0))) {E z=v;v=u;u=z;}
        if(fabs(numeric(u,0,0))<.1*fabs(b))
            return shift(m,t,v,depth+1)+(op(c)==ADD?1:-1)*cas_peak_sum76(u,numeric(u,0,0));
    }
    /* Mixed decimals and fractions must be compared in the same
       coordinates before applying the slope. One ulp of 0.3 can
       be many widths of a peak whose centre is exactly 3/10. */
    m=coordinate(m,false); t=coordinate(t,false); c=coordinate(c,false);
    Rate x,y,z;
    if(lit_read733(m,&x) && lit_read733(t,&y) && lit_read733(c,&z)){
        int saved=mark();
        E v=lit_eval733(MUL,x,y);
        if(v && lit_read733(v,&x)) v=lit_eval733(ADD,x,z);
        double h=v?numeric(v,0,0):NAN;
        rewind_pool(saved);
        if(isfinite(h)) return h;
    }
    /* A reduced fraction may have hundreds of digits in both
       terms. Take the difference before conversion, including for
       gaps below the residual precision of a two-double sum. */
    if(op(t)==DIV || op(c)==DIV || op(t)==BIGLIT || op(c)==BIGLIT) {
        int saved=mark();
        E v=isint(m,1)?t:lit_combine733(MUL,m,t);
        if(v) v=lit_combine733(ADD,v,c);
        double h=v?numeric(v,0,0):NAN;
        rewind_pool(saved);
        if(isfinite(h)) return h;
    }
    if((op(t)==REAL || op(c)==REAL) && fabs(s)==1) return d;
    return cas_peak_sum76(node(ADD,node(MUL,m,t),c),d);
}
double cas_shift76(E m,E t,E c) {
    return shift(m,t,c,0);
}

/* Half-line Gaussian tail. The continued fraction avoids subtracting
   two values of erf that both round to 1. */
static double gaussian_tail(double t){
    if(t<1.75) return (.5*SPI)*(1-erf(t));
    if(t>=28) return 0;
    double d=0;
    for(int i=80;i>0;i--) d=.5*i/(t+d);
    return .5*exp(-t*t)/(t+d);
}

/* For a narrow interval on one flank, integrate
   exp(-2*a*d*t-d^2*t^2) term by term on [0,1]. Its absolute
   majorant at t=1 has argument <=1/2, so omitted terms after
   order 30 are bounded by exp(.5)*(.5)^16/16!. */
static double gaussian(double a,double b,double d){
    if(a<=0) return (.5*SPI)*(erf(b)+erf(-a));
    if(a>=28) return 0;
    double u=-2*a*d,v=-2*d*d;
    if((a+b)*d>.5 || d>.5) return gaussian_tail(a)-gaussian_tail(b);
    double z=1,t=u,sum=1+.5*t;
    for(int i=2;i<=30;i++){
        double next=(u*t+v*z)/i;
        z=t; t=next; sum+=t/(i+1);
    }
    return exp(-a*a)*d*sum;
}

/* I_p(t) = integral from 0 to t of (1+s^2)^(-p). */
static double integral2(double t,int p){
    double w=1/(1+t*t),v=isinf(t)?0:t,y=atan(t);
    for(int j=1;j<p;j++){
        v*=w;
        y=((2*j-1)*y+v)/(2*j);
    }
    return y;
}

/* Evaluate the recurrence on a difference rather than subtracting
   primitives. Farther out it becomes unstable: substitute z=1/(1+s^2)
   instead. The positive binomial series for (1-z)^(-1/2) then has
   ratio <= .8, and differences of powers use 1-r^k directly. */
static double outer(double a,double b,double d,int p){
    /* At b=+infinity the width ratio d/b tends to one and each
       boundary correction b/(1+b*b)^j tends to zero. */
    bool ray=isinf(b);
    double y=atan((ray?1:d/b)/(a+1/b));
    if(p==1) return y;
    double z=1/(1+a*a),r=(1+a*a)/(1+b*b),e=p-.5;
    if(a<.5){
        double delta=ray?1:d*(a+b)/(1+b*b),w=0,u=ray?0:d,v=a;
        if(!isfinite(delta)) delta=1;
        for(int j=1;j<p;j++){
            u/=1+b*b; v*=z; w+=(1-w)*delta;
            y=((2*j-1)*y+u-v*w)/(2*j);
        }
        return y;
    }
    double u=pow(z,e),w=1-pow(r,e),sum=0;
    double delta=1-r;
    if(r>.5){
        delta=d*((b+a)/(1+b*b));
        w=-expm1(e*log1p(-delta));
    }
    for(int j=0;j<192;j++){
        double term=u*w/(j+e);
        sum+=term;
        if(term<=DBL_EPSILON*sum) break;
        u*=z*(j+.5)/(j+1);
        w+=(1-w)*delta;
    }
    return .5*sum;
}

double cas_peak_area76(double a,double b,double width,int p){
    if(b<=0){double u=a;a=-b;b=-u;}
    if(!p) return gaussian(a,b,width);
    if(a>0) return outer(a,b,width,p);
    return integral2(b,p)-integral2(a,p);
}

/* Preserve the decimal before the linear polynomial is expanded.
   For example, multiplying 0.3 by ten first loses its original
   spelling, so recovering it from the final constant can be too late. */
static E line_literals(E f,bool exact) {
    tick();
    int k=op(f);
    if(k<ADD || k>DIV) return coordinate(f,exact);
    E a=line_literals(left(f),exact),b=line_literals(right(f),exact);
    return a==left(f) && b==right(f)?f:node(k,a,b);
}

/* Both kernels are even. Require a large inverse width, not a
   large interval: both integration bounds may lie within the peak. */
/* Do not merge a decimal offset with the constant coefficient
   until after subtracting the common origin of a narrow peak. */
E *cas_peak_line78(E g,E x,int *degree){
    E b=right(g);
    if(contains_kind(g,REAL)) g=line_literals(g,false);
    if((op(g)==ADD || op(g)==SUB) && op(b)==REAL && fabs(scalar(b))<1.e-4) {
        E *c=cas_dense_poly(left(g),x,degree);
        if(*degree==1) c[0]=node(op(g),c[0],b);
        return c;
    }
    return cas_dense_poly(g,x,degree);
}
static bool half_line(E lo,E hi) {
    return op(hi)==INF || (op(lo)==NEG && op(left(lo))==INF);
}
static double affine(E g,E x,E lo,E hi,double scale,int q,int p){
    int d;
    E *c=cas_peak_line78(g,x,&d);
    if(d!=1) return NAN;
    double slope=numeric(c[1],0,0);
    if(!isfinite(slope) || !(fabs(slope)*scale>1.e4)) return NAN;
    /* On a ray, reflect the chart so the infinite endpoint
       is on the right. Use the exact limiting recurrence for the
       Cauchy powers and the Gaussian tail without a finite cutoff. */
    if(half_line(lo,hi)) {
        bool forward=op(hi)==INF;
        double t=scale*shift(c[1],forward?lo:hi,c[0],0);
        if(!isfinite(t) || q!=2) return NAN;
        if((slope>0)!=forward) t=-t;
        return cas_peak_area76(t,INFINITY,INFINITY,p)/fabs(slope);
    }
    double a=scale*shift(c[1],lo,c[0],0),b=scale*shift(c[1],hi,c[0],0);
    if(slope<0){a=-a;b=-b;}
    if(!isfinite(a) || !isfinite(b)) return NAN;
    double width=b-a;
    if(fabs(width)<.05*fabs(a))
        width=scale*fabs(slope)*shift(integer(1),hi,neg(lo),0);
    if(!isfinite(width) || !width) return NAN;
    if(width<0){double u=a;a=b;b=u;slope=-fabs(slope);width=-width;}
    else slope=fabs(slope);
    if(b<=0){double u=a;a=-b;b=-u;}
    double area;
    if(q!=2){
        /* For q>=4, the tail from t>0 is below t^(1-q)/(q-1).
           Only replace whole half-lines with a proven tiny omission. */
        if(a>0 || (a && -a<1.e6) || b<1.e6) return NAN;
        area=(a?2:1)*(PI0/q)/sin(PI0/q);
    }else area=cas_peak_area76(a,b,width,p);
    return area/slope;
}

/* Remove only scalar factors. A variable in the denominator or an
   unsupported variable-dependent function forces the normal checker. */
static double weight(E *f,E x){
    double y=1;
    while(op(*f)==NEG || op(*f)==MUL || op(*f)==DIV){
        E a=left(*f),b=right(*f);
        if(op(*f)==NEG){y=-y;*f=a;continue;}
        if(op(*f)==DIV){
            if(depends(b,x)) break;
            y/=numeric(b,0,0); *f=a;
        }else{
            if(depends(a,x)){E z=a;a=b;b=z;}
            if(depends(a,x)) break;
            y*=numeric(a,0,0); *f=b;
        }
    }
    return y;
}

/* For g'(x) K(g(x)-g(c)) use the original oriented endpoints.
   Retain the exact gap x-c before evaluating the nonlinear difference,
   including centres just outside the integration interval. */
static double edge_distance(int k,E t,E c) {
    double r=numeric(c,0,0),d=shift(integer(1),t,neg(c),0);
    if(!isfinite(r) || !isfinite(d)) return NAN;
    if(!d && t!=c) return NAN;
    if(k==LOG) return r>0 && numeric(t,0,0)>0?log1p(d/r):NAN;
    if(k==ATAN) return atan2(d,1+r*(r+d));
    if(k==EXP) return exp(r)*expm1(d);
    if(k==TANH) return sinh(d)/cosh(r)/cosh(r+d);
    double u=r+.5*d;
    return 2*sinh(.5*d)*(k==SINH?cosh(u):sinh(u));
}
static double pulled(E g,E w,E x,E lo,E hi,double scale,int p) {
    if(op(g)!=SUB || !(scale>=1.e4)) return NAN;
    E a=left(g),b=right(g);
    if(!depends(a,x)) { E t=a;a=b;b=t; }
    int k=op(a);
    if(op(b)!=k || left(a)!=x || depends(b,x) ||
       (k!=SINH && k!=COSH && k!=TANH && k!=ATAN && k!=EXP && k!=LOG) ||
       diff(a,x)!=w) return NAN;
    E c=left(b);
    double l=scale*edge_distance(k,lo,c),h=scale*edge_distance(k,hi,c);
    if(!isfinite(l) || !isfinite(h) || fabs(h-l)<=1.e-4*fmax(fabs(l),fabs(h)))
        return NAN;
    return h<l?-cas_peak_area76(h,l,l-h,p):cas_peak_area76(l,h,h-l,p);
}

static __attribute__((noinline)) double single(E f,E x,E lo,E hi){
    double amp=weight(&f,x),floor=1;
    int p=0;
    E jac=0;
    if(op(f)==MUL) {
        E a=left(f),b=right(f);
        amp*=weight(&a,x);
        amp*=weight(&b,x);
        if(op(a)==EXP && left(a)!=x) { jac=b;f=a; }
        else if(op(b)==EXP) { jac=a;f=b; }
        else return NAN;
    }
    if(op(f)==EXP) f=left(f);
    else{
        if(op(f)==DIV){
            E v=left(f);
            if(depends(v,x)) { amp*=weight(&v,x);jac=v; }
            else amp*=numeric(v,0,0);
            f=right(f); p=1;
        }else p=-1;
        if(op(f)==POW && cas_exact_den(right(f))==1){
            p*=num(right(f)); f=left(f);
        }
        if(p<1 || p>12 || op(f)!=ADD) return NAN;
        E a=left(f),b=right(f);
        if(depends(a,x)){E z=a;a=b;b=z;}
        if(depends(a,x)) return NAN;
        floor=numeric(a,0,0);
        if(!(floor>0) || !isfinite(floor)) return NAN;
        f=b;
    }
    double k=weight(&f,x)*(p?1:-1);
    if(!amp || !isfinite(amp) || !(k>0) || !isfinite(k) ||
       op(f)!=POW || cas_exact_den(right(f))!=1) return NAN;
    int q=num(right(f));
    if(q!=2 && !(p==1 && (q==4 || q==6))) return NAN;
    double scale=q==2?sqrt(k/floor):pow(k/floor,1./q);
    if(!(scale>0) || !isfinite(scale)) return NAN;
    E g=left(f);
    double area;
    bool ray=half_line(lo,hi);
    if(jac) area=!ray && q==2?pulled(g,jac,x,lo,hi,scale,p):NAN;
    else if(polynomial_order(g,x)==1) area=affine(g,x,lo,hi,scale,q,p);
    else{
        extern double cas_inverse_peak76(E,E,E,E,double,int);
        if(ray || q!=2) return NAN;
        area=cas_inverse_peak76(g,x,lo,hi,scale,p);
    }
    if(!isfinite(area)) return area;
    double y=area*(amp/scale)/pow(floor,p);
    return isfinite(y)?y:NAN;
}
/* Locate the sole occurrence of x in a translated copy. */
static E origin(E g,E x){
    while(op(g)>=ADD){
        E a=left(g),b=right(g);
        if(!depends(a,x)){g=b;continue;}
        if(depends(b,x)) break;
        if(op(g)==SUB && a==x) return g;
        g=a;
    }
    return g==x?g:0;
}
static double strip(E f,E x,E t,E delta){
    return half_line(t,t)?0:single(f,x,t,node(ADD,t,delta));
}
static __attribute__((noinline)) bool resolved(double a,double b) {
    return fabs(a-b)>=1.e-6*fmax(fabs(a),fabs(b));
}
/* A/(B+K*(x+c)^2). Identical A^2/K and a common positive
   floor B allow both peaks to use one normalized Cauchy primitive. */
typedef struct { E amp,offset; double dot; } Peak;
static E multiplier(E f,E x,Peak *z) {
    E v=integer(1);
    CasView item=cas_view(f);
    while(item.kind==MUL){v=node(MUL,v,item.x);item=cas_view(item.y);}
    if(item.kind!=POW || !isint(item.y,2)) return 0;
    int d;
    E *c=cas_dense_poly(line_literals(item.x,true),x,&d);
    if(d!=1 || !isint(c[1],1)) return 0;
    z->offset=c[0];
    return v;
}
static double gap(E a,E b){
    double d=lit_gap740(a,b,false);
    if(!isnan(d)) return d;
    return cas_shift76(integer(1),a,neg(b));
}
/* With m=A/sqrt(B*K), the integral divided by m subtends an
   angle with cotangent D/r, where r=(b-a)/m and
   D=(B+K*(a+c)*(b+c))/A. Divide both by the infinite endpoint on a
   ray. Build D exactly: two large values can differ by 10^(-n). */
static E dot(Peak *p,E B,E k,E a,E b){
    E c=p->offset;
    E e=node(MUL,k,node(ADD,a,c));
    if(b) e=node(ADD,B,node(MUL,e,node(ADD,b,c)));
    e=node(DIV,e,p->amp);
    p->dot=gap(e,integer(0));
    return e;
}
static __attribute__((noinline)) double dilation(E f,E g,E x,E lo,E hi){
    CasView a=cas_view(f),b=cas_view(g);
    if(a.kind!=DIV || b.kind!=DIV) return INFINITY;
    CasView d=cas_view(a.y),e=cas_view(b.y);
    if(d.kind!=ADD || e.kind!=ADD || d.x!=e.x) return INFINITY;
    Peak p={.amp=a.x},q={.amp=b.x};
    E k=multiplier(d.y,x,&p),l=multiplier(e.y,x,&q);
    if(!k || !l) return INFINITY;
    E square=integer(2);
    if(lit_order739(node(DIV,k,node(POW,a.x,square)),node(DIV,l,node(POW,b.x,square)))) return INFINITY;
    double m=numeric(a.x,0,0)/sqrt(numeric(k,0,0))/sqrt(numeric(d.x,0,0));
    lo=line_literals(lo,true);
    hi=line_literals(hi,true);
    double r;
    if(half_line(lo,hi)){
        r=op(hi)==INF?1:-1;
        if(r<0) lo=hi;
        hi=0;
    }else r=gap(hi,lo);
    r/=m;
    E u=dot(&p,d.x,k,lo,hi),v=dot(&q,d.x,l,lo,hi);
    /* Only nearly equal masses reach this path. Their angular
       difference is on the principal atan branch. Subtract the dot
       products before rounding and scale to avoid squaring large D. */
    double z=fmax(fabs(r),fabs(p.dot));
    double y=gap(v,u);
    return m*atan((y/z)*r/((p.dot/z)*q.dot+(r/z)*r));
}
static double mass(E f,E x,E lo,E hi){
    tick();
    CasView pair=cas_view(f);
    if(pair.kind==NEG) return -mass(pair.x,x,lo,hi);
    if(pair.kind!=ADD && pair.kind!=SUB) return single(f,x,lo,hi);
    double a=mass(pair.x,x,lo,hi);
    if(!isfinite(a)) return a;
    double b=mass(pair.y,x,lo,hi);
    if(pair.kind==SUB) b=-b;
    if(isfinite(b) && !resolved(a,-b)){
        /* Prove a dilation or a translation before subtracting
           endpoint strips. Equal rounded areas alone prove neither. */
        if(pair.kind==SUB){
            E u=origin(pair.x,x),v=origin(pair.y,x);
            if(u!=v && u && v && subst(pair.x,u,v)==pair.y){
                /* For F(x-a)-F(x-b), integrate F(x-a) from t
                   to t+a-b at both endpoints. */
                E a=u==x?integer(0):right(u),b=v==x?integer(0):right(v);
                double d=cas_shift76(integer(1),a,neg(b));
                if(!isfinite(d)) return INFINITY;
                E delta=real(d);
                double l=strip(pair.x,x,lo,delta),h=strip(pair.x,x,hi,delta);
                if(resolved(l,h)) return l-h;
            }else return dilation(pair.x,pair.y,x,lo,hi);
        }
        return INFINITY;
    }
    return a+b;
}
E cas_fast_peak76(E f,E x,E lo,E hi){
    if(!contains_kind(f,POW)) return 0;
    CasCheckpoint before=cas_checkpoint();
    double y=mass(f,x,lo,hi);
    cas_rewind(before.mem,before.pool);
    if(isnan(y) || ((!y || !isfinite(y)) && half_line(lo,hi))) return 0;
    return y && isfinite(y)?real(y):fail("Numeric range");
}
