/* Numerical specialization of one algebraic-root trace. Keeping
   the logarithm and pole powers separate also lets the user inspect
   each group of principal parts independently. */
#include "integrate.h"

typedef CasRoot Z;
static Z plus(Z a,Z b) { return (Z){a.x+b.x,a.y+b.y}; }
static __attribute__((noinline)) Z times(Z a,Z b) {
    return (Z){a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x};
}
static Z scale(Z a,double b) { return (Z){a.x*b,a.y*b}; }
static __attribute__((noinline)) Z inv(Z a) {
    double d=a.x*a.x+a.y*a.y;
    return (Z){a.x/d,-a.y/d};
}
static Z powi(Z a,int n) {
    Z r={1,0};
    while(n) {
        if(n&1) r=times(r,a);
        n>>=1;
        if(n) a=times(a,a);
    }
    return r;
}

/* A list of powered factors is kept factored even for numerical work.
   Expanding a high-order zero into alternating coefficients can destroy
   every significant digit in P near that zero. */
typedef struct Factor {
    struct Factor *next;
    int d,n;
    E key;
    double a[];
} Factor;

static Factor *factor(E poly,int n,Factor *next) {
    int d=length(poly)-1;
    if(d<0) return NULL;
    Factor *p=scratch_try(sizeof(*p)+(d+1)*sizeof(double));
    if(!p) return NULL;
    p->key=poly; p->next=next; p->d=d; p->n=n;
    for(int i=0;i<=d;i++,poly=right(poly)) p->a[i]=scalar(left(poly));
    return p;
}

static Z horner(const Factor *p,Z z,bool rev,double *bound) {
    Z a={0,0};
    double y=0,r=hypot(z.x,z.y);
    for(int i=p->d;i>=0;i--) {
        a=times(a,z);
        double v=p->a[rev?p->d-i:i];
        a.x+=v;
        y=y*r+fabs(v);
    }
    *bound=y;
    return a;
}

static const double glx732[]={.1834346424956498,.5255324099163290,
                                .7966664774136267,.9602898564975363};
static const double glw732[]={.3626837833783620,.3137066458778873,
                                  .2223810344533745,.1012285362903763};

typedef struct { Z u; int weight; } Pole;

/* Bound the change of each pole factor using distance from the left
   endpoint. The step is at most half that distance and decreases with
   the total multiplicity. A steep peak cannot fall between two panels. */
static double width734(const Pole *pole,double left,int panels) {
    double rate=0,peak=0;
    for(;pole->weight;pole++) {
        double invd=1/hypot(pole->u.x-left,pole->u.y);
        rate+=pole->weight*invd;
        peak=fmax(peak,invd);
    }
    return fmin(1.0,32/(rate+3*peak))/panels;
}

/* If deg P <= m deg Q - 2, the sum of the logarithmic residues
   vanishes. Thus the printed primitive tends to zero at +infinity.
   Its value at t is minus the real part of the integral from t to
   infinity. Bend that path into the upper right quadrant: real poles
   change only the imaginary part of the logarithms. The test in ray()
   proves there is no nonreal pole in the swept sector.

   Map s in (0,1) to z=t+v*s/(1-s). For |z|>1 evaluate both polynomials
   backwards at 1/z before applying powers. Integrate by composite
   eight-point Gauss-Legendre and track roundoff in Horner separately. */
static __attribute__((noinline)) double path(Factor *p,Factor *q,int gap,int n,double t,Z v,int panels,const Pole *pole) {
    double sum=0,norm=0,error=0;
    double lo=0;
    for(int i=0;lo<1;i++) {
        if(i>=448) return NAN;
        double hi=pole?fmin(1,lo+width734(pole,lo,panels)):(i+1.)/panels;
        /* Repeated additions of 1/panels can end a few ulps short.
           Do not integrate a spurious last panel at s=1. */
        if(hi>1-1e-13) hi=1;
        if(!(hi>lo)) return NAN;
        for(int j=0;j<8;j++) {
            tick();
            double s=lo+(hi-lo)*(.5+(j&1?.5:-.5)*glx732[j/2]);
            Z z=scale(v,s/(1-s));
            z.x+=t;
            bool rev=hypot(z.x,z.y)>1;
            if(rev) z=inv(z);
            double b;
            Z a=v;
            double err=0;
            for(Factor *r=q;r;r=r->next) {
                Z den=horner(r,z,rev,&b);
                err+=r->n*(1+r->d)*b/hypot(den.x,den.y);
                a=times(a,powi(inv(den),r->n));
            }
            if(rev || n) a=times(a,powi(z,rev?gap:n));
            for(Factor *r=p;r;r=r->next) {
                Z y=horner(r,z,rev,&b);
                double size=hypot(y.x,y.y);
                if(!size) return NAN;
                err+=r->n*(1+r->d)*b/size;
                a=times(a,powi(y,r->n));
            }
            double w=.5*glw732[j/2]*(hi-lo)/((1-s)*(1-s));
            double amp=hypot(a.x,a.y)*w;
            norm+=amp;
            error+=amp*err;
            sum-=w*a.x;
        }
        lo=hi;
    }
    if(!isfinite(sum) || !isfinite(error) || !norm || norm>1e7*fabs(sum) ||
       error*1e-15>1e-6*fabs(sum)) return NAN;
    return sum;
}

/* An even quartic with ac<0 has two real and two imaginary roots.
   A quadratic with ac<0 has real roots. Thus the open first quadrant
   has no poles. Use well-scaled cases away from the positive root.
   Change both the contour and the quadrature mesh for verification. */
static double ray(Factor *p,Factor *q,double t) {
    int d=q->d,gap=q->n*d;
    if(t<0 || (d!=2 && d!=4) ||
       q->a[0]*q->a[d]>=0 ||
       (d==4 && (q->a[1] || q->a[3]))) return NAN;
    for(Factor *r=p;r;r=r->next) {
        if(r->d && r->n>gap/r->d) return NAN;
        gap-=r->d*r->n;
    }
    double r=pow(fabs(q->a[0]/q->a[d]),1.0/d),bound;
    if(gap<2 || t>2*r || fabs(q->a[d/2])>8*sqrt(fabs(q->a[0]*q->a[d]))) return NAN;
    Z den=horner(q,(Z){t,0},false,&bound);
    if(fabs(den.x)<=1e-7*q->n*bound) return NAN;
    double prev=NAN,l=.95;
    for(int panels=16;panels<=128;panels+=panels/2) {
        l=2-l;
        double y=path(p,q,gap,0,t,(Z){r,l*(r+2*t)},panels,NULL);
        if(isfinite(y) && fabs(y-prev)<2e-9*fabs(y)) return y;
        prev=y;
    }
    return NAN;
}

/* A small derivative error need not imply a small residue error:
   another high pole can dominate the derivative at the test point.
   Check each local convolution separately, including the product in P.
   The absolute allowance shrinks if an inverse pole power can amplify
   a small error. A negative allowance disables the extra checks for
   the original single-polynomial and monomial paths. */
static bool unstable(double bound,Z y,double allowance) {
    double size=fabs(y.x)+fabs(y.y);
    return !isfinite(bound) || bound>1e6*(size+0.01*allowance);
}

/* Taylor coefficients of (r+z)^s / product H_k(z)^n_k.
   H_k=Q_k(r+z), with one factor z removed in the row of r.
   For V=H^(-n), the recurrence H V'=-n H' V computes one
   factor at a time. Truncate all products at the pole order. */
static int coefficients(E rows,E own,Z r,int s,Factor *poly,int m,Z *c,Z *v,Z *b,double guard) {
    memset(c,0,m*sizeof *c);
    if(poly) {
        /* Each truncated series is multiplied into the accumulator.
           A factored numerator never has to be expanded at zero. */
        c[0].x=1;
        for(Factor *f=poly;f;f=f->next) {
            if(!f->n) continue;
            if(!f->d) {
                Z k=powi((Z){f->a[0],0},f->n);
                for(int l=0;l<m;l++) c[l]=times(c[l],k);
                continue;
            }
            memset(v,0,m*sizeof *v);
            for(int i=f->d;i>=0;i--) {
                tick();
                for(int l=m-1;l>0;l--) v[l]=plus(v[l-1],times(r,v[l]));
                v[0]=plus((Z){f->a[i],0},times(r,v[0]));
            }
            for(int i=0;i<f->n;i++) {
                tick();
                for(int l=m-1;l>=0;l--) {
                    Z y={0,0};
                    double bound=0;
                    for(int k=0;k<=l && k<=f->d;k++) {
                        Z product=times(v[k],c[l-k]);
                        y=plus(y,product);
                        if(guard>=0) bound+=fabs(product.x)+fabs(product.y);
                    }
                    if(guard>=0 && unstable(bound,y,guard)) return -1;
                    c[l]=y;
                }
            }
        }
    } else if(!r.x && !r.y) {
        if(s<m) c[s].x=1;
    } else {
        c[0]=powi(r,s);
        Z w=inv(r);
        for(int k=1;k<m && k<=s;k++) c[k]=scale(times(c[k-1],w),(s-k+1.0)/k);
    }
    for(E a=rows;a;a=right(a)) {
        E row=left(a),q=right(row);
        int n=(int)num64(left(row)),d=length(q)-1;
        if(!n) continue;
        memset(b,0,(d+1)*sizeof *b);
        for(int k=d;k>=0;k--) {
            tick();
            for(int l=d-k;l>0;l--) b[l]=plus(b[l-1],times(r,b[l]));
            b[0]=plus((Z){scalar(nth(q,k)),0},times(r,b[0]));
        }
        Z *h=b;
        if(row==own) { h++; d--; }
        if(!h[0].x && !h[0].y) return false;
        Z lead=inv(h[0]);
        v[0]=powi(lead,n);
        for(int l=1;l<m;l++) {
            tick();
            Z y={0,0};
            for(int k=1;k<=d && k<=l;k++)
                y=plus(y,scale(times(h[k],v[l-k]),k-l-n*k));
            v[l]=scale(times(y,lead),1.0/l);
        }
        for(int l=m-1;l>=0;l--) {
            tick();
            Z y={0,0};
            double bound=0;
            for(int k=0;k<=l;k++) {
                Z product=times(c[k],v[l-k]);
                y=plus(y,product);
                if(guard>=0) bound+=fabs(product.x)+fabs(product.y);
            }
            if(guard>=0 && unstable(bound,y,guard)) return -1;
            c[l]=y;
        }
    }
    return true;
}

/* Near infinity an exact, normalized trace can lose all its digits
   to cancellation between large principal parts. Put z=t/u and
   integrate the reversed factors on 0<=u<=1. With degree gap g,
   F(t)=-t^(1-g) integral u^(g-2) P_rev(u/t)/Q_rev(u/t) du.
   For g=1 subtract the residue at infinity before quadrature and
   restore C log|t|. On the negative ray use the same constant only
   for all-real poles or an odd differential with even Q. For
   real poles the logarithms are log|x-r|, so there is no jump
   between the constants at the two ends of the real line. */
static double tail732(E args,E rows,Factor *p,int s,double t) {
    if(fabs(t)<.1 || fabs(t)>1e5) return NAN;
    int gap=-s;
    bool all_real=true,odd=!p && (s&1);
    Factor *q=NULL;
    double lead=1;
    for(E a=rows;a;a=right(a)) {
        E h=left(a);
        int n=(int)num64(left(h));
        if(!n) continue;
        q=factor(right(h),n,q);
        if(!q || q->d>2 || q->d<1) return NAN;
        gap+=n*q->d;
        double top=q->a[q->d];
        double b=q->a[q->d-1]/top/t;
        double c=q->d==2?q->a[0]/top/t/t:0;
        if(q->d!=2 || b) odd=false;
        if(q->d==2 && !(c<0 || b*b>4.0000000001*c)) all_real=false;
        /* Compute the minimum of 1+b*u+c*u^2, including an
           interior convex vertex. Reject poles and narrow peaks. */
        double low=fmin(1,1+b+c);
        if(b<0 && 2*c> -b) low=fmin(low,1-b*b/(4*c));
        if(!(low>.005*(1+fabs(b)+fabs(c)))) return NAN;
        lead/=pow(top,n);
    }

    for(Factor *r=p;r;r=r->next) {
        if(r->d<0 || r->d>8 || r->n>96) return NAN;
        gap-=r->d*r->n;
        lead*=pow(r->a[r->d],r->n);
    }
    if(gap<1 || gap>96 || !isfinite(lead) || !lead) return NAN;
    double scale=pow(t,1-gap),offset=gap==1?lead*log(fabs(t)):0,prev=NAN;
    if(!isfinite(scale) || !scale) return NAN;
    double jump=0;
    if(t<0 && !all_real && !odd) {
        if(t>=-16 || scratch_available()<9000) return NAN;
        extern double cas_trace_offset734(E);
        jump=cas_trace_offset734(args);
        if(!isfinite(jump)) return NAN;
    }
    for(int panels=2;panels<=64;panels*=2) {
        double sum=offset+jump,norm=fabs(offset)+fabs(jump);
        for(int i=0;i<panels;i++) for(int j=0;j<8;j++) {
            tick();
            double u=(i+.5+(j&1?.5:-.5)*glx732[j/2])/panels;
            double z=u/t,a=1;
            for(const Factor *r=q;r;r=r->next) {
                double v=r->a[r->d]+z*(r->a[r->d-1]+(r->d==2?z*r->a[0]:0));
                a/=pow(v,r->n);
            }
            for(const Factor *r=p;r;r=r->next) {
                double v=r->a[0];
                for(int k=1;k<=r->d;k++) v=z*v+r->a[k];
                a*=pow(v,r->n);
            }
            double w=.5*glw732[j/2]*scale/panels;
            double h=gap==1?(a-lead)/u:a*pow(u,gap-2);
            sum-=w*h;
            norm+=fabs(w)*(gap==1?(fabs(a)+fabs(lead))/u:fabs(h));
        }
        if(!isfinite(sum) || !isfinite(norm) || !norm) return NAN;
        if(norm<1e5*fabs(sum) && fabs(sum-prev)<2e-11*fabs(sum)) return sum;
        prev=sum;
    }
    return NAN;
}

/* In u coordinates, a pole at r maps to (r-t)/(r-t+v).
   Keep both conjugate images: their distances on a sloping ray differ.
   A root mapping to infinity is constant in the transformed denominator. */
static bool chart734(Pole *pole,const Factor *q,double t,Z v) {
    for(;q;q=q->next) {
        double b=q->a[q->d-1]/q->a[q->d];
        double disc=q->d==2?b*b-4*q->a[0]/q->a[2]:0;
        for(int j=0;j<q->d;j++) {
            double w=(j?1:-1)*sqrt(fabs(disc));
            Z r={((disc>0?w:0)-b)/q->d-t,disc<0?.5*w:0};
            Z d=plus(r,v);
            if(!d.x && !d.y) continue;
            Z u=times(r,inv(d));
            if(!isfinite(u.x) || !isfinite(u.y)) return false;
            *pole++=(Pole){u,q->n};
        }
    }
    pole->weight=0;
    return true;
}

/* A real pole changes only the imaginary part of the contour
   antiderivative. Nonreal roots of a quadratic must lie strictly
   above the ray from t. Reject ambiguous discriminants and restrict
   the degree and coefficient ranges for this independent fallback. */
static __attribute__((noinline)) double bent733(E rows,Factor *p,int s,double t)
{
    if(t< -1e5 || t>16 || s<0 || s>48) return NAN;
    Factor *q=NULL;
    int gap=-s,degree=0;
    double slope=2;
    bool real=false;
    for(E a=rows;a;a=right(a)) {
        E h=left(a);
        int n=num64(left(h));
        if(!n) continue;
        q=factor(right(h),n,q);
        if(!q || q->d>2 || q->d<1 || n>16) return NAN;
        degree+=n*q->d;
        if(degree>48) return NAN;
        double b=q->a[q->d-1]/q->a[q->d],c=q->d==2?q->a[0]/q->a[2]:0;
        if(!(fabs(b)<=16 && fabs(c)<=16)) return NAN;
        if(q->d==1) {real=true;continue;}
        double disc=b*b-4*c;
        if(fabs(disc)<.01) return NAN;
        if(disc>0) {real=true;continue;}
        double dx=-b-2*t;
        if(dx>0) slope=fmin(slope,.65*sqrt(-disc)/dx);
    }
    gap+=degree;
    for(Factor *r=p;r;r=r->next) {
        if(r->d>8 || r->n>48) return NAN;
        gap-=r->d*r->n;
    }
    if(gap<2) return NAN;
    if(!real) slope=fmin(.05,slope);
    Pole *pole=scratch_try((degree+1)*sizeof *pole);
    if(!pole) return NAN;
    double prev=NAN;
    for(int panels=16,i=0;panels<=192;panels+=panels/2,i++) {
        double a=(i&1)?.95:1.05;
        /* On far negative rays centre finite poles in the
           transformed interval, not within a few ulps of u=1. */
        double length=a*fmax(1,-t);
        Z v={length,length*a*slope};
        if(!chart734(pole,q,t,v)) return NAN;
        double y=path(p,q,gap,s,t,v,panels,pole);
        if(isfinite(y) && fabs(y-prev)<2e-9*fabs(y)) return y;
        prev=y;
    }
    return NAN;
}

static double evaluate(E args,double t,int j,int h) {
    E rows=left(args),max=nth(args,1);
    bool grouped=op(left(rows))==LIST;
    if(!grouped) rows=cons(cons(max,rows),0);
    E source=nth(args,2);
    Factor *poly=NULL;
    if(op(source)==LIST) {
        if(op(left(source))==LIST) {
            for(E u=source;u;u=right(u)) {
                E row=left(u);
                int64_t n=num64(left(row));
                if(n<1 || n>INT32_MAX || (length(row)>2 && n>ROOT_DEG*(int)num64(max))) return NAN;
                poly=factor(right(row),(int)n,poly);
                if(!poly) return NAN;
            }
        } else if(!(poly=factor(source,1,NULL))) return NAN;
        if(grouped) {
            /* The ray method needs the actual denominator Q^m, not
               just its first row. Remove equal factors using exact CAS
               lists before any floating point series arithmetic. Keep
               zero-order rows so the original domain check still runs.
               A cancelled exponent only pads the high traces with zero. */
            E reduced=0;
            for(E a=rows;a;a=right(a)) {
                E q=right(left(a));
                int n=(int)num64(left(left(a)));
                for(Factor *r=poly;r && n;r=r->next) if(q==r->key) {
                    int k=r->n<n?r->n:n;
                    r->n-=k; n-=k;
                }
                reduced=cons(cons(integer(n),q),reduced);
            }
            rows=reduced;
        } else if(j<0) {
            Factor *den=factor(right(left(rows)),(int)num64(max),NULL);
            if(den) {
                double y=ray(poly,den,t);
                if(isfinite(y)) return y;
            }
        }
    }
    if(!poly && num64(source)>INT32_MAX) return NAN;
    int m=(int)num64(max),s=poly?0:(int)num64(source),width=0;
    for(E a=rows;a;a=right(a)) {
        int d=length(left(a))-2;
        if(d>width) width=d;
    }
    E *p=scratch((width+1)*sizeof(E));
    Z *z=scratch((2*width+1+2*m)*sizeof *z),*b=z+width,*c=b+width+1,*v=c+m;
    double den=1,total=0,check=0,weight=0,norm=0;
    for(E a=rows;a;a=right(a)) {
        E row=left(a),q=right(row);
        int n=(int)num64(left(row)),d=length(q)-1;
        for(int i=0;i<=d;i++) { p[i]=left(q); q=right(q); }
        double y=0;
        for(int i=d;i>=0;i--) y=y*t+scalar(p[i]);
        if(!y) return NAN;
        den*=pow(y,n);
        if(!den || !isfinite(den)) return NAN;
        cas_polynomial_zeros(p,d,z);
        for(int i=0;i<d;i++) {
            Z r=z[i],w={t-r.x,-r.y};
            /* Both reconstructions use t-r. Reject a near-pole input
               even when they agree after rounding. */
            double distance=hypot(w.x,w.y);
            if(distance<=1e-8*(n+h+!n)*(fabs(t)+hypot(r.x,r.y))) return NAN;
            if(!n) continue;
            int power=j<0?n-1:h;
            double guard=grouped && poly?(distance<1?pow(distance,power):1):-1;
            int ok=coefficients(rows,row,r,s,poly,n,c,v,b,guard);
            if(!ok) return NAN;
            if(ok<0) {
                /* An inaccurate convolution invalidates the partial
                   fractions. Finish checking every remaining pole
                   before trying the independent integral. */
                if(j>=0 || !grouped) return NAN;
                total=NAN;
                continue;
            }
            Z y={0,0},u=inv(w);
            for(int k=0;k<n;k++) y=times(plus(y,c[k]),u);
            check+=y.x;
            norm+=fabs(y.x);
            if(j>=n) continue;
            Z kernel=h?powi(u,h):(Z){log(hypot(w.x,w.y)),w.y?atan2(w.y,w.x):0};
            double part=times(c[j<0?n-1:n-1-j],kernel).x;
            total+=part; weight+=fabs(part);
            if(j<0) {
                Z power=u;
                for(int l=1;l<n;l++) {
                    part=times(c[n-1-l],power).x/l;
                    total-=part;
                    weight+=fabs(part);
                    power=times(power,u);
                }
            }
        }
    }
    double target=0;
    if(poly) {
        target=1;
        for(Factor *f=poly;f;f=f->next) {
            double bound;
            Z val=horner(f,(Z){t,0},false,&bound);
            target*=powi(val,f->n).x;
        }
    } else target=pow(t,s);
    target/=den;
    bool bad=!isfinite(target) || !isfinite(check) || !isfinite(total) ||
        fabs(target-check)>2e-8*(1+fabs(target)) ||
        weight>1e7*(j<0?fabs(total):1+fabs(total)) || norm>1e7*(1+fabs(target));
    /* Retain all pole checks before selecting a numerical chart.
       A decaying tail needs a relative reconstruction test. Only
       try a bent path if the real tail also failed, and the direct
       reconstruction is unsafe or loses at least six digits. */
    if(j<0 && grouped && (bad || fabs(target-check)>1e-11*fabs(target) ||
       weight>1e4*fabs(total) || norm>1e4*fabs(target))) {
        int mem=scratch_mark();
        double y=tail732(args,rows,poly,s,t);
        scratch_release(mem);
        if(!isfinite(y) && (bad || weight>1e6*fabs(total))) y=bent733(rows,poly,s,t);
        if(isfinite(y)) return y;
    }
    return bad?NAN:total;
}
/* A complete sparse trace has the same constant as the integral
   back from +infinity if the differential decays at least as t^-2.
   Bend each real half-axis a little into the complex plane instead
   of subtracting principal parts at individual multiple poles.
   A real logarithmic residue changes only the imaginary part. */
typedef struct {
    E rows;
    double coef[ROOT_DEG+1],a;
    int n,l,s,d,sign,panels,count;
    bool outer,reverse;
    double total,norm;
} Sparse;

/* Certify an open pole-free sector 0<arg z<pi/n on a signed
   half-axis. With at most one sign change, rotate between the
   two groups of exponents: all terms then lie in one half-plane.
   For A z^p - B z^q + C, A,B,C>0 and A-B+C<=0, the stationary
   minimum is nonpositive. On Im H=0 inside that sector we have
   r^(p-q)=B sin(q theta)/(A sin(p theta)), starting at that
   minimum. Re H decreases with theta since its derivative there
   is -|z H'|^2/Im(z H') and Im(z H')=(p-q) A Im(z^p)>0. */
static int sector(E rows,int sign) {
    int bend=0;
    for(;rows;rows=right(rows)) {
        double prev=0,sum=0;
        bool exact=true;
        int count=0,turns=0;
        for(E r=right(left(rows));r;r=right(right(r))) {
            E c=left(right(r));
            double y=scalar(c)*(num64(left(r))&1?sign:1);
            if(cas_exact_den(c)!=1) exact=false;
            if(y*prev<0) turns++;
            sum+=y; count++; prev=y;
        }
        if(turns>1 && (count!=3 || !exact || prev*sum>0)) return -1;
        if(turns) bend=1;
    }
    return bend;
}
static Z csroot(Z z) {
    double a=sqrt(.5*(hypot(z.x,z.y)+z.x));
    return (Z){a,z.y/(2*a)};
}
/* On the conic with b=0 use z=sqrt(|X|) or its reciprocal.
   v=u^2, |X|=k v/(1-v^2), u=t or 1/t. The Jacobian absorbs
   1+v^2 and contributes W^(3/2)/sqrt(k), W=1-v^2.
   On the reciprocal segment W=z^2 k v, so the remaining
   power is z^(2s+1). Evaluate all rows in reverse there. */
static __attribute__((noinline)) Z gap_sample(Sparse *g,Z z) {
    bool rev=g->reverse;
    Z w=g->a?times(z,z):z, v=z, a={1,0},bad={NAN,0};
    if(g->a) {
        double k=fabs(g->a);
        Z l={k,0},h=scale(w,2);
        if(rev) { l=scale(w,k); h=(Z){2,0}; }
        Z u=scale(inv(plus(l,csroot(plus(times(h,h),times(l,l))))),2);
        v=rev?u:times(w,u);
        Z W=scale(u,k);
        a=scale(times(csroot(W),powi(inv(W),g->d-1)),1/sqrt(k));
        if(rev) a=times(a,times(z,powi(w,g->s)));
        if(g->outer) a=times(a,powi(v,2*g->d-3-g->l));
        else if(g->d&1) a=scale(a,-1);
    } else {
        a=powi(z,rev?g->d-g->l-2:g->s);
        if(g->sign<0 && (g->s&1)) a=scale(a,-1);
    }
    Z p={0,0};
    bool back=g->a?g->outer:rev;
    for(int i=g->l;i>=0;i--) {
        int j=back?g->l-i:i;
        p=times(p,v);
        p.x+=g->coef[j]*(!g->a && (j&1)?g->sign:1);
    }
    a=times(a,p);
    for(E b=g->rows;b;b=right(b)) {
        tick();
        E row=left(b);
        int d=num64(nth(row,1)),m=num64(left(row));
        Z f={0,0};
        double norm=0;
        for(E r=right(row);r;r=right(right(r))) {
            int e=num64(left(r));
            Z y=scale(powi(w,rev?d-e:e),scalar(left(right(r)))*(e&1?g->sign:1));
            f=plus(f,y);
            norm+=fabs(y.x)+fabs(y.y);
        }
        if(!(norm*m<=2e7*(fabs(f.x)+fabs(f.y)))) return bad;
        a=times(a,powi(inv(f),m));
    }
    return a;
}
/* Bound the variation of each row on the entire segment by
   |segment| sum e|c_e| R^(e-1). This enforces extra subdivisions
   even if every Gaussian node would miss a narrow peak. */
static bool resolved(const Sparse *g,Z z,Z u) {
    double width=hypot(u.x-z.x,u.y-z.y);
    double r=fmax(hypot(z.x,z.y),hypot(u.x,u.y));
    /* If both points are off-axis, the certified sector alone
       gives a lower bound on distance to every zero. */
    if(!r || width<=.5*fmin(fabs(z.y),fabs(u.y))) return true;
    int k=g->a?2:1;
    for(E b=g->rows;b;b=right(b)) {
        E row=left(b);
        int d=num64(nth(row,1));
        Z f={0,0};
        double slope=0;
        for(E q=right(row);q;q=right(right(q))) {
            int e=num64(left(q)),j=k*(g->reverse?d-e:e);
            double c=scalar(left(right(q)))*(e&1?g->sign:1);
            f=plus(f,scale(powi(z,j),c));
            if(j) slope+=j*fabs(c)*powi((Z){r,0},j-1).x;
        }
        if(width*slope>.85*hypot(f.x,f.y)) return false;
    }
    return true;
}
static double quad(Sparse *g,Z z,Z h,double *norm) {
    static const double x[]={.1834346424956498,.525532409916329,
                             .7966664774136267,.9602898564975363};
    static const double w[]={.362683783378362,.3137066458778873,
                             .2223810344533745,.1012285362903763};
    double sum=0;
    for(int i=0;i<8;i++) {
        Z p=plus(z,scale(h,.5*(1+(i&1?x[i/2]:-x[i/2]))));
        Z y=times(h,gap_sample(g,p));
        *norm+=.5*w[i/2]*(fabs(y.x)+fabs(y.y));
        sum+=.5*w[i/2]*y.x;
    }
    return sum;
}
static bool segment(Sparse *g,Z z,Z end) {
    Z delta=plus(end,scale(z,-1));
    if(!delta.x && !delta.y) return true;
    int path=1;
    double a=0,b=1;
    for(;;) {
        if(--g->panels<0) return false;
        double mid=(a+b)*.5,norm=0,sum=0;
        Z x=plus(z,scale(delta,a)),h=scale(delta,b-a),half=scale(h,.5);
        bool split=!resolved(g,x,plus(x,h));
        if(b==1 && !z.x && hypot(h.x,h.y)*g->count>hypot(end.x,end.y)) split=true;
        if(!split) {
            double all=quad(g,x,h,&norm);
            sum=quad(g,x,half,&norm)+quad(g,plus(x,half),half,&norm);
            if(!isfinite(norm) || !isfinite(sum)) return false;
            split=fabs(all-sum)>2e-12+1e-10*fabs(sum);
        }
        if(split) {
            if(path>>28) return false;
            path*=2; b=mid; continue;
        }
        g->total+=sum; g->norm+=norm;
        while(path&1) {
            if(path==1) return true;
            path>>=1;
            a-=b-a;
        }
        path++;
        double d=b-a; a=b; b+=d;
    }
}
/* Integrate [0,r] or [r,infinity] with the same rotation on both
   sides of 1. In reciprocal coordinates the path is traversed
   backwards, absorbing the minus sign of d(1/z). */
static bool stretch(Sparse *g,int sign,double r,bool tail) {
    if((!r&&!tail) || (isinf(r)&&tail)) return true;
    g->sign=sign;
    int bend=sector(g->rows,sign);
    /* If no sector was certified, stay on the real axis. Then
       resolved() must prove non-vanishing on each entire panel. */
    double phase=bend>0?1.4/g->n:0;
    if(g->a) phase*=.5;
    Z direction={cos(phase),sin(phase)};
    g->reverse=r>1;
    if(g->reverse) { r=1/r; direction.y*=-1; }
    Z x={r,0},u=scale(direction,r),zero={0,0};
    if(!isfinite(gap_sample(g,x).x)) return false;
    if(tail==g->reverse)
        return segment(g,zero,u) && segment(g,u,x);
    if(!segment(g,x,u) || !segment(g,u,direction)) return false;
    g->reverse=!g->reverse; direction.y*=-1;
    return segment(g,zero,direction);
}
static __attribute__((noinline)) double gap_value(E args,double t) {
    E q=left(args),hdr=left(q),p=nth(args,2);
    int len=length(hdr);
    if(len!=2 && (len!=4 || !isint(nth(hdr,3),0))) return NAN;
    Sparse g={.rows=right(q),.panels=900,.l=length(p)-1};
    if(num64(nth(hdr,1))>1000000) return NAN;
    g.s=num64(nth(hdr,1));
    int N=0;
    for(E b=g.rows;b;b=right(b)) {
        E row=left(b);
        int64_t n=num64(nth(row,1)),k=num64(left(row));
        if(k>64 || n>(1000000-N)/k || !isint(nth(row,length(row)-2),0)) return NAN;
        N+=k*n;
        if(n>g.n) g.n=n;
    }
    g.count=N; g.d=N-g.s;
    for(int i=0;p;p=right(p)) g.coef[i++]=scalar(left(p));
    if(len==2) {
        if(g.d<g.l+2 || !stretch(&g,1,t>0?t:0,true) ||
           (t<0 && !stretch(&g,-1,-t,false))) return NAN;
    } else {
        g.a=scalar(nth(hdr,2));
        if(g.d>64 || fabs(g.a)<1e-4 || fabs(g.a)>1e4) return NAN;
        double u=fabs(t)>1?fabs(1/t):fabs(t);
        double r=u==1?INFINITY:u*sqrt(fabs(g.a)/((1-u)*(1+u)*(1+u*u)));
        int sign=g.a>0?1:-1;
        g.outer=true;
        if(!stretch(&g,sign,t>1?r:INFINITY,false) ||
           (t< -1 && !stretch(&g,sign,r,true))) return NAN;
        g.outer=false;
        if(t<1 && !stretch(&g,-sign,t>0?r:0,true)) return NAN;
        if(t<0 && !stretch(&g,-sign,t< -1?INFINITY:r,false)) return NAN;
    }
    return isfinite(g.total) && g.norm<=1000*(1+fabs(g.total))?-g.total:NAN;
}
double pole_trace_value(E args,double t,double j,double h) {
    if(cas_gap_marker(left(args)))
        return j==-1 && length(args)==3 && isfinite(t)?gap_value(args,t):NAN;
    if(j==-1 && h==0 && isfinite(t)) {
        extern double cas_quad_value711(E,double);
        double v=cas_quad_value711(args,t);
        if(isfinite(v)) return v;
    }
    int64_t m=num64(nth(args,1));
    if(!isfinite(t) || !(j>=-1 && j<m && h>=0 && h<=4096) ||
       floor(j)!=j || floor(h)!=h || ((j<0 || !h) && length(args)==5) || m>64) return NAN;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    double y=evaluate(args,t,(int)j,(int)h);
    cas_rewind(mem,saved);
    return y;
}

