/* Numerical fallback for real definite integrals. No expression nodes are
   allocated while sampling. Only one Gauss-Kronrod panel is live at a time. */
#include "integrate.h"
#include <float.h>
#ifdef CAS_GIII
#include "advanced/quadlocal628.h"
#include "qfield.h"
#include "advanced/literal733.h"
#endif

typedef struct {
    E f,x;
    double origin,span,edge;  /* signed span, infinite for a tail */
    double sum,carry,error,norm;
    int panels;
#ifdef CAS_GIII
    E local,smooth,base,lognode,lo,hi;
    double lower,upper;
    QuadLocal z;
    double scale,beta,weight;
#endif
} Quad;

#ifdef CAS_GIII
/* Evaluate g(r+d)-g(r) in local coordinates. Retain d even when
   r+d rounds to r. The slope includes the order of subtraction. */
static double local_value(const Quad *q,double d)
{
    const QuadLocal *z=&q->z;
    double c=z->offset;
    if(z->order==-POW){
        extern double cas_peak_delta74(E,E,double,double);
        return cas_peak_delta74(q->local,q->x,q->origin,d);
    }
    if(!z->order) return d*(z->slope+z->base*d);
    if(z->order==1) return z->slope*(d+c);
    if(z->order>1) {
        if(z->order==2) return z->slope*d*(2*q->origin+d);
        /* The affine base changes from y to y+m*d. At a root,
           c=y^n and rate=m/y. At a unit cut, c=0 marks the bare
           power and the slope contains its sign. The split at
           base zero keeps each local chart on one branch. */
        double v=z->order*log1p(d*z->rate);
        return z->slope*(c?c*expm1(v):exp(v));
    }
    double u=z->rate*d;
    switch(-z->order) {
    case EXP: return z->slope*c*expm1(u);
    case LOG: return z->slope*log1p(u/z->base);
    case SQRT: return z->slope*u/(sqrt(c*c+u)+c);
    default: {
        double s=sin(.5*u);
        return z->slope*(z->base*sin(u)-2*c*s*s);
    }
    }
}
#endif

/* Work outwards from either endpoint. Squaring removes square-root
   singularities. At zero higher powers also smooth logarithmic ones.
   On a tail, t = origin +/- 1/u^4, with no arbitrary truncation at large t. */
#ifdef CAS_GIII
extern double numeric_pair(E,E,double,E,double);
#endif
static bool cluster(const Quad *q)
{
#ifdef CAS_GIII
    return q->local || fabs(q->origin)<1.e-8*fabs(q->span);
#else
    return q->origin==0;
#endif
}

static double ordinate(const Quad *q,double u)
{
#ifdef CAS_GIII
    if(q->smooth) {
        /* For B^(-p) put B=h*v^(1/(1-p)); the Jacobian cancels
           B^(-p). v=u^4/(u^4+(1-u)^4) smooths powers of ln(v) and
           resolves the boundary layer of the residual near v=1. */
        double t, y;
        if(q->lognode || q->beta>1024) {
            double d=1-u,r=d/u;
            r*=r;
            double z=-q->beta*log1p(r*r);
            double dx=q->span*exp(z);
            t=q->origin+dx;
            double w=q->lognode && q->lognode==q->local?local_value(q,dx):z;
            double a=u*u,b=d*d,h=a*a+b*b;
            y=q->weight*4*a*u*b*d/(h*h)*
              numeric_pair(q->smooth,q->x,t,q->lognode,w);
        } else {
            t=q->origin+q->span*pow(u,q->beta);
            y=q->weight*numeric(q->smooth,q->x,t);
        }
        if(!isfinite(y)) fail("Singular / non-real");
        return y;
    }
#endif
    double d=u*u;
    int power=2;
    if(isinf(q->span)) {
        d=(q->span>0 ? 1 : -1)/(d*d);
        power=4;
    } else {
        if(cluster(q)) {
            d*=d; power=4;
            if(!isfinite(q->edge)) { d*=d; power=8; }
        }
        d*=q->span;
    }
    double t=q->origin+d;
#ifdef CAS_GIII
    /* The local difference retains low bits lost when origin+d rounds
       to origin. Other factors still see the physical coordinate. */
    if(!isfinite(t) || (!q->local && t==q->origin)) fail("No convergence");
    double r=q->local?local_value(q,d):0;
    double y=q->local?numeric_pair(q->f,q->x,t,q->local,r):numeric(q->f,q->x,t);
    y*=power*fabs(d)/u;
#else
    if(t==q->origin || !isfinite(t)) fail("No convergence");
    double y=numeric(q->f,q->x,t)*(power*fabs(d)/u);
#endif
    if(!isfinite(y)) fail("Singular / non-real");
    return y;
}

/* Embedded Gauss-Kronrod pair. The Gauss nodes are the odd indices.
   Use the difference directly, reserving a roundoff allowance for large
   magnitudes which cancel when combined across panels. */
static bool panel(Quad *q,double mid,double half)
{
#ifdef CAS_GIII
    /* K31 extends G15, integrating polynomials through degree 47.
       Generated from moments, see cas3/kronrod620.py. */
    enum { LAST=15 };
    static const double abscissa[]={
        0.9980022986933971, 0.9879925180204854, 0.9677390756791391,
        0.937273392400706, 0.8972645323440819, 0.8482065834104272,
        0.790418501442466, 0.7244177313601701, 0.650996741297417,
        0.5709721726085388, 0.4850818636402397, 0.3941513470775634,
        0.29918000715316884, 0.20119409399743451, 0.1011420669187175,
    };
    static const double kronrod[]={
        0.005377479872923349, 0.015007947329316122, 0.02546084732671532,
        0.03534636079137585, 0.04458975132476488, 0.05348152469092809,
        0.06200956780067064, 0.06985412131872826, 0.07684968075772038,
        0.08308050282313302, 0.08856444305621176, 0.09312659817082532,
        0.09664272698362368, 0.09917359872179196, 0.10076984552387559,
        0.10133000701479154,
    };
    static const double gauss[]={
        0.03075324199611727, 0.07036604748810812, 0.10715922046717194,
        0.13957067792615432, 0.16626920581699392, 0.1861610000155622,
        0.19843148532711158, 0.2025782419255613,
    };
#else
    enum { LAST=7 };
    static const double abscissa[]={
        .9914553711208126,.9491079123427585,.8648644233597691,.7415311855993944,
        .5860872354676911,.4058451513773972,.2077849550078985
    };
    static const double kronrod[]={
        .02293532201052922,.06309209262997855,.1047900103222502,.1406532597155259,
        .1690047266392679,.1903505780647854,.2044329400752989,.2094821410847278
    };
    static const double gauss[]={
        .1294849661688697,.2797053914892767,.3818300505051189,.4179591836734694
    };
#endif
#ifdef CAS_GIII
    tick();
    if(++q->panels>50000) fail("No convergence");
    double first=0;
#else
    if(++q->panels>1600) fail("No convergence");
#endif
    double y=ordinate(q,mid),g=gauss[LAST/2]*y,k=kronrod[LAST]*y,norm=fabs(k);
#ifdef CAS_GIII
    double cg=0,ck=0;
#endif
    for(int i=0;i<LAST;i++) {
        double d=half*abscissa[i];
        double a=ordinate(q,mid-d), b=ordinate(q,mid+d);
#ifdef CAS_GIII
        if(!i) first=a;
#endif
        norm+=kronrod[i]*(fabs(a)+fabs(b));
#ifdef CAS_GIII
        /* Sum the two embedded estimates independently. The
           compensation is local to the panel, not another mesh. */
        double inc=kronrod[i]*(a+b)-ck,total=k+inc;
        ck=(total-k)-inc;
        k=total;
        if(i&1) {
            inc=gauss[i/2]*(a+b)-cg;
            total=g+inc;
            cg=(total-g)-inc;
            g=total;
        }
#else
        k+=kronrod[i]*(a+b);
        if(i&1) g+=gauss[i/2]*(a+b);
#endif
    }
    double value=k*half, error=fabs(k-g)*half;
    if(!isfinite(value) || !isfinite(error) || !isfinite(norm))
        fail("No convergence");
#ifdef CAS_GIII
    /* Keep the absolute allowance proportional to the observed
       magnitude for very small tails. Above the roundoff floor use
       a 1000x tighter relative and absolute target than the GII. */
    double mass=norm*half;
    if(mass>q->scale) q->scale=fmin(mass,1);
    if(error>1.2e-14*fabs(value)+16*DBL_EPSILON*mass+1.5e-16*q->scale)
        return false;
#else
    if(error>2e-11*fabs(value)+2e-13) return false;
#endif
    if(mid==half) {
        /* A small prefactor cannot turn a divergent tail into a convergent
           one. Also check for a narrow peak just before our first node. */
        if(norm>DBL_MIN && fabs(k-g)>.1*norm) return false;
        if(isfinite(q->span) && isfinite(q->edge)) {
            double u=half*(1-abscissa[0]), d=u*u;
            if(cluster(q)) d*=d;
#ifdef CAS_GIII
            /* A large smooth background can otherwise mask a narrow
               edge peak in the embedded difference and the norm. */
            int power=cluster(q)?4:2;
            double sample=first*u/(power*fabs(q->span)*d);
            if(fabs(q->edge-sample)>1.e-4*(1+fabs(q->edge)) &&
               fabs(q->edge-sample)*fabs(q->span)*d>1.e-16*q->scale) return false;
#endif
            if(fabs(q->edge*q->span)*d>half*norm) return false;
        }
    }
    double adj=value-q->carry, total=q->sum+adj;
    q->carry=(total-q->sum)-adj;
    q->sum=total;
    q->norm+=norm*half;
    q->error+=error;
    return true;
}

/* Iterative depth-first bisection. One bit per level records which child
   is being visited, so difficult endpoints do not use extra stack space. */
static void refine(Quad *q,double a,double b)
{
    double width=b-a;
#ifdef CAS_GIII
    double start=a;
    uint64_t base=1;
#endif
    uint64_t path=1;
    for(;;) {
#ifdef CAS_GIII
        /* Reconstruct the dyadic grid from its index. Incrementing
           a by variable widths accumulates drift on oscillatory data. */
        a=start+(double)(path-base)*width;
#endif
        double half=width*.5;
        if(!panel(q,a+half,half)) {
            if(path>>62 || a+half==a) fail("No convergence");
            width=half;
            path<<=1;
#ifdef CAS_GIII
            base<<=1;
#endif
            continue;
        }
        a+=width;
        while(path&1) {
            if(path==1) return;
            path>>=1;
#ifdef CAS_GIII
            base>>=1;
#endif
            width*=2;
        }
        path++;
    }
}

static void range(Quad *q,double start)
{
    /* Unequal initial widths keep periodic samples off a regular grid. */
    double cut=start+.3819660112501051*(1-start);
    refine(q,start,cut);
    refine(q,cut,1);
}

#ifdef CAS_GIII
/* Bind one vanishing factor at a time, leaving the rest of the
   integrand in physical coordinates. Never enter bound sums. */
static E difference(Quad *q,E f,bool nearby)
{
    if(f==q->x || op(f)<ADD || op(f)>ABS) return 0;
    tick();
    E a=left(f),b=right(f);
    if(!nearby && cas_quad_local628(f,q->x,q->origin,&q->z)) return f;
    if(!nearby && (op(f)==ABS || (op(f)==POW && cas_exact_den(b)==1 &&
       num(b)>0 && num(b)%2==0))){
        extern bool cas_peak_root74(E,E,double,bool,E);
        bool interior=q->origin-q->lower>1e-7*fabs(q->origin) &&
                      q->upper-q->origin>1e-7*fabs(q->origin);
        if(!cas_quad_local628(a,q->x,q->origin,&q->z) &&
           cas_peak_root74(a,q->x,q->origin,interior,
               q->origin==q->lower?q->lo:q->origin==q->upper?q->hi:0)){
            q->z=(QuadLocal){.order=-POW};
            return a;
        }
    }
    if(op(f)==SUB || op(f)==ADD) {
        for(int i=0;i<2;i++) {
            double m=a==q->x?1:0;
            if(op(a)==MUL && right(a)==q->x && !depends(left(a),q->x)) {
                m=numeric(left(a),0,0);
            }
            if(!isfinite(m) || !m || depends(b,q->x)) { E v=a;a=b;b=v;continue; }
            double c=numeric(b,0,0)/m;
            if(op(f)==ADD) c=-c;
            bool close=nearby && isfinite(q->span) && c!=q->origin &&
                       fabs(q->origin-c)<=4*fabs(q->span) &&
                       fabs(q->span)<.001*fabs(q->origin);
            if(c==q->origin || close) {
                q->z.offset=close?q->origin-c:0;
                q->z.order=1;
                q->z.slope=i && op(f)==SUB?-m:m;
                return f;
            }
            E v=a;a=b;b=v;
        }
    }
    E t=difference(q,a,nearby);
    return t?t:difference(q,b,nearby);
}

/* Extract one singular power across products and quotients only. Never
   split a sum or move a factor through a function or a bound variable. */
static E strip_edge(Quad *q,E f,int sign)
{
    CasView v=cas_view(f);
    E a=v.x,b=v.y;
    if(v.kind==SQRT) b=rat(1,2);
    if((v.kind==POW || v.kind==SQRT) && op(b)==NUM) {
        double n=sign*(double)num(b),d=den(b),slope;
        if(!(n>=.5*d && n<d && d<=1000000*(d-n))) return 0;
        if(a==q->x && q->origin==0) slope=1;
        else if(a==q->local && q->z.order==1 && !q->z.offset) slope=q->z.slope;
        else if(polynomial_order(a,q->x)==1 && numeric(a,q->x,q->origin)==0)
            slope=numeric(diff(a,q->x),0,0);
        else return 0;
        double h=q->span*slope;
        if(!(h>0) || !isfinite(h)) return 0;
        q->beta=d/(d-n);
        q->weight=q->beta*pow(h,1/q->beta)/fabs(slope);
        q->base=a;
        return integer(1);
    }
    if(v.kind!=MUL && v.kind!=DIV && v.kind!=NEG) return 0;
    tick();
    E t=strip_edge(q,a,sign);
    if(t) return v.kind==MUL && isint(t,1)?b:node(v.kind,t,b);
    if(b && (t=strip_edge(q,b,v.kind==DIV?-sign:sign)))
        return isint(t,1)?a:node(v.kind,a,t);
    return 0;
}

/* Bind the log itself rather than its argument. At p=999/1000,
   rounding a positive distance to zero loses a visible part of the
   integral even when 1/ln(distance)^2 has a finite limit. */
static E edge_log(Quad *q,E f)
{
    CasView v=cas_view(f);
    if(v.kind<ADD || f==q->x) return f;
    tick();
    E a=v.x;
    if(v.kind==LOG) {
        bool ab=op(a)==ABS;
        if(ab) a=left(a);
        double c=1;
        if(op(a)==MUL && !depends(left(a),q->x)) { c=numeric(left(a),0,0); a=right(a); }
        else if(op(a)==DIV && !depends(right(a),q->x)) { c=1/numeric(right(a),0,0); a=left(a); }
        int k=1;
        if(op(a)==POW && cas_exact_den(right(a))==1 && num(right(a))>0) {
            k=num(right(a));
            a=left(a);
        }
        /* A common virtual coordinate log(distance) binds all such
           logs, including different scales and powers in the same g. */
        if(polynomial_order(a,q->x)==1 && numeric(a,q->x,q->origin)==0) {
            double h=numeric(diff(a,q->x),0,0)*q->span;
            if(k&1 && h<0) c=-c;
            if(ab) c=fabs(c);
            if(c>0 && h && isfinite(h) && isfinite(c)) {
                if(!q->lognode) q->lognode=node(LOG,q->base,0);
                E z=k==1?q->lognode:node(MUL,integer(k),q->lognode);
                double offset=log(c)+k*log(fabs(h));
                return offset?node(ADD,z,real(offset)):z;
            }
        }
    }
    E u=edge_log(q,v.x),w=edge_log(q,v.y);
    return u==v.x && w==v.y?f:node(v.kind,u,w);
}

static void strong_edge(Quad *q)
{
    if(contains_kind(q->f,FINITE_SUM) ||
       contains_kind(q->f,FINITE_PRODUCT)) return;
    E g=strip_edge(q,q->f,-1);
    if(!g || !(q->weight>0 && isfinite(q->weight))) return;
    q->lognode=0;
    g=edge_log(q,g);
    if(!q->lognode && op(q->local)==LOG) q->lognode=q->local;
    if(!q->lognode && q->beta<=8) return;
    double y=numeric_pair(g,q->x,q->origin,q->lognode,-2);
    if(isfinite(y)) q->smooth=g;
}

#endif

static void side(Quad *q,double origin,double span)
{
    q->origin=origin;
    q->span=span;
    q->edge=numeric(q->f,q->x,origin);
#ifdef CAS_GIII
    q->local=!contains_kind(q->f,FINITE_SUM) &&
             !contains_kind(q->f,FINITE_PRODUCT)?difference(q,q->f,false):0;
    if(!q->local && fabs(span)<.001*fabs(origin) &&
       !contains_kind(q->f,FINITE_SUM) && !contains_kind(q->f,FINITE_PRODUCT))
        q->local=difference(q,q->f,true);
    if(q->local) {
        q->edge=numeric_pair(q->f,q->x,origin,q->local,local_value(q,0));
    }
    q->smooth=0;
    if(!isfinite(q->edge)) {
        CasCheckpoint cp=cas_checkpoint();
        if(fabs(span)>8) q->span=copysign(1,span);
        strong_edge(q);
        if(q->smooth) {
            range(q,0);
            q->smooth=0;
            cas_rewind(cp.mem,cp.pool);
            if(fabs(span)>8) {
                q->span=copysign(INFINITY,span);
                range(q,1/sqrt(sqrt(fabs(span))));
            }
            return;
        }
        q->span=span;
        cas_rewind(cp.mem,cp.pool);
    }
    /* A reciprocal tail map crowds oscillations near its far end. */
    if(isfinite(span) && fabs(span)>8 &&
       (contains_kind(q->f,SIN) || contains_kind(q->f,COS))) { range(q,0); return; }
#endif
    if(fabs(span)<=8) { range(q,0); return; }
    /* Preserve resolution near a finite endpoint even on a very long ray. */
    q->span=span>0 ? 1 : -1;
    range(q,0);
    q->span=span>0 ? INFINITY : -INFINITY;
    range(q,1/sqrt(sqrt(fabs(span))));
}

/* Sample on both sides of zero and affine shifts. Otherwise an isolated
   peak far along an infinite tail can fall between every node. Return a
   common translation if all appearances of x are in the same x-c or c-x. */
#ifdef CAS_GIII
enum { MAX_CUTS=24 };
#else
enum { MAX_CUTS=8 };
#endif
#ifdef CAS_GIII
extern void cas_insert_cut747(double *,int *,int,double);
#endif
static E shifts(E f,E x,double *cuts,int *n)
{
    if(f==x || *n==MAX_CUTS) return x;
    if(op(f)<ADD) return 0;
    tick();
    E a=left(f),b=right(f);
    if(op(f)==ADD || op(f)==SUB) {
#ifdef CAS_GIII
        /* Also bracket narrow peaks with a quadratic centre. */
        for(int i=0;i<2;i++) {
            if(op(a)==POW && left(a)==x && isint(right(a),2)) {
                double v=numeric(b,0,0);
                if(op(f)==ADD) v=-v;
                if(v>0) {
                    double root=sqrt(v);
                    cas_insert_cut747(cuts,n,MAX_CUTS,-root);
                    cas_insert_cut747(cuts,n,MAX_CUTS,root);
                }
            }
            E t=a;a=b;b=t;
        }
#endif
        if(b==x || (op(b)==MUL && right(b)==x)) { E t=b; b=a; a=t; }
        if(a==x || (op(a)==MUL && right(a)==x)) {
            double m=a==x ? 1 : numeric(left(a),0,0);
            double c=m ? numeric(b,0,0)/m : NAN;
            if(op(f)==ADD) c=-c;
#ifdef CAS_GIII
            cas_insert_cut747(cuts,n,MAX_CUTS,c);
#else
            int j=1;
            while(j<*n && cuts[j]<c) j++;
            if(j<*n && cuts[j-1]<c && c<cuts[j]) {
                for(int i=*n;i>j;i--) cuts[i]=cuts[i-1];
                cuts[j]=c;
                (*n)++;
            }
#endif
            double margin=0;
#ifdef CAS_GIII
            margin=1e-6*fabs(c);
#endif
            if(a==x && isfinite(c) && cuts[0]<=c+margin && c-margin<=cuts[*n-1]) return f;
        }
    }
    E l=shifts(a,x,cuts,n),r=shifts(b,x,cuts,n);
    return l && r && l!=r ? x : l ? l : r;
}

#ifdef CAS_GIII
/* Recover an exact square before sampling a stationary zero. The
   original polynomial would lose both the value and first derivative. */
static __attribute__((noinline)) E square_profile(E f,E x)
{
    E t=f;
    while(t!=x && op(t)>=ADD && op(t)<=ABS){
        tick();
        CasView v=cas_view(t);
        if(v.kind==POW && isint(v.y,2) && (op(v.x)==ADD || op(v.x)==SUB || op(v.x)==MUL)){
            int d=polynomial_order(v.x,x);
            if(d>=2 && d<=12 && !(d&1)){
                CasCheckpoint cp=cas_checkpoint();
                E g=0;
                if(d==2){
                    E *c=cas_dense_poly(v.x,x,&d);
                    if(d==2 && op(c[2])==NUM && !isint(c[1],0)){
                        E h=divide(neg(c[1]),cas_scale(2,c[2]));
                        if(h){
                            double gap=lit_gap740(node(POW,h,v.y),node(DIV,c[0],c[2]),false);
                            if(fabs(gap)<.125*numeric(h,0,0)*numeric(h,0,0)){
                                E y=node(POW,sub(x,h),v.y);
                                g=mul(c[2],gap?node(SUB,y,real(gap)):y);
                            }
                        }
                    }
                }else{
                    QFrac q;
                    QPoly h;
                    if(qf_read(v.x,x,&q) && !q.q.d && qp_desquare(&q.p,&h) && !q.p.d && h.d)
                        g=mul(q.p.c[0],cas_pow_int(qp_expr(&h,x),2));
                }
                if(g){
                    scratch_release(cp.mem);
                    return retain_expr(cp.pool,subst(f,v.x,g));
                }
                cas_rewind(cp.mem,cp.pool);
            }
        }
        if(!depends(v.x,x)) t=v.y;
        else if(!depends(v.y,x)) t=v.x;
        else break;
    }
    return f;
}
#endif
E quadrature(E f,E x,double l,double h)
{
#ifdef CAS_GIII
    return cas_quad_bounds(f,x,l,h,0,0);
}

E cas_quad_bounds(E f,E x,double l,double h,E lo,E hi)
{
#endif
    if(!(l<h)) return fail("Need real bounds");
#ifdef CAS_GIII
    if(lo && hi && (isfinite(l)!=isfinite(h)) &&
       (op(hi)==INF || (op(lo)==NEG && op(left(lo))==INF))) {
        extern E cas_fast_peak76(E,E,E,E);
        E y=cas_fast_peak76(f,x,lo,hi);
        if(y) return y;
    }
    extern E cas_osc_numeric620(E,E,double,double);
    E wave=cas_osc_numeric620(f,x,l,h);
    if(wave) return wave;
    f=square_profile(f,x);
#endif
    Quad q={.f=f,.x=x};
    double cuts[MAX_CUTS]={l};
    int n=1;
    if(l<0 && h>0) cuts[n++]=0;
    cuts[n++]=h;
    E arg=shifts(f,x,cuts,&n);
    if(arg && arg!=x) {
        /* Integrate in the translated coordinate itself. This avoids
           subtracting nearly equal numbers at a nonzero singular endpoint. */
        double a=numeric(arg,x,l), b=numeric(arg,x,h);
#ifdef CAS_GIII
        if(lo && hi){
            extern double cas_shift76(E,E,E);
            E c=left(arg)==x?right(arg):left(arg),m=integer(1);
            if(op(arg)==SUB){
                if(left(arg)==x) c=neg(c);
                else m=neg(m);
            }
            a=cas_shift76(m,lo,c); b=cas_shift76(m,hi,c);
        }
#endif
        q.x=arg;
        cuts[0]=a<b?a:b;
        n=1;
        if(cuts[0]<0 && (a>0 || b>0)) cuts[n++]=0;
        cuts[n++]=a>b?a:b;
    }
#ifdef CAS_GIII
    double last=cuts[n-1];
    q.lower=cuts[0];q.upper=last;
    if(q.x==x) { q.lo=lo; q.hi=hi; }
next_batch:
    if(cas_quadcuts620(f,q.x,cuts,&n,MAX_CUTS)) {
        if(n<3 || !(cuts[n-2]>cuts[0])) return fail("No convergence");
        n--;
    }
#endif
    for(int i=1;i<n;i++) {
        double a=cuts[i-1], b=cuts[i];
        if(isinf(a)) side(&q,b,-INFINITY);
        else if(isinf(b)) side(&q,a,INFINITY);
        else {
            double half=(b-a)*.5;
            side(&q,a,half);
            side(&q,b,-half);
        }
    }
#ifdef CAS_GIII
    if(cuts[n-1]<last) {
        cuts[0]=cuts[n-1];
        n=1;
        if(cuts[0]<0 && last>0) cuts[n++]=0;
        cuts[n++]=last;
        shifts(f,q.x,cuts,&n);
        goto next_batch;
    }
#endif
    if(!isfinite(q.sum) || !isfinite(q.norm) || q.norm<DBL_MIN ||
#ifdef CAS_GIII
       q.error+16*DBL_EPSILON*q.norm > 2.5e-13*(q.scale+fabs(q.sum)))
#else
       q.error+32*DBL_EPSILON*q.norm > 3e-10*(1+fabs(q.sum)))
#endif
        return fail("No convergence");
    return real(fabs(q.sum)<8*DBL_EPSILON*q.norm ? 0 : q.sum);
}
