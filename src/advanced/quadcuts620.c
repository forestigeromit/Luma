/* Hints for the Gauss-Kronrod fallback, never modifications of f.
   A large smooth background can mask a localised exponential in both
   estimates on a panel. Place an endpoint at each candidate maximum
   of exp(-c P(x)^(2m)), including tangencies of P to the axis. */
#include "quadlocal628.h"
#include <float.h>
enum { DEG=6 };
typedef struct {
    E x;
    double *cut;
    int n,cap;
    bool more;
} Grid;

static void insert(Grid *g,double t)
{
    if(!isfinite(t) || t<=g->cut[0]) return;
    int i=1;
    while(i<g->n && g->cut[i]<t) i++;
    if(i==g->n) return;
    /* Squaring the initial abscissa in the endpoint map uses about
       twenty bits. Avoid a panel which would already round to its
       origin on the first sample. */
    double margin=g->x?1e-8*fabs(t)+DBL_MIN:0;
    if(t-g->cut[i-1]<=margin || g->cut[i]-t<=margin) return;
    if(g->n==g->cap) {
        /* Retain the earliest inner cuts. The next pass starts at
           the last retained cut, so no peak silently disappears. */
        g->more=true;
        if(i==g->n-1) return;
    } else {
        g->cut[g->n]=g->cut[g->n-1];
        g->n++;
    }
    for(int j=g->n-2;j>i;j--) g->cut[j]=g->cut[j-1];
    g->cut[i]=t;
}

/* Explicit affine shifts keep exact spacing, including adjacent
   representable positions, ahead of optional sampling hints. */
void cas_insert_cut747(double *cuts,int *n,int cap,double c)
{
    if(*n>=cap) return;
    Grid g={0,cuts,*n,cap,false};
    insert(&g,c);
    *n=g.n;
}

/* Horner sign, with a relative cancellation test at stationary points. */
static int sign_at(const double *p,int d,double x,bool critical)
{
    double y=p[d],m=fabs(y);
    while(d) {
        y=y*x+p[--d];
        m=m*fabs(x)+fabs(p[d]);
    }
    if(critical && fabs(y)<=32*DBL_EPSILON*m) return 0;
    return (y>0)-(y<0);
}

/* Isolate the real zeros on the consecutive monotonicity intervals.
   Each recursive level reduces the degree. A stationary zero is
   recorded once and its adjacent brackets need no further split. */
static int roots(const double *p,int d,double l,double r,double *out)
{
    if(d==1) {
        double t=-p[0]/p[1];
        if(t<l || t>r || !isfinite(t)) return 0;
        out[0]=t;
        return 1;
    }
    double dp[DEG]={0},a[DEG];
    for(int i=0;i<d;i++) dp[i]=(i+1)*p[i+1];
    int k=roots(dp,d-1,l,r,a),n=0;
    a[k]=r;
    int s=sign_at(p,d,l,true);
    if(!s) out[n++]=l;
    for(int i=0;i<=k && n<d;i++) {
        double b=a[i];
        int t=sign_at(p,d,b,true);
        if(!t) {
            if(b>l) out[n++]=b;
        } else if(s && t!=s) {
            for(int j=0;j<100;j++) {
                if(!(j&15)) tick();
                double m=.5*(l+b);
                if(m==l || m==b) break;
                int y=sign_at(p,d,m,false);
                if(!y) { b=l=m; break; }
                if(y==s) l=m;
                else b=m;
            }
            out[n++]=.5*(l+b);
        }
        l=a[i]; s=t;
    }
    return n;
}

static E wave(E f,E x)
{
    int k=op(f);
    if(k==SIN || k==COS) return depends(f,x)?f:0;
    if(k<ADD || k>NEG) return 0;
    E u=wave(left(f),x);
    return u?u:wave(right(f),x);
}

/* The same isolation works for P(sin(ax+b)) or P(cos(ax+b)).
   Infinite periodic families are outside this finite list. */
static __attribute__((noinline)) void peaks(Grid *g,E f)
{
    E x=g->x,t=wave(f,x);
    double l=g->cut[0],r=g->cut[g->n-1],m=0,v=0,period=0;
    const double tau=6.2831853071795864769;
    if(t) {
        if(!isfinite(l) || !isfinite(r) || polynomial_order(left(t),x)!=1) return;
        int n;
        E *q=cas_dense_poly(left(t),x,&n);
        if(n!=1) return;
        m=numeric(q[1],0,0);
        v=numeric(q[0],0,0)+(op(t)==COS?.25*tau:0);
        period=tau/fabs(m);
        if(!isfinite(m) || !m || !isfinite(v) || !isfinite(period) ||
           r-l>period*g->cap) return;
    }
    int d=polynomial_order(f,t?t:x);
    if(d<1 || d>DEG) return;
    E *coef=cas_dense_poly(f,t?t:x,&d);
    double p[DEG+1],zeros[DEG+2],scale=0;
    for(int i=0;i<=d;i++) {
        p[i]=numeric(coef[i],0,0);
        if(!isfinite(p[i])) return;
        if(fabs(p[i])>scale) scale=fabs(p[i]);
    }
    while(d && !p[d]) d--;
    if(!d) return;
    for(int i=0;i<=d;i++) p[i]/=scale;
    if(!p[d]) return;
    double bound=t?1:1+1/fabs(p[d]);
    if(bound>1e20) bound=1e20;
    double lo=t?-1:fmax(l,-bound),hi=t?1:fmin(r,bound);
    if(!(lo<hi)) return;
    int n=roots(p,d,lo,hi,zeros);
    if(!n) {
        /* A near tangency can still give a narrow peak even if
           P stays strictly positive. Also try the wave extrema. */
        if(d>1) {
            for(int i=1;i<=d;i++) p[i-1]=i*p[i];
            n=roots(p,d-1,lo,hi,zeros);
        }
        if(t) { zeros[n++]=-1; zeros[n++]=1; }
    }
    for(int i=0;i<n;i++) {
        if(!t) { insert(g,zeros[i]); continue; }
        double angle=asin(zeros[i]);
        for(int j=0;j<2;j++,angle=.5*tau-angle) {
            double a=(angle-v)/m;
            a+=ceil((l-a)/period)*period;
            for(int k=0;k<=g->cap && a<r;k++,a+=period) insert(g,a);
        }
    }
}

/* For periodic families, enumerate the next roots in increasing x.
   Recompute from the phase index to avoid drifting off the root when
   continuing a long interval with another small batch of cuts. */
static bool family(Grid *g,double r,QuadLocal *z,double phase,double v)
{
    const double tau=6.2831853071795864769;
    double m=z->rate;
    if(m<0) { m=-m; v=-v; phase=-phase; }
    double x=g?g->cut[0]:r;
    double k=round((m*x+v-phase)/tau);
    if(!isfinite(k) || fabs(k)>0x1p50) {
        if(g) fail("No convergence");
        return false;
    }
    if(!g) return (phase+k*tau-v)/m==x;
    for(int j=0;j<=g->cap;j++) {
        double a=(phase+(k+j)*tau-v)/m;
        if(!(a<g->cut[g->n-1])) return false;
        insert(g,a);
    }
    /* More roots than fit in this batch. */
    g->more=true;
    return false;
}

/* A mixed quadratic has g(r+d) = d*(g'(r)+a*d). Use the
   cancellation-free root formula, and require the discriminant to
   be separated from a double root before binding a simple zero. */
static bool quadratic(Grid *g,E f,E x,double r,QuadLocal *z)
{
    if(polynomial_order(f,x)!=2) return false;
    CasCheckpoint cp=cas_checkpoint();
    int d;
    E *p=cas_dense_poly(f,x,&d);
    double a=d==2?numeric(p[2],0,0):0;
    double b=d==2?numeric(p[1],0,0):0;
    double c=numeric(p[0],0,0);
    cas_rewind(cp.mem,cp.pool);
    if(!a || !b || !isfinite(a) || !isfinite(b) || !isfinite(c)) return false;
    double ac=4*a*c,disc=b*b-ac;
    if(!(disc>64*DBL_EPSILON*(b*b+fabs(ac)))) return false;
    double delta=copysign(sqrt(disc),b),q=-.5*(b+delta);
    if(g) { insert(g,q/a); insert(g,c/q); return false; }
    if(r!=q/a && r!=c/q) return false;
    *z=(QuadLocal){0,r==q/a?-delta:delta,0,0,a};
    return true;
}

/* Use the identical inverse branches for hint generation and local
   evaluation. A small residual alone cannot certify a zero, especially
   just outside a bound. Never use an approximate equality here. */
static bool geometry(Grid *g,E f,E x,double r,QuadLocal *z)
{
    CasView a=cas_view(f);
    E b=0;
    int kind=a.kind;
    bool reverse=false;
    if(kind==SUB || kind==ADD) {
        E u=a.x;
        b=a.y;
        if(!depends(u,x)) { u=a.y; b=a.x; reverse=kind==SUB; }
        bool mixed=depends(b,x);
        a=cas_view(u);
        if((mixed || a.kind!=POW || a.x!=x) && quadratic(g,f,x,r,z)) return true;
        if(mixed) return false;
    }
    int k=a.kind;
    if(k!=SIN && k!=COS && k!=LOG && k!=EXP && k!=SQRT && k!=POW)
        return false;
    if(g && k!=POW && !isfinite(g->cut[g->n-1]-g->cut[0])) return false;
    if(!b && k!=SIN && k!=COS && k!=LOG && k!=POW) return false;
    int n=k==POW && cas_exact_den(a.y)==1?cas_exact_num(a.y):0;
    if(k==POW && (n<2 || (n<=64 && (!b || a.x!=x)))) return false;
    double c=b?numeric(b,0,0):0;
    if(kind==ADD) c=-c;
    if(!isfinite(c)) return false;
    E u=a.x;
    double m=1,v=0;
    if(u!=x) {
        if(polynomial_order(u,x)!=1) return false;
        CasCheckpoint cp=cas_checkpoint();
        int d;
        E *p=cas_dense_poly(u,x,&d);
        m=d==1?numeric(p[1],0,0):0;
        v=numeric(p[0],0,0);
        cas_rewind(cp.mem,cp.pool);
        if(!isfinite(m) || !m || !isfinite(v)) return false;
    }
    *z=(QuadLocal){-k,reverse?-1:1,c,m,0};
    double root;
    if(k==SIN || k==COS) {
        if(fabs(c)>1) return false;
        double angle=k==SIN?asin(c):acos(c);
        z->base=sqrt((1-c)*(1+c))*(k==SIN?1:-1);
        if(family(g,r,z,angle,v)) return true;
        if(fabs(c)==1) return false;
        z->base=-z->base;
        return family(g,r,z,(k==SIN?3.14159265358979323846:0)-angle,v);
    }
    if(k==POW) {
        /* Split a bare high power at both unit levels even if its
           denominator has no zero. A transition only O(1/n) wide
           can lie entirely between the first two quadrature nodes. */
        if(b && (!c || (c<0 && !(n&1)))) return false;
        double y=!b?1:n==2?sqrt(c):copysign(pow(fabs(c),1./n),c);
        z->order=n;
        if(g && v && n>64) insert(g,-v/m);
        for(int i=0;i<2;i++,y=-y){
            root=(y-v)/m;
            if(g) insert(g,root);
            else if(r==root){
                z->rate=m/y;
                if(!b && y<0 && (n&1)) z->slope=-1;
                return true;
            }
            if(b && (n&1)) break;
        }
        return false;
    } else if(k==EXP) {
        if(c<=0) return false;
        root=(log(c)-v)/m;
    } else if(k==LOG) {
        z->base=exp(c);
        if(!z->base || !isfinite(z->base)) return false;
        root=(z->base-v)/m;
    } else {
        if(c<=0) return false;
        root=(c*c-v)/m;
    }
    if(g) insert(g,root);
    return !g && r==root;
}

bool cas_quad_local628(E f,E x,double r,QuadLocal *z)
{
    return geometry(NULL,f,x,r,z);
}

/* For profiles outside the low-degree isolator and inverse charts,
   a sign bracket is still a useful sampling hint. Restrict this extra
   work to scaled even powers and absolute values. A bracket alone
   never justifies replacing an expression by a local expansion. */
static __attribute__((noinline)) void bracket(Grid *g,E f)
{
    double l=g->cut[0],h=g->cut[g->n-1];
    if(!isfinite(h-l) || !depends(f,g->x)) return;
    int degree=polynomial_order(f,g->x);
    if(degree>=0 && degree<=DEG) return;
    double a=l,fa=numeric(f,g->x,a);
    for(int i=1;i<=32;i++) {
        double b=l+(h-l)*(i/32.),fb=numeric(f,g->x,b);
        if(!fb) insert(g,b);
        if(isfinite(fa) && isfinite(fb) && fa && fb && (fa<0)!=(fb<0)) {
            double p=a,q=b;
            for(int j=0;j<64;j++) {
                double t=p+.5*(q-p);
                if(t==p || t==q) break;
                double v=numeric(f,g->x,t);
                if(!isfinite(v)) break;
                if(!v) { p=q=t; break; }
                if((v<0)==(fa<0)) p=t;
                else q=t;
            }
            insert(g,p+.5*(q-p));
        }
        a=b; fa=fb;
    }
}

/* Keep the temporary inverse data off the recursive scanner's stack. */
static __attribute__((noinline)) void hint(Grid *g,E f)
{
    QuadLocal tmp;
    geometry(g,f,g->x,0,&tmp);
}

/* Process the entire level function before visiting its children.
   A cut for P(x) does not account for the displaced zero of P(x)-c. */
static void profile(Grid *g,E f)
{
    CasCheckpoint cp=cas_checkpoint();
    int before=g->n;
    hint(g,f);
    if(g->n==before) bracket(g,f);
    peaks(g,f);
    cas_rewind(cp.mem,cp.pool);
}

/* Split at zeros inside rational peaks and radicals too. The Gaussian
   scan below also isolates more general polynomial and wave factors. */
static void candidates(Grid *g,E f,bool den)
{
    CasView term=cas_view(f);
    int k=term.kind;
    if(k<ADD || k>ABS || f==g->x) return;
    tick();
    E a=term.x,b=term.y;
    if((k==ADD || k==SUB || k==LOG || k==POW || (den && (k==SIN || k==COS))) &&
       depends(f,g->x))
        hint(g,f);
    if(k==POW && !depends(b,g->x)) {
        double p=numeric(b,0,0);
        den=den || p<0 || (p>0 && p<1);
    }
    if(den && (k==ADD || k==SUB) && depends(a,g->x) && depends(b,g->x)) {
        CasCheckpoint cp=cas_checkpoint();
        peaks(g,f);
        cas_rewind(cp.mem,cp.pool);
    }
    if(den && k==POW && (op(a)==ADD || op(a)==SUB) &&
       cas_exact_den(b)==1 && num(b)>0 && !(num(b)&1)) profile(g,a);
    candidates(g,a,den || k==SQRT || k==LOG);
    if(b) candidates(g,b,k==DIV || (den && k!=POW));
}

static void scan(Grid *g,E f,double scale)
{
    tick();
    CasView term=cas_view(f);
    int k=term.kind;
    E a=term.x,b=term.y;
    if(!scale) {
        if(k==EXP) scan(g,a,1);
        else if(k>=ADD && k<=NEG) {
            scan(g,a,0);
            if(b) scan(g,b,0);
        }
        return;
    }
    if(scale<=-16 && (k==ADD || k==SUB)) {
        CasCheckpoint cp=cas_checkpoint();
        peaks(g,f);
        cas_rewind(cp.mem,cp.pool);
    }
    if(k==NEG) scan(g,a,-scale);
    else if(k==ADD || k==SUB) {
        scan(g,a,scale);
        scan(g,b,k==SUB?-scale:scale);
    } else if(k==MUL && !depends(a,g->x)) scan(g,b,scale*numeric(a,0,0));
    else if((k==MUL || k==DIV) && !depends(b,g->x)) {
        double v=numeric(b,0,0);
        scan(g,a,k==MUL?scale*v:scale/v);
    } else if(scale<=-16 && (k==ABS || (k==POW && cas_exact_den(b)==1 &&
               num(b)>0 && num(b)%2==0)) && a!=g->x) {
        profile(g,a);
    }
}

bool cas_quadcuts620(E f,E x,double *cuts,int *n,int cap)
{
    Grid g={x,cuts,*n,cap,false};
    if((isfinite(cuts[0]-cuts[*n-1]) || contains_kind(f,POW)) &&
       !contains_kind(f,FINITE_SUM) && !contains_kind(f,FINITE_PRODUCT))
        candidates(&g,f,false);
    if(g.n>=2 && contains_kind(f,EXP)) scan(&g,f,0);
    *n=g.n;
    return g.more;
}
