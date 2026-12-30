#include "graph.h"

typedef struct { int16_t x,y,z; } Point;
typedef struct { Point p; uint8_t cut; } Vertex;
typedef struct { double xyz[3]; } World;
typedef struct Chart Chart;
typedef struct {
    const Graph *g;
    const Chart *chart;
    double center[3],norm,inv,sy,cy,sp,cp;
} Camera;
enum { HOLE=-32768, ROWS=6, RINGS=8, CUT_U=1, CUT_V=2, DEPTH=GW*(ROWS+1) };
_Static_assert(DEPTH<=(sizeof(World)-sizeof(Vertex))*17*9,"Grid storage");

static int min(int a,int b) { return a<b?a:b; }
static int max(int a,int b) { return a>b?a:b; }
static int magnitude(int x) { return x<0?-x:x; }
static double parameter(double a,double b,int i,int n) {
    if(!i) return a;
    if(i==n) return b;
    return a+(b-a)*((double)i/n);
}

/* Restrict the ordinary grid to a possible real domain before fitting
   the camera. Up to five interior knots can straddle two jump edges or
   sample the shoulders and crest of a sharp continuous peak. */
enum { REGULAR, CURVE_SEED, FIT_WAVE, HALF_STEP };
typedef struct {
    double lo,hi,knot[5];
    int n,at,breaks,jitter,lock;
} Axis;
struct Chart {
    Axis a,b;
    double direction;
    E offset,gain;
    bool swap;
    int check,resolution;
    uint32_t row[2*RINGS+1];
    uint16_t col[4*RINGS+1];
};
typedef struct { GraphRange *p; Axis *other; int swap; } Slice;

static int bounds(const Slice *s,double l,double r,double *minval,double *maxval) {
    double a=s->other->lo,b=s->other->hi;
    return s->swap?graph_range(s->p,a,b,l,r,minval,maxval):
                   graph_range(s->p,l,r,a,b,minval,maxval);
}
enum { SUPPORT,JUMP,CREST,TROUGH };
static double locate(const Slice *s,const Axis *a,int mode,double level,int reverse) {
    double l=reverse?a->hi:a->lo,r=reverse?a->lo:a->hi;
    for(int i=0;i<25;i++) {
        double v=(l+r)*.5,lo,hi;
        int k=bounds(s,reverse?v:l,reverse?l:v,&lo,&hi);
        if(k && (mode==SUPPORT || (mode==JUMP?k>=2:mode==CREST?hi>=level:lo<=level))) r=v;
        else l=v;
    }
    return l;
}
static void focus(const Slice *s,Axis *a) {
    double lo,hi,l,h;
    int state=bounds(s,a->lo,a->hi,&lo,&hi);
    if(!state) return;
    double width=a->hi-a->lo;
    if(state>=2) {
        double x=a->lo,y=a->hi;
        if(!bounds(s,x,x,&l,&h)) x=locate(s,a,SUPPORT,0,0);
        if(!bounds(s,y,y,&l,&h)) y=locate(s,a,SUPPORT,0,1);
        if(x<y && y-x<width*.75) {
            /* Move outer brackets just inside the estimated support.
               The point evaluator still checks every sample. */
            double margin=width*0x1p-24;
            if(y-x>8*margin) {
                if(x>a->lo) x+=margin;
                if(y<a->hi) y-=margin;
            }
            *a=(Axis){.lo=x,.hi=y};
            return;
        }
    }
    if(a->n || !isfinite(lo) || !isfinite(hi)) return;
    if(state>=2) {
        double eps=width*0x1p-23;
        double x=locate(s,a,JUMP,0,0),y=locate(s,a,JUMP,0,1);
        if(x-eps<=a->lo || y+eps>=a->hi || y<x || y-x>.25*width) return;
        if(bounds(s,x-eps,x-eps,&l,&h)!=1 || bounds(s,y+eps,y+eps,&l,&h)!=1) return;
        a->knot[0]=x-eps;
        if(y-x>4*eps) {
            /* Exclude a band only when its interior has a definite
               branch (possibly empty), not a broad uncertain range. */
            if(bounds(s,x+eps,y-eps,&l,&h)>=2) return;
            a->knot[1]=x+eps; a->knot[2]=y-eps; a->knot[3]=y+eps;
            a->n=4; a->breaks=5;
        } else {
            a->knot[1]=y+eps; a->n=2; a->breaks=1;
        }
        return;
    }
    /* Locate an isolated missed peak. Wide or periodic extrema retain
       uniform sampling. Confirm the concentrated feature at its center. */
    double range=hi-lo;
    if(!(range>0 && isfinite(range))) return;
    double small=hi,large=lo;
    for(int i=0;i<=4;i++) {
        double x=parameter(a->lo,a->hi,i,4);
        if(!bounds(s,x,x,&l,&h)) return;
        if(l<small) small=l;
        if(h>large) large=h;
    }
    /* A dyadic mesh can land exclusively on the zeros of a wave.
       A flat quarter-grid and a significant interior excursion request
       extra samples. This heuristic is never a continuity test. */
    if(large-small<range*1e-5) {
        for(int n=8;n<=128;n*=2) {
            double x=parameter(a->lo,a->hi,1,n);
            if(bounds(s,x,x,&l,&h)!=1) break;
            if(l<small-range*.1 || h>large+range*.1) {
                a->lock=n/2;
                break;
            }
        }
    }
    int mode=hi-large>range*.25?CREST:small-lo>range*.25?TROUGH:0;
    if(!mode) return;
    double base=mode==CREST?lo:hi,delta=mode==CREST?range:-range;
    double level=base+delta*.02;
    double x=locate(s,a,mode,level,0),y=locate(s,a,mode,level,1),m=(x+y)*.5;
    if(!(x>a->lo && y<a->hi && x<m && m<y && y-x<width*.18) ||
       !bounds(s,m,m,&l,&h) || (mode==CREST?hi-h:l-lo)>range*.1) return;
    a->knot[0]=x; a->knot[1]=(x+m)*.5; a->knot[2]=m;
    a->knot[3]=(m+y)*.5; a->knot[4]=y; a->n=5;
}
/* A narrow strip can cross the entire parameter rectangle without
   containing a single regular grid point. For sqrt(C-(m(a)*b+h(a))^2)
   use distance from its centre line as the second mesh coordinate.
   Restrict this change of variables to one cut and continuous h.
   Evaluate all original formulae at the physical parameters, keeping
   their original domain checks, even on a projected silhouette. */
static E root_term(const Graph *g,E f) {
    while(op(f)==ADD || op(f)==SUB || op(f)==MUL || op(f)==DIV) {
        E a=left(f),b=right(f);
        if(op(f)!=DIV && !depends(a,g->u) && !depends(a,g->v)) f=b;
        else if(!depends(b,g->u) && !depends(b,g->v)) f=a;
        else break;
    }
    return op(f)==SQRT?left(f):0;
}
/* Follow a single occurrence of b in m(a)*b+h(a). Keep the
   variable factors separate, without subtracting two samples
   that could round to the same offset. */
static double slope(const Graph *g,E t,E b,E *gain) {
    double m=1;
    while(t!=b) {
        CasView view_t=cas_view(t);
        int k=view_t.kind;
        E u=view_t.x,v=view_t.y;
        if(k==NEG) { t=u; m=-m; continue; }
        if(k<ADD || k>DIV) return 0;
        bool first=depends(u,b);
        if(first==depends(v,b)) return 0;
        if(k==MUL || k==DIV) {
            E w=first?v:u;
            if(k==DIV && !first) return 0;
            if(depends(w,g->u) || depends(w,g->v))
                *gain=node(k,*gain?*gain:integer(1),w);
            else {
                double d=graph_value(g,w,0,0);
                if(!isfinite(d) || !d) return 0;
                m=k==DIV?m/d:m*d;
            }
        } else if(!first && k==SUB) m=-m;
        t=first?u:v;
    }
    return isfinite(m)?m:0;
}
static void ribbon(const Graph *g,Chart *c,E arg) {
    E m=left(arg),p=right(arg);
    if(op(arg)!=SUB || depends(m,g->u) || depends(m,g->v)) return;
    double width=graph_value(g,m,0,0);
    /* Also accept a positive multiple of the square. */
    while(op(p)==MUL || op(p)==DIV) {
        E a=left(p),b=right(p);
        if(op(p)==MUL && a==b) break;
        if(op(p)==MUL && !depends(a,g->u) && !depends(a,g->v)) {
            E tmp=a; a=b; b=tmp;
        }
        if(depends(b,g->u) || depends(b,g->v)) return;
        double scale=graph_value(g,b,0,0);
        if(!(scale>0 && isfinite(scale))) return;
        width=op(p)==DIV?width*scale:width/scale;
        p=a;
    }
    if(!((op(p)==POW && isint(right(p),2)) ||
         (op(p)==MUL && left(p)==right(p)))) return;
    E f=left(p);
    if(!(width>0) || !depends(f,g->u) || !depends(f,g->v)) return;
    bool cyl=g->kind==G_CYLINDER;
    for(int swap=0;swap<2;swap++) {
        E b=(cyl^swap)?g->u:g->v;
        E gain=0;
        double d=slope(g,f,b,&gain);
        if(!d) continue;
        double h=sqrt(width)/fabs(d),l,r,peak=1;
        Axis *axis=swap?&c->a:&c->b;
        double extent=axis->hi-axis->lo;
        int saved=scratch_mark();
        if(gain) {
            /* focus() may already have reduced this axis to a small
               bounding box. The section solver uses the original bounds. */
            extent=b==g->u?g->u1-g->u0:g->v1-g->v0;
            GraphRange *p=graph_range_code(g,gain);
            if(!p || graph_range(p,g->u0,g->u1,g->v0,g->v1,&l,&r)!=1) {
                scratch_release(saved);
                continue;
            }
            peak=fmax(fabs(l),fabs(r));
            scratch_release(saved);
        }
        if(!(h>0 && peak>0 && isfinite(peak) && isfinite(1/d) &&
             h/peak<extent/8)) continue;
        GraphRange *code=graph_range_code(g,f);
        if(code && graph_range(code,g->u0,g->u1,g->v0,g->v1,&l,&r)==1) {
            c->offset=f; c->gain=gain; c->direction=-1/d;
            c->swap=swap;
            if(swap) c->a=c->b;
            /* Stay just inside both edges. The original subtraction
               can round an exact endpoint to a negative radicand. */
            if(!gain) h*=1-0x1p-20;
            c->b=(Axis){.lo=-h,.hi=h};
        }
        scratch_release(saved);
        return;
    }
}
static void chart(const Graph *g,Chart *c) {
    int cut=-1;
    *c=(Chart){.a={.lo=g->u0,.hi=g->u1},.b={.lo=g->v0,.hi=g->v1}};
    for(int i=0;i<3;i++) {
        E f=g->f[i];
        if(!f || op(f)<ADD) continue;
        int saved=scratch_mark();
        GraphRange *p=graph_range_code(g,f);
        if(p) {
            double l,h;
            int state=graph_range(p,c->a.lo,c->a.hi,c->b.lo,c->b.hi,&l,&h);
            if(state!=1) cut=cut==-1?i:-2;
            if(state==3 || (state==2 && (!isfinite(l) || !isfinite(h) ||
                (g->v && root_term(g,f) && depends(f,g->u) && depends(f,g->v)))))
                c->check|=1<<i;
            focus(&(Slice){p,&c->b,0},&c->a);
            if(g->v) focus(&(Slice){p,&c->a,1},&c->b);
        } else cut=-2;
        scratch_release(saved);
    }
    if(g->kind==G_CURVE) c->a.jitter=CURVE_SEED;
    if(g->kind==G_CYLINDER) { Axis a=c->a; c->a=c->b; c->b=a; }
    if(g->v && cut>=0) ribbon(g,c,root_term(g,g->f[cut]));
}
static void arrange(Axis *a,int n) {
    if(!a->n) return;
    double middle=(a->knot[0]+a->knot[a->n-1])*.5;
    int i=(int)(n*((middle-a->lo)/(a->hi-a->lo))+.5)-a->n/2;
    a->at=max(1,min(i,n-a->n));
}
static double knot(const Axis *a,int i,int n) {
    if(!a->n) {
        if(a->jitter==HALF_STEP && i && i<n)
            return parameter(a->lo,a->hi,2*i-1,2*n-2);
        double x=parameter(a->lo,a->hi,i,n);
        /* Keep the cardinal angles of a closed surface in the fit.
           Sample opposing extrema between them before refining. */
        if(a->jitter==FIT_WAVE && i%(n/4)) {
            double delta=(a->hi-a->lo)/(2*a->lock);
            x+=(i&2)?-delta:delta;
        }
        /* Dither only interior curve seeds to avoid phase locking.
           Keep the shifted even-count retry exactly centered. */
        if(a->jitter==CURVE_SEED && (n&1) && i && i<n) {
            int m=(int)((i*(i+1)*UINT32_C(2654435761))>>23)-256;
            x+=(a->hi-a->lo)*m/(n*512);
        }
        return x;
    }
    int j=i-a->at;
    if(j<0) return parameter(a->lo,a->knot[0],i,a->at);
    if(j<a->n) return a->knot[j];
    return parameter(a->knot[a->n-1],a->hi,j-a->n+1,n-a->at-a->n+1);
}
static bool jump(const Axis *a,int i) {
    int j=i-a->at;
    return j>=0 && j<a->n && (a->breaks&(1<<j));
}
/* A short projected edge can still cross a jump. Two disjoint image
   intervals certify a gap even if the step is only a couple of pixels
   tall. Do not put either a wire or a depth triangle across it. */
static bool disconnect(GraphRange *p,bool cyl,double u,double r,double v,double t) {
    double lo,hi;
    if(cyl) { double a=u,b=r; u=v; r=t; v=a; t=b; }
    int k=graph_range(p,u,r,v,t,&lo,&hi);
    if(k!=2) return k==3;
    /* A square root can have a gap in its input without any gap in
       its output. Cut a chord if a tested interior point is outside
       the real domain. Interval overestimation alone is insufficient. */
    for(int j=1;j<8;j++) {
        double x=parameter(u,r,j,8),y=parameter(v,t,j,8);
        if(!graph_range(p,x,x,y,y,&lo,&hi)) return true;
    }
    return false;
}
/* Each free parameter must have a nonempty clipped section. The
   affine residual at the two fixed boundaries brackets the entire
   section. Require a witness for both bounds throughout an edge.
   A zero coefficient can leave a gap even between two valid rows. */
static void strip_cuts(const Graph *g,Chart *c,int nu,int nv) {
    bool first=(g->kind==G_CYLINDER)^c->swap;
    double lo=first?g->u0:g->v0,hi=first?g->u1:g->v1;
    double h=c->b.hi/fabs(c->direction);
    int saved=scratch_mark();
    GraphRange *p=graph_range_code(g,c->offset);
    c->resolution=nu;
    arrange(&c->a,nu);
    for(int i=0;i<nu;i++) {
        double a=knot(&c->a,i,nu),b=knot(&c->a,i+1,nu);
        int sides=0;
        bool broad=true,steep=false;
        for(int k=0;p && k<3;k++) {
            if(k==2 && (sides==3 || !(lo<0 && hi>0))) break;
            double t=!k?lo:k==1?hi:0,l,r;
            if((first?graph_range(p,t,t,a,b,&l,&r):graph_range(p,a,b,t,t,&l,&r))==1) {
                if(k<2) {
                    broad&=l<=h && r>=-h;
                    steep|=r-l>8*h;
                }
                if(r<=h) sides|=1;
                if(l>=-h) sides|=2;
            }
        }
        /* Near a zero slope a full-width section can contract to
           a hairline in one step. Keep its transverse wire, but
           suppress the long triangles spanning the two widths. */
        if(sides!=3 || (broad && steep))
            for(int j=0;j<=nv;j++) c->row[j]|=UINT32_C(1)<<i;
    }
    scratch_release(saved);
}
static void trace(const Graph *g,Chart *c,int nu,int nv) {
    if(c->gain) strip_cuts(g,c,nu,nv);
    if(!nv || !c->check || c->offset) return;
    bool cyl=g->kind==G_CYLINDER;
    c->resolution=nu;
    arrange(&c->a,nu); arrange(&c->b,nv);
    for(int k=0;k<3;k++) if(c->check&(1<<k)) {
        int saved=scratch_mark();
        GraphRange *p=graph_range_code(g,g->f[k]);
        if(p) {
            bool u=depends(g->f[k],cyl?g->v:g->u);
            bool v=depends(g->f[k],cyl?g->u:g->v);
            for(int i=0;i<=nu;i++) {
                double a=knot(&c->a,i,nu);
                double b=i<nu?knot(&c->a,i+1,nu):a;
                for(int j=0;j<=nv;j++) {
                    double l=knot(&c->b,j,nv);
                    if(u && i<nu && (v || !j) && disconnect(p,cyl,a,b,l,l)) {
                        for(int h=j;h<=(v?j:nv);h++) c->row[h]|=UINT32_C(1)<<i;
                    }
                    if(v && j<nv && (u || !i) &&
                       disconnect(p,cyl,a,a,l,knot(&c->b,j+1,nv))) {
                        for(int h=i;h<=(u?i:nu);h++) c->col[h]|=1u<<j;
                    }
                }
            }
        }
        scratch_release(saved);
    }
}

/* Use angular rows for both polar families. The cylindrical input arguments
   are (radius,azimuth), the spherical ones are (azimuth,polar angle). */
static void position(const Graph *g,const Chart *c,double a,double b,double sa,double ca,
                     const double *ring,double *q) {
    double local[2];
    if(c->offset) {
        bool cyl=(g->kind==G_CYLINDER)^c->swap;
        double x=cyl?0:a,y=cyl?a:0;
        double lo=cyl?g->u0:g->v0,hi=cyl?g->u1:g->v1;
        double mid=c->direction*graph_value(g,c->offset,x,y);
        if(c->gain) {
            double m=graph_value(g,c->gain,x,y),h=c->b.hi;
            if(!isfinite(m) || !isfinite(mid)) goto hole;
            if(m<0) { m=-m; mid=-mid; }
            /* Intersect [mid-h,mid+h] with m*[lo,hi] before dividing.
               If m is zero the section is either empty or the entire
               original interval. No arbitrary near-zero threshold. */
            if(mid-h>m*hi || mid+h<m*lo) goto hole;
            if(mid-h>m*lo) lo=(mid-h)/m;
            if(mid+h<m*hi) hi=(mid+h)/m;
            double u=.5+.5*(b/h)*(1-0x1p-20);
            b=lo+u*(hi-lo);
        } else b+=mid;
        if(!(b>=lo && b<=hi)) {
hole:
            q[0]=q[1]=q[2]=NAN; return;
        }
        if(c->swap) {
            double t=a; a=b; b=t;
            if(g->kind==G_SPHERE || g->kind==G_CYLINDER) { sa=sin(a); ca=cos(a); }
        }
        if(g->kind==G_SPHERE) {
            local[0]=sin(b); local[1]=cos(b);
            ring=local;
        }
    }
    if(g->kind==G_SPHERE) {
        double r=graph_value(g,g->f[0],a,b);
        q[0]=r*ring[0]*ca; q[1]=r*ring[0]*sa; q[2]=r*ring[1];
    } else if(g->kind==G_CYLINDER) {
        q[0]=b*ca; q[1]=b*sa; q[2]=graph_value(g,g->f[0],b,a);
    } else {
        for(int k=0;k<3;k++) q[k]=graph_value(g,g->f[k],a,b);
    }
}

static void sample_grid(const Graph *g,Chart *c,World *grid,int nu,int nv) {
    arrange(&c->a,nu); arrange(&c->b,nv);
    double ring[2*RINGS+1][2];
    if(g->kind==G_SPHERE) for(int j=0;j<=nv;j++) {
        double phi=knot(&c->b,j,nv);
        ring[j][0]=sin(phi);
        ring[j][1]=cos(phi);
    }
    bool cyl=g->kind==G_CYLINDER;
    /* On a rectangular chart a coordinate independent of u repeats
       down a column, one independent of v repeats across a row. */
    bool rect=g->kind==G_SURFACE && !c->offset;
    int use[3];
    if(rect) for(int k=0;k<3;k++)
        use[k]=!depends(g->f[k],g->u)?2:!depends(g->f[k],g->v);

    for(int i=0;i<=nu;i++) {
        tick();
        double a=knot(&c->a,i,nu);
        double sa=0,ca=0;
        if(cyl || g->kind==G_SPHERE) { sa=sin(a); ca=cos(a); }
        for(int j=0;j<=nv;j++) {
            double b=knot(&c->b,j,nv);
            double *q=grid[i*(nv+1)+j].xyz;
            if(!rect) position(g,c,a,b,sa,ca,ring[j],q);
            else for(int k=0;k<3;k++) {
                if(i && use[k]==2) q[k]=grid[j].xyz[k];
                else if(j && use[k]==1) q[k]=grid[i*(nv+1)].xyz[k];
                else q[k]=graph_value(g,g->f[k],a,b);
            }
        }
    }
}

static int coordinate(double n) {
    if(n>4096) return 4096;
    if(n< -4096) return -4096;
    return (int)(n+(n<0?-.5:.5));
}

/* The two samples nearest a pole can collapse the whole visible curve
   to one pixel column. Estimate the central spread at uniform intervals.
   Only trim axes with outliers on BOTH sides of the main body. Only the
   camera fit is trimmed, so zooming out can still reveal distant points. */
static void trim_bounds(const World *grid,int count,double *lo,double *hi,int first) {
    enum { N=16 };
    for(int k=first;k<3;k++) {
        double sorted[N+1];
        int n=0;
        for(int i=0;i<=N;i++) {
            const double *q=grid[i*(count-1)/N].xyz;
            if(isnan(q[0])) continue;
            int j=n++;
            while(j && sorted[j-1]>q[k]) { sorted[j]=sorted[j-1]; j--; }
            sorted[j]=q[k];
        }
        if(n<8) continue;
        double a=sorted[n/4], b=sorted[3*n/4];
        double d=1.5*(b-a);
        if(d>0 && lo[k]<a-d && hi[k]>b+d) {
            int outside=0;
            for(int i=0;i<count;i++) {
                double x=grid[i].xyz[k];
                if(x<a-d || x>b+d) outside++;
            }
            if(5*outside<count) { lo[k]=a-d; hi[k]=b+d; }
        }
    }
}

/* Fit once. Further midpoint tests must use exactly the same camera even if
   their positions lie far beyond the original bounding sphere. */
static void fit(Camera *c,World *grid,int count) {
    double lo[3]={0},hi[3]={0};
    bool any=false;
    for(int i=0;i<count;i++) {
        double *q=grid[i].xyz;
        if(!isfinite(q[0]) || !isfinite(q[1]) || !isfinite(q[2])) {
            q[0]=NAN;
            continue;
        }
        for(int k=0;k<3;k++) {
            if(!any || q[k]<lo[k]) lo[k]=q[k];
            if(!any || q[k]>hi[k]) hi[k]=q[k];
        }
        any=true;
    }
    if(!any) fail("No real points");
    /* A rare extremum on an oscillating grid is intentional. In
       cylindrical coordinates only the height can have a pole. */
    if(c->chart->a.jitter!=FIT_WAVE && c->chart->b.jitter!=FIT_WAVE)
        trim_bounds(grid,count,lo,hi,c->g->kind==G_CYLINDER?2:0);
    double extent=0;
    for(int k=0;k<3;k++) {
        c->center[k]=lo[k]*.5+hi[k]*.5;
        double radius=hi[k]*.5-lo[k]*.5;
        if(radius>extent) extent=radius;
    }
    /* Rescale extreme ranges before squaring to avoid overflow/underflow. */
    double norm=1;
    if(extent>1e150 || (extent>0 && extent<1e-150)) norm=extent;
    double radius2=0;
    for(int i=0;i<count;i++) {
        double *q=grid[i].xyz;
        if(isnan(q[0])) continue;
        double r2=0;
        for(int k=0;k<3;k++) {
            double v=q[k]<lo[k]?lo[k]:q[k]>hi[k]?hi[k]:q[k];
            double u=(v-c->center[k])/norm;
            r2+=u*u;
        }
        if(r2>radius2) radius2=r2;
    }
    c->norm=norm; c->inv=radius2>0?1/sqrt(radius2):1;
    c->sy=sin(c->g->yaw); c->cy=cos(c->g->yaw);
    c->sp=sin(c->g->pitch); c->cp=cos(c->g->pitch);
}

static Point project(const Camera *c,const double *q) {
    const Graph *g=c->g;
    double a=(q[0]-c->center[0])/c->norm*c->inv;
    double b=(q[1]-c->center[1])/c->norm*c->inv;
    double z=(q[2]-c->center[2])/c->norm*c->inv;
    double x=c->cy*a-c->sy*b, d=c->sy*a+c->cy*b;
    if(!isfinite(x) || !isfinite(d) || !isfinite(z)) return (Point){HOLE,0,0};
    return (Point){
        coordinate(GW/2 + g->scale*(x-g->cx)),
        coordinate(GH/2 - g->scale*(c->sp*d+c->cp*z-g->cy)),
        min(255,max(1,coordinate(128+126*(c->sp*z-c->cp*d))))};
}

static Point probe(const Camera *c,double a,double b) {
    const Graph *g=c->g;
    double ring[2],q[3],sa=0,ca=0;
    if(g->kind==G_SPHERE || g->kind==G_CYLINDER) { sa=sin(a); ca=cos(a); }
    if(g->kind==G_SPHERE) { ring[0]=sin(b); ring[1]=cos(b); }
    position(g,c->chart,a,b,sa,ca,ring,q);
    return project(c,q);
}

static void mark_point(Point p) {
    if((unsigned)p.x<GW && (unsigned)p.y<GH) graph_pixel(p.x,p.y,p.z);
}

static int region(Point p) {
    return (p.x<0?1:p.x>=GW?2:0)|(p.y<0?4:p.y>=GH?8:0);
}

/* Depth-first bisection, without a stack of recursive evaluator frames.
   Only join a chord if its midpoint is within a pixel of the interpolant.
   The final samples at an unresolved jump are drawn separately. */
static void curve(const Camera *c,const Vertex *grid,int n) {
    const Graph *g=c->g;
    typedef struct { double t; Point p; uint8_t depth; } End;
    enum { LIMIT=10 };
    const Axis *axis=&c->chart->a;
    End stack[LIMIT+1],a={axis->lo,grid[0].p,0};
    int limit=g->detail?LIMIT:7;
    for(int i=1;i<=n;i++) {
        int top=0;
        stack[0]=(End){knot(axis,i,n),grid[i].p,0};
        if(jump(axis,i-1)) {
            mark_point(a.p); a=stack[0]; mark_point(a.p);
            continue;
        }
        while(top>=0) {
            End b=stack[top];
            double t=(a.t+b.t)*.5;
            Point p=a.p,q=b.p,m=probe(c,t,0);
            bool valid=p.x!=HOLE && q.x!=HOLE && m.x!=HOLE;
            if((valid && (region(p)&region(q)&region(m))) ||
               (p.x==HOLE && q.x==HOLE && m.x==HOLE)) {
                /* Entire sampled span is outside the visible domain. */
            } else if(valid && magnitude(p.x+q.x-2*m.x)<=1 &&
                       magnitude(p.y+q.y-2*m.y)<=1) {
                graph_stroke(p.x,p.y,q.x,q.y,p.z,q.z);
            } else if(b.depth<limit && t>a.t && t<b.t) {
                stack[top].depth=b.depth+1;
                stack[++top]=(End){t,m,b.depth+1};
                continue;
            } else {
                mark_point(p); mark_point(m); mark_point(q);
            }
            top--;
            a=b;
        }
    }
}

/* Express depth in the same approximate units as a screen pixel. */
static int distance3(int x,int y,int z,int scale) {
    return max(max(magnitude(x),magnitude(y)),magnitude(z)*scale/126);
}

static int span(Point a,Point b,int scale) {
    if(a.x==HOLE || b.x==HOLE) return 0;
    return distance3(a.x-b.x,a.y-b.y,a.z-b.z,scale);
}

/* Test long or isolated edges once before the depth pass. Follow the
   steeper half through a few bisections. A jump which does not shrink
   cannot support either a visible wire or an occluding triangle. */
static bool split_edge(const Camera *c,const Vertex *p,int stride,int i,int n,
                       int scale,double s,double end,double fixed) {
    Point a=p->p,b=p[stride].p;
    int d=span(a,b,scale);
    if(d<=3) return false;
    if(d*n<=10*scale &&
       ((i && d<=2*span(p[-stride].p,a,scale)+1) ||
        (i+1<n && d<=2*span(b,p[2*stride].p,scale)+1))) return false;
    for(int k=0;k<5;k++) {
        double t=(s+end)*.5;
        Point m=stride==1?probe(c,fixed,t):probe(c,t,fixed);
        if(m.x==HOLE) return true;
        int error=distance3(a.x+b.x-2*m.x,a.y+b.y-2*m.y,a.z+b.z-2*m.z,scale);
        if(error<=max(2,d/4)) return false;
        int l=span(a,m,scale),r=span(m,b,scale);
        if(l>=r) { b=m; end=t; d=l; }
        else { a=m; s=t; d=r; }
        if(d<=2) return false;
    }
    return true;
}

static void cuts(const Camera *c,Vertex *grid,int nu,int nv) {
    const Graph *g=c->g;
    int scale=coordinate(g->scale);
    const Axis *a=&c->chart->a,*b=&c->chart->b;
    /* The depth strip is still uninitialized. Its aligned storage also
       holds all column parameters while we inspect the mesh edges. */
    _Static_assert(66*sizeof(double)<=DEPTH,"Column knots");
    double *knots=(double *)(grid+(nu+1)*(nv+1));
    for(int j=0;j<=nv;j++) knots[j]=knot(b,j,nv);
    for(int i=0;i<=nu;i++) {
        double u=knot(a,i,nu);
        double next=i<nu?knot(a,i+1,nu):u;
        for(int j=0;j<=nv;j++) {
            Vertex *p=grid+i*(nv+1)+j;
            double v=knots[j];
            if(c->chart->resolution==nu) {
                if(i<nu && ((c->chart->row[j]>>i)&1)) p->cut|=CUT_U;
                if(j<nv && ((c->chart->col[i]>>j)&1)) p->cut|=CUT_V;
            }
            if(i<nu && !(p->cut&CUT_U) && (jump(a,i) || split_edge(c,p,nv+1,i,nu,scale,u,next,v))) p->cut|=CUT_U;
            if(j<nv && !(p->cut&CUT_V) && (jump(b,j) || split_edge(c,p,1,j,nv,scale,v,knots[j+1],u)))
                p->cut|=CUT_V;
        }
    }
}

static int blend(int a,int b,int i,int n) {
    if(!n) return max(a,b);
    if(!i || a==b) return a;
    if(i==n) return b;
    int d=(b-a)*i;
    return a+(d+(d<0?-n/2:n/2))/n;
}

/* The projected vertices use less room than their world coordinates.
   Fill their unused tail with as many depth rows as fit, retaining one
   more row for outline continuity between strips.
   Rasterize triangles first, then depth-test the original grid edges only. */
static void triangle(uint8_t *depth,int top,int rows,Point a,Point b,Point c) {
    if(a.x==HOLE || b.x==HOLE || c.x==HOLE) return;
    if((a.y<top && b.y<top && c.y<top) ||
       (a.y>=top+rows && b.y>=top+rows && c.y>=top+rows)) return;
    if(a.y>b.y) { Point t=a; a=b; b=t; }
    if(b.y>c.y) { Point t=b; b=c; c=t; }
    if(a.y>b.y) { Point t=a; a=b; b=t; }
    if(a.y==c.y) return;
    int end=min(top+rows-1,c.y);
    for(int y=max(top,a.y);y<=end;y++) {
        Point u=y<b.y || b.y==c.y?a:b;
        Point v=y<b.y || b.y==c.y?b:c;
        int x0=blend(a.x,c.x,y-a.y,c.y-a.y), z0=blend(a.z,c.z,y-a.y,c.y-a.y);
        int x1=blend(u.x,v.x,y-u.y,v.y-u.y), z1=blend(u.z,v.z,y-u.y,v.y-u.y);
        if(x0>x1) {
            int tmp=x1; x1=x0; x0=tmp;
            tmp=z1; z1=z0; z0=tmp;
        }
        uint8_t *line=depth+GW*(y-top);
        for(int x=max(x0,0);x<=min(x1,GW-1);x++) {
            int z=blend(z0,z1,x-x0,x1-x0);
            if(z>line[x]) line[x]=z;
        }
    }
}

static void wire(const uint8_t *depth,int top,int rows,Point a,Point b) {
    if(a.x==HOLE || b.x==HOLE || min(a.y,b.y)>=top+rows || max(a.y,b.y)<top) return;
    int dx=b.x-a.x,dy=b.y-a.y;
    bool steep=(dy<0?-dy:dy)>(dx<0?-dx:dx);
    if(steep?dy<0:dx<0) { Point t=a; a=b; b=t; }
    int start=steep?a.y:a.x, n=(steep?b.y:b.x)-start;
    int end=min(n,(steep?top+rows:GW)-1-start);
    for(int i=max(0,(steep?top:0)-start);i<=end;i++) {
        int x=steep?blend(a.x,b.x,i,n):start+i;
        int y=steep?start+i:blend(a.y,b.y,i,n);
        if((unsigned)x>=GW || (unsigned)(y-top)>=(unsigned)rows || y>=GH) continue;
        /* One pixel of depth bias at the default radius avoids mesh edges
           being hidden by rounding in their own two adjacent triangles. */
        int z=blend(a.z,b.z,i,n);
        if(z+6>=depth[(y-top)*GW+x]) graph_pixel(x,y,z);
    }
}

/* Resolve the silhouette even between two sampled grid edges. */
static void outline(uint8_t *depth,int top,int rows) {
    uint8_t *previous=depth+GW*rows;
    for(int y=top;y<min(top+rows,GH);y++) {
        const uint8_t *row=depth+(y-top)*GW;
        for(int x=0;x<GW;x++) {
            if(row[x] && ((x && !row[x-1]) || (x<GW-1 && !row[x+1]) ||
                          (y && !previous[x]))) graph_pixel(x,y,row[x]);
            if(y && previous[x] && !row[x]) graph_pixel(x,y-1,previous[x]);
            previous[x]=row[x];
        }
    }
}

static void mesh(const Camera *c,Vertex *grid,int nu,int nv,int count) {
    const Graph *g=c->g;
    int stride=nv+1;
    /* Twice as many triangles per axis in detail mode. Keep the original
       number of visible wires until there is enough room after zooming. */
    int step=g->scale>45?1:max(1,nv/RINGS);
    int rings=g->kind==G_CYLINDER && g->scale<=32?2*step:step;
    cuts(c,grid,nu,nv);
    uint8_t *depth=(uint8_t *)(grid+(nu+1)*stride);
    int rows=min(GH,(count*sizeof(World)-(nu+1)*stride*sizeof(Vertex))/GW-1);
    memset(depth+GW*rows,0,GW);
    for(int top=0;top<GH;top+=rows) {
        tick();
        memset(depth,0,GW*rows);
        for(int i=0;i<nu;i++) for(int j=0;j<nv;j++) {
            Vertex *p=grid+i*stride+j;
            if(!p->cut) triangle(depth,top,rows,p->p,p[1].p,p[stride].p);
            if(!(p[1].cut&CUT_U) && !(p[stride].cut&CUT_V))
                triangle(depth,top,rows,p[stride+1].p,p[stride].p,p[1].p);
        }
        outline(depth,top,rows);
        for(int i=0;i<=nu;i++) for(int j=0;j<=nv;j++) {
            Vertex *p=grid+i*stride+j;
            /* A valid isolated sample has no wire to put it on screen.
               Apply the same depth test as a zero-length wire. */
            if(p->p.x!=HOLE && (unsigned)(p->p.y-top)<(unsigned)rows &&
               (!i || (p[-stride].cut&CUT_U) || p[-stride].p.x==HOLE) &&
               (!j || (p[-1].cut&CUT_V) || p[-1].p.x==HOLE) &&
               (i==nu || (p->cut&CUT_U) || p[stride].p.x==HOLE) &&
               (j==nv || (p->cut&CUT_V) || p[1].p.x==HOLE))
                wire(depth,top,rows,p->p,p->p);
            if(j<nv && i%step==0 && !(p->cut&CUT_V))
                wire(depth,top,rows,p->p,p[1].p);
            if(i<nu && j%rings==0 && !(p->cut&CUT_U))
                wire(depth,top,rows,p->p,p[stride].p);
        }
    }
}

static bool defined(const World *sample) {
    const double *q=sample->xyz;
    return isfinite(q[0]) && isfinite(q[1]) && isfinite(q[2]);
}

void graph_surface(const Graph *g) {
    int saved=scratch_mark();
    Chart map; chart(g,&map);
    bool path=g->kind==G_CURVE;
    int nu=path?157:32, nv=path?0:2*RINGS;
    size_t bytes=(nu+1)*(nv+1)*sizeof(World);
    World *grid=NULL;
    /* Keep interval registers and the world grid out of each other's
       workspace. Recompute cut masks at the actual fallback density. */
    if(g->detail && scratch_available()>=bytes) {
        trace(g,&map,nu,nv);
        grid=scratch_try(bytes);
    }
    if(!grid) {
        nu=path?61:16;
        nv=path?0:RINGS;
        if(map.resolution) {
            memset(map.row,0,sizeof map.row);
            memset(map.col,0,sizeof map.col);
        }
        trace(g,&map,nu,nv);
        grid=scratch((nu+1)*(nv+1)*sizeof *grid);
    }
    Axis *dense=NULL;
    if(!path && !map.offset && !map.check && !map.a.n && !map.b.n) {
        if(map.a.lock>=nu && map.a.lock<=4*nu) dense=&map.a;
        else if(map.b.lock>=nv && map.b.lock<=4*nv) dense=&map.b;
        if(dense) dense->jitter=FIT_WAVE;
    }
    sample_grid(g,&map,grid,nu,nv);
    if(path) {
        /* If every seed missed the real domain, retry with a shifted grid.
           One or two adjacent valid seeds give a poor camera fit. Resample
           just their neighborhood, e.g. for sqrt(.0001-t^2) on [-1,1]. */
        int first=0,last=nu;
        while(first<=nu && !defined(grid+first)) first++;
        if(first>nu) {
            sample_grid(g,&map,grid,--nu,0);
            first=0; last=nu;
            while(first<=nu && !defined(grid+first)) first++;
        }
        while(last>=first && !defined(grid+last)) last--;
        if(first<=last && last-first<=1) {
            World point=grid[first];
            double l=knot(&map.a,max(first-1,0),nu);
            double h=knot(&map.a,min(last+1,nu),nu);
            double t=knot(&map.a,first,nu);
            map.a=(Axis){.lo=l,.hi=h};
            int at=first==0?0:first==nu?nu:nu/2;
            if(first==last && first>0 && first<nu && h>l) {
                /* Preserve the known sample at its true parameter even
                   when the original neighbors were not equidistant. */
                map.a.n=1; map.a.knot[0]=t;
                arrange(&map.a,nu);
                at=map.a.at;
            }
            sample_grid(g,&map,grid,nu,0);
            if(first==last) grid[at]=point;
        }
    }
    int count=(nu+1)*(nv+1);
    Camera camera={.g=g,.chart=&map};
    fit(&camera,grid,count);
    if(g->fit) {
        memcpy(g->fit,camera.center,sizeof camera.center);
        g->fit[3]=camera.norm;
        g->fit[4]=camera.inv;
    }
    /* Compact forward in the same allocation. Reuse the tail as a depth
       strip after the last world coordinate has been consumed. */
    Vertex *vertices=(Vertex *)grid;
    if(dense) {
        /* Up to four times the resolution in one direction by
           halving the other. Retain both endpoints of a closed mesh.
           Even 66 by 5 vertices leave room for the depth strip. */
        _Static_assert(66*5*sizeof(Vertex)+DEPTH<=17*9*sizeof(World),"Dense grid");
        int *n=dense==&map.a?&nu:&nv;
        if(dense->lock>2*(*n)) {
            if(n==&nu) nv/=2; else nu/=2;
            *n*=2;
        }
        bool half=dense->lock==2*(*n);
        *n=2*(*n)+half;
        dense->jitter=half?HALF_STEP:REGULAR;
        for(int i=0;i<=nu;i++) {
            tick();
            double a=knot(&map.a,i,nu);
            for(int j=0;j<=nv;j++)
                vertices[i*(nv+1)+j]=(Vertex){probe(&camera,a,knot(&map.b,j,nv)),0};
        }
    } else for(int i=0;i<count;i++) {
        Vertex v={project(&camera,grid[i].xyz),0};
        memcpy(vertices+i,&v,sizeof v);
    }
    if(path) curve(&camera,vertices,nu);
    else mesh(&camera,vertices,nu,nv,count);
    scratch_release(saved);
}

/* Invert the same orthographic map used for the raster. At an overlap
   retain the foremost depth. The returned point is pixel-quantized. */
bool graph_xyz(const View *v,int px,int py,double xyz[3]) {
    if(!v || !v->depth || !xyz || (unsigned)px>=GW || (unsigned)py>=GH)
        return false;
    int z=v->depth[py*GW+px];
    if(!z || !(v->scale>0) || !(v->fit[4]>0)) return false;
    double x=(px-GW/2)/v->scale+v->cx, y=(GH/2-py)/v->scale+v->cy;
    double depth=(z-128)/126.;
    double a=cos(v->yaw),b=sin(v->yaw),p=cos(v->pitch),q=sin(v->pitch);
    double d=q*y-p*depth;
    xyz[0]=v->fit[0]+(a*x+b*d)/v->fit[4]*v->fit[3];
    xyz[1]=v->fit[1]+(a*d-b*x)/v->fit[4]*v->fit[3];
    xyz[2]=v->fit[2]+(p*y+q*depth)/v->fit[4]*v->fit[3];
    return isfinite(xyz[0]) && isfinite(xyz[1]) && isfinite(xyz[2]);
}
