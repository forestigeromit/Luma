#include "trace65.h"

static bool inside(int x,int y) {
    return (unsigned)x<GW && (unsigned)y<GH;
}
int trace_next(const uint8_t *bits,int p,int dx,int dy) {
    int x=p%GW,y=p/GW,best=-1,distance=GW*GW+GH*GH,forward=-1;
    if(inside(x+dx,y+dy) && trace_has(bits,p+dx+GW*dy)) return p+dx+GW*dy;
    /* A diagonal is nearer than any pixel two columns or rows away. */
    for(int i=-1;i<=1;i+=2) {
        int a=x+dx+i*dy,b=y+dy+i*dx;
        if(inside(a,b) && trace_has(bits,b*GW+a)) return b*GW+a;
    }
    for(int j=0;j<GRAPH_BYTES;j++) if(bits[j])
        for(int i=j*8;i<j*8+8;i++) if(trace_has(bits,i)) {
            int u=i%GW-x,w=i/GW-y,f=u*dx+w*dy;
            if((dx||dy) && f<=0) continue;
            int d=u*u+w*w;
            if(d<distance || (d==distance && f>forward)) {
                best=i; distance=d; forward=f;
            }
        }
    return best;
}

static void world(const View *v,double x,double y,double *xy) {
    xy[0]=(x-GW/2)/v->scale+v->cx;
    xy[1]=(GH/2-y)/v->scale+v->cy;
}
void trace_xy(const View *v,const Crossings *hits,int p,double xy[2]) {
    world(v,p%GW,p/GW,xy);
    if(hits) for(int i=0;i<hits->n;i++) if(hits->point[i].p==p) {
        xy[0]=hits->point[i].x; xy[1]=hits->point[i].y;
        break;
    }
}

/* A raster overlap is only a seed. Solve the original equations in
   screen coordinates (two scalar fields), in one parameter (curve
   against a field), or two parameters (curve against curve). Require
   a small residual, a converged step and a point on both visible
   strokes. Do not turn a common interval into a row of crossings. */
enum { SEEDS=256 };
typedef struct { int16_t x,y; } Seed;
typedef struct {
    const char *s;
    const View *v;
    const uint8_t *a,*b;
    int i,j,curves;
    Crossings *out;
    Graph g[2];
    Seed *seed[2];
    bool closed[2];
} Find;
static bool curve(const Graph *g) { return g->kind==G_POLAR || g->kind==G_PARAM; }
static void sample(const Graph *g,double z,double *p) {
    double t=g->u0+(g->u1-g->u0)*(z/SEEDS);
    if(z==SEEDS) t=g->u1;
    double a=graph_value(g,g->f[0],t,0);
    if(g->kind==G_POLAR) { p[0]=a*cos(t); p[1]=a*sin(t); }
    else { p[0]=a; p[1]=graph_value(g,g->f[1],t,0); }
}
static double field(const Graph *g,const double *p) {
    E f=g->f[0];
    if(g->kind==G_CART) return graph_value(g,f,p[0],0)-p[1];
    double a=p[0],b=p[1];
    if(g->kind==G_IPOLAR) {
        const double tau=6.283185307179586;
        double phase=atan2(b,a);
        a=sqrt(a*a+b*b);
        b=phase+tau*ceil((g->v0-phase)/tau);
        if(b>g->v1) return NAN;
    }
    if(op(f)>=EQ && op(f)<=NE)
        return graph_value(g,left(f),a,b)-graph_value(g,right(f),a,b);
    return graph_value(g,f,a,b);
}
static bool residual(const Find *f,double u,double w,double *r,double *xy) {
    if(f->curves) sample(f->g,u,xy);
    else world(f->v,u,w,xy);
    if(!isfinite(xy[0]) || !isfinite(xy[1])) return false;
    if(f->curves==2) {
        sample(f->g+1,w,r);
        r[0]-=xy[0]; r[1]-=xy[1];
    } else {
        r[0]=field(f->g+1,xy);
        r[1]=f->curves?0:field(f->g,xy);
    }
    return isfinite(r[0]) && isfinite(r[1]);
}
static int seed(const Seed *s,int x,int y) {
    int best=-1,r=100000000;
    for(int i=0;i<=SEEDS;i++) if(s[i].x!=32767) {
        int u=s[i].x-x,w=s[i].y-y,d=u*u+w*w;
        if(d<r) { best=i; r=d; }
    }
    return best;
}
/* Independent formulae can describe the same arc. Follow a short
   displacement tangent to one residual and correct only its normal
   component. A second residual that also stays zero on both sides
   indicates an overlap, unlike an isolated tangency. */
static bool overlap(const Find *f,double u,double w,const double *a,const double *b) {
    int j=fabs(a[1])+fabs(b[1])>fabs(a[0])+fabs(b[0]);
    double m=fabs(a[j])+fabs(b[j]);
    int checked=0;
    for(int sign=-1;sign<=1;sign+=2) {
        double t[2],r[2],s[2],d=.25*sign;
        if(f->curves==1) {
            if(u+d<0 || u+d>SEEDS) continue;
            if(!residual(f,u+d,0,r,t)) return false;
            t[0]+=.25/f->v->scale;
            double y=field(f->g+1,t);
            t[1]+=.25/f->v->scale;
            double z=field(f->g+1,t);
            if(!isfinite(y) || !isfinite(z) || fabs(r[0])>1e-9*(fabs(y)+fabs(z))) return false;
        } else {
            if(!m) return false;
            double x=u-d*b[j]/m,y=w+d*a[j]/m;
            int k=0;
            for(;k<8;k++) {
                if(!residual(f,x,y,r,t) ||
                   !residual(f,x+.001*a[j]/m,y+.001*b[j]/m,s,t)) return false;
                double slope=s[j]-r[j];
                if(!slope) return false;
                double z=.001*r[j]/slope;
                if(fabs(z)<1e-10) break;
                if(!isfinite(z) || fabs(z)>.25) return false;
                x-=z*a[j]/m; y-=z*b[j]/m;
            }
            if(k==8 || (f->curves && ((!f->closed[0] && (x<0 || x>SEEDS)) ||
                                     (!f->closed[1] && (y<0 || y>SEEDS))))) continue;
            if(!residual(f,x+.25*a[j]/m,y+.25*b[j]/m,s,t) ||
               fabs(r[!j])>1e-8*fabs(s[!j])) return false;
        }
        checked++;
    }
    return checked!=0;
}
static bool refine(const Find *f,int x,int y,double *xy) {
    double u=x,w=y;
    if(f->curves && (u=seed(f->seed[0],x,y))<0) return false;
    if(f->curves==2 && (w=seed(f->seed[1],x,y))<0) return false;
    double start[2]={0};
    for(int i=0;i<24;i++) {
        double r[2],a[2],b[2]={0},t[2];
        const double h=1e-5;
        double hu=f->curves && u>=SEEDS-h?-h:h;
        double hw=f->curves==2 && w>=SEEDS-h?-h:h;
        if(!residual(f,u,w,r,xy) || !residual(f,u+hu,w,a,t) ||
           (f->curves!=1 && !residual(f,u,w+hw,b,t))) return false;
        for(int j=0;j<2;j++) {
            a[j]=(a[j]-r[j])/hu;
            b[j]=(b[j]-r[j])/hw;
            if(!i) start[j]=fabs(r[j])+fabs(a[j])+fabs(b[j]);
        }
        if(f->curves==1) { b[0]=0; b[1]=1; }
        double d=a[0]*b[1]-a[1]*b[0];
        if(!isfinite(d) || fabs(d)<=1e-8*(fabs(a[0]*b[1])+fabs(a[1]*b[0]))) return false;
        double du=(b[1]*r[0]-b[0]*r[1])/d,dw=(a[0]*r[1]-a[1]*r[0])/d;
        if(!isfinite(du) || !isfinite(dw)) return false;
        if(fabs(du)+fabs(dw)<1e-6 && fabs(r[0])<=start[0]*1e-6 &&
           fabs(r[1])<=start[1]*1e-6) return !overlap(f,u,w,a,b);
        u-=du; w-=dw;
        if((f->curves && (u< -1e-6 || u>SEEDS+1e-6)) ||
           (f->curves==2 && (w< -1e-6 || w>SEEDS+1e-6))) return false;
        if(!f->curves && (fabs(u-x)>2 || fabs(w-y)>2)) return false;
    }
    return false;
}
static int nearby(const uint8_t *bits,double x,double y) {
    int px=(int)(x+.5),py=(int)(y+.5),best=-1;
    double d=2.01;
    for(int j=py-1;j<=py+1;j++) for(int i=px-1;i<=px+1;i++) {
        int k=j*GW+i;
        if(!inside(i,j) || !trace_has(bits,k)) continue;
        double a=(i-x)*(i-x)+(j-y)*(j-y);
        if(a<d) { d=a; best=k; }
    }
    return best;
}
static void intersections(void *ctx) {
    Find *f=ctx;
    const View *v=f->v;
    Crossings *out=f->out;
    graph_read(f->s,v,f->i,f->g);
    graph_read(f->s,v,f->j,f->g+1);
    if(!curve(f->g) && curve(f->g+1)) {
        Graph g=f->g[0]; f->g[0]=f->g[1]; f->g[1]=g;
    }
    f->curves=curve(f->g)+curve(f->g+1);
    for(int j=0;j<f->curves;j++) {
        Seed *s=f->seed[j]=scratch((SEEDS+1)*sizeof *s);
        double p0[2],p1[2];
        sample(f->g+j,0,p0); sample(f->g+j,SEEDS,p1);
        f->closed[j]=(fabs(p0[0]-p1[0])+fabs(p0[1]-p1[1]))*v->scale<1e-7;
        for(int i=0;i<=SEEDS;i++) {
            double p[2];
            sample(f->g+j,i,p);
            double x=(p[0]-v->cx)*v->scale+GW/2,y=GH/2-(p[1]-v->cy)*v->scale;
            s[i]=fabs(x)<8000 && fabs(y)<8000?(Seed){(int)x,(int)y}:(Seed){32767,0};
        }
    }
    for(int p=0;p<GW*GH;p++) if(trace_has(f->a,p)) {
        int x=p%GW,y=p/GW;
        double xy[2];
        if(nearby(f->b,x,y)<0 || !refine(f,x,y,xy)) continue;
        double a=(xy[0]-v->cx)*v->scale+GW/2,b=GH/2-(xy[1]-v->cy)*v->scale;
        if(fabs(a-x)>2 || fabs(b-y)>2 || a<-.5 || b<-.5 || a>=GW-.5 || b>=GH-.5)
            continue;
        int q=nearby(f->a,a,b);
        if(q<0 || nearby(f->b,a,b)<0 || trace_has(out->bits,q)) continue;
        bool duplicate=false;
        for(int j=0;j<out->n;j++) {
            double u=(xy[0]-out->point[j].x)*v->scale,w=(xy[1]-out->point[j].y)*v->scale;
            if(u*u+w*w<.25) { duplicate=true; break; }
        }
        if(duplicate) continue;
        out->bits[q>>3]|=1u<<(q&7);
        if(out->n<TRACE_VALUES) {
            int i=out->n++;
            out->point[i].p=q; out->point[i].x=xy[0]; out->point[i].y=xy[1];
        }
    }
}
bool trace_cross(const char *s,const View *v,const uint8_t *masks,
                 int main,int aux,Crossings *hits,char *error,int len) {
    memset(hits,0,sizeof *hits);
    if(main==aux || (unsigned)main>=(unsigned)graph_count(s) ||
       (unsigned)aux>=(unsigned)graph_count(s) || graph_kind(s)>=G_SPHERE) return false;
    Find f={.s=s,.v=v,.a=masks+GRAPH_BYTES*main,.b=masks+GRAPH_BYTES*aux,
            .i=main,.j=aux,.out=hits};
    return cas_task(intersections,&f,error,len);
}
