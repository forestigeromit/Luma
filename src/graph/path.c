#include "graph.h"

/* Clip before rasterizing. Coordinates outside the viewport can be large
   even for a simple rational curve near a pole. */
static int region(int x,int y) {
    return (x<0?1:x>=GW?2:0) | (y<0?4:y>=GH?8:0);
}
void graph_stroke(int x,int y,int u,int v,int z,int w) {
    /* Only bounded projected coordinates reach this routine. Reject a
       wild endpoint before any signed subtraction, even while clipping. */
    if(x>32767 || x< -32767 || y>32767 || y< -32767 ||
       u>32767 || u< -32767 || v>32767 || v< -32767) return;
    for(int pass=0;;pass++) {
        if(pass>=8) return;
        int a=region(x,y), b=region(u,v);
        if(a&b) return;
        if(!(a|b)) break;
        if(!a) { int t=x; x=u; u=t; t=y; y=v; v=t; t=z; z=w; w=t; a=b; }
        if(a&12) {
            int edge=(a&4)?0:GH-1;
            z+=(w-z)*(edge-y)/(v-y);
            x+=(int)(((int64_t)u-x)*(edge-y)/(v-y)); y=edge;
        } else {
            int edge=(a&1)?0:GW-1;
            z+=(w-z)*(edge-x)/(u-x);
            y+=(int)(((int64_t)v-y)*(edge-x)/(u-x)); x=edge;
        }
    }
    int dx=u>=x?u-x:x-u, sx=x<u?1:-1;
    int dy=v>=y?y-v:v-y, sy=y<v?1:-1;
    int error=dx+dy,n=dx>-dy?dx:-dy;
    for(int i=0;i<=n;i++) {
        int depth=(w==z || !n)?(z>w?z:w):((n-i)*z+i*w+n/2)/n;
        graph_pixel(x,y,depth);
        if(x==u && y==v) return;
        int e=2*error;
        if(e>=dy) { error+=dy; x+=sx; }
        if(e<=dx) { error+=dx; y+=sy; }
    }
}

void graph_line(int x,int y,int u,int v) {
    graph_stroke(x,y,u,v,0,0);
}

typedef struct { int16_t x,y; } Point;
enum { OUT=32767 };
static int nearest(double z) {
    if(!isfinite(z) || z>16000 || z< -16000) return OUT;
    return (int)(z<0?z-.5:z+.5);
}
static Point point(const Graph *g,double t) {
    double a=graph_value(g,g->f[0],t,0);
    double x=t,y=a;
    if(g->kind==G_POLAR) { x=a*cos(t); y=a*sin(t); }
    if(g->kind==G_PARAM) { x=a; y=graph_value(g,g->f[1],t,0); }
    return (Point){nearest(GW/2+(x-g->cx)*g->scale),
                   nearest(GH/2-(y-g->cy)*g->scale)};
}
static bool valid(Point p) { return p.x!=OUT && p.y!=OUT; }
static void mark_point(Point p) {
    if(!region(p.x,p.y)) graph_pixel(p.x,p.y,0);
}
static int magnitude(int n) { return n<0?-n:n; }

typedef struct {
    const Graph *g;
    GraphRange *range[2];
    double knot[8];
    int count,budget;
} Path;
enum { EMPTY, ORDINARY, ADJACENT, PROBE, CUT };

/* A branch may exist at only one value. Reuse the point evaluator's
   own arithmetic for a literal threshold or a shifted variable. These
   are sample locations only, never a claim of continuity or equality. */
static void knots(Path *s,E f,int depth) {
    int k=op(f);
    if(k<ADD || !depth || s->count==8) return;
    E a=left(f),b=right(f),u=s->g->u;
    if(k==ADD || k==SUB || k==MIN_FN || k==MAX_FN || (k>=EQ && k<=NE)) {
        E v=a==u?b:b==u?a:0;
        if(v && !depends(v,u)) {
            double c=graph_value(s->g,v,0,0);
            if(isfinite(c)) s->knot[s->count++]=k==ADD?-c:c;
        }
    }
    knots(s,a,depth-1); knots(s,b,depth-1);
}

/* Look for a real branch even when both sample points were outside
   its domain. Conversely an apparent short chord may cross a jump
   or hide a peak. An enclosure only requests extra samples; its
   endpoints are never drawn as if they were attained. */
static int inspect(const Path *s,double a,Point p,double b,Point q) {
    const Graph *g=s->g;
    bool param=g->kind==G_PARAM;
    int state=ORDINARY;
    for(int j=0;j<=param;j++) {
        if(!s->range[j]) continue;
        double lo,hi;
        int k=graph_range(s->range[j],a,b,0,0,&lo,&hi);
        if(!k) return EMPTY;
        double width=hi-lo;
        int dx=magnitude(q.x-p.x),dy=magnitude(q.y-p.y);
        int span=param && !j?dx:dy;
        if(g->kind==G_POLAR) {
            /* Arc length plus radial excursion bounds displacement. */
            double r=fabs(lo)>fabs(hi)?fabs(lo):fabs(hi);
            width+=r*(b-a);
            span=dx>dy?dx:dy;
        } else {
            double center=param && !j?g->cx:g->cy;
            int size=param && !j?GW:GH;
            if((lo-center)*g->scale>size/2+1 || (hi-center)*g->scale< -size/2-1)
                return EMPTY;
        }
        /* A flat underflow can be flagged as a possible cut. If both
           endpoints are already adjacent, mark them without a chord. */
        if(k>1) {
            if(k==3 || !valid(p) || !valid(q) || dx>1 || dy>1 ||
               (hi-lo)*g->scale>.25 || width*g->scale>1) state=CUT;
            else if(state==ORDINARY) state=ADJACENT;
        } else if(state<CUT && width*g->scale>(span?span+1.25:.5)) state=PROBE;
    }
    return state;
}

/* Follow the left half first, keeping only the pending right endpoints
   on a bounded stack. Points at a cut stay disconnected even when
   the refinement budget runs out. */
static void segment(Path *s,double a,Point p,double end,Point last) {
    const Graph *g=s->g;
    typedef struct { double b; Point q; int depth; } Right;
    enum { LIMIT=24 };
    Right todo[LIMIT+1]={{end,last,0}};
    int top=0;
    while(top>=0) {
        Right r=todo[top--];
        double b=r.b,c=(a+b)*.5;
        Point q=r.q;
        bool both=valid(p) && valid(q);
        int state=inspect(s,a,p,b,q);
        if(state!=EMPTY) {
            int dx=magnitude(p.x-q.x),dy=magnitude(p.y-q.y);
            if(state==ADJACENT) { mark_point(p); mark_point(q); }
            else if(state==ORDINARY && both && dx<=2 && dy<=2)
                graph_line(p.x,p.y,q.x,q.y);
            else if(!(state==ORDINARY && !valid(p) && !valid(q) &&
                    (!g->detail || r.depth))) {
                if(state>=PROBE) for(int i=0;i<s->count;i++)
                    if(s->knot[i]>a && s->knot[i]<b) { c=s->knot[i]; break; }
                Point m=point(g,c);
                if(state==ORDINARY && both && valid(m) &&
                   magnitude(p.x+q.x-2*m.x)<=2 && magnitude(p.y+q.y-2*m.y)<=2)
                    graph_line(p.x,p.y,q.x,q.y);
                else if(c>a && c<b && r.depth<LIMIT && s->budget>0) {
                    --s->budget;
                    r.depth++;
                    todo[++top]=r;
                    todo[++top]=(Right){c,m,r.depth};
                    continue;
                } else {
                    mark_point(p); mark_point(m); mark_point(q);
                }
            }
        }
        p=q; a=b;
    }
}
void graph_path(const Graph *g) {
    bool cart=g->kind==G_CART;
    int steps=cart?GW:160;
    if(g->detail) steps*=cart?4:8;
    int base=scratch_mark();
    Path path={.g=g,.budget=96};
    bool fine=g->detail;
    for(int i=0;i<=(g->kind==G_PARAM);i++)
        if(g->kind==G_POLAR || op(g->f[i])>=ADD) {
            int m=scratch_mark();
            path.range[i]=graph_range_code(g,g->f[i]);
            if(fine && path.range[i] && graph_fine_path(path.range[i],g,steps)) {
                scratch_release(m);
                path.range[i]=NULL;
                continue;
            }
            fine=false;
            if(path.range[i]) knots(&path,g->f[i],16);
            else scratch_release(m);
        }
    double t=cart?g->cx-GW*.5/g->scale:g->u0;
    Point p=point(g,t);
    for(int i=1;i<=steps;i++) {
        /* Spend unused samples on isolated narrow features without
           letting an ambiguous prefix starve the rest of the curve. */
        if(path.budget<128) path.budget+=g->detail?5:12;
        double s=cart?g->cx+((double)(i*GW)/steps-GW*.5)/g->scale:
            i==steps?g->u1:g->u0+(g->u1-g->u0)*((double)i/steps);
        Point q=point(g,s);
        if(fine && valid(p) && valid(q) &&
           magnitude(p.x-q.x)<=1 && magnitude(p.y-q.y)<=1) {
            if(p.x!=q.x || p.y!=q.y || i==1) graph_line(p.x,p.y,q.x,q.y);
        } else segment(&path,t,p,s,q);
        p=q; t=s;
    }
    scratch_release(base);
}
