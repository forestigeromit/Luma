#include "graph.h"
#include "integrate.h"
#include "functions67.h"
#include <stdlib.h>

#define TAU 6.2831853071795864769
typedef struct {
    const char *name, *vars;
    int count;
} Mode;
static const Mode modes[G_COUNT]={
    [G_CART]={"plot","x",1},   [G_POLAR]={"polar","t",1},
    [G_IMPLICIT]={"implicit","xy",1}, [G_PARAM]={"param","t",2}, [G_IPOLAR]={"ipolar","rt",1},
    [G_SPHERE]={"sphere","tp",1}, [G_CYLINDER]={"cyl","rt",1},
    [G_SURFACE]={"surf","uv",3}, [G_CURVE]={"curve","t",3}
};

static const char *space(const char *s) {
    while(*s==' ' || *s=='\t' || *s=='\n' || *s=='\r') s++;
    return s;
}

/* Keep the initial recognizer permissive so an unfinished plot is
   routed to the graph error handler, never to the expression evaluator. */
int graph_kind(const char *s) {
    if(!s) return -1;
    s=space(s);
    for(int k=0;k<G_COUNT;k++) {
        size_t n=strlen(modes[k].name);
        if((*s|32)==*modes[k].name && !strncmp(s+1,modes[k].name+1,n-1) && *space(s+n)=='(') return k;
    }
    return -1;
}

typedef struct { const char *start,*end; int kind; } Layer;
/* Only top-level plus signs join graphs. Check the entire layout before
   evaluating a single expression or drawing an expensive earlier layer. */
static int layout(const char *s,Layer *layers,bool report) {
    int n=0;
    if(!s || strlen(s)>=CAS_INPUT) goto bad;
    for(;;) {
        s=space(s);
        int k=graph_kind(s);
        if(k<0) goto bad;
        if(n==GRAPH_MAX) {
            if(report) fail("Too many plots");
            return 0;
        }
        if(n && (k>=G_SPHERE || layers[0].kind>=G_SPHERE)) {
            if(report) fail("2D layers only");
            return 0;
        }
        const Mode *m=&modes[k];
        const char *p=space(s+strlen(m->name))+1;
        int depth=0,count=0;
        for(;;) {
            const char *start=p=space(p);
            while(*p && (depth || (*p!=',' && *p!=')'))) {
                if(*p=='(' || *p=='[') depth++;
                else if(*p==')' || *p==']') { if(!depth) goto bad; depth--; }
                p++;
            }
            if(!*p || p==start) goto bad;
            count++;
            if(*p++==')') break;
        }
        int extra=count-m->count;
        if(extra && !((k!=G_CART && k!=G_IMPLICIT) &&
           (extra==2 || (extra==4 && k!=G_IPOLAR && m->vars[1])))) goto bad;
        layers[n++]=(Layer){s,p,k};
        s=space(p);
        if(!*s) return n;
        if(*s++!='+') goto bad;
    }
bad:
    if(report) fail("Plot: arguments");
    return 0;
}

int graph_count(const char *s) {
    Layer list[GRAPH_MAX];
    return layout(s,list,false);
}


/* A 1-2-5 scale keeps subdivisions readable under a 1.5x zoom.
   Use the same tick interval for lines and numerical annotations. */
double graph_spacing(double scale) {
    double step=1;
    if(!(scale>0) || !isfinite(scale)) return 1;
    for(int i=0;i<12 && step*scale<6;i++) step*=10;
    for(int i=0;i<12 && step*scale>=60;i++) step*=.1;
    if(.2*step*scale>=6) return .2*step;
    if(.5*step*scale>=6) return .5*step;
    return step;
}
void graph_reset(View *v,int kind) {
    *v=(View){.scale=kind>=G_SPHERE?22:9, .detail=1, .axes=true, .thin=true, .yaw=.6, .pitch=.47};
}

/* Keep the raw point evaluator for ordinary graph operators. Only
   opaque scalar results use the CAS numeric evaluator on their subtree. */
extern double numeric_pair(E f,E x,double u,E y,double v);
static bool stored(int k) {
    return k==ROOTSUM || (k>=FINITE_SUM && k<=SUBSCRIPT && k!=STEP && k!=DIRAC);
}

/* An undefined arm of a piecewise expression affects only that arm. */
static double sample(const Graph *g,E f,double u,double v) {
    int k=op(f);
    if(!g) {
        /* A bound has no local coordinates. Keep the graph's domain
           rules through intermediate operations (even inside powers),
           while accepting stored scalar results and exact comparisons. */
        if(stored(k) ||
           (k>=EQ && k<=NE && op(left(f))==NUM && op(right(f))==NUM))
            return numeric(f,0,0);
    } else {
        if(f==g->u) return u;
        if(f==g->v) return v;
        if(stored(k)) {
            if(!g->v) return numeric(f,g->u,u);
            if(k==ROOTSUM)
                return depends(f,g->v)?numeric(f,g->v,v):numeric(f,g->u,u);
            return numeric_pair(f,g->u,u,g->v,v);
        }
    }
    if(k==NUM || k==REAL || k==WIDE || k==BIGLIT) return scalar(f);
    if(k==PI) return TAU*.5;
    if(k==EULER) return 2.7182818284590452354;
    if(k==EULERG) return special_value(k,0);
    if(k<ADD) return NAN;
    E b=right(f);
    double x=sample(g,left(f),u,v);
    if(!isfinite(x)) return NAN;
    if(k==PIECE) return sample(g,x?left(b):right(b),u,v);
    double y=b?sample(g,b,u,v):0;
    if(!isfinite(y)) return NAN;
    if(k==POW) {
        if(y==2) return x*x;
        if(y==3) return x*x*x;
        if(y==0 && x==0) return NAN;
        if(x<0 && op(b)==NUM && den(b)%2 && den(b)>1)
            return num(b)%2?-pow(-x,y):pow(-x,y);
    }
    return apply_real(k,x,y);
}
static double coordinate(const Graph *g,E f,double u,double v) {
    if(g?g->complex_values:graph_needs_complex713(f)) {
        double r;
        if(graph_real713(f,g?g->u:0,g?g->v:0,u,v,&r)) return r;
        return NAN;
    }
    return sample(g,f,u,v);
}
double graph_value(const Graph *g,E f,double u,double v) {
    tick();
    return coordinate(g,f,u,v);
}
/* Metadata such as a summation index or a root polynomial is not an
   extra graph coordinate. The index binds the body, never its bounds.
   Check every list element even if an earlier one uses a coordinate. */
static bool references(E f,const Graph *g,int *remaining,uint32_t bound) {
    bool varies=false;
    while(f) {
        tick();
        if(--*remaining<0) fail("Plot too complex");
        int k=op(f);
        if(k==VAR) {
            unsigned i=letter(f)-'a';
            if(i<26 && (bound&(1u<<i))) break;
            if(f!=g->u && f!=g->v) fail("Free variable");
            return true;
        }
        if(k==DIRAC || k==INF)
            fail("Real scalar only");
        if(k<ADD || k==ALG_ROOT) break;
        if(k==FINITE_SUM || k==FINITE_PRODUCT) {
            E args=right(f);
            unsigned i=letter(left(args))-'a';
            if(i>=26) fail("Plot index");
            varies|=references(right(args),g,remaining,bound);
            bound|=1u<<i;
            f=left(f);
        } else if(k==SUM_MOMENT || k==RAY_VALUE) f=left(f);
        else {
            varies|=references(left(f),g,remaining,bound);
            f=right(f);
        }
    }
    return varies;
}
/* An index may itself depend on a coordinate. Reject a scalar base
   or a missing matrix subscript without sampling at an arbitrary point. */
static bool scalar_pick(E f,int rank) {
    while(op(f)==SUBSCRIPT) { tick(); f=left(f); rank++; }
    if(!rank) return op(f)!=LIST;
    if(op(f)!=LIST) return false;
    for(;f;f=right(f)) {
        tick();
        if(!scalar_pick(left(f),rank-1)) return false;
    }
    return true;
}
/* Return whether the coordinate varies. Check both children even if
   the first already contains a local variable. */
static bool validate(E f,const Graph *g,int *remaining,bool condition) {
    if(!f) return false;
    if(g && (f==g->u || f==g->v)) return true;
    tick();
    if(--*remaining<0) fail("Plot too complex");
    int k=op(f);
    if(g && k==VAR) fail("Free variable");
    if(stored(k)) {
        if(!g) return false;
        if(implicit_kind(g->kind)) fail("Implicit term");
        if(k==SUBSCRIPT && !scalar_pick(f,0)) fail("Real scalar only");
        if(k==ROOTSUM && g->v && depends(f,g->u) && depends(f,g->v))
            fail("RootSum coordinates");
        return references(f,g,remaining,0);
    }
    if(k==INF || k==LIST || k==DIRAC ||
       (!condition && k>=EQ && k<=NE)) fail("Real scalar only");
    if(k<ADD) return false;
    bool a=validate(left(f),g,remaining,k==PIECE);
    bool b=validate(right(f),g,remaining,false);
    return a || b;
}

/* Split top-level arguments only. The ordinary parser still owns syntax,
   precedence, numbers and all nested functions. */
typedef struct { const char *text; char target; uint8_t *used; } Watch;
/* A previous symbolic value may be frozen only if its free letters
   are local coordinates in every field where it was actually read. */
static void frozen_scope(const Watch *w,const Graph *g,size_t start,size_t end) {
    unsigned seen=0;
    for(size_t j=start;j<end;j++) {
        unsigned id=(w->used[j>>2]>>(2*(j&3)))&3;
        if(id==3) fail("Graph: self call");
        if(!id || (seen&id)) continue;
        seen|=id;
        E value=id==1?cas_answer():lookup(w->target);
        if(contains_kind(value,VAR)) {
            if(!g) fail("Graph: coefficient");
            int remaining=4096;
            references(value,g,&remaining,0);
        }
    }
}
/* Modern definitions capitalize the command name. Legacy lowercase
   commands without boxed coordinates keep their original bindings. */
static const char *const axes[G_COUNT]={"X","Q","XY","T","RQ","QP","RQ","UV","T"};
static const char *coordinates(const Layer *spec,char local[3],char *part) {
    const char *p=strchr(spec->start,'(')+1;
    size_t n=spec->end-p-1;
    memcpy(part,p,n); part[n]=0;
    const Mode *mode=modes+spec->kind;
    if(*spec->start>='a' && !strpbrk(part,"XYQPRUVT")) return mode->vars;
    /* Choose distinct, unused algebra variables for this layer. Avoid
       free letters in stored expressions as well as explicit names. */
    /* A boxed coordinate never reads its similarly named register. */
    for(char *q=part;*q;q++) if(strchr("XYQPRUVT",*q)) *q=' ';
    uint32_t used=cas_referenced_letters(part);
    int count=strlen(axes[spec->kind]);
    int j=0;
    for(char c='z';c>='a' && j<count;c--) {
        if(c!='e' && c!='i' && !(used&(1u<<(c-'a')))) local[j++]=c;
    }
    if(j!=count) fail("No free coordinate");
    local[j]=0;
    return local;
}
/* Geometry, interval tests and trace use radians. In degree mode only
   angular coordinates in the user's formula are in degrees. Rebuild raw
   operators without algebraic cancellation, preserving holes such as Q/Q.
   Let the normal substitution code protect bound indices in stored sums. */
static bool angular(int kind,int axis) {
    return kind==G_SPHERE || (axis ? kind==G_IPOLAR || kind==G_CYLINDER : kind==G_POLAR);
}
static E in_degrees(E f,E x,E value) {
    if(f==x) return value;
    int k=op(f);
    if(k<ADD) return f;
    tick();
    if(stored(k)) return cas_guarded_subst(f,x,value);
    E a=in_degrees(left(f),x,value);
    E b=right(f)?in_degrees(right(f),x,value):0;
    return a==left(f) && b==right(f)?f:node(k,a,b);
}
static void read_args(Graph *g,const Layer *spec,const View *v,const Watch *watch) {
    const char *src=spec->start;
    *g=(Graph){.kind=spec->kind,.thin=v->thin,
#ifdef FX9860G
               .detail=1,
#else
               /* Host regression tests can still compare the coarser baseline. */
               .detail=v->detail,
#endif
               .cx=v->cx,.cy=v->cy,
               .scale=v->scale,.yaw=v->yaw,.pitch=v->pitch};
    const Mode *m=&modes[g->kind];
    char local[3];
    const char *bindings;
    g->u1=TAU;
    g->v1=g->kind==G_SPHERE?TAU/2:TAU;
    if(g->kind==G_CYLINDER) g->u1=2;
    if(cas_degrees() && (g->kind==G_PARAM || g->kind==G_CURVE || g->kind==G_SURFACE))
        g->u1=g->v1=360;
    int temp=scratch_mark();
    char *part=scratch(spec->end-src+4);
    bindings=coordinates(spec,local,part);
    g->u=var(bindings[0]);
    if(bindings[1]) g->v=var(bindings[1]);
    double *bounds[]={&g->u0,&g->u1,&g->v0,&g->v1};
    const char *p=strchr(src,'(')+1;
    int count=0,remaining=4096;
    for(;;) {
        const char *begin=p;
        int d=0;
        while(*p && (d || (*p!=',' && *p!=')'))) {
            if(*p=='(' || *p=='[') d++;
            if(*p==')' || *p==']') d--;
            p++;
        }
        if(!*p || p==begin || p-begin>=CAS_INPUT) fail("Plot: arguments");
        /* Pad to a four-character boundary so all fields share one
           packed read map without losing the original token offsets. */
        size_t pos=watch?(size_t)(begin-watch->text):0,pad=pos&3;
        memset(part,' ',pad);
        memcpy(part+pad,begin,p-begin); part[pad+(p-begin)]=0;
        if(bindings==local) for(char *q=part;*q;q++) if(strchr("XYQPRUVT",*q)) {
            const char *axis=strchr(axes[g->kind],*q);
            if(!axis || count>=m->count) fail("Check coordinate");
            *q=local[axis-axes[g->kind]];
        }
        E f=parse_formula_watch(part,count<m->count?bindings:"",
                                watch?watch->target:0,watch?watch->used+(pos>>2):NULL);
        if(watch) frozen_scope(watch,count<m->count?g:NULL,pos,pos+(p-begin));
        if(count<m->count) {
            bool relation=implicit_kind(g->kind);
            if(!validate(f,g,&remaining,relation) && !relation &&
               !isfinite(coordinate(NULL,f,0,0))) fail("No real points");
            if(cas_degrees()) for(int i=0;i<2;i++) {
                E axis=i?g->v:g->u;
                if(axis && angular(g->kind,i) && depends(f,axis))
                    f=in_degrees(f,axis,node(DIV,node(MUL,integer(180),axis),cas_pi()));
            }
            g->complex_values|=graph_needs_complex713(f);
            g->f[count]=f;
        } else {
            int i=count-m->count+(g->kind==G_IPOLAR?2:0);
            if(i>=4) fail("Too many bounds");
            validate(f,NULL,&remaining,false);
            double b=coordinate(NULL,f,0,0);
            if(!isfinite(b) || fabs(b)>1e7) fail("Invalid range");
            if(cas_degrees() && angular(g->kind,i/2)) b*=TAU/360;
            *bounds[i]=b;
        }
        count++;
        if(*p++==')') break;
    }
    if(p!=spec->end) fail("Check plot args");
    if(g->u1<=g->u0 || g->v1<=g->v0) fail("Reversed range");
    if(g->kind==G_IPOLAR && g->v1-g->v0>TAU+1e-10) fail("One turn only");
    scratch_release(temp);
}

void graph_read(const char *s,const View *v,int index,Graph *g) {
    Layer layers[GRAPH_MAX];
    int n=layout(s,layers,true);
    if(index<0 || index>=n || !v || !g) fail("Plot index");
    read_args(g,layers+index,v,NULL);
}

/* Validate all definitions before they can become a stored command.
   Discard each parsed layer immediately. No pixel/depth allocation. */
static void definitions(void *arg) {
    const Watch *watch=arg;
    Layer layers[GRAPH_MAX];
    int count=layout(watch->text,layers,true);
    View v;
    graph_reset(&v,layers[0].kind);
    for(int i=0;i<count;i++) {
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        Graph g;
        read_args(&g,layers+i,&v,watch->used?watch:NULL);
        cas_rewind(mem,saved);
    }
}
bool graph_check(const char *s,char *err,int size) {
    Watch watch={.text=s};
    return cas_task(definitions,&watch,err,size);
}

/* Saving a graph replaces Ans and possibly a named coefficient. Freeze
   only these two old values. The layer's local coordinates still bind
   inside its formulas, never inside its user-supplied parameter range. */
typedef struct {
    char *src,*dest,*large[2];
    char target;
} Capture;
static void capture(void *arg) {
    Capture *c=arg;
    size_t length=strlen(c->src);
    Watch watch={c->src,c->target,scratch((length+3)/4)};
    definitions(&watch);
    char small[2][40];
    const char *repl[2]={NULL,NULL};
    for(int pass=0;pass<2;pass++) {
        const char *from=c->src;
        size_t size=0;
        for(size_t j=0;j<length;j++) {
            int value=(watch.used[j>>2]>>(2*(j&3)))&3;
            if(!value) continue;
            int index=value==2;
            const char *start=c->src+j;
            if(!repl[index]) {
                E value=index?lookup(c->target):cas_answer();
                if(!value) fail("Graph: coefficient");
                render_text(value,small[index],sizeof small[index],c->large+index);
                repl[index]=c->large[index]?c->large[index]:small[index];
            }
            size_t len=strlen(repl[index]),gap=start-from;
            if(size+gap+len+2>=CAS_INPUT) fail("Graph too long");
            if(pass) {
                char *out=c->dest+size;
                memcpy(out,from,gap);
                out[gap]='(';
                memcpy(out+gap+1,repl[index],len);
                out[gap+1+len]=')';
            }
            size+=gap+len+2;
            from=start+(index?1:3);
        }
        if(from==c->src) return;
        if(pass) strcpy(c->dest+size,from);
        else {
            size+=strlen(from)+1;
            if(size>CAS_INPUT) fail("Graph too long");
            c->dest=malloc(size);
            if(!c->dest) fail("Graph memory");
        }
    }
}
bool graph_capture(char **text,char target,char *err,int size) {
    Capture c={.src=*text,.target=target};
    bool ok=cas_task(capture,&c,err,size);
    free(c.large[0]); free(c.large[1]);
    if(!ok || (c.dest && !graph_check(c.dest,err,size))) {
        free(c.dest);
        return false;
    }
    if(c.dest) { free(*text); *text=c.dest; }
    return true;
}

/* Active only during a synchronous cas_task. Always detached on error,
   including a user interrupt, before the caller can release its buffer. */
static uint8_t *pixels,*depths;
void graph_pixel(int x,int y,int z) {
    if((unsigned)x>=GW || (unsigned)y>=GH) return;
    if(pixels) {
        int i=y*GW+x;
        pixels[i>>3]|=1u<<(x&7);
        if(depths && z>depths[i]) depths[i]=z;
    }
    graph_dot(x,y);
}

typedef struct { const char *s; View *v; uint8_t *masks; } Frame;
static void frame(void *context) {
    Frame *c=context;
    View *v=c->v;
    Layer layers[GRAPH_MAX];
    int count=layout(c->s,layers,true);
    if(!v || !(v->scale>0) || !isfinite(v->scale) || !isfinite(1/v->scale)
       || !isfinite(v->cx*v->scale) || !isfinite(v->cy*v->scale)
       || !isfinite(v->yaw) || !isfinite(v->pitch)) fail("Invalid view");
    v->uncertain=0;
    v->depth=NULL;
    if(c->masks) {
        memset(c->masks,0,count*GRAPH_BYTES);
        if(layers[0].kind>=G_SPHERE) {
            v->depth=depths=c->masks+GRAPH_BYTES;
            memset(depths,0,GW*GH);
        }
    }
    for(int i=0;i<count;i++) {
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        Graph g;
        read_args(&g,layers+i,v,NULL);
        pixels=c->masks?c->masks+i*GRAPH_BYTES:NULL;
        if(g.kind>=G_SPHERE) {
            g.fit=v->fit;
            graph_surface(&g);
        } else if(implicit_kind(g.kind)) v->uncertain+=graph_implicit(&g);
        else graph_path(&g);
        cas_rewind(mem,saved);
    }
}

bool graph_layers(const char *s,View *v,uint8_t *masks,char *err,int size) {
    Frame ctx={s,v,masks};
    bool ok=cas_task(frame,&ctx,err,size);
    pixels=depths=NULL;
    if(!ok && v) v->depth=NULL;
    return ok;
}

bool graph_render(const char *s,View *v,char *err,int size) {
    return graph_layers(s,v,NULL,err,size);
}

