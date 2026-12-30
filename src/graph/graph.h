#ifndef CAS_GRAPH_H
#define CAS_GRAPH_H
#include "cas.h"

enum { GW=128, GH=54, GRAPH_MAX=32, GRAPH_BYTES=GW*GH/8 };
enum PlotKind { G_CART, G_POLAR, G_IMPLICIT, G_PARAM, G_IPOLAR, G_SPHERE, G_CYLINDER,
                G_SURFACE, G_CURVE, G_COUNT };
static inline bool implicit_kind(int k) { return k==G_IMPLICIT || k==G_IPOLAR; }
typedef struct {
    int kind,detail;
    E f[3],u,v;
    double u0,u1,v0,v1;
    double cx,cy,scale,yaw,pitch;
    bool thin,complex_values;
    double *fit;
} Graph;

void *scratch(size_t bytes);
void *scratch_try(size_t bytes);
size_t scratch_available(void);
int scratch_mark(void);
void scratch_release(int mark);
double graph_value(const Graph *g,E expr,double u,double v);
bool graph_complex713(E f,E x,E y,double u,double v,CasRoot *out);
bool graph_real713(E f,E x,E y,double u,double v,double *out);
bool graph_needs_complex713(E f);
void graph_dot(int x,int y);
void graph_pixel(int x,int y,int depth);
void graph_stroke(int x,int y,int x1,int y1,int z,int z1);
void graph_line(int x,int y,int x1,int y1);
int graph_implicit(const Graph *g);
/* Optional, scratch-backed interval code for one raw coordinate. */
typedef struct GraphRange GraphRange;
GraphRange *graph_range_code(const Graph *g,E f);
bool graph_fine_path(GraphRange *,const Graph *,int);
int graph_range(GraphRange *p,double u0,double u1,double v0,double v1,double *lo,double *hi);
void graph_surface(const Graph *g);
typedef struct {
    double cx,cy,scale,yaw,pitch;
    int uncertain,detail;
    bool axes,thin,numbers;
    /* Depth is borrowed from the caller of graph_layers. */
    uint8_t *depth;
    double fit[5];
} View;
int graph_kind(const char *s);
int graph_count(const char *s);
/* Within a cas_task, parse one layer by its zero-based index. */
void graph_read(const char *s,const View *v,int index,Graph *g);
/* Optional packed rows, least significant bit first. Allocate
   graph_count(s)*GRAPH_BYTES, plus GW*GH depth bytes for a 3D view. */
bool graph_layers(const char *s,View *v,uint8_t *masks,char *err,int size);
bool graph_xyz(const View *v,int px,int py,double xyz[3]);
double graph_spacing(double per_unit);
void graph_reset(View *v,int kind);
bool graph_render(const char *s,View *v,char *err,int size);
bool graph_capture(char **text,char target,char *err,int size);
bool graph_check(const char *s,char *err,int size);
enum { GRAPH_NONE, GRAPH_ERROR, GRAPH_VALUE, GRAPH_DRAW };
/* Only GRAPH_DRAW transfers a buffer to the caller. A successful
   definition is available as cas_graph_get(0) until Ans changes. */
int graph_command(const char *input,char **out,View *start,char *err,int size);
bool graph_show(const char *s,const View *initial,char *err,int size,const char *command);
void graph_path(const Graph *g);
#endif
