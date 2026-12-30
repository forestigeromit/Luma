#ifndef CAS_TRACE65_H
#define CAS_TRACE65_H
#include "graph.h"

/* Screen positions are row-major. A negative result means no target
   in the requested open half-plane. No wrap at the window edges. */
static inline bool trace_has(const uint8_t *bits,int p) {
    return (bits[p>>3]>>(p&7))&1;
}
int trace_next(const uint8_t *bits,int p,int dx,int dy);

enum { TRACE_VALUES=32 };
typedef struct {
    uint8_t bits[GRAPH_BYTES];
    int n;
    struct { uint16_t p; float x,y; } point[TRACE_VALUES];
} Crossings;

bool trace_cross(const char *s,const View *v,const uint8_t *masks,
                 int main,int aux,Crossings *hits,char *error,int len);
void trace_xy(const View *v,const Crossings *hits,int p,double xy[2]);
#endif
