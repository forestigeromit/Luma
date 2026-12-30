#ifndef CAS_RADFIELD_H
#define CAS_RADFIELD_H

#include "qfield.h"

/* Integral monomial basis in y_j^m_j = g_j(x,y_0,...,y_{j-1}).
   wt(x)=n. The product H of the maximal powers has index n-1.
   delta=H*d/dx maps the affine ring into itself. */
enum { LAYERS=7 };
typedef struct Layer {
    E radicand;
    int m,step;
    QPoly *g,*dg;
} Layer;
typedef struct {
    E x;
    int depth,n,*wt,defect;
    Layer layer[LAYERS];
    bool smooth,unit;
} Tower;

bool rad_discover(Tower *,E);
bool rad_nested(const Tower *);
bool rad_build(Tower *);
bool rad_integral(const Tower *);
bool rad_branch(const Tower *);
bool rad_branch_at(const Tower *,E);
QPoly *rad_vector(int);
void rad_reset(QPoly *,int);
int rad_weight(const Tower *,const QPoly *);
bool rad_read(const Tower *,E,bool,QPoly *,QPoly *);
bool rad_delta(const Tower *,QPoly *,const QPoly *);
bool rad_add_product(const Tower *,QPoly *,const QPoly *,const QPoly *);
E rad_expression(const Tower *,QPoly *,QPoly *);
bool rad_pullback(const Tower *,E,E *,E *,int);


/* Exponential extensions over the same certified algebraic field. */
Tower *rad_laurent_input(E f,E x,E lo,E hi);
E rad_offset(const Tower *c,E f,E *logs);
E rad_laurent_scalar(const Tower *c,E f);
E rad_laurent_degree(const Tower *c,E f,E t);
bool rad_open(const Tower *c,const E *args,int count,E lo,E hi);
E rad_laurent_ratio(const Tower *c,E a,E b);
E risch_compact_power(E u,E t,E l,E c,E q,E b,int sign,uint32_t n);
E risch_compact_wave(const Tower *,E,E,E,int,uint32_t);
E risch_compact_sec(E u,int kind,E q,E b,uint32_t n);
E risch_compact_modes(const Tower *c,E u,E h,E a,int sign,uint32_t n);
#endif
