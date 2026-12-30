#ifndef CAS_EXPCURVE_H
#define CAS_EXPCURVE_H

#include "dfield.h"

bool curve_residue(uint8_t *out,E x);
bool curve_full(uint8_t *a,int rows,int width);

/* A compositum basis is indexed by mixed-radix digits, one per root.
   The product of the root orders fits in the existing dense arrays. */
enum { CURVE_ROOTS=4 };
typedef struct {
    E rad,rate;
    int order,stride;
    QPoly p; /* branch polynomial P Q if rad=P/Q */
    QFrac *ratio; /* NULL for polynomial generators */
} CurveRoot;
static inline int curve_digit(const CurveRoot *r,int i) {
    return i/r->stride%r->order;
}
typedef struct Curve Curve;
typedef struct {
    bool (*check)(Curve *s);
    bool (*divide)(Curve *s,Poly *out,const Poly *a,const Poly *b);
} CurveOps;
struct Curve {
    Field base;
    int n,count;
    CurveRoot *root;
    const CurveOps *ops;
    Poly modulus;
    QPoly extra,H,M;
    QFrac *b,*h;
    int col[ROOT_DEG+1];
};
int curve_product(Curve *s,int i,int j,E *coefficient);
int curve_match(E *data,int rows,int cols,E *y);
E curve_exp(E f,E x,bool *proved,const CurveOps *ops);

#endif
