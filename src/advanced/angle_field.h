#ifndef CAS_ANGLE_FIELD_H
#define CAS_ANGLE_FIELD_H
#include "radfield.h"
#include "dfield.h"

/* Coefficients below the exponential lattice of an angular integrand. */
typedef struct { Tower c; Field k; int high; } AngleField;
AngleField *angle_field(E f,E x,E lo,E hi);
E angle_specialize(const Field *k,E a,E t);
bool angle_full_rank(const QFrac *r,int n);
E angle_extended(E f,E x,E lo,E hi,bool *proved,AngleField *extra);
E angle_iterated(E f,E x,E lo,E hi,bool *proved);
#endif
