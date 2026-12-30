#ifndef CAS_DFIELD_H
#define CAS_DFIELD_H
#include "qfield.h"

/* An element at level k is a fraction in k->t. Coefficients are reduced
   expressions in the previous levels. Field.bad poisons an entire attempt
   after an exact operation fails. */
enum { DF_MAX=ROOT_DEG, DF_SIZE=2*DF_MAX+1 };
typedef struct { int d; E c[DF_SIZE]; } Poly;
typedef struct { Poly p,q; } Frac;
typedef struct Field {
    E x,t,h;
    bool exp,bad;
#ifdef CAS_GIII
    /* The bottom field can be a certified radical tower instead of
       Q(x). The discriminator fits in padding. Both alternatives are
       pointers, preserving the size of every ordinary field frame. */
    union { struct Field *lower; const void *radical; };
    int8_t tangent; /* 0 ordinary, otherwise Dt=h*(t^2+tangent), sign +/-1 */
    bool constants; /* rational-function parameters, D t=1 */
    bool algebraic;
#else
    struct Field *lower;
    bool tangent;
#endif
} Field;

E field_value(Field *k,E a);
E field_calc(Field *k,int opn,E a,E b);
E field_diff(Field *k,E a);
bool field_modular(Field *k,Poly *out,const Poly *a,const Poly *b,const Poly *v);
bool field_expand(Field *k,E f,Frac *a);
E field_split(Field *k,E f,E rate,E *tail,E *residues,bool *proved);
int field_resonance(Field *k,E a,E b,int bound,bool upper,bool *known);
E field_pole_rde(Field *k,E rate,E rhs,bool *proved);
E field_tangent_parts(Field *k,E f,Poly *poly,Poly *proper,int *order,bool *proved);
E field_integrate(Field *k,E f,E *tail,bool *proved);

#endif
