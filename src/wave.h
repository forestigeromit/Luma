#ifndef CAS_WAVE_H
#define CAS_WAVE_H

#include "integrate.h"

/* Single phase u, sine and cosine coefficients s,c in the chosen field. */
typedef struct { E u,s,c; } Wave;
/* A finite sum of (a+i*b)*exp(v+i*u). A caller over an algebraic
   field must still normalize all four components inside that field. */
enum { MODES=32 };
typedef struct { E v,u,a,b; } Mode;
typedef struct { int n; Mode t[MODES]; } Series;
Series *curve_expand(E f);
E nested_series(E x,Series *p,bool *proved);
E nested_mode(E x,E phase,const Wave *w,const E *spectrum,int degree,bool *proved);
bool wave_collect(E f,E x,Wave *w,bool algebraic);
const E *risch_curve_spectrum(E f,E *angle,int *degree);

bool wave_same_log(E u,E v,E x);
bool wave_source(E f,E x);
E wave_body(E f,E x,E *logs);
E risch_laurent(E f,E x,bool *proved);
#endif
