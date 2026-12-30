#ifndef CAS_PHASE_BOUND_H
#define CAS_PHASE_BOUND_H

#include "cas.h"

/* Multiplier exp(gain + i*(angle + ln(ratio)/scale)).
   Columns after the unknowns are paired by cos and sin. */
typedef struct { E gain,angle,ratio; int scale; } PhaseShift;
bool phase_normalize(PhaseShift *s,int n);
bool phase_refine(const E *row,int n,const PhaseShift *p);
bool phase_obstruction(E *a,int rows,int cols,int count,const PhaseShift *shift);

#endif
