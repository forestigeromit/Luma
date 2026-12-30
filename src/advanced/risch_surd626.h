#ifndef CAS_RISCH_SURD626_H
#define CAS_RISCH_SURD626_H
#include "qfield.h"

/* Terms of the polynomial pair above ROOT_DEG, indexed independently
   of the degree of the largest monomial. */
typedef struct SurdHigh SurdHigh;
SurdHigh *surd_split626(E f,E x,E y,const QPoly *c,QPoly *q,QPoly *h,QPoly *r);
int surd_degree626(const SurdHigh *p,int row);
E surd_at626(const SurdHigh *p,int row,int degree);
bool surd_add626(SurdHigh *p,int row,int degree,E coefficient);

#endif

