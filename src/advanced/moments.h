#ifndef CAS_MOMENTS_H
#define CAS_MOMENTS_H
#include "integrate.h"
typedef struct {
    E x,weight,p,rate,c,m,n;
    E frequency,wave_power;
    int thermal;
    bool negative,even_root,sine,parameters,reciprocal;
} Moment;

bool cas_read_mellin(Moment *v,E f,bool inverse);
#endif
