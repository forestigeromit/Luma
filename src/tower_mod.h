#ifndef CAS_TOWER_MOD_H
#define CAS_TOWER_MOD_H
#include "integrate.h"

/* Column i gives the product of generator G with power basis element i.
   Each entry is c*x^k in coordinate dst, all coefficients modulo p. */
typedef struct { uint8_t dst,k,c; } Entry;
typedef struct { Entry *data; int offset[]; } Map;

typedef struct { const Map *map; int step,m,degree; } ModLayer;
bool cas_tower_times(uint8_t *a,uint8_t *tmp,const Map *matrix,
                     int s,int count,int width,int p);
bool cas_tower_squarefree(uint8_t *a,uint8_t *b,int d,int p,uint64_t *ordinary);
bool cas_tower_good(const ModLayer *layers,int start,int count,int p,
                    const uint8_t *marked,int degree);
bool cas_tower_fraction(const ModLayer *l,int h,int p,uint8_t *a,
                        uint8_t *b,int w,int target,int keep);
bool cas_trace_obstruction(const uint8_t *num,int width,const uint8_t *pole,
                           int bound,const uint8_t *base,int degree,int p,bool derivative);
int cas_tower_period(const ModLayer *l,int count,int p,int mask,
                     const uint8_t *pole,int d);
bool cas_trace_cycles(const uint8_t *s,int n,int p,uint8_t *period);
uint8_t *cas_pole_power(const uint8_t *s,int n,int p,int extra);
int cas_multiple_period(const uint8_t *f,int d,int p,int k);
#endif
