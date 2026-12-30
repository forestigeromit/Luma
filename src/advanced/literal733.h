#ifndef LUMA_LITERAL733_H
#define LUMA_LITERAL733_H
#include "cas.h"
typedef struct { int64_t n,d; } Rate;
static inline bool integral(E a) { return op(a)==WIDE || cas_exact_den(a)==1; }
bool lit_read733(E,Rate *);
int64_t lit_gcd733(int64_t,int64_t);
E lit_eval733(int,Rate,Rate);
E lit_combine733(int,E,E);
int lit_order739(E,E);
double lit_decimal754(E);
/* f must be POW. Return f-minus or NAN to defer. */
double lit_ratio_power755(E f,bool minus);
double lit_gap740(E,E,bool);
E lit_power733(E,int);
E lit_integer734(char,E,E);
E lit_root734(E,int);
#endif
