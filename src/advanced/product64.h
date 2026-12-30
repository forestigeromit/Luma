#ifndef CAS_PRODUCT64_H
#define CAS_PRODUCT64_H
#include "integrate.h"
typedef struct { E A,p,h; int n; } Bin;
bool cas_euler_binomial(E f,E j,Bin *b);
E cas_euler_factor(E a,E c,E j,int n);
bool cas_product_simple(E f,E j);
E cas_factor_product(E f,E j,E a);
#endif
