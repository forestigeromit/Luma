#ifndef QUADLOCAL628_H
#define QUADLOCAL628_H
#include "integrate.h"

/* For a cut at r, evaluate a vanishing subexpression at r+d without
   subtracting two rounded values. Zero order denotes a mixed quadratic,
   positive an integer power, negative the negated function node kind. */
typedef struct {
    int order;
    double slope,offset,rate,base;
} QuadLocal;

bool cas_quad_local628(E f,E x,double r,QuadLocal *z);
bool cas_quadcuts620(E f,E x,double *cuts,int *n,int cap);
#endif
