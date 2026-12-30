#pragma once
#include "integrate.h"

enum { N=7, LIMIT=128 };
#define O integer(1)
#define Z integer(0)
typedef struct { uint32_t key; E c; } Term;
typedef struct { int n; Term t[LIMIT]; } Poly;
typedef struct {
    E var[N];
    int n,work;
    Poly p,q,r;
    Term divisor[64];
    int count;
} Field;

bool cas_div_multi620(Field *s);
bool cas_lift_multi628(Field *s);
