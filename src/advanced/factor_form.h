#pragma once
#include "integrate.h"

/* One opaque CAS expression per generator. Powers have already been
   normalized and the common monomial has been removed. */
enum { FORM_FACTORS=10, FORM_TERMS=20 };
typedef struct { E u; uint16_t n; } FormPower;
typedef struct { E c; int len; FormPower a[FORM_FACTORS]; } FormalTerm;
typedef struct { int n; FormalTerm t[FORM_TERMS]; } FormSum;

E cas_split_form(const FormSum *);
