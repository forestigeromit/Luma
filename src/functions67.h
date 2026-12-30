#ifndef CAS_FUNCTIONS67_H
#define CAS_FUNCTIONS67_H
#include "cas.h"
#ifdef CAS_GIII
/* Only lower-case input tokens denote the two constants. Test them
   before case folding, as E and I use ordinary slots e and i. */
static inline bool cas_letter_constant(char token) {
    return token=='e' || token=='i';
}
enum { CAS_FORMALS=26 };

/* The parser owns the formal scope for just one definition RHS. */
const char *cas_function_header(const char *s,int *slot,E *params,uint32_t *mask);
E cas_function_formal(E params,char c);
E cas_function_make(E params,E body);
E cas_function_body(E def);
E cas_function_call(E def,E *args,int n,bool guarded);
uint32_t cas_binding_letters(E f,bool function);
uint32_t cas_referenced_letters(const char *s);
E cas_function_get(char c); /* pool-owned, name folded to a..z */
#endif
#endif
