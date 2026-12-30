#ifndef CAS_GUARD62_H
#define CAS_GUARD62_H
#include "cas.h"
#ifdef CAS_GIII
/* Only parser results and slot roots can carry an outer PAIR. No public
   expression or algebra routine receives that wrapper. */
static inline E cas_plain(E a) { return op(a)==PAIR?left(a):a; }
E cas_input_slot(char c); /* zero denotes Ans */
E cas_guard_call(const char *name,E source,E *args,int n,E value);
E cas_guard_op(int k,E a,E b,E value);
E cas_guard_list(E *items,int n);
E cas_guard_pick(E a,E i,bool guarded);
E cas_guard_piece(E c,E a,E b);
bool cas_guard_product721(E f);
E cas_guard_at(E source,E x,E v);
#endif
#endif
