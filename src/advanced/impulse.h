#ifndef CAS_IMPULSE_H
#define CAS_IMPULSE_H
#include "../integrate.h"
typedef struct { E x,lo,hi,w; bool laplace,series; } Domain;
/* Sample a single term weight(x) delta^(n)(x-root). */
E impulse_at(const Domain *d,E root,int n,E weight);
/* Fourier shifts from a tone multiplying a periodic train. */
E cas_modulated_train(E train,E weight,E x,E w);
/* Return 0 when this argument is not a periodic family. */
E impulse_period(const Domain *d,E u,int n,E weight);
#endif
