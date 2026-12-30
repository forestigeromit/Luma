#ifndef CAS_SYMBOLS_H
#define CAS_SYMBOLS_H
#include <stdint.h>
#include "mathview.h"
extern const uint8_t pi_symbol[],delta_symbol[],euler[],fourier[],laplace[];
const uint8_t *math_glyph(const char *s,int n);
#endif
