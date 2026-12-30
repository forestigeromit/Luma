/* Seven columns fit the small math font and 10-pixel catalog rows. */
#include "symbols.h"
#include <gint/display.h>
#include <string.h>
const uint8_t pi_symbol[]={63,82,18,18,18,34,33};
const uint8_t delta_symbol[]={28,32,24,36,66,66,60};
const uint8_t euler[]={12,18,34,60,64,66,60};
const uint8_t fourier[]={31,50,84,16,60,16,16,80,32};
const uint8_t laplace[]={6,9,17,16,16,16,32,114,77};

static const struct { const char *s; uint8_t bits[7]; } forms[]={
    {"fresnels",{31,33,32,28,2,66,124}},
    {"fresnelc",{15,17,32,64,64,66,60}},
    {"gammastar",{5,2,69,72,48,32,64}},
    {"psi",{8,73,73,73,62,8,8}},
    {"gamma",{62,34,32,32,32,32,32}},
    {"zeta",{62,4,8,16,32,30,2}},
    {"eulergamma",{0,50,74,12,8,24,16}},
    {"step",{34,34,34,62,34,34,34}},
    {"approx",{0,49,78,0,49,78,0}},
    {"<=",{2,12,48,12,2,0,62}},
    {">=",{32,24,6,24,32,0,62}},
    {"!=",{2,4,62,8,62,16,32}},
};
const uint8_t *math_glyph(const char *s,int n) {
    if(n<2 || n>10) return NULL;
    for(unsigned i=0;i<sizeof forms/sizeof *forms;i++) {
        const char *p=forms[i].s;
        if(*s==*p && !strncmp(s,p,n) && !p[n]) return forms[i].bits;
    }
    return NULL;
}
