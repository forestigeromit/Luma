/* Finite binary64 -> 10 or 14 significant decimal digits, round to nearest,
   ties to even. Match %g without the general printf power tables. */
#include "cas.h"
#include <float.h>
_Static_assert(sizeof(double)==8 && DBL_MANT_DIG==53 && DBL_MAX_EXP==1024,
               "CAS3 requires IEEE binary64");

/* Do not inline the limb buffer into each recursive expression frame. */
__attribute__((noinline)) static void decimal_digits(char out[24],double x,int precision) {
    uint64_t bits;
    memcpy(&bits,&x,sizeof bits);
    if(bits>>63) *out++='-';
    int e=(int)((bits>>52)&2047);
    uint64_t m=bits&((UINT64_C(1)<<52)-1);
    if(e) m|=UINT64_C(1)<<52;
    else e=1;
    e-=1075;
    if(!m) { *out++='0'; *out=0; return; }
    while(!(m&1)) { m>>=1; e++; }

    /* m * 2^(-k) = m * 5^k * 10^(-k).  Even (2^53-1)*5^1074
       has only 768 decimal digits. 10000*5^8 and 10000*2^18 fit
       in uint32_t. Only the used limbs need initialization. */
    uint16_t limb[192];
    int count=0,shift=e<0?e:0;
    do { limb[count++]=m%10000; m/=10000; } while(m);
    while(e) {
        uint32_t factor=1,carry=0;
        if(e>0) {
            int n=e>18?18:e;
            factor=1u<<n; e-=n;
        } else {
            for(int j=0;j<8 && e;j++,e++) factor*=5;
        }
        for(int i=0;i<count;i++) {
            uint32_t z=factor*limb[i]+carry;
            limb[i]=z%10000;
            carry=z/10000;
        }
        while(carry) { limb[count++]=carry%10000; carry/=10000; }
    }

    char digits[15];
    int n=0,exp=4*count-1+shift;
    bool sticky=false;
    while(count && n<=precision) {
        unsigned part=limb[--count];
        for(unsigned unit=1000;unit;unit/=10) {
            int v=part/unit;
            part%=unit;
            if(!v && !n) { exp--; continue; }
            if(n<=precision) digits[n++]='0'+v;
            else sticky|=v!=0;
        }
    }
    while(count && !sticky) sticky=limb[--count]!=0;
    if(n>precision) {
        n=precision;
        if(digits[n]>'5' || (digits[n]=='5' && (sticky || (digits[n-1]&1)))) {
            int j=n;
            while(j && digits[j-1]=='9') digits[--j]='0';
            if(j) digits[j-1]++;
            else { digits[0]='1'; exp++; }
        }
    }
    while(n>1 && digits[n-1]=='0') n--;
    bool scientific=exp< -4 || exp>=precision;
    int point=scientific?1:exp+1;
    if(point<=0) {
        *out++='0'; *out++='.';
        for(int i=point;i<0;i++) *out++='0';
    }
    for(int i=0;i<n || i<point;i++) {
        if(i && i==point) *out++='.';
        *out++=i<n?digits[i]:'0';
    }
    if(scientific) {
        *out++='e'; *out++=exp<0?'-':'+';
        if(exp<0) exp=-exp;
        if(exp>=100) *out++='0'+exp/100;
        *out++='0'+exp/10%10;
        *out++='0'+exp%10;
    }
    *out=0;
}

void cas_decimal(char out[24],double x) { decimal_digits(out,x,10); }
#ifdef CAS_GIII
void cas_integral_decimal(char out[24],double x) { decimal_digits(out,x,14); }
#endif
