#include "integrate.h"

/* Keep exact integer coefficients in a base-10^16 expression when
   they no longer fit a signed 64-bit literal. This is also the form
   used for derivative rows in jet_integer712.h. */
E cas_long_literal712(const char *p,int n) {
    while(n && *p=='0') { p++; n--; }
    if(!n) return integer(0);
    if(n>448) return 0;
    if(n>32) {
        uint16_t digits[112];
        int j=0;
        while(n) {
            int a=0,b=n<4?0:n-4;
            for(int k=b;k<n;k++) a=a*10+(p[k]-'0');
            digits[j++]=a;
            n=b;
        }
        return cas_packed_integer(digits,j);
    }
    E y=integer(0);
    while(n) {
        int count=n%16?n%16:16;
        n-=count;
        int64_t a=0;
        while(count--) a=10*a+(*p++-'0');
        if(!isint(y,0)) y=node(MUL,y,integer64(INT64_C(10000000000000000)));
        if(a) y=isint(y,0)?integer64(a):node(ADD,y,integer64(a));
    }
    return y;
}

int cas_chunks712(E e,E *limbs) {
    if(op(e)==BIGLIT) return (den(e)+3)/4;
    const int64_t base=INT64_C(10000000000000000);
    int n=0;
    while(n<28) {
        int kind=op(e);
        E chunk=e;
        if(kind!=NUM && kind!=WIDE) {
            chunk=0;
            if(kind==ADD) { chunk=right(e); e=left(e); }
            if(op(e)!=MUL || op(right(e))!=WIDE || num64(right(e))!=base) return 0;
            e=left(e);
        }
        if(chunk && ((op(chunk)!=WIDE && cas_exact_den(chunk)!=1) ||
            num64(chunk)<=0 || num64(chunk)>=base)) return 0;
        limbs[n++]=chunk;
        if(kind==NUM || kind==WIDE) {
            return n<2?0:n;
        }
    }
    return 0;
}

bool cas_long_integer712(E f) {
    E limbs[28];
    return cas_chunks712(f,limbs)>0;
}
/* A finite quotient can have a numerator and denominator which are
   separately larger than DBL_MAX. Align the binary exponents first. */
static double mantissa(E f,double x,int *exponent) {
    if(isfinite(x)) return frexp(x,exponent);
    bool negative=op(f)==NEG;
    if(negative) f=left(f);
    E limbs[28];
    int n=cas_chunks712(f,limbs);
    if(!n) return NAN;
    double t=0;
    *exponent=0;
    while(n) {
        int64_t d=cas_chunk_value(f,limbs,--n);
        int e;
        t=frexp(t*1e16+ldexp((double)d,-*exponent),&e);
        *exponent+=e;
    }
    return negative?-t:t;
}
double cas_digit_quotient712(E f,double a,double b) {
    int e=0,h=0;
    a=mantissa(left(f),a,&e);
    b=mantissa(right(f),b,&h);
    return b?ldexp(a/b,e-h):NAN;
}
