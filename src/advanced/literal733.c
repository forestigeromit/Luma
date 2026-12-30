/* Common rational operations for exponent comparisons and polynomial
   coefficients. No arithmetic outside the exact range is returned.
   In particular, a wide quotient is an ordinary pair of integers. */
#include "cas.h"
#include "literal733.h"

int64_t lit_gcd733(int64_t a,int64_t b) {
    if(a<0) a=-a;
    while(b) { int64_t t=a%b; a=b; b=t; }
    return a;
}
bool lit_read733(E a,Rate *r) {
    bool minus=op(a)==NEG;
    if(minus) a=left(a);
    if(op(a)==DIV && integral(left(a)) && integral(right(a))) {
        r->n=minus?-num64(left(a)):num64(left(a)); r->d=num64(right(a));
        return r->d>0;
    }
    if(op(a)!=NUM && op(a)!=WIDE) return false;
    r->n=minus?-num64(a):num64(a); r->d=op(a)==NUM?den(a):1;
    return true;
}
static bool product(int64_t *v,int64_t x,int64_t y) {
    return !__builtin_mul_overflow(x,y,v) && *v!=INT64_MIN;
}
E lit_eval733(int k,Rate u,Rate v) {
    int64_t n,d;
    if(k==DIV || k==MUL) {
        if(k==DIV) {
            int64_t a=v.n;
            if(!a) return 0;
            v.n=a>0?v.d:-v.d;
            v.d=a>0?a:-a;
        }
        int64_t s=lit_gcd733(u.n,v.d),t=lit_gcd733(v.n,u.d);
        if(!product(&n,u.n/s,v.n/t) || !product(&d,u.d/t,v.d/s)) return 0;
    } else {
        int64_t g=lit_gcd733(u.d,v.d),x=v.d/g,y=u.d/g,l,r;
        if(!product(&l,u.n,x) || !product(&r,k==SUB?-v.n:v.n,y) ||
           __builtin_add_overflow(l,r,&n) || n==INT64_MIN) return 0;
        if(!n) return integer(0);
        g=lit_gcd733(n,g);
        n/=g;
        if(!product(&d,y,v.d/g)) return 0;
    }
    if(d==1 || (d<=INT32_MAX && n>=-INT32_MAX && n<=INT32_MAX)) return rational64(n,d);
    return node(DIV,integer64(n),integer64(d));
}
