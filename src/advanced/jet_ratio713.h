/* Exact common-denominator arithmetic for real high derivatives. */
enum { DIGITS=112 };
#include "jet_integer712.h"

static inline bool scale(Big *z,int k) {
    return k>-BASE && k<BASE && scale_by(z,k);
}
static inline int gcdsmall(int a,int b) {
    while(b) { int t=a%b;a=b;b=t; }
    return a;
}
static inline bool over(Big *p,Big *q,int k,int n) {
    if(n<=0 || k==1 || !p->n) return true;
    if(k<0) { if(n%2) p->n=-p->n; k=-k; }
    if(k<=0 || k>=BASE) return false;
    while(n--) {
        int g=gcdsmall(k,rem(p,k,false));
        if(g>1 && rem(p,g,true)) return false;
        if(!scale(q,k/g)) return false;
    }
    return true;
}
static inline bool times(Big *p,int k,int n) {
    if(n>384) return false;
    if(n<=0 || k==1 || !p->n) return true;
    while(n--) if(!scale(p,k)) return false;
    return true;
}
static inline E ratio(Big *p,Big *q) {
    E a=number(p),b=number(q);
    if(isint(b,1) || isint(a,0)) return a;
    return op(a)==NUM && op(b)==NUM?divide(a,b):node(DIV,a,b);
}
static inline bool lcm(E f,int *scale) {
    if(op(f)!=NUM || den(f)>=BASE || num(f)<=-BASE || num(f)>=BASE) return false;
    *scale=(*scale/gcdsmall(*scale,den(f)))*den(f);
    return *scale<BASE;
}
static inline int scaled(E f,int m) { return num(f)*(m/den(f)); }

