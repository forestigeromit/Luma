/* Combine a difference of products of linear factors in the same
   expression before a decimal substitution can erase the low bits.
   Keep only reductions to a single nonconstant term. The original
   variable and any shared multiplier remain in the result. */
#include "integrate.h"

typedef struct { E u; int64_t a,b; } Line;
static bool line(E t,Line *l) {
    if(op(t)!=ADD && op(t)!=SUB) return false;
    E p=left(t),q=right(t);
    if(op(t)==ADD && cas_exact_den(p)==1) { E z=p;p=q;q=z; }
    if(cas_exact_den(q)!=1 || op(p)!=MUL || cas_exact_den(left(p))!=1) return false;
    *l=(Line){right(p),num(left(p)),num(q)};
    if(op(t)==SUB) l->b=-l->b;
    return true;
}
static bool pair(E t,Line *r) {
    return op(t)==MUL && line(left(t),r) && line(right(t),r+1) && r[0].u==r[1].u;
}
static bool delta(int64_t u,int64_t v,int64_t *out) {
    return !__builtin_sub_overflow(u,v,out) && *out!=INT64_MIN;
}
bool cas_product_parts622(E p,E q,E *base,E *weight,int64_t *coefficient,bool *square) {
    E w=0;
    if(right(p)==right(q) && op(left(p))==MUL && op(left(q))==MUL) {
        w=right(p); p=left(p); q=left(q);
    } else if(left(p)==left(q) && op(right(p))==MUL && op(right(q))==MUL) {
        w=left(p); p=right(p); q=right(q);
    }
    Line a[2],b[2];
    if(!pair(p,a) || !pair(q,b) || a[0].u!=b[0].u ||
       a[0].b*a[1].b!=b[0].b*b[1].b) return 0;
    int64_t high,low,u,v;
    if(!delta(a[0].a*a[1].a,b[0].a*b[1].a,&high) ||
       __builtin_add_overflow(a[0].a*a[1].b,a[1].a*a[0].b,&u) ||
       __builtin_add_overflow(b[0].a*b[1].b,b[1].a*b[0].b,&v) ||
       !delta(u,v,&low) || (high==0)==(low==0)) return 0;
    E t=a[0].u;
    if(contains_kind(t,IMAG) || contains_kind(t,INF) || cas_has_signal(t)) return 0;
    *base=t; *weight=w; *coefficient=high?high:low; *square=high!=0;
    return true;
}
E cas_product_delta622(E p,E q,E x) {
    E t,w;
    int64_t coefficient;
    bool square;
    if(!cas_product_parts622(p,q,&t,&w,&coefficient,&square) ||
       op(x)!=VAR || !depends(t,x) || cas_sum_parameters(t,x)) return 0;
    E y=mul(integer64(coefficient),square?cas_pow_int(t,2):t);
    return w?mul(y,w):y;
}
