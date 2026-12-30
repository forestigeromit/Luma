/* Factor rational expressions in the selected indeterminate. Keep
   denominator factors even when the numerator has the same factor.
   The excluded values must stay visible and invalid on substitution. */
#include "integrate.h"

typedef struct { E p,q; } Fraction;
static E one(void) { return integer(1); }
static bool unit(E q) { return isint(q,1); }
static E times(E a,E b) {
    if(unit(a)) return b;
    if(unit(b)) return a;
    return mul(a,b);
}
/* Use the larger power as common denominator for like bases.
   Multiplication of both denominators can introduce spurious factors. */
static E base(E f,int *n) {
    if(op(f)==POW && cas_exact_den(right(f))==1 && num(right(f))>0) {
        *n=num(right(f));
        return left(f);
    }
    *n=1;
    return f;
}
static bool read_fraction(E f,E x,Fraction *v,int depth) {
    if(depth>28) return false;
    tick();
    v->p=f; v->q=one();
    if(!depends(f,x) || f==x) return true;
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==DIV && !depends(b,x) && polynomial_order(a,x)>=0) return true;
    Fraction u,w;
    if(k==NEG) {
        if(!read_fraction(a,x,v,depth+1)) return false;
        v->p=neg(v->p);
        return true;
    }
    if(k==POW) {
        if(cas_exact_den(b)!=1 || !read_fraction(a,x,&u,depth+1)) return false;
        if(num(b)>0) {
            v->p=power(u.p,b); v->q=power(u.q,b);
        } else {
            if(!unit(u.q)) return false;
            v->p=one(); v->q=power(u.p,neg(b));
        }
        return true;
    }
    if(k<ADD || k>DIV || !read_fraction(a,x,&u,depth+1) ||
       !read_fraction(b,x,&w,depth+1)) return false;
    if(k==DIV) {
        /* Inverting a nested fraction would erase its own poles. */
        if(!unit(w.q)) return false;
        v->p=u.p; v->q=times(u.q,w.p);
    } else if(k==MUL) {
        v->p=times(u.p,w.p); v->q=times(u.q,w.q);
    } else if(u.q==w.q) {
        v->p=binary(k,u.p,w.p); v->q=u.q;
    } else {
        int i,j;
        E r=base(u.q,&i),s=base(w.q,&j);
        if(r==s) {
            if(i<j) u.p=times(u.p,cas_pow_int(r,j-i));
            else if(j<i) w.p=times(w.p,cas_pow_int(r,i-j));
            v->p=binary(k,u.p,w.p);
            v->q=i<j?w.q:u.q;
        } else {
            v->p=binary(k,times(u.p,w.q),times(w.p,u.q));
            v->q=times(u.q,w.q);
        }
    }
    return true;
}
static E part(E f,E x) {
    if(!depends(f,x)) return f;
    int before=mark();
    E args[2]={f,x};
    return retain_expr(before,algebra("factor",args,2));
}
E cas_factor_fraction620(E f,E x) {
    if((!contains_kind(f,DIV) && !contains_kind(f,POW)) ||
       polynomial_order(f,x)>=0) return 0;
    int before=mark();
    Fraction v;
    if(!read_fraction(f,x,&v,0) || polynomial_order(v.q,x)<=0 ||
       polynomial_order(v.p,x)<0 || isint(v.q,0)) {
        rewind_pool(before);
        return 0;
    }
    E p=part(v.p,x),q=part(v.q,x);
    if(isint(q,0)) return fail("Divide by zero");
    return retain_expr(before,node(DIV,p,q));
}
