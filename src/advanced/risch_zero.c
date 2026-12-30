#include "qfield.h"

/* For real logarithms with a common open domain, an integer sum
   vanishes if the product of its rational arguments is one. Check
   this before cancellation in strict integration inputs. */
static E log_product(E f,int c,int *budget) {
    tick();
    if(--*budget<0) return 0;
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==NEG) return log_product(a,-c,budget);
    if(k==LOG) {
        /* It is enough to prove the modulus of the product is one. */
        if(op(a)==ABS) a=left(a);
        return c==1?a:node(POW,a,integer(c));
    }
    if(k==DIV && cas_exact_den(b)==1 && num(b)>0 && c%num(b)==0)
        return log_product(a,c/num(b),budget);
    if(k==MUL) {
        if(op(b)==NUM) { E t=a; a=b; b=t; }
        if(cas_exact_den(a)!=1 || !num(a) || num(a)>8 || num(a)<-8) return 0;
        c*=num(a);
        return c>=-8 && c<=8?log_product(b,c,budget):0;
    }
    if(k!=ADD && k!=SUB) return 0;
    E l=log_product(a,c,budget);
    if(!l) return 0;
    E r=log_product(b,k==ADD?c:-c,budget);
    return r?node(MUL,l,r):0;
}
static E indeterminate(E f) {
    tick();
    if(op(f)<ADD || op(f)>ABS) return op(f)==VAR?f:0;
    E x=indeterminate(left(f));
    return x || !right(f)?x:indeterminate(right(f));
}
static E phase(E f) {
    tick();
    if(op(f)==EXP) return left(f);
    if(isint(f,1)) return integer(0);
    if(op(f)!=MUL && op(f)!=DIV) return 0;
    E a=phase(left(f));
    if(!a) return 0;
    E b=phase(right(f));
    return b?node(op(f)==MUL?ADD:SUB,a,b):0;
}
static bool rational_zero(E f,E x) {
    QFrac *v=x?scratch_try(sizeof *v):NULL;
    return v && qf_read(f,x,v) && qp_zero(&v->p);
}
/* Only called on sums and differences inside a real Risch request.
   Identities are sufficient tests, never witnesses of nonvanishing.
   Keep this before division, cancellation and exponent zero. */
bool risch_real_zero(E f) {
    if(risch_const_zero68(f)) return true;
    E a=left(f),b=right(f);
    if(op(f)==SUB) {
        for(int i=0;i<2;i++) {
            if(op(a)==TAN && op(left(a))==ATAN && left(left(a))==b) return true;
            if(op(a)==TANH) {
                E u=unary(EXP,mul(integer(2),left(a)));
                if(op(u)==EXP && op(b)==DIV && left(b)==sub(u,integer(1)) &&
                   right(b)==add(u,integer(1))) return true;
            }
            E v=a;a=b;b=v;
        }
        E u=phase(a),v=u?phase(b):0;
        if(v) f=node(SUB,u,v);
    }
    int budget=15;
    E q=log_product(f,1,&budget);
    if(!q) {
        budget=15;
        q=log_product(f,2,&budget);
    }
    if(q) f=node(SUB,q,integer(1));
    E x=indeterminate(f);
    return x && rational_zero(f,x);
}
