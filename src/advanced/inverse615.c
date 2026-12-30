/* Inverse transform entry points share the same argument scopes as
   their forward counterparts. No stored forward input is required. */
#include "integrate.h"
#ifdef CAS_GIII
extern E cas_ilaplace(E f,E s,E t);
extern E cas_ift(E f,E w,E x);
extern E cas_idft(E seq);

/* Real Fourier series convention: a0/2 + sum(an cos + bn sin).
   The zero forward series checks the half-period without computing arcs. */
static E synthesize(E coeff,E x,E L) {
    if(op(coeff)!=LIST || !(length(coeff)&1)) return fail("Need [a0,a1,b1,...]");
    E zero=integer(0),args[]={zero,x,L,zero};
    transforms("fourier",args,4);
    for(E p=coeff;p;p=right(p)) {
        E c=left(p);
        if(!cas_scalar_input(c) || contains_kind(c,INF) || depends(c,x))
            return fail("Need coefficients");
    }
    E y=divide(left(coeff),integer(2));
    E w=divide(cas_pi(),L);
    int n=1;
    for(E p=right(coeff);p;p=right(right(p))) {
        E z=mul(mul(integer(n++),w),x);
        E a=left(p),b=left(right(p));
        y=add(y,add(mul(a,unary(COS,z)),mul(b,unary(SIN,z))));
    }
    return y;
}

E cas_inverse(const char *name,E *a,int n) {
    if(*name!='i') return 0;
    if(!strcmp(name,"idft")) return n==1?cas_idft(a[0]):fail("idft(list)");
    if(!strcmp(name,"ifourier"))
        return n==3?synthesize(a[0],a[1],a[2]):fail("ifourier(list,x,L)");
    bool ft=!strcmp(name,"ift");
    if(!ft && strcmp(name,"ilaplace")) return 0;
    if(n!=3 || op(a[1])!=VAR || op(a[2])!=VAR || a[1]==a[2] || depends(a[0],a[2]))
        return fail("Need F(w),w,x");
    if(contains_kind(a[0],INF)) return fail("Need finite operand");
    return ft?cas_ift(a[0],a[1],a[2]):cas_ilaplace(a[0],a[1],a[2]);
}
#endif
