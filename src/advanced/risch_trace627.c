/* Mirror two monic cubic traces at a finite real cut. Normalize their
   coefficients before checking the reflection, so a common scale on
   either rational function has no influence on the result. */
#include "qfield.h"
extern E cas_cubic_cut627(E,E,E,E);
static bool reflected(E a,E b,E scale,int first) {
    while(a && b) {
        if(op(left(a))!=NUM || op(left(b))!=NUM) return false;
        E t=mul(scale,left(a));
        if(op(t)!=NUM || (first>0?t:neg(t))!=left(b)) return false;
        a=right(a);b=right(b);first=-first;
    }
    return !a && !b;
}
E cas_trace_join627(E f) {
    E a=left(f),b=right(f),c;
    if(op(f)==ADD && op(b)==SUB) { c=right(b); b=left(b); }
    else if(op(f)==SUB && op(a)==ADD) { c=b; b=right(a); a=left(a); }
    else return 0;
    if(op(a)!=ROOTSUM || op(b)!=ROOTSUM || op(c)!=ROOTSUM ||
       right(a)!=right(c) || left(b)!=left(c) || op(left(c))!=NUM ||
       !contains_kind(left(a),VAR) || contains_kind(left(a),IMAG)) return 0;
    E p=left(right(a)),q=right(right(a)),u=left(right(b)),v=right(right(b));
    if(op(q)!=LIST || op(v)!=LIST || length(q)!=4 || length(v)!=4 ||
       op(p)!=LIST || op(u)!=LIST || length(p)>3 || !cas_exact_num(nth(q,3)) ||
       !cas_exact_num(nth(v,3))) return 0;
    E scale=divide(nth(v,3),nth(q,3));
    if(!cas_exact_num(scale) || !reflected(q,v,scale,-1) || !reflected(p,u,scale,1)) return 0;
    return cas_cubic_cut627(p,q,left(a),left(c));
}

/* Recognize a high orbit times a low-degree rational factor without
   searching for divisors among the roots of the orbit itself.
   Copy the two disjoint coefficient blocks only after checking every
   coefficient, including the gap between them. */
bool cas_orbit_factor627(const QPoly *q,QPoly *a,QPoly *b) {
    int n=q->d;
    if(n<5 || n>ROOT_DEG || !isint(q->c[n],1)) return false;
    for(int r=1;r<=4 && 2*r<n;r++) {
        int d=n-r;
        E c=q->c[r];
        if(isint(c,0)) continue;
        bool ok=true;
        for(int i=r+1;i<d;i++) if(!isint(q->c[i],0)) { ok=false;break; }
        if(!ok) continue;
        for(int i=0;i<r;i++)
            if(mul(c,q->c[d+i])!=q->c[i]) { ok=false;break; }
        if(!ok) continue;
        a->d=r;
        for(int i=0;i<=r;i++) a->c[i]=q->c[d+i];
        b->d=d;
        b->c[0]=c;
        for(int i=1;i<d;i++) b->c[i]=integer(0);
        b->c[d]=integer(1);
        return true;
    }
    return false;
}
