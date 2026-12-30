/* Delay a long Taylor polynomial only inside the arithmetic operand of
   a limit. Never expose a truncated jet as a polynomial or a saved Ans. */
#include "qfield.h"
extern E cas_composite710(E,E,E,int,int *);
static E restore(E f) {
    if(!contains_kind(f,TAYLOR710)) return f;
    tick();
    E a=left(f),b=right(f);
    if(op(f)==TAYLOR710) {
        E v=right(b);
        return cas_series("taylor",(E[]){a,left(b),left(v),right(v)},4);
    }
    E l=restore(a),r=b?restore(b):0;
    return r?binary(op(f),l,r):unary(op(f),l);
}
static E jet_remainder(E f,E x,E point,int side) {
    E top=op(f)==DIV?left(f):f,den=op(f)==DIV?right(f):integer(1);
    if(op(top)!=SUB) return 0;
    bool reverse=op(left(top))==TAYLOR710;
    E t=reverse?left(top):right(top),body=reverse?right(top):left(top);
    if(op(t)!=TAYLOR710 || left(t)!=body) return 0;
    E spec=right(t),p=right(spec);
    if(left(spec)!=x || left(p)!=point) return 0;
    E h=sub(x,point);
    int m=0;
    if(den==h) m=1;
    else if(op(den)==POW && left(den)==h && cas_exact_den(right(den))==1)
        m=num(right(den));
    else if(!isint(den,1)) return 0;
    int order;
    E c=cas_composite710(body,x,point,num(right(p)),&order);
    if(!c) return 0;
    if(order>m) return integer(0);
    if(order==m) return reverse?neg(c):c;
    int sign=cas_strict_sign(c);
    if(!sign) {
        double u=numeric(c,0,0);
        if(!isfinite(u) || !u) return 0;
        sign=u<0?-1:1;
    }
    if(reverse) sign=-sign;
    if((m-order)&1) {
        if(!side) return fail("Unequal limits");
        if(side<0) sign=-sign;
    }
    E inf=node(INF,0,0);
    return sign>0?inf:neg(inf);
}
E cas_tail_jet710(E *a,int n) {
    if((n==3 || n==4) && op(a[1])==VAR && (n==3 || isint(a[3],1) || isint(a[3],-1))) {
        E y=jet_remainder(a[0],a[1],a[2],n==3?0:num(a[3]));
        if(y) return y;
    }
    a[0]=restore(a[0]);
    return 0;
}
