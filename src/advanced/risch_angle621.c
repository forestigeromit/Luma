/* Recover a short real primitive on each open component of the
   original domain. Work on indefinite integrals only. Leave endpoint
   comparisons to the integration engine with its original constants. */
#include "integrate.h"

#define Z integer(0)
#define O integer(1)
static bool zero(E f) { return isint(f,0); }
static E ifzero(E a,E yes,E no) {
    return cas_strict_sign(a)?no:piece(node(EQ,a,Z),yes,no);
}

/* On collapse of (b x^n + c)^m integrate the original numerator as
   a Laurent polynomial. The two coefficients can vanish independently. */
static E laurent(E *p,int d,E x,E scale,int m,int shift) {
    E y=Z;
    for(int i=0;i<=d;i++) if(!zero(p[i])) {
        int k=i+1-shift;
        E t=k>0?divide(cas_pow_int(x,k),integer(k)):
            !k?cas_log_abs(x):neg(divide(O,cas_scale(-k,cas_pow_int(x,-k))));
        y=cas_add_mul(y,p[i],t);
    }
    return divide(y,cas_pow_int(scale,m));
}
static E binomial(E p,E q,E x,E y,E extra) {
    int m=1;
    if(op(q)==POW && cas_exact_den(right(q))==1) {
        m=num(right(q)); q=left(q);
    }
    if(m<1 || m>16 || (op(q)!=ADD && op(q)!=SUB)) return 0;
    int n=polynomial_order(q,x),d=polynomial_order(p,x);
    if(n<2 || n>ROOT_DEG || d<0 || d>ROOT_DEG) return 0;
    E *a=cas_dense_poly(q,x,&n);
    if(n<2 || zero(a[0]) || zero(a[n])) return 0;
    for(int i=1;i<n;i++) if(!zero(a[i])) return 0;
    E b=a[n],c=a[0];
    bool bz=!cas_strict_sign(b),cz=!cas_strict_sign(c);
    if(!bz && (!cz || (m==1 && op(y)==ROOTSUM))) return 0;
    E offset=Z;
    if(extra) {
        int j=polynomial_order(extra,x);
        if(j<0 || j>ROOT_DEG) return 0;
        E *s=cas_dense_poly(extra,x,&j);
        offset=laurent(s,j,x,O,1,0);
    }
    /* Some base integrations already split off b=0 but did not
       distinguish the simultaneous b=c=0 case. Replace that row. */
    if(op(y)==PIECE && op(left(y))==EQ && left(left(y))==b && zero(right(left(y)))) {
        if(!bz || !cz) return 0;
        y=right(right(y));
    } else if(op(y)==PIECE) return 0;
    E *r=cas_dense_poly(p,x,&d);
    /* Normalize the trace only within the b!=0 branch. Now its
       real root pattern is determined by the sign of c/b alone. */
    if(bz && m==1 && !extra && op(y)==ROOTSUM && left(y)==x && d<n && n<=10) {
        E *norm=scratch((n+1)*sizeof(E));
        for(int j=0;j<=n;j++) norm[j]=j==0?divide(c,b):j==n?O:Z;
        E coeff=list(norm,n+1);
        for(int j=0;j<=d;j++) norm[j]=divide(r[j],b);
        y=node(ROOTSUM,x,node(PAIR,list(norm,d+1),coeff));
    }
    if(cz) y=ifzero(c,add(offset,laurent(r,d,x,b,m,n*m)),y);
    if(bz) {
        E v=add(offset,laurent(r,d,x,c,m,0));
        y=ifzero(b,ifzero(c,node(NO_REAL,0,0),v),y);
    }
    return y;
}

/* p/(b exp(u)+c), with u' a nonzero constant. No division by b
   is introduced in the regular branch, even for b=0. */
static E exponential(E p,E q,E x) {
    if(depends(p,x) || (op(q)!=ADD && op(q)!=SUB)) return 0;
    E v=left(q),c=right(q);
    bool reverse=depends(c,x);
    if(reverse) { E t=v; v=c; c=t; }
    if(depends(c,x) || zero(c)) return 0;
    E b=O;
    if(op(v)==MUL) {
        b=left(v); v=right(v);
        if(depends(b,x)) { E t=b; b=v; v=t; }
    } else if(op(v)==NEG) { b=integer(-1); v=left(v); }
    if(op(v)!=EXP || depends(b,x) || zero(b)) return 0;
    if(op(q)==SUB) { if(reverse) b=neg(b); else c=neg(c); }
    E u=left(v),k=diff(u,x);
    if(depends(k,x) || !cas_strict_sign(k)) return 0;
    E regular=divide(mul(p,sub(x,divide(cas_log_abs(q),k))),c);
    if(cas_strict_sign(c)) return regular;
    E special=neg(divide(mul(p,unary(EXP,neg(u))),mul(b,k)));
    return ifzero(c,ifzero(b,node(NO_REAL,0,0),special),regular);
}
static E square_base(E f) {
    if(op(f)==POW && isint(right(f),2)) return left(f);
    if(op(f)==NUM) {
        if(num(f)<=0) return 0;
        E r=unary(SQRT,f);
        return op(r)==NUM?r:0;
    }
    if(op(f)!=MUL) return 0;
    E a=square_base(left(f)),b=square_base(right(f));
    return a && b?mul(a,b):0;
}

/* d atan(u/v)=(v du-u dv)/(u^2+v^2). Use only v constant
   or v=x (so a jump is never introduced inside an open interval
   when x=0 belongs to it). Every proposed numerator is proved
   exactly in the formal rational field before acceptance. */
extern bool cas_formal_equal621(E,E);
static E angle(E p,E q,E x) {
    E terms[4],sign[4];
    int n=0;
    while((op(q)==ADD || op(q)==SUB) && n<3) {
        sign[n]=integer(op(q)==ADD?1:-1); terms[n++]=right(q); q=left(q);
    }
    sign[n]=O; terms[n++]=q;
    if(n!=2 && n!=4) return 0;
    E u=0,v=0;
    if(n==2) {
        if(!isint(sign[0],1)) return 0;
        u=square_base(terms[0]); v=square_base(terms[1]);
        if(!u || !v) return 0;
        if(!depends(u,x) || u==x) { E t=u; u=v; v=t; }
    } else {
        E a=0,b=0,t=0;
        for(int i=0;i<4;i++) {
            E r=isint(sign[i],1)?square_base(terms[i]):0;
            if(!r) {
                if(t) return 0;
                t=mul(sign[i],terms[i]);
            } else if(!depends(r,x)) v=r;
            else if(!a) a=r;
            else b=r;
        }
        if(!t || !a || !b || !v) return 0;
        E ab=cas_scale(2,mul(a,b));
        if(cas_formal_equal621(sub(t,ab),x)) u=add(a,b);
        else if(cas_formal_equal621(add(t,ab),x)) u=sub(a,b);
        else return 0;
    }
    if(!depends(u,x) || (v!=x && op(v)!=NUM)) return 0;
    if(v==x) {
        /* Only use this chart if the denominator also vanishes at 0. */
        if((op(u)!=SIN && op(u)!=SINH) || left(u)!=x) return 0;
    }
    E du=diff(u,x),w=sub(mul(v,du),mul(u,diff(v,x)));
    if(zero(w)) return 0;
    E constant=op(v)==NUM?v:O;
    E factor=O;
    if(op(p)==MUL && op(left(p))==NUM) { factor=left(p); p=right(p); }
    E k=constant;
    if(op(u)==MUL && op(left(u))==NUM) k=mul(k,left(u));
    E base=mul(k,p),res=0;
    if(cas_formal_equal621(sub(base,w),x)) res=O;
    else if(cas_formal_equal621(add(base,w),x)) res=integer(-1);
    else if(isint(v,1) && isint(k,1) && cas_formal_equal621(sub(p,mul(w,add(O,u))),x))
        return mul(factor,add(unary(ATAN,u),mul(rat(1,2),cas_log_abs(add(O,cas_pow_int(u,2))))));
    if(!res) return 0;
    return mul(divide(mul(res,factor),k),unary(ATAN,divide(u,v)));
}
E cas_short_primitive621(E f,E x,E y) {
    if(op(x)!=VAR || scratch_available()<4800 || contains_kind(f,REAL) ||
       contains_kind(f,IMAG)) return y;
    E extra=0;
    bool minus=false;
    if(op(f)==ADD || op(f)==SUB) {
        E a=left(f),b=right(f);
        if(op(a)==DIV && op(f)==ADD) { extra=b; f=a; }
        else if(op(b)==DIV) { extra=a; minus=op(f)==SUB; f=b; }
        else return y;
    }
    E p=left(f),q=right(f);
    if(op(f)==MUL) {
        if(op(q)==DIV && isint(left(q),1)) q=right(q);
        else if(op(p)==DIV && isint(left(p),1)) { E t=p; p=q; q=right(t); }
        else return y;
    } else if(op(f)!=DIV) return y;
    CasCheckpoint check=cas_checkpoint();
    E r=0;
    if(!extra && op(y)!=PIECE && contains_kind(q,EXP)) r=exponential(p,q,x);
    if(!r && (op(q)==POW || op(y)==PIECE || (op(y)==ROOTSUM && contains_kind(right(y),VAR))))
        r=binomial(minus?neg(p):p,q,x,y,extra);
    if(!r && !extra && op(y)!=PIECE && scratch_available()>6800 && (contains_kind(q,SIN) || contains_kind(q,COS) ||
       contains_kind(q,LOG) || contains_kind(q,ATAN) || contains_kind(q,SINH) || contains_kind(q,COSH)))
        r=angle(p,q,x);
    if(!r && !extra && (contains_kind(y,ROOTSUM) || contains_kind(y,POLE_TRACE))) {
        extern E risch_conjugate730(E,E);
        cas_rewind(check.mem,check.pool);
        r=risch_conjugate730(f,x);
    }
    scratch_release(check.mem);
    if(r) return retain_expr(check.pool,r);
    rewind_pool(check.pool);
    return y;
}
