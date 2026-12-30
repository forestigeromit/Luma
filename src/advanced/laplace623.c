/* Unilateral transforms on the real axis, s>0. For t-h the positive
   and negative parts cannot be combined by the delay rule. */
#include "integrate.h"
#define O integer(1)
#define Z integer(0)
#define II node(IMAG,0,0)
extern E ray_note(E,E,E,E,int);

static int sign(E a) {
    if(op(a)==REAL) return (scalar(a)>0)-(scalar(a)<0);
    return cas_strict_sign(a);
}
static E split(E a,E lo,E zero,E hi) {
    int d=sign(a);
    return d<0?lo:d>0?hi:isint(a,0)?zero:
         piece(node(EQ,a,Z),zero,piece(node(LT,a,Z),lo,hi));
}
static E positive_sinc(E a,E s) {
    E p=divide(cas_pi(),integer(2));
    return piece(node(EQ,s,Z),split(a,neg(p),Z,p),unary(ATAN,divide(a,s)));
}

/* For S=sin(a(t-h))/(t-h), z=h(s+ia):
   exp(sh) L(S) = Im Ei(z)                  if h>0
                = Im Ei(z)+pi sign(a)       if h<0.
   The latter follows by the E1 tail on the other side of its cut.
   The real companion C is integrable only when h<0. */
static E shifted(E a,E h,E s,bool cosine) {
    E d=mul(s,h),e=unary(EXP,neg(d)),v=mul(II,mul(a,h));
    E p=unary(EINT,add(d,v)),m=unary(EINT,sub(d,v)),y;
    if(cosine) y=neg(divide(add(p,m),integer(2)));
    else {
        E j=divide(sub(p,m),cas_scale(2,II));
        E pi=cas_pi(),jump=split(a,neg(pi),Z,pi);
        y=split(h,add(j,jump),positive_sinc(a,s),j);
    }
    return ray_note(mul(e,y),s,a,h,cosine?-7:-6);
}

typedef struct { E arg,den,exp,c; int k; } Data;
static bool read(E f,E x,Data *d,bool inverted) {
    tick();
    int k=op(f);
    E u=left(f),v=right(f);
    if(k==MUL || k==DIV)
        return read(u,x,d,inverted) && read(v,x,d,inverted^(k==DIV));
    if(k==NEG) { d->c=neg(d->c); return read(u,x,d,inverted); }
    if(!depends(f,x)) {
        d->c=inverted?divide(d->c,f):mul(d->c,f);
        return true;
    }
    if(k==POW && isint(v,-1)) return read(u,x,d,!inverted);
    if(k==EXP && polynomial_order(u,x)==1) {
        d->exp=binary(inverted?SUB:ADD,d->exp,u);
        return true;
    }
    if(inverted && !d->den && polynomial_order(f,x)==1) {
        d->den=f;
        return true;
    }
    if(!inverted && !d->arg && (k==SIN || k==COS) && polynomial_order(u,x)==1) {
        d->arg=u; d->k=k;
        return true;
    }
    return false;
}
E cas_laplace623(E f,E x,E s) {
    if(op(f)==SQRT || (op(f)==POW && op(right(f))==NUM && !(den(right(f))&1))) {
        E u=left(f);
        if((op(u)==SIN || op(u)==COS) && polynomial_order(left(u),x)==1 &&
           !contains_kind(u,IMAG) && sign(diff(left(u),x)) &&
           !cas_sum_parameters(left(u),x)) return fail("Outside real domain");
        return 0;
    }
    if(!(contains_kind(f,SIN) || contains_kind(f,COS)) || contains_kind(f,IMAG)) return 0;
    Data d={0,0,Z,O,0};
    if(!read(f,x,&d,false) || !d.den || !d.arg) return 0;
    E b=diff(d.den,x),offset=subst(d.den,x,Z);
    if(!sign(b) || isint(offset,0)) return 0;
    E h=neg(divide(offset,b)),a=diff(d.arg,x),c=subst(d.arg,x,h);
    if(isint(a,0) || isint(h,0)) return 0;
    E C=unary(d.k,c),S=d.k==SIN?unary(COS,c):neg(unary(SIN,c));
    if(!isint(C,0) && sign(h)>=0) {
        if(sign(h)>0 && sign(C)) return fail("Laplace diverges");
        if(sign(h)>0 && !cas_sum_parameters(c,x) && op(c)==NUM && !isint(c,0))
            return fail("Laplace diverges");
        return 0;
    }
    E w=sub(s,diff(d.exp,x)),y=Z;
    if(!isint(S,0)) y=mul(S,shifted(a,h,w,false));
    if(!isint(C,0)) y=cas_add_mul(y,C,shifted(a,h,w,true));
    E weight=divide(mul(d.c,unary(EXP,subst(d.exp,x,Z))),b);
    return mul(weight,y);
}

static E sinc(E a,E u) {
    return piece(node(EQ,u,Z),a,divide(unary(SIN,mul(a,u)),u));
}
/* Ignore an explicitly supplied value at a single point of the
   boundary. A piece on an interval must not be discarded. */
static E ordinary(E f,E s) {
    if(op(f)!=PIECE) return f;
    E cond=left(f),p=right(f);
    if(op(cond)!=EQ && op(cond)!=NE) return f;
    E d=sub(left(cond),right(cond));
    if(polynomial_order(d,s)!=1 || !sign(diff(d,s))) return f;
    return op(cond)==EQ?right(p):left(p);
}

/* Also read the displayed conjugate pair. Verify both arguments,
   the real multiplier and the branch correction against the formula
   reconstructed from their coefficients. */
static E restored(E f,E s,E t) {
    if(op(f)!=MUL || op(left(f))!=EXP) return 0;
    E j=right(f);
    if(op(j)==ADD || op(j)==SUB) j=left(j);
    if(op(j)!=DIV || right(j)!=cas_scale(2,II) || op(left(j))!=SUB) return 0;
    E p=left(left(j)),m=right(left(j));
    if(op(p)!=EINT || op(m)!=EINT) return 0;
    E temp=var('~'),a=subst(left(p),II,temp);
    if(polynomial_order(a,temp)!=1) return 0;
    E v=diff(a,temp),d=subst(a,temp,Z);
    if(depends(v,s) || polynomial_order(d,s)!=1 || contains_kind(d,IMAG)) return 0;
    E h=diff(d,s);
    if(!sign(h)) return 0;
    E w,b=divide(v,h);
    if(!isint(subst(d,s,Z),0)) w=add(s,divide(subst(d,s,Z),h));
    else w=s;
    E check=shifted(b,h,w,false);
    if(left(check)!=f) return 0;
    return mul(unary(EXP,neg(mul(subst(w,s,Z),t))),sinc(b,sub(t,h)));
}
static E invert(E f,E s,E t,int depth) {
    if(depth>12) return 0;
    f=ordinary(f,s);
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==NEG) {
        E v=invert(a,s,t,depth+1);
        return v?neg(v):0;
    }
    if(k==MUL && op(a)==EXP && polynomial_order(left(a),s)==1) {
        E r=restored(f,s,t);
        if(r) return r;
        E delay=neg(diff(left(a),s));
        if(sign(delay)>0 && op(ordinary(b,s))==ATAN) {
            E x=sub(t,delay),y=invert(b,s,x,depth+1);
            if(y) return mul(unary(EXP,subst(left(a),s,Z)),mul(cas_signal(STEP,x,0),y));
        }
    }
    if(k==MUL || k==DIV) {
        if(k==MUL && !depends(a,s)) { E v=a;a=b;b=v; }
        if(!depends(b,s)) {
            E y=invert(a,s,t,depth+1);
            return y?binary(k,y,b):0;
        }
    }
    if(k==RAY_VALUE) {
        E pair=left(b),info=right(b);
        int j=num(right(info));
        if(j!=-6 && j!=-7) return 0;
        E w=left(pair),rate=right(pair),h=left(info);
        if(depends(rate,s) || depends(h,s) || polynomial_order(w,s)!=1 ||
           !isint(diff(w,s),1)) return 0;
        E u=sub(t,h),phase=mul(rate,u);
        E v=j==-6?sinc(rate,u):divide(unary(COS,phase),u);
        return mul(unary(EXP,neg(mul(subst(w,s,Z),t))),v);
    }
    if(k!=ATAN || op(a)!=DIV || depends(left(a),s)) return 0;
    E d=right(a);
    if(polynomial_order(d,s)!=1 || contains_kind(a,IMAG)) return 0;
    E m=diff(d,s);
    if(!sign(m)) return 0;
    E y=sinc(divide(left(a),m),t);
    return mul(unary(EXP,neg(mul(divide(subst(d,s,Z),m),t))),y);
}
E cas_invlap623(E f,E s,E t) { return invert(f,s,t,0); }
