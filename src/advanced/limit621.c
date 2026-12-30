/* Directed real limits at t -> 0+. The phases below are poles of
   rational functions. A phase with a nonzero pole coefficient reaches
   every sufficiently distant turn on each such real half-interval. */
#include "qfield.h"

static E z(void) { return integer(0); }
static E o(void) { return integer(1); }
static bool zero(E f) { return isint(f,0); }

/* The sign and order of a nonzero rational function are exact. A
   returned zero sign means the rational function is identically zero. */
typedef struct { int order,sign; } Germ;
static __attribute__((noinline)) bool rational(E f,E x,Germ *v) {
    QFrac q;
    if(!qf_read(f,x,&q) || qp_zero(&q.q)) return false;
    if(qp_zero(&q.p)) { *v=(Germ){0}; return true; }
    int i=0,j=0;
    while(i<q.p.d && zero(q.p.c[i])) i++;
    while(j<q.q.d && zero(q.q.c[j])) j++;
    *v=(Germ){i-j,(num(q.p.c[i])<0)==(num(q.q.c[j])<0)?1:-1};
    return true;
}

/* Only quantities finite for every assignment may be moved through
   a conditional limit. In particular a parameter in a denominator
   is not assumed invertible. */
static bool everywhere(E f,E x) {
    tick();
    int k=op(f);
    if(k<ADD) return (k==NUM || k==PI || k==EULER || (k==VAR && f!=x));
    E a=left(f),b=right(f);
    if(k==ADD || k==SUB || k==MUL) return everywhere(a,x) && everywhere(b,x);
    if(k==DIV) return everywhere(a,x) && everywhere(b,x) && cas_strict_sign(b);
    if(k==POW) return cas_exact_den(b)==1 && num(b)>0 && everywhere(a,x);
    if(k==NEG || k==ABS || k==SIN || k==COS || k==ATAN || k==TANH)
        return everywhere(a,x);
    return k==SQRT && op(a)==NUM && num(a)>0;
}
static bool param(E f,E x) {
    tick();
    int k=op(f);
    if(k<ADD) return k==VAR && f!=x;
    if(k>ABS) return false;
    return param(left(f),x) || (right(f) && param(right(f),x));
}

/* f=s*u+b. The scale and shift may contain letters; u will be
   required to admit a pole certificate independently of them. */
typedef struct { E s,b; } Affine;
static E strip(E f,E x,Affine *a) {
    a->s=o(); a->b=z();
    for(int i=0;i<20;i++) {
        int k=op(f);
        E u=left(f),v=right(f);
        if(k==NEG) { f=u; a->s=neg(a->s); continue; }
        if(k<ADD || k>DIV) break;
        if((k==MUL || k==ADD) && !depends(u,x)) { E swap=u; u=v; v=swap; }
        if(k==DIV && !isint(u,1) && !depends(u,x) && everywhere(u,x) && depends(v,x)) {
            a->s=mul(a->s,u);
            f=node(DIV,o(),v);
            continue;
        }
        if(k==SUB && !depends(u,x) && everywhere(u,x)) {
            a->b=cas_add_mul(a->b,a->s,u);
            a->s=neg(a->s); f=v; continue;
        }
        if(!depends(v,x) && everywhere(v,x) && (k!=DIV || cas_strict_sign(v))) {
            if(k==MUL) a->s=mul(a->s,v);
            else if(k==DIV) a->s=divide(a->s,v);
            else a->b=cas_add_mul(a->b,a->s,k==ADD?v:neg(v));
            f=u;
            continue;
        }
        break;
    }
    return f;
}
static E test(E s,E at_zero,E away) {
    if(zero(s)) return at_zero;
    if(op(s)==NEG) s=left(s);
    if(op(s)==MUL && cas_strict_sign(left(s))) s=right(s);
    if(op(s)==MUL && cas_strict_sign(right(s))) s=left(s);
    if(cas_strict_sign(s)) return away;
    return piece(node(EQ,s,z()),at_zero,away);
}
static E scaled(Affine a,E v) { return cas_add_mul(a.b,a.s,v); }
static E no(void) { return node(DIVERGES,0,0); }

static bool wave(E f) { return op(f)==SIN || op(f)==COS; }
static bool phase(E f,E x,Affine *a,int *order) {
    Germ g;
    E u=strip(f,x,a);
    if(!rational(u,x,&g) || g.order>=0 || !g.sign) return false;
    *order=g.order;
    return true;
}
/* If two pole orders differ, the faster phase sweeps a full turn
   over intervals where the slower one changes by o(1), precluding
   cancellation. This also holds with either wave absent. */
static E waves(E f,E x,Affine out) {
    int k=op(f);
    bool pair=k==ADD || k==SUB;
    E l=pair?left(f):f,r=pair?right(f):0;
    if(!wave(l) || (pair && !wave(r))) return 0;
    int n,m;
    Affine a,b;
    if(!phase(left(l),x,&a,&n)) return 0;
    E at=unary(op(l),a.b);
    if(pair) {
        if(!phase(left(r),x,&b,&m) || n==m) return 0;
        at=binary(k,at,unary(op(r),b.b));
    }
    E y=scaled(out,at);
    if(pair) {
        /* Negating the local coordinate can turn an addition into
           a reversed subtraction. Keep both side conditions in the
           same order, independent of the order of the operands. */
        if(n<m) { E t=a.s; a.s=b.s; b.s=t; }
        y=test(b.s,y,no());
    }
    return test(out.s,out.b,test(a.s,y,no()));
}
static E monotone(E f,E x,Affine out) {
    int k=op(f);
    if(k!=ATAN && k!=TANH && k!=EXP) return 0;
    int n;
    E a=left(f);
    Affine p;
    E u=strip(a,x,&p);
    if(wave(u)) {
        Affine b;
        if(!phase(left(u),x,&b,&n)) return 0;
        E v=unary(k,scaled(p,unary(op(u),b.b)));
        E y=test(b.s,scaled(out,v),no());
        return test(out.s,out.b,test(p.s,scaled(out,unary(k,p.b)),y));
    }
    if(k==EXP) return 0;
    /* Pull the constant out of the rational pole in c*R*(2+sin R).
       Preserve the sign of the entire oscillatory factor. */
    if(op(u)==MUL) {
        E l=left(u),r=right(u);
        if(contains_kind(l,SIN) || contains_kind(l,COS)) { E t=l; l=r; r=t; }
        Affine h;
        E v=strip(l,x,&h);
        if(zero(h.b)) { p.s=mul(p.s,h.s); u=mul(v,r); }
    }
    Germ g;
    int s=0;
    if(rational(u,x,&g)) {
        if(g.order<0) s=g.sign;
    } else {
        extern int limit_signed_pole621(E,E);
        s=limit_signed_pole621(u,x);
    }
    if(!s) return 0;
    E sign=p.s;
    if(op(sign)==NEG) { sign=left(sign); s=-s; }
    E v=k==ATAN?divide(cas_pi(),integer(2)):o();
    Affine tail=out;
    if(k==ATAN && cas_degrees() && tail.s==divide(integer(180),cas_pi())) {
        tail.s=o();
        v=integer(90);
    }
    if(s<0) v=neg(v);
    return test(sign,scaled(out,unary(k,p.b)),
                piece(node(GT,sign,z()),scaled(tail,v),scaled(tail,neg(v))));
}

/* Substitution on the negative side can reorder d+(-v) into d-v. */
static E gap_of(E u,E v) {
    if(op(u)==SUB && op(v)==NEG && right(u)==left(v)) return left(u);
    return sub(u,v);
}
/* Products with the same unbounded exponential scale can leave
   a bounded but oscillating ratio after the scales cancel. */
static E parameter(E f,E x) {
    Affine out;
    E u=strip(f,x,&out);
    if(op(u)==DIV && op(right(u))==EXP) {
        Affine h;
        E a=strip(left(u),x,&h);
        if(!zero(h.b) || op(a)!=EXP) return 0;
        E base=left(right(u));
        Germ g;
        if(!rational(base,x,&g)) return 0;
        out.s=mul(h.s,out.s);
        u=unary(EXP,gap_of(left(a),base));
    }
    E y=waves(u,x,out);
    if(!y) y=monotone(u,x,out);
    if(y && op(y)==DIVERGES) return fail("No limit");
    return y;
}

/* Y=sin(P) or cos(P) with P divergent. A product A(t)*exp(H(t))*Y
   has one recurring zero and two recurrences with opposite signs. */
typedef struct { E h; int order; bool wave; } Factor;
static bool factor(E f,E x,Factor *v,int sign,bool allow_wave,int depth) {
    tick();
    if(!depth) return false;
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==NEG) return factor(a,x,v,sign,allow_wave,depth-1);
    if(k==MUL || k==DIV)
        return factor(a,x,v,sign,allow_wave,depth-1) &&
               factor(b,x,v,k==MUL?sign:-sign,allow_wave,depth-1);
    Germ g;
    if(k==EXP) {
        if(!rational(a,x,&g)) return false;
        v->h=binary(sign>0?ADD:SUB,v->h,a);
    } else if(wave(f)) {
        if(!allow_wave || sign<0 || v->wave || !rational(a,x,&g) || g.order>=0) return false;
        v->wave=true;
    } else {
        if(!rational(f,x,&g) || !g.sign) return false;
        v->order+=sign*g.order;
    }
    return true;
}
static E difference(E f,E x,Factor *v,int depth) {
    if(!depth) return 0;
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==NEG) return difference(a,x,v,depth-1);
    if(k==MUL || k==DIV) {
        if(k==MUL && (contains_kind(b,SINH) || contains_kind(b,COSH) ||
                      contains_kind(b,TANH))) { E h=a; a=b; b=h; }
        if(!factor(b,x,v,k==MUL?1:-1,false,12)) return 0;
        return difference(a,x,v,depth-1);
    }
    if(k!=SUB || op(a)!=op(b) || op(a)<SINH || op(a)>TANH) return 0;
    return f;
}
/* For a bounded drift d and v -> +/- infinity the magnitude of
     H(v+d)-H(v)
   lies between positive constant multiples of |d| exp(k |v|).
   This follows by the mean value theorem, with k=1 for sinh/cosh,
   k=-2 for tanh. Bounds prove decay; exact recurrences disprove
   even an infinite limit at critical or larger scales. */
static E hyper(E f,E x) {
    Factor outer={z(),0,false},gap=outer;
    E d=difference(f,x,&outer,12);
    if(!d) return 0;
    E u=left(left(d)),v=left(right(d));
    Germ g,drift;
    if(contains_kind(v,SIN) || contains_kind(v,COS)) { E t=u; u=v; v=t; }
    if(!rational(v,x,&g) || g.order>=0) return 0;
    if(!factor(gap_of(u,v),x,&gap,1,true,14) || !gap.wave ||
       !rational(gap.h,x,&drift)) return 0;
    if(drift.order<0?drift.sign>0:gap.order<0) return 0;
    int k=op(left(d))==TANH?-2:1;
    E h=add(add(gap.h,outer.h),cas_scale(k*g.sign,v));
    if(!rational(h,x,&g)) return 0;
    if(g.order<0?g.sign<0:gap.order+outer.order>0) return z();
    return fail("No limit");
}
E limit_hyper621(E f,E x) {
    if((!contains_kind(f,SINH) && !contains_kind(f,COSH) && !contains_kind(f,TANH)) ||
       (!contains_kind(f,SIN) && !contains_kind(f,COS))) return 0;
    CasCheckpoint c=cas_checkpoint();
    E y=hyper(f,x);
    scratch_release(c.mem);
    return retain_expr(c.pool,y);
}
/* By the recurrence of Gamma, the negative half-integer values tend
   to zero, while values arbitrarily close to the simple poles are
   unbounded. A rational argument tending to -infinity reaches both
   sequences. The conclusion also holds for |Gamma| and nonzero
   integral powers, including reciprocals, but not general ratios. */
static E gamma_tail(E f,E x) {
    for(int i=0;i<8;i++) {
        int k=op(f);
        if(k==ABS || k==NEG || (k==POW && cas_exact_den(right(f))==1 && num(right(f))))
            f=left(f);
        else if(k==DIV && op(left(f))==NUM && num(left(f))) f=right(f);
        else break;
    }
    Germ g;
    if(op(f)==GAMMA_FN && rational(left(f),x,&g) && g.order<0 && g.sign<0)
        return fail("No limit");
    return 0;
}
/* For z=(p+i*q)R, q!=0, and R a real rational pole, both |sin z|
   and |cos z| are asymptotic to exp(|qR|)/2. So is the magnitude
   of any real affine image up to the nonzero constant multiplier.
   A real exponent S -> -infinity gives zero. For S -> +infinity
   and p!=0, take the part of each turn with base argument between
   pi/4 and 3*pi/4. On these arcs S changes by a relative o(1)
   (R and S have poles); the continuous principal argument times S
   crosses arbitrarily many multiples of pi. Both real signs recur
   with divergent magnitude, ruling out either signed infinity.
   For pure imaginary phase sin is vertical and cos is positive. */
static E complex_power(E f,E x) {
    Germ s,g;
    if(!rational(right(f),x,&s) || s.order>=0) return 0;
    Affine a;
    E w=strip(left(f),x,&a);
    int sign=cas_strict_sign(a.s);
    if(!sign || !wave(w)) return 0;
    E z=left(w);
    if(op(z)==NEG) {
        if(op(w)==SIN) sign=-sign;
        z=left(z);
    }
    int k=op(z);
    if(k!=MUL && k!=DIV) return 0;
    E l=left(z),r=right(z);
    if(k==MUL && contains_kind(r,IMAG)) { E t=l; l=r; r=t; }
    bool rotates;
    extern bool limit_imaginary621(E,bool *);
    if(!limit_imaginary621(l,&rotates) || !rational(r,x,&g) || !g.sign ||
       (k==MUL?g.order>=0:g.order<=0)) return 0;
    if(!rotates && op(w)==COS) {
        if(sign<0) return 0;
        return s.sign<0?integer(0):node(INF,0,0);
    }
    return s.sign<0?integer(0):fail("No limit");
}
E limit_tail621(E f,E x) {
    bool gamma=contains_kind(f,GAMMA_FN);
    bool mixed=op(f)==POW && contains_kind(left(f),IMAG);
    if(!gamma && !mixed && !param(f,x)) return 0;
    CasCheckpoint c=cas_checkpoint();
    E y=gamma?gamma_tail(f,x):mixed?complex_power(f,x):parameter(f,x);
    scratch_release(c.mem);
    return retain_expr(c.pool,y);
}
