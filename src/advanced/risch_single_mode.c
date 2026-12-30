/* A single upper circular mode. Work on a common regular real germ.
   Let K be the algebraic field of that germ, P nonconstant in K,
   T=exp(P), F=A*T+B+sum c_j log C_j, A nonzero, B real algebraic.
   The c_j are real constants; the actual logarithm branches only
   affect the multiplicative constant in Z=exp(iF).

   A nonzero multiple of dP cannot be a logarithmic derivative in K
   or in a finite extension: it has a pole of order >=2. Thus T is
   transcendental, no nonmonomial irreducible in K[T] divides its
   derivative, and H=dA+A dP is nonzero. Likewise Z is transcendental
   over K(T): dlog Z has T-degree one, whereas dlog of a rational
   function has degree at most zero (take norms in finite extensions).

   For a nonzero algebraic multiple of sin F or cos F, projection onto
   Z in Liouville's equation after trace requires
       dY + i*(T H + dB + sum c_j dlog C_j)*Y = W dx, W nonzero in K.
   A pole of Y in T away from zero would grow under differentiation,
   so Y is Laurent. Its highest exponent is -1 by H!=0. At its lowest
   exponent m<=-1, the coefficient equation makes d(mP+iB) a sum
   of logarithmic differentials. This is impossible: mP+iB is
   nonconstant on the real germ and has a pole on the complete curve. */
#include "qfield.h"

extern bool risch_interior(E,E,E);

/* Strict local signs. Zero denotes a failed certificate, including a
   zero at the sample point. Never evaluate huge powers or compare two
   floating approximations. For opposed signs compare exact squares,
   or compare a power with 1 directly at a rational base. */
static int sign_at(E f,E x,E t) {
    tick();
    if(f==x) f=t;
    int k=op(f);
    if(k==NUM) return (num(f)>0)-(num(f)<0);
    if(k!=ADD && k!=SUB && k!=MUL && k!=DIV && k!=NEG &&
       k!=POW && k!=SQRT && k!=ABS) return 0;
    E a=left(f),b=right(f);
    int s=sign_at(a,x,t);
    if(!s || k==NEG) return -s;
    if(k==SQRT) return s>0;
    if(k==ABS) return 1;
    if(k==POW) {
        if(op(b)!=NUM || (s<0 && !(den(b)%2))) return 0;
        return num(b)%2?s:1;
    }
    int r=sign_at(b,x,t);
    if(!r) return 0;
    if(k==MUL || k==DIV) return s*r;
    if(k==SUB) r=-r;
    if(s==r) return s;
    if(a==x) a=t;
    if(b==x) b=t;
    if(op(a)==NUM && op(b)==NUM) {
        int64_t d=(int64_t)num(a)*den(b)+(k==ADD?1:-1)*(int64_t)num(b)*den(a);
        return (d>0)-(d<0);
    }
    if(op(b)==POW) { E c=a;a=b;b=c;s=r; }
    if(op(a)==POW && left(a)==x && (isint(b,1) || isint(b,-1))) {
        int d=(num(t)<0?-num(t):num(t))-den(t);
        return s*((d>0)-(d<0))*((num(right(a))>0)-(num(right(a))<0));
    }
    int dummy;
    E p=cas_cut_square(a,&dummy),q=cas_cut_square(b,&dummy);
    if(!p || !q) return 0;
    int64_t d=(int64_t)num(p)*den(q)-(int64_t)num(q)*den(p);
    return s*((d>0)-(d<0));
}

/* Rational functions and their individual nonzero rational powers
   cannot be constant (or vanish) on just one open real branch. */
static __attribute__((noinline)) bool regular(E f,E x,E t,bool varying) {
    if(!sign_at(f,x,t)) return false;
    while(op(f)==SQRT || op(f)==ABS ||
          (op(f)==POW && op(right(f))==NUM && num(right(f)))) f=left(f);
    if(f==x) return true;
    QFrac q;
    return qf_read(f,x,&q) && !qp_zero(&q.p) && (!varying || q.p.d || q.q.d);
}

static bool phase(E f,E x,E t,bool *seen) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==EXP) {
        if(*seen) return false;
        *seen=true;
        return regular(a,x,t,true);
    }
    if(k==LOG) return sign_at(a,x,t)>0;
    if(k==NEG) return phase(a,x,t,seen);
    if(k==ADD || k==SUB) return phase(a,x,t,seen) && phase(b,x,t,seen);
    if(k==MUL || k==DIV) {
        if(k==MUL && (op(a)==NUM || op(b)==EXP)) { E c=a;a=b;b=c; }
        if(op(b)==NUM && num(b)) return phase(a,x,t,seen);
        if(op(a)==EXP) return regular(b,x,t,false) && phase(a,x,t,seen);
    }
    return sign_at(f,x,t)!=0;
}

static bool mode(E f,E x,E t) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==SIN || k==COS) {
        bool seen=false;
        return phase(a,x,t,&seen) && seen;
    }
    if(k==NEG) return mode(a,x,t);
    if(k==MUL || k==DIV)
        return (regular(b,x,t,false) && mode(a,x,t)) ||
               (k==MUL && regular(a,x,t,false) && mode(b,x,t));
    return false;
}

/* For a rational logarithm split x dlog(P/Q) before combining
   denominators. The proper part (x P' - degree(P) P)/P is a real
   RootSum when P is squarefree. This avoids constructing P*Q or
   a polynomial in the residues. Keep the original real logarithm
   and its domain, even when both numerator and denominator are <0. */
static E proper(const QPoly *p,E x) {
    if(!p->d) return integer(0);
    QPoly r;
    qp_set(&r,integer(0));
    for(int i=0;i<p->d;i++) {
        E a=mul(integer(i-p->d),p->c[i]);
        if(op(a)!=NUM) return 0;
        if(!isint(a,0)) r.d=i;
        r.c[i]=a;
    }
    if(qp_zero(&r)) return integer(0);
    if(p->d==1) {
        E a=divide(r.c[0],p->c[1]);
        return op(a)==NUM?mul(a,cas_log_abs(qp_expr(p,x))):0;
    }
    if(!squarefree_mod(p->c,p->d)) return 0;
    return root_log_sum(list(r.c,r.d+1),list(p->c,p->d+1),x);
}

extern bool risch_log_witness(E,E,E,E);
static __attribute__((noinline)) E rational_case(E f,E x,E lo,E hi) {
    E u=left(f);
    QFrac q;
    if(!qf_read(u,x,&q)) {
        /* An unexpanded positive power can exceed the polynomial
           budget even if its rational base vanishes identically. */
        if(op(f)!=SQRT || op(u)!=MUL) return 0;
        bool zero=false;
        for(int i=0;i<2;i++) {
            E a=i?left(u):right(u),b=right(a);
            if(op(a)==POW && cas_exact_den(b)==1 && num(b)>0) a=left(a);
            if(!qf_read(a,x,&q)) return 0;
            zero|=qp_zero(&q.p);
        }
        return zero?integer(0):0;
    }
    if(op(f)==SQRT) return qp_zero(&q.p)?integer(0):0;
    if(qp_zero(&q.p) || !risch_log_witness(f,x,lo,hi)) return 0;
    E p=proper(&q.p,x),d=proper(&q.q,x);
    if(!p || !d) return 0;
    return add(mul(x,add(f,integer(q.q.d-q.p.d))),sub(d,p));
}

static bool exponential(E f) {
    tick();
    int k=op(f);
    if(k==EXP) return true;
    if(k<ADD || k>ABS) return false;
    return exponential(left(f)) || (right(f) && exponential(right(f)));
}

E risch_single_mode(E f,E x,E lo,E hi,bool *proved) {
    int k=op(f);
    if(k==LOG || k==SQRT) return rational_case(f,x,lo,hi);
    if(k!=SIN && k!=COS && k!=NEG && k!=MUL && k!=DIV) return 0;
    if(!exponential(f)) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    for(int i=0;i<21;i++) {
        cas_rewind(mem,saved);
        E one=integer(1);
        E t=i==0 && lo && hi?divide(add(lo,hi),integer(2)):
            i==1 && op(lo)==NUM?add(lo,one):i==2 && op(hi)==NUM?sub(hi,one):
            i<3?integer(i==2?-1:1):rat(i%2?(i+1)/2:-i/2,i>12?4:1);
        if(risch_interior(t,lo,hi) && mode(f,x,t)) { *proved=true; break; }
    }
    cas_rewind(mem,saved);
    return 0;
}
