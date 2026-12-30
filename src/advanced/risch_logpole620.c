/* A repeated normal pole g/u^n, without expanding u or taking n derivatives.

   Over a differential field K containing H, DH=g != 0, suppose Du in K
   and u transcendental over K. In the derivation d=D/Du, d(u)=1.
   The residue of d(H)/u^n after Hermite reduction is
        d^n(H)/(n-1)! .
   Liouville's theorem (trace/norm back to K(u)) requires a constant
   residue. This would make H a polynomial in u with constant
   coefficients, impossible since H is nonconstant and belongs to K.

   Certify transcendence by a common translation on a layer of logs.
   At infinity a common loop fixes the algebraic germs, exponentials,
   sin, cos and atan of unbounded algebraic germs. Each first-layer log
   translates by its positive growth order times the same period.

   Inductively decompose the previous layer as L(t), choosing t along
   the translation and adjoining the invariant differences to L.
   Dt in L and t transcendental over L imply every monic irreducible p
   in L[t] is normal (Dp has smaller degree and cannot vanish).
   For the next logs log(V_j), any constant linear relation modulo L(t)
   requires sum c_j ord_p(V_j)=0 at every p: an exact derivative in
   L(t) cannot have a simple pole. Weight by deg(p) and sum. Hence
   sum c_j deg(V_j)=0. By the primitive dependence theorem (Ostrowski)
   these linear relations generate all dependencies, so translation
   by deg(V_j) preserves them all. This also handles dependent logs.
   A nonzero translation of the final sum proves the hypothesis above. */
#include "integrate.h"

extern bool risch_candidate617(E,int,int *);

/* h: 0 positive constant, 1 growing polynomial, 2 branched algebraic,
   3+ polynomial in a log layer with polynomial leading term of positive leading coefficient.
   d: growth in twelfths at infinity, then degree along a translation.
   Require a positive real tail and preclude cancellations even on other
   real branches, e.g. x+sqrt(x^2) is not certified as growing. */
typedef struct { int h,d; } Rank;
#define UNKNOWN_RANK ((Rank){-1,0})
#define CAP 24000

static Rank rank(E f,E x)
{
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    if(f==x) return (Rank){1,12};
    if(k==PI || k==EULER || cas_exact_num(f)>0 ||
       (k==LOG && cas_exact_num(a)>cas_exact_den(a))) return (Rank){0,0};
    if(k!=ADD && k!=SUB && k!=MUL && k!=DIV && k!=POW && k!=LOG && k!=SQRT)
        return UNKNOWN_RANK;
    Rank p=rank(a,x);
    if(k==LOG) {
        if(p.h<=0) return UNKNOWN_RANK;
        return (Rank){p.h<=2?3:p.h+1,p.h<=2?p.d:1};
    }
    if(k==POW || k==SQRT) {
        int n=k==SQRT?1:cas_exact_num(b), m=k==SQRT?2:cas_exact_den(b);
        if(p.h<0 || n<=0 || (p.h>=3 && m!=1)) return UNKNOWN_RANK;
        if(!p.h) return p;
        if(n>CAP/p.d || (p.d*n)%m) return UNKNOWN_RANK;
        p.d=p.d*n/m;
        if(m!=1) p.h=2;
        return p;
    }
    Rank q=rank(b,x);
    if(k==ADD && cas_exact_num(a)<0 && q.h>0) return q;
    if(k==ADD && cas_exact_num(b)<0 && p.h>0) return p;
    if(p.h<0 || q.h<0) return UNKNOWN_RANK;
    if(k==SUB) return p.h>0 && !q.h?p:UNKNOWN_RANK;
    if(k==DIV) return !q.h?p:UNKNOWN_RANK;
    if(p.h<q.h) { Rank r=p;p=q;q=r; }
    if(k==MUL) {
        if(p.h>=3 && q.h>1 && p.h!=q.h) return UNKNOWN_RANK;
        if(p.h==q.h || p.h<=2) {
            if(p.d+q.d>CAP) return UNKNOWN_RANK;
            p.d+=q.d;
        }
    } else if(p.h==2 && q.d==p.d) return UNKNOWN_RANK;
    else if((p.h<=2 || p.h==q.h) && q.d>p.d) p.d=q.d;
    return p;
}

/* Members of the field fixed by a common loop at infinity. Limit real
   roots, divisors and atan to certified arguments. In particular,
   sin(log x), tanh(log x) etc. cannot be hidden in this field. */
static bool base(E f,E x)
{
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    switch(k) {
    case NUM: case PI: case EULER: return true;
    case VAR: return f==x;
    case ADD: case SUB: case MUL: return base(a,x) && base(b,x);
    case DIV: {
        Rank q=rank(b,x);
        return q.h>=0 && q.h<=2 && base(a,x);
    }
    case NEG: case SIN: case COS: case EXP: case SINH: case COSH: case TANH:
        return base(a,x);
    case TAN: case ATAN: {
        Rank p=rank(a,x);
        return p.h==1 || p.h==2;
    }
    case POW:
        if(cas_exact_num(b)>0 && den(b)==1) return base(a,x);
        /* fall through */
    case SQRT: case LOG: {
        Rank p=rank(f,x);
        return p.h>=0 && p.h<=2;
    }
    default: return false;
    }
}

/* Keep exact integer weights when inexpensive. For other positive
   constants retain only the sign, encoded by +/- (CAP+1). */
static Rank scaled(Rank p,E c,bool reciprocal)
{
    if(p.h<=0) return p;
    int n=cas_exact_num(c),m=cas_exact_den(c);
    if(reciprocal) { int t=n;n=m;m=t; }
    int d=p.d<0?-p.d:p.d;
    if(n<=0 || n>CAP/d || (n*d)%m) p.d=p.d<0?-CAP-1:CAP+1;
    else p.d=p.d*n/m;
    return p;
}

/* h denotes the top log layer, d its nonzero signed translation.
   Only combine equal-layer terms with like signs unless their weights
   are exact. A vanished weight does NOT imply membership below. */
static Rank tower(E f,E x)
{
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==ADD || k==SUB) {
        Rank p=tower(a,x),q=tower(b,x);
        if(p.h<0 || q.h<0) return UNKNOWN_RANK;
        if(k==SUB) q.d=-q.d;
        if(p.h!=q.h) return p.h>q.h?p:q;
        if(!p.h) return p;
        if((p.d<0)!=(q.d<0) && (p.d>CAP || p.d< -CAP || q.d>CAP || q.d< -CAP))
            return UNKNOWN_RANK;
        p.d+=q.d;
        if(!p.d) return UNKNOWN_RANK;
        if(p.d>CAP) p.d=CAP+1;
        if(p.d< -CAP) p.d=-CAP-1;
        return p;
    }
    if(k==NEG) { Rank p=tower(a,x);p.d=-p.d;return p; }
    if(k==MUL && !rank(a,x).h) return scaled(tower(b,x),a,false);
    if((k==MUL || k==DIV) && !rank(b,x).h) return scaled(tower(a,x),b,k==DIV);
    if(k==LOG) {
        Rank p=rank(a,x);
        if(p.h<=0) return rank(f,x);
        p.h=p.h<=2?3:p.h+1;
        return p;
    }
    return base(f,x)?(Rank){0,0}:UNKNOWN_RANK;
}

/* Nonzero g with a primitive in the fixed field. */
static bool weight(E g,E x)
{
    if(cas_exact_num(g)) return true;
    Rank p=rank(g,x);
    if(p.h==0 || p.h==1) return true;
    int k=op(g);
    if(k==NEG) return weight(left(g),x);
    if(k==POW && cas_exact_num(left(g))>0 && !isint(left(g),1)) {
        p=rank(right(g),x);
        return p.h==1 && p.d==12;
    }
    if(k!=EXP && k!=SIN && k!=COS && k!=SINH && k!=COSH) return false;
    p=rank(left(g),x);
    return p.h==1 && p.d==12;
}

/* A single atan(V) with V algebraic nonconstant has infinite
   monodromy at a place over V=i, while the other summands are fixed
   after finitely many turns. Over the log layers use the disjoint
   normal factors of V-i and V+i instead. */
static bool angle(E u,E x)
{
    int k=op(u);
    if(k==ADD || k==SUB) {
        E a=left(u),b=right(u);
        if(contains_kind(a,ATAN)) { E t=a;a=b;b=t; }
        return !contains_kind(a,ATAN) && base(a,x) && angle(b,x);
    }
    return k==ATAN && rank(left(u),x).h>0;
}

extern bool risch_irrational69(E);

/* Strip additive constants from a positive polynomial exponent. */
static E phase(E p,E x)
{
    while(op(p)==ADD || op(p)==SUB) {
        if(!rank(right(p),x).h || cas_exact_num(right(p))) p=left(p);
        else if(op(p)==ADD && (!rank(left(p),x).h || cas_exact_num(left(p)))) p=right(p);
        else break;
    }
    return p;
}

typedef struct { E p,q; Rank algebraic; } Sum;

/* Recognize A exp(P)+B, where B is a growing algebraic function
   or a positive sum of algebraic functions and one other exponential
   C exp(Q). A repeated phase with another offset only changes A or C. */
static bool split(E u,E x,Sum *s)
{
    if(op(u)==ADD) return split(left(u),x,s) && split(right(u),x,s);
    if(op(u)==EXP && rank(left(u),x).h==1) {
        E p=phase(left(u),x);
        if(!s->p || s->p==p) s->p=p;
        else if(!s->q || s->q==p) s->q=p;
        else return false;
        return true;
    }
    Rank r=rank(u,x);
    if(r.h<0 || r.h>2) return false;
    if(r.d>s->algebraic.d) s->algebraic=r;
    else if(r.d==s->algebraic.d && (r.h==2 || s->algebraic.h==2)) return false;
    return true;
}

static E slope(E p,E x)
{
    if(p==x) return integer(1);
    if(op(p)==MUL && left(p)==x) return right(p);
    if(op(p)==MUL && right(p)==x) return left(p);
    return 0;
}

/* Independent polynomial phases give independent exponentials over
   algebraic functions, by separating growth on a generic complex ray. */
static bool independent(E p,E q,E x)
{
    Rank a1=rank(p,x),b1=rank(q,x);
    if(a1.d!=b1.d) return true;
    if(a1.d!=12) return false;
    E a=slope(p,x),b=slope(q,x);
    return a && b && risch_irrational69(divide(a,b));
}

/* Put t=exp(P), z=A+B/t, D_z=t/(B'-P'B) D. At z=0 the residue
   for 1/(At+B)^n is D_z^(n-1)(t^(1-n)/(B'-P'B))/(n-1)!.
   It belongs to the lower field because each D_z increases t-degree
   by one. If constant, t^(1-n)/(B'-P'B) is a constant-coefficient
   polynomial in z, necessarily a multiple of (z-A)^(n-1). Hence
   (B^n)'-nP'B^n is constant. Impossible for growing algebraic B:
   trace gives a rational solution, and there is no nonzero algebraic
   homogeneous solution. Such a rational solution has no finite poles
   and polynomial degree gives a contradiction. With an independent
   exp(Q) in B compare its highest power, whose coefficient in this
   differential expression is a nonzero multiple of Q'-P'. */
static bool exponential(E u,E x)
{
    Sum s={0};
    if(!split(u,x,&s) || !s.p) return false;
    return s.q?independent(s.p,s.q,x):s.algebraic.h>0;
}

/* For t=exp(P) over the algebraic functions every linear prime
   t-b, b nonzero algebraic, is normal (b'/b cannot equal P').
   Thus log(At+B), atan(At+B) give primitive extensions by the
   nonzero residues at the factors At+B or At+B +/- i. */
static bool lifted(E u,E x)
{
    if(op(u)==ADD || op(u)==SUB) {
        E a=left(u),b=right(u);
        Rank p=rank(a,x),q=rank(b,x);
        if(p.h>=0 && p.h<=2) return lifted(b,x);
        if(q.h>=0 && q.h<=2) return lifted(a,x);
        return false;
    }
    Sum s={0};
    return (op(u)==LOG || op(u)==ATAN) && split(left(u),x,&s) &&
           s.p && !s.q && s.algebraic.h>0;
}

E risch_logpole620(E f,E x,bool *proved,bool *empty)
{
    (void)empty;
    int budget=120;
    if(op(f)!=DIV || cas_degrees() || !risch_candidate617(f,18,&budget) ||
       cas_sum_parameters(f,x)) return 0;
    E u=right(f);
    if(op(u)==POW && cas_exact_num(right(u))>0 && den(right(u))==1)
        u=left(u);
    if((tower(u,x).h>=3 || (contains_kind(u,ATAN) && angle(u,x))) &&
       weight(left(f),x)) *proved=true;
    else if(cas_exact_num(left(f)) && (exponential(u,x) || lifted(u,x))) *proved=true;
    return 0;
}
