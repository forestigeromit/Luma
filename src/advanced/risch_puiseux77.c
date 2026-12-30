/* An obstruction at a place of an exponential extension.

   Let t=exp(P(x)), P a nonconstant polynomial. It is transcendental
   over C(x). In an algebraic extension of C(x,t), use formal Puiseux
   series in t at 0 or infinity, with coefficients algebraic over C(x).
   Derivation acts on the t^m coefficient as D+mP'. Liouville's theorem
   therefore requires every NONZERO order m of an elementary integrand
   to be in the image of D+mP' on algebraic coefficients. Indeed, for
   a logarithmic derivative, write the argument as t^v c(x) times a
   series unit with constant term 1. Only order zero sees vP'+c'/c.
   All other orders come from differentiating the formal log of the
   unit, whose coefficients are still algebraic. This holds on either
   side of order zero and does not presume analytic convergence.

   Consider H(x) (W(x) R(x)^q + B(t))^s with H,W polynomials and
   rational R. At a pole B~c t^v, the order m=(s-1)v has coefficient
   H times a constant plus a nonzero multiple of H W R^q: expand
   B^s + s W R^q B^(s-1) + lower terms in B. Only B^s can contribute
   the constant multiple. The reduction below projects it away. */
#include "qfield.h"
#define O integer(1)
#define Z integer(0)

typedef struct { E x; QPoly phase; int budget; } Chart;
typedef struct { E zero,inf; } Order;
typedef struct { E u,p,h; int budget; } Power;

static bool polynomial(E f,E x,QPoly *p) {
    QFrac v;
    if(!qf_read(f,x,&v) || v.q.d || !isint(v.q.c[0],1)) return false;
    *p=v.p;
    return true;
}
/* All nonconstant parts of the exponential phases must be proportional
   over Q. An additive constant only changes the positive scalar. */
static E frequency(Chart *z,E f) {
    QPoly p;
    if(!polynomial(f,z->x,&p) || !p.d) return 0;
    p.c[0]=Z;
    if(!z->phase.d) { z->phase=p; return O; }
    if(z->phase.d!=p.d) return 0;
    E q=divide(p.c[p.d],z->phase.c[p.d]);
    if(!cas_exact_num(q) || !qp_addmul(&p,&z->phase,0,neg(q)) || !qp_zero(&p)) return 0;
    return q;
}
/* Positive expressions cannot cancel their leading terms. Record the
   exponent of t at each end; a pole means zero<0 or inf>0. */
static bool orders(Chart *z,E f,Order *v) {
    tick();
    if(--z->budget<0) return false;
    int k=op(f);
    if(k==NUM) { v->zero=v->inf=Z; return num(f)>0; }
    E a=left(f),b=right(f);
    if(k==EXP) {
        v->zero=v->inf=frequency(z,a);
        return v->zero!=0;
    }
    if(k!=ADD && k!=MUL && k!=DIV && k!=SQRT && k!=POW) return false;
    if(!orders(z,a,v)) return false;
    if(k==SQRT || k==POW) {
        E q=k==SQRT?rat(1,2):b;
        if(!cas_exact_num(q)) return false;
        v->zero=mul(v->zero,q);
        v->inf=mul(v->inf,q);
    } else {
        Order w;
        if(!orders(z,b,&w)) return false;
        if(k==ADD) {
            E l=sub(v->zero,w.zero),h=sub(v->inf,w.inf);
            if(op(l)!=NUM || op(h)!=NUM) return false;
            if(num(l)>0) v->zero=w.zero;
            if(num(h)<0) v->inf=w.inf;
        } else {
            v->zero=binary(k==MUL?ADD:SUB,v->zero,w.zero);
            v->inf=binary(k==MUL?ADD:SUB,v->inf,w.inf);
        }
    }
    return op(v->zero)==NUM && op(v->inf)==NUM;
}
static bool peel(Power *p,E f,bool inv,bool outer) {
    if(--p->budget<0) return false;
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==MUL || k==DIV) return peel(p,a,inv,outer) && peel(p,b,inv^(k==DIV),outer);
    if(k==NEG) { p->h=neg(p->h); return peel(p,a,inv,outer); }
    if((k==POW || k==SQRT) && (!outer || contains_kind(a,EXP))) {
        E q=k==SQRT?rat(1,2):b;
        if(!cas_exact_num(q)) return false;
        if(outer || den(q)>1) {
            if(p->u) return false;
            p->p=inv?neg(q):q;
            p->u=a;
            return true;
        }
    }
    p->h=inv?divide(p->h,f):mul(p->h,f);
    return true;
}
/* R=N/D with J=ND nonconstant squarefree, q nonintegral. A loop at a
   simple zero or pole rotates R^q through all conjugates. Trace any
   algebraic solution into C(x,R^q), then project to that nontrivial
   character. After scaling, its coefficient h is rational and satisfies
       h' + (m P' + q R'/R) h = H W.
   A finite pole would raise order (the residues +/-q are not integers).
   Thus h is polynomial, and must vanish at each root of J. For h=J k
   solve J k' + L k=H W, where deg L=deg J + deg P -1. The top term
   determines every coefficient of k. Overflow is always inconclusive. */
static bool residue(const QFrac *r,E q,const QPoly *phase,E m,
                    QPoly *rhs,const QPoly *w) {
    QPoly j,l,a,b;
    if(!qp_mul(&j,&r->p,&r->q) || !j.d || !qp_deriv(&l,&j) ||
       !qp_gcd(&a,&j,&l) || a.d) return false;
    const QPoly *positive[]={&j,w};
    if(qp_common_interval(positive,2)!=1) return false;
    if(rhs->d<j.d+phase->d-1) return true;
    if(!qp_deriv(&a,&r->p) || !qp_mul(&b,&a,&r->q) || !qp_addmul(&l,&b,0,q) ||
       !qp_deriv(&a,&r->q) || !qp_mul(&b,&a,&r->p) || !qp_addmul(&l,&b,0,neg(q)) ||
       !qp_deriv(&a,phase) || !qp_mul(&b,&a,&j) || !qp_addmul(&l,&b,0,m) ||
       l.d!=j.d+phase->d-1) return false;
    while(!qp_zero(rhs)) {
        tick();
        int old=rhs->d,d=old-l.d;
        if(d<0) return true;
        E c=neg(divide(rhs->c[old],l.c[l.d]));
        if(!cas_exact_num(c) || !qp_addmul(rhs,&l,d,c) ||
           (d && !qp_addmul(rhs,&j,d-1,cas_scale(d,c))) ||
           (!qp_zero(rhs) && rhs->d>=old)) return false;
    }
    return false;
}
/* A product H R^q B(t) needs only one nonzero leading exponent of
   B. Separate rational powers without ever taking a numeric sample. */
static bool split(E f,E *a,E *b,bool inv,int *budget) {
    if(--*budget<0) return false;
    int k=op(f);
    if(k==MUL || k==DIV) return split(left(f),a,b,inv,budget) &&
        split(right(f),a,b,inv^(k==DIV),budget);
    if(k==NEG) { *a=neg(*a); return split(left(f),a,b,inv,budget); }
    E *p=contains_kind(f,EXP)?b:a;
    *p=inv?divide(*p,f):mul(*p,f);
    return true;
}
static bool product(E f,E x) {
    if(op(f)!=MUL && op(f)!=DIV && op(f)!=NEG) return false;
    int budget=40;
    E a=O,b=O;
    Power q={.h=O,.budget=48};
    if(!split(f,&a,&b,false,&budget) || !peel(&q,a,false,false) || !q.u) return false;
    Chart z={.x=x,.budget=80};
    Order order;
    if(!orders(&z,b,&order) || !z.phase.d) return false;
    QFrac r;
    QPoly h,w;
    qp_set(&w,O);
    if(!qf_read(q.u,x,&r) || !polynomial(q.h,x,&h) || qp_zero(&h)) return false;
    QPoly rhs=h;
    if(!isint(order.inf,0) && residue(&r,q.p,&z.phase,order.inf,&rhs,&w)) return true;
    return !isint(order.zero,0) && order.inf!=order.zero &&
           residue(&r,q.p,&z.phase,order.zero,&h,&w);
}
static bool nested(E f,E x) {
    Power s={.h=O,.budget=48},q={.h=O,.budget=48};
    if(!peel(&s,f,false,true) || !s.u || op(s.u)!=ADD || isint(s.p,1)) return false;
    E a=left(s.u),b=right(s.u);
    if(contains_kind(a,EXP)) { E t=a; a=b; b=t; }
    if(contains_kind(a,EXP) || !peel(&q,a,false,false)) return false;
    if(!q.u) { q.u=a; q.p=q.h=O; }
    Chart z={.x=x,.budget=80};
    Order order;
    if(!orders(&z,b,&order) || !z.phase.d) return false;
    QFrac r;
    QPoly h,w,rhs;
    if(!qf_read(q.u,x,&r) || !polynomial(s.h,x,&h) || !polynomial(q.h,x,&w) ||
       !qp_mul(&rhs,&h,&w) || qp_zero(&rhs)) return false;
    if(den(q.p)>1 && (num(order.inf)>0 || num(order.zero)<0)) {
        E v=num(order.inf)>0?order.inf:order.zero;
        E m=mul(v,sub(s.p,O));
        if(cas_exact_num(m) && residue(&r,q.p,&z.phase,m,&rhs,&w)) return true;
    }
    /* At a zero B~c t^v and W constant, order v is instead a
       nonzero constant times H R^(q(s-1)). The same projection
       applies even with q=1, provided q(s-1) is nonintegral. */
    if(w.d || (num(order.zero)<=0 && num(order.inf)>=0)) return false;
    E e=mul(q.p,sub(s.p,O)),v=num(order.zero)>0?order.zero:order.inf;
    return cas_exact_den(e)>1 && residue(&r,e,&z.phase,v,&h,&w);
}
/* Read a polynomial in Q by repeated exact Euclidean division.
   B=Q' V(Q), S=T(Q) gives 2 V(y^2) dy/T(y^2), y=sqrt(Q). */
static bool compose(QPoly *out,const QPoly *v,const QPoly *q) {
    QPoly a=*v,b;
    out->d=0;
    for(;;) {
        if(!qp_divrem(&a,q,&b) || a.d) return false;
        out->c[out->d]=a.c[0];
        if(qp_zero(&b)) return true;
        out->d++;
        a=b;
    }
}
static E rational_pull(const QFrac *r,const QPoly *q,E rad) {
    QPoly d,b,v,t;
    if(r->p.d<q->d-1 || !qp_deriv(&d,q) || !qp_div(&b,&r->p,&d) ||
       !compose(&v,&b,q) || !compose(&t,&r->q,q) || t.d>2) return 0;
    E y=var('~'),u=cas_pow_int(y,2);
    E g=divide(cas_scale(2,qp_expr(&v,u)),qp_expr(&t,u));
    if(contains_kind(g,REAL) || contains_kind(g,WIDE)) return 0;
    E h=rational_int(g,y);
    return h?subst(h,y,unary(SQRT,rad)):0;
}
/* Avoid forming S*Q in a single rational polynomial for a simple
   differential B dx/(S sqrt(Q)). The two inputs fit separately and
   the existing Cartier test has twice the width for their modular
   product. It verifies square-freeness and coprimality at a good prime
   and checks both degree bounds. A nonzero polynomial denominator
   cannot remove a whole real arc of Q>0. */
static E wide(E f,E x,bool *proved) {
    extern bool risch_cartier(const QPoly *,const QPoly *,const QPoly *);
    if(op(f)!=DIV && op(f)!=MUL && op(f)!=NEG) return 0;
    Power p={.h=O,.budget=48};
    QPoly q;
    QFrac r;
    if(!peel(&p,f,false,false) || !p.u || p.p!=rat(-1,2) ||
       !polynomial(p.u,x,&q) || q.d<3 || !qf_read(p.h,x,&r) ||
       q.d+r.q.d<=ROOT_DEG || qp_zero(&r.p)) return 0;
    const QPoly *positive[]={&q};
    if(!(q.d&1) && num(q.c[q.d])<0 && qp_common_interval(positive,1)!=1) return 0;
    E y=rational_pull(&r,&q,p.u);
    if(!y) *proved=risch_cartier(&r.p,&r.q,&q);
    return y;
}
E risch_puiseux77(E f,E x,bool *proved) {
    if(scratch_available()<5900 || (!contains_kind(f,SQRT) && !contains_kind(f,POW)))
        return 0;
    if(!contains_kind(f,EXP)) return wide(f,x,proved);
    CasCheckpoint c=cas_checkpoint();
    *proved=nested(f,x);
    if(!*proved) {
        cas_rewind(c.mem,c.pool);
        *proved=product(f,x);
    }
    return 0;
}
