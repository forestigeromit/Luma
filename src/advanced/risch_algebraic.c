/* Exact parts of differentials in composita of radical extensions.
   On a real branch write the input as a finite sum of R(x)*U, where
   U=exp(v) product P_j(x)^a_j, R,P_j,v in Q(x), 0<=a_j<1.
   Then D(y*U)=R*U iff y'+(v'+sum a_j P'_j/P_j)y=R. The generators
   need not be independent. Failure to find y is never a certificate
   against logarithmic terms or cancellations between dependent modes. */
#include "qfield.h"

typedef struct Atom Atom;
struct Atom {
    Atom *next;
    QFrac base;
    E key,logd;
    int index;
    bool exponential,positive;
};
typedef struct Term Term;
struct Term { Term *next; E c,p[]; };
typedef struct { Atom *atoms; E x; int n; bool radical; } Field;

static E zero(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool empty(E a) { return isint(a,0); }
static bool exact(E a) { return op(a)==NUM; }
static bool approximate(E f) {
    tick();
    return op(f)==REAL || (op(f)>=ADD && (approximate(left(f)) ||
            (right(f) && approximate(right(f)))));
}
static E exponent(E f) {
    if(op(f)==SQRT) return rat(1,2);
    if(op(f)==POW && exact(right(f)) && den(right(f))>1) return right(f);
    return 0;
}
static Atom *lookup_atom(const Field *k,E key) {
    for(Atom *a=k->atoms;a;a=a->next) if(a->key==key) return a;
    return NULL;
}
static bool scan(Field *k,E f) {
    tick();
    if(f==k->x || exact(f)) return true;
    int kind=op(f);
    E e=exponent(f),u=left(f);
    if(e || kind==EXP) {
        E key=e?u:f;
        Atom *a=lookup_atom(k,key);
        if(!a) {
            a=scratch_try(sizeof *a);
            if(!a || !qf_read(u,k->x,&a->base) ||
               (!a->base.p.d && !a->base.q.d)) return false;
            a->key=key;
            a->exponential=kind==EXP;
            a->index=k->n++;
            a->next=k->atoms;
            k->atoms=a;
        }
        if(e) {
            k->radical=true;
            if(!(den(e)%2)) a->positive=true;
        }
        return true;
    }
    if(kind<ADD || kind>NEG || (kind==POW && !exact(right(f)))) return false;
    return scan(k,u) && (!right(f) || scan(k,right(f)));
}

/* Before merging different principal roots, require a common open
   real interval. An exact positive value away from the poles suffices.
   The witness search is only a sufficient test, never an obstruction. */
static E eval_poly(const QPoly *p,E t) {
    E v=p->c[p->d];
    for(int i=p->d-1;i>=0;i--) {
        E b=mul(v,t);
        if(!exact(b) || !exact(v=add(b,p->c[i]))) return 0;
    }
    return v;
}
static bool witness(const Field *k,E t,int infinity) {
    for(Atom *a=k->atoms;a;a=a->next) if(a->positive) {
        const QPoly *p=&a->base.p,*q=&a->base.q;
        E u=t?eval_poly(p,t):p->c[p->d],v=t?eval_poly(q,t):q->c[q->d];
        if(!u || !v || empty(u) || empty(v)) return false;
        bool different=(num(u)<0)!=(num(v)<0);
        if(different!=(infinity<0 && (p->d+q->d)%2)) return false;
    }
    return true;
}
static bool real_interval(const Field *k) {
    if(witness(k,0,1) || witness(k,0,-1) || witness(k,zero(),0)) return true;
    E lower=0,upper=0;
    for(Atom *a=k->atoms;a;a=a->next) if(a->positive) {
        const QPoly *p=&a->base.p;
        if(p->d==1 && !a->base.q.d) {
            E cut=divide(neg(p->c[0]),p->c[1]);
            if(!exact(cut)) continue;
            bool increasing=num(p->c[1])>0;
            E *bound=increasing?&lower:&upper;
            if(!*bound || (increasing?scalar(cut)>scalar(*bound):scalar(cut)<scalar(*bound)))
                *bound=cut;
        }
        if(p->d==2) {
            E v=divide(neg(p->c[1]),mul(integer(2),p->c[2]));
            if(exact(v) && witness(k,v,0)) return true;
        }
    }
    if(lower && upper) {
        E v=mul(rat(1,2),add(lower,upper));
        if(exact(v) && witness(k,v,0)) return true;
    }
    for(int i=1;i<=8;i++) {
        int saved=mark();
        bool ok=witness(k,rat(i,2),0) || witness(k,rat(-i,2),0);
        rewind_pool(saved);
        if(ok) return true;
    }
    return false;
}

static Term *term(const Field *k,E c) {
    Term *t=scratch_try(sizeof *t+(size_t)k->n*sizeof(E));
    if(!t) return NULL;
    t->c=c;
    for(int i=0;i<k->n;i++) t->p[i]=zero();
    return t;
}
/* Keep only fractional exponents in the character. Euclidean division
   is important for derivatives such as P^(-2/3) = P^(1/3)/P. */
static bool reduce_power(const Atom *a,Term *t,E b) {
    if(!exact(b)) return false;
    if(!a->exponential && !empty(b)) {
        int n=num(b),d=den(b),j=n/d,r=n%d;
        if(r<0) { j--; r+=d; }
        if(j>0) t->c=mul(t->c,cas_pow_int(a->key,j));
        if(j<0) t->c=divide(t->c,cas_pow_int(a->key,-j));
        b=rat(r,d);
    }
    t->p[a->index]=b;
    return true;
}
static Term *monomial_power(const Field *k,const Term *u,int n) {
    if(n<0 && empty(u->c)) return NULL;
    Term *r=term(k,cas_pow_int(u->c,n));
    if(!r) return NULL;
    for(Atom *a=k->atoms;a;a=a->next)
        if(!reduce_power(a,r,mul(integer(n),u->p[a->index]))) return NULL;
    return r;
}
static void insert(const Field *k,Term **sum,Term *v) {
    for(Term *t=*sum;t;t=t->next) {
        tick();
        if(!memcmp(t->p,v->p,k->n*sizeof(E))) {
            t->c=add(t->c,v->c);
            return;
        }
    }
    v->next=*sum;
    *sum=v;
}
static Term *product(const Field *k,const Term *u,const Term *v) {
    Term *sum=NULL;
    for(const Term *p=u;p;p=p->next) for(const Term *q=v;q;q=q->next) {
        tick();
        Term *w=term(k,mul(p->c,q->c));
        if(!w) return NULL;
        for(Atom *a=k->atoms;a;a=a->next) {
            int i=a->index;
            if(!reduce_power(a,w,add(p->p[i],q->p[i]))) return NULL;
        }
        insert(k,&sum,w);
    }
    return sum;
}

/* A Sturm chain needs only the last two remainders. Equal sign change
   counts at both infinities certify the absence of distinct real roots,
   even if the norm is not square-free. */
static bool no_real_root(const QPoly *p) {
    QPoly derivative;
    int count;
    return qp_deriv(&derivative,p) && qp_variation(p,&derivative,&count) && !count;
}
/* A nonzero constant sign on the real axis certifies that a norm
   introduces no artificial real poles when a denominator is inverted. */
static int strict_sign(const QPoly *p) {
    if(empty(p->c[0]) || p->d%2) return 0;
    int s=num(p->c[0])<0?-1:1;
    if(p->d==2) {
        E u=mul(p->c[1],p->c[1]),v=mul(integer(4),mul(p->c[0],p->c[2]));
        if(exact(u) && exact(v) && exact(u=sub(u,v)) && num(u)<0) return s;
    }
    for(int i=1;i<=p->d;i++) if(!empty(p->c[i]) &&
       ((i%2) || ((num(p->c[i])<0)!=(s<0)))) {
        int saved=mark();
        bool ok=no_real_root(p);
        rewind_pool(saved);
        return ok?s:0;
    }
    return s;
}
static bool scalar_term(const Field *k,const Term *u) {
    for(int i=0;i<k->n;i++) if(!empty(u->p[i])) return false;
    return true;
}
/* If A^n and V^n are rational, (A+V)^(-1) is a finite geometric sum
   divided by A^n-(-V)^n. Both summands may involve different roots. */
static Term *inverse(const Field *k,const Term *u) {
    if(!u->next) return monomial_power(k,u,-1);
    const Term *v=u->next;
    if(v->next) return NULL;
    if(scalar_term(k,v)) { const Term *t=u; u=v; v=t; }
    bool scalar=scalar_term(k,u);
    int n=1;
    for(Atom *a=k->atoms;a;a=a->next) {
        for(int i=0;i<2;i++) {
            E e=(i?v:u)->p[a->index];
            if(a->exponential && !empty(e)) return NULL;
            int d=den(e),g=n,j=d;
            while(j) { int rem=g%j; g=j; j=rem; }
            int64_t lcm=(int64_t)(n/g)*d;
            if(lcm>(int64_t)(scratch_available()/(sizeof(Term)+k->n*sizeof(E)))) return NULL;
            n=(int)lcm;
        }
    }
    Term *un=monomial_power(k,u,n),*vn=monomial_power(k,v,n);
    if(!un || !vn || !scalar_term(k,un) || !scalar_term(k,vn)) return NULL;
    E norm=binary(n%2?ADD:SUB,un->c,vn->c);
    QFrac z;
    if(!qf_read(norm,k->x,&z) || !strict_sign(&z.p)) return NULL;
    norm=qf_expr(&z,k->x);
    Term *sum=NULL;
    for(int i=0;i<n;i++) {
        tick();
        Term *t=monomial_power(k,v,i);
        if(!t) return NULL;
        if(scalar) t->c=mul(t->c,cas_pow_int(u->c,n-1-i));
        else {
            Term *h=monomial_power(k,u,n-1-i);
            if(!h || !(t=product(k,t,h))) return NULL;
        }
        t->c=divide(i%2?neg(t->c):t->c,norm);
        insert(k,&sum,t);
    }
    return sum;
}
static Term *ipow(const Field *k,Term *u,int n) {
    if(!u->next) return monomial_power(k,u,n);
    if(n<0) { u=inverse(k,u); n=-n; }
    Term *r=term(k,one());
    while(n && u && r) {
        if(n&1) r=product(k,r,u);
        if(n>>=1) u=product(k,u,u);
    }
    return u?r:NULL;
}
static Term *collect(const Field *k,E f) {
    tick();
    if(f==k->x || exact(f)) return term(k,f);
    E p=exponent(f),a=left(f),b=right(f);
    int kind=op(f);
    if(p || kind==EXP) {
        Atom *g=lookup_atom(k,p?a:f);
        Term *v=term(k,one());
        return g && v && reduce_power(g,v,p?p:one())?v:NULL;
    }
    if(kind==DIV && op(b)==POW && exact(right(b)) && den(right(b))==1) {
        /* Invert a binomial before raising it to an integer power.
           An exponential sum has no finite inverse in this basis.
           Test it before expanding a potentially large numerator.
           Pure radical inverses can themselves be wide, so defer
           their allocation until the numerator has succeeded. */
        bool first=contains_kind(left(b),EXP);
        Term *u=first?NULL:collect(k,a);
        if(!first && !u) return NULL;
        Term *v=collect(k,left(b));
        if(!v || num(right(b))==INT32_MIN || !(v=ipow(k,v,-num(right(b))))) return NULL;
        if(first) u=collect(k,a);
        return u?product(k,u,v):NULL;
    }
    Term *u=collect(k,a);
    if(!u) return NULL;
    if(kind==POW) return ipow(k,u,num(b));
    if(kind==NEG) {
        for(Term *p=u;p;p=p->next) p->c=neg(p->c);
        return u;
    }
    Term *v=collect(k,b);
    if(!v) return NULL;
    if(kind==ADD || kind==SUB) {
        while(v) {
            Term *next=v->next;
            if(kind==SUB) v->c=neg(v->c);
            insert(k,&u,v);
            v=next;
        }
        return u;
    }
    if(kind==DIV) v=inverse(k,v);
    return v?product(k,u,v):NULL;
}

static E rational_primitive(E f,E x) {
    if(empty(f)) return f;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E r=risch_base(f,x);
    if(!r) { rewind_pool(saved); r=tower_search(f,x); }
    scratch_release(mem);
    return r;
}
/* Write P/Q=H^2 S/Q^2. Z is the product of the factors of H that
   have odd multiplicity. Thus sqrt(P/Q) = sign(Z Q) H sqrt(S)/Q.
   The tests below only switch a sign at a pole or a domain boundary. */
typedef struct {
    QPoly d,der,g,w,b,f,sign;
    QFrac scale,reduced;
} Decomposition;
static bool squares(Decomposition *s,const QFrac *u,const QFrac *r) {
    QPoly *h=&s->scale.p;
    if(!qp_mul(&s->d,&u->p,&u->q) || !qp_deriv(&s->der,&s->d) ||
       !qp_gcd(&s->g,&s->d,&s->der) || !qp_div(&s->w,&s->d,&s->g)) return false;
    qp_set(h,one());
    qp_set(&s->sign,one());
    for(int i=1;s->w.d;i++) {
        tick();
        if(i>s->d.d || !qp_gcd(&s->b,&s->w,&s->g) ||
           !qp_div(&s->f,&s->w,&s->b) || !qp_div(&s->g,&s->g,&s->b)) return false;
        s->w=s->b;
        for(int j=0;j<i/2;j++) if(!qp_mul(h,h,&s->f)) return false;
        if((i/2)%2 && !qp_mul(&s->sign,&s->sign,&s->f)) return false;
    }
    if(!qp_mul(&s->b,h,h) || !qp_div(&s->d,&s->d,&s->b)) return false;
    s->scale.q=u->q;
    if(!qf_op(&s->reduced,MUL,&s->scale,r)) return false;
    if(!strict_sign(&s->sign)) {
        /* Roots of Q are excluded by the input. For the other sign
           changes require a pole in the fully reduced coefficient. */
        if(!qp_gcd(&s->b,&s->sign,&u->q) || !qp_div(&s->w,&s->sign,&s->b) ||
           !qp_div(&s->g,&s->reduced.q,&s->w)) return false;
    }
    /* On the open real branch P/Q>0, sign Q can equally be read
       from P. Prefer a known sign to a redundant piecewise cut. */
    int sign=strict_sign(&u->q);
    if(!sign) sign=strict_sign(&u->p);
    if(sign) return qp_scale(&s->sign,integer(sign));
    return qp_mul(&s->sign,&s->sign,&u->q);
}
static E quadratic_primitive(const Field *k,const Term *t,const QFrac *r) {
    QFrac root;
    qp_set(&root.p,one()); qp_set(&root.q,one());
    for(Atom *a=k->atoms;a;a=a->next) {
        E p=t->p[a->index];
        if(empty(p)) continue;
        if(a->exponential || p!=rat(1,2) || !qf_op(&root,MUL,&root,&a->base)) return 0;
    }
    Decomposition *s=scratch_try(sizeof *s);
    if(!s || !squares(s,&root,r)) return 0;
    E x=k->x,v=qp_expr(&s->d,x),y;
    if(!s->d.d) {
        if(num(v)<=0) return 0;
        y=rational_primitive(qf_expr(&s->reduced,x),x);
        if(!y) return 0;
        y=mul(unary(SQRT,v),y);
    } else {
        bool inverse=qp_div(&s->reduced.q,&s->reduced.q,&s->d);
        E f=binary(inverse?DIV:MUL,qf_expr(&s->reduced,x),unary(SQRT,v));
        bool obstruction=false;
        /* These lower-level solvers never call the main Risch driver. */
        y=s->d.d<=2?radical_int(f,x):algebraic_int(f,x,&obstruction);
        if(!y && !obstruction && s->d.d==1) y=puiseux_int(f,x);
        if(!y && !obstruction) y=binomial_int(f,x,&obstruction);
        if(!y) return 0;
    }
    int sign=strict_sign(&s->sign);
    if(sign) return sign>0?y:neg(y);
    E cut;
    if(s->sign.d==1) {
        E a=s->sign.c[1],b=neg(s->sign.c[0]);
        cut=node(num(a)>0?LT:GT,x,divide(b,a));
    } else cut=node(LT,qp_expr(&s->sign,x),zero());
    return piece(cut,neg(y),y);
}

/* Group equal and complementary exponents. A^a B^(1-a) equals
   B (A/B)^a on every real branch. A fractional-linear A/B gives
   a rational parametrization even when a has a large denominator.
   If B vanishes inside a real branch only use the chart at a pole
   of the input, so a removable hole isn't introduced into a primitive. */
static E fractional_primitive(const Field *k,const Term *t,const QFrac *r,E e) {
    QFrac base,multiplier;
    qp_set(&base.p,one()); qp_set(&base.q,one());
    multiplier=*r;
    int count=0;
    for(Atom *a=k->atoms;a;a=a->next) {
        E p=t->p[a->index];
        if(empty(p)) continue;
        if(a->exponential || p==rat(1,2)) return 0;
        count++;
        bool inverse=p!=e;
        if(inverse) {
            QPoly test;
            if(!isint(add(p,e),1) || (!strict_sign(&a->base.p) &&
               !qp_div(&test,&r->q,&a->base.p)) ||
               !qf_op(&multiplier,MUL,&multiplier,&a->base)) return 0;
        }
        if(!qf_op(&base,inverse?DIV:MUL,&base,&a->base)) return 0;
    }
    if(count<2) return 0;
    E x=k->x,u=qf_expr(&base,x),c=qf_expr(&multiplier,x);
    if(!base.p.d && !base.q.d) {
        E v=rational_primitive(c,x);
        return v?mul(power(u,e),v):0;
    }
    E f=mul(c,power(u,e));
    if(base.p.d<=1 && base.q.d<=1) return puiseux_int(f,x);
    bool obstruction=false;
    E y=binomial_int(f,x,&obstruction);
    return y || obstruction?y:kummer_int(f,x,&obstruction);
}

static bool prepare(Field *k) {
    QFrac d;
    for(Atom *a=k->atoms;a;a=a->next) {
        if(!qf_deriv(&d,&a->base) ||
           (!a->exponential && !qf_op(&d,DIV,&d,&a->base))) return false;
        a->logd=qf_expr(&d,k->x);
    }
    return true;
}
/* Recompute the differential identity in Q(x) before committing the
   result. A successful matrix solve is only a candidate. */
static bool checked(E y,E a,E b,E x) {
    int saved=mark();
    E defect=sub(add(diff(y,x),mul(a,y)),b);
    QFrac q;
    bool ok=qf_read(defect,x,&q) && qp_zero(&q.p);
    rewind_pool(saved);
    return ok;
}
static E scaled(E y,E u) {
    if(op(y)!=DIV) return mul(y,u);
    E a=left(y),b=right(y);
    if(exact(a) && num(a)<0) return neg(divide(mul(neg(a),u),b));
    return divide(mul(a,u),b);
}
static E primitive(const Field *k,const Term *t) {
    QFrac r;
    E x=k->x;
    /* The RDE allows an unreduced right side. If a polynomial gcd
       overflows, pass the original expression and still check y exactly. */
    int before=mark();
    bool reduced=qf_read(t->c,x,&r);
    if(!reduced) rewind_pool(before);
    if(reduced && qp_zero(&r.p)) return zero();
    E b=reduced?qf_expr(&r,x):t->c;
    if(scalar_term(k,t)) return reduced?rational_primitive(b,x):0;
    int saved=mark();
    E a=zero(),u=one();
    for(Atom *g=k->atoms;g;g=g->next) {
        E p=t->p[g->index];
        if(empty(p)) continue;
        a=cas_add_mul(a,p,g->logd);
        u=mul(power(g->key,p),u);
    }
    E y=0;
    if(rational_rde(a,b,x,&y)==1 && checked(y,a,b,x)) return scaled(y,u);
    rewind_pool(saved);
    if(!reduced) return 0;
    for(Atom *g=k->atoms;g;g=g->next) {
        E p=t->p[g->index];
        if(empty(p) || p==rat(1,2)) continue;
        if(g->exponential) return 0;
        int mem=scratch_mark();
        y=fractional_primitive(k,t,&r,p);
        scratch_release(mem);
        if(y) return y;
        rewind_pool(saved);
        return fractional_primitive(k,t,&r,sub(one(),p));
    }
    return quadratic_primitive(k,t,&r);
}
static E solve(Field *k,E f) {
    if(!scan(k,f) || !k->radical || !real_interval(k) || !prepare(k)) return 0;
    Term *terms=collect(k,f);
    if(!terms) return 0;
    E sum=zero();
    for(Term *t=terms;t;t=t->next) {
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        E p=primitive(k,t);
        scratch_release(mem);
        if(!p || approximate(p)) return 0;
        sum=add(sum,retain_expr(saved,p));
    }
    return sum;
}
/* Dependent radicals need a different chart from independent Kummer
   generators. Take t^n = sign*(a*x+b), keeping irrational multipliers
   in the constant field. The transformed exponential or trigonometric
   mode can then use the parameter-field solver without adjoining roots
   of constants to Q(x). */
extern E risch_coeff_extra(E,E);
extern E risch_rational_extra(E,E);
extern E risch_polynomial_exp(E,E,bool *);
typedef struct Link Link;
struct Link { Link *next; E f,ratio; };
typedef struct {
    E x,t,a,b,u,phase;
    int n,sign,mode;
    bool nonlinear;
    Link *links;
} Chart;

static E strip_mode(Chart *s,E f,bool inverse) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==MUL || k==DIV) {
        E l=strip_mode(s,a,inverse),r=strip_mode(s,b,inverse!=(k==DIV));
        if(!l || !r || (k==DIV && empty(r))) return 0;
        return binary(k,l,r);
    }
    if(k==NEG) { E l=strip_mode(s,a,inverse); return l?neg(l):0; }
    if((k!=EXP && k!=SIN && k!=COS && k!=SINH && k!=COSH) ||
       !depends(a,s->x)) return f;
    if((s->mode && (s->mode!=EXP || k!=EXP)) || (inverse && k!=EXP)) return 0;
    s->mode=k;
    s->phase=binary(inverse?SUB:ADD,s->phase,a);
    return one();
}
/* Certify an affine expression before calling the dense polynomial
   reader. Its coefficients may themselves be parameters. */
static bool linear(E f,E x) {
    tick();
    if(f==x || !depends(f,x)) return true;
    E a=left(f),b=right(f);
    switch(op(f)) {
    case NEG:return linear(a,x);
    case ADD:case SUB:return linear(a,x) && linear(b,x);
    case MUL:if(!depends(a,x)) return linear(b,x);
        return !depends(b,x) && linear(a,x);
    case DIV:return !depends(b,x) && linear(a,x);
    default:return false;
    }
}
static E root_ratio(Chart *s,E u) {
    if(!linear(u,s->x)) {
        QFrac p;
        if(s->u) {
            if(!s->nonlinear || !qf_read(divide(u,s->u),s->x,&p) ||
               p.p.d || p.q.d) return 0;
            return p.p.c[0];
        }
        if(!qf_read(u,s->x,&p) || (!p.p.d && !p.q.d)) return 0;
        s->nonlinear=true;
        s->u=u;
        s->a=diff(u,s->x);
        return one();
    }
    if(s->nonlinear) return 0;
    int d,mem=scratch_mark();
    E *p=cas_dense_poly(u,s->x,&d);
    E a=p[1],b=p[0];
    scratch_release(mem);
    if(d!=1 || empty(a) || depends(u,node(IMAG,0,0))) return 0;
    if(!s->u) {
        s->u=u; s->a=a; s->b=b;
        if(exact(a) && exact(b) && exact(divide(b,a))) {
            s->a=one(); s->b=divide(b,a); s->u=add(s->x,s->b);
        }
    }
    E r=divide(a,s->a);
    return mul(r,s->b)==b?r:0;
}
static bool register_root(Chart *s,E f,E e) {
    E r=root_ratio(s,left(f));
    if(!r || empty(r) || op(r)==REAL) return false;
    if(den(e)%2==0) {
        /* Once an even root fixes the side of the chart, the other
           even roots require nonnegative ratios there. A symbolic
           multiplier is interpreted on this common real domain. */
        int sign=exact(r)?(num(r)>0?1:-1):s->sign;
        if(!sign || (!exact(r) && sign*numeric(r,0,0)<0)) return false;
        if(s->sign && s->sign!=sign) return false;
        s->sign=sign;
    }
    int g=s->n,m=den(e);
    while(m) { int h=g%m; g=m; m=h; }
    int64_t n=(int64_t)(s->n/g)*den(e);
    if(n>INT32_MAX) return false;
    s->n=(int)n;
    Link *link=scratch_try(sizeof *link);
    if(!link) return false;
    *link=(Link){s->links,f,r};
    s->links=link;
    return true;
}
static bool chart_scan(Chart *s,E f) {
    tick();
    if(f==s->x || !depends(f,s->x)) return true;
    E r=exponent(f);
    if(r) return register_root(s,f,r);
    int k=op(f);
    if(k<ADD || k>NEG || (k==POW && !exact(right(f)))) return false;
    return chart_scan(s,left(f)) && (k==NEG || chart_scan(s,right(f)));
}

/* Keep the lowest power of t separate until the Jacobian is applied.
   This permits a pole in the coefficient, e.g. exp(c*sqrt(x))/sqrt(x). */
static E shift(E p,E t,int64_t m) {
    if(m<0 || m>INT32_MAX || (uint64_t)m>=scratch_available()/sizeof(E)) return 0;
    return mul(p,power(t,integer((int)m)));
}
static E pull(const Chart *s,E f,int *order) {
    tick();
    *order=0;
    if(!depends(f,s->x)) return f;
    E sign=integer(s->sign);
    if(f==s->u) { *order=s->n; return sign; }
    if(f==s->x) {
        if(s->nonlinear) return 0;
        if(empty(s->b)) { *order=s->n; return divide(sign,s->a); }
        E u=shift(sign,s->t,s->n);
        return u?divide(sub(u,s->b),s->a):0;
    }
    E e=exponent(f),a=left(f),b=right(f);
    if(e) {
        Link *v=s->links;
        while(v && v->f!=f) v=v->next;
        int64_t j=(int64_t)(s->n/den(e))*num(e);
        if(!v || j< -INT32_MAX || j>INT32_MAX) return 0;
        *order=(int)j;
        E r=mul(sign,v->ratio);
        if(!exact(r)) return power(r,e);
        E factor=power(unary(ABS,r),e);
        return num(r)<0 && num(e)%2?neg(factor):factor;
    }
    int k=op(f),i,j;
    E l=pull(s,a,&i);
    if(!l) return 0;
    if(k==NEG) { *order=i; return neg(l); }
    E r=pull(s,b,&j);
    if(!r) return 0;
    int64_t m;
    if(k==ADD || k==SUB) {
        m=i<j?i:j;
        l=shift(l,s->t,i-m); r=shift(r,s->t,j-m);
        if(!l || !r) return 0;
    } else if(k==POW) {
        if(num(b)<0 && (depends(l,s->t) || empty(l))) return 0;
        m=(int64_t)i*num(b);
    } else {
        if(k==DIV && (depends(r,s->t) || empty(r))) return 0;
        m=(int64_t)i+(k==DIV?-j:j);
    }
    if(m< -INT32_MAX || m>INT32_MAX) return 0;
    *order=(int)m;
    return binary(k,l,r);
}
/* If the phase is C*t^d+B, the differential descends through z=t^d
   exactly when every nonzero coefficient has index jd-1. */
static E descend(E p,E t,int d) {
    int n;
    E *c=cas_dense_poly(p,t,&n),q=zero();
    for(int i=0;i<=n;i++) if(!empty(c[i])) {
        if((i+1)%d) return 0;
        q=add(q,mul(divide(c[i],integer(d)),power(t,integer((i+1)/d-1))));
    }
    return q;
}
static E affine_modes(E f,E x) {
    Chart s={.x=x,.t=var('#'),.phase=zero(),.n=1};
    E coeff=strip_mode(&s,f,false);
    if(!coeff || !s.mode || !chart_scan(&s,s.phase) || !s.links) return 0;
    if(s.nonlinear) {
        /* A general rational u(x) also works if the differential is a
           constant multiple of du. Verify that ratio in Q(x). */
        QFrac r;
        if(empty(s.a) || !qf_read(divide(coeff,s.a),x,&r) || r.p.d || r.q.d) return 0;
        coeff=r.p.c[0];
        s.a=one();
        if(s.sign && (!qf_read(s.u,x,&r) ||
           s.sign*strict_sign(&r.p)*strict_sign(&r.q)<0)) return 0;
    } else if(!chart_scan(&s,coeff)) return 0;
    if(!s.sign) s.sign=1;
    int i,j;
    E t=s.t,u=pull(&s,s.phase,&i),v=pull(&s,coeff,&j);
    if(!u || !v) return 0;
    E back=power(s.sign>0?s.u:neg(s.u),rat(1,s.n));
    int64_t m=(int64_t)j+s.n-1;
    if(i<0) {
        if(depends(u,t) || depends(v,t)) return 0;
        back=divide(one(),back); i=-i; m=-m-2; v=neg(v);
    }
    E phase=shift(u,t,i),p=shift(v,t,m);
    if(!phase || !p) return 0;
    p=mul(divide(integer(s.sign*s.n),s.a),p);
    int d;
    E *h=cas_dense_poly(phase,t,&d);
    if(d>1) {
        int l=1;
        while(l<d && empty(h[l])) l++;
        if(l==d) {
            p=descend(p,t,d);
            if(!p) return 0;
            back=cas_pow_int(back,d);
            phase=add(mul(h[d],t),h[0]);
            h[1]=h[d]; d=1;
        }
    }
    E mode=unary(s.mode,phase),y=0;
    if(!d) {
        E q=risch_rational_extra(p,t);
        if(q) y=mul(q,unary(s.mode,h[0]));
    } else if(d==1) {
        if(numeric(h[1],0,0)==0) return 0;
        y=risch_coeff_extra(node(MUL,p,mode),t);
        if(y && !isfinite(numeric(h[1],0,0))) {
            E q=risch_rational_extra(p,t);
            if(!q) return 0;
            y=piece(node(EQ,h[1],zero()),mul(q,unary(s.mode,h[0])),y);
        }
    } else if(s.mode==EXP) {
        bool ignored=false;
        y=risch_polynomial_exp(node(MUL,p,mode),t,&ignored);
    }
    if(!y) return 0;
    /* Preserve the original phase in the answer. The coordinate change
       affects only the polynomial part of the primitive. */
    if(d) y=subst(y,mode,unary(s.mode,s.phase));
    if(d && s.mode!=EXP) {
        int other=s.mode==SIN?COS:s.mode==COS?SIN:s.mode==SINH?COSH:SINH;
        y=subst(y,unary(other,phase),unary(other,s.phase));
    }
    return subst(y,t,back);
}
E risch_algebraic_extra(E f,E x) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Field k={.x=x};
    E y=solve(&k,f);
    scratch_release(mem);
    if(y && !approximate(y)) return retain_expr(saved,y);
    rewind_pool(saved);
    y=affine_modes(f,x);
    scratch_release(mem);
    if(y && !approximate(y)) return retain_expr(saved,y);
    rewind_pool(saved);
    return 0;
}
