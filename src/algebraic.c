/* Hyperelliptic Hermite reduction over Q(x,y), y^2=P(x), P square-free.
   Handle anti-invariant differentials R(x) dx/y. Coefficients and
   residue tests use rational arithmetic throughout. */
#include "qfield.h"
extern int rational_factor(const E *c,int degree,E *out);

enum { DEG=ROOT_DEG, ORDER=ROOT_DEG+1 };
static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool zero(E a) { return isint(a,0); }
static bool exact(E a) { return op(a)==NUM; }

/* Extract R(x)*y^k. Keep k separate so e.g. P^(-5/2) does not
   overflow the rational parser's degree bound before reduction. */
static E separate(E f,E x,E *p,int *k,int depth) {
    tick();
    *k=0;
    if(f==x || exact(f)) return f;
    if(depth>24) return 0;
    CasView view_f=cas_view(f);
    int opf=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(opf==SQRT || (opf==POW && exact(b) && den(b)==2)) {
        if(*p && *p!=a) return 0;
        *p=a;
        *k=opf==SQRT?1:num(b);
        return *k>=-ROOT_DEG && *k<=ROOT_DEG?one():0;
    }
    if(opf<ADD || opf>NEG) return 0;
    int i,j;
    E u=separate(a,x,p,&i,depth+1);
    if(!u) return 0;
    if(opf==NEG) { *k=i; return neg(u); }
    if(opf==POW) {
        if(!exact(b) || den(b)!=1 || num(b)<-ROOT_DEG || num(b)>ROOT_DEG ||
           (zero(u) && num(b)<0)) return 0;
        *k=i*num(b);
        return *k>=-ROOT_DEG && *k<=ROOT_DEG?power(u,b):0;
    }
    E v=separate(b,x,p,&j,depth+1);
    if(!v || (opf==DIV && zero(v))) return 0;
    if(opf==ADD || opf==SUB) {
        if((i-j)%2) return 0;
        if(i>j) u=mul(u,power(*p,integer((i-j)/2)));
        if(j>i) v=mul(v,power(*p,integer((j-i)/2)));
        *k=i<j?i:j;
    } else *k=opf==MUL?i+j:i-j;
    return *k>=-ROOT_DEG && *k<=ROOT_DEG?binary(opf,u,v):0;
}

/* D=W S, W=gcd(D,P D'). S contains one copy of each non-branch
   pole. For repeated D first remove gcd(D,D'), keeping the remaining
   square-free computations smaller. */
typedef struct { QPoly w,s,m,t; } Factors;
static bool factors(Factors *f,const QPoly *p,const QPoly *denom) {
    QPoly q,g;
    if(!qp_deriv(&q,denom)) return false;
    if(!denom->d || (qp_mul(&g,p,&q) && qp_div(&g,&g,denom))) {
        f->w=*denom;
        qp_set(&f->s,one());
    } else {
        if(squarefree_mod(denom->c,denom->d)) qp_set(&g,one());
        else if(!qp_gcd(&g,denom,&q)) return false;
        if(!qp_div(&f->s,denom,&g)) return false;
        if(qp_mul(&q,p,&f->s) && squarefree_mod(q.c,q.d)) f->w=g;
        else if(!qp_gcd(&q,p,&f->s) || !qp_mul(&f->w,&g,&q) ||
                !qp_div(&f->s,&f->s,&q)) return false;
    }
    /* M=S P, T=S P'/2-M W'/W. */
    return qp_mul(&f->m,&f->s,p) &&
           qp_deriv(&q,&f->w) && qp_mul(&q,&q,&f->m) && qp_div(&q,&q,&f->w) &&
           qp_deriv(&g,p) && qp_mul(&f->t,&g,&f->s) && qp_scale(&f->t,rat(1,2)) &&
           qp_addmul(&f->t,&q,0,integer(-1));
}

/* For a negative even leading term, require a witness that a real
   interval exists before issuing a non-elementarity verdict. */
static bool real_branch(const E *p,int d) {
    if(d%2 || num(p[d])>0) return true;
    for(int i=-2;i<=2;i++) {
        E v=p[d],t=integer(i);
        for(int j=d-1;j>=0;j--) v=add(mul(v,t),p[j]);
        if(exact(v) && num(v)>0) return true;
    }
    return false;
}

/* Remove whole factors P from the answer before printing. This keeps
   y/P^k as 1/P^(k-1/2) instead of displaying a large expanded denominator. */
static E primitive(const E *a,int m,const QPoly *v,E rad,const QPoly *p,E x) {
    while(m && zero(a[m])) m--;
    if(zero(a[m])) return z();
    QFrac r={.q=*v};
    r.p.d=m;
    memcpy(r.p.c,a,(m+1)*sizeof(E));
    int e=1;
    while(r.p.d>=p->d && qp_div(&r.p,&r.p,p)) e+=2;
    while(r.q.d>=p->d && qp_div(&r.q,&r.q,p)) e-=2;
    /* Cancellation shortens the output but is not required for correctness. */
    QFrac shorter=r;
    if(qf_reduce(&shorter)) r=shorter;
    E u=qp_expr(&r.p,x),w=qp_expr(&r.q,x);
    if(e<0) return divide(u,mul(w,power(rad,rat(-e,2))));
    return divide(mul(u,power(rad,rat(e,2))),w);
}

/* Look for G=U+sqrt(c)*y*V, G*=U-sqrt(c)*y*V with norm N=G G*.
   For D=e*ds=S N'/N, dlog(G/G*)=sqrt(c)*B dx/(S y) follows from
       2 S U' - D U = c B V,
       2 P S V' + (P' S - P D) V = B U.
   This is a sufficient test. Failure never proves non-elementarity. */
typedef struct {
    const QPoly *s,*b;
    QPoly m,t,ds;
    E scale;
    int e;
} LogPair;

/* Eliminate U by division in the second equation. Both its remainder
   and the defect of the first equation depend linearly on V. */
static bool defects(const LogPair *l,const QPoly *v,QPoly *u,QPoly *r,QPoly *h) {
    QPoly w;
    if(!qp_deriv(r,v) || !qp_mul(r,r,&l->m) || !qp_scale(r,integer(2)) ||
       !qp_mul(&w,v,&l->t) || !qp_addmul(r,&w,0,one()) || !qp_divrem(r,l->b,u))
        return false;
    return qp_deriv(h,u) && qp_mul(h,h,l->s) && qp_scale(h,integer(2)) &&
           qp_mul(&w,&l->ds,u) && qp_addmul(h,&w,0,integer(-l->e)) &&
           qp_mul(&w,l->b,v) && qp_addmul(h,&w,0,neg(l->scale));
}
static bool fixed_sign(const QPoly *v) {
    if(zero(v->c[0])) return false;
    for(int i=1;i<=v->d;i++) if(!zero(v->c[i]) &&
        (i%2 || (num(v->c[i])<0)!=(num(v->c[0])<0))) return false;
    return true;
}

/* Translate in place: p(t) <- p(t+c). */
static bool translate(QPoly *p,E c) {
    if(!exact(c)) return false;
    if(!zero(c)) for(int i=0;i<p->d;i++) for(int j=p->d-1;j>=i;j--) {
        E t=mul(c,p->c[j+1]);
        if(!exact(t) || !exact(p->c[j]=add(p->c[j],t))) return false;
    }
    return true;
}

/* Degree-independent obstruction for B proportional to (x-r)^(h-1).
   Translate by r and normalize D=P/lc(P). Any logarithmic primitive
   would give a unit U+V sqrt(D) with U'=m x^(h-1) V, m=deg U>=h.
   Eliminating V gives D U''+(D'/2-(h-1)D/x)U'=m^2 x^(2h-2)U.
   On x^j the leading defect is (j^2-m^2)x^(j+2h-2). Each lower
   D_i contributes D_i j(j-h+i/2)x^(j+i-2).

   If all D_i>=0, descending from monic U forces nonnegative U_j
   for j>=h. U_1,...,U_(h-1) vanish by the derivative identity.
   Each i>0 with D_i>0 thus forces j -> j-(2h-i) from every supported
   j>=h. The target must be >=h or zero. Repeating the smallest step
   forces that step itself into the support. It cannot be <h, nor
   can another positive step be larger. If the step exceeds h, D_0
   must vanish too, since its step 2h is active for j>h. */
static bool obstruction(const QPoly *b,const QPoly *p) {
    int h=p->d/2;
    if(p->d%2 || h<2 || b->d!=h-1) return false;
    E r=divide(neg(b->c[h-2]),cas_scale(h-1,b->c[h-1]));
    QPoly t=*b;
    if(!translate(&t,r)) return false;
    for(int i=0;i<t.d;i++) if(!zero(t.c[i])) return false;
    t=*p;
    if(!translate(&t,r)) return false;
    int step=0,twos=0;
    bool many=false;
    /* A complex change x=lambda*z is harmless over C. Try lambda^q=-1,
       where q is the largest power of two dividing every active step. */
    for(int i=0;i<t.d;i++) if(!zero(t.c[i])) {
        int s=t.d-i,q=s&-s;
        if(!twos || q<twos) twos=q;
    }
    bool plain=true,turned=true;
    for(int i=0;i<t.d;i++) if(!zero(t.c[i])) {
        int s=t.d-i;
        bool negated=(num(t.c[i])<0)!=(num(t.c[t.d])<0);
        if(negated) plain=false;
        if(negated!=((s/twos)%2!=0)) turned=false;
        if(i) { if(step) many=true; step=s; }
    }
    return (plain || turned) &&
           (many || (step && (step<h || (step>h && !zero(t.c[0])))));
}

/* Continued fraction of sqrt(D), D=P/lc(P). A complete quotient is
   (sqrt(D)+p)/q. Keeping q and both convergents monic avoids the
   alternating growth of rational denominators in the ordinary CF. */
typedef struct { QPoly d,a0,p,q,u,v,up,vp,t,a; } Pell;
static bool advance(QPoly *u,QPoly *up,const QPoly *a,E c) {
    QPoly next;
    if(!qp_mul(&next,a,u) || !qp_addmul(&next,up,0,c)) return false;
    *up=*u;
    *u=next;
    return true;
}
static bool convergent(Pell *f,const QPoly *p) {
    int h=p->d/2;
    f->d=*p;
    if(!qp_scale(&f->d,divide(one(),p->c[p->d]))) return false;
    /* A0 is the polynomial part of sqrt(D) at infinity. */
    f->a0.d=h;
    E *a0=f->a0.c,prev=one();
    a0[h]=one();
    for(int i=h-1;i>=0;i--) {
        E t=f->d.c[h+i];
        for(int j=i+1;j<h;j++) t=cas_sub_mul(t,a0[j],a0[h+i-j]);
        if(!exact(a0[i]=divide(t,integer(2)))) return false;
    }
    f->u=f->p=f->a0;
    qp_set(&f->q,one());
    qp_set(&f->v,one());
    qp_set(&f->up,one());
    qp_set(&f->vp,z());
    for(;;) {
        tick();
        f->t=f->d;
        if(!qp_mul(&f->a,&f->p,&f->p) || !qp_addmul(&f->t,&f->a,0,integer(-1)) ||
           !qp_div(&f->q,&f->t,&f->q) || qp_zero(&f->q) || f->q.d>=h) return false;
        if(!f->q.d) return true; /* candidate with constant norm */
        E c=f->q.c[f->q.d];
        f->t=f->a0;
        if(!qp_scale(&f->q,divide(one(),c)) || !qp_addmul(&f->t,&f->p,0,one()) ||
           !qp_divrem(&f->t,&f->q,&f->a) || !f->a.d || f->u.d+f->a.d>DEG)
            return false;
        f->p=f->a0;
        if(!qp_addmul(&f->p,&f->t,0,integer(-1))) return false;
        /* z_(i-1)=a_(i-1)+c/z_i, so the monic recurrence uses
           c/(lc(a_i) lc(a_(i-1))) times the previous convergent. */
        E lc=f->a.c[f->a.d];
        c=divide(c,mul(lc,prev));
        if(!exact(c) || !qp_scale(&f->a,divide(one(),lc)) ||
           !advance(&f->u,&f->up,&f->a,c) || !advance(&f->v,&f->vp,&f->a,c))
            return false;
        prev=lc;
    }
}

/* Certify U'=W V and 2 D V'+D' V=2 W U. They imply constant norm
   U^2-D V^2 (nonzero since D is square-free) and dlog(U+V sqrt(D))
   =W dx/sqrt(D). Check by coefficient to avoid storing a product of
   twice the input degree. No numerical zero tests are used. */
static bool verify_unit(Pell *f) {
    QPoly *w=&f->t,*u=&f->u,*v=&f->v,*d=&f->d;
    if(qp_zero(v) || !qp_deriv(w,u) || !qp_div(w,w,v) ||
       w->d!=d->d/2-1 || v->d+d->d/2!=u->d) return false;
    for(int k=0;k<=w->d+u->d;k++) {
        int saved=mark();
        E r=z();
        for(int i=0;i<=d->d;i++) {
            int j=k+1-i;
            if(j>=0 && j<=v->d)
                r=add(r,mul(integer(2*j+i),mul(d->c[i],v->c[j])));
        }
        for(int i=0;i<=w->d;i++) {
            int j=k-i;
            if(j>=0 && j<=u->d)
                r=cas_sub_mul(r,integer(2),mul(w->c[i],u->c[j]));
        }
        if(!exact(r) || !zero(r)) return false;
        rewind_pool(saved);
    }
    return true;
}

static bool reciprocal(QPoly *v,int d,E r);
static E unit_value(Pell *f,E k,E a,E x,E y,E center) {
    bool sign_u=fixed_sign(&f->u),sign_v=fixed_sign(&f->v);
    E denom=one();
    if(center) {
        /* Homogenize in x-center. This retains the sign of t^h y
           without ever replacing it by a principal square root. */
        denom=power(sub(x,center),integer(f->u.d));
        if(!reciprocal(&f->u,f->u.d,z()) || !reciprocal(&f->v,f->v.d,z()) ||
           !translate(&f->u,neg(center)) || !translate(&f->v,neg(center))) return 0;
    }
    E r=unary(SQRT,unary(ABS,a)),u=mul(r,qp_expr(&f->u,x));
    E v=mul(qp_expr(&f->v,x),y),g;
    if(num(a)>0) g=cas_log_abs(divide(add(u,v),denom));
    else if(!center && !f->v.d) {
        /* V=1 gives P=a U^2+c. Use asin on each open real branch. */
        E t=f->u.c[0],c=mul(a,cas_sub_mul(f->d.c[0],t,t));
        if(!exact(c) || num(c)<=0) return 0;
        g=unary(ASIN,divide(u,unary(SQRT,c)));
    }
    else if(sign_u) g=neg(unary(ATAN,divide(v,u)));
    else if(sign_v) g=unary(ATAN,divide(u,v));
    else return 0;
    return mul(divide(k,r),g);
}

static __attribute__((noinline)) E pell(const QPoly *b,const QPoly *p,
                                        E x,E y,E center,bool *proved) {
    if(obstruction(b,p)) { *proved=real_branch(p->c,p->d); return 0; }
    Pell *f=scratch_try(sizeof *f);
    if(!f || !convergent(f,p) || !verify_unit(f)) return 0;
    QPoly *w=&f->t;
    E k=divide(b->c[b->d],w->c[w->d]);
    if(!exact(k)) return 0;
    /* Every elementary log product here is a unit: grouping coefficients
       over Q cancels its finite divisor. The divisor at the two infinities
       embeds units modulo constants in Z. Thus any ONE certified nontrivial
       unit spans all possible log differentials. A failed search alone
       gives no such obstruction. */
    for(int i=0;i<b->d;i++) {
        E t=mul(k,w->c[i]);
        if(!exact(t)) return 0;
        if(t!=b->c[i]) { *proved=real_branch(p->c,p->d); return 0; }
    }
    return unit_value(f,k,p->c[p->d],x,y,center);
}

/* Atan may use a denominator that changes sign only outside y^2=P.
   The two Sturm queries count the distinct real roots and sum the
   signs of P there. A common zero need not be accepted. */
static bool off_curve(const QPoly *v,const QPoly *p) {
    QPoly w;
    int count,sign;
    return !qp_zero(v) && qp_deriv(&w,v) && qp_variation(v,&w,&count) &&
           (!count || (qp_mul(&w,&w,p) && qp_divrem(&w,v,NULL) &&
                       qp_variation(v,&w,&sign) && sign==-count));
}

static __attribute__((noinline)) E log_pair(const LogPair *l,int degree,E x,E rad,
                                           const QPoly *p) {
    QPoly u,v,r,h;
    if(degree<0 || degree+l->m.d-1>ROOT_DEG) return 0;
    if(degree) {
        int rows=l->b->d+ORDER,stride=degree+1;
        E *a=scratch_try((size_t)rows*stride*sizeof(E));
        if(!a) return 0;
        for(int j=0;j<=degree;j++) {
            v.d=j; v.c[j]=integer(j==degree?-1:1);
            if(!defects(l,&v,&u,&r,&h)) return 0;
            for(int i=0;i<l->b->d;i++) a[i*stride+j]=qp_at(&r,i);
            for(int i=0;i<=h.d;i++) a[(i+l->b->d)*stride+j]=h.c[i];
            v.c[j]=z();
        }
        if(exact_solve(a,rows,degree,v.c)!=1) return 0;
    }
    v.d=degree;
    v.c[degree]=one();
    if(!defects(l,&v,&u,&r,&h) || !qp_zero(&h) || !qp_zero(&r) || qp_zero(&u))
        return 0;
    E k=unary(SQRT,unary(ABS,l->scale)),scale=k;
    if(exact(k)) {
        QPoly smaller=u;
        if(qp_scale(&smaller,divide(one(),k))) { u=smaller; scale=one(); }
    }
    E a=qp_expr(&u,x),b=mul(scale,mul(qp_expr(&v,x),unary(SQRT,rad)));
    if(num(l->scale)>0) {
        E t=l->e?divide(add(b,a),sub(b,a)):add(a,b);
        return mul(divide(integer(l->e?1:2),k),cas_log_abs(t));
    }
    /* Use a chart whose denominator has no zero inside a real branch. */
    E angle;
    if(fixed_sign(&u)) angle=unary(ATAN,divide(b,a));
    else if(fixed_sign(&v)) angle=neg(unary(ATAN,divide(a,b)));
    else if(off_curve(&u,p)) angle=unary(ATAN,divide(b,a));
    else if(off_curve(&v,p)) angle=neg(unary(ATAN,divide(a,b)));
    else return 0;
    return mul(divide(integer(2),k),angle);
}

/* Reciprocal squared residues A/Q=P(S')^2/B^2 in the quotient ring.
   The modulus s may also be a proper factor of S. */
static bool residues(const QPoly *p,const QPoly *s,const QPoly *b,const QPoly *ds,
                     QPoly *a,QPoly *q) {
    *q=*b;
    return qp_mul(a,p,ds) && qp_divrem(a,s,NULL) && qp_mul(a,a,ds) &&
           qp_divrem(a,s,NULL) && qp_divrem(q,s,NULL) && qp_mul(q,q,q) &&
           qp_divrem(q,s,NULL) && !qp_zero(q);
}
static E residue_scale(const QPoly *p,const QPoly *s,const QPoly *b,const QPoly *ds) {
    QPoly a,q;
    if(!residues(p,s,b,ds,&a,&q) || q.d!=a.d) return 0;
    E t=divide(a.c[a.d],q.c[q.d]);
    if(!exact(t) || zero(t) || !qp_addmul(&a,&q,0,neg(t)) || !qp_zero(&a)) return 0;
    return t;
}

/* Select all poles sharing one value. Verify the gcd by an exact
   division before removing any factor. */
static __attribute__((noinline)) E residue_block(const QPoly *p,const QPoly *s,
                  const QPoly *b,const QPoly *ds,QPoly *block) {
    QPoly a,q;
    if(s->d<2 || !residues(p,s,b,ds,&a,&q)) return 0;
    block->d=rational_factor(s->c,s->d,block->c);
    E c=block->d && block->d<s->d?residue_scale(p,block,b,ds):0;
#ifdef CAS_GIII
    if(!c) {
        extern bool cas_two_values(const QPoly *,const QPoly *,const QPoly *,QPoly *);
        int mem=scratch_mark();
        bool found=cas_two_values(&a,&q,s,block);
        scratch_release(mem);
        if(found && qp_div(&q,s,block)) return residue_scale(p,block,b,ds);
        return 0;
    }
#endif
    if(!c || !qp_addmul(&a,&q,0,neg(c)) || qp_zero(&a) ||
       !qp_gcd(block,s,&a) || !block->d || block->d>=s->d) return 0;
    return c;
}

/* Distinct squared residues may differ by rational squares. Recover
   the primitive integer orders of the norm without expanding it.
   If N=const*prod(F_i^m_i), then c/m_i^2=P(S')^2/B^2 mod F_i.
   For a new block take sqrt(c/value)=a/b in lowest terms. Multiply
   all previous orders by b and append a. Thus ds=sum m_i F_i' S/F_i
   stays of degree < deg S. The resulting candidate must still pass
   BOTH polynomial identities in log_pair. */
static __attribute__((noinline)) E norm_orders(const QPoly *p,LogPair *l,int *degree) {
    QPoly rem=*l->s,block,t,ds;
    E scale=one();
    int total=0;
    qp_set(&ds,z());
    while(rem.d) {
        tick();
        block=rem;
        E v=total?residue_scale(p,&rem,l->b,&l->ds):0;
        if(!v) v=residue_block(p,&rem,l->b,&l->ds,&block);
        if(!v) return 0;
        if(!total) scale=v;
        E ratio=divide(scale,v);
        if(!exact(ratio) || num(ratio)<=0 || num(ratio)>DEG*DEG ||
           den(ratio)>DEG*DEG) return 0;
        int a=(int)sqrt(num(ratio)),b=(int)sqrt(den(ratio));
        total=total*b+a*block.d;
        if(total>DEG || a*a!=num(ratio) || b*b!=den(ratio)) return 0;
        scale=mul(scale,integer(b*b));
        if(!exact(scale) || !qp_div(&rem,&rem,&block) || !qp_div(&t,l->s,&block) ||
           !qp_deriv(&block,&block) || !qp_mul(&t,&t,&block) ||
           !qp_scale(&ds,integer(b)) || !qp_addmul(&ds,&t,0,integer(a))) return 0;
    }
    l->ds=ds;
    *degree=total;
    return scale;
}

static __attribute__((noinline)) E logarithm(const QPoly *b,const QPoly *s,
                                             const QPoly *p,E x,E rad) {
    int d=p->d,j=s->d,order=2*b->d+2-d-2*j;
    if(order>0 || (!j && order<0)) return 0;
    LogPair l={.b=b,.s=s};
    QPoly ds_p;
    int step=j;
    if(!qp_deriv(&l.ds,s) || !qp_mul(&l.m,s,p)) return 0;
    E base=j?residue_scale(p,s,b,&l.ds):one();
    if(!base && j>1) base=norm_orders(p,&l,&step);
    if(!base || !qp_mul(&ds_p,&l.ds,p)) return 0;
    /* At infinity the difference of the two pole orders is fixed by
       the residue. When S=1, enumerate the pole order of a unit. */
    E ratio=order==0?divide(mul(p->c[d],power(s->c[j],integer(2))),
                            power(b->c[b->d],integer(2))):one();
    if(!exact(ratio)) return 0;
    int saved=mark(),mem=scratch_mark(),cost=0;
    for(int m=j?1:d/2;m*(j?step:2)<=ROOT_DEG;m++) {
        rewind_pool(saved);
        scratch_release(mem);
        l.e=j?m:0;
        int norm=step*m,delta=j?0:2*m;
        l.scale=mul(j?base:ratio,integer(j?m*m:4*m*m));
        if(!exact(l.scale)) continue;
        if(j && !order) {
            E r=divide(l.scale,ratio);
            if(!exact(r) || num(r)<=0 || den(r)!=1) continue;
            delta=(int)sqrt(num(r));
            if(delta*delta!=num(r)) continue;
        }
        /* Either V supplies the norm's top term or U does. In the
           latter case use B U = 2 P S V' + (P'S-P D)V. */
        int v=norm+delta-d,alt=norm+order-d;
        if(!qp_deriv(&l.t,p) || !qp_mul(&l.t,&l.t,s) ||
           !qp_addmul(&l.t,&ds_p,0,integer(-l.e)))
            continue;
        for(int i=0;i<2;i++) {
            int n=i?alt:v;
            if(n<0 || n%2 || (i && (!order || norm%2 || n==v))) continue;
            n/=2;
            /* Bound simultaneous coefficient work for inconclusive
               searches, independent of the number of AST nodes. */
            cost+=n+1;
            if(cost>2*ORDER) return 0;
            int trial=mark();
            E ans=log_pair(&l,n,x,rad,p);
            scratch_release(mem);
            if(ans) return ans;
            rewind_pool(trial);
        }
    }
    return 0;
}

/* If B/(S P') belongs to Q(P), t=y reduces the entire differential
   to a rational integral. This also separates multiple groups of
   finite residues whose squares need not agree. */
static bool in_base(QPoly *v,const QPoly *p) {
    QPoly a={.d=0},q;
    while(v->d) {
        if(v->d<p->d || !qp_divrem(v,p,&q) || v->d) return false;
        a.c[a.d++]=v->c[0];
        *v=q;
    }
    a.c[a.d]=v->c[0];
    *v=a;
    return true;
}
static __attribute__((noinline)) E subfield(const QFrac *f,const QPoly *p,E y) {
    QFrac r=*f;
    QPoly d;
    if(!qp_deriv(&d,p)) return 0;
    if(!qp_div(&r.p,&r.p,&d) &&
       (!qp_mul(&r.q,&r.q,&d) || !qf_reduce(&r))) return 0;
    if(!in_base(&r.p,p) || !in_base(&r.q,p)) return 0;
    E t=var('8'),arg=power(t,integer(2));
    E a=risch_base(mul(integer(2),qf_expr(&r,arg)),t);
    return a?subst(a,t,y):0;
}

/* v <- t^d v(r+1/t). */
static bool reciprocal(QPoly *v,int d,E r) {
    if(d>DEG || v->d>d || !translate(v,r)) return false;
    while(v->d<d) v->c[++v->d]=z();
    for(int i=0;2*i<d;i++) {
        E c=v->c[i]; v->c[i]=v->c[d-i]; v->c[d-i]=c;
    }
    while(v->d && zero(v->c[v->d])) v->d--;
    return true;
}
static E at(const QPoly *p,E r) {
    E c=p->c[p->d];
    for(int j=p->d-1;j>=0;j--) c=add(mul(c,r),p->c[j]);
    return c;
}

/* x=l+1/(t+1/(r-l)) maps t>0 onto (l,r). After clearing the
   denominator, coefficients of one sign certify no zero inside. */
static bool no_cut(const QPoly *p,E l,E r) {
    if(!p->d) return !qp_zero(p);
    QPoly q=*p;
    if(!reciprocal(&q,q.d,l) || !translate(&q,divide(one(),sub(r,l)))) return false;
    for(int i=0;i<q.d;i++) if(!zero(q.c[i]) &&
        (num(q.c[i])<0)!=(num(q.c[q.d])<0)) return false;
    return true;
}

/* Independent obstruction using a compact real oval. If all residues
   are real, regroup the Liouville coefficients over Q. Products with
   nonreal independent coefficients have zero divisor, so every period
   must be purely imaginary. But a sign-definite differential on a real
   oval has nonzero real period (the two sheet integrals add). For
   imaginary residues use the real curve Y^2=-P and multiply by i.
   Rational samples only bracket an oval; the sign test on the entire
   bracket is exact. Failure to bracket one proves nothing. */
static bool oval(const QPoly *b,const QPoly *s,const QPoly *p) {
    int sign=2*(b->d-s->d+1)==p->d?(num(p->c[p->d])>0?1:-1):0;
    QPoly q=*s,l;
    while(q.d) {
        if(q.d==1) l=q;
        else if(rational_factor(q.c,q.d,l.c)!=1) {
            QPoly ds;
            if(!qp_deriv(&ds,s)) return false;
            E c=residue_scale(p,s,b,&ds);
            if(!c || (sign && (num(c)>0)!=(sign>0))) return false;
            sign=num(c)>0?1:-1;
            break;
        } else l.d=1;
        E r=divide(neg(l.c[0]),l.c[1]);
        if(!exact(r) || !qp_div(&q,&q,&l)) return false;
        E c=at(p,r);
        if(!exact(c) || zero(c) || (sign && (num(c)>0)!=(sign>0))) return false;
        sign=num(c)>0?1:-1;
    }
    if(!sign || (sign<0 && !real_branch(p->c,p->d))) return false;
    E lo=0;
    bool inside=false;
    for(int i=-12;i<=12;i++) {
        E t=rat(i,2);
        int saved=mark();
        E c=at(p,t);
        bool known=exact(c),good=known && !zero(c) && ((num(c)>0)==(sign>0));
        rewind_pool(saved);
        if(!known) continue;
        if(good) inside=true;
        else {
            if(lo && inside && no_cut(b,lo,t) && no_cut(s,lo,t)) return true;
            rewind_pool(saved);
            lo=t;
            inside=false;
        }
    }
    return false;
}

/* A rational pole r can be sent to infinity by t=1/(x-r),
   Y=t^h y. Keep this signed Y, even on the other side of r.
   A certified unit there supplies W(t)dt/Y, or equivalently
   -(x-r)^(h-1) W(1/(x-r)) dx/((x-r)y). Subtract it only after
   matching the two residues and checking exact divisibility.
   A null root selects the original two points at infinity. */
static __attribute__((noinline)) E remove_unit(QFrac *q,const QPoly *p,E x,
                                               E y,E r,bool *proved) {
    int h=(p->d+1)/2;
    QPoly d=*p,w,q0=q->q,b=q->p;
    if(r) {
        if(!reciprocal(&d,2*h,r) || d.d!=2*h) return 0;
        if(q0.d==1 && b.d<h) {
            /* Only this pair of simple poles remains. The entire
               numerator can be tested in the reciprocal coordinate. */
            if(!zero(at(&q0,r)) || !reciprocal(&b,h-1,r) || b.d!=h-1 ||
               !qp_scale(&b,divide(integer(-1),q0.c[1]))) return 0;
            E a=pell(&b,&d,x,y,r,proved);
            if(a) { qp_set(&q->p,z()); qp_set(&q->q,one()); }
            return a;
        }
    } else if(p->d%2 || b.d!=q0.d+h-1) return 0;
    Pell *f=scratch_try(sizeof *f);
    if(!f || !convergent(f,&d) || !verify_unit(f)) return 0;
    w=f->t;
    QPoly l={.d=1};
    if(r) {
        l.c[0]=neg(r); l.c[1]=one();
        if(!qp_div(&q0,&q0,&l) || !reciprocal(&w,h-1,z()) ||
           !translate(&w,l.c[0])) return 0;
    }
    if(!qp_mul(&w,&w,&q0)) return 0;
    E v=r?at(&w,r):w.c[w.d],u=r?at(&b,r):b.c[b.d];
    if(!exact(v) || !exact(u) || zero(v)) return 0;
    E k=divide(u,v);
    if(!exact(k) || zero(k) || !qp_addmul(&b,&w,0,neg(k)) ||
       (r?!qp_div(&b,&b,&l):b.d>=q->p.d)) return 0;
    E a=unit_value(f,r?neg(k):k,d.c[d.d],x,y,r);
    if(a) { q->q=q0; q->p=b; }
    return a;
}

/* A separate log supported on F | S may leave a holomorphic term.
   For a simple norm U^2-c P V^2=const*F, its residues require
        S' U + c B V = 0 (mod F).
   Reconstruct U,V by rational interpolation with V monic. The
   norm-dominated degree bounds give a small rectangular system. */
static __attribute__((noinline)) bool interpolate_pair(const QPoly *f,const QPoly *ds,
                    const QPoly *b,E c,int n,QPoly *u,QPoly *v) {
    int rows=f->d,d=rows/2+1,cols=d+n;
    if(cols>rows) return false;
    E *m=scratch_try(rows*(cols+1)*sizeof(E)),y[ORDER];
    QPoly r,t;
    if(!m) return false;
    for(int j=0;j<=cols;j++) {
        if(!j) r=*ds;
        else if(j==d) { r=*b; if(!qp_scale(&r,c)) return false; }
        else {
            qp_set(&t,z());
            if(!qp_addmul(&t,&r,1,one())) return false;
            r=t;
        }
        if(!qp_divrem(&r,f,NULL) || (j==cols && !qp_scale(&r,integer(-1)))) return false;
        for(int i=0;i<rows;i++) m[i*(cols+1)+j]=qp_at(&r,i);
    }
    if(exact_solve(m,rows,cols,y)!=1) return false;
    u->d=d-1;
    while(u->d && zero(y[u->d])) u->d--;
    for(int i=0;i<=u->d;i++) u->c[i]=y[i];
    v->d=n;
    for(int i=0;i<n;i++) v->c[i]=y[d+i];
    v->c[n]=one();
    return !qp_zero(u);
}

static __attribute__((noinline)) E separate_log(QFrac *q,const QPoly *p,E x,E rad) {
    QPoly ds,f,other,remaining=q->q;
    if(q->q.d<4 || !qp_deriv(&ds,&q->q)) return 0;
    int mem=scratch_mark();
    while(remaining.d>=p->d) {
        f=remaining;
        E c=remaining.d<q->q.d?residue_scale(p,&f,&q->p,&ds):0;
        if(!c) c=residue_block(p,&remaining,&q->p,&ds,&f);
        if(!c || !qp_div(&remaining,&remaining,&f) || !qp_div(&other,&q->q,&f)) return 0;
        int saved=mark();
        for(int n=0;2*n+p->d<=f.d;n++) {
            rewind_pool(saved);
            scratch_release(mem);
            QPoly u,v,w,b;
            if(!interpolate_pair(&f,&ds,&q->p,c,n,&u,&v)) continue;
            /* Recover b=(2 F U'-F' U)/(c V). Require exact removal
               from B/S, then rederive the primitive independently. */
            if(!qp_deriv(&b,&u) || !qp_mul(&b,&b,&f) || !qp_scale(&b,integer(2)) ||
               !qp_deriv(&w,&f) || !qp_mul(&w,&w,&u) || !qp_addmul(&b,&w,0,integer(-1)) ||
               !qp_div(&b,&b,&v) || !qp_scale(&b,divide(one(),c)) || qp_zero(&b)) continue;
            w=q->p;
            if(!qp_mul(&u,&b,&other) || !qp_addmul(&w,&u,0,integer(-1)) ||
               !qp_div(&w,&w,&f)) continue;
            scratch_release(mem);
            E a=logarithm(&b,&f,p,x,rad);
            if(a) { q->p=w; q->q=other; return a; }
        }
        rewind_pool(saved);
        scratch_release(mem);
    }
    return 0;
}

/* The remaining poles can require independent logarithms. Try a
   common norm, a rational subfield, then separate rational pole pairs.
   A failed construction is inconclusive. */
static __attribute__((noinline)) E finite_logs(QFrac *q,const QPoly *p,E x,E rad,
                                               E *part,bool *proved) {
    E y=unary(SQRT,rad);
    int mem=scratch_mark();
    while(q->q.d && !qp_zero(&q->p)) {
        int saved=mark();
        E a=remove_unit(q,p,x,y,0,proved);
        scratch_release(mem);
        if(!a && q->q.d==1) {
            rewind_pool(saved);
            E r=divide(neg(q->q.c[0]),q->q.c[1]);
            if(exact(r)) a=remove_unit(q,p,x,y,r,proved);
            scratch_release(mem);
            if(*proved) return 0;
        }
        if(!a) {
            rewind_pool(saved);
            a=logarithm(&q->p,&q->q,p,x,rad);
            scratch_release(mem);
            if(a) return add(*part,a);
            rewind_pool(saved);
            a=subfield(q,p,y);
            scratch_release(mem);
            if(a) return add(*part,a);
            rewind_pool(saved);
            a=separate_log(q,p,x,rad);
            scratch_release(mem);
        }
        if(!a && q->q.d>1) {
            rewind_pool(saved);
            E r=z();
            if(!zero(q->q.c[0])) {
                QPoly l;
                if(rational_factor(q->q.c,q->q.d,l.c)!=1) return 0;
                r=divide(neg(l.c[0]),l.c[1]);
                if(!exact(r)) return 0;
            }
            a=remove_unit(q,p,x,y,r,proved);
            scratch_release(mem);
        }
        if(!a) return 0;
        *part=add(*part,a);
    }
    return qp_zero(&q->p)?*part:0;
}

static bool no_log_sum(const QPoly *b,const QPoly *s,const QPoly *p) {
    if(oval(b,s,p)) return true;
#ifdef CAS_GIII
    extern bool risch_cartier(const QPoly *,const QPoly *,const QPoly *);
    return real_branch(p->c,p->d) && risch_cartier(b,s,p);
#else
    return false;
#endif
}

static E remainder_term(const QPoly *b,const QPoly *s,const QPoly *p,
                        E x,E rad,bool *proved) {
    if(qp_zero(b)) return z();
    /* Finite poles are at most simple. After trace and odd projection
       an exact part must therefore be d(H y), H polynomial. Its pole
       at infinity has order >=1+e*d/2 (e=ramification index). But
       the reduced differential has order 1+e*(deg B-deg S+1-d/2),
       strictly smaller. A log term has at most a simple pole. */
    int excess=2*(b->d-s->d+1)-p->d;
    if(excess>0) { *proved=real_branch(p->c,p->d); return 0; }
    /* B/(S y) has opposite simple residues on the two sheets above
       every root of S. They all vanish if and only if S divides B. */
    QPoly c;
    E part=z();
    if(!qp_div(&c,b,s)) {
        QFrac rem={.p=*b,.q=*s};
        if(!qf_reduce(&rem) || !rem.q.d) return logarithm(b,s,p,x,rad);
        E result=finite_logs(&rem,p,x,rad,&part,proved);
        if(!result && !*proved && rem.q.d) *proved=no_log_sum(&rem.p,&rem.q,p);
        if(result || *proved || rem.q.d) return result;
        if(!qp_div(&c,&rem.p,&rem.q)) return 0;
        excess=2*(c.d+1)-p->d;
    }
    if(c.d>p->d-2 || qp_zero(&c)) return 0;
    /* By Liouville's theorem and trace, an elementary differential
       is exact plus a sum of constant multiples of dlog terms.
       If all residues vanish that sum vanishes: choose a Q-basis
       of constants and clear denominators. Each resulting product
       has divisor zero and is constant. A primitive of C dx/y would
       have no finite poles, hence its odd part would be a polynomial
       times y. Differentiation gives degree at least d-1, impossible. */
    if(excess<0) {
        *proved=real_branch(p->c,p->d);
        return 0;
    }
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E result=pell(&c,p,x,unary(SQRT,rad),0,proved);
    scratch_release(mem);
    if(result || *proved) return result?add(part,result):0;
    rewind_pool(saved);
    QPoly unit;
    qp_set(&unit,one());
    result=logarithm(&c,&unit,p,x,rad);
    if(!result) *proved=no_log_sum(&c,&unit,p);
    return result?add(part,result):0;
}

/* Given f=N/(D y), match N=M A'+T A + B W.
   Then f dx=d(A y/W)+B dx/(S y), deg B<=deg M-2. This reduces
   repeated poles, including those which are not branch points. */
static __attribute__((noinline)) E reduce(E x,E rad,const QPoly *p,
                                          const QFrac *rational,bool *proved) {
    const QPoly *u=&rational->p,*v=&rational->q;
    Factors *f=scratch_try(sizeof *f);
    if(!f || !factors(f,p,v)) return 0;
    int d=f->m.d,cols=u->d-d+2;
    if(cols<f->w.d) cols=f->w.d;
    int rows=cols+d-1;
    if(rows>ORDER) return 0;
    /* Already reduced: don't allocate a large scalar identity matrix. */
    if(!cols) {
        QPoly b=*u;
        if(!qp_scale(&b,divide(one(),f->w.c[0]))) return 0;
        return remainder_term(&b,&f->s,p,x,rad,proved);
    }
    E y[ORDER];
    int mem=scratch_mark();
    E *a=scratch_try((size_t)rows*(rows+1)*sizeof(E));
    if(!a) return 0;
    for(int i=0;i<rows;i++) {
        E *r=a+i*(rows+1);
        for(int j=0;j<cols;j++) {
            r[j]=add(mul(integer(j),qp_at(&f->m,i-j+1)),qp_at(&f->t,i-j));
            if(!exact(r[j])) return 0;
        }
        for(int j=0;j<d-1;j++) r[cols+j]=qp_at(&f->w,i-j);
        r[rows]=qp_at(u,i);
    }
    if(exact_solve(a,rows,rows,y)!=1) return 0;
    /* Check the full identity over Q before using either conclusion. */
    for(int i=0;i<rows;i++) {
        int saved=mark();
        E *r=a+i*(rows+1),sum=z();
        for(int j=0;j<rows;j++) if(!zero(r[j]) && !zero(y[j]))
            sum=cas_add_mul(sum,r[j],y[j]);
        if(!exact(sum) || sum!=r[rows]) return 0;
        rewind_pool(saved);
    }
    scratch_release(mem);
    QPoly b={.d=d-2};
    memcpy(b.c,y+cols,(d-1)*sizeof(E));
    while(b.d && zero(b.c[b.d])) b.d--;
    E tail=remainder_term(&b,&f->s,p,x,rad,proved);
    if(!tail) return 0;
    return add(primitive(y,cols-1,&f->w,rad,p,x),tail);
}

#ifdef CAS_GIII
/* Write P Q=H^2 D with D square-free. On each open component away
   from the finitely many zeros and poles,
     R (sqrt(P/Q))^k = +/- R (P/Q)^((k+1)/2) Q/H /sqrt(D).
   A non-elementarity obstruction is invariant under this sign. Never
   return a primitive from this signed chart: the branch-aware methods
   retain responsibility for matching constants at real sign changes. */
static bool normalized_obstruction(const QFrac *curve,const QFrac *r,int k,E x) {
    QPoly d;
    QFrac scale={.p=curve->q},b=*r;
    if(!qp_mul(&d,&curve->p,&curve->q) || !qp_desquare(&d,&scale.q) || d.d<3)
        return false;
    if(!real_branch(d.c,d.d)) return false;
    int e=(k+1)/2;
    for(int i=0;i<(e<0?-e:e);i++) if(!qf_op(&b,e>0?MUL:DIV,&b,curve)) return false;
    if(!qf_op(&b,MUL,&b,&scale) || qp_zero(&b.p)) return false;
    bool proof=false;
    E candidate=reduce(x,qp_expr(&d,x),&d,&b,&proof);
    return !candidate && proof;
}
#endif

static E integrate(E f,E x,bool *proved) {
    E rad=0;
    int k;
    E coeff=separate(f,x,&rad,&k,0);
    if(!coeff || !rad || !(k%2)) return 0;
    QFrac curve,r;
    if(!qf_read(rad,x,&curve)) return 0;
    QPoly *p=&curve.p;
    bool change=curve.q.d!=0;
    if(p->d+curve.q.d<3 || p->d+curve.q.d>DEG) return 0;
    if(!change && !squarefree_mod(p->c,p->d)) {
        QPoly d,g;
        if(!qp_deriv(&d,p) || !qp_gcd(&g,p,&d)) return 0;
        change=g.d!=0;
    }
    if(change) {
#ifdef CAS_GIII
        if(qf_read(coeff,x,&r)) *proved=normalized_obstruction(&curve,&r,k,x);
#endif
        return 0;
    }
    /* A denominator need not be minimal. When cancellation overflows,
       keep the exact unscaled input and certify the full identity. */
    int saved=mark();
    if(!qf_read(coeff,x,&r)) {
        rewind_pool(saved);
        if(!qf_sparse(coeff,x,&r)) return 0;
    }
    if(qp_zero(&r.p)) return z();
    /* y^k=P^((k+1)/2)/y, including negative half-integer powers. */
    for(int i=0;i<(k+1)/2;i++) if(!qp_mul(&r.p,&r.p,p)) return 0;
    for(int i=0;i<(-k-1)/2;i++) if(!qp_mul(&r.q,&r.q,p)) return 0;
    return reduce(x,rad,p,&r,proved);
}

E algebraic_int(E f,E x,bool *proved) {
    *proved=false;
    int saved=mark(),base=scratch_mark();
    E r=integrate(f,x,proved);
    scratch_release(base);
    if(!r) rewind_pool(saved);
    return r;
}
