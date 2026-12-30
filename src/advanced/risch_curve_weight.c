/* Algebraic products with rational weights. On any regular real
   interval F=product H_i(x)^e_i has logarithmic derivative L in Q(x),
   even with dependent generators and distinct root orders. To integrate
   B*F seek Y in Q(x) with Y'+LY=B. Keep large powers in F unexpanded.
   Only a verified differential identity yields a result; none of the
   coefficient or degree bounds below implies non-elementarity. */
#include "qfield.h"

extern bool risch_order_digits(E,int64_t,E *,E *);
enum { NF=12 };
typedef struct {
    E x,h[NF],e[NF];
    int n;
    bool radical,bounds;
    int64_t order,next;
} Product;

static E one(void) { return integer(1); }
static E zero(void) { return integer(0); }
static void constant(QFrac *a,E e) {
    qp_set(&a->p,e);
    qp_set(&a->q,one());
}

static E extract(E f,Product *s,bool inverse) {
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    tick();
    if(k==MUL || k==DIV || k==NEG) {
        E u=extract(a,s,inverse);
        E v=b?extract(b,s,inverse^(k==DIV)):0;
        if(!u || (b && !v)) return 0;
        if(k==NEG) return node(NEG,u,0);
        if(isint(v,1)) return u;
        if(k==MUL && isint(u,1)) return v;
        return node(k,u,v);
    }
    if(k==ABS && s->bounds) {
        a=node(POW,a,integer(2));
        b=rat(1,2);
    }
    else if(k==SQRT) b=rat(1,2);
    else if(k!=POW || (op(b)!=NUM && op(b)!=WIDE)) return f;
    int64_t n=num64(b);
    if(n==INT64_MIN || !n) return 0;
    int64_t m=n<0?-n:n;
    if(cas_exact_den(b)>1) s->radical=true;
    else if(m<=8 && !inverse && n>0) return f;
    if(s->n==NF) return 0;
    if(m>s->order) { s->next=s->order; s->order=m; }
    else if(m<s->order && m>s->next) s->next=m;
    s->h[s->n]=a;
    if(inverse) b=neg(b);
    if(op(b)!=NUM && op(b)!=WIDE) return 0;
    s->e[s->n++]=b;
    return one();
}

static bool rate(const Product *s,QFrac *l,QFrac *u,int64_t n,QFrac *v) {
    constant(l,zero());
    constant(u,zero());
    QFrac *h=v+1,*w=v+2;
    const QPoly *signs[NF];
    int count=0;
    for(int i=0;i<s->n;i++) {
        E p=s->e[i],q=0;
        if(n && !risch_order_digits(p,n,&p,&q)) return false;
        if(!qf_read(s->h[i],s->x,h) || qp_zero(&h->p) ||
           !qf_deriv(v,h) || !qf_op(v,DIV,v,h)) return false;
        /* Simultaneous strict positivity on an open real chart.
           Rational denominators can only remove isolated points. */
        if(op(s->e[i])==NUM && den(s->e[i])%2==0) {
            QPoly *sign=scratch_try(sizeof *sign);
            if(!sign || !qp_mul(sign,&h->p,&h->q)) return false;
            signs[count++]=sign;
        }
        if(q) {
            *w=*v;
            if(!qp_scale(&w->p,q) || !qf_op(u,ADD,u,w)) return false;
        }
        if(!isint(p,0) && (!qp_scale(&v->p,p) || !qf_op(l,ADD,l,v))) return false;
    }
    return !count || qp_common_interval(signs,count)==1;
}

/* A polynomial solution of D Y'+N Y=D B is triangular from infinity.
   L=N/D is a sum of logarithmic derivatives, so deg N < deg D.
   If the pivot vanishes try a zero free coefficient only. */
static bool descend(QFrac *y,const QFrac *l,const QFrac *b,QPoly *r) {
    const QPoly *d=&l->q,*u=&l->p;
    if(b->q.d || u->d>=d->d || b->p.d>=ROOT_DEG ||
       !qp_mul(r,&b->p,d)) return false;
    constant(y,zero());
    QPoly *p=&y->p;
    p->d=b->p.d+1;
    for(int i=p->d;i>=0;i--) {
        E t=qp_at(r,i+d->d-1);
        E c=add(mul(integer(i),d->c[d->d]),qp_at(u,d->d-1));
        if(op(c)!=NUM || (isint(c,0) && !isint(t,0))) return false;
        E a=p->c[i]=isint(t,0)?zero():divide(t,c);
        if(op(a)!=NUM || !qp_addmul(r,u,i,neg(a)) ||
           (i && !qp_addmul(r,d,i-1,cas_scale(-i,a)))) return false;
    }
    while(p->d && isint(p->c[p->d],0)) p->d--;
    return qp_zero(r);
}

static bool check(const QFrac *y,const QFrac *l,const QFrac *b,bool derivative,QFrac *v) {
    if(!qf_op(v,MUL,l,y)) return false;
    if(derivative && (!qf_deriv(v+1,y) || !qf_op(v,ADD,v,v+1))) return false;
    return qf_op(v,SUB,v,b) && qp_zero(&v->p);
}

/* Combining exponents with the same base could overflow into a
   floating point constant. Preserve individual exact factors. */
static E product(E a,E b) {
    return isint(a,1)?b:isint(b,1)?a:node(MUL,a,b);
}

/* Cancel whole rational factors against Y without splitting a radical
   across signs. Adding an integer to its exponent preserves the branch. */
static E expression(Product *s,QFrac *y,QFrac *w) {
    E p=one(),q=one();
    for(int i=0;i<s->n;i++) {
        E h=s->h[i],e=s->e[i];
        bool inv=num64(e)<0;
        if(inv) e=neg(e);
        QPoly *a=inv?&y->p:&y->q;
        if(qf_read(h,s->x,w) && !w->q.d && w->p.d && a->d>=w->p.d &&
           qp_div(a,a,&w->p)) {
            e=sub(e,one());
            if(op(e)!=NUM && op(e)!=WIDE) return 0;
            if(isint(e,0)) continue;
            if(num64(e)<0) { inv=!inv; e=neg(e); }
        }
        E z=isint(e,1)?h:e==rat(1,2)?unary(SQRT,h):node(POW,h,e);
        if(inv) q=product(q,z);
        else p=product(p,z);
    }
    p=product(qp_expr(&y->p,s->x),p);
    q=product(qp_expr(&y->q,s->x),q);
    return isint(q,1)?p:node(DIV,p,q);
}

static E attempt(Product *s,E a,int64_t n) {
    QFrac *l=scratch_try(8*sizeof *l);
    if(!l) return 0;
    QFrac *u=l+1,*y=l+2,*b=l+3,*c=l+4,*v=l+5;
    E t=0;
    if(n && (!risch_order_digits(a,n,&a,&t) || !t)) return 0;
    if(!qf_read(a,s->x,b) || !rate(s,l,u,n,v)) return 0;
    if(n) {
        /* Write B=B0-n B1, L=L0-n L1 exactly. The two identities
           L1 Y=B1 and Y'+L0 Y=B0 imply the original equation.
           No multiplication by n or expansion of high powers. */
        if(qp_zero(&u->p) || !qf_read(t,s->x,c) || !qf_op(y,DIV,c,u) ||
           !check(y,u,c,false,v)) return 0;
    } else if(!descend(y,l,b,&v->p)) {
        E r;
        if(rational_rde(qf_expr(l,s->x),qf_expr(b,s->x),s->x,&r)!=1 ||
           !qf_read(r,s->x,y)) return 0;
    }
    if(qp_zero(&y->p) || !check(y,l,b,true,v)) return 0;
    /* A local identity need not give a continuous primitive.  For
       example sqrt(P^2)/P can jump by two at a pole of Y.
       Never use a pole of Y to cancel a principal root zero.  Leave
       that case to the real branch splitter, even if the common
       polynomial might have no real roots.  Check before any whole
       factors of Y are cancelled in expression(). */
    if(y->q.d) for(int i=0;i<s->n;i++) {
        E e=s->e[i];
        if(op(e)!=NUM || den(e)%2 || num(e)<0) continue;
        if(!qf_read(s->h[i],s->x,v) || !qp_gcd(&v[1].p,&v->p,&y->q) ||
           v[1].p.d) return 0;
    }
    return expression(s,y,v);
}
extern E risch_curve_pull(E,E,const E *,const E *,int,bool);
/* A conic parametrization may expand a high-degree polynomial
   before detecting the second radical. Test the rational pullback
   of mixed products first while the bases are still explicit. */
E risch_curve_early(E f,E x) {
    if(op(f)!=MUL && op(f)!=DIV && op(f)!=NEG) return 0;
    Product s={.x=x};
    E a=extract(f,&s,false);
    if(!a || !s.radical) return 0;
    int count=0;
    for(int i=0;i<s.n;i++) if(cas_exact_den(s.e[i])>1) count++;
    return count>=2?risch_curve_pull(a,x,s.h,s.e,s.n,true):0;
}
E risch_curve_weight(E f,E x) {
    if(op(f)!=MUL && op(f)!=DIV && op(f)!=NEG) return 0;
    Product s={.x=x};
    E a=extract(f,&s,false);
    if(!a || !s.radical) return 0;
    /* With e.g. simultaneous exponents m and 2m-1, splitting at
       the second-largest magnitude may keep both remainders small. */
    for(int j=0;j<2;j++) {
        int64_t n=j?s.next:s.order;
        if(n<=8) break;
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        E v=attempt(&s,a,n);
        if(v) return v;
        cas_rewind(mem,saved);
    }
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E v=attempt(&s,a,0);
    if(v) return v;
    cas_rewind(mem,saved);
    return risch_curve_pull(a,x,s.h,s.e,s.n,false);
}

E risch_curve_product(E f,E x,bool *proved,bool early) {
    if(op(f)!=MUL && op(f)!=DIV && op(f)!=NEG) return 0;
    Product s={.x=x};
    E a=extract(f,&s,false);
    /* An expanded polynomial denominator may grow very deep during
       conic substitution. For polynomials and explicit powers prefer
       the shorter representations of the previous reductions. */
    if(!a || early!=(op(a)==DIV && depends(right(a),x))) return 0;
    extern E risch_product_basis(E,E,const E *,const E *,int,bool *);
    return a && s.radical?risch_product_basis(a,x,s.h,s.e,s.n,proved):0;
}

E cas_power_interval(E f,E x,E lo,E hi,bool eval) {
    if(op(lo)!=NUM || op(hi)!=NUM ||
       (op(f)!=MUL && op(f)!=DIV && op(f)!=NEG)) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Product s={.x=x,.bounds=true};
    E a=extract(f,&s,false);
    extern E cas_product_bounds(E,E,const E *,const E *,int,E,E,bool);
    E u=a && s.radical?cas_product_bounds(a,x,s.h,s.e,s.n,lo,hi,eval):0;
    scratch_release(mem);
    return retain_expr(saved,u);
}
