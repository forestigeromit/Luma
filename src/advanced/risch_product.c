/* Combine products of rational powers in a single cyclic extension.
   The factors of different radicands need not be independent. Use a
   gcd-free square-free basis to add their valuations *before* taking
   fractional parts. The number of factors is bounded by their degree. */
#include "qfield.h"
#include <float.h>

typedef struct Factor Factor;
struct Factor {
    Factor *next;
    QPoly f;  /* monic, square-free, coprime with every other entry */
    E e;
};
static E one(void) { return integer(1); }
static E zero(void) { return integer(0); }
static bool monic(QPoly *p) {
    return qp_scale(p,divide(one(),p->c[p->d]));
}
static bool append(Factor **list,const QPoly *f,E e) {
    if(!f->d) return true;
    Factor *v=scratch_try(sizeof *v);
    if(!v || op(e)!=NUM) return false;
    v->f=*f; v->e=e; v->next=*list;
    *list=v;
    return true;
}
/* Splitting preserves the existing weights on the complementary
   factors. The new gcd is disjoint from the remaining dividend. */
static bool insert(Factor **list,QPoly *p,E e) {
    if(op(e)!=NUM) return false;
    for(Factor *a=*list;p->d && a;a=a->next) {
        QPoly g;
        tick();
        if(!qp_gcd(&g,p,&a->f)) return false;
        if(!g.d) continue;
        if(!monic(&g) || !qp_div(p,p,&g)) return false;
        E t=add(a->e,e);
        if(op(t)!=NUM) return false;
        if(g.d==a->f.d) a->e=t;
        else if(!qp_div(&a->f,&a->f,&g) || !append(list,&g,t)) return false;
    }
    return append(list,p,e);
}
/* Yun factors by multiplicity. Scalar leading coefficients are
   handled separately and do not contribute to the logarithmic rate. */
static bool collect(Factor **list,QPoly *p,E e) {
    if(!p->d) return true;
    if(!monic(p)) return false;
    if(squarefree_mod(p->c,p->d)) return insert(list,p,e);
    QPoly g,w,h,f;
    if(!qp_deriv(&g,p) || !qp_gcd(&g,p,&g) || !monic(&g) || !qp_div(&w,p,&g)) return false;
    for(int i=1;w.d;i++) {
        if(i>p->d || !qp_gcd(&h,&w,&g) || !monic(&h) || !qp_div(&f,&w,&h) ||
           !qp_div(&g,&g,&h) || !insert(list,&f,cas_scale(i,e))) return false;
        w=h;
    }
    return !g.d;
}
static int gcd(int a,int b) {
    while(b) { int t=a%b; a=b; b=t; }
    return a;
}
static bool same_factor(const QPoly *a,const QPoly *b) {
    return a->d==b->d && !memcmp(a->c,b->c,(a->d+1)*sizeof(E));
}
static bool no_zeros(const QPoly *p) {
    QPoly d;
    int n;
    return !p->d || (qp_deriv(&d,p) && qp_variation(p,&d,&n) && n==0);
}

/* Direct rational part in the character Y. Put S=rad(D) stripped
   of the factors in P, V=D/S. A primitive U*Y/V has derivative
        Y/(P*D) [ P*S U' + (T*S-P*S*V'/V) U ].
   The bracket is polynomial. Matching from the leading coefficient
   avoids constructing D^2 or a dense Hermite system. Resonance can
   leave a free coefficient, so use zero there and accept only after
   checking every coefficient. Failure is never a negative result. */
static E direct(const QFrac *r,const QPoly *p,const QPoly *t,E y,E x) {
    if(!r->q.d) return 0;
    QPoly *s=scratch_try(7*sizeof *s);
    if(!s) return 0;
    QPoly *v=s+1,*h=s+2,*l=s+3,*u=s+4,*w=s+5,*g=s+6;
    if(!qp_deriv(g,&r->q) || !qp_gcd(g,g,&r->q) || !qp_div(s,&r->q,g) ||
       !qp_gcd(g,s,p) || !qp_div(s,s,g) || !qp_div(v,&r->q,s) ||
       !v->d || !qp_mul(h,p,s) || !qp_mul(l,t,s) ||
       !qp_deriv(g,v) || !qp_mul(g,g,h) || !qp_div(g,g,v) ||
       !qp_addmul(l,g,0,integer(-1))) return 0;
    *w=r->p;
    int d=h->d-1;
    int j=w->d-d;
    if(j<v->d) j=v->d;
    u->d=j;
    for(;j>=0;j--) {
        E k=add(mul(h->c[d+1],integer(j)),qp_at(l,d));
        E a=qp_at(w,j+d);
        if(op(k)!=NUM || (isint(k,0) && !isint(a,0))) return 0;
        E f=u->c[j]=isint(a,0)?integer(0):divide(a,k);
        if(op(f)!=NUM || !qp_addmul(w,l,j,neg(f)) ||
           (j && !qp_addmul(w,h,j-1,cas_scale(-j,f)))) return 0;
    }
    if(!qp_zero(w)) return 0;
    while(u->d && isint(u->c[u->d],0)) u->d--;
    return mul(divide(qp_expr(u,x),qp_expr(v,x)),y);
}

/* H_i^e_i = const * product F_j^v_j locally, up to a constant
   phase. That phase cannot affect a negative certificate. To return
   a primitive we also require a real identity. Never distribute an
   even root of a product or quotient across possibly negative bases. */
E risch_product_basis(E a,E x,const E *h,const E *e,int n,bool *proved) {
    int count=0;
    for(int i=0;i<n;i++) if(cas_exact_den(e[i])>1) count++;
    if(count<2 || n>12) return 0;
    Factor *list=NULL;
    QFrac *r=scratch_try(2*sizeof *r);
    if(!r || !qf_read(a,x,r) || qp_zero(&r->p)) return 0;
    QFrac *b=r+1;
    const QPoly *signs[12];
    bool real=true;
    E c=one();
    count=0;
    for(int i=0;i<n;i++) {
        if(op(e[i])!=NUM || !qf_read(h[i],x,b) || qp_zero(&b->p)) return 0;
        E l=b->p.c[b->p.d];
        if(!(den(e[i])%2)) {
            QPoly *p=scratch_try(sizeof *p);
            if(!p || !qp_mul(p,&b->p,&b->q)) return 0;
            signs[count++]=p;
            if(num(l)<0 || b->q.d) real=false;
        }
        if(real && !isint(l,1)) c=mul(c,node(POW,l,e[i]));
        if(!collect(&list,&b->p,e[i]) || !collect(&list,&b->q,neg(e[i]))) return 0;
    }
    if(count && qp_common_interval(signs,count)!=1) return 0;
    /* A nonnegative monic factor is safe either when the input already
       requires it, or when it never changes sign. Splitting off a whole
       power from an even root can otherwise lose a branch sign. */
    for(int i=0;real && i<count;i++) {
        QPoly p=*signs[i];
        if(!monic(&p)) return 0;
        Factor *v=list;
        while(v && !same_factor(&p,&v->f)) v=v->next;
        if(!v && !no_zeros(&p)) real=false;
    }
    QPoly *p=&b->p,*t=&b->q;
    qp_set(p,one()); qp_set(t,zero());
    E y=one();
    int m=1;
    /* f = c * (r.p/r.q) * Y/P, T=P*Y'/Y, 0<ord_F(Y)<1.
       Integer valuations are entirely absorbed into the rational
       coefficient. The period uses only surviving fractional orders. */
    for(Factor *v=list;v;v=v->next) {
        E e=v->e;
        int d=den(e),j=num(e)%d;
        if(j<0) j+=d;
        int64_t k=((int64_t)num(e)-j)/d+(j!=0);
        QPoly *top=k>0?&r->p:&r->q,*bottom=k>0?&r->q:&r->p;
        if(k<0) k=-k;
        while(k && bottom->d>=v->f.d && qp_div(bottom,bottom,&v->f)) k--;
        while(k-- > 0) if(!qp_mul(top,top,&v->f)) return 0;
        if(!j) continue;
        int u=d/gcd(m,d);
        if(u>INT32_MAX/m) return 0;
        m*=u;
        E frac=rat(j,d);
        QPoly g;
        if(!qp_deriv(&g,&v->f) || !qp_mul(&g,&g,p) ||
           !qp_mul(t,t,&v->f) || !qp_addmul(t,&g,0,frac) ||
           !qp_mul(p,p,&v->f)) return 0;
        if(real) y=mul(y,power(qp_expr(&v->f,x),frac));
    }
    if(!qf_reduce(r)) return 0;
    if(m==1) {
        if(!real) return 0;
        E a=risch_base(qf_expr(r,x),x);
        return a?mul(c,a):0;
    }
    if(real && r->q.d) {
        CasCheckpoint check_before=cas_checkpoint();
        int before=check_before.pool,mem=check_before.mem;
        E v=direct(r,p,t,y,x);
        scratch_release(mem);
        if(v) return mul(c,v);
        rewind_pool(before);
    }
    E ans=cas_kummer_product(r,p,t,y,x,m,proved);
    return real && ans?mul(c,ans):0;
}


/* A product can have a removable zero in one of its denominators,
   and separate integrable powers can still have a divergent product.
   Work at the prime factors of the original bases, not at the nodes
   of the input tree. Test each original even root on the whole open
   interval before combining any exponents. */
extern int risch_cut_compare(E,E);
extern E cas_root_radical(E);
typedef struct {
    QFrac h;
    E e;
} Part;

static int deflate(QPoly *p,E c) {
    QPoly d,u;
    qp_set(&d,neg(c));
    d.c[1]=one(); d.d=1;
    int k=0;
    while(p->d) {
        QPoly rem=*p;
        if(!qp_divrem(&rem,&d,&u)) return -1;
        if(!qp_zero(&rem)) break;
        *p=u;k++;
    }
    return k;
}
/* On one half-panel set x=c+s*u^q. If the combined local order
   at c is p/q > -1, remove every factor (x-c) first, then include
   the Jacobian. The new exponent p+q-1 is nonnegative. In particular
   no rounded sample has to compute (x-c) by subtraction. */
static E half_panel(const Part *a,int n,E x,E c,E mid) {
    E s=sub(mid,c),e=zero(),g=one();
    if(op(s)!=NUM || isint(s,0)) return 0;
    for(int i=0;i<n;i++) {
        QFrac h=a[i].h;
        int j=deflate(&h.p,c),k=deflate(&h.q,c);
        if(j<0 || k<0) return 0;
        E r=a[i].e;
        e=add(e,cas_scale(j-k,r));
        if(op(e)!=NUM) return 0;
        E b=qf_expr(&h,x);
        if(num(s)<0 && (j-k)%2) b=neg(b);
        if(!isint(r,1)) b=node(POW,b,r);
        g=node(MUL,g,b);
    }
    int d=den(e);
    if(num(e)<=-d) return fail("Pole in interval");
    if(d>512 || num(e)>INT32_MAX-d) return 0;
    E u=cas_pow_int(x,d);
    g=subst(g,x,cas_add_mul(c,s,u));
    E scale=mul(integer(d),power(unary(ABS,s),add(one(),e)));
    g=mul(scale,mul(power(x,integer(num(e)+d-1)),g));
    return quadrature(g,x,0,1);
}

E cas_product_bounds(E a,E x,const E *h,const E *e,int n,E lo,E hi,bool eval) {
    Part *parts=scratch_try((n+1)*sizeof *parts);
    if(!parts) return 0;
    Factor *list=NULL;
    QPoly *w=scratch_try(5*sizeof *w);
    if(!w) return 0;
    QPoly *l=w+2,*r=w+3,*q=w+4;
    qp_set(l,neg(lo)); l->d=1; l->c[1]=one();
    qp_set(r,hi); r->d=1; r->c[1]=integer(-1);
    const QPoly *sign[]={l,r,q};
    for(int i=0;i<=n;i++) {
        E p=parts[i].e=i==n?one():e[i];
        QFrac *b=&parts[i].h;
        E base=i==n?a:h[i];
        /* Reduce (u^m)^r without expanding u^m. Preserve a square
           when m is even, in particular (u^6)^(1/6)=sqrt(u^2). */
        if(op(base)==POW && cas_exact_den(right(base))==1) {
            int k=num(right(base)),d=k%2?1:2;
            base=left(base);
            if(d==2) base=node(POW,base,integer(2));
            parts[i].e=p=mul(p,integer(k/d));
        }
        if(op(p)!=NUM || !qf_read(base,x,b) || qp_zero(&b->p)) return 0;
        if(!(den(p)%2)) {
            if(!qp_mul(q,&b->p,&b->q) || !qp_scale(q,integer(-1))) return 0;
            if(!qp_desquare(q,w)) return 0;
            int bad=qp_common_interval(sign,3);
            if(bad==1) return fail("Outside real domain");
            if(bad!=0) return 0;
        }
        w[0]=b->p; w[1]=b->q;
        if(!collect(&list,w,p) || !collect(&list,w+1,neg(p))) return 0;
    }
    E *cuts=scratch_try((2*ROOT_DEG+2)*sizeof *cuts);
    if(!cuts) return 0;
    E *roots=cuts+ROOT_DEG+2;
    int m=2;
    bool singular=false;
    cuts[0]=lo;cuts[1]=hi;
    for(Factor *v=list;v;v=v->next) {
        /* Cancellation of the order alone does not ensure continuity.
           Even roots such as (x^4)^(1/4) can retain a sign after
           division by x. Split at positive orders as well, since the
           primitive can carry that sign times a nonzero constant. */
        *q=v->f;
        int nr=cas_isolate_simple(q,roots);
        if(nr<0) return 0;
        for(int i=0;i<nr;i++) {
            E c=roots[i];
            int b=risch_cut_compare(c,lo),t=risch_cut_compare(c,hi);
            if(b==2 || t==2) return 0;
            if(b<0 || t>0) continue;
            if(num(v->e)<=-den(v->e)) return fail("Pole in interval");
            if(num(v->e)<=0 || (b && t)) singular=true;
            if(!b || !t) continue;
            c=cas_root_radical(c);
            if(op(c)!=NUM || m>=ROOT_DEG+2) return 0;
            int j=m++;
            while(j && risch_cut_compare(c,cuts[j-1])<0) {
                cuts[j]=cuts[j-1]; j--;
            }
            cuts[j]=c;
        }
    }
    if(!eval) return integer(singular?2:1);
    double sum=0,norm=0;
    for(int j=1;j<m;j++) {
        int saved=mark();
        E mid=divide(add(cuts[j-1],cuts[j]),integer(2));
        if(op(mid)!=NUM) return 0;
        for(int k=j-1;k<=j;k++) {
            E u=half_panel(parts,n+1,x,cuts[k],mid);
            if(!u) return 0;
            sum+=scalar(u);norm+=fabs(scalar(u));
        }
        rewind_pool(saved);
    }
    if(!isfinite(sum) || !isfinite(norm) || 32*DBL_EPSILON*norm>3e-10*(1+fabs(sum)))
        return fail("No convergence");
    return real(fabs(sum)<8*DBL_EPSILON*norm?0:sum);
}

