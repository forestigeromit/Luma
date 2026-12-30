/* Logarithmic differentials on y^m=P. After Hermite reduction, try
       B dx/(S y^s) = m K t^(s-1) dt/(1-c t^m),   t=A/(D y).
   The inverse problem uses residues, not a search over coefficients.
   At a simple zero of F=P D^m-c A^m the rational parts of the
   residues give B/S' = -K (A/D)^s. If s>m/2 use the equivalent
   P S'/B = const * (A/D)^(m-s). A common multiplicity of the
   fibres just rescales K in this interpolation. At large contact
   orders we can instead reconstruct A/D from a local expansion of y.
   Neither source of candidates is trusted. Check the full pullback
   identity in Q[x] even after a successful fit. */
#include "qfield.h"

typedef struct {
    const QPoly *p,*s,*b,*v;
    E y,x;
    int m,k,repetitions;
    bool *proved;
    const QPoly *other;
    QPoly *next;
    const QPoly *quotient;
} Fibre;

extern bool curve_hint(const E *,int,int,E *,int);
extern int curve_linear(const E *,int,int,E *);
static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool exact(E v) { return op(v)==NUM; }
static bool times(QPoly *u,const QPoly *v,int k) {
    for(int i=0;i<k;i++) if(!qp_mul(u,u,v)) return false;
    return true;
}
static bool ratio(const QPoly *a,const QPoly *b,E *c) {
    if(a->d!=b->d || qp_zero(a) || qp_zero(b)) return false;
    *c=divide(a->c[a->d],b->c[b->d]);
    if(!exact(*c)) return false;
    QPoly f=*a;
    return qp_addmul(&f,b,0,neg(*c)) && qp_zero(&f);
}
/* Use a single square-free root sum, with exact rational coefficients.
   The reciprocal chart avoids new poles when A is constant. */
static E answer(const Fibre *f,const QPoly *a,const QPoly *d,E c,E scale) {
    bool reverse=!f->repetitions && d->d && !a->d;
    int n=reverse?f->m-f->k:f->k;
    E u=qp_expr(a,f->x),v=mul(qp_expr(d,f->x),f->y);
    E t=reverse?divide(v,u):divide(u,v);
    /* Integration by parts on the pullback, reducing all repeated
       factors without building a dense Hermite system:
       m t^(k-1)/(1-c t^m)^(j+1) = (t^k/(1-c t^m)^j)'/j
          + (mj-k)/j t^(k-1)/(1-c t^m)^j. */
    E tail=z();
    if(f->repetitions) {
        E v=sub(one(),mul(c,power(t,integer(f->m))));
        E u=cas_pow_int(t,n);
        for(int j=f->repetitions;j>0;j--) {
            E r=divide(scale,integer(j));
            if(!exact(r)) return 0;
            tail=cas_add_mul(tail,r,divide(u,cas_pow_int(v,j)));
            scale=mul(scale,rat(f->m*j-n,f->m*j));
            if(!exact(scale)) return 0;
        }
    }
    E top=mul(integer(f->m),scale);
    if(!exact(top)) return 0;
    E r=cons(top,0),q=cons(reverse?integer(-1):neg(c),0);
    for(int i=1;i<n;i++) r=cons(z(),r);
    for(int i=1;i<f->m;i++) q=cons(z(),q);
    return add(tail,root_log_sum(r,cons(reverse?c:one(),q),t));
}

/* Compute B = scale*L + S*R without dividing large intermediate
   polynomials separately. Recheck all terms after reconstruction. */
static __attribute__((noinline)) E subtract_log(const Fibre *f,const QPoly *l,QPoly *out) {
    const QPoly *b=f->b,*s=f->s;
    int n=(b->d>l->d?b->d:l->d)+1,m=n-s->d+1;
    if(m<1) m=1;
    int mem=scratch_mark();
    E y[ROOT_DEG+1];
    E *a=scratch_try((size_t)n*(m+1)*sizeof(E));
    if(!a) return 0;
    for(int i=0;i<n;i++) {
        E *row=a+i*(m+1);
        row[0]=qp_at(l,i);
        for(int j=1;j<m;j++) row[j]=qp_at(s,i-j+1);
        row[m]=qp_at(b,i);
    }
    bool ok=curve_hint(a,n,m,y,1);
    scratch_release(mem);
    if(!ok || isint(y[0],0)) return 0;
    QPoly r=*b;
    if(!qp_addmul(&r,l,0,neg(y[0])) || !qp_div(out,&r,s)) return 0;
    return y[0];
}

static E contact(const Fibre *,E);

/* Store a long polynomial as Q*S+R. Both parts fit in the
   ordinary coefficient table; the temporary vector is private to
   this operation. No change to the degree of the base field. */
static bool split(E *w,int n,const QPoly *s,QPoly *q,QPoly *r) {
    if(!s->d || (q && n-s->d>ROOT_DEG)) return false;
    if(q) {
        qp_set(q,z());
        if(n>=s->d) q->d=n-s->d;
    }
    for(int i=n;i>=s->d;i--) {
        E t=w[i]=divide(w[i],s->c[s->d]);
        if(q) q->c[i-s->d]=t;
        if(!exact(t)) return false;
        for(int j=0;j<s->d;j++) {
            E b=mul(t,s->c[j]);
            int h=i-s->d+j;
            if(!exact(b) || !exact(w[h]=sub(w[h],b))) return false;
        }
    }
    r->d=n<s->d?n:s->d-1;
    while(r->d && isint(w[r->d],0)) r->d--;
    memcpy(r->c,w,(r->d+1)*sizeof(E));
    return true;
}
static bool holomorphic(const Fibre *f,const QPoly *r) {
    int excess=(r->d+1)*f->m-f->p->d*f->k;
    if(f->v) excess-=f->v->d*(f->m-f->k);
    return excess<0;
}
static __attribute__((noinline)) E wide(const Fibre *f,const QPoly *a,
                          const QPoly *d,const QPoly *l,E c,E factor) {
    QPoly g,q,r;
    qp_set(&g,one());
    if(!times(&g,a,f->k-1) || !times(&g,d,f->m-f->k-1)) return 0;
    int n=g.d+l->d;
    E *w=scratch_try((n+1)*sizeof(E));
    if(!w) return 0;
    for(int i=0;i<=n;i++) w[i]=z();
    for(int i=0;i<=g.d;i++) if(!isint(g.c[i],0)) {
        for(int j=0;j<=l->d;j++) {
            E t=mul(g.c[i],l->c[j]);
            if(!exact(t) || !exact(w[i+j]=add(w[i+j],t))) return 0;
        }
    }
    E scale;
    if(!split(w,n,f->s,&q,&r) || !ratio(f->b,&r,&scale)) return 0;
    g=*f->quotient;
    if(!qp_addmul(&g,&q,0,neg(scale))) return 0;
    if(qp_zero(&g)) return answer(f,a,d,c,mul(scale,factor));
    if(f->proved && holomorphic(f,&g)) *f->proved=true;
    return 0;
}

/* L=A^(s-1) D^(m-s-1) [m P (A'D-AD') - P' A D].
   Require F/S to divide L exactly. This also checks for any extra
   poles away from the interpolation set, including complex ones. */
static __attribute__((noinline)) E check(const Fibre *f,const QPoly *a,const QPoly *d) {
    QPoly u=*f->p,v,l,g,h;
    if(f->v) v=*f->v; else qp_set(&v,one());
    if(!times(&u,d,f->m) || !times(&v,a,f->m)) return 0;
    E c;
    if(f->s->d) {
        g=u; h=v;
        if(!qp_divrem(&g,f->s,NULL) || !qp_divrem(&h,f->s,NULL) || !ratio(&g,&h,&c)) return 0;
    } else {
        if(u.d!=v.d || !exact(c=divide(u.c[u.d],v.c[v.d]))) return 0;
    }
    if(!qp_addmul(&u,&v,0,neg(c)) || qp_zero(&u) || !qp_div(&u,&u,f->s)) return 0;
    if(!qp_deriv(&g,a) || !qp_mul(&g,&g,d) ||
       !qp_deriv(&h,d) || !qp_mul(&h,&h,a) || !qp_addmul(&g,&h,0,integer(-1)) ||
       !qp_mul(&l,&g,f->p) || !qp_scale(&l,integer(f->m)) || !qp_deriv(&h,f->p)) return 0;
    /* For y^m=P/V compare B/(V S y^k). F=P D^m-c V A^m.
       Replace P by PV and P' by P'V-PV' in the derivative above. */
    if(f->v && (!qp_mul(&l,&l,f->v) || !qp_mul(&h,&h,f->v) ||
       !qp_deriv(&g,f->v) || !qp_mul(&g,&g,f->p) ||
       !qp_addmul(&h,&g,0,integer(-1)))) return 0;
    if(!qp_mul(&h,&h,d) || !qp_mul(&h,&h,a) ||
       !qp_addmul(&l,&h,0,integer(-1))) return 0;
    if(f->quotient) return u.d?0:wide(f,a,d,&l,c,u.c[0]);
    if(!times(&l,a,f->k-1) ||
       !times(&l,d,f->m-f->k-1)) return 0;
    E scale;
    if(f->repetitions) {
        /* Verify every factor in Q[x]. Here F=u*S and the input
           denominator has S^(j+1), so multiply L by (P D^m)^j. */
        if(u.d) return 0;
        g=*f->p;
        if(!times(&g,d,f->m) || !times(&l,&g,f->repetitions)) return 0;
        if(f->other) {
            /* Extract exactly one complete S^h from S^h T.
               A fit to B = scale L T + S^h R must check all
               coefficients, including every lower pole order. */
            Fibre part=*f;
            h=*f->s; part.s=&h;
            if(!times(&h,f->s,f->repetitions) || !qp_mul(&l,&l,f->other) ||
               !(scale=subtract_log(&part,&l,f->next))) return 0;
        } else if(!ratio(f->b,&l,&scale)) return 0;
        for(int j=0;j<=f->repetitions;j++) {
            scale=mul(scale,u.c[0]);
            if(!exact(scale)) return 0;
        }
        return answer(f,a,d,c,scale);
    }
    /* When F/S is constant, apply it after comparing coefficients.
       Dividing L first can square the denominator of a large power. */
    if(!u.d && !f->other && ratio(f->b,&l,&scale))
        return answer(f,a,d,c,mul(scale,u.c[0]));
    if(!qp_div(&l,&l,&u)) return 0;
    if(f->other) {
        if(!qp_mul(&l,&l,f->other)) return 0;
        scale=subtract_log(f,&l,f->next);
        return scale?answer(f,a,d,c,scale):0;
    }
    if(ratio(f->b,&l,&scale)) return answer(f,a,d,c,scale);
    /* All finite residues may agree despite a holomorphic error.
       After subtracting the log the residue-free polynomial remainder
       has no finite poles. Below the simple pole threshold at infinity
       it is holomorphic everywhere, hence non-elementary if nonzero.
       Use only for a square-free uniform cover. */
    if(f->s->d && f->proved) {
        scale=subtract_log(f,&l,&h);
        if(!scale || qp_zero(&h)) return 0;
        if(holomorphic(f,&h)) *f->proved=true;
        else if(!f->v && (h.d+1)*f->m==f->p->d*f->k && !(f->p->d%f->m)) {
            /* A separate logarithm may be supported at infinity.
               S=1 prevents recursion beyond this last step. */
            Fibre last=*f;
            qp_set(&g,one());
            last.s=&g; last.b=&h;
            E tail=contact(&last,0);
            if(tail) {
                E value=answer(f,a,d,c,scale);
                if(value) return add(value,tail);
            }
        }
    }
    return 0;
}

/* Leading coefficients of (P/lc P)^(1/h), in descending order.
   h P U'=P' U gives a triangular recurrence. */
static bool series(E *v,int n,const QPoly *p,int h) {
    v[0]=one();
    for(int i=1;i<=n;i++) {
        E sum=z();
        /* For square roots the triangular convolution avoids
           multiplying an already large coefficient by its degree. */
        if(h==2) {
            E c=divide(qp_at(p,p->d-i),p->c[p->d]);
            if(!exact(c)) return false;
            for(int j=1;j<i;j++) {
                E b=mul(v[j],v[i-j]);
                if(!exact(b) || !exact(c=sub(c,b))) return false;
            }
            if(!exact(v[i]=divide(c,integer(2)))) return false;
            continue;
        }
        for(int j=1;j<=i && j<=p->d;j++) {
            E b=mul(integer((h+1)*j-h*i),p->c[p->d-j]);
            if(!exact(b) || !exact(b=mul(b,v[i-j])) || !exact(sum=add(sum,b))) return false;
        }
        E d=mul(integer(i*h),p->c[p->d]);
        if(!exact(d) || !exact(v[i]=divide(sum,d))) return false;
    }
    return true;
}
static bool root(QPoly *p,int h) {
    if(qp_zero(p) || p->d%h) return false;
    E t[ROOT_DEG+1];
    if(!series(t,p->d/h,p,h)) return false;
    p->d/=h;
    for(int i=0;i<=p->d;i++) p->c[i]=t[p->d-i];
    return true;
}
/* Fit C/E = G/H mod S. Let E be monic of degree j. Keep the
   quotient by S in the system to avoid expanding a modular inverse. */
static __attribute__((noinline)) bool fit(const QPoly *s,const QPoly *g,const QPoly *h,
                                          int i,int j,int k,QPoly *a,QPoly *d) {
    int n=s->d,rows=i+h->d+1;
    if(rows<j+g->d+1) rows=j+g->d+1;
    if(rows<n) rows=n;
    int cols=i+1+j+rows-n,step=cols+1;
    E *y=scratch_try(((size_t)rows*step+cols)*sizeof(E));
    if(!y) return false;
    E *data=y+cols;
    for(int r=0;r<rows;r++) {
        E *row=data+r*step;
        for(int l=0;l<=i;l++) row[l]=qp_at(h,r-l);
        for(int l=0;l<j;l++) row[i+1+l]=neg(qp_at(g,r-l));
        for(int l=0;l<rows-n;l++) row[i+1+j+l]=qp_at(s,r-l);
        row[cols]=qp_at(g,r-j);
    }
    if(!curve_hint(data,rows,cols,y,i+1+j)) return false;
    a->d=i; d->d=j;
    memcpy(a->c,y,(i+1)*sizeof(E));
    memcpy(d->c,y+i+1,j*sizeof(E));
    d->c[j]=one();
    while(a->d && isint(a->c[a->d],0)) a->d--;
    return root(a,k) && root(d,k);
}

static __attribute__((noinline)) E residues(const Fibre *f) {
    int k=f->k;
    QPoly g=*f->b,h,a,d;
    if(!f->s->d || !qp_deriv(&h,f->s)) return 0;
    if(f->other && !qp_mul(&h,&h,f->other)) return 0;
    if(2*k>f->m && f->p->d+h.d<=ROOT_DEG && qp_mul(&g,&h,f->p)) {
        k=f->m-k;
        h=*f->b;
    } else if(f->v && !qp_mul(&h,&h,f->v)) return 0;
    /* At a simple pole B/(V S') is proportional to (A/D)^k.
       In the reciprocal chart, P S'/B uses exponent m-k. */
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    for(int j=0;j*f->m+f->p->d<=ROOT_DEG && j*k<f->s->d;j++) {
        int i=(f->s->d-1)/k-j;
        int top=(ROOT_DEG-(f->v?f->v->d:0))/f->m;
        if(i>top) i=top;
        bool ok=fit(f->s,&g,&h,i*k,j*k,k,&a,&d);
        scratch_release(mem);
        if(ok) {
            E y=check(f,&a,&d);
            if(y || (f->proved && *f->proved)) return y;
        }
        rewind_pool(saved);
    }
    return 0;
}
/* A repeated contact can give different integer multiples of
   the same residue, spoiling interpolation at S. Instead reduce
   the pullback identity modulo P, where
      B A^(m-k) = const * P' S D^(m-k).
   For V use B D^k = const * V' S A^k. The full check is needed
   even if these congruences have unique solutions. */
static __attribute__((noinline)) E ramified(const Fibre *f) {
    if(!f->s->d || f->other) return 0;
    QPoly v,a,d;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    for(int j=0;j<(f->v?2:1);j++) {
        const QPoly *p=j?f->v:f->p;
        int k=j?f->k:f->m-f->k;
        int top=(ROOT_DEG-(j?f->p->d:f->v?f->v->d:0))/f->m;
        if(top>(p->d-1)/k) top=(p->d-1)/k;
        if(!top || !qp_deriv(&v,p) || !qp_mul(&v,&v,f->s)) continue;
        bool ok=fit(p,&v,f->b,top*k,0,k,&a,&d);
        scratch_release(mem);
        if(ok) {
            E y=check(f,j?&d:&a,j?&a:&d);
            if(y || (f->proved && *f->proved)) return y;
        }
        rewind_pool(saved);
    }
    return 0;
}
/* Approximate the root at infinity or, via z=1/(x-r), at a marked
   rational fibre. In the latter chart the equation is
   (z^n y)^m=z^(mn) P(r+1/z), n=ceil(deg(P)/m). */
static bool reflect(QPoly *p,int d,E r,bool back) {
    if(p->d>d || d>ROOT_DEG) return false;
    for(int i=p->d+1;i<=d;i++) p->c[i]=z();
    for(int k=0;k<2;k++) {
        if(k==back) {
            for(int j=d-1;j>=0;j--) for(int i=j;i<d;i++) {
                E v=mul(r,p->c[i+1]);
                if(!exact(v) || !exact(p->c[i]=add(p->c[i],v))) return false;
            }
        } else for(int i=0;i<d-i;i++) {
            E v=p->c[i]; p->c[i]=p->c[d-i]; p->c[d-i]=v;
        }
    }
    p->d=d;
    while(p->d && isint(p->c[p->d],0)) p->d--;
    return !qp_zero(p);
}
static bool pade(const E *v,int i,int j,QPoly *a,QPoly *d) {
    d->d=j; d->c[j]=one();
    if(j) {
        E *data=scratch_try((size_t)j*(j+1)*sizeof(E));
        if(!data) return false;
        for(int r=0;r<j;r++) {
            E *row=data+r*(j+1);
            for(int h=0;h<j;h++) row[h]=v[i+1+r+h-j];
            row[j]=neg(v[i+1+r]);
        }
        if(curve_linear(data,j,j,d->c)!=1) return false;
    }
    a->d=i;
    for(int h=0;h<=i;h++) {
        E sum=z();
        for(int l=0;l<=j && l<=h;l++) {
            E t=mul(v[h-l],d->c[j-l]);
            if(!exact(t) || !exact(sum=add(sum,t))) return false;
        }
        a->c[i-h]=sum;
    }
    return true;
}
static __attribute__((noinline)) E contact(const Fibre *f,E r) {
    QPoly p=*f->p,a,d;
    int m=f->m,n=(p.d+m-1)/m;
    if(n*m>ROOT_DEG) return 0;
    if(r && !reflect(&p,n*m,r,false)) return 0;
    if(p.d!=n*m) return 0;
    E v[ROOT_DEG+1];
    int mem=scratch_mark();
    for(int j=0;j+n<=ROOT_DEG/m;j++) {
        if(!series(v,n+2*j,&p,m)) break;
        int saved=mark();
        bool ok=pade(v,n+j,j,&a,&d);
        scratch_release(mem);
        if(ok && r) ok=reflect(&a,n+j,neg(r),true) && reflect(&d,j,neg(r),true);
        if(ok) {
            E y=check(f,&a,&d);
            if(y || (f->proved && *f->proved)) return y;
        }
        rewind_pool(saved);
    }
    return 0;
}
/* If P=c A^m + lambda S^h then S P' - h P S' is proportional
   to B A^(m-k). This includes repeated contact on a nonlinear
   fibre, where the interpolation data can be too sparse. */
static __attribute__((noinline)) E polynomial(const Fibre *f) {
    QPoly u,v,a,d;
    if(!f->s->d || !qp_deriv(&u,f->p) || !qp_deriv(&v,f->s) ||
       !qp_mul(&u,&u,f->s) || !qp_mul(&v,&v,f->p)) return 0;
    qp_set(&d,one());
    int saved=mark();
    for(int h=1;h*f->s->d<=ROOT_DEG;h++) {
        rewind_pool(saved);
        a=u;
        if(!qp_addmul(&a,&v,0,integer(-h)) || qp_zero(&a) ||
           (a.d-f->b->d)%(f->m-f->k) || !qp_div(&a,&a,f->b) ||
           !root(&a,f->m-f->k)) continue;
        E y=check(f,&a,&d);
        if(y || (f->proved && *f->proved)) return y;
    }
    return 0;
}

/* At infinity let S=constant*(P D^m-c V A^m). If the term
   V A^m dominates by more than deg A, the leading coefficients
   of the quotient S/V are those of a scalar times A^m. Its
   normalized m-th root determines A; the remainder then gives D.
   Also try the reciprocal case. This avoids forming S' or P S',
   which can overflow even when A,D have small integer coefficients. */
static __attribute__((noinline)) E leading(const Fibre *f) {
    int n=f->s->d,m=f->m,saved=mark();
    if(n<m) return 0;
    for(int j=0;j<2;j++) {
        const QPoly *u=j?f->p:f->v,*v=j?f->v:f->p;
        int h=n-(u?u->d:0);
        if(h<m || h%m || n-h/m<=(v?v->d:0)) continue;
        rewind_pool(saved);
        QPoly r=*f->s,t,a,d;
        if(!u) a=r;
        else if(!qp_divrem(&r,u,&a)) continue;
        E lc=a.c[a.d];
        if(!root(&a,m)) continue;
        if(u) t=*u; else qp_set(&t,one());
        if(!times(&t,&a,m)) continue;
        r=*f->s;
        if(!qp_addmul(&r,&t,0,neg(lc)) || qp_zero(&r)) continue;
        if(!v) d=r;
        else if(!qp_div(&d,&r,v)) continue;
        if(!root(&d,m)) continue;
        E y=check(f,j?&d:&a,j?&a:&d);
        if(y || (f->proved && *f->proved)) return y;
    }
    rewind_pool(saved);
    return 0;
}

extern bool cas_fibre_layer(const QPoly *,int,QPoly *);

/* L contains A^(k-1) D^(m-k-1). Away from collisions these are
   recognizable by multiplicity even if the residues are not uniform. */
static __attribute__((noinline)) E layers(const Fibre *f) {
    int i=f->k-1,j=f->m-f->k-1;
    if(f->other || f->quotient || f->repetitions || i==j ||
       f->b->d<2 || (i<2 && j<2)) return 0;
    QPoly a,d;
    if(!cas_fibre_layer(f->b,i,&a) || !cas_fibre_layer(f->b,j,&d) ||
       (!a.d && !d.d)) return 0;
    return check(f,&a,&d);
}

static E construct(const Fibre *src) {
    Fibre f=*src;
    const QPoly *p=f.p,*s=f.s;
    int m=f.m;
    bool *proved=f.proved;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E u=leading(&f);
    if(!u && !(proved && *proved)) u=residues(&f);
    if(!u && !(proved && *proved)) {
        rewind_pool(saved);
        u=ramified(&f);
    }
    if(!u && !f.v && !f.other && !(proved && *proved)) {
        rewind_pool(saved);
        u=polynomial(&f);
    }
    if(!u && !f.v && !(proved && *proved) && p->d%m==0) {
        rewind_pool(saved);
        u=contact(&f,0);
    }
    if(!u && !f.v && !(proved && *proved) && s->d) {
        rewind_pool(saved);
        E r=0;
        if(isint(s->c[0],0)) r=z();
        else if(s->d==1) r=divide(neg(s->c[0]),s->c[1]);
        if(r && exact(r)) u=contact(&f,r);
    }
    if(!u && !(proved && *proved)) {
        rewind_pool(saved);
        u=layers(&f);
    }
    scratch_release(mem);
    if(!u) rewind_pool(saved);
    return u;
}

extern bool cas_fibre_split(const QPoly *,const QPoly *,const QPoly *,
                            const QPoly *,const QPoly *,int,int,QPoly *);

/* Peel a verified logarithm from a proper factor of S. Recompute
   the differential after every subtraction. Factor hints are allowed
   to fail or to group several distinct residues together. */
static __attribute__((noinline)) E blocks(const Fibre *base) {
    QPoly s=*base->s,b=*base->b,part,other,next;
    Fibre f=*base;
    E result=z();
    f.b=&b;
    while(s.d>1) {
        part=s;
        E y=0;
        while(!y) {
            int mem=scratch_mark();
            QPoly smaller;
            bool split=cas_fibre_split(&part,&b,&s,f.p,f.v,f.m,f.k,&smaller);
            scratch_release(mem);
            if(!split || !qp_div(&other,&s,&smaller)) return 0;
            part=smaller;
            f.s=&part;
            f.other=&other;
            f.next=&next;
            y=construct(&f);
        }
        result=add(result,y);
        b=next; s=other;
        f.s=&s; f.other=NULL; f.next=NULL;
        y=construct(&f);
        if(y) return add(result,y);
        if(f.proved && *f.proved) return 0;
    }
    return 0;
}

static E single(const QPoly *p,const QPoly *b,const QPoly *s,
                E y,E x,int m,int k,bool *proved,const QPoly *v) {
    if(m<3 || m>ROOT_DEG || k<1 || k>=m || qp_zero(b)) return 0;
    Fibre f={p,s,b,v,y,x,m,k,0,proved,NULL,NULL,NULL};
    E out=construct(&f);
    if(out || s->d<2 || (proved && *proved)) return out;
    int saved=mark();
    out=blocks(&f);
    if(!out) rewind_pool(saved);
    return out;
}
/* Different weights on a real cover. Write P=prod F_l and
   Y=prod F_l^(l/m); T=P Y'/Y. Since P is monic square-free,
   gcd(P, m T-l P') recovers exactly F_l. For a unit k mod m choose
   e_l in 1..m-1 satisfying k e_l = -l (mod m). Then
       Y/P = H / Q^(k/m), Q=prod F_l^e_l, H=prod F_l^floor(k e_l/m).
   For even m require k invertible mod m. Then e_l/m has exactly
   the denominator of l/m after reduction, so every even root is on
   its certified real domain. Build Q^(1/m) factor by factor. A single
   principal m-th root of Q could erase a sign on a real odd factor. */
static __attribute__((noinline)) E multicover(const QPoly *p,const QPoly *b,
                       const QPoly *s,const QPoly *t,int m,E x) {
    if(m<3 || m>ROOT_DEG || !isint(p->c[p->d],1)) return 0;
    int mem=scratch_mark(),saved=mark(),count=0;
    QPoly dp,mt=*t;
    if(!qp_deriv(&dp,p) || !qp_scale(&mt,integer(m))) return 0;
    QPoly *parts=scratch_try((m-1)*sizeof *parts);
    if(!parts) return 0;
    for(int i=1;i<m;i++) {
        QPoly u=mt;
        if(!qp_addmul(&u,&dp,0,integer(-i)) || !qp_gcd(parts+i-1,p,&u)) { count=-1; break; }
        count+=parts[i-1].d;
    }
    E out=0;
    if(count==p->d) {
        int keep=mark();
        for(int k=1;k<m;k++) {
            rewind_pool(keep);
            if(m%2==0) {
                int a=k,c=m;
                while(c) { int d=a%c; a=c; c=d; }
                if(a!=1) continue;
            }
            QPoly q,v=*b;
            E y=one();
            qp_set(&q,one());
            bool ok=true;
            for(int i=1;i<m;i++) {
                QPoly *g=parts+i-1;
                if(!g->d) continue;
                int e=1;
                while(e<m && (k*e+i)%m) e++;
                if(e==m || !times(&q,g,e) || !times(&v,g,k*e/m)) { ok=false; break; }
                if(!(m%2)) y=mul(y,power(qp_expr(g,x),rat(e,m)));
            }
            if(!ok) continue;
            if(m%2) y=power(qp_expr(&q,x),rat(1,m));
            out=single(&q,&v,s,y,x,m,k,NULL,NULL);
            if(out) break;
        }
    }
    scratch_release(mem);
    if(!out) rewind_pool(saved);
    return out;
}

E risch_fibre(const QPoly *p,const QPoly *b,const QPoly *s,const QPoly *t,
              E rad,E a,E x,int m,bool *proved,const QChart *chart) {
    if(chart) return single(&chart->base->p,b,s,chart->y,x,m,chart->k,proved,&chart->base->q);
    if(!a) return multicover(p,b,s,t,m,x);
    int n=den(a);
    return single(p,b,s,power(rad,rat(1,n)),x,n,n-num(a),proved,NULL);
}


/* For A=x+a and S proportional to P D^m-c V A^m. With
   F=V S'-V' S, H=V S, the polynomial A F-m H is divisible by
   D^(m-1). Eliminate a from this and its derivative. The Wronskian
   F^2 + m(H F'-H' F) contains D^(m-2), even when several pole
   orders hide the corresponding layer of the full numerator. */
static __attribute__((noinline)) bool linear_layer(const Fibre *f,QPoly *d) {
    const QPoly *v=f->v,*s=f->s;
    if(s->d+v->d>(ROOT_DEG+2)/2) return false;
    QPoly h,g,w,t;
    if(!qp_deriv(&g,s) || !qp_mul(&g,&g,v) || !qp_deriv(&h,v) ||
       !qp_mul(&h,&h,s) || !qp_addmul(&g,&h,0,integer(-1)) ||
       !qp_mul(&h,v,s) || !qp_mul(&w,&g,&g) ||
       !qp_deriv(&t,&g) || !qp_mul(&t,&t,&h) ||
       !qp_addmul(&w,&t,0,integer(f->m)) ||
       !qp_deriv(&t,&h) || !qp_mul(&t,&t,&g) ||
       !qp_addmul(&w,&t,0,integer(-f->m))) return false;
    if(f->m==3) {
        extern int rational_factor(const E *,int,E *);
        d->d=rational_factor(w.c,w.d,d->c);
        return d->d==1 && qp_scale(d,divide(one(),d->c[1]));
    }
    return cas_fibre_layer(&w,f->m-2,d) && d->d;
}

/* For a pole of order h the pullback numerator includes
   P^(h-1) D^(mh-k-1). Recover D from this multiplicity, then
   P D^m = lambda S modulo V recovers the possible A^m.
   A wrong multiplicity or an unlucky prime only spoils the hint. */
static __attribute__((noinline)) E repeated_guess(const Fibre *f,bool linear) {
    if(!f->v) return 0;
    QPoly d,g,a,r,h;
    int mem=scratch_mark();
    qp_set(&d,one());
    bool found=linear?linear_layer(f,&d):
        f->other || cas_fibre_layer(f->b,f->m*(1+f->repetitions)-f->k-1,&d);
    scratch_release(mem);
    g=*f->p;
    if(!found || !times(&g,&d,f->m)) return 0;
    r=g; h=*f->s;
    E scale;
    if(!qp_divrem(&r,f->v,NULL) || !qp_divrem(&h,f->v,NULL) ||
       !ratio(&r,&h,&scale) || !qp_addmul(&g,f->s,0,neg(scale)) ||
       !qp_div(&a,&g,f->v) || !root(&a,f->m)) return 0;
    return check(f,&a,&d);
}

static E repeated(const Fibre *f) { return repeated_guess(f,false); }

/* Uniform repeated poles. Only accept a proved power of S with
   monic denominator. Other patterns may have distinct layers. */
static __attribute__((noinline)) E uniform(const QPoly *p,const QFrac *r,E rad,E a,E x,
                       int m,const QChart *chart,bool *proved) {
    if((!a && !chart) || m<3 || m>ROOT_DEG || !isint(r->q.c[r->q.d],1)) return 0;
    QPoly s;
    Fibre f={.p=chart?&chart->base->p:p,.s=&s,.b=&r->p,
             .v=chart?&chart->base->q:NULL,.x=x,.m=m,
             .k=chart?chart->k:m-num(a),.y=chart?chart->y:power(rad,rat(1,m))};
    int saved=mark();
    for(int h=2;h<=r->q.d;h++) {
        if(r->q.d%h) continue;
        rewind_pool(saved);
        s=r->q;
        if(!root(&s,h)) continue;
        QPoly b=s;
        if(!times(&b,&s,h-1) || !qp_addmul(&b,&r->q,0,integer(-1)) || !qp_zero(&b))
            continue;
        f.repetitions=h-1;
        f.b=&r->p;
        int keep=mark();
        E y=repeated(&f);
        if(!y) { rewind_pool(keep); y=construct(&f); }
        if(y) return y;
        /* A constant holomorphic remainder is determined modulo P:
           the repeated numerator must vanish there. Only accept it
           after reconstructing and checking the full pullback. */
        if(chart && proved) {
            QPoly q=r->q;
            b=r->p;
            E scale;
            if(!qp_divrem(&b,f.p,NULL) || !qp_divrem(&q,f.p,NULL) ||
               !ratio(&b,&q,&scale)) continue;
            b=r->p; qp_set(&q,one());
            if(!holomorphic(&f,&q) || !qp_addmul(&b,&r->q,0,neg(scale)) ||
               qp_zero(&b)) continue;
            f.b=&b;
            keep=mark();
            if(!repeated(&f)) {
                rewind_pool(keep);
                if(!construct(&f)) continue;
            }
            *proved=true;
            return 0;
        }
    }
    return 0;
}

/* Remove exactly one verified order-h differential. A successful
   fit may leave any lower degree rational coefficient on the same
   cover. Verify it independently instead of assuming it vanishes. */
static __attribute__((noinline)) E peel(const QFrac *r,const QPoly *part,
                      int h,E x,int m,const QChart *chart,bool *proved) {
    QFrac tail;
    QPoly power=*part;
    if(!part->d || h*part->d>=r->q.d || !times(&power,part,h-1) ||
       !qp_div(&tail.q,&r->q,&power)) return 0;
    Fibre f={.p=&chart->base->p,.s=part,.b=&r->p,.v=&chart->base->q,
             .x=x,.m=m,.k=chart->k,.y=chart->y,.other=&tail.q,.next=&tail.p,
             .repetitions=h-1};
    int base=mark();
    E head=repeated(&f);
    if(!head) { rewind_pool(base); head=leading(&f); }
    if(!head) { rewind_pool(base); head=repeated_guess(&f,true); }
    if(!head || qp_zero(&tail.p)) return 0;
    E y=squarefree_mod(tail.q.c,tail.q.d)?
        single(f.p,&tail.p,&tail.q,f.y,x,m,f.k,proved,f.v):
        uniform(NULL,&tail,0,0,x,m,chart,proved);
    return y?add(head,y):0;
}

/* A modular layer S only suggests the factor. Exact divisibility
   of Q by S^h and the full differential identity are both required.
   Distinct components can have the same pole order, so try rational
   factors of the monic power as well. */
static __attribute__((noinline)) E mixed(const QFrac *r,E x,int m,
                           const QChart *chart,bool *proved) {
    extern bool cas_primary_split(QPoly *,QPoly *);
    QPoly part,rest;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    for(int h=2;h<r->q.d;h++) {
        rewind_pool(saved);
        bool ok=cas_fibre_layer(&r->q,h,&part);
        scratch_release(mem);
        if(!ok || !part.d || part.d*h>r->q.d) continue;
        if(part.d*h==r->q.d) {
            rest=r->q;
            if(!root(&rest,h)) continue;
            E linear[ROOT_DEG/2];
            int count=0;
            for(;;) {
                bool last=!cas_primary_split(&rest,&part);
                if(last) part=rest;
                int keep=mark();
                E y=peel(r,&part,h,x,m,chart,proved);
                if(y || *proved) return y;
                /* A rational contact can split from either fibre.
                   Try adjoining one such linear factor without a
                   full subset search. At most floor(deg Q/h)
                   linear factors can have been removed. */
                if(part.d==1 && count<ROOT_DEG/2) linear[count++]=part.c[0];
                else for(int i=0;i<count;i++) {
                    rewind_pool(keep);
                    QPoly block=part;
                    if(qp_scale(&block,linear[i]) && qp_addmul(&block,&part,1,one())) {
                        y=peel(r,&block,h,x,m,chart,proved);
                        if(y || *proved) return y;
                    }
                }
                rewind_pool(keep);
                if(last) break;
            }
            continue;
        }
        E y=peel(r,&part,h,x,m,chart,proved);
        if(y || *proved) return y;
        /* Small rational reconstruction can lose coefficients
           of a double layer. Try the exact gcd in that case. */
        rewind_pool(saved);
        if(h==2 && qp_deriv(&rest,&r->q) && qp_gcd(&part,&rest,&r->q)) {
            y=peel(r,&part,h,x,m,chart,proved);
            if(y || *proved) return y;
        }
    }
    return 0;
}

E risch_repeated_fibre(const QPoly *p,const QFrac *r,E rad,E a,E x,
                       int m,const QChart *chart,bool *proved) {
    int saved=mark();
    E y=uniform(p,r,rad,a,x,m,chart,proved);
    if(y || !chart || *proved || r->q.d<3 || m<3 || m>ROOT_DEG) return y;
    rewind_pool(saved);
    return mixed(r,x,m,chart,proved);
}

/* A numerator may be too long for QFrac even when its polynomial
   part and proper fraction are individually small. Use the same
   residue interpolation, then compare both parts exactly. */
E risch_wide_fibre(const QFrac *base,E coeff,E rad,E e,E x,bool *proved) {
    int m=den(e);
    if(m<3 || m>ROOT_DEG || num(e)>=0 || num(e)<=-m || op(coeff)!=DIV) return 0;
    int k=-num(e);
    int n=polynomial_order(left(coeff),x);
    if(n<=ROOT_DEG || n>2*ROOT_DEG) return 0;
    QFrac d;
    QPoly s,h,b;
    if(!qf_read(right(coeff),x,&d) || d.q.d ||
       !qp_div(&s,&d.p,&base->q) || !s.d || n>s.d+ROOT_DEG) return 0;
    E *w=cas_dense_poly(left(coeff),x,&n);
    for(int j=0;j<=n;j++) if(!exact(w[j])) return 0;
    if(!split(w,n,&s,&h,&b) || qp_zero(&b)) return 0;
    Fibre f={.p=&base->p,.v=base->q.d?&base->q:NULL,.s=&s,.b=&b,
             .y=power(rad,rat(1,m)),.x=x,.m=m,.k=k,.proved=proved,.quotient=&h};
    return construct(&f);
}

static bool squarefree_long(const E *p,int h) {
    if(h<=ROOT_DEG) return squarefree_mod(p,h);
    extern int cas_pair_gcd_mod(const E *,int,const E *,int,E *,bool);
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E *d=scratch_try(2*(h+1)*sizeof *d);
    if(!d) return false;
    bool ok=true;
    for(int i=1;i<=h;i++) if(!exact(d[i-1]=mul(p[i],integer(i)))) { ok=false; break; }
    ok=ok && scratch_available()>=3*(h+1)*sizeof(int) &&
       cas_pair_gcd_mod(p,h,d,h-1,d+h,false)==0;
    cas_rewind(mem,saved);
    return ok;
}

/* A polynomial change of variable on y^m=P/V may have deg(PV)>31.
   Work with the original P and V separately. If P-c V A^m = lambda S,
   reduction modulo V determines lambda. Check the whole power after
   recovering the leading coefficients of A, not merely modulo V.
   With Q=A^k the numerator of m z^(k-1) dz/(1-c z^m), z=A/y,
   over V S y^k is (m/k) S V Q' + Q (S V'-S' V).
   Thus no intermediate contains P V and we can compare even a long
   numerator by its remainder and quotient separately. */
E risch_curve_poly(E coeff,E rad,E e,E x,bool *proved) {
    int m=den(e);
    if(m<3 || m>ROOT_DEG || num(e)>=0 || num(e)<=-m ||
       op(coeff)!=DIV || op(rad)!=DIV) return 0;
    int k=-num(e),n=polynomial_order(left(coeff),x);
    if(n<=ROOT_DEG || n>2*ROOT_DEG) return 0;
    int h=polynomial_order(left(rad),x);
    if(h<1 || h>2*ROOT_DEG) return 0;
    QFrac *t=scratch_try(2*sizeof *t);
    if(!t || !qf_read(right(rad),x,t) || t->q.d || !t->p.d ||
       h>ROOT_DEG+t->p.d || !qf_read(right(coeff),x,t+1) || t[1].q.d) return 0;
    QPoly *v=&t->p,*s=&t[1].p,*b=&t[1].q,*a=&t->q;
    if(!qp_div(s,s,v) || !s->d) return 0;
    E *p=cas_dense_poly(left(rad),x,&h);
    if(h<1 || h>ROOT_DEG+v->d) return 0;
    for(int i=0;i<=h;i++) if(!exact(p[i])) return 0;
    /* Require an open real branch at infinity or at the origin.
       Keep the original root in the answer also where V<0. */
    if(!(m%2) && !((h+v->d)%2) && (num(p[h])<0)!=(num(v->c[v->d])<0) &&
       (!num(p[0]) || !num(v->c[0]) || (num(p[0])<0)!=(num(v->c[0])<0))) return 0;
    bool smooth=squarefree_long(p,h) && squarefree_mod(v->c,v->d);
    E *w=cas_dense_poly(left(coeff),x,&n);
    if(n<=ROOT_DEG || n>2*ROOT_DEG) return 0;
    for(int i=0;i<=n;i++) if(!exact(w[i])) return 0;
    QPoly g,r,q;
    /* Clearing an extra 1/V in a sum can leave V on both sides. */
    if(n>=v->d && qp_div(&g,s,v)) {
        if(!g.d || !split(w,n,v,NULL,&r) || !qp_zero(&r)) return 0;
        *s=g; w+=v->d; n-=v->d;
    }
    if(!split(p,h,v,a,b)) return 0;
    smooth=smooth && qp_gcd(&g,b,v) && !g.d;
    r=*s;
    E lambda;
    if(!qp_divrem(&r,v,&q) || !ratio(b,&r,&lambda) ||
       !qp_addmul(a,&q,0,neg(lambda)) || qp_zero(a)) return 0;
    E c=a->c[a->d];
    g=*a;
    if(!root(a,m)) return 0;
    qp_set(&q,one());
    if(!times(&q,a,k)) return 0;
    r=q;
    if(!times(&r,a,m-k) || !qp_addmul(&g,&r,0,neg(c)) || !qp_zero(&g)) return 0;
    int l=q.d+s->d+v->d-1;
    if(l>2*ROOT_DEG) return 0;
    E *u=scratch_try((l+1)*sizeof *u);
    if(!u) return 0;
    for(int i=0;i<=l;i++) u[i]=z();
    for(int i=0;i<=s->d;i++) if(!isint(s->c[i],0))
        for(int j=0;j<=v->d;j++) if(!isint(v->c[j],0)) {
            E a=mul(s->c[i],v->c[j]);
            if(!exact(a)) return 0;
            for(int d=0;d<=q.d;d++) {
                int r=m*d+k*(j-i),index=i+j+d-1;
                if(!r || isint(q.c[d],0)) continue;
                E b=mul(a,q.c[d]);
                if(!exact(b) || !exact(b=mul(b,rat(r,k))) ||
                   !exact(u[index]=add(u[index],b))) return 0;
            }
        }
    E scale;
    /* Compare directly first: long division by a nonmonic S can
       overflow even when the two polynomials are identical. */
    Fibre f={.x=x,.y=power(rad,rat(1,m)),.m=m,.k=k};
    while(l && isint(u[l],0)) l--;
    if(n==l && !isint(u[l],0)) {
        scale=divide(w[n],u[l]);
        if(exact(scale)) {
            int i=0;
            while(i<=n && w[i]==mul(scale,u[i])) i++;
            if(i>n) goto solved;
        }
    }
    if(!split(w,n,s,NULL,b) || !split(u,l,s,NULL,&r) || !ratio(b,&r,&scale)) return 0;
    for(int i=n>l?n:l;i>=s->d;i--) {
        E term=i>l?z():mul(scale,u[i]);
        if(!exact(term)) return 0;
        if(term!=(i>n?z():w[i])) {
            /* At finite places a polynomial remainder divided by V y^k
               is regular on a square-free cover. Its degree tests all
               places at infinity at once. */
            if(smooth && (i-s->d+1)*m<h*k+v->d*(m-k)) *proved=true;
            return 0;
        }
    }
solved:
    qp_set(&g,one());
    return answer(&f,a,&g,c,scale);
}
