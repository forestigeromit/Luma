/* One exponential mode exp(U) H B(x,L), U nonconstant in Q(x),
   H=P^a algebraic, L=log(V) or log|V| with V nonconstant in Q(x).
   At a pole of U, exp(U) has an essential singularity, so it remains
   transcendental over C(x,L,H). In Liouville's decomposition take the
   coefficient of exp(U) at exponential infinity. Log derivatives have
   no such term. Divide that coefficient of the exact part by H and
   trace to C(x,L). The normalized trace y must solve

       D y + (U' + a P'/P) y = B.

   Conversely y H exp(U) is a primitive. This argument does not assume
   the degree of H: P can have repeated factors or be a perfect power. */
#include "dfield.h"

typedef struct { E x,p,log,t; bool even; } Mode;
typedef struct { E u,a,b; } Term;
static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool zero(E a) { return isint(a,0); }

/* Keep all log coefficients together until after cancellation. Never
   split a sum into independent obstructions according to its syntax. */
static bool extract(E f,Mode *m,Term *v) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    *v=(Term){z(),z(),one()};
    if(k==NUM || f==m->x) { v->b=f; return true; }
    if(k==EXP || k==EULER) { v->u=k==EXP?a:one(); return true; }
    if(k==LOG) {
        if(m->log && m->log!=f) return false;
        m->log=f; v->b=m->t;
        return true;
    }
    if(k==POW && op(b)!=NUM) return false;
    if(k==SQRT || k==ABS || (k==POW && den(b)>1)) {
        if(k==ABS) a=power(a,integer(2));
        if(m->p && m->p!=a) return false;
        m->p=a;
        v->a=k==POW?b:rat(1,2);
        if(!(den(v->a)%2)) m->even=true;
        return true;
    }
    if(k<ADD || k>NEG || !extract(a,m,v)) return false;
    if(k==NEG) { v->b=neg(v->b); return true; }
    if(k==POW) {
        if(num(b)<0 && zero(v->b)) return false;
        v->u=mul(v->u,b);
        v->a=mul(v->a,b);
        v->b=power(v->b,b);
        return op(v->a)==NUM;
    }
    Term w;
    if(!extract(b,m,&w) || (k==DIV && zero(w.b))) return false;
    if(k==ADD || k==SUB) {
        if(v->u!=w.u) return false;
        E d=sub(v->a,w.a);
        if(cas_exact_den(d)!=1) return false;
        if(num(d)>0) { v->b=mul(v->b,power(m->p,d)); v->a=w.a; }
        if(num(d)<0) w.b=mul(w.b,power(m->p,neg(d)));
    } else {
        v->u=binary(k==MUL?ADD:SUB,v->u,w.u);
        v->a=binary(k==MUL?ADD:SUB,v->a,w.a);
        if(op(v->a)!=NUM) return false;
    }
    v->b=binary(k,v->b,w.b);
    return true;
}

/* Require a common open real interval before returning a negative
   verdict. Testing a few rational points is sufficient for a witness,
   never evidence that no such interval exists. */
static bool positive(Field *k,E f,E x) {
    if(!f) return true;
    QFrac q;
    if(!qf_read(f,k->x,&q)) return false;
    E a=z(),b=z();
    for(int i=q.p.d;i>=0;i--) a=add(mul(a,x),q.p.c[i]);
    for(int i=q.q.d;i>=0;i--) b=add(mul(b,x),q.q.c[i]);
    return op(a)==NUM && op(b)==NUM && !zero(a) && !zero(b) &&
           (num(a)>0)==(num(b)>0);
}
static bool branch(Field *k,const Mode *m) {
    E p=m->even?m->p:0,v=m->log?left(m->log):0;
    if(v && op(v)==ABS) v=0;
    if(!p && !v) return true;
    for(int i=-4;i<=4;i++) {
        int saved=mark();
        E x=rat(i,2);
        bool ok=positive(k,p,x) && positive(k,v,x);
        rewind_pool(saved);
        if(ok) return true;
    }
    return false;
}

/* Exact postcondition in Q(x) or Q(x,L). Recheck each high coefficient
   before using it in a lower equation or a nonexistence certificate. */
static bool check(Field *k,E a,E b,E y) {
    if(k->bad || (k->lower && k->lower->bad)) return false;
    int saved=mark();
    /* Evaluate the entire defect before taking polynomial gcds. A
       correct solution often gives a very small zero numerator even
       when separately reducing a*y would overflow the coefficients. */
    E d=diff(y,k->x);
    if(k->lower) d=add(d,mul(k->lower->h,diff(y,k->lower->t)));
    E r=field_value(k,sub(cas_add_mul(d,a,y),b));
    bool ok=zero(r) && !k->bad;
    rewind_pool(saved);
    if(k->bad || (k->lower && k->lower->bad)) {
        /* If the unreduced product exceeded the degree range, retry
           by cancelling the factors after each individual operation. */
        k->bad=false;
        if(k->lower) k->lower->bad=false;
        r=field_calc(k,MUL,a,y);
        r=field_calc(k,ADD,r,field_diff(k,y));
        r=field_calc(k,SUB,r,b);
        ok=zero(r) && !k->bad;
        rewind_pool(saved);
    }
    return ok;
}
/* When computing a minimal denominator would overflow, try the raw
   denominator D of B. This only proposes a solution, never a proof.
   For A=C/G, B=N/D and y=Y/D the equation is
       G D Y' + (C D - G D') Y = N G D. */
static E trial(E a,E b,E x) {
    QFrac *f=scratch_try(4*sizeof *f);
    if(!f) return 0;
    QFrac *g=f+1,*y=g+1;
    QPoly *m=&y[1].p,*n=&y[1].q;
    if(!qf_sparse(a,x,f) || !qf_sparse(b,x,g) ||
       !qp_mul(m,&f->q,&g->q) || !qp_mul(n,&f->p,&g->q) ||
       !qp_deriv(&y->p,&g->q) || !qp_mul(&y->p,&y->p,&f->q) ||
       !qp_addmul(n,&y->p,0,integer(-1)) || !qp_mul(&g->p,&g->p,m)) return 0;
    int d=g->p.d-m->d+1;
    if(d<g->q.d) d=g->q.d;
    if(d>ROOT_DEG) return 0;
    int rows=d+1+(n->d>m->d?n->d:m->d);
    if(rows<=g->p.d) rows=g->p.d+1;
    E (*mat)[d+2]=scratch_try((size_t)rows*(d+2)*sizeof(E));
    if(!mat) return 0;
    for(int i=0;i<rows;i++) {
        for(int j=0;j<=d;j++) {
            E c=mul(integer(j),qp_at(m,i-j+1));
            mat[i][j]=add(c,qp_at(n,i-j));
            if(op(mat[i][j])!=NUM) return 0;
        }
        mat[i][d+1]=qp_at(&g->p,i);
    }
    if(exact_solve(&mat[0][0],rows,d+1,y->p.c)!=1) return 0;
    while(d && zero(y->p.c[d])) d--;
    y->p.d=d; y->q=g->q;
    return qf_reduce(y)?qf_expr(y,x):0;
}
static E rational(Field *k,E a,E b,bool *proved) {
    E y=0;
    int state=rational_rde(a,b,k->x,&y);
    if(state==2) { *proved=true; return 0; }
    if(state==0) {
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        y=trial(a,b,k->x);
        scratch_release(mem);
        y=retain_expr(saved,y);
    }
    return y && check(k,a,b,y)?y:0;
}

static bool polynomial(E f,E t) {
    if(f==t || !depends(f,t)) return true;
    tick();
    E b=right(f);
    if(op(f)==DIV && depends(b,t)) return false;
    if(op(f)==POW && (cas_exact_den(b)!=1 || num(b)<0)) return false;
    return polynomial(left(f),t) && (!b || polynomial(b,t));
}

/* Every finite L-pole is normal: V'/V has a nonzero residue, hence
   cannot be a rational derivative. Hermite reduction for D+a first
   removes higher poles. A remaining simple pole is impossible. For a
   polynomial right side, degree cannot increase: a has the nonzero
   rational derivative U' in addition to a logarithmic derivative,
   so the homogeneous equation has no nonzero rational solution. */
static E logarithmic(Field *k,E a,E b,bool *proved) {
    E tail=b,u=z();
    if(!polynomial(b,k->t)) {
        E rem;
        Field top={.x=k->x,.lower=k};
        u=field_split(k,b,a,&tail,&rem,proved);
        if(!u || k->bad || !check(&top,a,sub(b,add(tail,rem)),u)) return 0;
        if(!zero(rem)) { *proved=true; return 0; }
    }
    /* Taylor coefficients at L=0 retain factored rational coefficients.
       This avoids computing a gcd in x for every product in the input. */
    E coeff[DF_MAX+1];
    int n=0;
    while(depends(tail,k->t)) {
        if(n==DF_MAX) return 0;
        coeff[n]=subst(tail,k->t,z());
        tail=divide(diff(tail,k->t),integer(++n));
    }
    coeff[n]=tail;
    E next=z(),y=u;
    for(int j=n;j>=0;j--) {
        E c=sub(coeff[j],mul(integer(j+1),mul(next,k->h)));
        if(!(next=rational(k,a,c,proved))) return 0;
        if(!zero(next)) y=add(y,j?mul(next,cas_pow_int(k->t,j)):next);
    }
    /* The principal part and each coefficient were checked separately. */
    return y;
}

/* A rational coefficient can have a removable pole where P is a
   perfect power. In particular, exp(x) sqrt((x-c)^2) needs two
   different constants on the two half-lines. Verify P=b F^j first,
   then cancel in the coefficient field before joining the branches. */
static __attribute__((noinline)) E primitive(Field *k,const Mode *m,E u,E a,E y) {
    E x=m->x,h=power(m->p,a),cut=0;
    QFrac f;
    QPoly g,w,t;
    if(den(a)>1 && qf_read(m->p,x,&f) && !f.q.d && !squarefree_mod(f.p.c,f.p.d)) {
        if(!qp_deriv(&g,&f.p) || !qp_gcd(&g,&f.p,&g)) return 0;
        if(g.d) {
            E c=f.p.c[f.p.d];
            if(!qp_div(&w,&f.p,&g) || !w.d || !qp_scale(&w,divide(one(),c))) return 0;
            int j=f.p.d/w.d;
            qp_set(&t,c);
            for(int i=0;i<j;i++) if(!qp_mul(&t,&t,&w)) return 0;
            if(!qp_addmul(&t,&f.p,0,integer(-1))) return 0;
            if(qp_zero(&t) && !(j%den(a))) {
                E r=mul(a,integer(j));
                if(op(r)!=NUM || (!(den(a)%2) && num(c)<0)) return 0;
                if(!(den(a)%2) && num(r)%2) {
                    if(w.d==1) cut=neg(w.c[0]);
                    else for(int i=0;i<=w.d;i++)
                        if(num(w.c[i])<0 || (i%2 && !zero(w.c[i]))) return 0;
                }
                Field top={.x=x,.lower=m->log?k:NULL};
                y=field_value(&top,mul(y,power(qp_expr(&w,x),r)));
                if(top.bad || k->bad) return 0;
                h=power(c,a);
            } else {
                /* Avoid a hidden jump at a multiple zero when a more
                   general repeated factor would need its own sign cuts. */
                if(m->log || !qf_read(y,x,&f) || !qp_gcd(&t,&f.q,&g) || t.d) return 0;
            }
        }
    }
    if(m->log) y=subst(y,m->t,m->log);
    E d=one();
    if(op(y)==DIV) { d=right(y); y=left(y); }
    if(d==m->p && den(a)>1 && num(a)>0 && num(a)<den(a) && h==power(m->p,a)) {
        d=power(m->p,sub(one(),a)); h=one();
    } else if(op(h)==POW && cas_exact_num(right(h))<0) {
        d=mul(d,power(left(h),neg(right(h)))); h=one();
    }
    y=divide(mul(mul(y,h),unary(EXP,u)),d);
    if(!cut) return y;
    if(!isfinite(numeric(y,x,scalar(cut)))) return 0;
    E c=mul(integer(2),subst(y,x,cut));
    return piece(node(LT,x,cut),sub(c,y),y);
}

static E solve(E f,E x,bool *proved) {
    Mode m={.x=x,.t=var('8')};
    Term v;
    if(!extract(f,&m,&v) || !m.p || !depends(m.p,x) || !depends(v.u,x)) return 0;
    Field k={.x=x,.t=m.t};
    E u=field_value(&k,v.u),p=field_value(&k,m.p);
    if(k.bad || op(u)==NUM || op(p)==NUM) return 0;
    E du=field_diff(&k,u);
    if(k.bad || zero(du)) return 0;
    /* Prefer a positive fractional generator. This lets differentiation
       of sqrt(P) and of P^(1/2) lead to the same rational equation. */
    if(num(v.a)<0 && den(v.a)>1) {
        v.a=add(v.a,one());
        if(op(v.a)!=NUM) return 0;
        v.b=divide(v.b,m.p);
    }
    E dp=field_diff(&k,p);
    if(k.bad) return 0;
    /* Retain the factored expression if a Euclidean gcd overflows.
       rational_rde can still certify its denominator modulo primes. */
    E raw=cas_add_mul(du,v.a,divide(dp,p)),a=field_value(&k,raw);
    if(k.bad) { k.bad=false; a=raw; }
    if(zero(a)) return 0;
    if(m.log) {
        E arg=left(m.log);
        if(op(arg)==ABS) arg=left(arg);
        E g=field_value(&k,arg);
        if(k.bad || op(g)==NUM) return 0;
        k.h=field_calc(&k,DIV,field_diff(&k,g),g);
        if(k.bad || zero(k.h)) return 0;
    }
    bool impossible=false;
    E y=m.log?logarithmic(&k,a,v.b,&impossible):rational(&k,a,v.b,&impossible);
    if(k.bad) return 0;
    if(!y) {
        *proved=impossible && branch(&k,&m);
        return 0;
    }
    return primitive(&k,&m,u,v.a,y);
}

E algexp_int(E f,E x,bool *proved) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    *proved=false;
    E y=solve(f,x,proved);
    scratch_release(mem);
    return retain_expr(saved,y);
}
