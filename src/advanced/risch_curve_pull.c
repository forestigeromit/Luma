/* Logarithmic terms on a product of real radicals. Write f=a*t/K,
   t=product H_i^r_i, -1<r_i<1, Z=t^m=P/Q, m=lcm(den r_i).
   Then f dx = [a/(K*t'/t)] dt. Test membership of the bracket
   in Q(Z), without assuming the real roots are independent. This
   is a constructive reduction only. A failed test proves nothing. */
#include "qfield.h"

static E one(void) { return integer(1); }
static E zero(void) { return integer(0); }
static void unit(QFrac *a) {
    qp_set(&a->p,one());
    qp_set(&a->q,one());
}

/* If reduced N/D is a degree-k rational function of P/Q, both N
   and D have homogeneous expansions of the same degree k in P,Q.
   Indeed, coprime homogeneous forms remain coprime after substitution
   of coprime P,Q. One must retain its degree k max(deg P,deg Q).
   Recover c_i by taking remainders modulo P; each exact division
   certifies one step of N=sum_i c_i P^i Q^(k-i). If the degrees
   differ, the basis is triangular and we can read the coefficients
   from infinity instead. */
static bool recover(QPoly *u,const QFrac *z,int k) {
    bool reverse=z->p.d>z->q.d;
    const QPoly *p=reverse?&z->q:&z->p,*q=reverse?&z->p:&z->q;
    QPoly a,b,c;
    qp_set(&a,one());
    for(int j=0;j<k;j++) if(!qp_mul(&a,&a,q)) return false;
    c.d=k;
    for(int j=0;j<=k;j++) {
        E x=zero();
        if(p->d!=q->d) {
            E top=divide(qp_at(u,a.d),a.c[a.d]);
            if(op(top)!=NUM || !qp_addmul(u,&a,0,neg(top))) return false;
            c.c[reverse?k-j:j]=top;
            if(j<k && (!qp_div(&a,&a,q) || !qp_mul(&a,&a,p))) return false;
            continue;
        }
        b=*u;
        if(!qp_divrem(&b,p,NULL)) return false;
        if(!qp_zero(&b)) {
            E h=b.c[b.d];
            int d=b.d;
            b=a;
            if(!qp_divrem(&b,p,NULL) || qp_zero(&b) || b.d!=d ||
               op(x=divide(h,b.c[d]))!=NUM || !qp_addmul(u,&a,0,neg(x))) return false;
        }
        c.c[reverse?k-j:j]=x;
        if(j<k && (!qp_div(u,u,p) || !qp_div(&a,&a,q))) return false;
    }
    if(!qp_zero(u)) return false;
    while(c.d && isint(c.c[c.d],0)) c.d--;
    *u=c;
    return true;
}

/* Use the sparse coefficients of C(t^m), not an expanded
   degree-m matrix. A square-free S(z) with S(0)!=0 gives a
   square-free S(t^m), so the logarithmic root sum is regular
   between real poles. */
static E compose(const QPoly *a,int m) {
    E r=0;
    for(int j=m*a->d;j>=0;j--) r=cons(j%m?zero():a->c[j/m],r);
    return r;
}

static bool times_z(QPoly *p) {
    if(p->d>=ROOT_DEG) return false;
    for(int i=p->d;i>=0;i--) p->c[i+1]=p->c[i];
    p->d++; p->c[0]=zero();
    return true;
}

/* Hermite reduction in z. For V=W*S, S=squarefree part away
   from zero, W=gcd(V,V') times z if V(0)=0 and gcd otherwise, solve
      U = (S-m z S W'/W) A + m z S A' + W C.
   The degree bounds deg A<deg W, deg C<deg S suffice for proper
   fractions. Then U(t^m)/V(t^m) = D_t(t A/W)+C/S.
   The full z-adic pole belongs in W. Its principal terms t^(-mj)
   never have exponent -1 since m>=2, so none contributes a log.
   z*S*W'/W is polynomial since all its possible poles divide z*S. */
static E integrate(QFrac *f,E t,E z,int m,QPoly *work) {
    QPoly *u=&f->p,*v=&f->q,*w=work,*s=w+1,*a=w+2,*c=w+3,*d=w+4;
    if(!v->d || !qp_divrem(u,v,a)) return 0;
    for(int i=1;i<=a->d;i++)
        if(op(a->c[i]=divide(a->c[i],integer(1+i*m)))!=NUM) return 0;
    E y=mul(t,qp_expr(a,z));
    if(qp_zero(u)) return y;
    if(!qp_deriv(d,v) || !qp_gcd(w,v,d) ||
       (isint(v->c[0],0) && !times_z(w)) || !qp_div(s,v,w) || isint(s->c[0],0)) return 0;
    if(!w->d) *c=*u;
    else {
        if(!qp_deriv(d,w) || !qp_mul(d,d,s) || !times_z(d) || !qp_div(d,d,w)) return 0;
        int n=v->d;
        E (*matrix)[n+1]=scratch_try(n*(n+1)*sizeof(E));
        if(!matrix) return 0;
        for(int i=0;i<n;i++) {
            for(int j=0;j<w->d;j++) {
                E g=mul(integer(1+m*j),qp_at(s,i-j));
                E h=mul(integer(m),qp_at(d,i-j));
                if(op(g)!=NUM || op(h)!=NUM ||
                   op(matrix[i][j]=sub(g,h))!=NUM) return 0;
            }
            for(int j=0;j<s->d;j++) matrix[i][w->d+j]=qp_at(w,i-j);
            matrix[i][n]=qp_at(u,i);
        }
        E r[ROOT_DEG];
        if(exact_solve(&matrix[0][0],n,n,r)!=1) return 0;
        for(int j=0;j<n;j++) if(op(r[j])!=NUM) return 0;
        /* Check every coefficient of the recovered identity. */
        for(int i=0;i<n;i++) {
            E u=matrix[i][n];
            for(int j=0;j<n;j++) {
                E t=mul(r[j],matrix[i][j]);
                if(op(t)!=NUM || op(u=sub(u,t))!=NUM) return 0;
            }
            if(!isint(u,0)) return 0;
        }
        a->d=w->d-1;
        if(s->d) c->d=s->d-1;
        else qp_set(c,zero());
        for(int i=0;i<w->d;i++) a->c[i]=r[i];
        for(int i=0;i<s->d;i++) c->c[i]=r[w->d+i];
        while(c->d && isint(c->c[c->d],0)) c->d--;
        y=add(y,mul(t,divide(qp_expr(a,z),qp_expr(w,z))));
    }
    if(qp_zero(c)) return y;
    /* Each successive list tail needs its own expression handle. */
    if(c->d>=s->d || m>(UINT16_MAX-1)/s->d || !cas_squarefree(s->c,s->d)) return 0;
    return add(y,root_log_sum(compose(c,m),compose(s,m),t));
}

static bool ratio(QFrac *f,QFrac *w,QPoly *g) {
    /* Cancel before cross multiplication: a large expanded denominator
       can already occupy the entire polynomial table. */
    if(qp_zero(&w->p)) return false;
    for(int i=0;i<2;i++) {
        QPoly *a=i?&f->q:&f->p,*b=i?&w->q:&w->p;
        if(!qp_gcd(g,a,b)) return false;
        if(g->d && (!qp_div(a,a,g) || !qp_div(b,b,g))) return false;
    }
    return qf_op(f,DIV,f,w);
}

static E pull(E a,E x,const E *h,const E *e,int n,int inverse,int m) {
    int count=0;
    QFrac *f=scratch_try(7*sizeof *f);
    if(!f || !qf_read(a,x,f) || qp_zero(&f->p)) return 0;
    QFrac *z=f+1,*k=f+2,*l=f+3,*b=f+4,*r=f+5,*w=f+6;
    unit(z); unit(k); unit(l); qp_set(&l->p,zero());
    const QPoly *signs[5];
    E t=one();
    for(int i=0;i<n;i++) {
        int d=den(e[i]),p=num(e[i]),j=p/d,u=p%d;
        if(u<0) { u+=d; j--; }
        if(i==inverse) { u-=d; j++; }
        if(j < -ROOT_DEG || j>ROOT_DEG || !qf_read(h[i],x,b) || qp_zero(&b->p)) return 0;
        while(j) {
            if(!qf_op(k,j>0?DIV:MUL,k,b)) return 0;
            j+=j>0?-1:1;
        }
        if(!u) continue;
        /* No pole in the real parameter t. In particular an atan
           or a logarithm may not silently cross infinity at a cut. */
        int roots;
        if(b->q.d && (!qp_deriv(&r->p,&b->q) ||
           !qp_variation(&b->q,&r->p,&roots) || roots)) return 0;
        if(u<0 && b->p.d && (!qp_deriv(&r->p,&b->p) ||
           !qp_variation(&b->p,&r->p,&roots) || roots)) return 0;
        if(!(d%2)) {
            if(count==5) return 0;
            QPoly *test=scratch_try(sizeof *test);
            if(!test || !qp_mul(test,&b->p,&b->q)) return 0;
            signs[count++]=test;
        }
        int kabs=u<0?-u:u;
        for(int j=0;j<(m/d)*kabs;j++) if(!qf_op(z,u<0?DIV:MUL,z,b)) return 0;
        E v=rat(u,d);
        if(!qf_deriv(r,b) || !qf_op(r,DIV,r,b) ||
           !qp_scale(&r->p,v) || !qf_op(l,ADD,l,r)) return 0;
        /* Keep the original base. Distributing an even radical
           through a quotient could change its real domain. */
        E root=d==2?unary(SQRT,h[i]):node(POW,h[i],rat(kabs,d));
        if(u<0) root=node(DIV,one(),root);
        t=isint(t,1)?root:node(MUL,t,root);
    }
    if((count && qp_common_interval(signs,count)!=1) ||
       !qf_op(w,MUL,k,l) || !ratio(f,w,&r->p)) return 0;
    int size=z->p.d>z->q.d?z->p.d:z->q.d;
    int degree=f->p.d>f->q.d?f->p.d:f->q.d;
    if(!size || !degree || degree%size) return 0;
    int d=degree/size;
    if(!recover(&f->p,z,d) || !recover(&f->q,z,d)) return 0;
    QPoly *work=scratch_try(5*sizeof *work);
    return work?integrate(f,t,qf_expr(z,x),m,work):0;
}

/* Keep the binomial alpha*P+beta*Q intact in the simple-pole case.
   With t^m=P/Q and L=t'/t, f=t R/(alpha P+beta Q) is a pullback of
   C/(alpha z^m+beta) dz exactly when R/Q=C L. Work only with L and
   the uncancelled factors; expanding P can exceed the dense bound
   even when the reduced differential has just one pole in t^m. */
extern E risch_cancel_factor_product(E,E);
static E binomial(E d,E p,E q,E *a,E *b) {
    tick();
    int k=op(d);
    if(k==MUL) {
        E y=binomial(left(d),p,q,a,b);
        return y?y:binomial(right(d),p,q,a,b);
    }
    if(k==ADD || k==SUB) for(int i=0;i<2;i++) {
        E u=risch_cancel_factor_product(i?right(d):left(d),p);
        if(op(u)!=NUM || !num(u)) continue;
        E v=risch_cancel_factor_product(i?left(d):right(d),q);
        if(op(v)!=NUM || !num(v)) continue;
        *a=i && k==SUB?neg(u):u;
        *b=!i && k==SUB?neg(v):v;
        return d;
    }
    return 0;
}
static E factored(E a,E x,const E *h,const E *e,int n,unsigned inverse,int m) {
    E p=one(),q=one(),t=one(),l=zero(),u=left(a),v=right(a);
    const QPoly *signs[5];
    int count=0;
    QFrac *r=scratch_try(sizeof *r);
    if(!r) return 0;
    for(int i=0;i<n;i++) {
        int d=den(e[i]),b=num(e[i]),k=b%d;
        if(k<0) k+=d;
        if(!k) continue;
        if(inverse&(1u<<i)) k-=d;
        E f=h[i];
        if(!qf_read(f,x,r) || !r->p.d || r->q.d) return 0;
        if(k<0) {
            /* Never introduce a new cut. Every zero in the negative
               coordinate is already excluded in the input itself. */
            int j=0;
            while(j<n && (h[j]!=f || num(e[j])>=0)) j++;
            if(j==n && !qf_remove68(v,f)) return 0;
        }
        if(!(d%2)) {
            QPoly *w=scratch_try(sizeof *w);
            if(count==5 || !w) return 0;
            *w=r->p;
            signs[count++]=w;
        }
        int j=k<0?-k:k;
        E *side=k<0?&q:&p;
        *side=mul(*side,power(f,integer(j*(m/d))));
        E z=d==2?unary(SQRT,f):node(POW,f,rat(j,d));
        t=k<0?node(DIV,t,z):isint(t,1)?z:node(MUL,t,z);
        l=add(l,mul(rat(k,d),divide(diff(f,x),f)));
    }
    E alpha,beta,d=binomial(v,p,q,&alpha,&beta);
    if(!d || isint(l,0) || !(v=qf_remove68(v,d))) return 0;
    if(count && qp_common_interval(signs,count)!=1) return 0;
    for(int i=0;i<n;i++) {
        int d=den(e[i]),b=num(e[i]),k=b/d-(b%d<0);
        if(d>1 && (inverse&(1u<<i))) k++;
        if(!k) continue;
        if(k< -65535 || k>65535) return 0;
        E *side=k<0?&v:&u;
        *side=mul(*side,power(h[i],integer(k<0?-k:k)));
    }
    /* Only the residual R/(Q L) has to fit into Q(x). */
    E y=risch_cancel_factor_product(u,q);
    if(y) u=y;
    else v=mul(v,q);
    if(!qf_read(node(DIV,u,node(MUL,v,l)),x,r) || r->p.d || r->q.d || qp_zero(&r->p))
        return 0;
    E c=divide(beta,alpha),coef=divide(r->p.c[0],alpha);
    if(op(c)!=NUM || op(coef)!=NUM) return 0;
    E top=cons(coef,0);
    /* For small degrees keep dense sums when their real poles
       require the general numerical evaluator. */
    if(m<=ROOT_DEG && (m<10 || m%2 || num(c)<0)) {
        r->q.d=1;
        r->q.c[0]=c;
        r->q.c[1]=one();
        return root_log_sum(top,compose(&r->q,m),t);
    }
    E row=list((E[]){integer(m),one(),zero(),c},4);
    return cas_sparse_trace(top,cons(row,cons(cons(zero(),0),0)),t);
}

E risch_curve_pull(E a,E x,const E *h,const E *e,int n,bool early) {
    int m=1;
    for(int i=0;i<n;i++) {
        if(op(e[i])!=NUM) return 0;
        int d=den(e[i]),j=m;
        while(j) { int r=d%j; d=j; j=r; }
        if(den(e[i])/d>UINT16_MAX/m) return 0;
        m*=den(e[i])/d;
    }
    if(m<=1) return 0;
    /* Moving an integer power of one base into K changes Q(t^m).
       Try one reciprocal factor at a time, after the original chart.
       Exclude any new real pole, including poles of even order. */
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    for(int i=-1;i<(early && m==2?0:n);i++) {
        if(i>=0 && (n<2 || den(e[i])==1)) continue;
        E y=pull(a,x,h,e,n,i,m);
        scratch_release(mem);
        if(y) return y;
        rewind_pool(saved);
    }
    /* Defer until the later reduction unless the dense chart
       risks exhausting the workspace. Estimate with m times the
       seven temporaries in pull. Try both orientations and
       each one-factor reciprocal. NF in the extractor is 12. */
    if(op(a)!=DIV || n<2 || (early && scratch_available()>=7*m*sizeof(QFrac))) return 0;
    for(int i=-1;i<=n;i++) {
        if(i>=0 && i<n && den(e[i])==1) continue;
        unsigned inverse=i<0?0:i==n?~0u:1u<<i;
        E y=factored(a,x,h,e,n,inverse,m);
        scratch_release(mem);
        if(y) return y;
        rewind_pool(saved);
    }
    return 0;
}
