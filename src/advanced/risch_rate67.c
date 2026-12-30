/* Constant-rate Risch equation over a real quadratic constant field.
   On g>0, t=log(k*g), g affine, g^a R(t) dx is a constant times
   exp((a+1)t) R(t) dt. Also accept exp(a*x+b) R(x) directly.
   For nonzero rate L, elementary integrability is equivalent to
       Y' + L Y = R,      Y in Q(sqrt(D))(t).
   Indeed the coefficient of exp(L*t) in Liouville's equation is
   rational after taking the normalized trace. Descend the constants by
   uniqueness (a nonzero exp(-L*t) is not rational in t). */
#include "qfield.h"

typedef struct {
    QFrac u,v;
    QPoly h,dh,r[2],z[2];
} Work;

static E find(E f,int kind) {
    tick();
    if(op(f)==kind) return f;
    if(op(f)<ADD || op(f)>NEG) return 0;
    E a=find(left(f),kind);
    return a || !right(f)?a:find(right(f),kind);
}

static bool square(int n) {
    int r=(int)sqrt(n);
    return r*r==n;
}

/* Write R=(P+sqrt(D)Q)/H using a common denominator, without requiring
   square-free factorization. A pole of Y produces a pole one order
   higher in R. Thus Z=H*Y is polynomial. The leading term of
      H Z' + (L H-H') Z = H(P+sqrt(D)Q)
   determines a unique leading term of Z at every step. */
static E solve(Work *w,E t,E root,E D,E a,E b,bool *proved) {
    QPoly *h=&w->h,*dh=&w->dh;
    QPoly *g=w->z,*m=g+1;
    if(!qp_gcd(g,&w->u.q,&w->v.q) || !qp_div(m,&w->v.q,g) ||
       !qp_mul(h,&w->u.q,m) || qp_zero(h) || !qp_deriv(dh,h) ||
       !qp_mul(&w->r[0],&w->u.p,m) || !qp_div(m,&w->u.q,g) ||
       !qp_mul(&w->r[1],&w->v.p,m)) return 0;
    E db=mul(D,b),norm=sub(mul(a,a),mul(b,db)),lc=h->c[h->d];
    if(op(db)!=NUM || op(norm)!=NUM || !num(norm)) return 0;
    for(int i=0;i<2;i++) {
        if(!qp_mul(&w->r[i],&w->r[i],h)) return 0;
        qp_set(&w->z[i],integer(0));
    }
    int n=w->r[0].d>w->r[1].d?w->r[0].d:w->r[1].d;
    for(int j=n;j>=h->d;j--) {
        tick();
        int k=j-h->d;
        E p=divide(qp_at(w->r,j),lc),q=divide(qp_at(w->r+1,j),lc);
        if(op(p)!=NUM || op(q)!=NUM) return 0;
        E c[2]={divide(sub(mul(a,p),mul(db,q)),norm),
                divide(sub(mul(a,q),mul(b,p)),norm)};
        for(int i=0;i<2;i++) {
            QPoly *r=w->r+i,*z=w->z+i;
            if(op(c[i])!=NUM || !qp_addmul(r,h,k,neg(i?q:p)) ||
               !qp_addmul(r,dh,k,c[i]) ||
               (k && !qp_addmul(r,h,k-1,cas_scale(-k,c[i])))) return 0;
            while(z->d<k) z->c[++z->d]=integer(0);
            z->c[k]=c[i];
        }
    }
    if(!qp_zero(w->r) || !qp_zero(w->r+1)) { *proved=true; return 0; }
    /* Cancel the extra poles introduced by the common denominator. */
    for(int i=0;i<2;i++) {
        QFrac *v=i?&w->v:&w->u;
        v->p=w->z[i]; v->q=*h;
        while(v->p.d && isint(v->p.c[v->p.d],0)) v->p.d--;
        if(!qf_reduce(v)) return 0;
    }
    return add(qf_expr(&w->u,t),mul(root,qf_expr(&w->v,t)));
}

static E project(E x,E factor,E r,bool *proved) {
    bool logs=op(factor)==POW;
    if(!logs && op(factor)!=EXP) return 0;
    E base=left(factor),slope=integer(1),t=x,L,scale=factor;
    if(logs) {
        if(depends(right(factor),x) || !depends(base,x)) return 0;
        t=find(r,LOG);
        if(!t) return 0;
        L=add(integer(1),right(factor));
    } else {
        if(!depends(base,x)) return 0;
        L=base;
    }
    E root=find(L,SQRT);
    if(!root) return 0;
    E D=left(root);
    if(cas_exact_num(D)<=0 || (square(num(D)) && square(den(D)))) return 0;
    Work *w=scratch_try(sizeof *w);
    int degree=logs?0:1;
    if(!w || !qf_pair67(L,x,root,D,&w->u,&w->v) ||
       w->u.p.d>degree || w->u.q.d || w->v.p.d!=degree || w->v.q.d) return 0;
    E a=divide(qp_at(&w->u.p,degree),w->u.q.c[0]);
    E b=divide(qp_at(&w->v.p,degree),w->v.q.c[0]);
    if(op(a)!=NUM || op(b)!=NUM || !num(b)) return 0;
    if(logs) {
        if(!qf_read(base,x,&w->u) || w->u.p.d!=1 || w->u.q.d ||
           !qf_read(left(t),x,&w->v) || w->v.p.d!=1 || w->v.q.d) return 0;
        slope=divide(w->u.p.c[1],w->u.q.c[0]);
        E ratio=divide(divide(w->v.p.c[1],w->v.q.c[0]),slope);
        if(op(slope)!=NUM || cas_exact_num(ratio)<=0 ||
           !isint(sub(divide(w->v.p.c[0],w->v.q.c[0]),
                      mul(ratio,divide(w->u.p.c[0],w->u.q.c[0]))),0)) return 0;
        L=cas_add_mul(a,b,root);
        scale=divide(power(base,L),slope);
    }
    E u=logs?var('7'):x;
    if(logs) {
        if(depends(r,u)) return 0;
        r=subst(r,t,u);
        if(depends(r,x)) return 0;
    }
    if(!qf_pair67(r,u,root,D,&w->u,&w->v)) return 0;
    E y=solve(w,t,root,D,a,b,proved);
    return y?mul(scale,y):0;
}

E risch_real_rate67(E f,E x,bool *proved) {
    if(op(f)!=MUL && op(f)!=DIV) return 0;
    E a=left(f),b=right(f);
    if(op(f)==DIV) {
        if(op(a)!=EXP && op(a)!=POW) return 0;
        return project(x,a,divide(integer(1),b),proved);
    }
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E y=project(x,a,b,proved);
    if(y || *proved) return y;
    cas_rewind(mem,saved);
    return project(x,b,a,proved);
}

