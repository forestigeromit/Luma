/* Exact field for the Laurent recurrence. For a geometrically integral
   radical tower K/Q(x) every nonconstant element has a pole on its
   smooth projective model. Hence dlog(R) cannot equal dP for P in K
   nonconstant, even after extending the constants. The same degree
   obstructions as over Q(x) apply to Laurent polynomials over K. */
#include "radfield.h"

typedef struct { E args[5]; int count; } Restrictions;
static __attribute__((noinline)) bool logarithm(E a,E x,Restrictions *r) {
    bool absolute=op(a)==ABS;
    QFrac q;
    if(!qf_read(absolute?left(a):a,x,&q) || qp_zero(&q.p)) return false;
    if(absolute) return true;
    for(int i=0;i<r->count;i++) if(a==r->args[i]) return true;
    if(r->count==5) return false;
    r->args[r->count++]=a;
    return true;
}
/* A global sign cell for rational logarithms need not intersect a
   requested branch. If exact sign elimination failed to exclude it,
   require an actual common rational witness before claiming a negative
   result. Failure to find a witness is inconclusive, not emptiness. */
static bool branch_logs(E f,E x,Restrictions *r) {
    int k=op(f);
    if(k<ADD || k>ABS) return true;
    tick();
    if(k==LOG) {
        /* Non-rational atoms have separate branch proofs. Still visit
           any rational logarithms occurring in their arguments. */
        int saved=mark(),n=r->count;
        bool ok=logarithm(left(f),x,r);
        rewind_pool(saved);
        if(ok) return true;
        if(n==5) return false;
    }
    return branch_logs(left(f),x,r) && (!right(f) || branch_logs(right(f),x,r));
}
bool risch_log_witness(E f,E x,E lo,E hi) {
    Restrictions r={0};
    if(!branch_logs(f,x,&r)) return false;
    if(!r.count) return true;
    Tower c={.x=x};
    if(rad_open(&c,r.args,r.count,lo,hi)) return true;
    /* The sampled grid can miss narrow cells. Include rational endpoints
       and try an exact simultaneous polynomial sign query as well. */
    if((lo && op(lo)!=NUM) || (hi && op(hi)!=NUM)) return false;
    int n=r.count+!!lo+!!hi;
    if(n>5) return false;
    QPoly *p=scratch_try(n*sizeof *p);
    if(!p) return false;
    const QPoly *rows[5];
    for(int i=0;i<n;i++) rows[i]=p+i;
    for(int i=0;i<r.count;i++) {
        QFrac q;
        if(!qf_read(r.args[i],x,&q) || !qp_mul(p+i,&q.p,&q.q)) return false;
    }
    if(lo) p[r.count]=(QPoly){1,{neg(lo),integer(1)}};
    if(hi) p[n-1]=(QPoly){1,{hi,integer(-1)}};
    return qp_common_interval(rows,n)==1;
}
static bool collect(Tower *c,E f,Restrictions *check) {
    tick();
    int k=op(f);
    if(f==c->x || k==NUM) return true;
    E a=left(f),b=right(f);
    if(k==LOG) return !check || logarithm(a,c->x,check);
    if(k==EXP || k==SIN || k==COS || k==COSH || k==SINH || k==NEG)
        return collect(c,a,check);
    if(k==ADD || k==SUB || k==MUL || k==DIV) {
        if(!collect(c,a,check) || !collect(c,b,check)) return false;
        if(k!=DIV || !check || op(b)==EXP) return true;
        E d=rad_laurent_scalar(c,b);
        return d && !isint(d,0);
    }
    if(k==POW && cas_exact_den(b)==1 && (num(b)>0 || op(a)==EXP))
        return collect(c,a,check);
    /* Read algebraic leaves even when a later expansion cancels
       them. In particular a vanishing denominator is not a zero. */
    return check?rad_laurent_scalar(c,f)!=0:rad_discover(c,f);
}
Tower *rad_laurent_input(E f,E x,E lo,E hi) {
    Tower *c=scratch_try(sizeof *c);
    if(!c) return NULL;
    c->x=x;
    if(!collect(c,f,NULL) || !c->depth || !rad_build(c) || !rad_integral(c))
        return NULL;
    int saved=mark();
    Restrictions r={0};
    bool ok=collect(c,f,&r) && rad_open(c,r.args,r.count,lo,hi);
    rewind_pool(saved);
    return ok?c:NULL;
}
E rad_laurent_scalar(const Tower *c,E f) {
    if(op(f)==NUM || f==c->x) return f;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    QPoly *p=rad_vector(c->n+1);
    E a=p && rad_read(c,f,false,p,p+c->n)?rad_expression(c,p,p+c->n):0;
    scratch_release(mem);
    return retain_expr(saved,a);
}
/* Write P = sum r_j(x) B_j with B_0=1 and B_j the mixed-radix
   basis, not values of radical functions. Use the Q-linear map
       P -> r_0'(t) + sum_{j>0} (t+2)^j r_j(t)
   to order exponent keys modulo constants. All r_j are rational,
   so there is no root extraction, approximation or branch choice.
   Negate the nonconstant basis part at t=0 to separate base-field
   and radical shifts with opposite homogeneous bounds.
   A pole or undesired tie makes this specialization inconclusive. */
static E at(const QPoly *p,E t) {
    E v=p->c[p->d];
    for(int i=p->d-1;i>=0;i--) {
        v=add(mul(v,t),p->c[i]);
        if(op(v)!=NUM) return 0;
    }
    return v;
}
static E value(const Tower *c,E f,E t) {
    int n=c->n;
    QPoly *p=rad_vector(n+2);
    if(!p || !rad_read(c,f,false,p,p+n)) return 0;
    QPoly *q=p+n,*d=q+1;
    E den=at(q,t);
    if(!den || isint(den,0) || !qp_deriv(d,p)) return 0;
    E a=at(d,t),b=at(p,t);
    if(!a || !b || !qp_deriv(d,q)) return 0;
    E h=at(d,t);
    if(!h) return 0;
    E r=sub(a,divide(mul(h,b),den));
    E u=add(t,integer(2)),v=integer(0);
    for(int i=n-1;i>0;i--) {
        E s=at(p+i,t);
        if(!s) return 0;
        v=mul(add(v,s),u);
        if(op(v)!=NUM) return 0;
    }
    return divide(isint(t,0)?sub(r,v):add(r,v),den);
}
E rad_laurent_degree(const Tower *c,E f,E t) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E y=value(c,f,t);
    scratch_release(mem);
    return retain_expr(saved,y && op(y)==NUM?y:0);
}
/* If two algebraic coefficients differ only by a rational factor,
   compute it from one nonzero coordinate. Check every coordinate
   before dividing. This avoids taking the norm of a common factor
   whose degree would exceed the polynomial workspace. */
static E quotient(const Tower *c,E a,E b) {
    int n=c->n;
    QPoly *p=rad_vector(2*n+4);
    if(!p) return 0;
    QPoly *q=p+n,*d=q+n,*e=d+1,*u=e+1,*v=u+1;
    if(!rad_read(c,a,false,p,d) || !rad_read(c,b,false,q,e)) return 0;
    int i=0;
    while(i<n && qp_zero(q+i)) i++;
    if(i==n) return 0;
    for(int j=0;j<n;j++) if(j!=i) {
        if(!qp_mul(u,p+i,q+j) || !qp_mul(v,p+j,q+i) ||
           !qp_addmul(u,v,0,integer(-1)) || !qp_zero(u)) return 0;
    }
    E x=c->x;
    return divide(mul(qp_expr(p+i,x),qp_expr(e,x)),mul(qp_expr(q+i,x),qp_expr(d,x)));
}
E rad_laurent_ratio(const Tower *c,E a,E b) {
    if(isint(a,0)) return a;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E f=quotient(c,a,b);
    scratch_release(mem);
    if(f) {
        QFrac q;
        f=qf_read(f,c->x,&q)?qf_expr(&q,c->x):0;
    }
    return retain_expr(saved,f);
}

