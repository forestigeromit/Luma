/* Real primitive of a proper square-free rational function P/Q.
   Each real root r contributes P(r)/Q'(r) log|x-r|. For a conjugate
   pair take twice the real part of one continuous logarithm. */
#include "qfield.h"

E root_log_sum(E p,E q,E x) {
    return node(ROOTSUM,x,node(PAIR,p,q));
}
#ifdef CAS_GIII
void cas_check_specialization(E q) {
    if(op(q)!=LIST) return;
    int n=length(q)-1;
    if(n<1 || isint(nth(q,n),0)) fail("Degenerate roots");
    if(n>1 && isint(left(q),0) && isint(left(right(q)),0)) fail("Check root multiplicity");
    for(E u=q;u;u=right(u)) if(op(left(u))!=NUM) return;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E *b=scratch((n+1)*sizeof *b);
    int i=0;
    for(E u=q;u;u=right(u)) b[i++]=left(u);
    if(!cas_squarefree(b,n)) fail("Check root multiplicity");
    cas_rewind(mem,saved);
}
/* A real logarithm on each component. Conjugate roots give opposite
   arguments, so the real part is continuous even to the left of the
   pair. Use a second partial-fraction identity to guard against bad
   cancellation or a nearly multiple root at the evaluation point. */
static CasRoot horner(const double *a,int n,CasRoot z,int derivative) {
    CasRoot r={0,0};
    for(int i=n;i>=derivative;i--) {
        if(!(i&7)) tick();
        r=(CasRoot){r.x*z.x-r.y*z.y+(derivative?i:1)*a[i],
                    r.x*z.y+r.y*z.x};
    }
    return r;
}
static double evaluate_sum(E p,E q,double t,E x,double v) {
    int n=length(q)-1,m=length(p)-1;
    if(m<0 || n<=m) return NAN;
    CasRoot *roots=scratch(n*sizeof *roots);
    E *coef=scratch((n+1)*sizeof *coef);
    double *a=scratch((m+n+2)*sizeof *a),*b=a+m+1;
    for(int i=0;i<=m;i++,p=right(p)) {
        a[i]=numeric(left(p),x,v);
        if(!isfinite(a[i])) return NAN;
    }
    for(int i=0;i<=n;i++,q=right(q)) {
        b[i]=numeric(left(q),x,v);
        if(!isfinite(b[i])) return NAN;
        coef[i]=real(b[i]);
    }
    CasRoot point={t,0};
    double d=horner(b,n,point,0).x;
    if(!d || !b[n] || !isfinite(d) || (!b[0] && !b[1])) return NAN;
    double target=horner(a,m,point,0).x/d;
    if(!isfinite(target)) return NAN;
    cas_polynomial_zeros(coef,n,roots);
    double total=0,carry=0,check=0,weight=0;
    for(int i=0;i<n;i++) {
        CasRoot z=roots[i],u=horner(a,m,z,0),w=horner(b,n,z,1);
        double den=w.x*w.x+w.y*w.y,dx=t-z.x,dd=dx*dx+z.y*z.y;
        if(!den || !dd || !isfinite(den) || !isfinite(dd)) return NAN;
        double re=(u.x*w.x+u.y*w.y)/den,im=(u.y*w.x-u.x*w.y)/den;
        double term=re*0.5*log(dd);
        if(z.y) term-=im*atan2(-z.y,dx);
        weight+=fabs(term);
        double inc=term-carry,next=total+inc;
        carry=(next-total)-inc;
        total=next;
        check+=(re*dx-im*z.y)/dd;
    }
    if(!isfinite(check) || fabs(check-target)>2e-8*(1+fabs(target)) ||
       weight>1e7*(1+fabs(total))) return NAN;
    return total;
}
/* Keep the complex root solver out of every recursive numeric() frame. */
__attribute__((noinline)) double cas_root_sum_value(E f,E x,double v) {
    double t=numeric(left(f),x,v);
    if(!isfinite(t)) return NAN;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E pq=right(f),q=right(pq);
    if(op(q)==PAIR) q=left(q);
    if(op(left(q))==LIST) return cas_sparse_value(left(pq),q,t);
    double r=evaluate_sum(left(pq),q,t,x,v);
    rewind_pool(saved);
    scratch_release(mem);
    return r;
}
#endif
E cas_list_poly(E p,E a) {
    E v=integer(0),tail=v;
    /* Long coefficient lists must not produce a linear-depth sum. */
    int chunk=length(p)>128?16:0;
    for(int i=0;p;i++,p=right(p)) {
        E c=left(p);
        if(!isint(c,0)) v=add(i?mul(c,cas_pow_int(a,i)):c,v);
        if(chunk && (i+1)%chunk==0) {
            tail=add(v,tail);
            v=integer(0);
        }
    }
    return add(v,tail);
}
#ifdef CAS_GIII
/* If the residue denominator overflows the coefficient field, reduce
   d(P/Q)/dx by Hermite instead. The proper rational part vanishes at
   infinity and the logarithms use monic factors, fixing the constant. */
static E differentiate_sum(E p,E q,E t,E x) {
    E y=cas_parameter_diff(p,q,t,x);
    if(y) return y;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E u=var('@'),a=cas_list_poly(p,u),b=cas_list_poly(q,u);
    E h=diff(divide(a,b),x);
    y=cas_constant_integral(h,u);
    if(!y) return fail("RootSum derivative");
    E dt=diff(t,x);
    if(!isint(dt,0)) y=cas_add_mul(y,dt,divide(a,b));
    y=subst(y,u,t);
    scratch_release(mem);
    return retain_expr(saved,y);
}
/* For Z^2=k+sqrt(R), evaluate a matching even quartic as
   c*R+(a-c*k^2). At a pole the original three rounded terms
   can cancel completely. Preserve any common rational parameter
   of R, including a high power of a translated variable. */
static __attribute__((noinline)) E reduced_quartic(E q,E z) {
    if(op(z)!=SQRT || op(left(z))!=ADD || length(q)!=5 ||
       !isint(nth(q,1),0) || !isint(nth(q,3),0)) return 0;
    E a=left(q),b=nth(q,2),c=nth(q,4);
    E k=left(left(z)),s=right(left(z));
    if(op(k)==SQRT) { E u=k; k=s; s=u; }
    if(op(a)!=NUM || op(b)!=NUM || op(c)!=NUM || op(k)!=NUM || op(s)!=SQRT ||
       !isint(cas_add_mul(b,integer(2),mul(c,k)),0)) return 0;
    E r=left(s),t=op(r)==DIV?left(r):r;
    if(op(t)==ADD || op(t)==SUB) t=op(left(t))==NUM?right(t):left(t);
    if(op(t)==NUM) return 0;
    E h=cas_sub_mul(a,c,mul(k,k));
    QFrac v;
    if(op(h)!=NUM || !qf_read(r,t,&v) || !qp_scale(&v.p,c) ||
       !qp_addmul(&v.p,&v.q,0,h) || qp_zero(&v.p)) return 0;
    return qf_expr(&v,t);
}
#endif
E root_log_diff(E f,E x) {
    E a=left(f),pq=right(f);
    E q=right(pq);
    if(op(q)==PAIR) {
        E aux=right(q);
        E u=mul(diff(a,x),cas_list_poly(left(pq),a));
        E v=mul(diff(left(aux),x),cas_list_poly(right(aux),a));
        return divide(add(u,v),cas_list_poly(left(q),a));
    }
#ifdef CAS_GIII
    if(op(left(q))==LIST) return cas_sparse_derivative(left(pq),q,a,x);
    if(depends(q,x) || depends(left(pq),x)) return differentiate_sum(left(pq),q,a,x);
    if(op(a)==SQRT) {
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        E d=reduced_quartic(q,a);
        scratch_release(mem);
        if(d) return mul(diff(a,x),divide(cas_list_poly(left(pq),a),d));
        rewind_pool(saved);
    }
#endif
    return mul(diff(a,x),divide(cas_list_poly(left(pq),a),cas_list_poly(q,a)));
}
E parse_root_sum(E p,E q,E x) {
    int n=length(q)-1,m=length(p)-1;
#ifdef CAS_GIII
    if(op(left(q))==LIST) {
        E y=cas_sparse_trace(p,q,x);
        return y?y:fail("Check sparse roots");
    }
    if(op(x)!=LIST) {
        E param=cas_parameter_sum(p,q,x);
        if(param) return param;
    }
    if(n>ROOT_DEG && m>=0 && m<n && op(x)!=LIST) {
        CasCheckpoint check_base=cas_checkpoint();
        int base=check_base.pool,mem=check_base.mem;
        E *poly=scratch((n+1)*sizeof(E));
        int j=0;
        for(E t=q;t;t=right(t)) {
            if(op(left(t))!=NUM && op(left(t))!=WIDE) return fail("Need rational Q");
            poly[j++]=left(t);
        }
        for(E t=p;t;t=right(t)) if(op(left(t))!=NUM && op(left(t))!=WIDE) return fail("Need rational P");
        if(isint(poly[n],0) || !cas_squarefree(poly,n)) return fail("Need squarefree Q");
        cas_rewind(mem,base);
        return root_log_sum(p,q,x);
    }
#endif
    if(n<=0 || n>ROOT_DEG || m<0 || m>=n || op(x)==LIST)
        return fail("RootSum degrees");
    for(E t=q;t;t=right(t)) if(op(left(t))!=NUM) return parse_parametric(p,q,x);
    for(E t=p;t;t=right(t)) if(op(left(t))!=NUM
#ifdef CAS_GIII
        && op(left(t))!=WIDE
#endif
    ) return fail("Need rational P");
    /* Test gcd(Q,Q')=1 before allowing a hand-written root sum. */
    E a[ROOT_DEG+1],b[ROOT_DEG+1];
    int saved=mark();
    for(int i=0;i<=n;i++) {
        a[i]=nth(q,i);
        if(op(a[i])!=NUM) return fail("Need rational Q");
    }
    if(isint(a[n],0)) return fail("RootSum degrees");
    if(squarefree_mod(a,n)) return root_log_sum(p,q,x);
    for(int i=1;i<=n;i++) {
        b[i-1]=cas_scale(i,a[i]);
        if(op(b[i-1])!=NUM) return fail("Coefficient range");
    }
    int d=n-1;
    while(d>0) {
        for(int j=n-d;j>=0;j--) {
            E s=divide(a[j+d],b[d]);
            if(op(s)!=NUM) return fail("Coefficient range");
            for(int i=0;i<d;i++) {
                a[i+j]=cas_sub_mul(a[i+j],s,b[i]);
                if(op(a[i+j])!=NUM) return fail("Coefficient range");
            }
        }
        for(int i=0;i<=d;i++) { E t=a[i]; a[i]=b[i]; b[i]=t; }
        n=d;
        do d--; while(d>=0 && isint(b[d],0));
        if(d<0) return fail("Need squarefree Q");
    }
    rewind_pool(saved);
    return root_log_sum(p,q,x);
}
