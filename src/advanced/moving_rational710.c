/* Real rational functions on moving finite intervals.  A reduced
   denominator with no real root certifies regularity on every such
   interval. Keep arctangent differences on their continuous branch. */
#include "qfield.h"

static E difference(E y,E x,E l,E h) {
    return sub(subst(y,x,h),subst(y,x,l));
}

/* For a monic H, integrate H'/H^k directly. */
static E logarithmic(E a,E b,int k) {
    if(k==1) return unary(LOG,divide(b,a));
    return divide(sub(cas_pow_int(a,1-k),cas_pow_int(b,1-k)),integer(k-1));
}

static E integral(QFrac *f,E x,E l,E h) {
    QPoly d,g,r,p;
    int roots;
    if(!f->q.d || (f->q.d&1) || !qp_deriv(&d,&f->q) ||
       !qp_variation(&f->q,&d,&roots) || roots) return 0;
    if(!qp_divrem(&f->p,&f->q,&p)) return 0;
    E value=integer(0);
    for(int j=p.d;j>=0;j--) if(!isint(p.c[j],0)) {
        E delta=sub(cas_pow_int(h,j+1),cas_pow_int(l,j+1));
        value=add(value,mul(divide(p.c[j],integer(j+1)),delta));
    }
    if(!qp_gcd(&g,&f->q,&d) || !qp_div(&r,&f->q,&g) ||
       r.d<2 || f->q.d%r.d) return 0;
    int n=f->q.d/r.d;
    /* Check that all irreducible factors have the same multiplicity. */
    for(int j=1;j<n;j++) if(!qp_div(&g,&g,&r)) return 0;
    E q=qp_expr(&r,x),a=subst(q,x,l),b=subst(q,x,h);
    if(r.d!=2) {
        if(!qp_deriv(&d,&r) || f->p.d!=d.d) return 0;
        E c=divide(f->p.c[d.d],d.c[d.d]);
        if(op(c)!=NUM || !qp_addmul(&f->p,&d,0,neg(c)) || !qp_zero(&f->p)) return 0;
        return add(value,mul(c,logarithmic(a,b,n)));
    }
    /* Divide by H=y^2+D one power at a time. Carry the constant
       remainder down using the reduction formula for 1/H^k. */
    E half=divide(r.c[1],integer(2)),y=add(x,half);
    E D=sub(r.c[0],mul(half,half)),carry=integer(0);
    if(op(D)!=NUM || num(D)<=0) return 0;
    for(int k=n;k>0;k--) {
        if(!qp_divrem(&f->p,&r,&p)) return 0;
        E m=qp_at(&f->p,1),c=add(carry,sub(f->p.c[0],mul(half,m)));
        if(!isint(m,0))
            value=add(value,mul(divide(m,integer(2)),logarithmic(a,b,k)));
        if(k==1) {
            if(!isint(c,0)) {
                E s=unary(SQRT,D);
                E delta=difference(unary(ATAN,divide(y,s)),x,l,h);
                value=add(value,mul(divide(c,s),delta));
            }
        } else {
            E scale=divide(c,cas_scale(2*(k-1),D));
            if(!isint(scale,0)) {
                E term=divide(y,cas_pow_int(q,k-1));
                value=add(value,mul(scale,difference(term,x,l,h)));
            }
            carry=cas_scale(2*k-3,scale);
            f->p=p;
        }
    }
    return value;
}

/* Lower bound for sums of exact positive constants and real squares.
   0 denotes unknown, 1 nonnegative, 2 strictly positive. */
static int lower(E f) {
    int k=op(f);
    if(k==NUM) return num(f)>0?2:!num(f);
    if(k==POW && op(right(f))==NUM && den(right(f))==1 &&
       num(right(f))>0 && !(num(right(f))&1)) return 1;
    if(k!=ADD) return 0;
    int l=lower(left(f)),r=lower(right(f));
    return l && r?(l>r?l:r):0;
}

/* The derivative of a quadratic divided by that quadratic. For a
   moving vertex or scale, either the minimum is positive, the entire
   segment lies between the roots, or both ends must be on the same
   exterior branch. Equal endpoint signs alone are insufficient. */
static E when(E v,int k,E test,E yes,E no) {
    return piece(node(k,v,test),yes,no);
}
static E quadratic_log(E f,E x,E l,E h) {
    if(op(f)!=DIV || polynomial_order(right(f),x)!=2 ||
       polynomial_order(left(f),x)!=1 || contains_kind(f,PIECE) ||
       contains_kind(f,IMAG) || contains_kind(f,INF)) return 0;
    int m;
    E *q=cas_dense_poly(right(f),x,&m);
    if(m!=2 || op(q[2])!=NUM || !num(q[2])) return 0;
    E *p=cas_dense_poly(left(f),x,&m);
    if(m!=1 || op(p[1])!=NUM || !num(p[1])) return 0;
    E s=divide(q[1],cas_scale(2,q[2]));
    if(!isint(sub(p[0],mul(p[1],s)),0)) return 0;
    E c=sub(divide(q[0],q[2]),mul(s,s)),z=integer(0);
    if(op(c)==NUM && num(c)>0) return 0;
    E u=add(l,s),v=add(h,s);
    E a=add(mul(u,u),c),b=add(mul(v,v),c),bad=node(DIVERGES,0,0);
    /* Only the pole branch needs a zero-width exception. Preserve the
       analytic derivative when both limits meet at a regular point. */
    if(!cas_strict_sign(a) && !cas_strict_sign(b)) bad=when(l,EQ,h,z,bad);
    E y=bad;
    if(!isint(a,0) && !isint(b,0)) {
        E scale=divide(p[1],cas_scale(2,q[2]));
        E ratio=node(DIV,b,a);
        E answer=mul(scale,node(LOG,ratio,0));
        if(lower(c)==2) return answer;
        if(isint(u,0) || isint(v,0)) {
            E other=isint(u,0)?b:a;
            if(op(c)==POW && isint(right(c),2))
                y=when(left(c),EQ,z,bad,answer);
            else y=when(c,GT,z,answer,when(other,LT,z,answer,bad));
        } else {
            E inside=when(a,LT,z,when(b,LT,z,answer,bad),bad);
            E outside=when(b,GT,z,when(mul(u,v),GT,z,answer,bad),bad);
            y=when(c,GT,z,answer,when(a,GT,z,outside,inside));
        }
    }
    return y;
}

E cas_moving_rational710(E f,E x,E l,E h) {
    if((!contains_kind(f,DIV) && !contains_kind(f,POW)) ||
        contains_kind(l,INF) || contains_kind(h,INF)) return 0;
    CasCheckpoint cp=cas_checkpoint();
    QFrac v;
    E y=!cas_sum_parameters(f,x) && qf_read(f,x,&v)?integral(&v,x,l,h):0;
    if(!y) {
        cas_rewind(cp.mem,cp.pool);
        y=quadratic_log(f,x,l,h);
    }
    scratch_release(cp.mem);
    if(y) return retain_expr(cp.pool,y);
    rewind_pool(cp.pool);
    return 0;
}
