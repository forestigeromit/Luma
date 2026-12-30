/* Rational primitives on a ray. A reduced rational integrand of
   relative degree >=2 is absolutely integrable at infinity. After the
   pole test, all log|x| coefficients in its primitive therefore sum to
   zero. Compute only the constant at each end; never subtract two
   infinite values or cancel a divergent negative tail against a positive. */
#include "qfield.h"
#include <float.h>
extern E cas_interval(E,E,E,E);
static E z(void) { return integer(0); }
static E o(void) { return integer(1); }

static E leading(E v,E x) {
    int n=polynomial_order(v,x);
    if(n<0 || n>2) return 0;
    if(n) v=diff(v,x);
    if(n==2) v=divide(diff(v,x),integer(2));
    return !depends(v,x) && cas_strict_sign(v)?v:0;
}
static E boundary(E f,E x,int side) {
    tick();
    if(!depends(f,x)) return f;
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==ADD || k==SUB) {
        E l=boundary(a,x,side),r=boundary(b,x,side);
        return l && r?binary(k,l,r):0;
    }
    if(k==NEG) {
        E v=boundary(a,x,side);
        return v?neg(v):0;
    }
    if(k==LOG) {
        if(op(a)==ABS) a=left(a);
        E n=op(a)==DIV?leading(left(a),x):leading(a,x);
        E d=op(a)==DIV?leading(right(a),x):o();
        return n && d?cas_log_abs(divide(n,d)):0;
    }
    if(k==ATAN && polynomial_order(a,x)==1) {
        int s=cas_strict_sign(diff(a,x));
        if(s) return mul(rat(side*s,2),cas_pi());
    }
    if(k==MUL && !depends(a,x)) {
        E v=boundary(b,x,side);
        return v?mul(a,v):0;
    }
    if((k==MUL || k==DIV) && !depends(b,x)) {
        E v=boundary(a,x,side);
        return v?binary(k,v,b):0;
    }
    QFrac q;
    if(qf_read(f,x,&q) && q.p.d<=q.q.d)
        return q.p.d<q.q.d?z():q.p.c[q.p.d];
    return 0;
}
static E canonical(E v) {
    if(!v || !contains_kind(v,PI)) return v;
    E a=cas_pi_turns(v);
    if(op(a)!=NUM) return v;
    return divide(cas_scale(num(a),cas_pi()),integer(den(a)));
}
E cas_rational_ray618(const QFrac *r,E x,E lo,E hi) {
    if(r->p.d+2>r->q.d || r->q.d>8) return 0;
    E f=qf_expr(r,x);
    E F=rational_int(f,x);
    if(!F || contains_kind(F,REAL)) return 0;
    E u=op(lo)==NEG && op(left(lo))==INF?boundary(F,x,-1):subst(F,x,lo);
    E v=op(hi)==INF?boundary(F,x,1):subst(F,x,hi);
    if(!u || !v) return 0;
    if(isint(u,0)) return canonical(v);
    if(isint(v,0) && op(u)==SUB && op(left(u))==LOG && op(right(u))==LOG)
        return unary(LOG,divide(left(right(u)),left(left(u))));
    return canonical(sub(v,u));
}

/* A small endpoint h in the rational coordinate can cause a second
   cancellation in F(h)-F(0), even after rationalizing h itself.
   On |t|<=16|h| bound the nonconstant part of each polynomial by
   1/4 of its leading term at zero. This proves the absence of poles.
   For P=t^k U, the normalized quotient U/Q is then bounded by 5/3
   on the disk. Cauchy's estimate gives an integrated remainder below
   2*16^(-15) times the first moment after 15 coefficients. */
static bool dominated(const QPoly *p,int k,double radius)
{
    double y=0;
    for(int j=p->d;j>k;j--) y=(y+fabs(scalar(p->c[j])))*radius;
    return y<=.25*fabs(scalar(p->c[k]));
}
static __attribute__((noinline)) E short_ray(const QFrac *v,E end)
{
    const QPoly *p=&v->p,*q=&v->q;
    int k=0;
    while(k<=p->d && isint(p->c[k],0)) k++;
    if(k>p->d || isint(q->c[0],0)) return 0;
    double h=numeric(end,0,0),r=16*fabs(h);
    if(!isfinite(h) || !dominated(p,k,r) || !dominated(q,0,r)) return 0;
    double coeff[15],q0=scalar(q->c[0]);
    for(int j=0;j<15;j++) {
        tick();
        double u=k+j<=p->d?scalar(p->c[k+j]):0;
        for(int i=1;i<=j && i<=q->d;i++) u-=scalar(q->c[i])*coeff[j-i];
        coeff[j]=u/q0;
    }
    double y=0;
    for(int j=14;j>=0;j--) y=h*y+coeff[j]/(k+j+1);
    for(int i=0;i<=k;i++) y*=h;
    return isfinite(y) && fabs(y)>=DBL_MIN?real(y):0;
}

/* Parameterize a single square root on a ray by a real, monotone
   coordinate. The transformed rational function is cancelled before
   checking either endpoint. This distinguishes a square-root edge
   from a true pole even in a product denominator. */
static E radical(E f,E x) {
    if((op(f)==SQRT || (op(f)==POW && cas_exact_den(right(f))==2 &&
        num(right(f))>=-15 && num(right(f))<=15)) && depends(f,x)) return f;
    if(op(f)<ADD || op(f)>NEG) return 0;
    E a=radical(left(f),x);
    return a || !right(f)?a:radical(right(f),x);
}
E cas_radical_ray618(E f,E x,E lo,E hi) {
    bool small=false,loss=false;
    int s=op(hi)==INF?1:-1;
    E edge=s==1?lo:hi;
    if(op(edge)!=NUM) return 0;
    E root=radical(f,x);
    if(!root) return 0;
    QFrac q;
    if(!qf_read(left(root),x,&q) || q.q.d || !q.p.d || q.p.d>2) return 0;
    E a=qp_at(&q.p,2),b=q.p.c[1],c=q.p.c[0];
    E t=var('|'),v=cas_pow_int(t,2),u,r,j,l,h;
    if(t==x || depends(f,t)) return 0;
    if(q.p.d==1) {
        E y=add(mul(b,edge),c);
        if(op(y)!=NUM || num(y)<0 || (num(b)>0)!=(s>0)) return 0;
        l=unary(SQRT,y); h=node(INF,0,0);
        u=divide(sub(v,c),b); r=t;
        j=divide(cas_scale(2,t),unary(ABS,b));
    } else {
        if(num(a)<0) return 0;
        E y=add(mul(add(mul(a,edge),b),edge),c);
        if((op(y)!=NUM && op(y)!=WIDE) || num64(y)<0) return 0;
        if(!isint(y,0)) {
            /* Q=(s*k*x+h)^2+D. The coordinate t=sqrt(Q)-(s*k*x+h)
               is monotone to zero. For D<0 it approaches from below.
               Keeping the signed Jacobian handles both cases. */
            E k=unary(SQRT,a);
            if(op(k)!=NUM) return 0;
            E shift=divide(b,cas_scale(2*s,k));
            E w=add(cas_scale(s,mul(k,edge)),shift);
            E D=sub(c,mul(shift,shift));
            if(op(w)!=NUM || op(D)!=NUM || isint(D,0) || (num(D)<0 && num(w)<0)) return 0;
            l=z(); h=sub(unary(SQRT,y),w);
            /* For large w the small difference may round to zero.
               Use the conjugate only on the cancellation side. */
            if(num(w)>0 && fabs(numeric(h,0,0))<1e-3*scalar(w)) {
                small=true;
                loss=fabs(numeric(h,0,0))<1e-6*scalar(w);
                h=divide(D,add(unary(SQRT,y),w));
            }
            E p=divide(D,t);
            u=divide(sub(sub(p,t),cas_scale(2,shift)),cas_scale(2*s,k));
            r=divide(add(p,t),integer(2));
            j=divide(r,mul(k,t));
            goto integrate;
        }
        E d=cas_scale(s,add(cas_scale(2,mul(a,edge)),b));
        if(cas_exact_num(d)<=0) return 0;
        /* x=edge+s*d*t^2/(1-a*t^2), sqrt(Q)=d*t/(1-a*t^2). */
        E m=sub(o(),mul(a,v));
        l=z(); h=divide(o(),unary(SQRT,a));
        u=add(edge,cas_scale(s,divide(mul(d,v),m)));
        r=divide(mul(d,t),m);
        j=divide(cas_scale(2,r),m);
    }
integrate:;
    E y=subst(f,root,op(root)==SQRT?r:power(r,integer(num(right(root)))));
    if(!qf_read(mul(subst(y,x,u),j),t,&q)) return 0;
    if(small) {
        E v=short_ray(&q,h);
        if(v || loss) return v;
    }
    return canonical(cas_interval(qf_expr(&q,x),x,l,h));
}

/* Pull back an entire logarithmic differential, not individual
   summands. Each successful pass removes one layer of log. */
E cas_log_ray618(E f,E x,E lo,E hi) {
    E u=unary(LOG,x),t=var('|'),c=0;
    if(t==x || !depends(f,u) || depends(f,t) || numeric(lo,0,0)<0 ||
       numeric(hi,0,0)<=0 || cas_sum_parameters(f,x)) return 0;
    E g=cas_pull_factor(f,x,u,t,&c,NULL);
    if(!g || !depends(g,t) || depends(g,x) || !cas_exact_num(c)) return 0;
    E l=isint(lo,0)?neg(node(INF,0,0)):unary(LOG,lo);
    E h=op(hi)==INF?hi:unary(LOG,hi);
    if(l==h) return 0;
    return canonical(mul(c,cas_interval(subst(g,t,x),x,l,h)));
}
