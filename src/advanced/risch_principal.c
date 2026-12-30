/* On each real open interval where the input is defined,
   atan(R(tan(u/2))) - c*u may be locally constant. Recover c by
   a rational identity, retaining the actual principal value in the
   result. Replacing atan(tan(u)) by u globally would lose the jumps. */
#include "qfield.h"

extern E risch_plain(E f,E x,bool *proved);
static E one(void) { return integer(1); }
static E z(void) { return integer(0); }

/* Only descend through field operations. In particular, no substitution
   through a branch condition, an absolute value or a transcendental. */
static E atom(E f,int kind) {
    tick();
    int k=op(f);
    if(k==kind) return f;
    if(k<ADD || k>NEG) return 0;
    E a=atom(left(f),kind);
    return a || !right(f)?a:atom(right(f),kind);
}

static bool opposite(E a,E b,E x) {
    if(a==neg(b) || (op(a)==SUB && op(b)==SUB &&
       left(a)==right(b) && right(a)==left(b))) return true;
    QFrac r;
    return qf_read(add(a,b),x,&r) && qp_zero(&r.p);
}

/* A nonconstant real phase ensures that no valid nonzero polynomial
   denominator in tan(u/2) vanishes identically. Also handle A+B*sqrt(d)
   for A,B rational functions and a positive nonsquare rational d. */
static bool real_phase(E u,E x,E t,bool variable) {
    QFrac q;
    if(qf_read(u,x,&q)) return !variable || q.p.d || q.q.d;
    E b=atom(u,SQRT);
    if(!b || cas_exact_num(left(b))<=0 ||
       unary(SQRT,left(b))!=b || polynomial_order(u,b)!=1) return false;
    int n;
    E *v=cas_dense_poly(subst(u,b,t),t,&n);
    bool nonconstant=false;
    for(int i=0;i<=n;i++) {
        if(!qf_read(v[i],x,&q)) return false;
        if(q.p.d || q.q.d) nonconstant=true;
    }
    return !variable || nonconstant;
}

typedef struct { E x,u,s,c; } Chart;
static E convert(Chart *w,E f) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==NUM) return f;
    if(k==SIN || k==COS || k==TAN) {
        if(!w->u) w->u=a;
        bool twice=a==mul(integer(2),w->u);
        bool minus=a!=w->u && !twice;
        if(minus && !opposite(a,w->u,w->x)) return 0;
        E s=w->s,c=w->c;
        if(twice) {
            c=sub(power(w->c,integer(2)),power(s,integer(2)));
            s=mul(integer(2),mul(s,w->c));
        }
        if(minus) s=neg(s);
        return k==SIN?s:k==COS?c:node(DIV,s,c);
    }
    if(k<ADD || k>NEG || (k==POW && (cas_exact_den(b)!=1))) return 0;
    a=convert(w,a);
    if(!a) return 0;
    if(k==NEG) return node(k,a,0);
    b=convert(w,b);
    return b?node(k,a,b):0;
}

/* t=tan(u/2), R=P/Q. Check the whole polynomial identity
      (1+t^2)(P'Q-PQ') = 2c(P^2+Q^2).
   This includes tangent, cotangent, half-angles and rotations. */
static __attribute__((noinline)) E principal(E f,E x,E t,E *offset) {
    E square=power(t,integer(2)),d=add(one(),square);
    Chart w={x,0,divide(mul(integer(2),t),d),divide(sub(one(),square),d)};
    E g=convert(&w,left(f));
    QFrac q;
    if(!g || !w.u || !real_phase(w.u,x,t,true) || !qf_read(g,t,&q)) return 0;
    QPoly a,b,c;
    if(!qp_deriv(&a,&q.p) || !qp_mul(&a,&a,&q.q) ||
       !qp_deriv(&b,&q.q) || !qp_mul(&b,&b,&q.p) ||
       !qp_addmul(&a,&b,0,integer(-1))) return 0;
    b=a;
    if(!qp_addmul(&a,&b,2,one()) || !qp_mul(&b,&q.p,&q.p) ||
       !qp_mul(&c,&q.q,&q.q) || !qp_addmul(&b,&c,0,one()) ||
       qp_zero(&b) || qp_zero(&a) || a.d!=b.d) return 0;
    E m=divide(a.c[a.d],b.c[b.d]);
    if(op(m)!=NUM || !qp_addmul(&a,&b,0,neg(m)) || !qp_zero(&a)) return 0;
    if(offset) *offset=isint(q.q.c[0],0)?mul(rat(1,2),cas_pi()):
        unary(ATAN,divide(q.p.c[0],q.q.c[0]));
    return mul(divide(m,integer(2)),w.u);
}

/* The ratio of two positive exponential sums is a single exponential
   if the summands differ by the same phase shift, in either order. */
static E logarithm(E l,E x,E t) {
    E g=left(l);
    if(op(g)==ABS) g=left(g);
    if(op(g)!=DIV) return 0;
    E a=left(g),b=right(g);
    if(op(a)==MUL && op(b)==MUL && op(left(a))==NUM && left(a)==left(b)) {
        a=right(a); b=right(b);
    }
    E u;
    if(op(a)==EXP && op(b)==EXP) {
        if(!real_phase(left(a),x,t,false) || !real_phase(left(b),x,t,false)) return 0;
        u=sub(left(a),left(b));
    } else {
        if(op(a)!=ADD || op(b)!=ADD || op(left(a))!=EXP || op(right(a))!=EXP ||
           op(left(b))!=EXP || op(right(b))!=EXP) return 0;
        E p=left(left(a)),q=left(right(a)),r=left(left(b)),s=left(right(b));
        if(!real_phase(p,x,t,false) || !real_phase(q,x,t,false) ||
           !real_phase(r,x,t,false) || !real_phase(s,x,t,false)) return 0;
        if((opposite(p,r,x) && opposite(q,s,x)) ||
           (opposite(p,s,x) && opposite(q,r,x))) u=add(p,q);
        else if(opposite(sub(p,r),sub(s,q),x)) u=sub(p,r);
        else if(opposite(sub(p,s),sub(r,q),x)) u=sub(p,s);
        else return 0;
    }
    return u;
}

static E rational(E f,E x) {
    QFrac q;
    if(!qf_read(f,x,&q)) return 0;
    if(qp_zero(&q.p)) return z();
    bool ignored=false;
    return risch_plain(qf_expr(&q,x),x,&ignored);
}

static __attribute__((noinline)) E affine_power(E a,E v,E e,E x) {
    QFrac r;
    if(!qf_read(v,x,&r) || r.q.d || r.p.d!=1) return 0;
    E d=add(e,one());
    E y=isint(d,0)?cas_log_abs(a):divide(power(a,d),d);
    return divide(y,r.p.c[1]);
}

/* Expand in the locally constant C=L-c*u. Integrating coefficients
   separately works even when an intermediate primitive contains logs.
   A quadratic constant can be treated by the same polynomial step. */
static E integrate(E f,E x,E t,bool reduced) {
    tick();
    E a=atom(f,ATAN),v=0;
    if(a) {
        v=principal(a,x,t,NULL);
        if(!v) return 0;
        /* With affine phase a pure power only needs one substitution,
           even if its degree is far larger than the chart's degree. */
        if(op(f)==POW && left(f)==a && cas_exact_den(right(f))==1) {
            E direct=affine_power(a,v,right(f),x);
            if(direct) return direct;
        }
        if(f==a) {
            E h=rational(mul(x,diff(v,x)),x);
            if(h) return sub(mul(a,x),h);
        }
    } else if((a=atom(f,LOG))) {
        E u=logarithm(a,x,t);
        return u?integrate(subst(f,a,u),x,t,true):0;
    } else if((a=atom(f,SQRT))) {
        if(cas_exact_num(left(a))<=0) return 0;
    } else return reduced?rational(f,x):0;
    int n=polynomial_order(f,a);
    if(n<1 || n>ROOT_DEG) return 0;
    E g=subst(f,a,v?add(t,v):t);
    E *coeff=cas_dense_poly(g,t,&n);
    E c=v?sub(a,v):a,y=z();
    for(int i=n;i>=0;i--) {
        CasCheckpoint check_base=cas_checkpoint();
        int base=check_base.pool,space=check_base.mem;
        E value=integrate(coeff[i],x,t,true);
        scratch_release(space);
        if(!value) return 0;
        value=retain_expr(base,value);
        y=add(mul(c,y),value);
    }
    return y;
}
E risch_principal(E f,E x) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E t=var('}');
    E y=x!=t && !depends(f,t)?integrate(f,x,t,false):0;
    scratch_release(mem);
    return retain_expr(saved,y);
}

/* For definite integrals the arbitrary branch constant cannot simply
   be evaluated at the two ends. Write L=atan(tan(v+offset)). If
   f=P(L)*Dv, subtract the mean on (-pi/2,pi/2). The primitive of
   the remainder has equal limits at both sides of every jump. */
static int turn(E u) {
    double k=numeric(u,0,0)/3.14159265358979323846;
    if(!isfinite(k) || fabs(k)>1000000) fail("Integral unresolved");
    return (int)floor(k+0.5);
}
static E periodic(E g,E t,E v,E x,E lo,E hi) {
    int n=polynomial_order(g,t);
    if(n<1 || n>ROOT_DEG) return 0;
    E *p=cas_dense_poly(g,t,&n);
    E dv=diff(v,x),pi=cas_pi();
    if(isint(dv,0)) return 0;
    E a=subst(v,x,lo),b=subst(v,x,hi);
    E l=sub(a,mul(integer(turn(a)),pi)),h=sub(b,mul(integer(turn(b)),pi));
    E mean=z(),res=z();
    for(int i=0;i<=n;i++) if(!isint(p[i],0)) {
        E c=divide(p[i],dv);
        if(depends(c,x)) {
            QFrac q;
            if(!qf_read(c,x,&q) || q.p.d || q.q.d) return 0;
            c=qf_expr(&q,x);
        }
        E d=integer(i+1);
        c=divide(c,d);
        if(!(i%2)) mean=cas_add_mul(mean,c,power(mul(rat(1,2),pi),integer(i)));
        res=cas_add_mul(res,c,sub(power(h,d),power(l,d)));
    }
    return add(res,mul(mean,mul(integer(turn(b)-turn(a)),pi)));
}
/* With polynomial weights and v=A*x^n+B, split the two monotone
   half-lines at actual principal value jumps. Single-point holes in
   the trigonometric quotient do not affect the integral. */
static E segments(E g,E t,E v,E x,E lo,E hi,int n) {
    if(n<1 || n>ROOT_DEG) return 0;
    if(n>1 && numeric(lo,0,0)<0 && numeric(hi,0,0)>0) {
        E a=segments(g,t,v,x,lo,z(),n);
        if(!a) return 0;
        E b=segments(g,t,v,x,z(),hi,n);
        return b?add(a,b):0;
    }
    E *c=cas_dense_poly(v,x,&n);
    if(n<1) return 0;
    for(int i=1;i<n;i++) if(!isint(c[i],0)) return 0;
    int start=turn(subst(v,x,lo)),end=turn(subst(v,x,hi));
    int step=start<=end?1:-1;
    if((end-start)*step>24) return 0;
    E pi=cas_pi(),ans=z();
    for(int k=start;;k+=step) {
        tick();
        CasCheckpoint check_save=cas_checkpoint();
        int save=check_save.pool,mem=check_save.mem;
        E b=hi;
        if(k!=end) {
            E y=divide(sub(mul(rat(2*k+step,2),pi),c[0]),c[n]);
            bool negative=n>1 && numeric(hi,0,0)<=0;
            if(negative && (n%2)) y=neg(y);
            b=power(y,rat(1,n));
            if(negative) b=neg(b);
        }
        E w=subst(g,t,sub(v,cas_scale(k,pi)));
        int d=polynomial_order(w,x);
        if(d<0 || d>ROOT_DEG) return 0;
        E *p=cas_dense_poly(w,x,&d);
        for(int i=0;i<=d;i++) if(!isint(p[i],0)) {
            E j=integer(i+1);
            ans=add(ans,mul(divide(p[i],j),sub(power(b,j),power(lo,j))));
        }
        scratch_release(mem);
        if(k==end) return ans;
        /* Keep the boundary in the same lifetime as the partial sum. */
        E both=retain_expr(save,node(PAIR,ans,b));
        ans=left(both); lo=right(both);
    }
}
extern E risch_angles(E,E);
E cas_principal_interval(E f,E x,E lo,E hi) {
    if(!atom(f,ATAN)) return 0;
    CasCheckpoint check_save=cas_checkpoint();
    int save=check_save.pool,mem=check_save.mem;
    if(op(f)==ADD || op(f)==SUB) {
        E a=cas_principal_interval(left(f),x,lo,hi);
        E b=cas_principal_interval(right(f),x,lo,hi);
        if(a || b) {
            if(!a) a=definite(left(f),x,lo,hi);
            if(!b) b=definite(right(f),x,lo,hi);
            scratch_release(mem);
            return retain_expr(save,binary(op(f),a,b));
        }
        rewind_pool(save);
    }
    E t=var('}'),offset=0;
    f=risch_angles(f,x);
    E a=atom(f,ATAN),v=a?principal(a,x,t,&offset):0,y=0;
    if(v) {
        v=add(v,offset);
        E g=subst(f,a,t);
        int n=polynomial_order(v,x);
        if(n>0 && isfinite(numeric(lo,0,0)) && isfinite(numeric(hi,0,0))) {
            y=periodic(g,t,v,x,lo,hi);
            if(!y) y=segments(g,t,v,x,lo,hi,n);
        }
        if(!y) return fail("Integral unresolved");
    }
    scratch_release(mem);
    return retain_expr(save,y);
}

