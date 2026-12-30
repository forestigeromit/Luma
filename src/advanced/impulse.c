/* Real Dirac distributions. An order always refers to the argument:
   d/dx delta(u,n) = u' delta(u,n+1). No point value is assigned at 0. */
#include "impulse.h"
#include "../qfield.h"
#include <float.h>
#ifdef CAS_GIII
static E zero(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool has_delta(E f) { return cas_has_signal(f) && contains_kind(f,DIRAC); }
static bool inf(E f) { return op(f)==INF || (op(f)==NEG && op(left(f))==INF); }
/* A tiny literal is not zero. For a cancellation, compare algebraic
   arguments exactly where possible and decline a roundoff-size residual
   instead of deciding on which side of a discontinuity it lies. */
static double signal_value(E u) {
    if(op(u)==EXP) return 1;
    if(op(u)==NEG) return -signal_value(left(u));
    if(op(u)==ADD || op(u)==SUB) {
        extern int risch_cut_compare(E,E);
        E a=left(u),b=op(u)==ADD?neg(right(u)):right(u);
        int s=risch_cut_compare(a,b);
        if(s!=2) return s;
        double x=numeric(a,0,0),y=numeric(b,0,0);
        if(isfinite(x) && isfinite(y) && fabs(x-y)<=32*DBL_EPSILON*(fabs(x)+fabs(y)))
            fail("Delta sign unclear");
    }
    double v=numeric(u,0,0);
    if(isnan(v) && !contains_kind(u,VAR)) fail("Real argument");
    if(v==0 && op(u)!=NUM && op(u)!=REAL) fail("Delta sign unclear");
    return v;
}
E cas_signal(int k,E u,E order) {
    if(k==DIRAC && (cas_exact_den(order)!=1 || num(order)<0))
        return fail("Delta order");
    if(op(u)==LIST || (op(u)>=EQ && op(u)<=NE) || cas_has_signal(u) ||
       contains_kind(u,IMAG)) return fail("Real argument");
    if(contains_kind(u,INF) && !inf(u)) return fail("Real argument");
    double a=signal_value(u);
    if(!isnan(a)) {
        if(k==STEP) return a<0?zero():a>0?one():rat(1,2);
        return a?zero():fail("Delta at zero");
    }
    return node(k,u,order);
}
void cas_signal_check(int k,E a,E b) {
    bool x=has_delta(a),y=has_delta(b);
    if(k==DIV && op(a)==DIRAC && left(a)==b) fail("Delta weight");
    if((k==MUL && x && y) || (k==DIV && y) ||
       (k==POW && (y || (x && !isint(b,1)))) || (k==FACT && x))
        fail("Delta nonlinear");
}
/* Ordinary intervals use symmetric endpoint mass. A discontinuous window
   is not a valid test function for a derivative at its support. */
static E edge(E end,E root,int n) {
    if(inf(end)) return op(end)==INF?one():zero();
    E t=sub(end,root);
    if(n) {
        double v=signal_value(t);
        if(isnan(v) || v==0) return fail("Delta boundary");
    }
    return cas_signal(STEP,t,0);
}
static void regular(E f,E x,E root,int n) {
    tick();
    int k=op(f);
    if(k<ADD || k==ALG_ROOT) return;
    E a=left(f),b=right(f);
    if(k==PIECE || k==DIRAC || k==LIST || k==FINITE_SUM)
        fail("Delta weight");
    if(k==STEP || (k==ABS && n) || k==LOG || k==SQRT || k==POW || k==DIV) {
        E t=subst(k==DIV?b:a,x,root);
        double v=signal_value(t);
        bool smooth=k==SQRT?!n:k==POW && cas_exact_den(b)==1 && num(b)>=0;
        if((v==0 && !smooth) || ((k==LOG || k==SQRT) && v<0) ||
           (k==STEP && isnan(v))) fail("Delta weight");
    }
    regular(a,x,root,n);
    if(b) regular(b,x,root,n);
}
static E sample(const Domain *,E,E);
E impulse_at(const Domain *d,E root,int n,E weight) {
    return sample(d,node(DIRAC,sub(d->x,root),integer(n)),weight);
}
/* A repeated complex root away from the real axis is harmless.
   Isolate only the square-free part to detect any real multiple. */
static bool real_multiple(QPoly *g,E *roots) {
    QPoly t;
    if(!qp_deriv(&t,g) || !qp_gcd(&t,g,&t) ||
       (t.d && !qp_div(g,g,&t))) return true;
    return cas_isolate_simple(g,roots)!=0;
}
/* Invert a chain of affine operations and real one-to-one functions.
   Solve the terminal rational equation by isolating ALL its real roots
   exactly. A floating-point root guess would miss close pairs and makes
   it impossible to tell an endpoint from an interior mass. */
static int supports(E u,E x,E *roots) {
    E b=zero();
    for(;;) {
        tick();
        if(u==x) { roots[0]=b; return 1; }
        CasView view_u=cas_view(u);
        int k=view_u.kind;
        E l=view_u.x,r=view_u.y;
        if(k==NEG) { u=l; b=neg(b);continue; }
        if(k==EXP || k==LOG || k==SQRT || k==SINH || k==TANH) {
            double v=signal_value(b);
            if(!isfinite(v)) break;
            if(k==LOG) b=unary(EXP,b);
            if(k==EXP || k==SQRT) {
                if(v<0 || (k==EXP && !v)) return 0;
                if(!v) break;  /* non-smooth square root */
                b=k==EXP?unary(LOG,b):mul(b,b);
            }
            if(k==SINH && v) {
                E t=unary(SQRT,add(one(),mul(b,b)));
                b=v>0?unary(LOG,add(t,b)):neg(unary(LOG,sub(t,b)));
            }
            if(k==TANH && v) {
                if(op(b)!=NUM) break;
                if(num(b)>=den(b) || num(b)<=-den(b)) return 0;
                b=mul(rat(1,2),unary(LOG,divide(add(one(),b),sub(one(),b))));
            }
            u=l;
            continue;
        }
        if(k<ADD || k>DIV) break;
        bool left_var=depends(l,x);
        if(left_var==depends(r,x)) break;
        E c=left_var?r:l;
        if(op(c)!=NUM && ((k!=ADD && k!=SUB) || contains_kind(c,VAR))) break;
        if(k==ADD) b=sub(b,c);
        else if(k==SUB) b=left_var?add(b,c):sub(c,b);
        else if(k==MUL) {
            if(!num(c)) break;
            b=divide(b,c);
        } else if(left_var) b=mul(b,c);
        else {
            if(!num(c)) break;
            if(isint(b,0)) return 0;
            b=divide(c,b);
        }
        u=left_var?l:r;
    }
    QFrac q;
    if(!qf_read(sub(u,b),x,&q) || qp_zero(&q.p)) return -1;
    if(!q.p.d) return 0;
    if(!squarefree_mod(q.p.c,q.p.d)) {
        QPoly g;
        if(!qp_desquare(&q.p,&g) || (g.d && real_multiple(&g,roots)))
            return fail("Need simple roots");
        if(!q.p.d) return 0;
    }
    int count=cas_isolate_simple(&q.p,roots);
    extern E cas_root_radical(E);
    for(int i=0;i<count;i++) roots[i]=cas_root_radical(roots[i]);
    return count;
}

/* Shift each polynomial once. This avoids the exponential growth
   of repeated quotient-rule expansions for a rational argument. */
static void shift_at(QPoly *p,E r) {
    for(int j=p->d;j>0;j--) for(int i=j-1;i<p->d;i++)
        p->c[i]=cas_add_mul(p->c[i],r,p->c[i+1]);
}
/* At a simple zero r, put h=x-r and V(h)=u(r+h)/h, a=V(0).
   The action on a smooth weight w is (-1)^n n! sign(a) times the
   formal residue of w/u^(n+1). Expand (a/V)^(n+1) through order n
   by logarithmic differentiation. Coefficient j multiplies delta^(n-j)
   with factor (-1)^j n!/(n-j)! / (|a| a^n). */
static E local_terms(const Domain *d,E u,E du,E r,int n,E weight) {
    regular(u,d->x,r,1);
    E a=subst(du,d->x,r);
    double v=signal_value(a);
    if(!isfinite(v) || !v) return fail("Need simple roots");
    E den=mul(unary(ABS,a),cas_pow_int(a,n));
    if(!n) return divide(impulse_at(d,r,0,weight),den);
    if(n>=INT32_MAX || (size_t)n+1>scratch_available()/(2*sizeof(E)))
        return fail("Workspace limit");
    int mem=scratch_mark();
    E *p=scratch(2*(n+1)*sizeof(E)),*b=p+n+1;
    p[0]=one(); b[0]=a;
    QFrac q;
    bool rational=qf_read(u,d->x,&q);
    if(rational) { shift_at(&q.p,r); shift_at(&q.q,r); }
    E y=impulse_at(d,r,n,weight),factor=one(),fact=one();
    for(int j=1;j<=n;j++) {
        tick();
        if(rational) {
            E c=qp_at(&q.p,j+1);
            for(int i=1;i<=j && i<=q.q.d;i++)
                c=cas_sub_mul(c,q.q.c[i],b[j-i]);
            b[j]=divide(c,q.q.c[0]);
        } else {
            du=diff(du,d->x);
            fact=mul(fact,integer(j+1));
            b[j]=divide(subst(du,d->x,r),fact);
        }
        E t=zero();
        for(int k=1;k<=j;k++) if(!isint(b[k],0) && !isint(p[j-k],0)) {
            E m=integer64((int64_t)n*k+j);
            t=cas_add_mul(t,m,mul(b[k],p[j-k]));
        }
        p[j]=divide(neg(t),cas_scale(j,a));
        factor=mul(factor,integer(j-1-n));
        if(!isint(p[j],0)) y=add(y,mul(mul(factor,p[j]),impulse_at(d,r,n-j,weight)));
    }
    scratch_release(mem);
    return divide(y,den);
}
static E nonlinear(const Domain *d,E u,E du,E weight,int n) {
    E roots[ROOT_DEG];
    int count=supports(u,d->x,roots);
    if(count<0) return fail("Need simple delta");
    E sum=zero();
    for(int i=0;i<count;i++) sum=add(sum,local_terms(d,u,du,roots[i],n,weight));
    return sum;
}

/* At a simple quadratic zero r write u=A*h+B*h^2, h=x-r. Expand
   delta^(n)(A*h+B*h^2) in powers B^k*h^(2k) delta^(n+k)(A*h)/k!.
   Only 0<=k<=n survive, so this finite local identity is exact. */
static E quadratic(const Domain *d,E u,E weight,int n) {
    int mem=scratch_mark(),degree;
    E *p=cas_dense_poly(u,d->x,&degree);
    if(degree!=2 || op(p[0])!=NUM || op(p[1])!=NUM || op(p[2])!=NUM)
        return fail("Need real quadratic");
    E disc=sub(mul(p[1],p[1]),mul(integer(4),mul(p[0],p[2])));
    if(op(disc)!=NUM || isint(disc,0)) return fail("Need simple roots");
    E y=zero();
    if(num(disc)>0) {
        E s=unary(SQRT,disc);
        for(int sign=-1;sign<=1;sign+=2) {
            E a=sign<0?neg(s):s;
            E r=divide(sub(a,p[1]),mul(integer(2),p[2]));
            E h=sub(d->x,r),c=divide(one(),mul(s,cas_pow_int(a,n)));
            for(int j=n;;j--) {
                tick();
                E t=sample(d,node(DIRAC,h,integer(j)),weight);
                y=cas_add_mul(y,c,t);
                if(!j) break;
                E m=mul(rat(j,n-j+1),add(integer(n),integer(n-j+1)));
                c=mul(c,divide(mul(m,p[2]),a));
            }
        }
    }
    scratch_release(mem);
    return y;
}
/* For u=a*(x-r), pullback contributes 1/(|a| a^n). Apply Leibniz
   directly at r instead of building n derivatives of a large product.
   For the primitive, integrate each term of the finite delta expansion. */
static E sample(const Domain *d,E f,E weight) {
    E x=d->x,u=left(f),a=diff(u,x);
    int n=num(right(f));
    if(depends(a,x)) {
        E y=impulse_period(d,u,n,weight);
        if(y) return y;
        if(polynomial_order(u,x)==2) return quadratic(d,u,weight,n);
        return nonlinear(d,u,a,weight,n);
    }
    if(isint(a,0) || signal_value(a)==0)
        return fail("Need affine delta");
    E root=divide(neg(subst(u,x,zero())),a);
    E mass=one(),z=0;
    if(d->w) {
        if(d->laplace) { /* unilateral transform from 0-, including origin */
            double r=signal_value(root);
            mass=isnan(r)?piece(node(LT,root,zero()),zero(),one()):integer(r>=0);
            z=d->w;
        } else z=mul(node(IMAG,0,0),d->w);
    } else if(d->lo) {
        mass=sub(edge(d->hi,root,n),edge(d->lo,root,n));
    }
    if(isint(mass,0)) return mass;
    regular(weight,x,root,n);
    bool primitive=!d->lo && !z;
    E sum=zero(),c=one();
    for(int j=0;;j++) {
        tick();
        E v=subst(weight,x,root);
        if(!isint(v,0)) {
            E term=mul(c,v);
            int r=n-j;
            if(primitive) {
                E basis=r?node(DIRAC,u,integer(r-1)):node(STEP,u,0);
                sum=cas_add_mul(sum,term,basis);
            } else if(!r || z) {
                if(r) {
                    E factor=cas_pow_int(d->w,r);
                    if(!d->laplace) factor=mul(power(node(IMAG,0,0),integer(r)),factor);
                    term=mul(term,factor);
                }
                sum=add(sum,term);
            }
        }
        if(j==n || !depends(weight,x)) break;
        weight=diff(weight,x);
        c=mul(c,rat(j-n,j+1));
        if(primitive) c=divide(c,a);
    }
    if(primitive) return divide(sum,a);
    if(z && !isint(root,0)) sum=mul(sum,unary(EXP,neg(mul(root,z))));
    return divide(mul(mass,sum),mul(unary(ABS,a),cas_pow_int(a,n)));
}
static E ordinary(const Domain *d,E f) {
    if(d->w) {
        E args[]={f,d->x,d->w};
        return transforms(d->laplace?"laplace":"ft",args,3);
    }
    if(!d->lo) return calculus(f,d->x);
    extern E cas_interval(E,E,E,E);
    return cas_interval(f,d->x,d->lo,d->hi);
}
static E first_step(E f) {
    while(cas_has_signal(f) && op(f)!=STEP) {
        tick();
        f=cas_has_signal(left(f))?left(f):right(f);
    }
    return f;
}
static E collect(const Domain *d,E f,E weight) {
    tick();
    E p=left(f),q=right(f);
    int k=op(f);
    if(!has_delta(f)) {
        E t=mul(f,weight);
        if(op(t)==STEP && !d->w) {
            E a=diff(left(t),d->x);
            if(!isint(a,0) && !depends(a,d->x)) {
                E v=divide(mul(left(t),t),a);
                if(!d->lo) return v;
                double slope=numeric(a,0,0);
                if(!inf(d->lo) && !inf(d->hi))
                    return sub(subst(v,d->x,d->hi),subst(v,d->x,d->lo));
                if(isfinite(slope) && slope && isfinite(numeric(left(t),d->x,0))) {
                    if((inf(d->lo) && (op(d->lo)==INF)==(slope>0)) ||
                       (inf(d->hi) && (op(d->hi)==INF)==(slope>0)))
                        return fail("No convergence");
                    return sub(inf(d->hi)?zero():subst(v,d->x,d->hi),
                               inf(d->lo)?zero():subst(v,d->x,d->lo));
                }
            }
        }
        while(cas_has_signal(t)) {
            E s=first_step(t);
            if(op(s)!=STEP) return fail("Delta nonlinear");
            E gate=piece(node(LT,left(s),zero()),zero(),one());
            t=subst(t,s,gate);
        }
        return ordinary(d,t);
    }
    if(k==DIRAC) return sample(d,f,weight);
    if(k==ADD || k==SUB) return binary(k,collect(d,p,weight),collect(d,q,weight));
    if(k==NEG) return neg(collect(d,p,weight));
    if(k==DIV && !has_delta(q)) return collect(d,p,divide(weight,q));
    if(k==MUL) {
        if(!has_delta(p)) return collect(d,q,mul(weight,p));
        if(!has_delta(q)) return collect(d,p,mul(weight,q));
    }
    return fail("Delta nonlinear");
}
E cas_periodic_integral(E f,E x,E lo,E hi) {
    Domain d={.x=x,.lo=lo,.hi=hi,.series=true};
    return collect(&d,f,one());
}
E cas_signal_integral(E f,E x,E lo,E hi,E w,bool laplace) {
    if(lo && lo==hi) return zero();
    Domain d={.x=x,.lo=lo,.hi=hi,.w=w,.laplace=laplace};
    return collect(&d,f,one());
}
#endif
