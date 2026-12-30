/* Real definite integrals. Check the original integrand before using
   endpoint values of a local primitive across a singularity. */
#include "qfield.h"
#include "literal733.h"
#include <float.h>
extern E cas_bound_moment(E f,E x,E lo,E hi);
extern E cas_ray726(E,E,E,E,bool);
extern E cas_interval(E,E,E,E);

static E one(void) { return integer(1); }
static E zero(void) { return integer(0); }

/* Signs of a Sturm chain at the two ends, skipping zeros of the
   auxiliary polynomials. A shared endpoint root is counted separately. */
static int sign_at(const QPoly *p,double v,E exact) {
    /* QPoly entries are ratios of signed 32-bit integers. Cauchy's
       bound is <2^63 even with a minimal nonzero leading coefficient.
       Beyond it, Horner products may overflow but the sign is fixed. */
    if(fabs(v)>=0x1p63) return (num(p->c[p->d])<0) ^ (v<0 && p->d%2)?-1:1;
    E u=p->c[p->d];
    if(op(exact)==NUM) {
        for(int i=p->d-1;i>=0 && op(u)==NUM;i--)
            u=add(mul(u,exact),p->c[i]);
        if(op(u)==NUM) return (num(u)>0)-(num(u)<0);
    }
    double a=scalar(p->c[p->d]),b=fabs(a);
    for(int i=p->d-1;i>=0;i--) {
        a=a*v+scalar(p->c[i]);
        b=b*fabs(v)+fabs(scalar(p->c[i]));
    }
    if(!a && !exact) return 0;
    if(!isfinite(b) || fabs(a)<=128*DBL_EPSILON*b) {
        /* A rounded zero at a multiple root is not an endpoint proof.
           Re-evaluate in the literal field, including x^h endpoints. */
        extern E exact_endpoint753(E);
        int save=mark();
        E z=exact_endpoint753(exact);
        u=p->c[p->d];
        for(int j=p->d-1;j>=0 && u;j--) {
            u=lit_combine733(MUL,u,z);
            if(u) u=lit_combine733(ADD,u,p->c[j]);
        }
        int sign=u?lit_order739(u,zero()):2;
        rewind_pool(save);
        return sign;
    }
    return (a>0)-(a<0);
}

typedef struct { E lo,hi; double l,h; } Bounds;
static int has_root(QPoly *a,const Bounds *b) {
    if(!a->d) return 0;
    QPoly d;
    if(!qp_deriv(&d,a)) return -1;
    QPoly *t=&d;
    int l=sign_at(a,b->l,b->lo),r=sign_at(a,b->h,b->hi),count=0;
    if(!l || !r) return 1;
    if(l==2 || r==2) return -1;
    while(!qp_zero(t)) {
        tick();
        int p=sign_at(t,b->l,b->lo),q=sign_at(t,b->h,b->hi);
        if(p==2 || q==2) return -1;
        if(p) { count+=l!=p; l=p; }
        if(q) { count-=r!=q; r=q; }
        if(!t->d) break;
        if(!qp_scale(t,divide(one(),unary(ABS,t->c[t->d]))) ||
           !qp_divrem(a,t,NULL) || !qp_scale(a,integer(-1))) return -1;
        QPoly *w=a; a=t; t=w;
    }
    return count>0;
}

/* In particular, endpoints of a real square root can both be positive
   even though the radicand changes sign twice inside the interval. */
static void domain(E f,E x,const Bounds *b) {
    if((isfinite(b->l) && op(b->lo)!=NUM) ||
       (isfinite(b->h) && op(b->hi)!=NUM)) return;
    QFrac u;
    if(!qf_read(f,x,&u)) return;
    /* P/Q and P*Q have the same sign off their zeros. Remove all
       squares and endpoint factors of known sign. Each remaining root
       is simple, hence forces a negative interval on one side. */
    QPoly p,r;
    if(!qp_mul(&p,&u.p,&u.q) || qp_zero(&p) || !qp_desquare(&p,&r)) return;
    int a=sign_at(&p,b->l,b->lo),c=sign_at(&p,b->h,b->hi);
    if(a<0 || c<0) fail("Outside real domain");
    if(!a) {
        QPoly d={.d=1,.c={neg(b->lo),one()}};
        if(!qp_div(&p,&p,&d)) return;
    }
    if(!c) {
        QPoly d={.d=1,.c={b->hi,integer(-1)}};
        if(!qp_div(&p,&p,&d)) return;
    }
    if(sign_at(&p,b->l,b->lo)<0 || has_root(&p,b)>0) fail("Outside real domain");
}

/* Return u and k such that |f|^k=|u|. Taking common powers before
   cancellation is essential, e.g. x^2/sqrt(x^4) has no pole. */
static int gcd(int a,int b) {
    while(b) { int r=a%b; a=b; b=r; }
    return a;
}
static int magnitude(E f,E x,const Bounds *range,E *u) {
    tick();
    int k=op(f);
    E a=left(f),b=right(f),v;
    if(k==NEG || k==ABS) return magnitude(a,x,range,u);
    if(k!=NUM && !depends(f,x)) {
        double c=numeric(f,0,0);
        if(isfinite(c) && c) { *u=one(); return 1; }
    }
    if((k==EXP || k==COSH) && isfinite(range->l) && isfinite(range->h) &&
       polynomial_order(a,x)>=0) { *u=one(); return 1; }
    if(k==MUL || k==DIV) {
        int i=magnitude(a,x,range,u),j=magnitude(b,x,range,&v);
        if(!i || !j) return 0;
        int n=i/gcd(i,j)*j;
        if(n>ROOT_DEG) return 0;
        *u=node(k,power(*u,integer(n/i)),power(v,integer(n/j)));
        return n;
    }
    if(k==LOG || k==SQRT || (k==POW && op(b)==NUM && den(b)%2==0))
        domain(a,x,range);
    if(k==SQRT || (k==POW && op(b)==NUM)) {
        int n=magnitude(a,x,range,u);
        E r=k==SQRT?rat(1,2):b;
        if(!n || !num(r)) return 0;
        int h=gcd(n,num(r)<0?-num(r):num(r));
        if(n/h>ROOT_DEG/den(r)) return 0;
        *u=node(POW,*u,integer(num(r)/h));
        return (n/h)*den(r);
    }
    *u=f;
    return 1;
}

/* A pole of order m in the reduced denominator has local exponent
   -m/k. GCD with the derivative removes one order at each distinct
   zero. The endpoint tests include both ends of the closed interval. */
static bool algebraic(E f,E x,const Bounds *b,QPoly *poles) {
    E u;
    int n=magnitude(f,x,b,&u);
    QFrac v;
    if(!n || !qf_read(u,x,&v)) return false;
    if(qp_zero(&v.p)) {
        if(poles) qp_set(poles,one());
        return true;
    }
    bool divergent=(isinf(b->l) || isinf(b->h)) && v.p.d+n>=v.q.d;
    for(int i=1;i<n && v.q.d;i++) {
        QPoly d;
        if(!qp_deriv(&d,&v.q) || !qp_gcd(&v.q,&v.q,&d))
            return fail("Integral unresolved");
    }
    if(poles) { *poles=v.q; return true; }
    int pole=has_root(&v.q,b);
    if(pole>0) fail("Pole in interval");
    if(pole<0 && n>1) fail("Integral unresolved");
    if(divergent) fail("Diverges");
    return true;
}

/* A finite sum can only cancel a pole shared by at least two
   summands. For disjoint pole sets there is no such ambiguity.
   If a shared singularity remains after exact rational cancellation,
   do not silently take the principal value. */
static bool collect_poles(E f,E x,const Bounds *b,QPoly *all) {
    tick();
    int space=scratch_mark();
    QPoly *p=scratch(sizeof *p);
    if(!algebraic(f,x,b,p)) {
        scratch_release(space);
        int k=op(f);
        if(k==NEG) return collect_poles(left(f),x,b,all);
        if(k==ADD || k==SUB) {
            bool a=collect_poles(left(f),x,b,all);
            bool c=collect_poles(right(f),x,b,all);
            return a && c;
        }
        return (k==SIN || k==COS) && polynomial_order(left(f),x)>=0;
    }
    if(p->d) {
        QPoly *g=scratch(sizeof *g);
        if(all->d && (!qp_gcd(g,p,all) || has_root(g,b)!=0)) return false;
        if(!qp_mul(all,p,all)) return false;
    }
    scratch_release(space);
    return true;
}
static void sum_poles(E f,E x,const Bounds *b) {
    QPoly all;
    qp_set(&all,one());
    bool known=collect_poles(f,x,b,&all);
    if(has_root(&all,b)>0) fail(known?"Pole in interval":"Integral unresolved");
}

/* Detect rational functions of one elementary generator. Powers of
   exp(x) are normally stored as exp(j*x), so undo that normalization
   locally. Bare occurrences of x invalidate the substitution. */
static E generator(E f,E x) {
    tick();
    if(op(f)==SIN || op(f)==COS || op(f)==LOG || op(f)==EXP) return f;
    if(op(f)<ADD) return 0;
    E a=generator(left(f),x);
    return a?a:generator(right(f),x);
}
static E in_exp(E f,E x) {
    tick();
    if(f==x) return 0;
    int k=op(f);
    if(k==EXP) {
        E a=left(f);
        if(a==x) return x;
        if(a==neg(x)) return node(POW,x,integer(-1));
        if(op(a)==MUL && right(a)==x && cas_exact_den(left(a))==1)
            return node(POW,x,left(a));
        return 0;
    }
    if(k<ADD || k>NEG) return f;
    E a=in_exp(left(f),x),b=k==NEG?0:in_exp(right(f),x);
    return a && (k==NEG || b)?node(k,a,b):0;
}
static void transformed(E f,E x,const Bounds *b) {
    E t=generator(f,x);
    if(!t) return;
    int k=op(t);
    QFrac p;
    double l=b->l,h=b->h;
    if(k==EXP) {
        E a=in_exp(f,x);
        if(!a || !qf_read(a,x,&p) || qp_zero(&p.p)) return;
        /* At z=exp(x)=0 or infinity use dz/z, so constant tails
           also diverge. Neither endpoint is an interior pole. */
        if((isinf(h) && p.p.d>=p.q.d) || (isinf(l) && !isint(p.p.c[0],0)))
            fail("Diverges");
        l=exp(l); h=exp(h);
        if((isfinite(b->l) && !(l>0)) || (isfinite(b->h) && !isfinite(h))) return;
    } else {
        if(!qf_read(f,t,&p) || !p.q.d) return;
        E a=left(t);
        if(polynomial_order(a,x)!=1) return;
        double c=numeric(a,x,l),d=numeric(a,x,h);
        if(!isfinite(c) || !isfinite(d)) return;
        if(d<c) { double temp=c; c=d; d=temp; }
        if(k==LOG) {
            if(c<0) fail("Outside real domain");
            if(d<=0) return;
            l=c?log(c):-INFINITY; h=log(d);
        } else {
            double pi=numeric(cas_pi(),0,0),shift=k==SIN?.5:0;
            double u=k==SIN?sin(c):cos(c),v=k==SIN?sin(d):cos(d);
            l=fmin(u,v); h=fmax(u,v);
            c=c/pi-shift; d=d/pi-shift;
            if(ceil(c/2)<=floor(d/2)) h=1;
            if(ceil((c-1)/2)<=floor((d-1)/2)) l=-1;
        }
    }
    if(has_root(&p.q,&(Bounds){0,0,l,h})>0) fail("Pole in interval");
}

/* g/abs(g) and its reciprocal have jumps, not poles. Integrate the
   sign on each interval cut out by a linear or quadratic polynomial. */
static E sign_integral(E f,E x,const Bounds *b) {
    if(op(f)!=DIV || !isfinite(b->l) || !isfinite(b->h)) return 0;
    E a=left(f),t=right(f);
    if(op(a)==ABS || op(a)==SQRT) { E tmp=t; t=a; a=tmp; }
    if(!((op(t)==ABS && left(t)==a) ||
         (op(t)==SQRT && left(t)==power(a,integer(2))))) return 0;
    QFrac q;
    if(!qf_read(a,x,&q) || q.q.d || q.p.d<1 || q.p.d>2) return 0;
    E lead=q.p.c[q.p.d],c=q.p.c[0],d=q.p.c[1],value;
    if(q.p.d==1) {
        E r=divide(neg(c),d);
        value=sub(unary(ABS,sub(b->hi,r)),unary(ABS,sub(b->lo,r)));
    } else {
        E delta=sub(power(d,integer(2)),mul(integer(4),mul(c,lead)));
        if(op(delta)!=NUM) return 0;
        value=sub(b->hi,b->lo);
        if(num(delta)>0) {
            E h=divide(neg(d),mul(integer(2),lead));
            E r=divide(unary(SQRT,delta),mul(integer(2),unary(ABS,lead)));
            E l=sub(h,r),u=add(h,r);
            if(numeric(l,0,0)<b->l) l=b->lo;
            if(numeric(u,0,0)>b->h) u=b->hi;
            if(numeric(l,0,0)<numeric(u,0,0)) value=cas_sub_mul(value,integer(2),sub(u,l));
        }
    }
    return num(lead)<0?neg(value):value;
}

extern int risch_cut_compare(E,E);
/* Different nearby fractions can round to the same double.  Keep
   their exact ordering when intersecting piecewise domains. */
static int compare(E a,E b,double l,double h) {
    if(a==b) return 0;
    if(op(a)==NUM && op(b)==NUM) return risch_cut_compare(a,b);
    if(l==h) {
        int t=risch_cut_compare(a,b);
        if(t==2) t=lit_order739(a,b);
        if(t!=2) return t;
        if(op(a)!=REAL && op(b)!=REAL && isfinite(l)) fail("Integral unresolved");
    }
    return (l>h)-(l<h);
}

/* Use (F(h)-F(l))/(h-l) directly for a polynomial. The Horner
   recurrence for this divided difference remains defined even when
   l and h coincide in working precision. Compute h-l exactly first. */
static E narrow(E f,E x,E lo,E hi) {
    if(!depends(f,x)) return mul(f,sub(hi,lo));
    int d=polynomial_order(f,x);
    if(d<0 || d>ROOT_DEG) return 0;
    E *coeff=cas_dense_poly(f,x,&d);
    E a=integer(0),v=integer(0);
    for(int i=d;i>=0;i--) {
        a=add(mul(hi,a),divide(coeff[i],integer(i+1)));
        v=add(mul(lo,v),a);
    }
    return mul(sub(hi,lo),v);
}

/* For a moving cut c, glue the two primitives at c. Subtracting
   this continuous function at the two endpoints works on either side
   of c and for reversed limits. No ordering of parameters is assumed. */
static E moving_cut(E l,E r,E x,E c,E lo,E hi) {
    if(contains_kind(c,IMAG) || contains_kind(c,INF) ||
       contains_kind(lo,INF) || contains_kind(hi,INF) ||
       polynomial_order(l,x)<0 || polynomial_order(r,x)<0)
        return fail("Need numeric cut");
    E a=calculus(l,x),b=calculus(r,x);
    E offset=sub(subst(a,x,c),subst(b,x,c));
    E u=piece(node(LT,hi,c),subst(a,x,hi),add(subst(b,x,hi),offset));
    E v=piece(node(LT,lo,c),subst(a,x,lo),add(subst(b,x,lo),offset));
    return sub(u,v);
}
/* A primitive can hide a pole inside an interval. When the interval
   or pole is parametric do not infer regularity from NaN comparisons. */
static bool unknown_pole(E f,E x,bool variable_ends) {
    if(op(f)<ADD) return false;
    tick();
    E a=left(f),b=right(f),d=0;
    if(op(f)==DIV) d=b;
    if(op(f)==POW && cas_exact_num(b)<0) d=a;
    if(d && depends(d,x) && (variable_ends || cas_sum_parameters(d,x)) &&
       cas_strict_sign(d)==0) return true;
    return unknown_pole(a,x,variable_ends) || (b && unknown_pole(b,x,variable_ends));
}
/* Only failing branches need an exception at coincident bounds.
   Placing it above every regular branch also zeros its derivative. */
static E zero_width(E y,E equal) {
    if(op(y)==PIECE) {
        E a=left(right(y)),b=right(right(y));
        return piece(left(y),zero_width(a,equal),zero_width(b,equal));
    }
    if(contains_kind(y,DIVERGES) || contains_kind(y,NO_REAL))
        return piece(equal,zero(),y);
    return y;
}
extern E cas_log_domain720(E,E,E);
/* For a numerical improper integral, keep the Diverges diagnostic
   and Ans. Leave signs in symbolic branches for substitution. */
static E log_result(E f,E x,E y) {
    if(!y || !contains_kind(f,LOG)) return y;
    if(cas_sum_parameters(f,x)) return cas_log_domain720(f,x,y);
    return op(y)==INF || (op(y)==NEG && op(left(y))==INF)?fail("Diverges"):y;
}
/* Contract a rational differential with t=x^m before allocating a
   coefficient vector. A numerator carries one copy of x^(m-1).
   Each sum branch must carry it, exactly one product factor does.
   All powers are checked structurally, including lower terms. */
static int step746(E f,E x) {
    tick();
    CasView v=cas_view(f);
    if(v.kind==NUM) return 0;
    if(v.kind==POW && cas_exact_den(v.y)==1 && num(v.y)>0)
        return v.x==x?num(v.y):step746(v.x,x);
    if(v.kind==NEG) return step746(v.x,x);
    if(v.kind<ADD || v.kind>MUL) return 1;
    int n=step746(v.x,x);
    return n==1?1:gcd(n,step746(v.y,x));
}
/* Every nonzero monomial of P dx must have exponent -1 modulo m.
   Refine the denominator stride on all expanded numerator terms.
   contract746 still verifies the complete expression afterwards. */
static int numerator_step(E p,E x,int m) {
    if(m==1) return 1;
    tick();
    CasView v=cas_view(p);
    if(v.kind==ADD || v.kind==SUB)
        return numerator_step(v.x,x,numerator_step(v.y,x,m));
    if(v.kind==NEG) return numerator_step(v.x,x,m);
    int d=polynomial_order(p,x);
    return d<0?m:gcd(m,d%m+1);
}
static E contract746(E f,E x,int m,bool dx) {
    tick();
    CasView v=cas_view(f);
    if(m==1) return f;
    if(f==x && dx && m==2) return one();
    if((v.kind==NUM || v.kind==WIDE) && !dx) return f;
    if(v.kind==POW && cas_exact_den(v.y)==1 && num(v.y)>0){
        if(v.x==x) {
            unsigned n=(unsigned)num(v.y)+dx;
            if(n%m || n/m>ROOT_DEG+(unsigned)dx) return 0;
            return cas_pow_int(x,n/m-dx);
        }
        if(dx || num(v.y)>ROOT_DEG) return 0;
        E a=contract746(v.x,x,m,false);
        return a?node(POW,a,v.y):0;
    }
    if(v.kind==NEG) {
        E a=contract746(v.x,x,m,dx);
        return a?neg(a):0;
    }
    if(v.kind<ADD || v.kind>MUL) return 0;
    bool left_dx=dx,right_dx=dx;
    if(dx && v.kind==MUL){
        left_dx=polynomial_order(v.x,x)%m==m-1;
        right_dx=!left_dx;
    }
    E a=contract746(v.x,x,m,left_dx);
    E b=a?contract746(v.y,x,m,right_dx):0;
    /* Removing the Jacobian from c*x^(m-1) must leave a coefficient,
       not an unevaluated product c*1. */
    if(b && dx && v.kind==MUL) return mul(a,b);
    return b?node(v.kind,a,b):0;
}
static E power_edge746(E t,int m) {
    if(isint(t,-1)) return m%2?t:one();
    return cas_pow_int(t,m);
}
/* Without a cancelling Jacobian, integrate on the two log charts
   t=+/-log(x). Reverse the denominator for x>1 so that neither
   the numerator nor denominator needs to overflow. */
static __attribute__((noinline)) E loggrid(E x,QFrac *q,int m,int n,const Bounds *b){
    double l=b->l;
    int d=q->q.d;
    if(l<0 && (m%2 || neg(b->lo)!=b->hi)) return 0;
    double a=n+1.,k=(double)d*m-a;
    if(k<0 || q->p.d) return 0;
    /* The constant coefficient is nonzero. Nonnegative coefficients
       prove positivity on the nonnegative image before any symmetry
       cancellation. Otherwise leave the polynomial to the pole test. */
    for(int i=0;i<=d;i++) if(num(q->q.c[i])<0) return 0;
    if(l<0 && n%2) return zero();
    double u=l>0?numeric(node(LOG,b->lo,0),0,0):-INFINITY;
    double v=numeric(node(LOG,b->hi,0),0,0),sum=0;
    /* For close bounds on the same side of one, the log endpoints
       may coincide in floating point. Keep the width separately. */
    double span=0;
    if(l>0 && (v<=0 || u>=0) && v-u<.01) {
        span=log1p(lit_gap740(b->hi,b->lo,false)/l);
        if(!(span>0)) return 0;
    }else if(!(u<v)) return 0;
    for(int side=0;side<2;side++){
        if(v>0){
            E t=neg(x);
            if(span && u>0) t=node(SUB,t,real(u));
            E z=node(EXP,node(MUL,integer(m),t),0);
            E den=q->q.c[side?d:0];
            for(int i=1;i<=d;i++)
                den=node(ADD,q->q.c[side?d-i:i],node(MUL,z,den));
            E f=node(DIV,node(EXP,node(MUL,real(k),t),0),den);
            sum+=scalar(quadrature(f,x,!span && u>0?u:0,span?span:v));
        }
        double temp=u;u=-v;v=-temp;k=a;
    }
    return real(sum*(l<0?2:1)*scalar(q->p.c[0]));
}
/* Avoid expanding a large rational base into two numbers with
   hundreds of digits. The quotient form also lets decimal conversion
   measure the difference before rounding the two endpoint powers. */
static E edge753(E f,E x,E t,bool narrow) {
    if(op(f)==DIV) {
        E y=right(f), d=op(y)==MUL?right(y):y;
        if(op(d)==POW) {
            E q=subst(left(d),x,t);
            if(!isint(q,1) && !isint(q,-1) && !isint(q,0)) {
                extern E exact_endpoint753(E);
                E v=subst(left(f),x,t), w=node(POW,q,right(d));
                if(narrow) v=exact_endpoint753(v);
                if(y!=d) w=mul(subst(left(y),x,t),w);
                return isint(v,0)?v:node(DIV,v,w);
            }
        }
    }
    return subst(f,x,t);
}
static __attribute__((noinline)) E stride746(E f,E x,const Bounds *b) {
    /* A high outer power stays factored. Its small inner polynomial
       may also be handled without a nontrivial power substitution.
       Try the same reduction when expansion would exceed ROOT_DEG.
       The sparse path keeps its earlier change of variables. */
    E w=right(f);
    int m=step746(w,x);
    /* The parser collapses (x^h)^n. Keep x as the chart for a
       short polynomial divided by a large monomial, so the endpoint
       subtraction can still use a common denominator. */
    bool monic=b && op(w)==POW && left(w)==x && cas_exact_den(right(w))==1 && num(right(w))>ROOT_DEG &&
               (unsigned)polynomial_order(left(f),x)<=ROOT_DEG;
    if(monic) m=1;
    bool high=op(w)==POW && (monic || left(w)!=x) && cas_exact_den(right(w))==1 &&
              (num(right(w))>ROOT_DEG || (m<64 &&
               num(right(w))>1 && polynomial_order(w,x)>ROOT_DEG));
    if(m<(high?1:64)) return 0;
    E t=left(f);
    bool monomial=op(t)==POW && left(t)==x && cas_exact_den(right(t))==1 && num(right(t))>0;
    if(!high && (monomial || op(w)==POW)) {
        int n=numerator_step(t,x,m);
        if(n>=64) m=n;
    }
    E d=contract746(high?left(w):w,x,m,false);
    if(!d) return 0;
    if(high && b) {
        /* Only powers of the same nonzero polynomial cancel. Its
           isolated zeros are removable whenever the reduced integrand
           is regular there. Recheck the remaining expression. */
        E a=one(),v=t;
        if(op(t)==MUL) {
            a=left(t);v=right(t);
            if(op(v)!=POW || left(v)!=left(w)){a=right(t);v=left(t);}
        }
        if(op(v)==POW && left(v)==left(w) && cas_exact_den(right(v))==1 &&
           num(right(v))>=num(right(w)) && polynomial_order(d,x)>0) {
            QFrac r;
            if(qf_read(d,x,&r) && r.p.d && !r.q.d) {
                int j=num(right(v))-num(right(w));
                if(r.p.d==1 && a==cas_pow_int(x,m-1)) {
                    E u=cas_pow_int(subst(left(w),x,b->lo),j+1);
                    E z=cas_pow_int(subst(left(w),x,b->hi),j+1);
                    return divide(divide(sub(z,u),r.p.c[1]),integer64((int64_t)m*(j+1)));
                }
                return cas_interval(mul(a,cas_pow_int(left(w),j)),x,b->lo,b->hi);
            }
        }
    }
    if(high) {
        /* Test cancellation on the original denominator chart first.
           Its stride need not divide the reduced numerator exponents. */
        int n=numerator_step(t,x,m);
        if(n!=m) {
            m=n;
            d=contract746(left(w),x,m,false);
            if(!d) return 0;
        }
        d=node(POW,d,right(w));
    }
    E p=contract746(t,x,m,true);
    if(!p && op(t)!=NUM && !monomial && t!=x) return 0;
    E g=node(DIV,p?p:one(),d);
    /* For an indefinite integral the primitive is pulled back directly.
       The rational solver checks degrees and only emits elementary terms. */
    bool small=p && op(d)==POW && num(right(d))>=2 &&
               (unsigned)polynomial_order(p,x)<=ROOT_DEG &&
               (unsigned)polynomial_order(left(d),x)<=ROOT_DEG;
    extern E risch_power748(E,E,E,bool,bool);
    bool expanded=small && !high && polynomial_order(d,x)>ROOT_DEG;
    if(!b) {
        E y=0;
        /* A sparse substitution can leave a high total degree even
           when each of its two factors fits the dense polynomial row. */
        if(expanded) {
            CasCheckpoint c=cas_checkpoint();
            y=risch_power748(p,d,x,false,true);
            if(!y) cas_rewind(c.mem,c.pool);
        }
        if(!y && p && !high) y=rational_int(g,x);
        /* Reduce repeated factors before expanding their powers. */
        if(!y && small) {
            CasCheckpoint c=cas_checkpoint();
            y=risch_power748(p,d,x,false,high);
            if(!y && high) {
                extern E cas_power_blocks755(E,E,E,int);
                cas_rewind(c.mem,c.pool);
                y=cas_power_blocks755(p,left(d),x,num(right(d)));
            }
        }
        return y?mul(rat(1,m),subst(y,x,cas_pow_int(x,m))):0;
    }
    if(expanded && polynomial_order(p,x)<num(right(d))) high=true;
    QFrac q;
    if(high) {
        /* A nonzero compressed numerator of degree below r cannot
           cancel any zero of Q^r. At the origin x^(m-1) still leaves
           at least one power of x in the denominator. */
        if(!p || !qf_read(p,x,&q) || qp_zero(&q.p) || q.p.d>=num(right(d)) ||
           !qf_read(left(d),x,&q) || q.q.d) return 0;
        q.q=q.p;
    } else if(!qf_read(g,x,&q) || (!p && isint(q.q.c[0],0))) return 0;
    /* A matching monomial gives a zero log exponent for a linear
       denominator. Keep the exact primitive outside this narrow case. */
    if(!high && ((!p && (op(t)!=NUM || q.q.d>1)) ||
       (p && op(p)==NUM && q.q.d==1 && !isint(q.q.c[0],0) &&
        b->l>=1 && b->h-b->l<1.e-7*b->l))){
        E y=loggrid(x,&q,m,p?m-1:monomial?num(right(t)):t==x,b);
        if(y) return op(t)==NUM?mul(t,y):y;
    }
    if(op(b->lo)!=NUM || op(b->hi)!=NUM) return 0;
    E u=power_edge746(b->lo,m),v=power_edge746(b->hi,m);
    /* For even m and lo<0<hi the image includes zero, even when
       u and v are equal. Check the full image before cancellation. */
    Bounds image={u,v,numeric(u,0,0),numeric(v,0,0)};
    /* Every nonzero root of a QPoly has magnitude > 2^-63 by
       Cauchy's bound on the reversed polynomial. An underflowed
       powered endpoint may therefore be replaced by zero whenever
       only roots matter and the constant coefficient is nonzero. */
    if(((!image.l && b->l) || (!image.h && b->h)) &&
       (!high || isint(q.q.c[0],0))) return 0;
    if(image.l>image.h) image=(Bounds){v,u,image.h,image.l};
    bool turn=!(m%2) && b->l<0 && b->h>0;
    if(turn){ image.lo=zero();image.l=0; }
    CasCheckpoint before_roots=cas_checkpoint();
    int r=has_root(&q.q,&image);
    /* Repeated roots make endpoint sign tests ill-conditioned. The
       square-free part retains every distinct root, including even
       multiplicities. Never infer cancellation from a sign alone. */
    if(r<0 && high && qp_deriv(&q.q,&q.p) && qp_gcd(&q.q,&q.p,&q.q) &&
       q.q.d && qp_div(&q.q,&q.p,&q.q)) r=has_root(&q.q,&image);
    cas_rewind(before_roots.mem,before_roots.pool);
    if(r>0) return fail("Pole in interval");
    if(r<0) return fail("Integral unresolved");
    if(!p) return 0;
    if(high) {
        if(!small) return 0;
        E y=risch_power748(p,d,x,true,true);
        if(!y) return 0;
        scratch_release(before_roots.mem);
        y=retain_expr(before_roots.pool,y);
        if(turn && neg(b->lo)==b->hi) return zero();
        if(op(y)==NEG) { y=left(y); E tmp=u; u=v; v=tmp; }
        bool narrow=b->h-b->l<.001*(fabs(b->h)+fabs(b->l));
        return divide(sub(edge753(y,x,v,narrow),edge753(y,x,u,narrow)),integer(m));
    }
    if(turn && neg(b->lo)==b->hi) return zero();
    if(!isfinite(image.l) || !isfinite(image.h)) return 0;
    E y=cas_definite_checked(g,x,u,v,one());
    return divide(y,integer(m));
}

E cas_power_primitive747(E f,E x) {
    return stride746(f,x,NULL);
}

/* Keep the temporary Rate off each recursive interval frame. */
static __attribute__((noinline)) bool literal_bounds(E lo,E hi) {
    Rate bound;
    return lit_read733(lo,&bound) && lit_read733(hi,&bound);
}

E cas_interval(E f,E x,E lo,E hi) {
    tick();
    /* An identically zero integrand also vanishes on an infinite ray. */
    if(lo==hi || isint(f,0) || (op(f)==REAL && !scalar(f))) return zero();
    Bounds b={lo,hi,numeric(lo,0,0),numeric(hi,0,0)};
    if(isfinite(b.l) && isfinite(b.h) && (contains_kind(f,DIV) ||
       contains_kind(f,EXP)) && !cas_sum_parameters(f,x)){
        extern E cas_fast_peak76(E,E,E,E);
        E quick=cas_fast_peak76(f,x,lo,hi);
        if(quick) return quick;
        extern E cas_moment78(E,E,E,E);
        quick=cas_moment78(f,x,lo,hi);
        if(quick) return quick;
    }
    int cmp=compare(lo,hi,b.l,b.h);
    if(cmp>0 || op(lo)==INF || (op(hi)==NEG && op(left(hi))==INF))
        return neg(cas_interval(f,x,hi,lo));
    E h=op(f)==NEG?left(f):f;
    if(op(h)==DIV && literal_bounds(lo,hi)) {
        CasCheckpoint cp=cas_checkpoint();
        E y=stride746(h,x,&b);
        if(y && h!=f) y=neg(y);
        scratch_release(cp.mem);
        if(y) return retain_expr(cp.pool,y);
        rewind_pool(cp.pool);
    }
    if(contains_kind(f,PSI720)) {
        extern E cas_psi_interval720(E,E,E,E);
        E y=cas_psi_interval720(f,x,lo,hi);
        if(y) return y;
    }
    if(contains_kind(f,ABS) || contains_kind(f,PIECE) ||
       contains_kind(f,MIN_FN) || contains_kind(f,MAX_FN)) {
        extern E cas_clipped628(E,E,E,E);
        CasCheckpoint frame=cas_checkpoint();
        E exact=cas_clipped628(f,x,lo,hi);
        scratch_release(frame.mem);
        if(exact) return retain_expr(frame.pool,exact);
        rewind_pool(frame.pool);
        if(contains_kind(f,ABS)) {
            extern E cas_cut724(E,E,E,E);
            exact=cas_cut724(f,x,lo,hi);
            scratch_release(frame.mem);
            if(op(exact)==DIVERGES) return cas_branch_error(DIVERGES);
            if(exact) return retain_expr(frame.pool,exact);
            rewind_pool(frame.pool);
        }
    }
    if((op(hi)==INF || isint(lo,0)) &&
       (contains_kind(f,LOG) || (op(hi)==INF && isint(lo,0) && contains_kind(f,EXP)))) {
        extern E cas_convergence74(E,E,E,E);
        CasCheckpoint cp=cas_checkpoint();
        E tail=cas_convergence74(f,x,lo,hi);
        scratch_release(cp.mem);
        if(tail) return retain_expr(cp.pool,tail);
        rewind_pool(cp.pool);
    }
    if(op(f)==ADD || op(f)==SUB){
        extern E cas_paired77(E,E,E,E);
        E merged=cas_paired77(f,x,lo,hi);
        if(merged) return merged;
    }
    if(op(f)==ADD && (contains_kind(f,DIV) || contains_kind(f,EXP)) &&
       !cas_sum_parameters(f,x)){
        extern E cas_peak_sum74(E,E,double,double);
        E y=cas_peak_sum74(f,x,b.l,b.h);
        if(y) return y;
    }
    extern bool cas_narrow74(E,E,double,double);
    if(contains_kind(f,DIV) && !cas_sum_parameters(f,x) && cas_narrow74(f,x,b.l,b.h))
        return cas_quad_bounds(f,x,b.l,b.h,lo,hi);
    extern E cas_affine622(E,E,E,E);
    E param=cas_affine622(f,x,lo,hi); if(param) return param;
    param=cas_param_interval(f,x,lo,hi); if(param) return param;
    extern E cas_param_arc(E,E,E,E);
    param=cas_param_arc(f,x,lo,hi); if(param) return param;
    if(contains_kind(f,SQRT) || contains_kind(f,POW) || contains_kind(f,LOG)) {
        extern E cas_arc725(E,E,E,E);
        CasCheckpoint cp=cas_checkpoint();
        E y=cas_arc725(f,x,lo,hi);
        scratch_release(cp.mem);
        if(op(y)==DIVERGES || op(y)==NO_REAL) return cas_branch_error(op(y));
        if(y) return retain_expr(cp.pool,y);
        rewind_pool(cp.pool);
    }
    param=cas_trig_param(f,x,lo,hi); if(param) return param;
    extern E cas_logray620(E,E,E,E);
    param=cas_logray620(f,x,lo,hi); if(param) return param;
    extern E cas_quartic620(E,E,E,E);
    param=cas_quartic620(f,x,lo,hi); if(param) return param;
    extern E cas_waves620(E,E,E,E);
    param=cas_waves620(f,x,lo,hi); if(param) return param;
    extern E cas_finite628(E,E,E,E);
    param=cas_finite628(f,x,lo,hi); if(param) return param;
    if(((op(hi)==INF || (op(lo)==NEG && op(left(lo))==INF)) &&
         contains_kind(f,LOG) && contains_kind(f,POW)) ||
       (isint(lo,0) && op(hi)==INF && (contains_kind(f,EXP) || contains_kind(f,LOG) ||
           contains_kind(f,SINH) || contains_kind(f,COSH) || contains_kind(f,TANH))) ||
       (isfinite(b.l) && isfinite(b.h) && contains_kind(f,POW) && cas_sum_parameters(f,x)) ||
       ((isnan(b.l) || isnan(b.h)) && contains_kind(f,POW) &&
         !contains_kind(lo,INF) && !contains_kind(hi,INF))) {
        extern E cas_mellin718(E,E,E,E);
        CasCheckpoint cp=cas_checkpoint();
        E y=cas_mellin718(f,x,lo,hi);
        if(y && contains_kind(f,LOG) && cas_sum_parameters(f,x)) y=cas_log_domain720(f,x,y);
        scratch_release(cp.mem);
        if(op(y)==DIVERGES || op(y)==NO_REAL) return cas_branch_error(op(y));
        if(y) return retain_expr(cp.pool,y);
        rewind_pool(cp.pool);
    }
    if(isint(lo,0) && op(hi)==INF && contains_kind(f,LOG)){
        extern E cas_log_mellin720(E,E);
        CasCheckpoint cp=cas_checkpoint();
        E y=log_result(f,x,cas_log_mellin720(f,x));
        scratch_release(cp.mem);
        if(op(y)==DIVERGES || op(y)==NO_REAL) return cas_branch_error(op(y));
        if(y) return retain_expr(cp.pool,y);
        rewind_pool(cp.pool);
    }
    if((op(hi)==INF || (op(lo)==NEG && op(left(lo))==INF) ||
       (isint(lo,0) && isint(hi,1))) && (cas_sum_parameters(f,x) ||
       (isint(lo,0) && isint(hi,1) && contains_kind(f,LOG)))) {
        int base=mark();
        param=cas_param_tail(f,x,lo,hi);
        param=log_result(f,x,param);
        if(param) return retain_expr(base,param);
        rewind_pool(base);
    }
    if(contains_kind(f,ABS) || contains_kind(f,EXP) ||
       ((op(hi)==INF || isint(lo,0)) && (contains_kind(f,COS) ||
        contains_kind(f,SIN) || contains_kind(f,LOG)))){
        extern E cas_cut76(E,E,E,E);
        CasCheckpoint cp=cas_checkpoint();
        E y=cas_cut76(f,x,lo,hi);
        if(!y && contains_kind(f,ABS)){
            extern E cas_abs_power78(E,E,E,E);
            cas_rewind(cp.mem,cp.pool);
            y=cas_abs_power78(f,x,lo,hi);
        }
        scratch_release(cp.mem);
        if(op(y)==DIVERGES || op(y)==NO_REAL) return cas_branch_error(op(y));
        if(y) return retain_expr(cp.pool,y);
        rewind_pool(cp.pool);
    }
    bool pending=isnan(b.l) || isnan(b.h);
    if(pending && ((isnan(b.l) && !contains_kind(lo,VAR)) ||
       (isnan(b.h) && !contains_kind(hi,VAR)))) return fail("Need real bounds");
    if(contains_kind(f,SIN) || contains_kind(f,COS)) {
        E y=cas_fresnel620(f,x,lo,hi);
        if(op(y)==DIVERGES) return cas_branch_error(DIVERGES);
        if(y) return y;
    }
    if(!pending && op(f)==DIV && op(right(f))==POW && isint(lo,0)
       && isfinite(b.h) && cas_exact_den(right(right(f)))==1
       && num(right(right(f)))>=10) {
        extern E cas_pull_power711(E,E,E,E);
        E v=cas_pull_power711(f,x,lo,hi);
        if(v) return v;
    }
    if(!pending && op(f)==DIV && cas_sum_parameters(f,x)){
        extern E cas_param_holes77(E,E,E,E);
        CasCheckpoint cp=cas_checkpoint();
        E y=cas_param_holes77(f,x,lo,hi);
        scratch_release(cp.mem);
        if(y) return retain_expr(cp.pool,y);
        rewind_pool(cp.pool);
    }
    if(pending || cas_sum_parameters(f,x)) {
        CasCheckpoint frame=cas_checkpoint();
        extern E cas_interval619(E,E,E,E);
        E y=cas_interval619(f,x,lo,hi);
        if(!y) {
            extern E cas_rad_interval626(E,E,E,E);
            cas_rewind(frame.mem,frame.pool);
            y=cas_rad_interval626(f,x,lo,hi);
        }
        scratch_release(frame.mem);
        if(y) {
            if((contains_kind(lo,VAR) || contains_kind(hi,VAR)) && !contains_kind(lo,INF) && !contains_kind(hi,INF) &&
               (contains_kind(y,DIVERGES) || contains_kind(y,NO_REAL)))
                y=zero_width(y,node(EQ,lo,hi));
            if(op(y)==DIVERGES || op(y)==NO_REAL) return cas_branch_error(op(y));
            return retain_expr(frame.pool,y);
        }
        rewind_pool(frame.pool);
    }
    E lifted=split_piece(f,x);
    if(lifted) {
        /* Dropping a point condition may expose a raw nested piece.
           Normalize it again before treating it as x < cut. */
        if(op(lifted)!=PIECE || op(left(lifted))!=LT || left(left(lifted))!=x ||
           depends(right(left(lifted)),x)) return cas_interval(lifted,x,lo,hi);
        E c=right(left(lifted)),a=left(right(lifted)),d=right(right(lifted));
        double cut=numeric(c,0,0);
        if(isnan(cut) && !contains_kind(c,VAR)) return fail("Need numeric cut");
        if(isnan(cut) || pending) return moving_cut(a,d,x,c,lo,hi);
        if(compare(hi,c,b.h,cut)<=0) return cas_interval(a,x,lo,hi);
        if(compare(lo,c,b.l,cut)>=0) return cas_interval(d,x,lo,hi);
        if(isfinite(cut)) return add(cas_interval(a,x,lo,c),cas_interval(d,x,c,hi));
        return fail("Need numeric cut");
    }
    bool ray=op(hi)==INF || (op(lo)==NEG && op(left(lo))==INF);
    if(pending && ray && !cas_sum_parameters(f,x)) {
        CasCheckpoint frame=cas_checkpoint();
        QFrac r;
        if(qf_read(f,x,&r) && r.q.d>=r.p.d+2) {
            QPoly q=r.q;
            if(!has_root(&q,&(Bounds){0,0,-INFINITY,INFINITY})) {
                extern E cas_rational_ray618(const QFrac *,E,E,E);
                E y=cas_rational_ray618(&r,x,lo,hi);
                if(y) { scratch_release(frame.mem); return retain_expr(frame.pool,y); }
            }
        }
        cas_rewind(frame.mem,frame.pool);
    }
    if((pending || (cas_sum_parameters(f,x) && contains_kind(f,VAR))) &&
       unknown_pole(f,x,pending)) {
        /* A certified improper moment can carry an explicit parameter
           denominator, e.g. pi/abs(a) for 1/(x^2+a^2). */
        if(pending && !ray) {
            extern E cas_moving_rational710(E,E,E,E);
            extern E cas_moving_path711(E,E,E,E);
            E y=cas_moving_rational710(f,x,lo,hi);
            extern E cas_pull_power711(E,E,E,E);
            if(!y) y=cas_pull_power711(f,x,lo,hi);
            if(!y) y=cas_moving_path711(f,x,lo,hi);
            if(op(y)==DIVERGES) return cas_branch_error(DIVERGES);
            if(y) return y;
        }
        if(!ray) {
            extern E cas_moving_quad711(E,E,E,E);
            E y=cas_moving_quad711(f,x,lo,hi);
            if(op(y)==DIVERGES || op(y)==NO_REAL) return cas_branch_error(op(y));
            if(y) return y;
        }
        E exact=special_definite(f,x,lo,hi);
        return exact?exact:fail("Check interval");
    }
    if(!cmp) return definite(f,x,lo,hi);
    if(op(lo)==NUM && op(hi)==NUM && b.h-b.l<=1e-6*fmax(fabs(b.h),fabs(b.l))) {
        /* A large scale can push even linear coefficients beyond the
           rational field. Pull it out before forming a primitive. */
        if(op(f)==MUL && (op(left(f))==NUM || op(left(f))==WIDE) &&
           contains_kind(right(f),ABS))
            return mul(left(f),cas_interval(right(f),x,lo,hi));
        CasCheckpoint check_s=cas_checkpoint();
        int s=check_s.pool,m=check_s.mem;
        E v=narrow(f,x,lo,hi);
        scratch_release(m);
        if(v) return retain_expr(s,v);
        rewind_pool(s);
    }
    if(!pending) {
        extern E cas_improper_finite618(E,E,E,E);
        extern E cas_improper_tail618(E,E,E,E);
        extern E cas_improper_osc618(E,E,E,E);
        CasCheckpoint frame=cas_checkpoint();
        E y=0;
        if(!ray) y=cas_improper_finite618(f,x,lo,hi);
        else if(contains_kind(f,SIN) || contains_kind(f,COS))
            y=cas_improper_osc618(f,x,lo,hi);
        else y=cas_improper_tail618(f,x,lo,hi);
        if(!y && ray) {
            extern E cas_ray619(E,E,E,E);
            cas_rewind(frame.mem,frame.pool);
            y=cas_ray619(f,x,lo,hi);
            if(!y && (contains_kind(f,SIN) || contains_kind(f,COS) || contains_kind(f,EXP))) {
                cas_rewind(frame.mem,frame.pool);
                y=cas_ray726(f,x,lo,hi,false);
            }
            if(!y && isint(lo,0) && op(hi)==INF && contains_kind(f,LOG)) {
                extern E cas_log_weights619(E,E);
                cas_rewind(frame.mem,frame.pool);
                y=cas_log_weights619(f,x);
            }
        }
        scratch_release(frame.mem);
        if(y) return retain_expr(frame.pool,y);
        rewind_pool(frame.pool);
    }
    E checked=cas_power_interval(f,x,lo,hi,false);
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,space=check_saved.mem;
    /* The cut can itself be a radical endpoint. Normalize the sign
       on each open cell before testing denominators there. */
    if(!checked && isfinite(b.l) && isfinite(b.h)) {
        E cells=cas_signed_cells(f,x);
        if(cells && cells!=f) {
            scratch_release(space);
            return cas_interval(cells,x,lo,hi);
        }
        if(contains_kind(f,ABS) &&
           ((op(lo)!=NUM && cas_cut_pole(f,x,zero(),lo)) ||
            (op(hi)!=NUM && cas_cut_pole(f,x,zero(),hi)))) fail("Pole in interval");
    }
    if(!checked && !algebraic(f,x,&b,NULL)) {
        if(op(f)==ADD || op(f)==SUB) sum_poles(f,x,&b);
        transformed(f,x,&b);
    }
    cas_rewind(space,saved);
    if(b.l==b.h) return fail("Integral unresolved");
    E v=sign_integral(f,x,&b);
    if(!v) v=cas_bound_moment(f,x,lo,hi);
    if(v) return v;
    rewind_pool(saved);
    if(!pending && (ray || isint(lo,0)) && contains_kind(f,LOG)) {
        extern E cas_log_ray618(E,E,E,E);
        v=cas_log_ray618(f,x,lo,hi);
        scratch_release(space);
        if(v) return retain_expr(saved,v);
        rewind_pool(saved);
    }
    if(ray && !pending) {
        extern E cas_rational_ray618(const QFrac *,E,E,E);
        extern E cas_radical_ray618(E,E,E,E);
        v=special_definite(f,x,lo,hi);
        if(v) return v;
        cas_rewind(space,saved);
        if(!cas_sum_parameters(f,x)) {
            if(contains_kind(f,SQRT) || contains_kind(f,POW))
                v=cas_radical_ray618(f,x,lo,hi);
            if(!v) {
                QFrac q;
                if(qf_read(f,x,&q) && q.p.d+2<=q.q.d) {
                    QPoly den=q.q;
                    if(!has_root(&den,&b)) v=cas_rational_ray618(&q,x,lo,hi);
                }
            }
            scratch_release(space);
            if(v) return retain_expr(saved,v);
            rewind_pool(saved);
        }
    }
    return cas_definite_checked(f,x,lo,hi,checked);
}


/* A local primitive can carry a sign as |P|/P (or sqrt(P^2 D)/P)
   even when its integrand is regular at P=0. Its two finite values
   across the cut can differ. Detect these variable denominators
   before subtracting endpoint values of an unjoined primitive. */
static bool suspect_divisor(E f,E x,const Bounds *b,QFrac *q) {
    if(op(f)<ADD) return false;
    tick();
    E a=left(f),c=right(f),d=0;
    if(op(f)==DIV) d=c;
    if(op(f)==POW && cas_exact_num(c)<0) d=a;
    while(d && (op(d)==SQRT || op(d)==ABS ||
                (op(d)==POW && cas_exact_num(right(d))>0))) d=left(d);
    if(d && depends(d,x) && qf_read(d,x,q) && q->p.d && has_root(&q->p,b)!=0)
        return true;
    return suspect_divisor(a,x,b,q) || (c && suspect_divisor(c,x,b,q));
}
bool cas_local_jump(E y,E x,E lo,E hi) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Bounds b={lo,hi,numeric(lo,0,0),numeric(hi,0,0)};
    QFrac *q=scratch_try(sizeof *q);
    bool risk=!q || suspect_divisor(y,x,&b,q);
    cas_rewind(mem,saved);
    return risk;
}

/* A branch guard is a pair of lists. Check the active open cells
   separately, ignoring isolated values (removable holes). */
static bool bad_base(E a,E x,E lo,E hi) {
    QFrac *b=scratch_try(sizeof *b);
    QPoly *w=scratch_try(3*sizeof *w);
    if(!b || !w || !qf_read(a,x,b) || qp_zero(&b->p) ||
       !qp_mul(w,&b->p,&b->q) || !qp_desquare(w,w+1) ||
       !qp_scale(w,integer(-1))) return false;
    qp_set(w+1,neg(lo)); w[1].d=1; w[1].c[1]=one();
    qp_set(w+2,hi); w[2].d=1; w[2].c[1]=integer(-1);
    const QPoly *q[]={w,w+1,w+2};
    return qp_common_interval(q,3)==1;
}

void cas_root_domains(E roots,E x,E lo,E hi) {
    if(!roots || op(lo)!=NUM || op(hi)!=NUM || lo==hi) return;
    if(risch_cut_compare(lo,hi)>0) { E t=lo;lo=hi;hi=t; }
    for(;roots;roots=right(roots)) {
        tick();
        E r=left(roots);
        if(op(r)==PIECE && (!left(right(r)) || op(left(right(r)))==LIST)) {
            E c=left(r),a=left(right(r)),b=right(right(r));
            int k=op(c);
            if(k<EQ || k>NE) continue;
            bool rev=right(c)==x;
            E u=rev?left(c):right(c);
            if((!rev && left(c)!=x) || op(u)!=NUM) continue;
            if(k==EQ || k==NE) {
                cas_root_domains(k==EQ?b:a,x,lo,hi);
                continue;
            }
            if(rev!=(k==GT || k==GE)) { E t=a; a=b; b=t; }
            if(risch_cut_compare(u,lo)<=0) cas_root_domains(b,x,lo,hi);
            else if(risch_cut_compare(u,hi)>=0) cas_root_domains(a,x,lo,hi);
            else {
                cas_root_domains(a,x,lo,u);
                cas_root_domains(b,x,u,hi);
            }
        } else {
            CasCheckpoint check_s=cas_checkpoint();
            int s=check_s.pool,m=check_s.mem;
            bool bad=bad_base(r,x,lo,hi);
            cas_rewind(m,s);
            if(bad) fail("Outside real domain");
        }
    }
}
