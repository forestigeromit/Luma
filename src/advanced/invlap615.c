/* One-sided inverse Laplace transform from 0-. Polynomial powers
   represent impulses at the origin, regular terms are for t>=0. */
#include "qfield.h"
extern int rational_factor(const E *,int,E *);
static E one(void) { return integer(1); }
static E zero(void) { return integer(0); }
typedef struct { E a,b; int count; } Pole;

/* For a quadratic h=z^2+b, z=s-a, use the two components of
   Q (z+u)^j / h^j in the algebra u^2=-b as matching columns.
   Their inverse transforms before multiplication by Q are
   exp(a*t) t^(j-1)/(j-1)! times cos(wt), sin(wt)/w for b=w^2,
   or cosh(wt), sinh(wt)/w for b=-w^2. This keeps a repeated
   conjugate pair real and avoids nested recurrences on output. */
static E proper(const QFrac *r,E t) {
    int n=r->q.d,j=0,np=0;
    E (*cols)[n+1]=scratch(n*(n+1)*sizeof(E)),*coef=scratch(n*sizeof(E));
    Pole *p=scratch(n*sizeof *p);
    QPoly *v=scratch(5*sizeof *v),*h=v+1,*g=h+1,*w=g+1,*q=w+1;
    *v=r->q;
    while(v->d) {
        h->d=rational_factor(v->c,v->d,h->c);
        if(!h->d || !qp_scale(h,divide(one(),h->c[h->d]))) return 0;
        E a=neg(h->c[h->d-1]),b=0;
        if(h->d==2) {
            a=divide(a,integer(2));
            b=cas_sub_mul(h->c[0],a,a);
            if(op(b)!=NUM || isint(b,0)) return 0;
        }
        *g=r->q;
        qp_set(w,zero());
        int first=j;
        while(qp_div(v,v,h)) {
            if(!qp_div(g,g,h)) return 0;
            if(b) {
                if(!qp_div(w,w,h)) return 0;
                *q=*g;
                if(!qp_scale(g,neg(a)) || !qp_addmul(g,q,1,one()) ||
                   !qp_addmul(g,w,0,neg(b)) || !qp_addmul(q,w,1,one()) ||
                   !qp_addmul(q,w,0,neg(a))) return 0;
                *w=*q;
            }
            for(int i=0;i<n;i++) {
                cols[i][j]=qp_at(g,i);
                if(b) cols[i][j+1]=qp_at(w,i);
            }
            j+=h->d;
        }
        if(j==first) return 0;
        p[np++]=(Pole){a,b,j};
    }
    for(int i=0;i<n;i++) cols[i][n]=qp_at(&r->p,i);
    if(exact_solve(&cols[0][0],n,n,coef)!=1) return 0;
    E y=zero();
    j=0;
    for(int i=0;i<np;i++) {
        E a=p[i].a,b=p[i].b,c=zero(),d=zero();
        for(int k=0;j<p[i].count;k++) {
            E term=divide(cas_pow_int(t,k),unary(FACT,integer(k)));
            c=add(c,mul(coef[j++],term));
            if(b) d=add(d,mul(coef[j++],term));
        }
        if(b) {
            bool osc=num(b)>0;
            E freq=unary(SQRT,osc?b:neg(b)),phase=mul(freq,t);
            c=add(mul(c,unary(osc?COS:COSH,phase)),
                  mul(divide(d,freq),unary(osc?SIN:SINH,phase)));
        }
        y=cas_add_mul(y,unary(EXP,mul(a,t)),c);
    }
    return y;
}
static E rational(QFrac *r,E t,bool delayed) {
    QPoly q;
    if(!qp_divrem(&r->p,&r->q,&q)) return 0;
    E y=zero();
    for(int i=0;i<=q.d;i++) if(!isint(q.c[i],0))
        y=add(y,mul(q.c[i],cas_signal(DIRAC,t,integer(i))));
    if(!r->q.d) return y;
    E z=proper(r,t);
    if(!z) return 0;
    return add(y,delayed?mul(cas_signal(STEP,t,0),z):z);
}
/* (a*s+b)^(-p), including shifted fractional powers. Preserve
   the principal branch by requiring positive a for noninteger p. */
static int direction(E e) {
    if(op(e)!=REAL) return cas_strict_sign(e);
    double r=scalar(e);
    return (r>0)-(r<0);
}
static E affine(E f,E s,E t,bool delayed) {
    E p=integer(-1),n=one();
    /* L[1/sqrt(t)] is printed as sqrt(pi/s). Split only a
       strictly positive constant on the principal real branch. */
    if(op(f)==SQRT && op(left(f))==DIV && direction(left(left(f)))>0) {
        n=unary(SQRT,left(left(f)));
        f=right(left(f)); p=rat(1,2);
        if(polynomial_order(f,s)!=1) return 0;
    } else if(op(f)==DIV) {
        n=left(f);
        if((unsigned)polynomial_order(n,s)>1) return 0;
        f=right(f); p=one();
    }
    if(op(f)==SQRT) { p=divide(p,integer(2)); f=left(f); }
    else if(op(f)==POW) { p=mul(p,right(f)); f=left(f); }
    if(cas_exact_num(p)<=0 || polynomial_order(f,s)!=1) return 0;
    E a=diff(f,s),b=subst(f,s,zero()),slope=diff(n,s);
    int sign=direction(a);
    if(!sign || (sign<0 && den(p)!=1) || (num(p)<den(p) && !isint(slope,0))) return 0;
    E z=neg(divide(b,a)),k=sub(p,one());
    E y=mul(subst(n,s,z),power(t,k)),d=zero();
    /* Applying an affine numerator differentiates the causal kernel;
       for p=1 its jump at the origin contributes an impulse. */
    if(!isint(slope,0)) {
        if(isint(k,0)) d=mul(divide(slope,a),cas_signal(DIRAC,t,zero()));
        else y=add(y,mul(mul(k,slope),power(t,sub(k,one()))));
    }
    y=divide(mul(unary(EXP,mul(z,t)),y),mul(power(a,p),special_apply(GAMMA_FN,p)));
    if(delayed) y=den(p)==1?mul(cas_signal(STEP,t,0),y):piece(node(LT,t,zero()),zero(),y);
    return add(d,y);
}

/* A parameter frequency need not be nonzero. Supply the removable
   value sin(w*t)/w=t when w=0, likewise for the hyperbolic case. */
static E tone(E f,E s,E t,E c) {
    if(op(f)!=DIV) return 0;
    E num=left(f),d=right(f),u=left(d),v=right(d);
    if(op(d)==MUL && (unsigned)polynomial_order(num,s)<=1 &&
       polynomial_order(u,s)==1 && polynomial_order(v,s)==1 &&
       isint(diff(u,s),1) && isint(diff(v,s),1)) {
        /* A variable pole can coincide with the other pole. */
        E a=neg(subst(u,s,zero())),b=neg(subst(v,s,zero())),gap=sub(a,b);
        E m=subst(num,s,a),e=unary(EXP,mul(a,t));
        E common=mul(e,add(diff(num,s),mul(m,t)));
        if(isint(gap,0)) return mul(c,common);
        E n=mul(subst(num,s,b),unary(EXP,mul(b,t)));
        E y=divide(sub(mul(m,e),n),gap);
        return mul(c,piece(node(EQ,gap,zero()),common,y));
    }
    bool sine=op(d)==ADD;
    if(!sine && op(d)!=SUB) return 0;
    if(sine && depends(v,s)) { E z=u; u=v; v=z; }
    if(op(u)!=POW || !isint(right(u),2) || depends(v,s) || polynomial_order(left(u),s)!=1 || !isint(diff(left(u),s),1) ||
       (unsigned)polynomial_order(num,s)>1) return 0;
    E w;
    if(op(v)==POW && isint(right(v),2)) w=left(v);
    else if(cas_strict_sign(v)==1 || (op(v)==REAL && scalar(v)>0)) w=unary(SQRT,v);
    else return 0;
    E a=neg(subst(left(u),s,zero())),phase=mul(w,t);
    E y=mul(mul(c,diff(num,s)),unary(sine?COS:COSH,phase));
    E b=mul(c,subst(num,s,a));
    if(!isint(b,0)) {
        E z=mul(divide(b,w),unary(sine?SIN:SINH,phase));
        if(b!=w && !cas_strict_sign(w)) z=piece(node(EQ,w,zero()),mul(b,t),z);
        y=add(y,z);
    }
    return mul(unary(EXP,mul(a,t)),y);
}

/* Complete the square h=(s-a)^2+v.  C and S are the inverse
   transforms of z/h and 1/h, z=s-a, without exp(a*t).
   For the double pole use L^-1(1/h^2)=(S-t*C)/(2v).
   At v=0 the same fraction has the finite limit t^3/6. */
static E mode_pair(E t,E v,E p,E q,E r,bool twice,int sign) {
    E u=sign?unary(SQRT,sign>0?v:neg(v)):0;
    E arg=sign?mul(u,t):0;
    E C=sign?unary(sign>0?COS:COSH,arg):one();
    E S=sign?divide(unary(sign>0?SIN:SINH,arg),u):t;
    if(!twice) return add(mul(q,C),mul(r,S));
    E first=add(mul(p,mul(t,C)),mul(divide(q,integer(2)),mul(t,S)));
    E last=sign?divide(cas_sub_mul(S,t,C),mul(integer(2),v)):
                divide(cas_pow_int(t,3),integer(6));
    extern E ray_note(E,E,E,E,int);
    if(sign) last=ray_note(last,t,v,one(),-5);
    return cas_add_mul(first,sign?add(r,mul(p,v)):r,last);
}
static E quadratic_pair(E f,E s,E t,E c) {
    if(op(f)!=DIV) return 0;
    E u=left(f),d=right(f);
    bool twice=op(d)==POW && isint(right(d),2);
    if(twice) d=left(d);
    if(polynomial_order(d,s)!=2 || (unsigned)polynomial_order(u,s)>(twice?2u:1u) ||
       contains_kind(d,IMAG)) return 0;
    E two=integer(2),l=diff(d,s),k=divide(diff(l,s),two);
    if(!direction(k)) return 0;
    u=mul(c,u);
    E a=neg(divide(subst(l,s,zero()),mul(two,k))),v=divide(subst(d,s,a),k);
    E p=twice?divide(diff(diff(u,s),s),two):zero();
    E q=subst(diff(u,s),s,a),r=subst(u,s,a);
    /* A known square can make the apparent zero-frequency
       singularity removable without a piecewise answer. */
    if(twice && op(v)==POW && isint(right(v),2) && isint(cas_add_mul(r,p,v),0)) {
        E w=left(v);
        if(isint(q,0) || q==mul(two,w) || q==mul(w,two)) {
            E phase=mul(w,t),amp=isint(q,0)?zero():one();
            E z=add(mul(p,unary(COS,phase)),mul(amp,unary(SIN,phase)));
            return divide(mul(unary(EXP,mul(a,t)),mul(t,z)),mul(k,k));
        }
    }
    int sign=direction(v);
    E y=mode_pair(t,v,p,q,r,twice,sign);
    if(!sign && op(v)!=REAL && !isint(v,0)) {
        E pos=mode_pair(t,v,p,q,r,twice,1);
        E negv=mode_pair(t,v,p,q,r,twice,-1);
        y=piece(node(EQ,v,zero()),y,piece(node(GT,v,zero()),pos,negv));
    }
    return divide(mul(unary(EXP,mul(a,t)),y),twice?mul(k,k):k);
}

/* Remove only affine exponential factors from products and quotients.
   The sum of the delays must be provably nonnegative. */
static E strip(E f,E s,E *a,E *c,bool inv) {
    tick();
    E u=left(f),v=right(f);
    int k=op(f);
    if(k==MUL || k==DIV) {
        E b=strip(u,s,a,c,inv);
        E d=strip(v,s,a,c,inv^(k==DIV));
        if(!inv) {
            if(k==MUL && (op(d)==ADD || op(d)==SUB) && contains_kind(d,EXP))
                { E z=b; b=d; d=z; }
            if((op(b)==ADD || op(b)==SUB) && contains_kind(b,EXP))
                return node(op(b),node(k,left(b),d),node(k,right(b),d));
        }
        return binary(k,b,d);
    }
    if(k==NEG) return neg(strip(u,s,a,c,inv));
    if(!depends(f,s)) {
        *c=inv?divide(*c,f):mul(*c,f);
        return one();
    }
    if(k==EXP && polynomial_order(u,s)==1) {
        E rate=diff(u,s);
        *a=inv?add(*a,rate):sub(*a,rate);
        E gain=unary(EXP,subst(u,s,zero()));
        *c=inv?divide(*c,gain):mul(*c,gain);
        return one();
    }
    return f;
}
static __attribute__((noinline)) E kernel(E f,E s,E t,E c,bool delayed) {
    E y=affine(f,s,t,delayed);
    if(y) return mul(c,y);
    QFrac r;
    if(qf_read(f,s,&r)) {
        y=rational(&r,t,delayed);
        return y?mul(c,y):0;
    }
    y=tone(f,s,t,c);
    if(!y) y=quadratic_pair(f,s,t,c);
    return y && delayed?mul(cas_signal(STEP,t,0),y):y;
}

static E invert(E f,E s,E t,E delay) {
    tick();
    E c=one();
    if(isint(delay,0) && (contains_kind(f,ATAN) || contains_kind(f,EINT))) {
        extern E cas_invlap623(E,E,E);
        CasCheckpoint saved=cas_checkpoint();
        E v=cas_invlap623(f,s,t);
        scratch_release(saved.mem);
        if(v) return retain_expr(saved.pool,v);
        rewind_pool(saved.pool);
    }
    f=strip(f,s,&delay,&c,false);
    if(op(f)==NEG) { c=neg(c); f=left(f); }
    int k=op(f);
    if(k==ADD || k==SUB) {
        E a=invert(left(f),s,t,delay),b=invert(right(f),s,t,delay);
        return mul(c,binary(k,a,b));
    }
    bool shifted=!isint(delay,0);
    if(shifted && cas_strict_sign(delay)!=1 && !(op(delay)==REAL && scalar(delay)>=0)) return fail("Need delay >= 0");
    int mem=scratch_mark();
    E y=kernel(f,s,sub(t,delay),c,shifted);
    scratch_release(mem);
    return y?y:fail("Inverse unresolved");
}

E cas_ilaplace(E f,E s,E t) {
    if(op(s)!=VAR || op(t)!=VAR || s==t || depends(f,t) || !cas_scalar_input(f) ||
       contains_kind(f,INF) || cas_has_signal(f)) return fail("Need F(s),s,t");
    return invert(f,s,t,zero());
}
