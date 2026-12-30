/* Polynomial logarithms with a common differential. Let t=log|U| and
   H=A U^a/(dt/dx). Check D log H=lambda and D log V_i=c_i exactly
   in Q(x), D=d/dt. Translating each original log V_i by c_i s gives
       P(s)=sum p_j s^j,  D p_j=(j+1)p_(j+1).
   Apply the finite inverse of D+lambda to P(0). At resonance H is
   constant and an antiderivative is H sum p_j (-1)^j t^(j+1)/(j+1).
   No need to split a logarithm or choose new branches. */
#include "qfield.h"
#include "wave.h"

enum { MAXDEG=10, ARGS=5 };
typedef struct {
    E x,u,a,A,f[MAXDEG],p[MAXDEG+1];
    int n,d,m,fuel;
    bool bare;
    const QPoly *sign[ARGS];
    QFrac dt,v,r;
} LogPoly;
static E one(void) { return integer(1); }
static E zero(void) { return integer(0); }
static bool whole(E e) { return cas_exact_den(e)==1; }

static bool split(LogPoly *s,E f,bool inv) {
    if(--s->fuel<0) return false;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==NEG) { s->A=neg(s->A); return split(s,a,inv); }
    if(k==MUL || k==DIV)
        return split(s,a,inv) && split(s,b,inv^(k==DIV));
    if(!s->u && (k==POW || k==SQRT) && (!s->bare || (b && cas_sum_parameters(b,s->x))) &&
       !depends(b,s->x) &&
       depends(a,s->x) && !contains_kind(a,LOG)) {
        s->u=a;
        s->a=k==SQRT?rat(1,2):b;
        if(inv) s->a=neg(s->a);
    } else if(contains_kind(f,LOG) && depends(f,s->x)) {
        if(inv || s->n==MAXDEG) return false;
        s->f[s->n++]=f;
    } else s->A=node(inv?DIV:MUL,s->A,f);
    return true;
}
static bool positive(LogPoly *s) {
    if(s->m>=ARGS) return false;
    QPoly *p=scratch_try(sizeof *p);
    if(!p || !qp_mul(p,&s->v.p,&s->v.q)) return false;
    s->sign[s->m++]=p;
    return true;
}
static E rate(LogPoly *s) {
    QFrac *r=&s->r;
    if(!qf_deriv(r,&s->v) || !qf_op(r,DIV,r,&s->v) ||
       !qf_op(r,DIV,r,&s->dt) || r->p.d || r->q.d) return 0;
    return r->p.c[0];
}
static E slope(LogPoly *s,E g) {
    tick();
    CasView view_g=cas_view(g);
    int k=view_g.kind;
    E a=view_g.x,b=view_g.y;
    if(--s->fuel<0) return 0;
    if(k==SQRT || (k==POW && cas_exact_den(b)>1)) {
        E c=slope(s,a);
        return c?mul(c,b?b:rat(1,2)):0;
    }
    if(k==MUL && cas_exact_num(a)>0) return slope(s,b);
    if(qf_read(k==ABS?a:g,s->x,&s->v) && !qp_zero(&s->v.p)) {
        if(k!=ABS && !positive(s)) return 0;
        return rate(s);
    }
    if(k==MUL || k==DIV) {
        E l=slope(s,a),h=l?slope(s,b):0;
        if(h) return binary(k==MUL?ADD:SUB,l,h);
    }
    return 0;
}
static E linear(LogPoly *s,E f) {
    if(--s->fuel<0) return 0;
    if(!depends(f,s->x)) return zero();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==LOG) return slope(s,a);
    if(k==NEG) {
        E c=linear(s,a);
        return c?neg(c):0;
    }
    if(k==ADD || k==SUB) {
        E l=linear(s,a),h=l?linear(s,b):0;
        return h?binary(k,l,h):0;
    }
    if(k==MUL && !depends(a,s->x)) { E v=a; a=b; b=v; }
    if((k==MUL || k==DIV) && !depends(b,s->x)) {
        E c=linear(s,a);
        return c?binary(k,c,b):0;
    }
    return 0;
}
static bool factor(LogPoly *s,E f) {
    /* A constant added to a power changes the order-zero
       coefficient alone, before multiplying later factors. */
    if(!s->d && op(f)==ADD) {
        E a=left(f),b=right(f);
        if(depends(a,s->x)) { E tmp=a; a=b; b=tmp; }
        if(!depends(a,s->x) && op(b)==POW) {
            if(!factor(s,b)) return false;
            s->p[0]=f;
            return true;
        }
    }
    int n=1;
    if(op(f)==POW) {
        if(!whole(right(f))) return false;
        n=num(right(f));
        f=left(f);
    }
    if(n<=0 || n>MAXDEG-s->d) return false;
    E c=linear(s,f);
    if(!c) return false;
    /* Use a compact binomial for a single power. */
    if(!s->d) {
        E v=one();
        for(int j=0;j<=n;j++) {
            s->p[j]=mul(v,cas_pow_int(f,n-j));
            if(j<n) v=mul(v,mul(c,rat(n-j,j+1)));
        }
        s->d=n;
    } else while(n--) {
        s->p[s->d+1]=zero();
        for(int j=++s->d;j>0;j--) s->p[j]=add(mul(f,s->p[j]),mul(c,s->p[j-1]));
        s->p[0]=mul(f,s->p[0]);
    }
    return true;
}
/* Without an explicit power, a translated argument such as 3*x+1
   can supply a better coordinate than x. Only its rational part
   is needed since the derivative and sign checks run independently. */
static E coordinate(E e,E x) {
    CasView view_e=cas_view(e);
    int k=view_e.kind;
    E a=view_e.x,b=view_e.y;
    if(k==LOG && depends(a,x)) {
        if(op(a)==MUL && op(left(a))==NUM) a=right(a);
        if(op(a)==SQRT || op(a)==ABS || op(a)==POW) a=left(a);
        return depends(a,x)?a:0;
    }
    if(k<ADD || k>NEG) return 0;
    E u=coordinate(a,x);
    return u || !b?u:coordinate(b,x);
}
static E run(LogPoly *s,E f) {
    /* In a bare parameter power product, reserve U for that power.
       Earlier integer powers are part of the rational multiplier. */
    s->bare=!contains_kind(f,LOG);
    if(!split(s,f,false)) return 0;
    if(!s->n) {
        if(!s->u || !cas_sum_parameters(s->a,s->x)) return 0;
        s->p[0]=one();
    }
    if(!s->u) {
        s->u=coordinate(s->f[0],s->x);
        if(!s->u) return 0;
        s->a=zero();
    }
    if(!qf_read(s->u,s->x,&s->v) || (!whole(s->a) && !positive(s)) ||
       !qf_deriv(&s->dt,&s->v) || qp_zero(&s->dt.p)) return 0;
    E du=(!s->dt.p.d && !s->dt.q.d)?s->dt.p.c[0]:0;
    if(!qf_op(&s->dt,DIV,&s->dt,&s->v) || !qf_read(s->A,s->x,&s->v)) return 0;
    E c=du && !s->v.p.d && !s->v.q.d?divide(s->v.p.c[0],du):0;
    if(!qf_op(&s->v,DIV,&s->v,&s->dt)) return 0;
    E b=rate(s);
    if(!b) return 0;
    if(!c && s->bare && isint(b,1))
        c=qf_proportion(s->A,diff(s->u,s->x),s->x);
    E h=qf_expr(&s->v,s->x),lambda=add(s->a,b);
    for(int i=0;i<s->n;i++) if(!factor(s,s->f[i])) return 0;
    if(s->m && qp_common_interval(s->sign,s->m)!=1) return 0;
    E y=zero(),v=0;
    if(!cas_strict_sign(lambda)) {
        v=zero();
        E t=cas_log_abs(s->u);
        for(int j=s->d;j>=0;j--) {
            E w=divide(s->p[j],integer(j+1));
            v=cas_add_mul(w,neg(t),v);
        }
        v=mul(t,v);
        if(c) v=mul(c,v);
        else v=mul(mul(h,power(s->u,neg(b))),v);
        if(isint(lambda,0)) return v;
    }
    for(int j=s->d;j>=0;j--)
        y=divide(sub(s->p[j],cas_scale(j+1,y)),lambda);
    E gain=c?mul(c,power(s->u,lambda)):mul(h,power(s->u,s->a));
    y=s->bare?divide(gain,lambda):mul(gain,y);
    if(!v) return y;
    E test=op(s->a)==NEG?node(EQ,left(s->a),b):node(EQ,s->a,neg(b));
    return piece(test,v,y);
}
E risch_log610(E f,E x) {
    if((!contains_kind(f,LOG) && (!contains_kind(f,POW) || !cas_sum_parameters(f,x))) ||
       contains_kind(f,REAL) || contains_kind(f,IMAG) || contains_kind(f,INF) ||
       contains_kind(f,PIECE) || contains_kind(f,LIST)) return 0;
    LogPoly *s=scratch_try(sizeof *s);
    if(!s) return 0;
    memset(s,0,sizeof *s);
    s->x=x; s->A=one(); s->fuel=172;
    E y=run(s,f);
    /* A nonrational U can itself be the coordinate. Require its
       exact differential and eliminate x before restarting in U. */
    E u=s->u;
    if(!y && op(u)>=SIN && op(u)<=EXP && qf_read(left(u),x,&s->v)) {
        E t=var('#');
        extern E risch_cancel_factor_product(E,E);
        E h=depends(f,t)?0:risch_cancel_factor_product(f,diff(u,x));
        E g=h?subst(h,u,t):0;
        if(g && !depends(g,x)) {
            memset(s,0,sizeof *s);
            s->x=t; s->A=one(); s->fuel=172;
            y=run(s,g);
            if(!y) {
                bool ignored=false;
                extern E risch_logode69(E,E,bool *);
                y=risch_logode69(g,t,&ignored);
            }
            if(y) y=subst(y,t,u);
        }
    }
    return y && !contains_kind(y,REAL)?y:0;
}

/* For a positive rational r, log(r) = sum v_p(r) log p. The
   proposal drops all these logarithms. Accept only a formal identity
   of polynomials after expansion in the generators log p and the
   original parameters. Do not infer independence from a failure. */
typedef struct { E g[QF_DIM],x; int n,budget; bool log_den; } Basis;
static __attribute__((noinline)) bool rational_angle(E a,E x) {
    QFrac q;
    return qf_read(a,x,&q);
}
static bool atom(Basis *b,E e) {
    for(int i=0;i<b->n;i++) if(b->g[i]==e) return true;
    if(b->n==QF_DIM) return false;
    b->g[b->n++]=e;
    return true;
}
static E valuation(Basis *b,int n) {
    E y=zero();
    for(int p=2;n>1;p+=p==2?1:2) {
        if(--b->budget<0) return 0;
        tick();
        if(p>n/p) p=n;
        if(n%p) continue;
        int d=0;
        do { n/=p; d++; } while(!(n%p));
        E g=unary(LOG,integer(p));
        if(!atom(b,g)) return 0;
        y=add(y,cas_scale(d,g));
    }
    return y;
}
static E expand(Basis *b,E e,E *simple) {
    if(--b->budget<0) return 0;
    CasView view_e=cas_view(e);
    int k=view_e.kind;
    E a=view_e.x,v=view_e.y;
    if(k==LOG && cas_exact_num(a)>0) {
        E p=valuation(b,num(a)),q=valuation(b,den(a));
        *simple=zero();
        return p && q?node(SUB,p,q):0;
    }
    if(k==NUM || k==VAR || k==PI || k==EULER ||
       ((k==SIN || k==COS) && rational_angle(a,b->x)) ||
       (k==SQRT && cas_exact_num(a)>0)) {
        *simple=e;
        return k==NUM || atom(b,e)?e:0;
    }
    if(k==DIV && !cas_exact_num(v) &&
       !(b->log_den && op(v)==LOG && cas_strict_sign(v))) return 0;
    if(k<ADD || k>NEG ||
       (k==POW && (!whole(v) || num(v)<1 || num(v)>24))) return 0;
    E l=0,r=0;
    E u=expand(b,a,&l),w=v?expand(b,v,&r):0;
    if(!u || (v && !w)) return 0;
    /* In doubled(), a logarithmic divisor is provably nonzero.
       Keep it intact when dropping logarithms from the numerator. */
    *simple=v?binary(k,l,k==DIV?w:r):neg(l);
    return node(k,u,w);
}

extern E collect_exp(E,E *,int *,bool);
extern E qf_collect613(E,const E *,int,E,int *);
extern bool risch_identity611(E,E);

static E simplify(E f,E x,int *d) {
    Basis b={.x=x,.budget=512};
    E v=0,e=expand(&b,f,&v);
    if(!e || contains_kind(v,REAL)) return 0;
    if(qf_multivariate(node(SUB,e,v),b.g,b.n)==1) return v;
    return qf_collect613(e,b.g,b.n,x,d);
}

static bool bounded(E c) {
    if(op(c)==LOG) {
        /* The argument has already been validated. e^4 > (5/2)^4 > 32. */
        int n=num(left(c)),d=den(left(c));
        return n/32<d && d/32<n;
    }
    return cas_strict_sign(sub(integer(4),unary(ABS,c)))>0;
}

/* If the product is a positive rational, a sum of real logarithms
   equals its single logarithm on the original domain. */
static E coeff(E c,E x) {
    E z=risch_log_product(c,1);
    QFrac q;
    return z && !depends(c,x) && qf_read(z,x,&q) && !q.p.d && !q.q.d &&
        num(q.p.c[0])>0 ? unary(LOG,q.p.c[0]) : c;
}

static bool diagonal(E a,E b) {
    if(a==b || a==neg(b)) return true;
    return op(a)==LOG && op(b)==LOG && left(a)==divide(one(),left(b));
}

/* The group of phase derivatives d(R+c log x), R in Q(x), c in Q,
   is free abelian on any finite generating set after removing relations.
   No nonzero member times i is dlog of a rational function, by its poles
   or its imaginary residue at 0. The corresponding Fourier characters
   are thus independent Laurent monomials over C(x). In their ring H=e^P
   with P having a nonzero oscillatory mode is a new exponential.
   Liouville projection requires DY+(DP)Y=G. Every irreducible nonunit
   in a denominator of Y would gain pole order under D, so Y is Laurent.
   In every generic direction the extremes of DP are strictly beyond
   zero and cannot cancel against DY. Consequently
       Newt(G) = Newt(Y) + Newt(DP).
   G cannot be scalar, nor a single frequency pair unless all the modes
   of P lie along that line and within its width. At equal widths Y is
   scalar, so G must contain each nonzero mode of P. */
typedef struct { E u,c,d; int k; } Line;
static bool chart(E u,E x) {
    if(rational_angle(u,x) || (op(u)==LOG && left(u)==x) ||
       (!depends(u,x) && cas_strict_sign(u))) return true;
    E a=left(u),b=right(u);
    if(op(u)==ADD || op(u)==SUB) return chart(a,x) && chart(b,x);
    if(op(u)==MUL && op(a)==NUM) return chart(b,x);
    if(op(u)==DIV && cas_exact_num(b)) return chart(a,x);
    return false;
}
static bool line(E f,E x,Line *l) {
    int n,mem=scratch_mark();
    const E *b=risch_curve_spectrum(f,&l->u,&n);
    bool single=b && n==1 && isint(b[0],0) && isint(b[1],0)!=isint(b[2],0);
    if(single) {
        l->k=isint(b[1],0)?COS:SIN;
        l->c=b[l->k==SIN?1:2];
    }
    scratch_release(mem);
    if(!single) return false;
    if(!chart(l->u,x)) return false;
    l->d=diff(l->u,x);
    QFrac q;
    return qf_read(l->d,x,&q) && !qp_zero(&q.p);
}
/* Return the absolute frequency ratio. Zero denotes independence,
   not a failed comparison: a null handle denotes the latter. */
static E ratio(E a,E b,E x) {
    QFrac q;
    if(!qf_read(node(DIV,a,b),x,&q)) return 0;
    if(q.p.d || q.q.d) return zero();
    E r=unary(ABS,q.p.c[0]);
    return cas_exact_num(r)>0?r:0;
}

/* Rewrite the doubled angle only inside a polynomial over constants.
   On this chart the values at s=c=0 and s=0,c=1 are just coefficient
   probes: check every proposed identity before using the result. */
static E doubled(E f,E u,E x,bool full) {
    E w=cas_scale(2,u),t=unary(SIN,w),v=unary(COS,w);
    if(!depends(f,t) && !depends(f,v)) return 0;
    Basis b={.x=x,.budget=512,.log_den=true};
    E simple,r=expand(&b,f,&simple);
    if(!r) return 0;
    E s=unary(SIN,u),c=unary(COS,u);
    r=subst(r,t,cas_scale(2,mul(s,c)));
    r=subst(r,v,full?sub(mul(c,c),mul(s,s)):sub(one(),cas_scale(2,mul(s,s))));
    return contains_kind(r,REAL)?0:r;
}

/* Remove a multiple of (sin(u) exp(P))'. A nonzero residual constant
   has width zero, hence cannot be in the image. */
static bool remove_wave(E u,E p,E g,E x,E scale,E *primitive) {
    E f=doubled(g,u,x,false);
    if(!f) return false;
    if(cas_strict_sign(scale) && risch_identity611(sub(diff(p,x),mul(scale,f)),x)) {
        *primitive=divide(unary(EXP,p),scale);
        return false;
    }
    E s=unary(SIN,u),c=unary(COS,u);
    E a=subst(f,s,zero()),b=subst(a,c,zero());
    E k=divide(sub(subst(a,c,one()),b),diff(u,x));
    if(depends(k,x) || !cas_strict_sign(k) || contains_kind(k,REAL)) return false;
    E y=mul(k,s);
    E r=sub(sub(f,diff(y,x)),mul(y,diff(p,x)));
    if(risch_identity611(r,x)) *primitive=mul(y,unary(EXP,p));
    else if(cas_strict_sign(b)) return risch_identity611(sub(r,b),x);
    return false;
}

/* For P=A sin u (or A cos u) + B u and a single weight at u or 2u,
   A,B real and nonzero, u affine, width bounds Y by degree 0 or 1.
   At u its constant coefficient is forced, leaving B Y unmatched.
   At 2u the forced first harmonic is a constant times sin or cos.
   Its derivative plus B times itself has both first harmonics; the
   zero mode of Y can absorb only one of them. */
static bool drift_pair(E p,E g,E x) {
    int n;
    E u;
    const E *h=risch_curve_spectrum(p,&u,&n);
    if(!h || n!=1 || isint(h[1],0)==isint(h[2],0) ||
       !cas_strict_sign(add(h[1],h[2])) || !rational_angle(u,x) ||
       !cas_exact_num(diff(u,x))) return false;
    E d=h[0];
    while(op(d)==MUL && cas_strict_sign(left(d))) d=right(d);
    if(d!=u && d!=x) return false;
    QFrac q;
    if(qf_read(g,x,&q)) return !qp_zero(&q.p);
    Line l;
    if(!line(g,x,&l) || !cas_strict_sign(l.c)) return false;
    return l.u==u || l.u==cas_scale(2,u);
}

/* One isolated nonzero frequency in a finite sum suffices to
   rule out a scalar G. No independence between the rest is needed. */
static bool isolated(E p,E x,E *first) {
    if(op(p)==ADD || op(p)==SUB)
        return isolated(left(p),x,first) && isolated(right(p),x,first);
    Line a;
    if(!line(p,x,&a) || !cas_strict_sign(a.c)) return false;
    if(!*first) { *first=a.d; return true; }
    E k=ratio(*first,a.d,x);
    return k && !isint(k,1);
}

/* For P=a x sin u+b x cos u with nonzero a,b and affine u,
   DP contains both first harmonics. A lone first harmonic of G
   would require a scalar Y yet leave one component unmatched. */
static bool affine_modes(E a,E b,E u,E p,E g,E x,E *primitive) {
    if(!rational_angle(u,x) || !cas_exact_num(diff(u,x))) return false;
    int n=0;
    for(int i=0;i<2;i++) {
        E f=i?a:b;
        if(op(f)!=MUL || right(f)!=x || !cas_strict_sign(left(f))) continue;
        n++;
        E other=i?b:a;
        if(!cas_strict_sign(other) && !isint(other,0)) continue;
        E phase=add(mul(a,unary(SIN,u)),mul(b,unary(COS,u)));
        if(risch_identity611(sub(diff(phase,x),mul(left(f),g)),x)) {
            *primitive=divide(unary(EXP,p),left(f));
            return false;
        }
    }
    Line h;
    return n==2 && line(g,x,&h) && h.u==u && cas_strict_sign(h.c);
}

static bool widths(E p,E g,E x,E *primitive) {
    if(op(p)!=ADD && op(p)!=SUB) return false;
    QFrac q;
    E first=0;
    bool scalar=qf_read(g,x,&q) && !qp_zero(&q.p);
    if(scalar && isolated(p,x,&first)) return true;
    Line r[2],h;
    if(!line(left(p),x,r) || !line(right(p),x,r+1)) return false;
    if(!cas_strict_sign(r[0].c) || !cas_strict_sign(r[1].c)) return false;
    E b=ratio(r[1].d,r[0].d,x);
    if(!b) return false;
    bool same=isint(b,1);
    if(same) {
        /* Equal frequencies with different constant phases. A
           cancellation requires equal absolute amplitudes. */
        E a=r[0].c,c=r[1].c;
        if(op(a)!=op(c) || (op(a)!=LOG && op(a)!=NUM) || diagonal(a,c)) return false;
    }
    if(scalar) return true;
    if(line(g,x,&h) && qf_read(h.c,x,&q) && !qp_zero(&q.p)) {
        if(isint(b,0)) return true;
        for(int i=0;i<2;i++) {
            E t=ratio(h.d,r[i].d,x);
            if(t && (num(t)<den(t) || (!same && isint(t,1)))) return true;
        }
        /* P=A sin(2u)+B sin(u) (or cos(u)). For G at 3u the
           outer pair forces Y=y0+K sin(u) or y0+K cos(u). DY and
           the product with cos(2u) then give both first harmonics,
           of which only one could be absorbed by y0. */
        if(cas_strict_sign(h.c))
            for(int i=0;i<2;i++) {
                E u=r[i].u;
                if(cas_exact_num(r[i].d) && r[1-i].k==SIN &&
                   r[1-i].u==cas_scale(2,u) && h.u==cas_scale(3,u)) return true;
            }
        /* A positive shift under 3/2 puts both resulting coefficients
           of sin u and cos u strictly in the first (or third) quadrant.
           The single-frequency reflection test then excludes the first
           sine/cosine and the second sine. */
        if(same && r[0].k==SIN && r[1].k==SIN && op(p)==ADD &&
           cas_strict_sign(r[0].c)==cas_strict_sign(r[1].c))
            for(int i=0;i<2;i++) {
                E u=r[i].u,v=r[1-i].u;
                if(rational_angle(u,x) && op(v)==ADD && left(v)==u && cas_exact_num(right(v))>0 &&
                   cas_strict_sign(sub(rat(3,2),right(v)))>0 &&
                   (h.u==u || (h.k==SIN && h.u==cas_scale(2,u)))) return true;
            }
        return false;
    }
    if(!isint(b,0)) {
        E y=doubled(diff(p,x),x,x,true);
        for(int i=0;i<2 && y;i++)
            if(risch_identity611(sub(y,mul(g,r[i].c)),x)) {
                *primitive=divide(unary(EXP,p),r[i].c);
                break;
            }
        return false;
    }
    /* The support of G coincides with that of DP, possibly including
       the origin. Check the two coefficients separately. */
    E tail=zero();
    if(op(g)==ADD && !depends(right(g),x)) {tail=right(g);g=left(g);}
    Line j;
    if((op(g)!=ADD && op(g)!=SUB) || !line(left(g),x,&h) || !line(right(g),x,&j)) return false;
    Line *a=r,*c=r+1;
    if(h.u==c->u) { a=r+1;c=r; }
    if(a->u!=h.u || c->u!=j.u) return false;
    if(!cas_strict_sign(h.c) && (!qf_read(h.c,x,&q) || qp_zero(&q.p))) return false;
    if(h.k==a->k || j.k==c->k)
        return cas_strict_sign(j.c) || (qf_read(j.c,x,&q) && !qp_zero(&q.p));
    E ca=a==r+1 && op(p)==SUB?neg(a->c):a->c;
    E cb=c==r+1 && op(p)==SUB?neg(c->c):c->c;
    E y=divide(h.c,mul(a->d,a->k==SIN?ca:neg(ca)));
    E z=divide(op(g)==ADD?j.c:neg(j.c),mul(c->d,c->k==SIN?cb:neg(cb)));
    if(contains_kind(y,REAL) || contains_kind(z,REAL)) return false;
    if(!risch_identity611(sub(y,z),x)) {
        /* Their quotient has to be constant when both weights are. */
        return cas_strict_sign(h.c) && cas_strict_sign(j.c);
    }
    E drift=sub(tail,diff(y,x));
    if(risch_identity611(drift,x)) *primitive=mul(y,unary(EXP,p));
    else if(cas_strict_sign(drift)) return true;
    return false;
}

/* Write H=exp(P), P=a sin u+b cos u. In the following tests u is
   rational or c log|V| with rational V and nonzero rational c. Put
   z=exp(i u/N) for a common frequency denominator N. No nonzero
   power of z is rational since i du has a higher-order pole or
   nonreal residues. Thus z is an exponential
   monomial and the only special Laurent place is z=0 (and infinity).
   H is a further exponential monomial since P' has both Laurent
   extremes. Liouville projection at H requires Y'+P'Y=g. Ordinary
   poles in z cannot cancel, so Y is Laurent. Its extreme frequencies
   must extend by one on both sides to give those of g.

   For a pure pair +/-n, the upper endpoint recurrence determines Y
   downwards. The two endpoints must have the same frequency modulo 1.
   Divide by u'. At any pole of rational u, D=(1/u')d/dx raises
   coefficient valuations. For u=c log|V|, deg(V)=m!=0, D acts on
   leading powers at infinity by x^j -> j/(cm) x^j. Thus at the leading
   order of g/u' the recurrence gives a finite Fourier polynomial T
   satisfying (d/du+P_u+lambda)T=G with G supported at +/-n. For rational
   u use infinity when comparing different nonzero weights, so u must
   have a pole there. A single weight works at any pole. */
static bool harmonic(E p,E g,E x,E *primitive) {
    E u,v;
    int d;
    E divisor=op(p)==DIV && op(right(p))==NUM?right(p):0;
    const E *h=risch_curve_spectrum(divisor?left(p):p,&u,&d);
    if(!h || d!=1 || !isint(h[0],0)) return false;
    E a=coeff(divisor?divide(h[1],divisor):h[1],x);
    E b=coeff(divisor?divide(h[2],divisor):h[2],x);
    if(!divisor && (depends(a,x) || depends(b,x)))
        return affine_modes(a,b,u,p,g,x,primitive);
    /* For LOG coefficients cas_strict_sign also requires a positive
       NUM argument distinct from one, needed by bounded and diagonal. */
    if((!isint(a,0) && !cas_strict_sign(a)) ||
       (!isint(b,0) && !cas_strict_sign(b)) ||
       (isint(a,0) && isint(b,0))) return false;

    p=add(mul(a,unary(SIN,u)),mul(b,unary(COS,u)));
    QFrac q;
    E t=u;
    if(op(t)==MUL && cas_exact_num(left(t)) && bounded(left(t))) t=right(t);
    bool logarithmic=op(t)==LOG;
    E base=logarithmic?t:x;
    if(logarithmic) t=left(t);
    bool absolute=logarithmic && op(t)==ABS;
    if(!qf_read(absolute?left(t):t,x,&q) || !(q.p.d||q.q.d)) return false;
    int m=q.p.d-q.q.d;
    if(logarithmic && !absolute) {
        QPoly b;
        if(!qp_mul(&b,&q.p,&q.q) || qp_common_interval((const QPoly *[]){&b},1)!=1)
            return false;
    }
    if(qf_read(g,x,&q)) return !qp_zero(&q.p);
    if(remove_wave(u,p,g,x,a,primitive)) return true;
    if(*primitive) return false;
    const E *r=risch_curve_spectrum(g,&v,&d);
    if(!r || !d) return false;
    /* Matching the two first harmonics gives a candidate C H.
       Test the identity and any nonzero constant remainder separately. */
    if(d==1 && u==v) {
        E c=divide(isint(a,0)?divide(neg(r[1]),b):divide(r[2],a),diff(u,x));
        if(!contains_kind(c,REAL) &&
           risch_identity611(sub(sub(g,r[0]),mul(c,diff(p,x))),x)) {
            E e=sub(r[0],diff(c,x));
            if(risch_identity611(e,x)) *primitive=mul(c,unary(EXP,p));
            else if(cas_strict_sign(e)) return true;
            return false;
        }
    }
    for(int j=0;j<2*d-1;j++) if(!isint(r[j],0)) return false;
    if(!qf_read(v,base,&q)) return false;
    E n=qf_proportion(v,u,x);
    if(!n || op(n=mul(n,integer(d)))!=NUM || num(n)<=0) return false;
    int k=num(n);
    E s=r[2*d-1],w=r[2*d];
    if(!qf_read(s,x,&q)) return false;
    enum { absent=-ROOT_DEG-1 };
    int S=qp_zero(&q.p)?absent:q.p.d-q.q.d;
    if(!qf_read(w,x,&q)) return false;
    int W=qp_zero(&q.p)?absent:q.p.d-q.q.d;
    int D=S>W?S:W;
    if(D==absent) return false;
    if(k<den(n) || den(n)>2) return true;
    /* ((P-1) H)'=u' H [ab cos(2u)+(a^2-b^2) sin(2u)/2]. */
    if(k==2 && (S==absent || W==absent)) {
        E h=0;
        if(S==absent) {
            if(diagonal(a,b)) h=mul(a,b);
        } else if(isint(a,0) || isint(b,0))
            h=divide(sub(mul(a,a),mul(b,b)),integer(2));
        if(h) {
            E c=divide(S==absent?w:s,mul(h,diff(u,x)));
            if(!contains_kind(c,REAL) && !depends(c,x))
                *primitive=mul(mul(c,sub(p,one())),unary(EXP,p));
            return false;
        }
    }
    /* Nonzero lambda=(D+1)/(cm) has magnitude >=1/124. For n=1
       T is constant, giving an unwanted zero mode. If |a|,|b|<4,
       |P|,|P_u|<6. For n>=48 project onto n-j <= |freq| < n,
       j=1,...,12. Each L2 tail norm is <=6/(n-j) times the next
       since G vanishes there. Thus ||G||<=6*6^-12 ||T||, whereas
       conjugation by H gives ||G||>=exp(-12)/124 ||T||. */
    if(logarithmic && D!=-1)
        return m && (k==1 || (k/den(n)>=48 && bounded(a) && bounded(b)));
    if(logarithmic && !m) return false;
    if(S!=absent && W!=absent && m<=0) return false;
    /* For lambda=0 reflection about theta, P=R cos(u-theta),
       anti-commutes with d/du+P_u. If both reflected parities of G
       occur, their linear combinations would give a single frequency
       in the image, impossible by both extremes. For a pure sine or
       cosine this requires n theta a multiple of pi/2. */
    if(S==W) return k==1 && cas_strict_sign(coeff(add(mul(a,s),mul(b,w)),x));
    bool sine=S>W;
    if(k==1) return !isint(sine?a:b,0);
    if(isint(a,0) || isint(b,0)) return false;
    if(k==2 && (sine || (cas_strict_sign(sub(a,b)) && cas_strict_sign(add(a,b)))))
        return true;
    /* Then tan(theta)=a/b is algebraic. For logarithms of positive
       rationals, Gelfond-Schneider forces this ratio to be rational.
       Now exp(2i theta) is a root of unity in Q(i), hence a/b=+/-1.
       For these diagonals test the remaining parity exactly. */
    if(op(a)!=op(b) || (op(a)!=NUM && op(a)!=LOG)) return false;
    return !diagonal(a,b) || k%2 || (k%4==2)==sine;
}

E risch_logphase610(E f,E x,bool *proved,E *primitive) {
    if(scratch_available()<4096) return 0;
    int saved=mark(),d=0;
    if(contains_kind(f,SIN)||contains_kind(f,COS)) {
        if(contains_kind(f,REAL)||contains_kind(f,IMAG)) return 0;
        E z=risch_power_exp(f,x),p=zero();
        E g=collect_exp(z?z:f,&p,&d,false);
        if(!d || contains_kind(p,REAL) ||
           (!contains_kind(p,SIN) && !contains_kind(p,COS))) return 0;
        E v=contains_kind(p,LOG)?simplify(p,x,&d):0;
        if(v && (op(v)==ADD || op(v)==SUB)) {
            E t=doubled(v,x,x,false);
            if(t && (t=simplify(t,x,&d))) v=t;
        }
        if(v && !contains_kind(v,SIN) && !contains_kind(v,COS))
            return retain_expr(saved,mul(g,unary(EXP,v)));
        *proved=harmonic(v?v:p,g,x,primitive);
        if(!*primitive && !*proved && contains_kind(g,LOG)) {
            E w=simplify(g,x,&d);
            if(w && w!=g) *proved=harmonic(v?v:p,w,x,primitive);
        }
        if(!*proved && !*primitive) *proved=widths(p,g,x,primitive);
        if(!*proved && !*primitive) *proved=drift_pair(p,g,x);
        return 0;
    }
    if(op(f)!=EXP || !contains_kind(f,LOG)) return 0;
    E v=simplify(left(f),x,&d);
    /* For exp(c*x^d), c nonzero and d>=2, a rational solution
       R of R'+cd*x^(d-1)*R=1 has no finite poles and is then
       excluded by degree. */
    if(d>=2) { *proved=true; return 0; }
    if(!v || v==left(f)) return 0;
    return retain_expr(saved,unary(EXP,v));
}
