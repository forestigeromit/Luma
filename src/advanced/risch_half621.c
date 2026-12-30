/* On an open real arc an odd half power of a perfect-square
   hyperbolic or circular expression is a signed integral power.
   Keep the square's sign in the result.  An antiderivative on two
   different circular arcs need not have the same constant. */
#include "qfield.h"
#define Z integer(0)
#define O integer(1)
#define T integer(2)

enum { ORDER=9, JETS=9 };
typedef struct {
    E x,p,root,power,extra;
    bool inverse;
} Parts;
typedef struct {
    E phase,shift,scale;
    int k,n;
} Shape;

static bool accept(E f,int *room) {
    if(!f) return true;
    if(--*room<0) return false;
    int k=op(f);
    if(k==VAR || k==NUM || k==PI || k==EULER) return true;
    if(!(k>=ADD && k<=NEG) && !(k>=SIN && k<=ABS)) return false;
    return accept(left(f),room) && accept(right(f),room);
}

static bool factors(E f,Parts *s,bool inverse) {
    tick();
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==MUL || k==DIV) return factors(a,s,inverse) && factors(b,s,inverse!=(k==DIV));
    if(k==NEG) { s->p=neg(s->p); return factors(a,s,inverse); }
    if(depends(f,s->x)) {
        if(k==SQRT || k==ABS || (k==POW && cas_exact_den(b)>1)) {
            if(s->root) return false;
            s->root=a;
            s->power=k==SQRT?rat(1,2):k==ABS?O:b;
            s->inverse=inverse;
            return true;
        }
        if((k>=SIN && k<=TANH) || (k==POW && isint(b,2) && op(a)==COSH)) {
            if(s->extra) return false;
            s->extra=f;
            if(inverse) s->extra=node(DIV,O,f);
            return true;
        }
    }
    if(inverse && isint(f,0)) return false;
    s->p=binary(inverse?DIV:MUL,s->p,f);
    return true;
}

static E term(E *p) {
    E v=*p;
    if(op(v)==NEG) { *p=left(v); return integer(-1); }
    if(op(v)==MUL && op(left(v))==NUM) { *p=right(v); return left(v); }
    return O;
}
/* Keep the input angle recognizable by the degree-mode printer. */
static E half(E a) {
    if(cas_degrees() && op(a)==MUL && left(a)==cas_pi() && op(right(a))==DIV &&
       isint(right(right(a)),180))
        return mul(cas_pi(),divide(left(right(a)),integer(360)));
    return divide(a,T);
}
static E pi_factor(E a) {
    if(op(a)!=MUL) return 0;
    E b=right(a);
    if(left(a)==cas_pi()) return b;
    if(op(left(a))==NUM && op(b)==MUL && left(b)==cas_pi())
        return mul(left(a),right(b));
    return 0;
}
static bool twice(E a,E b,E x) {
    if(a==cas_scale(2,b)) return true;
    E c=pi_factor(a),d=pi_factor(b);
    if(c && d) { a=c; b=d; }
    return isint(qf_proportion(a,b,x),2);
}
/* C * (1 +/- W), or C * (W - 1).  All scales here are exact. */
static bool shape(const Parts *s,Shape *w) {
    E q=s->root,u=q;
    int n=num(s->power);
    if(n>ORDER || n< -ORDER || !(n&1)) return false;
    if(s->inverse) n=-n;
    E c=O;
    if(s->power!=O) {
        if(den(s->power)!=2) return false;
        if(op(q)==POW && isint(right(q),2)) u=left(q);
        else {
            if(op(q)!=ADD && op(q)!=SUB) return false;
            E a=left(q),b=right(q);
            /* cosh(u) +/- sinh(u) has a positive real square root. */
            if(op(a)==SINH && op(q)==ADD) { a=right(q); b=left(q); }
            if(op(a)==COSH && op(b)==SINH && left(a)==left(b)) {
                w->k=EXP; w->n=1; w->scale=O;
                w->phase=mul(rat(op(q)==SUB?-n:n,2),left(a));
                return true;
            }
            bool first=op(a)==NUM;
            u=first?b:a;
            E d=first?a:b;
            if(op(d)!=NUM) return false;
            c=term(&u);
            if(op(q)==SUB) {
                if(first) c=neg(c); else d=neg(d);
            }
            int k=op(u);
            if(k==COS || k==SIN || k==COSH) {
                if(c!=d && c!=neg(d)) return false;
                bool minus=c!=d;
                if(k==COSH) {
                    if(num(c)<=0) return false;
                    w->k=minus?SINH:COSH;
                } else {
                    if(num(d)<=0) return false;
                    c=d;
                    w->k=k==COS && minus?SIN:COS;
                    if(k==SIN) w->shift=mul(rat(minus?1:-1,4),cas_pi());
                }
                w->phase=half(left(u));
                w->n=n;
                w->scale=power(mul(T,c),rat(n,2));
                return true;
            }
            if(k!=POW || !isint(right(u),2)) return false;
            E v=left(u);
            k=op(v);
            if(c==d && num(d)>0 && (k==SINH || k==TAN)) {
                w->k=k==SINH?COSH:COS;
                if(k==TAN) n=-n;
            } else if(c==neg(d) && num(d)>0 && (k==COS || k==SIN || k==TANH)) {
                w->k=k==COS?SIN:k==SIN?COS:COSH;
                if(k==TANH) n=-n;
            } else if(c==neg(d) && num(c)>0 && k==COSH) {
                w->k=SINH;
                d=c;
            } else return false;
            w->scale=power(d,rat(s->inverse?-num(s->power):num(s->power),2));
            w->phase=left(v);
            w->n=n;
            return true;
        }
    }
    int k=op(u);
    if(k!=COS && k!=SIN && k!=COSH && k!=SINH) return false;
    w->phase=left(u); w->n=n; w->k=k; w->scale=O;
    return true;
}

static bool odd(int k) { return k==SIN || k==SINH; }
static int other(int k) { return odd(k)?k+1:k-1; }
static E arg(const Shape *w) { return add(w->phase,w->shift); }

/* Test for termination of D^j(A/v'), D=(1/v')d/dx. When v' is
   constant use the polynomial directly to avoid growing quotients. */
static int chain(E p,E x,E d,E *v) {
    if(!depends(d,x)) {
        int n=polynomial_order(p,x);
        if(n<0 || n>=JETS) return 0;
        for(int i=0;i<=n;i++) {
            v[i]=divide(p,cas_pow_int(d,i+1));
            if(i<n) p=diff(p,x);
        }
        return n+1;
    }
    QFrac r,h;
    if(!qf_read(d,x,&h) || qp_zero(&h.p) || !qf_read(p,x,&r)) return 0;
    for(int i=0;i<JETS;i++) {
        if(!qf_op(&r,DIV,&r,&h)) return 0;
        v[i]=qf_expr(&r,x);
        if(!r.p.d && !r.q.d) return i+1;
        if(!qf_deriv(&r,&r)) return 0;
    }
    return 0;
}

/* Integrate a single odd Fourier harmonic by parts. For a circular
   pair sine integrates to -cosine, for a hyperbolic pair to cosh. */
static E harmonic(int k,int m,E phase,const E *v,int len) {
    E t=cas_scale(m,phase),a=Z,b=Z;
    int sign=1;
    for(int i=0;i<len;i++) {
        tick();
        if(k==SIN) sign=-sign;
        k=other(k);
        E r=divide(v[i],cas_pow_int(integer(m),i+1));
        if(odd(k)) a=binary(sign>0?ADD:SUB,a,r);
        else b=binary(sign>0?ADD:SUB,b,r);
        sign=-sign;
    }
    int base=k>=SINH?SINH:SIN;
    return add(mul(a,unary(base,t)),mul(b,unary(base+1,t)));
}

/* For a rational phase derivative with a simple real pole,
   exp(i*m*v) has infinite monodromy. Its nonzero modes must satisfy
   Y' + i*m*v' Y = p over C(x). A simple pole of p away from that
   pole is impossible. For p = c/(x-a)^k and v' = b/(x-d), a!=d,
   the integrating factor (x-d)^(i*m*b) also gives nonzero residue
   at a: none of its first k Taylor coefficients vanish. */
static bool log_pole(E p,E d,E x) {
    QFrac h,r;
    if(!qf_read(d,x,&h) || h.q.d!=1 || !qf_read(p,x,&r) || r.q.d<1) return false;
    QPoly v,g,s,j;
    if(!qp_deriv(&v,&r.q) || !qp_gcd(&g,&r.q,&v) || !qp_div(&s,&r.q,&g) ||
       !qp_gcd(&j,&s,&h.q)) return false;
    if(!h.p.d && !r.p.d && s.d==1 && !j.d) return true;
    return qp_gcd(&j,&s,&g) && qp_div(&v,&s,&j) &&
           qp_gcd(&j,&v,&h.q) && v.d>j.d;
}
static E positive(Shape *w,E p,E x,E d,bool *proved) {
    E jets[JETS],out=Z,v=arg(w);
    int n=w->n,len=chain(p,x,d,jets);
    if(!len && w->k>=SINH) return 0;
    if(w->k==EXP) {
        for(int i=0;i<len;i++) out=binary(i&1?SUB:ADD,out,jets[i]);
        return mul(out,unary(EXP,v));
    }
    if(!len) {
        if(cas_sum_parameters(p,x) || cas_sum_parameters(w->phase,x)) return 0;
        if(log_pole(p,d,x)) { *proved=true; return 0; }
        if(scratch_available()<8200) return 0;
    }
    int c=1;
    for(int j=0;2*j<n;j++) {
        int m=n-2*j;
        E y;
        if(len) y=harmonic(w->k,m,v,jets,len);
        else {
            /* Nonpolynomial weights: independent modes exp(±i*m*v).
               A fixed phase shift does not affect their equations. */
            E a,b;
            bool no=false;
            if(!wave_pair(cas_scale(m,w->phase),w->k==SIN?p:Z,w->k==COS?p:Z,x,&a,&b,&no)) {
                if(no && n==1) *proved=true;
                return 0;
            }
            E t=cas_scale(m,v);
            y=add(mul(a,unary(SIN,t)),mul(b,unary(COS,t)));
        }
        bool minus=(w->k==SINH && (j&1)) || (w->k==SIN && ((n/2-j)&1));
        out=cas_add_mul(out,rat(minus?-c:c,1<<(n-1)),y);
        c=c*(n-j)/(j+1);
    }
    return out;
}

/* The elementary secant/cosecant reductions for all four signs. */
static E reciprocal(int k,int n,E v) {
    E g=unary(k,v),h=unary(other(k),v),y;
    if(k==COSH) y=unary(ATAN,h);
    else if(k==SINH) y=cas_log_abs(unary(TANH,divide(v,T)));
    else if(k==COS) y=cas_log_abs(divide(add(O,h),g));
    else y=cas_log_abs(divide(g,add(O,h)));
    for(int i=3;i<=n;i+=2) {
        E u=divide(h,cas_pow_int(g,i-1));
        y=divide(add(odd(k)?neg(u):u,cas_scale(k==SINH?2-i:i-2,y)),integer(i-1));
    }
    return y;
}

static bool polynomial(E f,E x,int min) {
    QFrac r;
    return qf_read(f,x,&r) && !r.q.d && r.p.d>=min && !qp_zero(&r.p);
}
static bool affine(E f,E x) {
    QFrac r;
    return qf_read(f,x,&r) && !r.q.d && r.p.d==1;
}
static E poly_int(E p,E x) {
    int n=polynomial_order(p,x);
    if(n<0 || n>=JETS) return 0;
    E *v=cas_dense_poly(p,x,&n),y=Z;
    for(int i=n;i>=0;i--) y=add(mul(x,y),divide(v[i],integer(i+1)));
    return mul(x,y);
}
/* Let U=a*x+b, a!=0, and z=exp(U) (or exp(iU)). At a nonzero
   zero of cosh/sinh or cos/sin the pole is normal. Hermite reduction
   of odd negative powers leaves a simple pole with nonzero scalar
   residue. Multiplying by a nonconstant polynomial makes this residue
   nonconstant: derivatives of the polynomial affect lower degrees
   only. The same test applies directly to tanh, and to sech^2 after
   one integration by parts. */
static bool obstruction(const Parts *s) {
    E x=s->x,w=s->extra,r=s->root;
    if(!r) {
        if(op(w)==TANH && affine(left(w),x)) return polynomial(s->p,x,1);
        if(op(w)==DIV && op(right(w))==POW && affine(left(left(right(w))),x))
            return polynomial(s->p,x,2);
        /* cos(atan(c*x^m)) and sin(atan(c*x^m)) differ only by a
           factor c*x^m. Chebyshev's criterion for the square-root
           binomial with monomial weight x^j reduces to m | (j+1). */
        if((op(w)==COS || op(w)==SIN) && op(left(w))==ATAN && !cas_degrees()) {
            QFrac a,b;
            if(!qf_read(left(left(w)),x,&a) || !qf_read(s->p,x,&b) ||
               a.q.d || a.p.d<2 || b.q.d || qp_zero(&b.p)) return false;
            for(int i=0;i<a.p.d;i++) if(!isint(a.p.c[i],0)) return false;
            for(int i=0;i<b.p.d;i++) if(!isint(b.p.c[i],0)) return false;
            return (b.p.d+1)%a.p.d!=0;
        }
        return false;
    }
    if(den(s->power)==1) return false;
    /* Let t^q=1+e*tanh(U), e=±1. In C(t)(x) the coefficient
       of x^d in a Liouville decomposition requires (t^p-C)dU
       exact when the polynomial degree d is positive. But dU =
       e*q dt/(t*(2-t^q)) and the q residues cannot all vanish. */
    if(!w && (op(r)==ADD || op(r)==SUB)) {
        E u=left(r)==O?right(r):op(r)==ADD && right(r)==O?left(r):0;
        if(op(u)==TANH && affine(left(u),x)) return polynomial(s->p,x,1);
    }
    /* A rational phase offset decomposes the extra wave into the
       derivative companion and the same wave. The companion integrates
       as a power. The same-wave component is nonzero and fails the
       binomial criterion after substitution t=sin(U) or cos(U).
       For polynomial weights take finite differences with a common
       period of the waves and radical to reach the constant case. */
    if(!cas_degrees() && (op(r)==SIN || op(r)==COS) &&
       (op(w)==COS || op(w)==SIN) && affine(left(r),x) && polynomial(s->p,x,0)) {
        QFrac q;
        E offset=sub(left(w),left(r));
        if(!qf_read(offset,x,&q) || q.p.d || q.q.d) return false;
        return op(w)==op(r) || !qp_zero(&q.p);
    }
    return false;
}

/* Remove provably positive factors from a sign test. */
static E strip(E a) {
    while(op(a)==MUL || op(a)==DIV) {
        if(cas_strict_sign(right(a))>0) a=left(a);
        else if(op(a)==MUL && cas_strict_sign(left(a))>0) a=right(a);
        else break;
    }
    return a;
}
static E local(E y,const Shape *w,E x,E d) {
    if(w->k==COSH || w->k==EXP) return y;
    E v=arg(w);
    if(w->k==SINH && w->n>0 && polynomial_order(v,x)>0) {
        /* At the sign change match the constant of integration
           whenever a finite zero of the phase is known. */
        E b=subst(v,x,Z);
        if(isint(b,0) || !depends(d,x)) {
            E t=isint(b,0)?Z:divide(neg(b),d);
            E c=subst(y,x,t);
            y=sub(y,c);
            return piece(node(LT,strip(v),Z),neg(y),y);
        }
    }
    E g=unary(w->k,v);
    return piece(node(GT,g,Z),y,piece(node(LT,g,Z),neg(y),node(NO_REAL,0,0)));
}

E risch_half621(E f,E x,bool *proved) {
    if(scratch_available()<6000 ||
       !(contains_kind(f,SIN) || contains_kind(f,COS) || contains_kind(f,TAN) ||
         contains_kind(f,SINH) || contains_kind(f,COSH) || contains_kind(f,TANH))) return 0;
    int budget=100;
    Parts s={.x=x,.p=O};
    Shape w={.shift=Z};
    if(!accept(f,&budget) || !factors(f,&s,false) || contains_kind(s.p,REAL)) return 0;
    if(!s.root || !shape(&s,&w)) {
        if(!cas_sum_parameters(f,x) && obstruction(&s)) *proved=true;
        return 0;
    }
    E u=w.phase,v=arg(&w),d=diff(u,x),p=s.p,y=0;
    if(isint(d,0) || contains_kind(d,REAL) || contains_kind(w.scale,REAL)) return 0;
    bool singular=!depends(d,x) && !cas_strict_sign(d);
    if(depends(d,x) && cas_sum_parameters(u,x)) return 0;
    if(s.extra) {
        /* sin(2v) / |cos v| = 2 sin(v) sign(cos v).
           Retain the open components of the original denominator. */
        int k=op(s.extra);
        if(w.n!=-1 || w.shift!=Z || (k!=SIN && k!=SINH) ||
           (k==SINH)!=(w.k>=SINH) ||
           !twice(left(s.extra),u,x)) return 0;
        Shape h={.phase=u,.shift=Z,.scale=O,.n=1,.k=other(w.k)};
        y=positive(&h,cas_scale(2,p),x,d,proved);
    } else if(w.n>0) y=positive(&w,p,x,d,proved);
    else {
        E c=!depends(d,x) && !depends(p,x)?divide(p,d):qf_proportion(p,d,x);
        if(c) y=mul(c,reciprocal(w.k,-w.n,v));
        else if(affine(u,x) && polynomial(p,x,1)) *proved=true;
    }
    if(!y || contains_kind(y,REAL)) return 0;
    y=local(mul(w.scale,y),&w,x,d);
    if(singular) {
        if(polynomial_order(v,x)!=1) return 0;
        E q=poly_int(p,x);
        if(!q) return 0;
        E b=subst(v,x,Z),g=unary(w.k,b),z;
        bool pole=w.n<0 || contains_kind(s.root,TAN);
        if(pole && isint(g,0)) z=node(NO_REAL,0,0);
        else {
            E h=w.k==COSH || w.k==EXP?g:unary(ABS,g);
            z=mul(q,mul(w.scale,cas_pow_int(h,w.n)));
            if(s.extra) z=mul(z,subst(s.extra,x,Z));
            if(pole && w.k!=COSH)
                z=piece(node(EQ,g,Z),node(NO_REAL,0,0),z);
        }
        y=piece(node(EQ,strip(d),Z),z,y);
    }
    return contains_kind(y,REAL)?0:y;
}

