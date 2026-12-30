/* Pull algebraic powers back to a real local coordinate t.  If the phase
   is nonconstant rational, every open real interval maps to a set with
   nonempty interior.  Endpoints of sin, cos, cosh and tanh therefore do
   not by themselves make a real interval.  Conversely x is algebraic
   over an elementary inverse of t, so elementary primitives transfer
   in both directions whenever the differential is transformed exactly. */
#include "qfield.h"

extern E risch_cancel_factor_product(E,E);
extern E risch_plain(E,E,bool *);

static __attribute__((noinline)) bool rational_phase(E a,E x)
{
    QFrac q;
    return qf_read(a,x,&q) && (q.p.d || q.q.d);
}

static E log_base(E a)
{
    if(op(a)==MUL && cas_exact_num(left(a))) a=right(a);
    return op(a)==LOG?left(a):0;
}

static E coordinate(E f,E x,bool inside,int *budget)
{
    tick();
    if(--*budget<0) return 0;
    int k=op(f);
    E a=left(f),b=right(f);
    if(k<ADD || k>ABS) return 0;
    if(k>=SIN && k<=TAN && op(a)>=ASIN && op(a)<=ATAN &&
       rational_phase(left(a),x)) return f;
    if(inside && (k==LOG || (k>=SIN && k<=TAN) || (k>=SINH && k<=TANH))) {
        if(rational_phase(a,x)) return f;
        if(k>=SIN && k<=TAN && log_base(a) && rational_phase(log_base(a),x)) return f;
    }
    E v=coordinate(a,x,inside || k==SQRT || (k==POW && cas_exact_den(b)>1),budget);
    return v || !b?v:coordinate(b,x,inside,budget);
}

/* In a circular or hyperbolic chart cancel just one literal derivative
   factor.  Replacing its square before cancellation would lose the
   sign of dx/dt on alternating arcs. */
static E chart(E x,E u,E t,E g,E *scale)
{
    int k=op(u);
    E a=left(u),one=integer(1),two=integer(2);
    if(k==LOG) {
        QFrac q;
        if(!qf_read(a,x,&q) || q.p.d!=1 || q.q.d) return 0;
        *scale=divide(one,q.p.c[1]);
        E z=unary(EXP,t);
        return mul(z,subst(g,x,divide(sub(z,q.p.c[0]),q.p.c[1])));
    }
    bool hyp=k>=SINH;
    E v=power(t,two),rate=diff(a,x);
    if(!rate || isint(rate,0)) return 0;
    if(k==TAN || k==TANH) {
        E d=hyp?sub(one,v):add(one,v);
        E twice=unary(hyp?SINH:SIN,mul(two,a));
        g=subst(g,twice,divide(mul(two,t),d));
        return divide(g,mul(d,rate));
    }
    bool sine=k==SIN || k==SINH;
    E co=unary(sine?(hyp?COSH:COS):(hyp?SINH:SIN),a);
    E twice=unary(hyp?SINH:SIN,mul(two,a));
    g=subst(g,twice,mul(mul(two,t),co));
    E m=op(g)==DIV?left(g):g;
    E h=risch_cancel_factor_product(m,co);
    if(!h) return 0;
    if(m!=g) h=divide(h,right(g));
    E d=hyp?(sine?add(one,v):sub(v,one)):sub(one,v);
    h=subst(h,power(co,two),d);
    return divide(k==COS?neg(h):h,rate);
}

typedef struct { E phase,s,c; bool hyp; } Wave;

/* Factor sin^s cos^c or their hyperbolic counterparts, keeping the
   remaining weight independent until it has been verified rational. */
static E split(E f,Wave *w,bool inverse)
{
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==MUL || k==DIV || k==NEG) {
        E r=split(a,w,inverse);
        return b?binary(k,r,split(b,w,inverse!=(k==DIV))):neg(r);
    }
    E v=k==SQRT?rat(1,2):k==POW?b:integer(1);
    E u=k==POW || k==SQRT?a:f;
    int n=op(u)-(w->hyp?SINH:SIN);
    if(n<0 || n>2 || left(u)!=w->phase || op(v)!=NUM) return f;
    if(inverse) v=neg(v);
    if(n!=1) w->s=add(w->s,v);
    if(n!=0) w->c=n==1?add(w->c,v):sub(w->c,v);
    return integer(1);
}

/* Write A=sin^s cos^c, z=exp(i*phase), D=d/dphase.  A fractional
   exponent gives distinct orders for A,DA,... at a finite branch point.
   A pole of R(phase) therefore gives a nonconstant residual coefficient
   in R A after Hermite reduction.  For polynomial R, translation of
   phase by constants fixes A.  Finite differences reduce an elementary
   integral to that of A; the substitution sin^2 gives Chebyshev's
   criterion.  With one exponent 1, integrate once by parts first.
   For tan^s and positive degree, comparison of the leading power of
   phase in Liouville's identity would require (tan^s-C) dphase exact.
   Its residues on the different sheets above tan=+i cannot all vanish.
   The hyperbolic versions use z=exp(phase), tanh=1 instead. */
static bool weighted(E f,E x,E u)
{
    Wave w={left(u),integer(0),integer(0),op(u)>=SINH};
    E r=split(f,&w,false);
    E s=w.s,c=w.c;
    if(op(s)!=NUM || op(c)!=NUM || (den(s)==1 && den(c)==1)) return false;
    QFrac p,d,q;
    E base=log_base(w.phase);
    if(!qf_read(base?base:w.phase,x,&q) || q.p.d<=q.q.d ||
       ((base || w.hyp) && num(q.p.c[q.p.d])<0 && !((q.p.d-q.q.d)&1)) ||
       !qf_deriv(&d,&q) || (base && !qf_op(&d,DIV,&d,&q)) ||
       !qf_read(r,x,&p) || qp_zero(&p.p) || !qf_op(&p,DIV,&p,&d)) return false;
    bool varying=p.p.d || p.q.d;
    if(base && varying) {
        /* phase = a log Q. At infinity (or a zero/pole of Q at
           x=0), D acts diagonally on leading terms in x. A pole
           of the weight forces (iz*d/dz+lambda)B=A for nonzero
           real lambda. Logarithmic derivatives are bounded here.
           Project to the character of A, so W=B/A is rational
           in z. Nonresonance makes W bounded at 0 and infinity;
           it has no finite poles, and must vanish where A has
           fractional order. Thus no such W exists. */
        if(w.hyp || (den(s)==1 && num(s)) || (den(c)==1 && num(c))) return false;
        return p.p.d>p.q.d || (isint(p.q.c[0],0) &&
               (isint(q.p.c[0],0) || isint(q.q.c[0],0)));
    }
    if(p.q.d && q.p.d==1) return true;
    for(int j=0;p.p.d || p.q.d;j++) {
        if(j==8 || !qf_deriv(&p,&p) || !qf_op(&p,DIV,&p,&d)) return false;
    }
    E sum=add(s,c);
    if(varying && (isint(s,1) || isint(c,1) || isint(sum,0))) return true;
    return op(sum)==NUM && !(den(s)==1 && num(s)%2) &&
           !(den(c)==1 && num(c)%2) && !(den(sum)==1 && !(num(sum)%2));
}

/* If t is a transcendental primitive over K, r in K nonzero and a
   rational noninteger, r t^a is elementary integrable only if r/Dt
   is constant. In K(y), y^n=t, nonzero finite primes are normal.
   Liouville's exact part thus has no poles there; logarithmic parts
   reduce to K and Dlog y, both invariant under y -> zeta y. In the
   character of y^(n*a) the primitive must be a Laurent polynomial.
   Its bottom term is (r/((a+1)Dt)) t^(a+1); higher coefficients are
   successive scaled (D/Dt) derivatives. They can terminate only for
   a constant: a nonconstant terminating chain gives a primitive of
   Dt in K. This also applies after algebraic extensions of K.

   Use a positive unbounded tail to certify a real branch. For log U
   and rational or exp(rational) companions, monodromy around a zero
   of U proves transcendence. With another log V as coefficient we
   require coprime polynomials. For log(log U) the normal simple pole
   at log U=0 excludes a primitive in C(x,log U). */
static bool log_power(E f,E x,E u)
{
    if(op(f)!=SQRT && (op(f)!=POW || cas_exact_den(right(f))<=1 || num(right(f))<0))
        return false;
    QFrac q,p;
    if(!qf_read(left(u),x,&q) || q.p.d<=q.q.d || num(q.p.c[q.p.d])<0) return false;
    E a=left(f);
    if(a==u || (op(a)==LOG && left(a)==u)) return true;
    if(op(a)!=MUL && op(a)!=ADD) return false;
    E v=left(a)==u?right(a):right(a)==u?left(a):0;
    if(!v) return false;
    int k=op(v);
    if(!qf_read(k==LOG || k==EXP?left(v):v,x,&p) || p.p.d<p.q.d ||
       num(p.p.c[p.p.d])<=0) return false;
    if(k!=LOG) return true;
    if(p.p.d==p.q.d) return false;
    if(op(a)==ADD) return true;
    QPoly h;
    return !q.q.d && !p.q.d && qp_gcd(&h,&q.p,&p.p) && !h.d;
}

E risch_domain617(E f,E x,bool *proved,bool *empty)
{
    if(scratch_available()<6200) return 0;
    int budget=128;
    E u=coordinate(f,x,false,&budget);
    if(!u || cas_sum_parameters(f,x) || contains_kind(f,REAL) ||
       contains_kind(f,IMAG) || contains_kind(f,INF)) return 0;
    E t=var('|');
    if(t==x || depends(f,t)) return 0;
    int k=op(u);
    /* Principal inverse functions have a fixed complementary sign.
       Use the algebraic form for construction only. Keep the inverse
       function's interval when the composition cancels outright. */
    int a=op(left(u));
    if(a>=ASIN && a<=ATAN) {
        E v=left(left(u)),one=integer(1),s=power(v,integer(2));
        E h=unary(SQRT,a==ATAN?add(one,s):sub(one,s));
        if(a!=ATAN && !cas_branch_input(h,x,0,0)) { *empty=true; return 0; }
        E y;
        if(a==ATAN) y=k==TAN?v:divide(k==SIN?v:one,h);
        else if(k==TAN) y=a==ASIN?divide(v,h):divide(h,v);
        else if(k-SIN!=a-ASIN) y=h;
        else if(f==u) y=v;
        else return 0;
        E reduced=cas_guarded_subst(f,u,y);
        if(!cas_branch_input(reduced,x,0,0)) { *empty=true; return 0; }
        bool ignored=false;
        return cas_risch_mode(reduced,x,&ignored,true);
    }
    bool unit=k==SIN || k==COS || k==TANH;
    E lo=unit?integer(-1):k==COSH?integer(1):0,hi=unit?integer(1):0;
    E g=cas_guarded_subst(f,u,t);
    if(!cas_branch_input(g,t,lo,hi)) { *empty=true; return 0; }
    if(k==LOG?log_power(f,x,u):weighted(f,x,u)) { *proved=true; return 0; }
    E scale=integer(1);
    E h=chart(x,u,t,g,&scale);
    if(!h || depends(h,x) || !depends(h,t) || op(scale)!=NUM) return 0;
    if(!cas_branch_input(h,t,lo,hi)) { *empty=true; return 0; }
    E y=risch_plain(h,t,proved);
    if(!y && !*proved) y=risch_mixed68(h,t,proved);
    return y?mul(scale,subst(y,t,u)):0;
}
