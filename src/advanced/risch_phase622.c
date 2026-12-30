/* Last-stage real phase reductions. All obstructions below use
   Liouville's necessary coefficient equations, never numeric sampling.
   Work in C(x) locally, then give real results on open input arcs. */
#include "qfield.h"
#define Z integer(0)
#define O integer(1)
static bool trig(E f) { return op(f)==SIN || op(f)==COS; }
static bool nz(E f) { return cas_strict_sign(f)!=0; }
static E square(E f) { return cas_pow_int(f,2); }
static E quotient(E f,E a) {
    int s;
    E w=cas_cut_square(a,&s);
    return w && !isint(w,0)?mul(divide(f,w),a):divide(f,a);
}
static E slope(E a,E x) {
    if(polynomial_order(a,x)!=1) return 0;
    E d=diff(a,x);
    return op(d)==NUM && d!=Z && op(subst(a,x,Z))==NUM?d:0;
}

/* For u-v constant, (1+u^2)(1+v^2)=(1+uv)^2+(u-v)^2,
   and D(1+uv)=u'(u+v). Opposite angles use v -> -v. */
static E paired(E f,E x) {
    E q=left(f);
    if(op(f)!=SIN || (op(q)!=ADD && op(q)!=SUB) ||
       op(left(q))!=ATAN || op(right(q))!=ATAN) return 0;
    E a=left(left(q)),b=left(right(q));
    if(op(q)==SUB) b=neg(b);
    E m=slope(a,x);
    if(!m || slope(b,x)!=m) return 0;
    E y=add(O,mul(a,b)),v=sub(subst(a,x,Z),subst(b,x,Z));
    if(op(v)!=NUM) return 0;
    E w=v==Z?y:add(y,unary(SQRT,add(square(y),square(v))));
    return divide(unary(LOG,w),m);
}

typedef struct { E x,linear,logarg,rate,a[5],b[5],u[5]; int n; } Angle;
static bool parse_angle(Angle *p,E q,E c) {
    tick();
    int k=op(q);
    E a=left(q),b=right(q);
    if(k==ADD || k==SUB || k==NEG)
        return parse_angle(p,a,k==NEG?neg(c):c) &&
               (k==NEG || parse_angle(p,b,k==ADD?c:neg(c)));
    if(k==MUL && !depends(a,p->x) && nz(a)) return parse_angle(p,b,mul(c,a));
    if(k==NUM) return true;
    if(k==ATAN) {
        E m=slope(a,p->x);
        if(!m || p->n>=5 || op(c)!=NUM || !num(c)) return false;
        E offset=subst(a,p->x,Z);
        /* The two nonreal poles coincide iff the affine arguments
           agree up to a common sign. Reject every such overlap. */
        for(int i=0;i<p->n;i++)
            if((m==p->a[i] && offset==p->b[i]) ||
               (m==neg(p->a[i]) && offset==neg(p->b[i]))) return false;
        p->a[p->n]=m; p->b[p->n]=offset; p->u[p->n++]=c;
        return true;
    }
    if(k==LOG && !p->logarg && slope(a,p->x)) {
        p->logarg=a; p->rate=c; return nz(c);
    }
    if(q==p->x) { p->linear=add(p->linear,c); return true; }
    return false;
}

/* For even atan multipliers, exp(+/-2 i atan u) is a rational
   rotation (1+/-i u)/(1-/+i u). A simple pole of its product at a
   point regular for the remaining exponential cannot be D R+hR.
   Fractional rotations instead have nonintegral residues in h,
   precluding any poles of R. A nonzero constant drift at infinity
   would force R constant, impossible at any such finite pole. */
static bool rotations(E f,E x) {
    E amp=0;
    if(op(f)==MUL) {
        E a=left(f),b=right(f);
        if(trig(a)) { E t=a; a=b; b=t; }
        if(op(a)!=EXP || op(left(a))!=ATAN) return false;
        amp=left(left(a)); f=b;
    }
    if(!trig(f)) return false;
    Angle p={.x=x,.linear=Z};
    if(!parse_angle(&p,left(f),O) || !p.n) return false;
    if(amp && !slope(amp,x)) return false;
    bool drift=nz(p.linear),rational=true,unit=false,nores=true;
    if(!drift && !(p.linear==Z && p.logarg)) return false;
    for(int i=0;i<p.n;i++) {
        E u=p.u[i];
        bool even=den(u)==1 && num(u)%2==0;
        rational &= even;
        unit |= isint(u,2) || isint(u,-2);
        if(even && !(amp && p.a[i]==slope(amp,x) && p.b[i]==subst(amp,x,Z))) nores=false;
    }
    if(amp) return drift && nores;
    return (rational && unit) || (drift && nores);
}

/* Separate sin(P), cos(P) before collecting rational weights.
   A genuine simple pole in either real component obstructs at
   least one of the independent exponential modes. */
enum { MAXD=12 };
typedef struct { E q,a,b; } Row;
static bool read_row(E f,E x,Row *r,int sign) {
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==ADD || k==SUB || k==NEG)
        return read_row(a,x,r,k==NEG?-sign:sign) &&
               (k==NEG || read_row(b,x,r,k==ADD?sign:-sign));
    E w=integer(sign);
    while(op(f)==MUL || op(f)==DIV) {
        E t=left(f),v=right(f);
        if(op(f)==DIV) { w=divide(w,v); f=t; }
        else if(contains_kind(t,SIN) || contains_kind(t,COS)) { w=mul(w,v); f=t; }
        else { w=mul(w,t); f=v; }
    }
    if(!trig(f) || (r->q && r->q!=left(f))) return false;
    r->q=left(f);
    E *z=op(f)==SIN?&r->a:&r->b;
    *z=add(*z,w);
    return true;
}
static int weight(E v,E x,E *c,bool *pole) {
    int d=polynomial_order(v,x);
    if(d<0 && op(v)==DIV) {
        E a=left(v),b=right(v);
        int m=polynomial_order(a,x);
        if(m<0 || m>1 || polynomial_order(b,x)!=1) return -1;
        E p=diff(a,x),q=diff(b,x);
        if(!nz(q)) return -1;
        E u=sub(mul(subst(a,x,Z),q),mul(subst(b,x,Z),p));
        if(contains_kind(u,REAL)) return -1;
        if(u!=Z && !nz(u)) return -1;
        if(u!=Z) *pole=true;
        v=quotient(p,q);
        d=0;
    }
    if(d<0 || d>MAXD) return -1;
    E *r=cas_dense_poly(v,x,&d);
    for(int i=0;i<=d;i++) c[i]=r[i];
    return d;
}

/* For P=b*x^m+c, a rational solution of R'+i P' R=A is
   polynomial when A is polynomial. If m<0, a zero at 0 of
   order at least 1-m is needed, and deg(R)<=deg(A)+1.
   Solve by ascending pivots in that case and descending otherwise. */
static E oscillatory(E f,E x,bool *proved) {
    Row r={0,Z,Z};
    if(!read_row(f,x,&r,1) || !r.q) return 0;
    E v=r.q;
    bool inv=op(v)==DIV && !depends(left(v),x);
    if(inv) v=right(v);
    int m=polynomial_order(v,x);
    if(m<1 || m>MAXD) return 0;
    E *p=cas_dense_poly(v,x,&m);
    if(m<1 || !nz(p[m]) || (inv && (p[0]!=Z || !nz(left(r.q))))) return 0;
    for(int j=1;j<m;j++) if(p[j]!=Z) return 0;
    E k=inv?divide(left(r.q),p[m]):p[m];
    if(inv) m=-m;
    k=cas_scale(m,k);
    if(contains_kind(k,REAL)) return 0;
    E s[MAXD+1],c[MAXD+1];
    for(int j=0;j<=MAXD;j++) s[j]=c[j]=Z;
    bool pole=false;
    int a=weight(r.a,x,s,&pole),b=weight(r.b,x,c,&pole);
    if(a<0 || b<0) return 0;
    if(pole) { if(!inv) *proved=true; return 0; }
    int d=a>b?a:b;
    E y=Z;
    for(int i=inv?0:d;i>=0 && i<=d;i+=inv?1:-1) {
        if(s[i]==Z && c[i]==Z) continue;
        int n=i+1-m;
        if(n<0 || n>d+1) {
            if(!contains_kind(k,REAL) && !contains_kind(s[i],REAL) && !contains_kind(c[i],REAL))
                *proved=nz(s[i]) || nz(c[i]);
            return 0;
        }
        E l=quotient(c[i],k),h=neg(quotient(s[i],k));
        if(contains_kind(l,REAL) || contains_kind(h,REAL)) return 0;
        E t=add(mul(l,unary(SIN,r.q)),mul(h,unary(COS,r.q)));
        y=cas_add_mul(y,cas_pow_int(x,n),t);
        if(n) {
            s[n-1]=sub(s[n-1],cas_scale(n,l));
            c[n-1]=sub(c[n-1],cas_scale(n,h));
        }
    }
    return y;
}

/* Project first on exp(P(x)), then at T=log(x) -> infinity.
   The algebraic weight has the form
     A x^s T^d (1+B(x)/T+...),  A constant, B polynomial.
   Taking the trace after dividing by that weight gives a rational
   coefficient in C(x,T). The first equation for the primitive is
     R0'+(P'+s/x)R0=1.
   Nonintegral s requires a polynomial vanishing at x=0. This is
   incompatible with its degree at infinity. For s=0 a nonlinear P
   is already impossible. For P'=c!=0 the unique R0 is 1/c and
     R1'+c R1 = B(x)-d/(cx),
   impossible by the simple pole whenever d!=0. Positive leading
   coefficients ensure a common real tail for the input factors. */
typedef struct { E x,t,s,d,phase; } Logs;
static bool polyq(E f,E x,int max) {
    int n=polynomial_order(f,x);
    if(n<0 || n>max) return false;
    int bound=n;
    E *v=cas_dense_poly(f,x,&n);
    if(n!=bound || (n && v[n]==Z)) return false;
    for(int j=0;j<=n;j++) if(op(v[j])!=NUM) return false;
    return true;
}
static bool log_weight(Logs *p,E f) {
    tick();
    E a=left(f),b=right(f);
    if(op(f)==MUL) return log_weight(p,a) && log_weight(p,b);
    if(op(f)==EXP) {
        if(p->phase || !polyq(a,p->x,10)) return false;
        p->phase=a;
        return true;
    }
    E e=O;
    if(op(f)==POW && op(b)==NUM && num(b)>0) { e=b; f=a; }
    else if(op(f)==SQRT) { e=rat(1,2); f=a; }
    else if(op(f)==ABS) f=a;
    if(f==p->x) { p->s=add(p->s,e); return op(p->s)==NUM; }
    int m=polynomial_order(f,p->t);
    if(m<0 || m>8) return false;
    E *c=cas_dense_poly(f,p->t,&m);
    if(op(c[m])!=NUM || num(c[m])<=0) return false;
    for(int j=0;j<m;j++) if(op(c[j])!=NUM) {
        if(!polyq(c[j],p->x,8)) return false;
        int n;
        E *g=cas_dense_poly(c[j],p->x,&n);
        if(num(g[n])<=0) return false;
    }
    p->d=add(p->d,cas_scale(m,e));
    return op(p->d)==NUM;
}
static bool positive_algebraic(E f,E x) {
    tick();
    if(f==x || (op(f)==NUM && num(f)>0)) return true;
    if(op(f)==SQRT || (op(f)==POW && op(right(f))==NUM))
        return positive_algebraic(left(f),x);
    return (op(f)==ADD || op(f)==MUL || op(f)==DIV) &&
           positive_algebraic(left(f),x) && positive_algebraic(right(f),x);
}
static bool logs(E f,E x) {
    E t=unary(LOG,x),a=left(f),b=right(f);
    if(op(f)!=MUL || !depends(f,t)) return false;
    if(op(b)==EXP || (op(b)==POW && right(b)==x)) { E z=a; a=b; b=z; }
    /* The independent exponential has logarithmic derivative of
       positive T-degree. There are no finite special primes in T
       over algebraic functions of x (1/x has nonzero residue).
       For x^x*T^r a positive nonintegral r still forbids a pole at
       T=0. In either case a polynomial coefficient cannot solve. */
    if(op(a)==EXP && polyq(left(a),t,8) && polynomial_order(left(a),t)>=2 &&
       positive_algebraic(b,x)) return true;
    if(op(a)==POW && left(a)==x && right(a)==x &&
       ((op(b)==SQRT && left(b)==t) ||
        (op(b)==POW && left(b)==t && cas_exact_den(right(b))>1))) return true;
    Logs p={x,t,Z,Z,0};
    if(!log_weight(&p,f) || !p.phase) return false;
    int n;
    E *v=cas_dense_poly(p.phase,x,&n);
    return n>0 && v[n]!=Z && (den(p.s)>1 || (p.s==Z && (n>1 || p.d!=Z)));
}

/* exp(c x) |a log(x)+b|, including an expanded quadratic square.
   Subtract the common endpoint value before joining the two arcs. */
static E absolute_log(E f,E x) {
    if(op(f)!=MUL || !contains_kind(f,LOG)) return 0;
    E a=left(f),b=right(f),t=unary(LOG,x);
    if(op(b)==EXP) { E u=a;a=b;b=u; }
    if(op(a)!=EXP || (op(b)!=ABS && op(b)!=SQRT)) return 0;
    E k=slope(left(a),x);
    if(!k || subst(left(a),x,Z)!=Z || !polyq(left(b),t,2)) return 0;
    int n;
    E *p=cas_dense_poly(left(b),t,&n),m,c;
    if(op(b)==ABS && n==1) { m=p[1]; c=p[0]; }
    else if(op(b)==SQRT && n==2 && num(p[2])>0) {
        m=unary(SQRT,p[2]);
        c=divide(p[1],cas_scale(2,m));
        if(op(m)!=NUM || op(c)!=NUM || square(c)!=p[0]) return 0;
    } else return 0;
    if(!nz(m)) return 0;
    E u=cas_add_mul(c,m,t),cut=unary(EXP,neg(divide(c,m)));
    E delta=sub(unary(EINT,left(a)),unary(EINT,mul(k,cut)));
    E value=divide(cas_sub_mul(mul(a,u),m,delta),k);
    return piece(node(LT,u,Z),neg(value),value);
}

/* Double angles are reduced before using the existing Fresnel
   moment routine. Keep the integration variable explicit at q=0. */
static E doubled(E f,E x,int *kind,int *side) {
    E a=left(f),b=right(f);
    if(op(f)==POW && isint(b,2) && trig(a)) b=a;
    else if(op(f)!=MUL || !trig(a) || !trig(b) || left(a)!=left(b)) return 0;
    E q=left(a);
    if(polynomial_order(q,x)!=2) return 0;
    *kind=op(a)==op(b)?COS:SIN;
    *side=*kind==SIN?0:op(a)==SIN?-1:1;
    return mul(integer(2),q);
}
E cas_wave622(E f,E x) {
    if(scratch_available()<4096 || contains_kind(f,IMAG) || contains_kind(f,INF) ||
       contains_kind(f,PIECE)) return 0;
    int k,side;
    E q=doubled(f,x,&k,&side);
    if(q) {
        E g=cas_fresnel620(unary(k,q),x,0,0);
        if(!g) return 0;
        return mul(rat(1,2),!side?g:side<0?sub(x,g):add(x,g));
    }
    return absolute_log(f,x);
}

/* Consider a real branch algebraic over T=exp(i phi), with
   phi=log(u(x))+v(x), u a nonconstant rational function and
   v affine. T is transcendental (imaginary local exponents).
   At T=infinity the root has leading term c*T^r, c!=0, r>0.
   Derivatives of logarithms have no positive powers. The trace
   of the primitive coefficient therefore satisfies
     R'+i*r*(u'/u+v') R=w.
   Imaginary nonzero residues prohibit poles and force zeros of R
   when w=1. For v'=0 at most one such zero is possible by degree.
   A simple pole of w at an ordinary point is also impossible. */
static bool witness(const QFrac *q,int k) {
    for(int i=-2;i<=3;i++) {
        E a=Z,b=Z,t=integer(i);
        for(int j=q->p.d;j>=0;j--) a=cas_add_mul(q->p.c[j],a,t);
        for(int j=q->q.d;j>=0;j--) b=cas_add_mul(q->q.c[j],b,t);
        if(op(a)!=NUM || op(b)!=NUM || b==Z) continue;
        E r=divide(a,b);
        if(op(r)!=NUM || num(r)<=0) continue;
        int64_t n=num(r),d=den(r);
        if(n<=2*d && (k==SIN?n>d:2*n>=d)) return true;
    }
    return false;
}
static bool log_sine(E f,E x) {
    E deno=O;
    if(op(f)==DIV) { deno=right(f); f=left(f); }
    if(op(f)!=SQRT) return false;
    E g=left(f);
    if(op(g)==ADD && left(g)==O && op(right(g))==POW && isint(right(right(g)),2))
        g=left(right(g));
    if(!trig(g)) return false;
    E t=left(g),d=0;
    if(op(t)==ADD || op(t)==SUB) {
        E a=left(t),b=right(t);
        if(op(t)==ADD && op(b)==LOG) { E s=a; a=b; b=s; }
        d=slope(b,x);
        if(!d) return false;
        t=a;
    }
    if(op(t)!=LOG) return false;
    E u=left(t);
    QFrac q;
    if(!qf_read(u,x,&q) || (!q.p.d && !q.q.d) || qp_zero(&q.p)) return false;
    if(d) return deno==O && slope(u,x);
    if(!witness(&q,op(g))) return false;
    if(deno!=O) {
        /* Denominator coprime to u's numerator and denominator,
           squarefree, and nonconstant. */
        QFrac m;
        QPoly c;
        return qf_read(deno,x,&m) && m.p.d && !m.q.d &&
               squarefree_mod(m.p.c,m.p.d) &&
               qp_gcd(&c,&m.p,&q.p) && !c.d && qp_gcd(&c,&m.p,&q.q) && !c.d;
    }
    return q.p.d && q.q.d;
}

/* y^2=sin(log x), T=exp(i log x), D=x d/dx. Project a finite
   Laurent weight in x over the elliptic field C(T,y). For x^j,
   j != 0, an odd primitive is x^j y R(T), with
     i T R'+(j+cot/2) R=1+cot/2.
   No poles at +/-1 (residue 1/2), nor at 0 or infinity by the
   real part j. Thus R=1 and j=1 are forced. For j=0 the cot
   term is exact. The residual y dT/T has zero residues and could
   only be exact, with odd primitive y R(T). Its only poles are
   double at 0 and infinity, forcing R constant, impossible. */
static bool elliptic_weight(E f,E x) {
    if(op(f)!=MUL) return false;
    E u=unary(LOG,x),s=unary(SIN,u),c=unary(COS,u);
    E h=add(O,divide(c,cas_scale(2,s)));
    E a=left(f),b=right(f);
    if(a==h) { E t=a;a=b;b=t; }
    if(b!=h || op(a)!=MUL) return false;
    E y=unary(SQRT,s),w=left(a)==y?right(a):right(a)==y?left(a):0;
    QFrac r;
    if(!w || !qf_read(w,x,&r)) return false;
    for(int i=0;i<r.q.d;i++) if(r.q.c[i]!=Z) return false;
    for(int i=0;i<=r.p.d;i++) if(i!=r.q.d && r.p.c[i]!=Z) return true;
    return false;
}

/* For sqrt(1+x^j exp(P)) the leading exp(P/2) coefficient
   gives R'+(P'/2+j/(2x))R=1. Projection also works when
   multiplying by exp(Q) with deg Q>=2 and P linear, since
   exp(P) and exp(Q) are independent then. */
static bool exponential_root(E f,E x) {
    bool extra=false;
    if(op(f)==MUL) {
        E a=left(f),b=right(f);
        if(op(a)==SQRT) { E u=a; a=b; b=u; }
        if(op(a)!=EXP || !polyq(left(a),x,8)) return false;
        int n;
        E *v=cas_dense_poly(left(a),x,&n);
        if(n<2 || v[n]==Z) return false;
        extra=true;
        f=b;
    }
    if(op(f)!=SQRT) return false;
    E g=left(f);
    if(!extra && op(g)==MUL) {
        /* T=exp(kx+c), y^2=1+U/T, U=x, h=U'/U-k.
           D(Ty)=k Ty+Uh/(2y). The remainder Uh/y can only
           have an odd logarithmic part proportional to h/y:
           in C(x,y) no pole of an exact term is possible at
           a normal prime, nor at y=0 since y'=h(y-1/y)/2.
           The only special primes are y=+/-1 and infinity
           (another would make T algebraic). Their principal
           parts require a rational logarithmic derivative
           with nonzero constant at infinity. Therefore only
           D log((y-1)/(y+1))=h/y remains, with constant
           coefficient, not the nonconstant U. */
        E a=left(g),b=right(g);
        if(op(b)==EXP) { E t=a;a=b;b=t; }
        return op(a)==EXP && slope(left(a),x) && op(b)==ADD &&
            ((left(b)==a && right(b)==x) || (right(b)==a && left(b)==x));
    }
    if(op(g)!=ADD) return false;
    E t=left(g)==O?right(g):right(g)==O?left(g):0;
    bool shifted=false;
    if(op(t)==MUL || op(t)==DIV) {
        if(right(t)==x) t=left(t);
        else if(op(t)==MUL && left(t)==x) t=right(t);
        else return false;
        shifted=true;
    }
    if(op(t)!=EXP || !polyq(left(t),x,8)) return false;
    int n;
    E *v=cas_dense_poly(left(t),x,&n);
    return n>0 && v[n]!=Z && (extra?n==1:n>1 || shifted);
}

E risch_phase622(E f,E x,bool *proved) {
    if(scratch_available()<6500 || contains_kind(f,IMAG) || contains_kind(f,REAL) ||
       contains_kind(f,PIECE) || contains_kind(f,INF) || cas_sum_parameters(f,x)) return 0;
    if((contains_kind(f,EXP) && exponential_root(f,x)) || (contains_kind(f,LOG) && logs(f,x))) { *proved=true;return 0; }
    if(contains_kind(f,SIN) || contains_kind(f,COS)) {
        if(contains_kind(f,LOG) && contains_kind(f,SQRT) &&
           (log_sine(f,x) || elliptic_weight(f,x))) { *proved=true;return 0; }
        E y=paired(f,x);
        if(y) return y;
        if(rotations(f,x)) { *proved=true; return 0; }
        int k,side;
        E t=doubled(f,x,&k,&side);
        if(t) f=unary(k,t);
        E g=oscillatory(f,x,proved);
        if(t || (g && contains_kind(g,REAL))) return 0;
        return g;
    }
    return 0;
}

