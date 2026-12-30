/* F in Q(x,t), t=tan(u), u nonconstant rational, on an open real
   log branch. Put w=exp(-2iu), phi=2u. The weight R and drift v
   are rational in x; b is a nonzero real constant. Suppose F truly
   depends on w. Conjugation exchanges w=0,infinity, so F has an
   ordinary zero or pole over C(x). Its nonintegral log residue in
   exp(i v) F^(i b) forces the same Laurent RDE as in risch_harmonic:
       DY + i (Dv + b Dlog F) Y = R.
   Y must vanish at each ordinary divisor of F, hence is nonconstant
   in w. At a positive highest or negative lowest exponent j write
   F ~ c(x) w^d and Y ~ a(x) w^j at that end. Then
       Dlog a + i b Dlog c = -i D(v-j phi) - b d Dphi.
   The left side has only simple poles with residues in Z+i b Z,
   the right is exact. Hence a,c constant, d=0 and Dv=j Dphi.
   Conjugation of F gives the same condition on c at the other end.

   A second test applies even when both end values are constant.
   Assume R dx has at most simple poles wherever phi is regular and
   no worse poles than dphi elsewhere, including infinity. Take each
   x-valuation over C(w). If phi is regular, a pole of Y would give
   a pole of order >=2 in the differential, since ord Y+i b ord F
   cannot vanish. At a pole of phi, divide by Dphi. A pole of Y
   with leading coefficient L(w) would give the homogeneous equation
       w L'/L = j - i b w F_*'/F_*,
   where F_* is the leading coefficient of F in this x-valuation.
   Comparing residues forces F_* constant and L a multiple of w^j.
   But that coefficient of Y is constant in x. Thus Y has no poles
   in x and is independent of x. Evaluating at w=0 now forces R/Dphi
   constant, so (Dlog F)/Dphi is independent of x too. In the series
   log(F/F(0)) every coefficient h_k, k>0, then satisfies
       Dh_k - i k h_k Dphi = const * Dphi.
   Its only rational solution is constant, by the same log-derivative
   argument. This contradicts any certified dependence of F on x. */
#include "qfield.h"

typedef struct { E arg,x,t; QFrac *q; int divisor; } Circle;
static E one(void) { return integer(1); }
static E first_wave(E u) {
    int k=op(u);
    tick();
    if(k>=SIN && k<=TAN) return left(u);
    if(k==ABS) return first_wave(left(u));
    if(k<ADD || k>NEG) return 0;
    E a=first_wave(left(u));
    return a || !right(u)?a:first_wave(right(u));
}
/* Re(1+i t)^n and Im(1+i t)^n have ratio tan(n u).
   All occurrence frequencies must be verified rational multiples. */
static E wave(Circle *c,int kind,E arg) {
    int n=c->divisor;
    if(arg!=c->arg) {
        QFrac *q=c->q;
        if(!qf_read(arg,c->x,q+1) || !qf_op(q+1,DIV,q+1,q) ||
           q[1].q.d || q[1].p.d) return 0;
        E a=cas_scale(n,q[1].p.c[0]);
        if(cas_exact_den(a)!=1) return 0;
        n=num(a);
    }
    if(kind!=TAN) {
        if(n%2) return 0;
        n/=2;
    }
    if(!n || n< -5 || n>5) return 0;
    E u=one(),v=integer(0),t=n<0?neg(c->t):c->t;
    for(int i=0;i<(n<0?-n:n);i++) {
        E h=cas_sub_mul(u,t,v);
        v=cas_add_mul(v,t,u); u=h;
    }
    if(kind==TAN) return node(DIV,v,u);
    E p=power(u,integer(2)),q=power(v,integer(2));
    E a=kind==SIN?mul(integer(2),mul(u,v)):sub(p,q);
    return node(DIV,a,add(p,q));
}
/* Only within a product under the logarithm may absolute values
   be discarded. The original expression is retained in the answer. */
static E convert(Circle *c,E f,bool logarithm) {
    tick();
    int k=op(f);
    if(f==c->x || k==NUM) return f;
    E a=left(f),b=right(f);
    if(k>=SIN && k<=TAN) return wave(c,k,a);
    if(k==ABS && logarithm) return convert(c,a,true);
    if(k<ADD || k>NEG || (k==POW && (cas_exact_den(b)!=1 ||
       num(b)<-32 || num(b)>32))) return 0;
    bool strip=logarithm && k!=ADD && k!=SUB;
    a=convert(c,a,strip);
    if(!a) return 0;
    if(k==NEG) return node(k,a,0);
    b=convert(c,b,strip);
    return b?node(k,a,b):0;
}

/* A difference under a defined specialization is a nonzero rational
   identity witness. Agreement is never taken as proof of equality.
   469^2=-1 mod 1009, so t=469 tests the end value t=i. */
enum { P=1009, IROOT=469 };
static int power_mod(int a,int n,int p) {
    int r=1;
    if(n<0) { if(!a) return -1; n+=p-1; }
    for(;n;n>>=1,a=a*a%p) if(n&1) r=r*a%p;
    return r;
}
static int modpow(int a,int n) { return power_mod(a,n,P); }
/* Several circular phases P_j in Q(x). A real F in their waves may
   have an elementary mode only if F depends on the phases along v
   alone, modulo constants. Choose a lattice basis modulo constants,
   z_j=exp(i P_j). The z_j are independent by the logarithmic
   derivative argument above. Genuine variation of F gives an ordinary
   divisor (a real Laurent unit has zero exponent). Thus Y is Laurent
   and has a zero. Expose any nonzero vertex n of conv(supp Y U {0})
   by a generic weight. The two leading terms in the RDE give
       Dlog a + i b Dlog c = -i D(v + n.P) + b D(d.P),
   with a,c in C(x)* and d the leading exponent of F. Residues force
   a,c constant, then d=0 and v+n.P constant. Only one n can work.
   Hence Y is supported on one line and all ordinary factors of F
   divide Y. Widths add in products, so every such factor is supported
   on a translate of the line. A transverse Laurent unit is excluded
   by reality (conjugation negates all exponents). For constant v no
   vertex can work.

   For an exact additive functional L killing constants and v, F must
   therefore be invariant under P -> P+s L(P) at any character. Build
   L(P) by a determinant of rational differences at three integers,
   BEFORE reducing mod 277. This also kills rational multiples of v,
   even when their denominators divide 277. In F_1109, 16 has order
   277 and 354^2=-1. Compare two images using those phases. As in
   risch_modes, identities survive: after clearing denominators, group
   exponentials by phase modulo constants, then separate the rational
   constant shifts over Q(i)(x) by Lindemann-Weierstrass. A discrepancy
   is a certificate; singular images and agreement are inconclusive. */
enum { FIELD=1109, ORDER=277, IMAGINARY=354 };
typedef struct { int at,u,v,step; } Direction;
static int image(const Circle *,E,int,int,int,const Direction *);
static int circular(const Circle *c,E f,const Direction *s) {
    int k=op(f),p=FIELD;
    E a=left(f);
    int l=image(c,a,s->at,0,ORDER,NULL);
    int m=image(c,a,s->at+1,0,ORDER,NULL);
    int h=image(c,a,s->at+2,0,ORDER,NULL);
    if(l<0 || m<0 || h<0) return -1;
    int d=((m-l)*s->v-(h-l)*s->u)%ORDER;
    int n=(m+s->step*d+ORDER)%ORDER;
    int z=power_mod(16,n,p),t=power_mod(16,ORDER-n,p);
    int cs=(z+t)*((p+1)/2)%p;
    int sn=(p+t-z)*IMAGINARY%p*((p+1)/2)%p;
    if(k==TAN) return cs?sn*power_mod(cs,p-2,p)%p:-1;
    return k==COS?cs:sn;
}
static int image(const Circle *c,E f,int x,int t,int p,const Direction *s) {
    tick();
    if(f==c->x) return x;
    if(f==c->t) return t;
    int k=op(f);
    if(k==NUM) {
        int q=den(f)%p;
        return q?((num(f)%p+p)%p)*power_mod(q,p-2,p)%p:-1;
    }
    /* Negative step is used only for a guess, never a certificate. */
    if(s && s->step<0 && k==EXP) return s->at+1;
    if(s && k>=SIN && k<=TAN) return circular(c,f,s);
    if(k<ADD || k>NEG) return -1;
    int a=image(c,left(f),x,t,p,s);
    if(a<0) return -1;
    if(k==NEG) return (p-a)%p;
    if(k==POW) {
        E b=right(f);
        if(cas_exact_den(b)!=1 || num(b)<-32 || num(b)>32) return -1;
        return power_mod(a,num(b),p);
    }
    int b=image(c,right(f),x,t,p,s);
    if(b<0) return -1;
    if(k==ADD) return (a+b)%p;
    if(k==SUB) return (a+p-b)%p;
    if(k==MUL) return a*b%p;
    return b?a*power_mod(b,p-2,p)%p:-1;
}
static int value(const Circle *c,E f,int x,int t) { return image(c,f,x,t,P,NULL); }
static bool transverse(Circle *c,E f,E weight,E drift) {
    QFrac *q=c->q;
    if(!qf_read(weight,c->x,q) || qp_zero(&q->p) ||
       !qf_read(drift,c->x,q)) return false;
    if(op(f)==ABS) f=left(f);
    for(int j=1;j<=5;j++) {
        Direction d={j,0,1,0};
        if(q->p.d || q->q.d) {
            int a=image(c,drift,j,0,ORDER,NULL);
            int b=image(c,drift,j+1,0,ORDER,NULL);
            int h=image(c,drift,j+2,0,ORDER,NULL);
            if(a<0 || b<0 || h<0 || (a==b && b==h)) continue;
            d.u=b-a; d.v=h-a;
        }
        int y=image(c,f,j,0,FIELD,&d);
        if(y<0) continue;
        d.step=1;
        int z=image(c,f,j,0,FIELD,&d);
        if(z>=0 && z!=y) return true;
    }
    return false;
}
static bool varies(const Circle *c,E f,int fixed,bool x) {
    int prev=-1;
    for(int j=1;j<=5;j++) {
        int y=value(c,f,x?j:fixed,x?fixed:j);
        if(y<0) continue;
        if(prev>=0 && prev!=y) return true;
        prev=y;
    }
    return false;
}
static bool moving(const Circle *c,E f,bool x) {
    for(int j=1;j<=4;j++) if(varies(c,f,j,x)) return true;
    return false;
}
static bool obstruction(Circle *c,E f,E weight,E drift) {
    QFrac *q=c->q,*r=q+1;
    if(!qf_read(weight,c->x,r) || qp_zero(&r->p) ||
       !qf_read(drift,c->x,q+2) || !moving(c,f,false)) return false;
    if(varies(c,f,IROOT,true)) return true;
    if(!moving(c,f,true)) return false;
    int pole=q->p.d-q->q.d;
    /* A zero or nonintegral drift ratio is impossible for every
       rational weight, even one with higher poles. phi=2*arg/divisor. */
    if(qf_deriv(q+3,q) && qf_deriv(q+4,q+2) && qf_op(q+5,DIV,q+4,q+3)) {
        if(q[5].p.d || q[5].q.d) return true;
        E slope=mul(q[5].p.c[0],rat(c->divisor,2));
        if(op(slope)==NUM && (!num(slope) || den(slope)!=1)) return true;
    }
    if(r->p.d-r->q.d>=(pole>0?pole:0)) return false;
    if(!r->q.d) return true;
    /* At a finite pole of R of multiplicity m, phi must have
       pole order >=m-1. Compare these divisors over Q. */
    QPoly *g=&q[2].p;
    return qp_deriv(g,&r->q) && qp_gcd(g,g,&r->q) &&
           qp_div(&q[2].q,&q->q,g);
}

/* Conversely a wave-dependent multiplier may be the derivative
   of the full angle, in a different trigonometric notation.
   Guess a small rational scale; verify it as an identity in Q(x,t). */
static E chain(Circle *c,E f,E weight,E drift,E b) {
    if(op(b)!=NUM) return 0;
    E r=convert(c,weight,false);
    if(!r) return 0;
    E u=divide(c->arg,integer(c->divisor));
    E dt=mul(add(one(),power(c->t,integer(2))),diff(u,c->x));
    E df=add(diff(f,c->x),mul(dt,diff(f,c->t)));
    E d=add(diff(drift,c->x),mul(b,node(DIV,df,f)));
    for(int j=1;j<=6;j++) {
        int a=value(c,r,j,j+1),v=value(c,d,j,j+1);
        if(a<=0 || v<=0) continue;
        int residue=a*modpow(v,P-2)%P;
        for(int m=1;m<=22;m++) {
            int n=residue*m%P;
            if(n>P/2) n-=P;
            if(n< -22 || n>22) continue;
            E k=rat(n,m);
            return qf_bivariate(node(SUB,r,node(MUL,k,d)),c->x,c->t)==1?k:0;
        }
        break;
    }
    return 0;
}
/* In a derivative containing several tangents, express sec^2(P)
   in the tangent already required by the original log. No new
   restriction on the input domain is introduced. */
static E secants(E f,E l) {
    tick();
    int k=op(f);
    if(k<ADD || k>NEG) return f;
    E a=left(f),b=right(f);
    if(k==POW && op(a)==COS && isint(b,2)) {
        E t=node(TAN,left(a),0);
        if(depends(l,t)) return node(DIV,one(),node(ADD,one(),node(POW,t,b)));
    }
    E u=secants(a,l),v=b?secants(b,l):0;
    return u==a && v==b?f:node(k,u,v);
}
/* Several unrelated phase derivatives may be written with tan^2,
   sec^2 or both. Only a formal zero numerator in the sparse tower
   can certify a ratio guessed in the prime field. */
static E mixed_chain(Circle *c,E l,E drift,E b,E weight) {
    if(op(b)!=NUM) return 0;
    E r=secants(weight,l);
    E d=secants(add(diff(drift,c->x),mul(b,diff(l,c->x))),l);
    for(int j=1;j<=4;j++) {
        Direction s={j,0,0,-1};
        int a=image(c,r,j,0,FIELD,&s),v=image(c,d,j,0,FIELD,&s);
        if(a<=0 || v<=0) continue;
        int residue=a*power_mod(v,FIELD-2,FIELD)%FIELD;
        for(int m=1;m<=30;m++) {
            int n=residue*m%FIELD;
            if(n>FIELD/2) n-=FIELD;
            if(n< -18 || n>18) continue;
            E k=rat(n,m);
            return tower_zero(node(SUB,r,node(MUL,k,d)),c->x)?k:0;
        }
        break;
    }
    return 0;
}
E risch_mobile(E l,E drift,E b,E weight,E x,QFrac *q,bool *proved) {
    E arg=first_wave(left(l));
    if(!arg || !qf_read(arg,x,q) || (!q->p.d && !q->q.d)) return 0;
    Circle c={arg,x,var('~'),q,1};
    bool weighted=first_wave(weight)!=0;
    int saved=mark();
    for(;c.divisor<=4;c.divisor++) {
        rewind_pool(saved);
        E f=convert(&c,left(l),true);
        if(!f) continue;
        if(!weighted) { *proved=obstruction(&c,f,weight,drift); return 0; }
        E k=chain(&c,f,weight,drift,b);
        if(k) return k;
    }
    rewind_pool(saved);
    if(weighted) return mixed_chain(&c,l,drift,b,weight);
    *proved=transverse(&c,left(l),weight,drift);
    return 0;
}
