/* A local Liouville obstruction for two independent exponential modes.

   Use z=tan(u/2) for circular waves, z=exp(u) otherwise, and likewise
   for t. Each chart is birational over C to exp(i*u) or exp(u). The
   phases below are nonconstant real monomials plus constants. If no
   nonzero integral combination of the two exponents is constant, their
   exponentials are algebraically independent over C(x). Indeed, a
   shortest rational linear relation between the exponential monomials,
   divided by one term and differentiated, would force a rational log
   derivative to be a nonzero polynomial.

   At a normal prime t-r (Dt != 0 there), an exact derivative with a pole
   has order at least two. A logarithmic derivative has at most a simple
   pole, with coefficient an integer times Dt mod (t-r). Thus Liouville's
   theorem, tracing down algebraic extensions, requires the differential
   residue of a simple pole to be constant. We certify dependence on z
   by two exact specializations in the rational function field, never by
   sampling a real curve. Failure to certify means only "inconclusive". */
#include "qfield.h"

typedef struct { E x,arg[2],var[2]; int sign[2]; bool reciprocal,mixed; } Modes;
typedef struct { E p,q; } Fraction;
static E one(void) { return integer(1); }
static E zero(void) { return integer(0); }

/* Positive rational square of a provably nonzero real coefficient. */
E risch_coefficient_square(E a)
{
    int k=op(a);
    if(k==NEG) return risch_coefficient_square(left(a));
    if(k==SQRT && cas_exact_num(left(a))>0) return left(a);
    E q;
    if(k==NUM && num(a)) q=mul(a,a);
    else if(k==MUL || k==DIV) {
        E l=risch_coefficient_square(left(a)),r=risch_coefficient_square(right(a));
        if(!l || !r) return 0;
        q=binary(k,l,r);
    } else return 0;
    return cas_exact_num(q)>0?q:0;
}
static E coefficient(E u,E x,int *degree)
{
    if(u==x) { *degree=1; return one(); }
    CasView view_u=cas_view(u);
    int k=view_u.kind;
    E l=view_u.x,r=view_u.y;
    if(k==POW && l==x && cas_exact_den(r)==1 && num(r)>0) {
        *degree=num(r);
        return one();
    }
    if(k==NEG) return coefficient(l,x,degree);
    if(k==ADD || k==SUB) {
        if(op(r)==NUM || op(r)==PI) return coefficient(l,x,degree);
        if(op(l)==NUM || op(l)==PI) return coefficient(r,x,degree);
    }
    if(k!=MUL && k!=DIV) return 0;
    if(k==MUL && depends(r,x)) { E t=l; l=r; r=t; }
    E a=risch_coefficient_square(r),b=coefficient(l,x,degree);
    if(!a || !b) return 0;
    E c=binary(k,b,a);
    return cas_exact_num(c)>0?c:0;
}
static bool perfect(int n)
{
    int lo=1,hi=46340;
    while(lo<=hi) {
        int m=(lo+hi)/2;
        if(m*m==n) return true;
        if(m*m<n) lo=m+1;
        else hi=m-1;
    }
    return false;
}
static bool independent(const Modes *m)
{
    int p=0,q=0;
    E a=coefficient(m->arg[0],m->x,&p),b=coefficient(m->arg[1],m->x,&q);
    if(!a || !b) return false;
    if(p!=q || m->sign[0]!=m->sign[1]) return true;
    E c=divide(a,b);
    return op(c)==NUM && (!perfect(num(c)) || !perfect(den(c)));
}

static bool wave(Modes *m,E f,Fraction *v)
{
    int k=op(f),sign=k>=SIN && k<=TAN?1:-1;
    E u=left(f);
    int i=0;
    while(i<2 && m->arg[i] && (m->arg[i]!=u || m->sign[i]!=sign)) i++;
    if(i==2) return false;
    m->arg[i]=u; m->sign[i]=sign;
    E t=m->var[i];
    if(k==EXP) { *v=(Fraction){t,one()}; return true; }
    E s=power(t,integer(2)),a=add(one(),s),b=mul(integer(2),t);
    E sn=sign>0?b:sub(s,one()),cs=sign>0?sub(one(),s):a;
    v->p=k==COS || k==COSH?cs:sn;
    v->q=k==TAN || k==TANH?cs:(sign>0?a:b);
    /* The second chart -cot(u/2) has the same flow and brings a pole
       at infinity, e.g. 1/(1+cos(u)), to the ordinary point zero. */
    if(m->reciprocal && sign>0 && k!=TAN) v->p=neg(v->p);
    return true;
}
static bool polynomial(E p,E x,QPoly *q)
{
    QFrac f;
    if(!qf_read(p,x,&f) || f.q.d || !isint(f.q.c[0],1)) return false;
    if(!q) return !qp_zero(&f.p);
    *q=f.p;
    return true;
}
/* Every inverted polynomial must be a product of nonzero univariates.
   A mixed denominator could have a moving pole or a changing order. */
static bool separated(const Modes *m,E p)
{
    tick();
    if(op(p)==MUL) return separated(m,left(p)) && separated(m,right(p));
    if(op(p)==NEG || op(p)==POW) return separated(m,left(p));
    int i=depends(p,m->var[0])?0:1;
    return !depends(p,m->var[1-i]) && polynomial(p,m->var[i],NULL);
}
/* Keep arithmetic unevaluated until qf_read can reject every inexact
   intermediate. In particular, do not round and then cancel large powers. */
static E product(E a,E b)
{
    return isint(a,1)?b:isint(b,1)?a:node(MUL,a,b);
}
static E specialize(E f,E z,E c)
{
    tick();
    if(f==z) return c;
    if(op(f)<ADD) return f;
    return node(op(f),specialize(left(f),z,c),specialize(right(f),z,c));
}
/* Build N(z,t)/(A(z) B(t)), keeping a common denominator BEFORE
   specialization. In particular, specialization cannot hide higher poles. */
static bool expand(Modes *m,E f,Fraction *a,int room)
{
    tick();
    /* Allow three expression levels for a chart and two for the cross
       products in each addition. Decline before hitting the pool limit. */
    if(room<3) return false;
    int k=op(f);
    if(k==NUM) { *a=(Fraction){f,one()}; return true; }
    if((k>=SIN && k<=TAN) || (k>=SINH && k<=EXP)) return wave(m,f,a);
    room-=k==ADD || k==SUB?2:1;
    if(k<ADD || k>NEG || !expand(m,left(f),a,room)) return false;
    if(k==NEG) { a->p=node(NEG,a->p,0); return true; }
    if(k==POW) {
        E e=right(f);
        if(cas_exact_den(e)!=1 || num(e)<-ROOT_DEG || num(e)>ROOT_DEG)
            return false;
        if(num(e)<0) {
            if(!m->mixed && !separated(m,a->p)) return false;
            E t=a->p; a->p=a->q; a->q=t; e=neg(e);
        }
        a->p=node(POW,a->p,e); a->q=node(POW,a->q,e);
        return true;
    }
    Fraction b;
    if(!expand(m,right(f),&b,room)) return false;
    if(k==DIV) {
        if(!m->mixed && !separated(m,b.p)) return false;
        E t=b.p; b.p=b.q; b.q=t;
    }
    if(k==MUL || k==DIV) a->p=product(a->p,b.p);
    else if(a->q==b.q) { a->p=node(k,a->p,b.p); return true; }
    else a->p=node(k,product(a->p,b.q),product(b.p,a->q));
    a->q=product(a->q,b.q);
    return true;
}

/* One real circular phase. The caller checks numerator times
   denominator on the real half-angle chart. A positive value at
   its omitted point would persist nearby by continuity. */
E risch_circle_chart(E f,E z,E *phase) {
    Modes m={.var={z,var('!')},.mixed=true};
    Fraction g;
    if(!expand(&m,f,&g,40) || m.sign[0]!=1 || m.arg[1]) return 0;
    *phase=m.arg[0];
    return node(DIV,g.p,g.q);
}

/* Keep only the roots of multiplicity one at which the chart derivative
   does not vanish. The exceptional factors are t^2+1 and t respectively. */
static bool ordinary(const QPoly *q,int sign,QPoly *s)
{
    QPoly d,g,h;
    if(!q->d || !qp_deriv(&d,q) || !qp_gcd(&g,q,&d) || !qp_div(s,q,&g))
        return false;
    if(g.d && (!qp_gcd(&h,s,&g) || !qp_div(s,s,&h))) return false;
    QPoly v={2,{one(),zero(),one()}};
    if(sign<0) { v.d=1; v.c[0]=zero(); v.c[1]=one(); }
    return qp_gcd(&h,s,&v) && qp_div(s,s,&h) && s->d;
}

/* Higher poles. For affine phases write Dt=b H(t), Dz=a K(z),
   where H,K are t or 1+t^2 and a,b include the half-angle factors.
   Use local time s=b dx at t=alpha, z=c. The formal flow satisfies
   t'=H(t), z'=rho K(z), rho=a/b. At a normal pole this gives a
   Laurent embedding over C(x,c) (x goes to x+s/b). A derivative has
   zero s^-1 coefficient, a logarithmic derivative has b times its
   valuation, independent of c. Thus a varying s^-1 coefficient rules
   out an elementary primitive even when higher pole terms cancel.

   If the pole's phase has degree d>1, use s=b(X^d-x^d), X=x at s=0.
   Now t'=H(t) and dX/ds=x^(1-d)/(bd)*(1+s/(b x^d))^(1/d-1).
   For a genuine order m pole with leading coefficient G(c), the
   lowest x power of the residue of f dX is x^(1-dm), multiplied by
   G(c) H(alpha)^(-m) binom(1/d-1,m-1)/(d b^m), nonzero. Indeed a
   higher t term raises this exponent by d, and each variation of z
   contributes a positive power x^e through X^e-x^e with e>0. Thus
   merely certifying G(c)!=0 suffices in this case (r=0 sentinel).

   This is a one-sided exact test. We reduce a characteristic-zero
   identity at a simple root of the exact multiplicity factor mod P.
   The root lifts by Hensel's lemma and every division below is by a
   unit. A nonzero reduction disproves the identity in characteristic
   zero. Missing roots, bad reduction or zero residues prove nothing. */
/* All primes exceed 2*ROOT_DEG. Their cubes fit in a signed int. */
_Static_assert(2*ROOT_DEG<89,"Increase the residue primes and check accumulators");
typedef struct { int p,r; } Field;
typedef struct { int u,v; } Quad; /* u+rho*v, rho^2=r rational */
typedef struct { E z,t; Quad *zs,*ts; Field h; } Flow;

static int inverse(int a,int p)
{
    int b=1;
    for(int n=p-2;n;n>>=1,a=a*a%p) if(n&1) b=b*a%p;
    return b;
}
static int reduced(E c,int p)
{
    if(op(c)!=NUM || !(den(c)%p)) return -1;
    return (num(c)%p+p)*inverse(den(c)%p,p)%p;
}
static Quad combine(Quad a,Quad b,int sign,int p)
{
    return (Quad){(a.u+p+sign*b.u)%p,(a.v+p+sign*b.v)%p};
}
static Quad times(Quad a,Quad b,Field h)
{
    return (Quad){(a.u*b.u+h.r*a.v*b.v)%h.p,(a.u*b.v+a.v*b.u)%h.p};
}
static Quad convolution(const Quad *a,const Quad *b,int k,Field h)
{
    /* At most 62 products of residues below 241, so no overflow. */
    int u=0,v=0;
    for(int j=0;j<=k;j++) {
        Quad x=a[j],y=b[k-j];
        u+=x.u*y.u+h.r*x.v*y.v;
        v+=x.u*y.v+x.v*y.u;
    }
    return (Quad){u%h.p,v%h.p};
}
static void flow(Quad *a,int n,int c,int sign,bool other,Field field)
{
    a[0]=(Quad){c,0};
    for(int i=1;i<n;i++) {
        Quad h=sign<0?a[i-1]:convolution(a,a,i-1,field);
        if(i==1 && sign>0) h.u=(h.u+1)%field.p;
        if(other) h=(Quad){field.r*h.v%field.p,h.u};
        a[i]=times(h,(Quad){inverse(i,field.p),0},field);
    }
}
/* Descending order permits in-place squaring. */
static void multiply_series(Quad *a,const Quad *b,int n,Field h)
{
    tick();
    while(n>0) { n--; a[n]=convolution(a,b,n,h); }
}
static bool series(const Flow *w,E f,Quad *a,int n)
{
    tick();
    if(f==w->z || f==w->t) {
        memcpy(a,f==w->z?w->zs:w->ts,n*sizeof *a);
        return true;
    }
    int k=op(f);
    if(k==NUM) {
        memset(a,0,n*sizeof *a);
        return (a[0].u=reduced(f,w->h.p))>=0;
    }
    if(k<ADD || k>NEG || k==DIV || !series(w,left(f),a,n)) return false;
    if(k==NEG) {
        for(int j=0;j<n;j++) a[j]=combine((Quad){0,0},a[j],-1,w->h.p);
        return true;
    }
    int mem=scratch_mark();
    Quad *b=scratch_try(n*sizeof *b);
    if(!b) return false;
    bool ok=true;
    if(k==POW) {
        int d=num(right(f)); /* expand already checked the exponent */
        memcpy(b,a,n*sizeof *b);
        memset(a,0,n*sizeof *a);
        a[0].u=1;
        while(d>0) {
            if(d&1) multiply_series(a,b,n,w->h);
            d>>=1;
            if(d) multiply_series(b,b,n,w->h);
        }
    } else if(!series(w,right(f),b,n)) ok=false;
    else if(k==MUL) multiply_series(a,b,n,w->h);
    else for(int j=0;j<n;j++) a[j]=combine(a[j],b[j],k==ADD?1:-1,w->h.p);
    scratch_release(mem);
    return ok;
}
/* For order m, [s^-1] N/Q = [s^(m-1)] N/(Q/s^m). Evaluate Q through
   degree 2m-1, even if N vanishes at the chosen point. */
static bool residue_varies(const Modes *m,Fraction f,int i,int order,int root,Field h)
{
    int n=order*2;
    Quad *p=scratch_try(4*n*sizeof *p);
    if(!p) return false;
    Quad *q=p+n,first={0,0};
    Flow w={m->var[1-i],m->var[i],p+2*n,p+3*n,h};
    flow(w.ts,n,root,m->sign[i],false,h);
    bool have=false;
    for(int c=0;c<5;c++) {
        flow(w.zs,n,c,m->sign[1-i],true,h);
        if(!series(&w,f.q,q,n) || !series(&w,f.p,p,order)) return false;
        for(int j=0;j<order;j++) if(q[j].u || q[j].v) return false;
        if(!q[order].u || q[order].v) continue;
        if(!h.r) {
            if(p[0].u) return true;
            continue;
        }
        Quad scale={inverse(q[order].u,h.p),0};
        for(int j=0;j<order;j++) {
            for(int k=1;k<=j;k++)
                p[j]=combine(p[j],times(q[order+k],p[j-k],h),-1,h.p);
            p[j]=times(p[j],scale,h);
        }
        Quad a=p[order-1];
        if(have) {
            /* Norm tests BOTH signs, including a split quadratic algebra. */
            Quad d=combine(a,first,-1,h.p);
            if((d.u*d.u-h.r*d.v*d.v)%h.p) return true;
        } else { have=true; first=a; }
    }
    return false;
}
static bool witness(const Modes *m,Fraction f,int i,int order,const QPoly *s,Field h)
{
    int a[ROOT_DEG+1];
    for(int j=0;j<=s->d;j++) if((a[j]=reduced(s->c[j],h.p))<0) return false;
    for(int t=0;t<h.p;t++) {
        if(!(t%32)) tick();
        if(m->sign[i]>0 ? !((t*t+1)%h.p) : !t) continue;
        int y=a[s->d],dy=0;
        for(int j=s->d-1;j>=0;j--) {
            dy=(dy*t+y)%h.p;
            y=(y*t+a[j])%h.p;
        }
        if(y || !dy) continue;
        int mem=scratch_mark();
        bool found=residue_varies(m,f,i,order,t,h);
        scratch_release(mem);
        if(found) return true;
    }
    return false;
}
static bool higher(const Modes *m,Fraction f,int i,const QPoly *q)
{
    QPoly g,v,y,d;
    if(q->d<2 || !qp_deriv(&d,q) || !qp_gcd(&g,q,&d) || !g.d ||
       !qp_div(&v,q,&g)) return false;
    E slope[2];
    int degree[2];
    for(int j=0;j<2;j++) {
        slope[j]=coefficient(m->arg[j],m->x,&degree[j]);
        if(!slope[j]) return false;
    }
    if(degree[i]==1 && degree[1-i]!=1) return false;
    /* Yun's square-free decomposition over Q, BEFORE reduction. A bad
       prime must never turn two colliding simple poles into a double. */
    for(int order=1;v.d;order++) {
        if(!qp_gcd(&y,&v,&g)) return false;
        if(order>1 && y.d<v.d && qp_div(&d,&v,&y)) {
            static const uint8_t primes[]={241,157,233,97,89};
            for(size_t k=0;k<sizeof primes;k++) {
                int p=primes[k],a=reduced(slope[1-i],p),b=reduced(slope[i],p);
                if(a<=0 || b<=0) continue;
                if(m->sign[i]>0) a=4*a%p;
                if(m->sign[1-i]>0) b=4*b%p;
                Field h={p,a*inverse(b,p)%p};
                if(degree[i]>1) h.r=0;
                if(witness(m,f,i,order,&d,h)) return true;
            }
        }
        if(!qp_div(&g,&g,&y)) return false;
        v=y;
    }
    return false;
}
static bool varies(const Modes *m,Fraction f,int i)
{
    E t=m->var[i],z=m->var[1-i];
    QPoly p,q,s,a,b;
    bool first=true;
    for(int k=0;k<5;k++) {
        E c=integer(k==4?-2:k);
        if(!polynomial(specialize(f.q,z,c),t,&b) || qp_zero(&b) ||
           !polynomial(specialize(f.p,z,c),t,&a)) continue;
        if(first) {
            if(!ordinary(&b,m->sign[i],&s)) return higher(m,f,i,&b);
            p=a; q=b; first=false;
        } else {
            /* Both denominators are constant multiples of the same B(t).
               A nonzero remainder proves unequal residues at some root. */
            if(b.d!=q.d) return false;
            E scale=divide(b.c[b.d],q.c[q.d]);
            if(op(scale)!=NUM || !qp_addmul(&a,&p,0,neg(scale)) ||
               !qp_divrem(&a,&s,NULL)) continue;
            if(!qp_zero(&a)) return true;
        }
    }
    return !first && higher(m,f,i,&q);
}

/* Write u=ln|x|. At a pole in an exponential mode the differential
   residue may still depend on the other mode. A nonzero factor in
   C(u) cannot remove that dependence. This also handles shifts of u
   from different logarithms, without treating them as independent. */
typedef struct { E c,offset; int m,d; } LogPhase;
static E first_log(E f)
{
    if(op(f)==LOG) return f;
    if(op(f)<ADD || op(f)>NEG) return 0;
    tick();
    E a=first_log(left(f));
    return a?a:first_log(right(f));
}
static bool read_log(E atom,E x,LogPhase *p)
{
    E a=left(atom);
    QFrac r;
    if(!atom || !qf_read(op(a)==ABS?left(a):a,x,&r)) return false;
    p->m=r.p.d-r.q.d;
    if(!p->m) return false;
    for(int i=0;i<r.p.d;i++) if(!isint(r.p.c[i],0)) return false;
    for(int i=0;i<r.q.d;i++) if(!isint(r.q.c[i],0)) return false;
    p->c=unary(ABS,r.p.c[r.p.d]);
    return cas_exact_num(p->c)>0;
}
static bool phase_log(E f,E x,E t,LogPhase *p)
{
    E a=first_log(f);
    QFrac z;
    if(!read_log(a,x,p) || !qf_read(subst(f,a,t),t,&z) || z.q.d || !z.p.d) return false;
    p->d=z.p.d;
    p->offset=divide(divide(z.p.c[p->d-1],z.p.c[p->d]),integer(p->m));
    return op(p->offset)==NUM;
}
static bool log_poles(E f,E x)
{
    if(op(f)!=DIV || op(left(f))!=MUL) return false;
    E g=left(left(f)),amp=right(left(f)),t=var('@');
    if(op(amp)==EXP) { E a=g; g=amp; amp=a; }
    if(op(g)!=EXP || !first_log(left(g))) return false;
    E l=first_log(amp);
    LogPhase a,b;
    if(l) {
        if(!read_log(l,x,&a)) return false;
        amp=subst(amp,l,t);
    }
    amp=mul(amp,x);
    if(qf_bivariate(amp,x,t)!=2 || qf_bivariate(diff(amp,x),x,t)!=1) return false;
    Modes m={.x=x,.var={var('!'),var('?')}};
    Fraction v;
    if(!expand(&m,node(DIV,g,right(f)),&v,80) || !m.arg[1] ||
       !phase_log(m.arg[0],x,t,&a) || !phase_log(m.arg[1],x,t,&b)) return false;
    if(a.d==b.d && m.sign[0]==m.sign[1]) {
        if(a.d<2) return false;
        /* For P(m u+log c), the next-to-leading coefficient divided
           by the leading one is offset + d log(c)/m. A logarithm of
           a positive rational is rational only when it is zero.
           Different normalized coefficients rule out proportional
           exponents modulo constants. */
        E u=power(a.c,integer(b.m)),w=power(b.c,integer(a.m));
        if(op(u)!=NUM || op(w)!=NUM || (u==w && a.offset==b.offset)) return false;
    }
    return varies(&m,v,1);
}
/* In exponential coordinates z,w, V in C(z,w) and R in Q(x),
   consider DY + Y DV = R. Independence excludes mixed special
   primes. Every ordinary pole of Y is impossible by comparing orders
   m+1 and either <=m or >=m+2. At z=0 or infinity a pole of V
   dominates. If V is regular there, a pole of Y requires
       Dlog(a) + k Dlog(z) = -D V0(w),   a in C(x,w), k != 0.
   No normal pole of V0 can occur (orders), so V0 is Laurent in w.
   Hence a=c(x)*w^j. Comparing Laurent coefficients makes V0
   constant and then contradicts independence. Likewise for w.
   Y would belong to C(x), impossible for nonconstant V. The same
   pole and Laurent comparison excludes Dlog(a)=n DV, n!=0.
   An exact nonconstant specialization suffices to prove V varies. */
static bool nonconstant(Modes m,Fraction v)
{
    QFrac h;
    E expr=node(DIV,v.p,v.q);
    for(int i=0;i<2;i++) for(int j=1;j<=3;j++) {
        E g=specialize(expr,m.var[1-i],integer(j));
        if(qf_read(g,m.var[i],&h) && (h.p.d || h.q.d)) return true;
    }
    return false;
}
/* Test a rational function of exp(R) and exp(i*S), R,S in Q(x),
   for dependence on nonconstant modes. No independence between the
   supplied phases is assumed. At a good specialization use
      R -> R(a)-R(b) mod 47,   S -> S(a)-S(b) mod 71.
   Both maps are additive and kill constants. In F_283 the element
   64 has order 47. In F_283[i] the unit 87+143*i has order 71 and
   norm 1. Thus every additive relation becomes a multiplicative
   relation, including multiple-angle and phase-sum identities.
   If the expression belonged to C(x), independent changes of the
   nonconstant characters would fix it. Cross multiply the identity
   before specializing. Exponentials of distinct rational functions
   modulo constants are linearly independent over C(x) by the shortest
   relation argument. Within each class, distinct constant shifts
   are algebraic, so Lindemann-Weierstrass separates their exponentials
   over Q(i)(x). Hence the identity survives the specialization above.
   A single unequal pair with invertible denominators disproves it.
   An equal pair or a singular chart proves nothing. */
enum { TEST_P=283, NLOG=5, CIRCLE_ONLY=1, REAL_ONLY=2 };
typedef struct { E atom[NLOG]; int value[NLOG],height[NLOG],n; } Primitives;
typedef struct { E arg[NLOG],skip; bool other[NLOG]; uint8_t circle,hyper; int n,step; } Upper;
typedef struct {
    E x;
    int a,b,at,step;
    bool pure;
    uint8_t axis;
    const Primitives *logs;
    const Upper *upper;
} Character;
static int mod_power(int g,int n,int p) {
    int a=1;
    for(;n;n>>=1,g=g*g%p) if(n&1) a=a*g%p;
    return a;
}
static int image(E f,const Character *c,int p,int point);
/* Rational multiples use one coordinate. The order of its image
   must be prime to the denominator for this specialization. */
static E phase_base(E arg,int m,int *scale) {
    int n=1;
    while(true) {
        if(op(arg)==NEG) n=(m-n)%m;
        else if(op(arg)==MUL && op(left(arg))==NUM) {
            int a=reduced(left(arg),m);
            if(a<0) break;
            n=n*a%m;
            arg=right(arg);
            continue;
        } else if(op(arg)==DIV && op(right(arg))==NUM) {
            int a=reduced(right(arg),m);
            if(a<=0) break;
            n=n*inverse(a,m)%m;
        } else break;
        arg=left(arg);
    }
    if(scale) *scale=n;
    return arg;
}
static int phase_value(E arg,int k,const Character *c) {
    bool circle=k>=SIN && k<=TAN;
    int m=circle?71:47;
    int n=-1,p=TEST_P;
    bool fixed=c->axis==(circle?REAL_ONLY:CIRCLE_ONLY);
    if(c->upper) {
        int scale;
        E a=phase_base(arg,m,&scale);
        for(int i=0;i<c->upper->n;i++) if(c->upper->arg[i]==a)
            n=scale*((i+1)*(i+2)*c->at+(i+1)*(fixed?1:c->upper->step))%m;
    }
    if(n<0) {
        int a=image(arg,c,m,c->a),b=image(arg,c,m,c->b);
        if(a<0 || b<0) return -1;
        n=(a+m-b)*(!c->upper && fixed?1:c->step)%m;
    }
    if(circle) {
        Quad g={87,143},z={1,0};
        Field h={p,p-1};
        for(;n;n>>=1,g=times(g,g,h)) if(n&1) z=times(z,g,h);
        if(k==TAN) return z.u?z.v*inverse(z.u,p)%p:-1;
        return k==SIN?z.v:z.u;
    }
    int t=mod_power(64,n,p);
    if(k==EXP) return t;
    int q=inverse(t,p),u=(t+p-q)%p,v=(t+q)%p;
    if(k==TANH) return v?u*inverse(v,p)%p:-1;
    return (k==SINH?u:v)*((p+1)/2)%p;
}
static int image(E f,const Character *c,int p,int point) {
    tick();
    if(f==c->x) return p==TEST_P && c->pure?-1:point;
    int k=op(f);
    if(k==NUM) return reduced(f,p);
    if(p==TEST_P && c->logs && (k==LOG || k==ATAN)) {
        for(int i=0;i<c->logs->n;i++)
            if(f==c->logs->atom[i]) return c->logs->value[i];
        return -1;
    }
    if(p==TEST_P && ((k>=SIN && k<=TAN) || (k>=SINH && k<=EXP)))
        return phase_value(left(f),k,c);
    if(k<ADD || k>NEG) return -1;
    int a=image(left(f),c,p,point);
    if(a<0) return -1;
    if(k==NEG) return (p-a)%p;
    E b=right(f);
    if(k==POW) {
        if(cas_exact_den(b)!=1 || (!a && num(b)<=0)) return -1;
        if(!a) return 0;
        int n=num(b)%(p-1);
        return mod_power(a,n<0?n+p-1:n,p);
    }
    int v=image(b,c,p,point);
    if(v<0) return -1;
    if(k==DIV) return v?a*inverse(v,p)%p:-1;
    if(k==MUL) return a*v%p;
    return (a+p+(k==ADD?v:-v))%p;
}
/* Outside the character prime, image accepts only Q(x) arithmetic.
   One nonzero image with every denominator invertible certifies a
   nonzero numerator polynomial. Zero or failure proves nothing. */
bool risch_nonzero_rational(E f,E x)
{
    const Character c={.x=x};
    return image(f,&c,71,0)>0 || image(f,&c,47,1)>0 || image(f,&c,71,2)>0;
}
static bool characters(E f,E arg,E x,bool pure,int axis) {
    /* For a logarithm, also validate the original argument in the
       same field. Requiring it to survive avoids identically zero
       denominators lost to simplification when differentiating. */
    for(int i=0;i<5;i++) {
        Character c={x,i+2,i,i+1,1,pure,axis,NULL,NULL};
        int value=-1;
        for(int k=1;k<=3;k++) {
            c.step=k;
            if(arg && image(arg,&c,TEST_P,c.at)<0) break;
            int a=image(f,&c,TEST_P,c.at);
            if(a<0) continue;
            if(value>=0 && value!=a) return true;
            value=a;
        }
    }
    return false;
}
/* A primitive over Q(x) has height 0; over waves of rational phases
   height 1. These two sets together form the bottom primitive layer.
   Higher layers may use earlier ones, never their peers. */
static E argument(E f) {
    E a=left(f);
    return op(f)==LOG && op(a)==ABS?left(a):a;
}
static int collect_primitives(Primitives *t,E f,E x) {
    tick();
    int k=op(f);
    if(k==LOG || k==ATAN) {
        for(int i=0;i<t->n;i++) if(f==t->atom[i])
            return t->height[i]?1+t->height[i]:2;
        E a=argument(f);
        int h=collect_primitives(t,a,x);
        if(h<0 || t->n==NLOG) return -1;
        t->atom[t->n]=f;
        t->height[t->n++]=h;
        return h?1+h:2;
    }
    if(f==x || k==NUM) return 0;
    if((k>=SIN && k<=TAN) || (k>=SINH && k<=EXP)) return 1;
    if(k<ADD || k>NEG) return -1;
    int a=collect_primitives(t,left(f),x);
    if(a<0 || !right(f)) return a;
    int b=collect_primitives(t,right(f),x);
    return b<0 || b>a?b:a;
}
static void set_point(Primitives *t,Character *c,int j,int layer) {
    c->a=j+2; c->b=j; c->at=j; c->step=j;
    for(int i=0;i<t->n;i++) {
        int h=t->height[i];
        t->value[i]=(j*(i+1)+i*i+1)%TEST_P;
        if(layer>=2 && (h?h:1)==layer-1) t->value[i]+=i+j;
    }
}
/* For rational arguments D log R and D atan R are proper with only
   simple poles. Any nonzero combination has a residue; coefficient
   extraction at the zero Laurent monomial descends exact derivatives
   from the exponential field. For wave arguments compare derivatives
   with x fixed and waves changed. A combination that varies has a
   nonunit logarithmic divisor: units contribute only rational terms.
   For higher layers vary ONLY the highest preceding primitives. All
   primes involving them are normal (a monic Darboux polynomial would
   have zero derivative by leading terms). A sum of logarithmic
   derivatives with no such residue would be in the lower field.
   Thus full column rank proves independence modulo exact derivatives,
   and Ostrowski gives algebraic independence at each step. Checking
   raw arguments too prevents hidden singularities in simplifications. */
static bool variation_rank(Primitives *t,E x,int h,E *arg,E *der,int n) {
    Character c={.x=x,.logs=t};
    int p=TEST_P,rank=0,mat[NLOG][NLOG]={0};
    for(int at=1;at<=16 && rank<n;at++) {
        int row[NLOG],i;
        set_point(t,&c,at,0);
        for(i=0;i<n;i++) {
            if(image(arg[i],&c,p,at)<0) break;
            row[i]=image(der[i],&c,p,at);
            if(row[i]<0) break;
        }
        if(i<n) continue;
        if(h) {
            set_point(t,&c,at,h);
            if(h==1) c.step++;
            for(i=0;i<n;i++) {
                int r=image(der[i],&c,p,at);
                if(r<0 || image(arg[i],&c,p,at)<0) break;
                row[i]=(p+row[i]-r)%p;
            }
            if(i<n) continue;
        }
        for(int j=0;j<n;j++) if(row[j]) {
            if(!mat[j][j]) {
                int r=inverse(row[j],p);
                for(i=j;i<n;i++) mat[j][i]=row[i]*r%p;
                rank++;
                break;
            }
            int r=row[j];
            for(i=j;i<n;i++) row[i]=(row[i]+p-r*mat[j][i]%p)%p;
        }
    }
    return rank==n;
}
static bool primitive_rank(Primitives *t,E x,int top) {
    for(int h=0;h<top;h++) {
        E der[NLOG],arg[NLOG];
        int n=0;
        int saved=mark();
        for(int i=0;i<t->n;i++) if(t->height[i]==h) {
            E f=t->atom[i],a=argument(f);
            arg[n]=a;
            der[n++]=divide(diff(a,x),op(f)==LOG?a:add(one(),power(a,integer(2))));
        }
        bool ok=!n || variation_rank(t,x,h,arg,der,n);
        rewind_pool(saved);
        if(!ok) return false;
    }
    return true;
}
/* Collect one additional exponential layer. Leave ordinary rational
   phases in the lower field. The rank test evaluates each argument
   without upper coordinates, so hidden additional layers fail closed. */
static bool upper_atoms(Upper *s,Primitives *t,E f,E x) {
    tick();
    if(s->skip && s->skip==f) return true;
    int k=op(f);
    if(s->skip && k>NEG && depends(f,s->skip)) return false;
    if((k>=SIN && k<=TAN) || (k>=SINH && k<=EXP)) {
        uint8_t *family=(k>=SIN && k<=TAN)?&s->circle:&s->hyper;
        E a=left(f);
        int h=collect_primitives(t,a,x);
        if(h<1) {
            *family|=1u<<NLOG;
            return !h;
        }
        a=phase_base(a,k>=SIN && k<=TAN?71:47,NULL);
        int i=0;
        while(i<s->n && s->arg[i]!=a) i++;
        if(i==NLOG) return false;
        if(i==s->n) s->arg[s->n++]=a;
        *family|=1u<<i;
        if(k!=EXP || a!=left(f)) s->other[i]=true;
        return true;
    }
    if(k<ADD || k>NEG) return collect_primitives(t,f,x)>=0;
    return upper_atoms(s,t,left(f),x) &&
           (!right(f) || upper_atoms(s,t,right(f),x));
}
/* If Dv = Dw/w in the lower field, every pole of v at a highest
   primitive prime would give a pole of order >=2, impossible. Thus
   v is polynomial there. Its derivative is polynomial as well,
   whereas Dw/w is bounded at infinity. It follows that Dv cannot
   vary in the highest primitives. With only Laurent waves below,
   w must be a unit, again giving a derivative in the lower field.

   Apply this to all constant combinations of the phases. Full rank
   of differences in Dv rules out every integral relation, including
   mixed real and imaginary exponents (coefficients m+i*n). Thus the
   new exponentials are independent and all nonunit Laurent primes
   are normal. Dependent phases such as t^2 and t^2+t for t=log(x)
   must never be assigned independent coordinates. */
static bool upper_rank(Upper *s,Primitives *t,E f,E x) {
    if(!upper_atoms(s,t,f,x) || !s->n) return false;
    int top=t->n?2:1;
    for(int i=0;i<t->n;i++) if(t->height[i]>=top) top=t->height[i]+1;
    if(!primitive_rank(t,x,top)) return false;
    int saved=mark();
    E der[NLOG];
    for(int i=0;i<s->n;i++) der[i]=diff(s->arg[i],x);
    bool ok=variation_rank(t,x,top,s->arg,der,s->n);
    rewind_pool(saved);
    return ok;
}
enum { SHIFTED_ANGLE=1, CONSTANT_SHIFT, ODD_RATIO, LOG_TANGENT };
static bool laurent(E,E);
/* For ordinary phases, work modulo 2 on the rational frequency
   lattice with odd denominators. A common base is required.
   Return 2*r+s if the rational function transforms by (-1)^r
   and (-1)^s under negation of the real and circular generators
   respectively. A tangent is unchanged by a half-period. */
static int parity(E f,E x,E *base) {
    tick();
    int k=op(f);
    if(k==NUM || f==x) return 0;
    if((k>=SIN && k<=TAN) || (k>=SINH && k<=EXP)) {
        int n;
        E a=phase_base(left(f),2,&n);
        if(*base && a!=*base) return -1;
        *base=a;
        if(k==TAN || k==TANH) return 0;
        return k==SIN || k==COS?n:2*n;
    }
    if(k<ADD || k>NEG) return -1;
    int a=parity(left(f),x,base);
    if(a<0 || k==NEG) return a;
    E b=right(f);
    if(k==POW) return cas_exact_den(b)==1?(num(b)%2?a:0):-1;
    int d=parity(b,x,base);
    if(d<0 || k==ADD || k==SUB) return a==d?a:-1;
    return a^d;
}
static bool upper_witness(E u,E h,E x,Primitives *t,Upper *s,int axis) {
    Character c={.x=x,.logs=t,.upper=s,.axis=axis};
    for(int j=1;j<=5;j++) {
        set_point(t,&c,j,0);
        int value=-1;
        for(s->step=1;s->step<=4;s->step++) {
            if(image(u,&c,TEST_P,j)<0) continue;
            int v=image(h,&c,TEST_P,j);
            if(v<0) continue;
            if(value>=0 && value!=v) return true;
            value=v;
        }
    }
    return false;
}
/* When testing a further rational expression in L, collect its
   coefficient field together with the argument of L. Only after
   proving a residue for DL in that combined field may we give L
   an independent coordinate. Never skip L inside another generator. */
static bool upper_variation(E l,E h,E x,E outer,int oscillating) {
    E u=argument(l);
    Upper s={.skip=outer?l:0};
    Primitives t={0};
    if(outer && !upper_atoms(&s,&t,outer,x)) return false;
    if(!upper_rank(&s,&t,u,x)) {
        if(!oscillating || s.n || t.n) return false;
        if(!h) h=diff(l,x);
        E base=0;
        if(s.circle && oscillating!=LOG_TANGENT && !laurent(u,x)) {
            if(s.hyper && !(oscillating==ODD_RATIO && parity(u,x,&base)==2))
                return characters(h,u,x,false,CIRCLE_ONLY) && characters(h,u,x,false,REAL_ONLY);
            if(!s.hyper && oscillating==SHIFTED_ANGLE) return false;
        }
        return characters(h,u,x,false,0);
    }
    if(!h) h=diff(l,x);
    /* Only an overlap above ordinary waves can still need two
       witnesses. A lower primitive already rules out resonance. */
    bool mixed=oscillating && oscillating!=LOG_TANGENT && !t.n &&
        (s.circle & s.hyper & ((1u<<NLOG)-1)) && !laurent(u,x);
    if(mixed && s.n==1 && laurent(s.arg[0],x) &&
       characters(s.arg[0],0,x,false,CIRCLE_ONLY)) mixed=false;
    if(mixed && !upper_witness(u,h,x,&t,&s,CIRCLE_ONLY)) return false;
    if(!upper_witness(u,h,x,&t,&s,mixed?REAL_ONLY:0)) return false;
    if(!outer) return true;
    Character c={.x=x,.logs=&t,.upper=&s};
    if(t.n==NLOG) return false;
    t.atom[t.n++]=l;
    for(int j=1;j<=5;j++) {
        set_point(&t,&c,j,0);
        s.step=j;
        int a=image(outer,&c,TEST_P,j);
        t.value[t.n-1]+=j;
        int b=image(outer,&c,TEST_P,j);
        if(a>=0 && b>=0 && a!=b) return true;
    }
    return false;
}
E risch_primitive_term(E f,E x) {
    tick();
    int k=op(f);
    if(k==LOG || k==ATAN) return depends(f,x)?f:0;
    if(k<ADD || k>NEG) return 0;
    E a=risch_primitive_term(left(f),x);
    E b=right(f)?risch_primitive_term(right(f),x):0;
    return !a || (b && depends(b,a))?b:a;
}
static bool next_primitive(E u,E x) {
    E l=risch_primitive_term(u,x);
    return l && upper_variation(l,0,x,u,false);
}
bool risch_upper_log(E l,E x) {
    return upper_variation(l,0,x,0,false) || next_primitive(argument(l),x);
}
/* If u varies in the primitives, take the highest layer on which it
   actually depends. A nonunit factor of u (the Cayley transform for
   atan) gives a moving residue after multiplication by V(x). */
static bool primitive_variation(E u,E x,bool rational_weight) {
    Primitives t={0};
    int top=collect_primitives(&t,u,x);
    if(top<2 || !primitive_rank(&t,x,top)) return false;
    Character c={.x=x,.logs=&t};
    for(int j=1;j<=5;j++) {
        set_point(&t,&c,j,0);
        int v=image(u,&c,TEST_P,j);
        if(v<0) continue;
        for(int i=0;i<t.n;i++) {
            if(rational_weight && !t.height[i]) continue;
            t.value[i]+=j;
            int w=image(u,&c,TEST_P,j);
            if(w>=0 && w!=v) return true;
            t.value[i]-=j;
        }
    }
    return false;
}
/* Only within an additive expression may we drop locally constant
   shifts before differentiating. Preserve U itself for substitution. */
static E local_phase(E u) {
    tick();
    CasView view_u=cas_view(u);
    int k=view_u.kind;
    E a=view_u.x,b=view_u.y;
    if(k==ATAN) {
        if(op(a)==TAN) return left(a);
        if(op(a)==DIV && op(left(a))==SIN && op(right(a))==COS &&
           left(left(a))==left(right(a))) return left(left(a));
    }
    if(k==ADD || k==SUB) return binary(k,local_phase(a),local_phase(b));
    if(k==NEG) return neg(local_phase(a));
    if(k==MUL && op(a)==NUM) return mul(a,local_phase(b));
    return u;
}
/* Dependent generators can make U affine on a branch, even when
   its additive constant is unknown. Modular evaluation is only a
   guess for DU; the free-polynomial identity is the entire proof. */
E risch_affine_slope(E u,E x) {
    Primitives t={0};
    if(collect_primitives(&t,u,x)<2) return 0;
    E h=diff(local_phase(u),x);
    if(op(h)==NUM) return num(h)?h:0;
    if(tower_zero(sub(h,one()),x)) return one();
    Character c={.x=x,.logs=&t};
    for(int j=1;j<=4;j++) {
        set_point(&t,&c,j,0);
        int v=image(h,&c,TEST_P,j);
        if(v<0) continue;
        for(int d=1;d*d*2<TEST_P;d++) {
            int n=v*d%TEST_P;
            if(n>TEST_P/2) n-=TEST_P;
            if(n && n*n*2<TEST_P) {
                E r=rat(n,d);
                return tower_zero(sub(h,r),x)?r:0;
            }
        }
        break;
    }
    return 0;
}
/* At a linear normal prime a*T+b, the differential residue equals
   P(-v)/(a*D(T+v)|_{T=-v}) where v=b/a. For DT=r*T this last
   derivative is Dv-r*v. Exclude b=0 in that case: the coordinate
   itself is a Laurent unit, not a normal prime. */
static bool linear_residue(E f,E x,E l,E rate,Primitives *t,Upper *s) {
    E z=var('~');
    if(!l || x==z) return false;
    E den=subst(right(f),l,z),num=subst(left(f),l,z);
    if(polynomial_order(den,z)!=1 || polynomial_order(num,z)<0) return false;
    int degree;
    E *b=cas_dense_poly(den,z,&degree);
    if(degree!=1) return false;
    E a=b[1],v=divide(b[0],a);
    E q=rate?sub(diff(v,x),mul(v,rate)):diff(add(l,v),x);
    if(isint(q,0)) return false;
    E p=subst(num,z,neg(v));
    Character c={.x=x,.logs=t,.upper=s};
    int value=-1;
    for(int j=1;j<=8;j++) {
        set_point(t,&c,j,0);
        if(s) {
            s->step=j*j;
            if(image(b[0],&c,TEST_P,j)<=0) continue;
        }
        int m=image(a,&c,TEST_P,j),n=image(q,&c,TEST_P,j);
        int r=image(p,&c,TEST_P,j);
        if(m<=0 || n<=0 || r<0 || image(f,&c,TEST_P,j)<0) continue;
        r=r*inverse(m*n%TEST_P,TEST_P)%TEST_P;
        if(value>=0 && r!=value) return true;
        value=r;
    }
    return false;
}
bool risch_primitive_pole(E f,E x) {
    if(op(f)!=DIV) return false;
    Primitives t={0};
    Upper s={0};
    if(upper_rank(&s,&t,f,x)) {
        for(int i=0;i<s.n;i++) if(!s.other[i]) {
            E l=unary(EXP,s.arg[i]);
            if(depends(right(f),l))
                return linear_residue(f,x,l,diff(s.arg[i],x),&t,&s);
        }
        return false;
    }
    if(s.n) return false;
    t=(Primitives){0};
    int top=collect_primitives(&t,f,x);
    if(top<2) return false;
    for(int i=0;i<t.n;i++) if((t.height[i]?t.height[i]:1)==top-1 &&
        depends(right(f),t.atom[i]))
        return primitive_rank(&t,x,top) && linear_residue(f,x,t.atom[i],0,&t,NULL);
    return false;
}
/* Let V be nonconstant in C(z1,...,zn) with no explicit x. Choose
   a basis of the exponent lattice modulo constants. At every normal
   Laurent prime a pole of Y in DY+lambda*DV*Y=R(x) is impossible.
   Now order monomials by a generic weight. At a pole of V, DV has
   the same order, forcing a zero of Y. If V is regular, its initial
   coefficient is constant, so DV has positive valuation. A pole of
   Y would require a rational logarithmic derivative cancelling a
   nonconstant rational phase derivative. Thus Y is Laurent with
   nonnegative valuation for every generic weight, hence in C(x).
   But DV is not in C(x). The same pole argument excludes n*DV as
   a logarithmic derivative. Applies also to the two conjugate
   circular modes, which are independent over the coefficient field. */
static bool laurent(E f,E x) {
    int k=op(f);
    /* In an upper witness the certified primitive atoms are in
       the coefficient field. Ordinary character tests reject them. */
    if(f==x || k==NUM || k==LOG || k==ATAN ||
       k==SIN || k==COS || k==SINH || k==COSH || k==EXP)
        return true;
    if(k<ADD || k>NEG || !laurent(left(f),x)) return false;
    if(k==NEG) return true;
    E b=right(f);
    if(k==POW) return cas_exact_den(b)==1 && num(b)>0;
    if(k==DIV) {
        if(op(b)==EXP) return true;
        QFrac q;
        return qf_read(b,x,&q) && !qp_zero(&q.p);
    }
    return laurent(b,x);
}
static bool obstruction(E phase,E x) {
    if(characters(phase,0,x,true,false)) return true;
    /* A real Laurent polynomial with coefficients depending on x
       may still have poles in both opposite directions. Complex
       conjugation negates every circular weight. If one such mode
       survives, choose a generic weight close to that direction:
       both it and its negative force the Laurent solution to vanish,
       an impossibility. Hold hyperbolic characters fixed in this test. */
    return characters(phase,0,x,false,CIRCLE_ONLY) && laurent(phase,x);
}
bool risch_character_wave(E phase,E r,E x) {
    QFrac q;
    return qf_read(r,x,&q) && !qp_zero(&q.p) && obstruction(phase,x);
}

bool risch_mixed_exponential(E phase,E r,E x)
{
    Modes m={.x=x,.var={var('!'),var('?')}};
    Fraction v;
    QFrac h;
    if(!qf_read(r,x,&h) || qp_zero(&h.p)) return false;
    if(obstruction(phase,x)) return true;
    return expand(&m,phase,&v,80) && m.arg[1] && independent(&m) && nonconstant(m,v);
}

/* Rational functions in x and up to two independent exponentials.
   Keep the rational operations raw until the coefficient check. */
static E chart(Modes *m,E f) {
    tick();
    int k=op(f);
    if(k==NUM || f==m->x) return f;
    if((k>=SIN && k<=TAN) || (k>=SINH && k<=EXP)) {
        Fraction a;
        return wave(m,f,&a)?node(DIV,a.p,a.q):0;
    }
    if(k<ADD || k>NEG || (k==POW && (cas_exact_den(right(f))!=1)))
        return 0;
    E a=chart(m,left(f));
    if(!a) return 0;
    if(k==NEG) return node(NEG,a,0);
    E b=chart(m,right(f));
    return b?node(k,a,b):0;
}
/* For L=log(u) or atan(u), DL is a logarithmic derivative times
   a scalar (use (1+i*u)/(1-i*u) for atan). In Laurent coordinates
   every nonunit irreducible divisor over C(x) is normal: comparing
   two monomials of a Darboux polynomial would force the derivative
   of a nonconstant rational phase to be a rational log derivative.
   Thus if DL varies in the modes, some normal divisor has nonzero
   constant residue. For polynomial P!=0, integration by parts of P*L
   leaves V*DL with V'=P, whose residue varies with x. This excludes
   an elementary primitive. Specializing x to detect mode dependence
   takes place in a rational function field, never on a real plot.

   For rational P, V lies in C(x) extended by logs of rational
   arguments. Adjoin those to the base before the wave variables:
   normality of log primes implies a logarithmic derivative in C(x)
   can only come from a rational function. The same wave proof and
   higher-layer rank tests still apply. But V may be one of the
   rational-argument primitives, so require dependence above those
   variables (e.g. log(log x)/x IS elementary). */
bool risch_moving_log(E l,E h,E x,bool rational_weight) {
    Modes m={.x=x,.var={var('!'),var('?')}};
    E u=left(l);
    if(op(l)==LOG && op(u)==ABS) u=left(u);
    if(characters(h,u,x,false,false) || primitive_variation(u,x,rational_weight) ||
       upper_variation(l,h,x,0,false) || next_primitive(u,x)) return true;
    if(x==m.var[0] || x==m.var[1] || !chart(&m,u) || !m.arg[0]) return false;
    E v=chart(&m,h);
    QFrac p,q;
    if(!v || !qf_read(m.arg[0],x,&p) || (!p.p.d && !p.q.d)) return false;
    if(m.arg[1]) {
        if(!qf_read(m.arg[1],x,&q) || (!q.p.d && !q.q.d)) return false;
        if(m.sign[0]==m.sign[1] && (!qf_deriv(&p,&p) || !qf_deriv(&q,&q) ||
           !qf_op(&q,DIV,&p,&q) || (!q.p.d && !q.q.d))) return false;
    }
    for(int i=0;i<=3;i++) {
        int saved=mark();
        Fraction a={specialize(v,x,integer(i)),one()};
        if(nonconstant(m,a)) return true;
        rewind_pool(saved);
    }
    return false;
}

/* For a primitive L and P in C(x)[L], if DP has positive degree in L
   no integral multiple of DP can be a logarithmic derivative (degree
   at infinity). In DY+c*DP*Y=R(x) finite poles are excluded by
   normality, then the polynomial degrees contradict the equation.
   This tests any nonzero Fourier mode, including the highest one of
   a positive power. For a tangent the simple-pole residue is instead
   proportional to R/DP, which cannot be constant.

   The linear case sin(c log U + b(x)) needs a different argument.
   Suppose DL varies in independent exponential coordinates z.
   In the Laurent ring some ordinary prime of U has nonzero order m.
   No nonzero multiple of i*c*m is integral, so the oscillating mode
   is transcendental. In DY+i*(c*DL+Db)*Y=R every ordinary prime
   forbids poles of Y, and the indicated prime forces a zero. Thus Y
   is Laurent. Choose a generic weight exposing a nonzero exponent
   n of Y at positive weight. If a*z^n and b*z^d are the respective
   initial terms of Y and U, the following must vanish:
      Dlog a + i*c*Dlog b + i*D(shift) + sum (n_j+i*c*d_j)*Dlog z_j.
   Here Dlog z_j = DP_j or i DP_j (rescaling P_j by a rational
   factor if required). A sum of logarithmic derivatives cannot equal
   a derivative varying in the highest layer, by the same pole and
   degree argument as upper_rank. Its full rank then forces n=0,
   when there is no overlap of real and circular phases.

   For overlap, choose a common denominator per phase and pair its
   real and circular coordinates. The same equation gives n=c*J*d,
   J(r,s)=(s,-r). For ordinary rational phases choose a Q-basis
   modulo constants including shift. Then n=c*J*d+v with v fixed:
   rational derivatives cannot cancel simple poles of logarithmic
   derivatives, and real and imaginary parts separate.

   On the open set of weights where Y has positive degree, cross a
   wall of the common normal fan of Y and numerator/denominator of U.
   Changes in n and d are both normal to the wall. Since J rotates
   by a right angle, both changes vanish. Hence n is fixed on each
   connected component. This open set is the union of half-spaces
   for nonzero exponents of Y. If these are not collinear through 0,
   the union is connected and contains a weight negative on the
   supposedly fixed exponent, impossible. So Y lies on one line.
   Every nonunit factor of U divides Y, hence has support parallel
   to that line (widths add in products). Conjugation preserves the
   factors as a set since U is real and negates just the circular
   coordinates. The line must therefore be purely real or purely
   circular. Units contribute only lower-field terms to DL. Thus
   independent variation of DL in BOTH families is a contradiction.

   If U is Laurent, even one variation suffices. For w.n>0 the
   exposed d is fixed, so U has support on the ray d-lambda*n,
   lambda>=0, with positive width. For n real, conjugation forces
   d_circular=0, contradicting n=c*J*d+v with v purely circular.
   For n circular the same relation forces d_circular=0, but then
   conjugation reflects the ray to its opposite.

   The remaining rational U have factors on a circular line:
   a real line would force d_circular=0 by conjugation and hence
   n_real=0. The real part of d is now fixed (a unit), so the only
   possible nonzero endpoint n is fixed as well. Y lies on a ray.
   At the opposite end it must have a nonzero constant coefficient y
   to match R. Write b*z^d for the initial term of U there. In the
   upper case d_real is nonzero, and under full rank
      Dy + (i*c*(DV + Dlog b) + i*Dshift)*y = R(x)
   has DV varying in the highest layer: V=sum (d_r+i*d_c)*P.

   If this layer has primitives, choose one t in which DV varies.
   Over the others y has no finite poles: poles of V give double
   or higher poles of DV; residues from i*c*Dlog b cannot cancel
   integer orders. Thus y is polynomial. A positive degree of DV
   is impossible at infinity. Otherwise V has a finite pole in t,
   forcing deg y=m>=2. Divide by y. At t^-1 the right side vanishes,
   whereas Dlog y+i*c*Dlog b contributes (m+i*c*deg b)*Dt modulo
   exact derivatives in the lower field. DV contributes only an
   exact derivative there. This contradicts primitivity.
   For a single Laurent phase with circular variation, y is Laurent
   in lower waves; DV has positive degree for two opposite weights,
   forcing y to have negative degree for both, also impossible.

   Ordinary phases with constant shift admit another obstruction.
   If U is odd in the real generator and even in the circular one,
   d_real is odd. The equation is invariant under circular negation;
   Y is unique (the homogeneous solution would have nonintegral
   order at a factor of U). Thus n_circular must be even, impossible
   for c with odd numerator since n_circular=-c*d_real.

   For ordinary purely circular phases require a constant shift:
   Q-independence modulo constants kills n by the imaginary part
   since rational derivatives have no simple-pole residues. For
   ordinary real exponentials use the real part instead. With a
   nonconstant rational shift, an ordinary purely circular Laurent
   polynomial U still has opposite weights by conjugation. Then d
   cannot vanish in generic directions, contradicting the real part. */
static bool nonconstant_rate(E a,E x) {
    QFrac q;
    return qf_read(a,x,&q) && (q.p.d || q.q.d);
}
static bool nonlinear(E p,E l,E x,E *linear) {
    E z=var('~');
    if(z==x) return false;
    E g=subst(p,l,z);
    int n=polynomial_order(g,z);
    if(n<1 || n>ROOT_DEG) return false;
    E *a=cas_dense_poly(g,z,&n);
    QFrac q;
    for(int i=0;i<=n;i++) if(!qf_read(a[i],x,&q)) return false;
    if(n<1 || qp_zero(&q.p)) return false;
    if(n==1 && !q.p.d && !q.q.d) { *linear=qf_expr(&q,x); return false; }
    return nonconstant_rate(argument(l),x) || risch_moving_log(l,diff(l,x),x,false);
}
/* Resonance for a single tangent. Let u,v,R be rational in x,
   u nonconstant, R nonzero. For a nonzero Fourier mode of sin or cos
   (including a positive integral power), absorb the harmonic into v
   and the NONZERO RATIONAL coefficient b of log|tan u|. A constant
   shift and a nonzero constant factor of the tangent are harmless.

   Set z=exp(2iu), T=tan u=-i(z-1)/(z+1), W=exp(i*v)*T^(i*b).
   Changing sign or taking the reciprocal alters only a constant
   or the sign of b. Over C(x), z is an exponential monomial. Every
   nonunit Laurent prime is normal since a rational logarithmic
   derivative cannot equal a nonzero rational derivative. Dlog W has
   residues +/-i*b at z=+/-1, nonintegral even after multiplication
   by a nonzero integer. Thus W is another exponential monomial.
   Liouville and trace, projecting to W^1,
   require DY+(i*Dv+i*b*Dlog T)Y=R for Y rational in x,z.

   Y is Laurent in z and must vanish at both 1 and -1. For a
   negative lowest or positive highest Laurent exponent j, its
   coefficient a satisfies Dlog a=-i*D(2*j*u+v), so a and 2*j*u+v
   are constant. Both extremes cannot occur. Conjugate if necessary
   to make j=-N<0. Then P=z^N Y is polynomial of degree <=N, N>=2.
   Write delta=D/(2i*Du). Now
       delta P + 2i*b*z*P/(z^2-1) = z^N R/(2i*Du).
   At z=0 the coefficients below N are constants by induction:
   (delta+k)a=constant, k>0, has only constant rational solutions.
   P(1)=0 gives the last coefficient, so R/Du must be constant.

   Rescale P and write P=(z^2-1)Q. This gives
       (z^2-1)Q' + (2z+i*w)Q = z^(N-1),   w=2b.
   Q has degree N-2 and nonzero constant term. Comparing degrees
   k<N-1 gives (k+1)(Q_(k+1)-Q_(k-1))=i*w*Q_k, Q_(-1)=0. Thus
   Q_k=Q(0) i^k h_k(w)/k! through index N-1, where
       h_0=1, h_1=w, h_(k+1)=w h_k-k(k+1)h_(k-1).
   Hence h_(N-1)(w)=0 would be necessary.

   These monic integer polynomials have no nonzero rational roots.
   A rational root must be integral and reduction mod 2 rules out
   odd integers. For even w, put G=atan t, H=exp(wG). Since
   (1+t^2)H'=wH, [t^n]H=w h_(n-1)(w)/n! for n>=1.
   Let s=v2(w). When s=1, v2(w^k/k!) counts the set bits of k.
   Mod 2, (H-1)/2 is therefore the sum of the 2^j-th powers of
   t/(1+t^2), namely t/(1+t) by X+X^2=t/(1+t^2). No coefficient
   of positive index vanishes.

   For s>=2, odd indices have unique lowest valuation from wG.
   At index 2m, [t^(2m)]G^2 is up to sign the sum of reciprocals
   of positive odd numbers below 2m, divided by m. Its valuation
   is r=v2(m). For r=0 this is immediate. Otherwise pair a and
   2m-a. After removing 2m, the sum modulo 2^r is minus the sum
   of inverse squares of odd a<m. Inversion permutes these residues,
   so use the sum of squares (m/2)(m^2-1)/3 of valuation r-1.

   For k>=2, [t^(2m)]G^(2k) has valuation >=r-2k+3. Indeed with
   y=t^2, expand 1/(2l+1)=sum_j (-2l)^j coefficientwise 2-adically.
   Applying (y d/dy)^j to 1/(1+y) shows G^(2k) is t^(2k) times
   sum_j (-2)^j P_j(y)/(1+y)^(2k+j), P_j integral of degree <=j.
   For a monomial y^h of P_j, a contributing binomial coefficient
   has numerator the product from m-k-h+1 through m+k+j-h-1,
   L=2k+j-1 consecutive integers containing m. For L>=4 another
   one is even and v2(L!)<=L-1. For L=3 use v2(3!)=1. Including
   2^j gives the stated bound. Thus the term with k>=2 in H has
   valuation >=2k(s-2)+4+r, strictly above 2s-1+r from w^2 G^2/2.

   Moving a zero, as in 1-tan u, can restore integrability.
   Match only scalings, reciprocals and real sign changes. */
static bool single_tangent(E l,E c,E x) {
    if(op(c)!=NUM || !num(c)) return false;
    E a=argument(l);
    for(;;) {
        int k=op(a);
        if(k==TAN) return nonconstant_rate(left(a),x);
        if(k==NEG || k==ABS) a=left(a);
        else if(k==MUL || k==DIV) {
            if(op(left(a))==NUM && num(left(a))) a=right(a);
            else if(op(right(a))==NUM && num(right(a))) a=left(a);
            else return false;
        } else return false;
    }
}
static bool rational_weight(E w,E x) {
    QFrac q;
    return qf_read(w,x,&q) && !qp_zero(&q.p);
}
static E top_exponential(E f,E x) {
    tick();
    int k=op(f);
    if(k==EXP) return risch_primitive_term(left(f),x)?f:0;
    if(k<ADD || k>NEG) return 0;
    E a=top_exponential(left(f),x);
    return a || !right(f)?a:top_exponential(right(f),x);
}
/* Integer multiples of a common real exponent share one coordinate.
   Any other waves must disappear before the coefficient field check. */
static E mode_polynomial(E f,E v,E z) {
    tick();
    int k=op(f);
    if(k==EXP) {
        E a=left(f);
        if(a==v) return z;
        if(op(a)==MUL && right(a)==v && op(left(a))==NUM &&
           den(left(a))==1 && num(left(a))>0) return power(z,left(a));
    }
    if(k<ADD || k>NEG) return f;
    E a=mode_polynomial(left(f),v,z);
    E b=right(f)?mode_polynomial(right(f),v,z):0;
    return a==left(f) && b==right(f)?f:node(k,a,b);
}
/* U is polynomial of positive degree d in z=exp(P(L,x)), leading
   coefficient B in Q(x)*. In a Puiseux expansion at infinity U^(p/q)
   starts with B^(p/q) z^(dp/q), p/q>0. Logarithmic derivatives have
   no positive powers. The indicated coefficient of an exact derivative
   must solve the same impossible polynomial-rate equation over F'(L).
   Here F' only adjoins algebraic functions of x (and an exponential
   of a rational shift); neither can supply a primitive for DL by trace
   or Laurent constant coefficient. The lower coefficients may involve
   L. For cosh/sinh of a scaled log use whichever exponent is positive. */
/* Negative rational powers of A+B*z. A is polynomial in the
   primitive L and B belongs to Q(x)*. For A=0 use a single mode.
   Otherwise adjoin an algebraic root of A, write
      v^q=1+(B/A)z,  Dv=R(v-v^(1-q))/q, R=DP+Dlog(B/A).
   R has positive degree at L=infinity. The integrand is C/v^p,
   where C is proportional to A^(-p/q) over the lower field.
   For p>q subtract D(q*C*v^(-(p-q))/((p-q)*R)) repeatedly. This
   lowers p by q without changing the leading degree of C, since
   D(C/R) has strictly lower degree. No loop is needed in code.

   For 1<=p<=q no exact derivative can have a polar part: at v=0
   differentiating a pole raises its order by q, at ordinary primes
   by one. At v^q=1 and infinity a pole would require a logarithmic
   derivative equal to a nonzero rational multiple of R, impossible
   even after algebraic extension by norm. By Liouville and trace
   only logarithmic derivatives at zero and roots of unity remain.
   Their negative-power coefficients are constant multiples of R,
   whereas the reduced C has nonpositive degree at L=infinity. */
static bool mode_power(E u,E x,bool inverse) {
    E e=top_exponential(u,x),z=var('~'),w=var('!');
    if(!e || x==z || x==w) return false;
    E l=risch_primitive_term(left(e),x),linear=0;
    if(!nonlinear(left(e),l,x,&linear)) return false;
    E v=left(e);
    if(op(v)==MUL && cas_exact_den(left(v))==1 &&
       num(left(v))>0 && num(left(v))<=ROOT_DEG) v=right(v);
    E g=mode_polynomial(u,v,z);
    int n=polynomial_order(g,z);
    if(n<1 || n>ROOT_DEG) return false;
    E *a=cas_dense_poly(g,z,&n);
    if(n<1 || !rational_weight(a[n],x)) return false;
    if(inverse) {
        if(n!=1) return false;
        E b=subst(a[0],l,w);
        return polynomial_order(b,w)>=0 && qf_bivariate(b,x,w);
    }
    for(int i=0;i<n;i++) if(!qf_bivariate(subst(a[i],l,w),x,w)) return false;
    return true;
}
extern bool risch_log_nonpositive(E,E);
bool risch_log_wave(E f,E x) {
    int k=op(f);
    bool inverse=false;
    if(k==MUL || k==DIV) {
        if(rational_weight(right(f),x)) f=left(f);
        else if(rational_weight(left(f),x)) {
            inverse=k==DIV;
            f=right(f);
        } else return false;
    }
    k=op(f);
    if(k==SQRT && mode_power(left(f),x,inverse)) return !risch_log_nonpositive(left(f),x);
    if(k==POW && op(right(f))==NUM && num(right(f)) &&
       mode_power(left(f),x,inverse!=(num(right(f))<0)))
        return den(right(f))%2 || !risch_log_nonpositive(left(f),x);
    if((k==ADD || k==SUB) && mode_power(f,x,inverse)) return true;
    if(inverse) return false;
    bool odd=op(f)!=POW || (op(right(f))==NUM && num(right(f))%2);
    if(op(f)==POW && cas_exact_den(right(f))==1 &&
       num(right(f))>0 && op(left(f))!=TAN && op(left(f))!=TANH) f=left(f);
    k=op(f);
    if(!(k>=SIN && k<=TAN) && !(k>=SINH && k<=EXP)) return false;
    E p=left(f),l=risch_primitive_term(p,x),c=0;
    if(!l) return false;
    if(nonlinear(p,l,x,&c)) return true;
    if(!c || op(l)!=LOG) return false;
    if(k>=SIN && k<=TAN) {
        if((k==SIN || k==COS) && single_tangent(l,c,x)) return true;
        bool shift=depends(subst(p,l,zero()),x);
        int test=k==TAN?LOG_TANGENT:shift?SHIFTED_ANGLE:
                 odd && op(c)==NUM && num(c)%2?ODD_RATIO:CONSTANT_SHIFT;
        return upper_variation(l,0,x,0,test);
    }
    return (k==SINH || k==COSH || k==EXP) &&
           mode_power(argument(l),x,k==EXP && num(c)<0);
}
/* Two real monomial phases, exactly one multiplied by a free parameter.
   Distinct degrees or imaginary vs real frequencies give independence
   for every nonzero a. In the remaining case both multipliers must be
   rationally proportional, and independence needs irrational a.
   Only the simple-pole test is used; it does not specialize the slopes. */
int risch_conditional_modes(E f,E x,E a)
{
    Modes m={.x=x,.var={var('!'),var('?')}};
    bool exponential=op(f)==EXP;
    Fraction v;
    if(!expand(&m,exponential?left(f):f,&v,80) || !m.arg[1]) return 0;
    int i=depends(m.arg[0],a)?0:1;
    E u=m.arg[i],b=m.arg[1-i];
    if(op(u)!=MUL || (left(u)!=a && right(u)!=a)) return 0;
    u=left(u)==a?right(u):left(u);
    int p=0,q=0;
    E c=coefficient(u,x,&p),d=coefficient(b,x,&q);
    if(!c || !d) return 0;
    int kind=1;
    if(p==q && m.sign[0]==m.sign[1]) {
        E r=divide(c,d);
        if(op(r)!=NUM || !perfect(num(r)) || !perfect(den(r))) return 0;
        kind=2;
    }
    if(exponential) {
        /* Specialization at zero is also needed. Restrict to polynomial
           combinations with no polar function or parameter denominator. */
        if(op(left(f))!=ADD && op(left(f))!=SUB) return 0;
        E l=left(left(f)),r=right(left(f));
        if(left(l)!=m.arg[0] || left(r)!=m.arg[1] ||
           op(l)==TAN || op(r)==TAN) return 0;
        return nonconstant(m,v)?kind:0;
    }
    return varies(&m,v,0) || varies(&m,v,1)?kind:0;
}

/* Along X=1+s, phase=a X^d + b gives Dz=c (1+s)^(d-1) K(z),
   K=z or 1+z^2. Retain the derivative of every coefficient with
   respect to the initial point on the component, using rho^2=0. */
static void jet(Quad *v,int n,Quad start,int c,int degree,bool circle,Field h)
{
    int p=h.p;
    v[0]=start;
    for(int j=0;j<n-1;j++) {
        Quad sum={0,0};
        int binom=c;
        for(int l=0;l<=j && l<degree;l++) {
            Quad w=circle?convolution(v,v,j-l,h):v[j-l];
            if(circle && j==l) w.u=(w.u+1)%p;
            sum=combine(sum,times(w,(Quad){binom,0},h),1,p);
            binom=binom*((degree-1-l)%p)*inverse(l+1,p)%p;
        }
        v[j+1]=times(sum,(Quad){inverse(j+1,p),0},h);
    }
}
/* Q contains the m-th power of the tested component before reduction.
   A unit leading coefficient verifies that its order is exactly m.
   Coefficient m-1 of P/(Q/s^m) is the differential residue. */
static bool moving_higher(const Modes *m,Fraction f,int order,Flow w,
                          const int *a,const int *degree)
{
    int n=2*order,p=w.h.p;
    Quad *data=scratch_try(4*n*sizeof *data);
    if(!data) return false;
    Quad *q=data+n;
    jet(data+2*n,n,w.zs[0],a[0],degree[0],m->sign[0]>0,w.h);
    jet(data+3*n,n,w.ts[0],a[1],degree[1],m->sign[1]>0,w.h);
    w.zs=data+2*n; w.ts=data+3*n;
    if(!series(&w,f.q,q,n) || !q[order].u || !series(&w,f.p,data,order))
        return false;
    for(int j=0;j<order;j++) if(q[j].u || q[j].v) return false;
    int r=inverse(q[order].u,p);
    Quad scale={r,(p-q[order].v)*r*r%p};
    for(int j=0;j<order;j++) {
        for(int k=1;k<=j;k++)
            data[j]=combine(data[j],times(q[order+k],data[j-k],w.h),-1,p);
        data[j]=times(data[j],scale,w.h);
    }
    return data[order-1].v!=0;
}
/* A moving simple pole. For a smooth point of Q(z,t)=0 the vector
   L=(Q_t,-Q_z) is tangent to its unique local component. An elementary
   primitive requires the differential residue P/DQ to be constant
   there, hence (LP)(DQ)-P L(DQ)=0. In a small prime field one nonzero
   partial of Q lets us hold the other coordinate fixed and lift the
   point to characteristic zero. Nonzero reductions of the two norms
   below certify both normality and variation, for either sign of each
   phase slope. Set x=1 in the slopes, keeping z,t independent.

   We reuse the series engine over dual numbers (rho^2=0). Store the
   tangential derivative in .v; the coefficient of s gives K_i Q_i
   and its tangential derivative together. */
static bool moving_point(const Modes *m,Fraction f,int z,int t,int p,const int *a,
                         E component,int order,const int *degree)
{
    Quad vars[2][2]={{{z,0},{1,0}},{{t,1},{0,0}}},q[2],u;
    Flow w={m->var[0],m->var[1],vars[0],vars[1],{p,0}};
    if(!series(&w,component,q,1) || q[0].u || !series(&w,component,q,2)) return false;
    int tangent[2]={q[0].v,(p-q[1].u)%p};
    if(!tangent[0] || !tangent[1]) return false;
    for(int i=0;i<2;i++) vars[i][0].v=tangent[i];
    if(order>1) return moving_higher(m,f,order,w,a,degree);
    if(!series(&w,f.p,&u,1)) return false;
    int norm=0,variation=0;
    for(int i=0;i<2;i++) {
        Quad v=vars[i][0];
        if(m->sign[i]>0) v=combine(times(v,v,w.h),(Quad){1,0},1,p);
        vars[i][1]=v;
        vars[1-i][1]=(Quad){0,0};
        if(!series(&w,f.q,q,2)) return false;
        int delta=(u.v*q[1].u-u.u*q[1].v)%p;
        norm=a[i]*q[1].u*q[1].u-norm;
        variation=a[i]*delta*delta-variation;
    }
    return norm%p && variation%p;
}
static bool moving(Modes *m,Fraction f,E original)
{
    if(!depends(f.q,m->var[0]) || !depends(f.q,m->var[1])) return false;
    E den0=right(original),component=f.q;
    int order=1;
    if(op(original)==DIV && op(den0)==POW && op(right(den0))==NUM &&
       den(right(den0))==1 && num(right(den0))>1) {
        Fraction base;
        if(!expand(m,left(den0),&base,94)) return false;
        component=base.p; order=num(right(den0));
    }
    static const uint8_t primes[]={7,11,17,23,41,73};
    E slope[2]; int degree[2];
    for(int i=0;i<2;i++) {
        slope[i]=coefficient(m->arg[i],m->x,&degree[i]);
        if(!slope[i]) return false;
        if(order>1) {
            QFrac r;
            if(!qf_read(diff(m->arg[i],m->x),m->x,&r) ||
               r.q.d || r.p.d!=degree[i]-1) return false;
            for(int k=0;k<r.p.d;k++) if(!isint(r.p.c[k],0)) return false;
            slope[i]=r.p.c[r.p.d];
        }
    }
    for(size_t j=0;j<sizeof primes;j++) {
        int p=primes[j],a[2];
        if(2*order>=p || (order<9 && p>23)) continue;
        for(int i=0;i<2;i++) {
            int b=reduced(slope[i],p),d=degree[i]%p;
            a[i]=b<=0?0:order>1?b:b*d*d%p;
            if(m->sign[i]>0) a[i]=a[i]*inverse(order>1?2:4,p)%p;
        }
        if(!a[0] || !a[1]) continue;
        for(int z=0;z<p && z<6;z++) for(int t=0;t<p;t++) {
            int mem=scratch_mark();
            bool ok=moving_point(m,f,z,t,p,a,component,order,degree);
            scratch_release(mem);
            if(ok) return true;
        }
    }
    return false;
}
bool risch_modes_obstruction(E f,E x)
{
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    bool shifted=log_poles(f,x);
    cas_rewind(mem,saved);
    if(shifted) return true;
    Modes m={.x=x,.var={var('!'),var('?')}};
    int chart=mark();
    Fraction v;
    bool proof=false;
    if(expand(&m,f,&v,96) && m.arg[1] && independent(&m)) {
        proof=varies(&m,v,0) || varies(&m,v,1);
        if(!proof && (m.sign[0]>0 || m.sign[1]>0)) {
            rewind_pool(chart);
            m.reciprocal=true;
            if(expand(&m,f,&v,96))
                proof=(m.sign[0]>0 && varies(&m,v,0)) ||
                      (m.sign[1]>0 && varies(&m,v,1));
        }
    } else if(m.arg[1] && independent(&m)) {
        rewind_pool(chart);
        m.mixed=true;
        proof=expand(&m,f,&v,96) && moving(&m,v,f);
    }
    cas_rewind(mem,saved);
    return proof;
}
