/* Normal poles of sparse sums of exponential monomials.
   Put t=log x for sums of x^a. Then dx=exp(t) dt: subtract 1
   from the rates in the denominator. In the exponential case use
   C(x) as coefficient field. Distinct powers of x and reciprocals
   of distinct linear factors are independent modulo constants.
   No nonconstant rational phase has a rational logarithmic derivative
   equal to its derivative (orders at poles and infinity). */
#include "qfield.h"

extern bool risch_candidate617(E,int,int *);
extern bool risch_irrational69(E);
#define Z integer(0)
#define O integer(1)
enum { DIM=7, TERMS=6 };
typedef struct { E phase,root,degree,unit; } Axis;
typedef struct {
    Axis basis[DIM];
    int16_t v[TERMS][DIM];
    E x,trans,cube;
    int n,d,mode;
    bool weighted;
} Support;

/* A single transcendental with rational powers. Its distinct powers
   are independent over algebraic numbers after clearing denominators.
   Distinct rational square classes give independent radicals. One
   verified cubic irrational cannot belong to a multiquadratic field. */
static bool record(Support *s,E phase,E root,E degree,E c)
{
    if(op(c)!=NUM || op(degree)!=NUM) return false;
    if(!num(c)) return true;
    for(int j=0;j<=s->d;j++) {
        if(j==DIM) return false;
        Axis *a=s->basis+j;
        if(j==s->d) {
            *a=(Axis){phase,root,degree,c};
            s->d++;
        }
        if(a->phase!=phase || a->degree!=degree) continue;
        if(a->root!=root) {
            if(a->root!=s->cube && root!=s->cube) {
                E r=divide(a->root,root);
                if(!risch_irrational69(node(SQRT,r,0))) return false;
            }
            continue;
        }
        E u=divide(c,a->unit);
        if(op(u)!=NUM || den(u)>4096 || num(u)>4096 || num(u)<-4096) return false;
        if(den(u)>1) {
            a->unit=divide(a->unit,integer(den(u)));
            if(op(a->unit)!=NUM) return false;
            for(int i=0;i<TERMS;i++) {
                int w=den(u)*s->v[i][j];
                if(w>4096 || w< -4096) return false;
                s->v[i][j]=w;
            }
        }
        int w=s->v[s->n][j]+num(u);
        if(w>4096 || w< -4096) return false;
        s->v[s->n][j]=w;
        return true;
    }
    return false;
}

static bool rate(Support *s,E phase,E f,E c,E u,E root)
{
    tick();
    CasView v=cas_view(f);
    E a=v.x,b=v.y;
    int k=v.kind;
    if(op(u)!=NUM || op(c)!=NUM) return false;
    if(k==ADD || k==SUB)
        return rate(s,phase,a,c,u,root) && rate(s,phase,b,k==ADD?c:neg(c),u,root);
    if(k==NEG) return rate(s,phase,a,neg(c),u,root);
    if(k==MUL && op(a)==NUM) return rate(s,phase,b,mul(c,a),u,root);
    if((k==MUL || k==DIV) && op(b)==NUM)
        return rate(s,phase,a,binary(k,c,b),u,root);
    if(k==NUM) return record(s,phase,root,u,mul(c,f));
    if(k==DIV && contains_kind(b,SQRT)) {
        E reduced=risch_const68(f);
        if(reduced && !contains_kind(reduced,DIV)) return rate(s,phase,reduced,c,u,root);
    }
    if(k==MUL || k==DIV) {
        if(k==MUL && (op(a)==SQRT || op(a)==ADD || op(a)==SUB)) {
            E t=b; b=a; a=t;
        }
        f=a;
    } else b=O;
    int sign=k==DIV?-1:1;
    if(k==DIV) { E t=f; f=b; b=t; }
    int type=op(f);
    E r=left(f);
    if(type==SQRT && root==O && sign>0 && cas_exact_num(r)>0 &&
       risch_irrational69(f)) return rate(s,phase,b,c,u,r);
    if(type==POW && cas_exact_num(r)>0 && root==O && sign>0 &&
       cas_exact_den(right(f))==3 && risch_irrational69(f)) {
        if(num(right(f))==-2) { f=node(POW,r,rat(1,3)); c=divide(c,r); }
        if(s->cube && s->cube!=f) return false;
        s->cube=f;
        return rate(s,phase,b,c,u,f);
    }
    E t=f,e=O;
    if(type==EXP && op(r)==NUM) { t=node(EULER,0,0); e=r; }
    else if(type==POW && (op(r)==PI || op(r)==EULER)) { t=r; e=right(f); }
    else if(type!=PI && type!=EULER && !(type==LOG && cas_exact_num(r)>0 && !isint(r,1)))
        return false;
    if(op(e)!=NUM || (s->trans && s->trans!=t)) return false;
    s->trans=t;
    return rate(s,phase,b,c,sign<0?sub(u,e):add(u,e),root);
}

/* Split a single exp(a P(x)) or x^a. Every accepted phase is defined
   on a common positive interval away from finitely many poles. */
static E split(E f,E x,E *coef)
{
    if(f==x) { *coef=O; return x; }
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==POW && a==x) { *coef=b; return x; }
    if(k==POW && op(a)==POW && left(a)==x && cas_exact_den(b)==1) {
        *coef=mul(b,right(a)); return x;
    }
    E c=O;
    if(k==POW && cas_exact_num(a)>0 && !isint(a,1)) {
        c=node(LOG,a,0);
        a=b;
    } else if(k!=EXP) return 0;
    if(op(a)==DIV && !depends(left(a),x) && op(right(a))==ADD) {
        E q=right(a);
        if((left(q)==x && op(right(q))==NUM) || (right(q)==x && op(left(q))==NUM)) {
            *coef=mul(c,left(a)); return node(ADD,x,left(q)==x?right(q):left(q));
        }
    }
    for(int i=0;i<4;i++) {
        E p=left(a),q=right(a);
        int m=op(a);
        if(m==NEG) { c=neg(c); a=p; }
        else if(m==MUL && !depends(p,x)) { c=mul(c,p); a=q; }
        else if((m==MUL || m==DIV) && !depends(q,x)) { c=binary(m,c,q); a=p; }
        else break;
    }
    *coef=c;
    if(a==x) return O;
    if(op(a)==LOG && left(a)==x) return x;
    if(op(a)==POW && left(a)==x && cas_exact_den(right(a))==1 &&
       num(right(a))>1) return right(a);
    return 0;
}

static bool collect(Support *s,E f)
{
    int k=op(f);
    if(k==ADD || k==SUB) return collect(s,left(f)) && collect(s,right(f));
    if(s->n==TERMS) return false;
    if(!depends(f,s->x)) {
        if(!cas_strict_sign(f)) return false;
        if(f!=O && !isint(f,-1)) s->weighted=true;
    } else {
        E c,phase=split(f,s->x,&c);
        if(!phase || !rate(s,phase,c,O,Z,O)) return false;
        s->mode|=phase==s->x?1:2;
    }
    s->n++;
    return true;
}

/* Project the support to two coordinates. An exposed binomial edge
   off the origin gives a nonconstant residue. Indeed, scale the
   variables by a normal weight to the edge. The leading binomial
   has simple torus zeros. They lift to zeros of the full denominator
   A by the formal implicit function theorem. On these zeros D A has
   nonvanishing leading coefficient (the log derivatives of the two
   terms differ), with the same NONZERO weight. Hence 1/D A cannot be
   a constant, as Liouville's theorem requires at every simple pole.
   Bounds above keep all determinant arithmetic within signed int. */
static bool edge(const Support *s)
{
    for(int a=0;a<s->d;a++) for(int b=0;b<a;b++)
        for(int i=0;i<s->n;i++) for(int j=0;j<i;j++) {
            int u=s->v[i][a]-s->v[j][a],v=s->v[i][b]-s->v[j][b];
            int h=u*s->v[i][b]-v*s->v[i][a];
            if(!h) continue;
            int side=0,k;
            for(k=0;k<s->n;k++) if(k!=i && k!=j) {
                int t=u*s->v[k][b]-v*s->v[k][a]-h;
                if(!t || (side && (side<0)!=(t<0))) break;
                side=t;
            }
            if(k==s->n) return true;
        }
    /* Three collinear unit terms off the origin. If the actual
       support is not collinear we can refine the projection.
       Otherwise the edge polynomial is 1 +/- z^p +/- z^q, 0<p<q.
       A multiple root would have |z|^(q-p)=p/q and |z|^p=q/(q-p). */
    if(!s->weighted && s->n==3)
        for(int i=0;i<s->d;i++) for(int j=0;j<i;j++) {
            int a=s->v[0][i],b=s->v[0][j],c=s->v[1][i],d=s->v[1][j];
            int u=s->v[2][i],v=s->v[2][j];
            if(a*d!=b*c && (u!=a || v!=b) && (u!=c || v!=d)) return true;
        }
    return false;
}

/* Detect the derivative of a log of the sum plus a constant
   multiple of its reciprocal. Require identical signed sum trees. */
static bool differentiated(E n,E d,E x,int mode)
{
    int k=op(d);
    if(k==ADD || k==SUB) return k==op(n) &&
        differentiated(left(n),left(d),x,mode) &&
        differentiated(right(n),right(d),x,mode);
    E c;
    return split(d,x,&c)==(mode==1?x:O) && n==mul(c,d);
}

static E sparse(E n,E d,E x,bool *proved)
{
    E g=d;
    bool dx=op(d)==MUL && (left(d)==x || right(d)==x);
    if(dx) g=left(d)==x?right(d):left(d);
    if(op(g)!=ADD && op(g)!=SUB) return 0;
    Support s={.x=x};
    if(!collect(&s,g) || s.n<2 || (dx && s.mode!=1)) return 0;
    E shift=dx?Z:O,scalar=n;
    bool logpart=false;
    if(depends(n,x)) {
        if(!dx && s.mode==1 && op(n)==POW && left(n)==x) {
            shift=add(O,right(n));
            scalar=O;
        } else if(s.mode==3 && op(n)==ADD && !depends(left(n),x) && !depends(left(right(n)),x) && cas_strict_sign(left(n)) &&
                  op(right(n))==DIV && right(right(n))==x && cas_strict_sign(left(right(n))))
            scalar=O;
        else if((dx || s.mode==2) && (op(n)==ADD || op(n)==SUB) &&
                differentiated(left(n),g,x,s.mode) && !depends(right(n),x)) {
            scalar=op(n)==ADD?right(n):neg(right(n));
            logpart=true;
        } else return 0;
    }
    if(!cas_strict_sign(scalar)) return 0;
    if(s.mode==1) {
        int m=s.n;
        for(s.n=0;s.n<m;s.n++) if(!rate(&s,x,shift,integer(-1),Z,O)) return 0;
    } else if(s.mode==3) {
        /* Keep x in C(x) for mixed sums. Rational powers of x
           are no longer transcendental generators. */
        for(int i=0;i<s.d;i++) if(s.basis[i].phase==x &&
           s.basis[i].root==O && s.basis[i].degree==Z) return 0;
    }
    if(edge(&s)) *proved=true;
    else if(s.n==2 && !s.weighted && (dx || s.mode==2) && op(g)==ADD) {
        /* Resonance b=2a: substitute u=exp(-a t). */
        for(int i=0;i<2;i++) {
            E h=i?right(g):left(g),c;
            if(split(h,x,&c)!=(dx?x:O) || !cas_strict_sign(c)) continue;
            int j=0;
            while(j<s.d && s.v[1-i][j]==2*s.v[i][j]) j++;
            if(j!=s.d) continue;
            E u=divide(O,h);
            E y=mul(scalar,divide(sub(cas_log_abs(add(O,u)),u),c));
            return logpart?add(y,cas_log_abs(g)):y;
        }
    }
    return 0;
}

static bool irrational(E f,E x)
{
    Support s={.x=x};
    if(!rate(&s,O,f,O,Z,O)) return false;
    for(int i=0;i<s.d;i++) if(s.v[0][i] &&
        (s.basis[i].root!=O || s.basis[i].degree!=Z)) return true;
    return false;
}

/* With rates a and 1/b, simplifying ab can be much cheaper than
   rationalising 1/b. A proved irrational ratio suffices for rank two. */
static bool ratio(E h,E g,E x)
{
    if(op(h)!=EXP || op(g)!=EXP) return false;
    E v=left(g),c;
    if(op(v)!=DIV || left(v)!=x || depends(right(v),x) ||
       split(h,x,&c)!=O || !cas_strict_sign(c)) return false;
    E r=risch_const68(node(MUL,c,right(v)));
    return r && irrational(r,x);
}

static E offset(E p,E x)
{
    if(p==x) return Z;
    if((op(p)==ADD || op(p)==SUB) && left(p)==x && cas_strict_sign(right(p)))
        return op(p)==ADD?right(p):neg(right(p));
    if(op(p)==ADD && right(p)==x && cas_strict_sign(left(p))) return left(p);
    return 0;
}

static bool irrational_power(E f,E x)
{
    return op(f)==POW && !depends(right(f),x) && risch_irrational69(right(f));
}

/* At R^a = const != 0 the differential residue is proportional
   to R/R'. For two coprime polynomial bases their divisors separately
   exclude all integer relations between the logarithmic derivatives
   modulo rational logarithmic derivatives. The binomial edge argument
   then applies; first prove that the real branches overlap. */
static bool bases(E d,E x,bool *empty)
{
    if(op(d)!=ADD && op(d)!=SUB) return false;
    E h=left(d),g=right(d);
    if(!depends(g,x) && cas_strict_sign(g)) g=h;
    else if(depends(h,x) || !cas_strict_sign(h)) g=d;
    E p=left(g),q=right(g);
    if(g!=d && irrational_power(g,x)) {
        if(op(p)==DIV) {
            E a=offset(left(p),x),b=offset(right(p),x);
            return a && b && cas_strict_sign(sub(a,b));
        }
        return offset(p,x)!=0;
    }
    if((op(g)!=ADD && op(g)!=SUB) || !irrational_power(p,x) || !irrational_power(q,x))
        return false;
    QFrac a,b;
    QPoly r;
    if(!qf_read(left(p),x,&a) || !qf_read(left(q),x,&b) ||
       a.q.d || b.q.d || a.q.c[0]!=O || b.q.c[0]!=O || !a.p.d || !b.p.d || !qp_gcd(&r,&a.p,&b.p) || r.d) return false;
    const QPoly *terms[]={&a.p,&b.p};
    int ok=qp_common_interval(terms,2);
    if(!ok) *empty=true;
    return ok==1;
}

/* A common x^a times a rational sum can lose every finite pole
   after cancellation. Retain only a single Laurent monomial. */
static E combine(E f,E x)
{
    E a=left(f),b=right(f),h=left(a);
    if(op(a)!=DIV || op(b)!=DIV || left(b)!=h || !irrational_power(h,x) || left(h)!=x)
        return 0;
    QFrac u,v,r;
    if(!qf_read(node(DIV,O,right(a)),x,&u) || !qf_read(node(DIV,O,right(b)),x,&v) ||
       !qf_op(&r,op(f),&u,&v) || !qf_reduce(&r)) return 0;
    for(int i=0;i<r.p.d;i++) if(r.p.c[i]!=Z) return 0;
    for(int i=0;i<r.q.d;i++) if(r.q.c[i]!=Z) return 0;
    E c=divide(r.p.c[r.p.d],r.q.c[r.q.d]),m=add(right(h),integer(1+r.p.d-r.q.d));
    return divide(mul(c,power(x,m)),m);
}

static bool factors(E f,E *list,int *n,bool compare)
{
    if(op(f)==MUL) return factors(left(f),list,n,compare) && factors(right(f),list,n,compare);
    if(*n==10) return false;
    if(!compare) list[*n]=f;
    return f==list[(*n)++];
}

/* For H=(P/Q)^a and Q=x+b subtract D(c H/Q^k). A leftover
   C H/Q^(k+1), C!=0, would require a rational solution of
   Y'+a(P'/P-Q'/Q)Y=C/Q^(k+1). Y has at most a pole of order k
   at -b, no other finite poles, and vanishes at roots of P.
   Hence its growth exponent m is greater than -k. The leading
   coefficient cannot cancel as m+a(deg P-1) is irrational. */
static E remainder_power(E f,E x,bool *proved)
{
    E a=left(f),b=right(f),h=right(a),v=left(a),u=b;
    if(op(a)!=MUL || op(h)!=POW || op(left(h))!=DIV || op(v)!=DIV ||
       !cas_exact_num(left(v))) return 0;
    E p=left(left(h)),q=right(left(h)),off=offset(q,x);
    if(!off || !irrational(right(h),x)) return 0;
    while(op(u)==MUL) u=left(u);
    if(op(u)!=DIV || !cas_exact_num(left(u))) return 0;
    E l=right(u),k=right(l);
    if(l==q) k=O;
    else if(op(l)!=POW || left(l)!=q || cas_exact_den(k)!=1 || num(k)<1 || num(k)>16) return 0;
    if(right(v)!=power(q,add(k,O))) return 0;
    QFrac r;
    if(!qf_read(p,x,&r) || r.q.d || r.q.c[0]!=O || r.p.d<2 ||
       cas_exact_num(r.p.c[r.p.d])<=0 || !cas_strict_sign(subst(p,x,neg(off)))) return 0;
    E y=mul(u,h),terms[10]={0};
    int i=0,j=0;
    if(!factors(mul(u,diff(h,x)),terms,&i,false) || !factors(b,terms,&j,true) || i!=j) return 0;
    E c=binary(op(f),left(v),mul(k,left(u)));
    if(isint(c,0)) return op(f)==ADD?y:neg(y);
    if(cas_exact_num(c)) *proved=true;
    return 0;
}

E risch_rates620(E f,E x,bool *proved,bool *empty)
{
    int k=op(f),budget=110;
    if((k!=DIV && k!=ADD && k!=SUB) || cas_degrees() || !risch_candidate617(f,17,&budget) ||
       cas_sum_parameters(f,x)) return 0;
    if(k!=DIV) return op(left(f))==MUL?remainder_power(f,x,proved):combine(f,x);
    E n=left(f),d=right(f);
    if(cas_exact_num(n) && (bases(d,x,empty) ||
       ((op(d)==ADD || op(d)==SUB) && (ratio(left(d),right(d),x) || ratio(right(d),left(d),x))))) {
        *proved=true;
        return 0;
    }
    return *empty?0:sparse(n,d,x,proved);
}
