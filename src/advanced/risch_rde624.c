/* For exp(U), U a nonconstant algebraic function, the exponential
   coefficient of Liouville's equation after trace must solve
                        dR + R dU = dx.
   All U below are regular on the finite smooth affine chart. A finite
   pole of R would give an uncancelled pole of dR there. These tests
   only certify impossibility. They make no independence assumption
   about constants such as 1+sqrt(2). */
#include "qfield.h"

enum { GROUPS=4 };
typedef struct {
    QPoly p;                 /* monic, regardless of branch */
    int m,orient,sign,count;
    E weight,scale;
} Radical;
typedef struct { Radical r[GROUPS];int n,budget; } Sum;

static bool same_poly(const QPoly *a,const QPoly *b) {
    return a->d==b->d && !memcmp(a->c,b->c,(1+a->d)*sizeof(E));
}
static E magnitude(E a,int m,E scale) {
    if(num(a)<0) a=neg(a);
    if(op(a)!=NUM) return 0;
    for(int i=0;i<m;i++) {
        scale=mul(scale,a);
        if(op(scale)!=NUM) return 0;
    }
    return scale;
}
/* Combine c_i*(k_i P)^(1/m) without constructing an algebraic
   number field. Equal signs suffice. For two opposite signs compare
   exact m-th powers of magnitudes. Reject possible cancellations. */
static bool append(Sum *s,E base,E x,int m,E a) {
    int d=polynomial_order(base,x);
    QFrac q;
    if(d<1 || d>8 || !qf_read(base,x,&q) || !q.p.d || q.q.d) return false;
    E k=q.p.c[q.p.d];
    if(!cas_exact_num(k) || !qp_scale(&q.p,divide(integer(1),k))) return false;
    int sign=num(a)>0?1:-1,orient=num(k)>0?1:-1;
    if(m&1) { sign*=orient;orient=1; }
    if(num(k)<0) k=neg(k);
    if(op(k)!=NUM) return false;
    for(int i=0;i<s->n;i++) {
        Radical *r=s->r+i;
        if(m!=r->m || !same_poly(&q.p,&r->p)) continue;
        if(orient!=r->orient || r->count<0) return false;
        if(sign==r->sign) { r->count++;return true; }
        if(r->count!=1) return false;
        E u=magnitude(a,m,k),v=magnitude(r->weight,m,r->scale);
        if(!u || !v) return false;
        int diff=cas_exact_num(sub(u,v));
        if(!diff) return false;
        if(diff>0) r->sign=sign;
        r->count=-1;
        return true;
    }
    if(s->n==GROUPS) return false;
    s->r[s->n++]=(Radical){q.p,m,orient,sign,1,a,k};
    return true;
}
static bool collect(Sum *s,E f,E x,E a,int depth) {
    tick();
    if(!depth || --s->budget<0 || !cas_exact_num(a)) return false;
    int k=op(f);
    E l=left(f),r=right(f);
    if(k==NUM) return true;
    if(k==NEG) return collect(s,l,x,neg(a),depth-1);
    if(k==ADD || k==SUB) return collect(s,l,x,a,depth-1) &&
        collect(s,r,x,k==ADD?a:neg(a),depth-1);
    if(k==MUL && op(l)==NUM) return collect(s,r,x,mul(a,l),depth-1);
    if(k==MUL && op(r)==NUM) return collect(s,l,x,mul(a,r),depth-1);
    if(k==DIV && cas_exact_num(r)) return collect(s,l,x,divide(a,r),depth-1);
    if(k==SQRT) return append(s,l,x,2,a);
    return k==POW && cas_exact_num(r)==1 && den(r)>=2 && den(r)<=31 &&
        append(s,l,x,den(r),a);
}
static int gcd(int a,int b) { return b?gcd(b,a%b):a; }

/* Same affine base. Put t^N = orient*P, N=lcm(m,n). The phase
   has powers h=N/m>k=N/n. Choose the sign of t so the leading
   coefficient is negative and the lower positive. Scaling R by a
   real constant gives R' - u*t^(h-1) R + v*t^(k-1) R = -t^(N-1)
   with u,v>0. R must be polynomial. Descending from degree N-h,
   its coefficients are nonnegative. Every nonzero term forces a
   nonzero term h-k places below it via v, until one lands below
   degree h-1 on the left, where cancellation is impossible. */
static bool mixed(const Radical *a,const Radical *b) {
    if(a->m>b->m) { const Radical *tmp=a;a=b;b=tmp; }
    int d=gcd(a->m,b->m),h=b->m/d,k=a->m/d;
    if(a->orient!=b->orient && !(d&1)) return false;
    int u=a->sign,v=b->sign;
    if(a->orient<0 && (b->m&1)) v=-v;
    if(b->orient<0 && (a->m&1)) u=-u;
    return (u<0 && v>0) || ((h&1? -u:u)<0 && (k&1? -v:v)>0);
}
/* For y^m=P(x) square-free of degree d>1 and U=A y, the equation
   at every point at infinity bounds the x-weight of R by 1-d/m<1.
   In the smooth affine ring all components x^i y^j, j<m, respect
   this bound separately by projection onto the y characters.
   Hence R belongs to C[y]. But (R_y+A R) P'(x) = m y^(m-1)
   is impossible: x has degree d over C(y), by Eisenstein at a
   simple zero of P in C[x] and irreducibility of y^m-P(x). */
static bool nonlinear(const QPoly *p) {
    QPoly t,g;
    return p->d>1 && qp_deriv(&t,p) && qp_gcd(&g,p,&t) && !g.d;
}
/* Distinct affine bases y_i^m_i=x+b_i give independent characters
   by ramification. If the largest weight W=max(1/m_i) is unique,
   R has weight <=1-W at every infinity. Its polynomial basis
   expansion has constant coefficients c_J, with digits J_i<m_i.
   At y_i=0, reduce dR+R dU=dx modulo y_i^(m_i-1) in local
   coordinate y_i. Other roots are constant to this order. Across
   all choices of those roots it follows c_(J+e_i)=-A_i c_J/(J_i+1)
   whenever J_i+1<m_i. Thus all coefficients would be nonzero,
   contradicting the weight bound.

   For two square roots y,z, absorb all scales into coefficients
   A,B. Set t=y+z, D=y^2-z^2 !=0. Then U=M t+N/t,
   M=(A+B)/2, N=D(A-B)/2 and 2 dx=(t-D^2/t^3)dt. If one of M,N
   vanishes, exp(U) dx has nonzero residue at zero or infinity.
   Otherwise R must be Laurent with exponents -1..1. Comparing
   coefficients at 1,0,-2,-3 gives R_0=-1/(2 M^2)=-D^2/(2 N^2),
   which would require A B=0. */
static bool obstruction(Sum *s) {
    if(s->n==1) return nonlinear(&s->r[0].p);
    if(!s->n) return false;
    int lo=32,count=0;
    for(int i=0;i<s->n;i++) {
        Radical *a=s->r+i;
        if(a->p.d!=1) return false;
        if(lo>a->m) { lo=a->m;count=0; }
        if(lo==a->m) count++;
        for(int j=0;j<i;j++)
            if(same_poly(&a->p,&s->r[j].p)) return s->n==2 && mixed(a,s->r+j);
    }
    return count==1 || (s->n==2 && lo==2);
}
/* Allocate this chart's local arrays only when it is selected. */
__attribute__((noinline)) bool risch_rde624(E f,E x) {
    if(op(f)!=EXP || scratch_available()<3800) return false;
    Sum s={.budget=52};
    if(!collect(&s,left(f),x,integer(1),14) || !obstruction(&s)) return false;
    const QPoly *q[GROUPS];
    int n=0;
    for(int i=0;i<s.n;i++) {
        Radical *a=s.r+i;
        if(a->m&1) continue;
        if(a->orient<0 && !qp_scale(&a->p,integer(-1))) return false;
        q[n++]=&a->p;
    }
    return !n || qp_common_interval(q,n)==1;
}

