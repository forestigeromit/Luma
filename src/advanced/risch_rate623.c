/* Integrals admitting a real coordinate z with differential
   c*exp(lambda*z) P(z)/(z-r)^m dz. Allow any constant rate whose
   sign can be certified and a free exponent with an exceptional
   branch. No independence assumption about pi, e, etc. */
#include "qfield.h"
#define O integer(1)
#define Z integer(0)
static bool zero(E f) { return isint(f,0); }
static bool rational(E v) { return op(v)==NUM; }

/* Coarse rational enclosures for a polynomial in a sum of constants.
   The comparisons below are exact, including very small residues. */
typedef struct { E l,u; } Bound;
static bool le(E a,E b) {
    return (int64_t)num(a)*den(b)<=(int64_t)num(b)*den(a);
}
static bool enclose(E f,Bound *v,int *quota) {
    if(--*quota<0) return false;
    if(rational(f)) { *v=(Bound){f,f}; return true; }
    if(op(f)==PI) { *v=(Bound){rat(333,106),rat(22,7)};return true; }
    if(op(f)==EULER) { *v=(Bound){rat(19,7),rat(11,4)};return true; }
    int k=op(f);
    if(k!=ADD && k!=SUB && k!=MUL && k!=NEG) return false;
    Bound a,b;
    if(!enclose(left(f),&a,quota)) return false;
    if(k==NEG) *v=(Bound){neg(a.u),neg(a.l)};
    else {
        if(!enclose(right(f),&b,quota)) return false;
        if(k==ADD) *v=(Bound){add(a.l,b.l),add(a.u,b.u)};
        else if(k==SUB) *v=(Bound){sub(a.l,b.u),sub(a.u,b.l)};
        else {
            E p[4]={mul(a.l,b.l),mul(a.l,b.u),mul(a.u,b.l),mul(a.u,b.u)};
            *v=(Bound){p[0],p[0]};
            for(int i=0;i<4;i++) {
                if(!rational(p[i])) return false;
                if(le(p[i],v->l)) v->l=p[i];
                if(le(v->u,p[i])) v->u=p[i];
            }
        }
    }
    return rational(v->l) && rational(v->u);
}
static int sign(E f) {
    int s=cas_strict_sign(f),quota=36;
    if(s) return s;
    Bound b;
    return enclose(f,&b,&quota)?(num(b.l)>0)-(num(b.u)<0):0;
}

/* Sums of affine powers with a common unbounded real interval. */
static E powers(E f,E x,int *dir,int *budget) {
    if(--*budget<0) return 0;
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==ADD || k==SUB) {
        E u=powers(a,x,dir,budget);
        if(!u) return 0;
        E v=powers(b,x,dir,budget);
        return v?binary(k,u,v):0;
    }
    if(k==MUL && rational(a)) {
        E v=powers(b,x,dir,budget);
        return v?mul(a,v):0;
    }
    if(k==SQRT) b=rat(1,2);
    else if(k!=POW || !rational(b) || den(b)==1) return 0;
    if(polynomial_order(a,x)!=1) return 0;
    E m=diff(a,x),n=add(b,O);
    if(!rational(m) || zero(m) || !rational(n)) return 0;
    int d=num(m)>0?1:-1;
    if(*dir && *dir!=d) return 0;
    *dir=d;
    return divide(power(a,n),mul(n,m));
}

typedef struct { E x,z,u,p,du,phase; bool jac; } Pull;
static E logarithm(E f,int budget) {
    int k=op(f);
    if(k==LOG) return f;
    if(!budget || k<ADD || k>NEG) return 0;
    E t=logarithm(left(f),budget-1);
    return t?t:logarithm(right(f),budget-1);
}
/* Do not consume a factor inside an additive coefficient. */
static E peel(E f,Pull *p,int budget) {
    if(!budget) return 0;
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==MUL || k==DIV) {
        E u=peel(a,p,budget-1);
        if(!u) return 0;
        E v=k==MUL?peel(b,p,budget-1):b;
        return v?binary(k,u,v):0;
    }
    if(k==NEG) { E u=peel(a,p,budget-1); return u?neg(u):0; }
    if(p->u) {
        if(!p->p) {
            if(f==p->u) { p->p=O; return O; }
            if(k==POW && a==p->u && !depends(b,p->x)) { p->p=b; return O; }
        }
        if(p->du && f==p->du && !p->jac) { p->jac=true; return O; }
    } else if(!p->phase && k==EXP && polynomial_order(a,p->x)==1) {
        p->phase=a;
        return O;
    }
    return f;
}

/* Translate the numerator to the only pole and check every
   coefficient of the denominator against the same translation. */
static bool translate(QPoly *p,E r) {
    for(int j=0;j<p->d;j++) for(int k=p->d-1;k>=j;k--) {
        p->c[k]=cas_add_mul(p->c[k],p->c[k+1],r);
        if(!rational(p->c[k])) return false;
    }
    return true;
}
static E simple(const QPoly *p,int m,E t) {
    E y=Z;
    for(int j=0;j<=p->d;j++) {
        int k=j-m+1;
        E u=k?divide(cas_pow_int(t,k),integer(k)):cas_log_abs(t);
        y=cas_add_mul(y,p->c[j],u);
    }
    return y;
}
static E moment(E f,E x,bool strict,bool *proved) {
    if(op(f)!=MUL && op(f)!=DIV) return 0;
    Pull p={.x=x};
    E c=O;
    if(contains_kind(f,LOG)) {
        p.z=logarithm(f,12); p.u=left(p.z);
        if(!p.z || !depends(p.u,x)) return 0;
        int k=op(p.u);
        E d=p.u;
        if(k==COS || k==SIN) {
            d=left(p.u);
            p.du=unary(k==COS?SIN:COS,d);
            if(k==COS) c=neg(c);
        }
        if(polynomial_order(d,x)!=1) return 0;
        E m=diff(d,x);
        if(!sign(m)) return 0;
        c=divide(c,m);
    } else if(!contains_kind(f,EXP)) return 0;
    E g=peel(f,&p,14);
    if(!g || (p.du && !p.jac)) return 0;
    E lambda,H;
    bool free=false;
    if(p.u) {
        if(!p.p) return 0;
        lambda=add(p.p,O);
        free=op(p.p)==VAR;
        H=power(p.u,lambda);
        g=subst(g,p.z,var('~'));
        if(depends(g,x)) return 0;
        g=subst(g,var('~'),x);
    } else {
        if(!p.phase) return 0;
        lambda=diff(p.phase,x); H=unary(EXP,p.phase);p.z=x;
    }
    if(!free && !sign(lambda) && !zero(lambda)) return 0;
    QFrac *q=scratch_try(sizeof *q);
    if(!q || !qf_read(g,x,q) || !qf_reduce(q)) return 0;
    int m=q->q.d;
    if(m<1 || m>12 || q->p.d>12) return 0;
    E a=q->q.c[m],r=divide(neg(q->q.c[m-1]),cas_scale(m,a));
    if(!rational(r) || !translate(&q->q,r) || !translate(&q->p,r)) return 0;
    for(int i=0;i<m;i++) if(!zero(q->q.c[i])) return 0;
    E t=sub(p.z,r);
    c=divide(c,a);
    if(zero(lambda)) return mul(c,simple(&q->p,m,t));
    /* For j>=2, I[-j]=(lambda*I[1-j]-H*t^(1-j))/(j-1).
       Process coefficients downwards. I[-1] is the sole possible
       logarithmic obstruction in this exponential extension. */
    E rem=Z,res=Z;
    for(int j=m;j>=2;j--) {
        E v=divide(add(qp_at(&q->p,m-j),res),integer(j-1));
        rem=cas_sub_mul(rem,v,cas_pow_int(t,1-j));
        res=mul(v,lambda);
    }
    res=add(res,qp_at(&q->p,m-1));
    if(!zero(res) && strict) { if(!free && sign(res)) *proved=true; return 0; }
    E next=Z;
    for(int j=q->p.d-m;j>=0;j--) {
        next=divide(sub(q->p.c[m+j],cas_scale(j+1,next)),lambda);
        rem=cas_add_mul(rem,next,cas_pow_int(t,j));
    }
    E result=mul(H,rem);
    if(!zero(res)) {
        E factor=unary(EXP,p.u?mul(lambda,r):subst(p.phase,x,r));
        result=cas_add_mul(result,mul(res,factor),unary(EINT,mul(lambda,t)));
    }
    if(free) result=piece(node(EQ,p.p,integer(-1)),simple(&q->p,m,t),result);
    return mul(c,result);
}
E cas_rate623(E f,E x,bool strict,bool *proved) {
    if(contains_kind(f,IMAG) || contains_kind(f,REAL) || contains_kind(f,PIECE) ||
       contains_kind(f,INF)) return 0;
    if((op(f)==ADD || op(f)==SUB || op(f)==SQRT || op(f)==POW)
       && cas_sum_parameters(f,x)) {
        int dir=0,budget=20;
        E y=powers(f,x,&dir,&budget);
        if(y) return y;
    }
    E y=moment(f,x,strict,proved);
    if(y && contains_kind(y,REAL)) return 0;
    return y;
}
