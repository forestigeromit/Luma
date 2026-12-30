/* Primitive extensions T=log G, atan G, or sums of such primitives.
   Take the polynomial part at T=infinity in Liouville's equation.
   Logarithmic derivatives contribute only in degree zero.  For A T^m,
   m>0, the leading coefficient requires D B=A-c DT, c constant.
   Every test below exhibits a real interval before using this equation. */
#include "qfield.h"
#define Z integer(0)
#define O integer(1)
static bool zero(E a) { return isint(a,0); }

/* Restrict inputs to polynomials over Q, without removing any poles. */
static bool read_poly(E f,E x,QPoly *p) {
    int d=polynomial_order(f,x);
    if(d<=0 || d>ROOT_DEG) return false;
    QFrac t;
    if(!qf_read(f,x,&t) || t.q.d || t.p.d!=d || !isint(t.q.c[0],1)) return false;
    *p=t.p;
    return true;
}
static E slope(E f,E x) {
    QPoly p;
    return polynomial_order(f,x)==1 && read_poly(f,x,&p)?p.c[1]:0;
}
static bool squarefree(QPoly *p) {
    QPoly d,g;
    return qp_deriv(&d,p) && qp_gcd(&g,p,&d) && !g.d;
}
static int radical(E f,E x,QPoly *p) {
    int n=op(f)==SQRT?2:op(f)==POW && cas_exact_num(right(f))==1?den(right(f)):0;
    if(n<2 || n>ROOT_DEG || !read_poly(left(f),x,p) || num(p->c[p->d])<=0 ||
       !squarefree(p)) return 0;
    return n;
}

/* L_j=log L_(j-1), L_0 linear.  Inductively DL_j has a simple
   normal pole at L_(j-1)=0, hence is not exact in the field below.
   For j>=2, A=1 gives B=x+b.  At the next step (x+b) DL_j
   has nonconstant residue x+b modulo L_(j-1), impossible even for
   m=1 when logarithmic derivatives with constant residues are allowed. */
static bool tower(E t,E x) {
    if(op(t)!=LOG || op(left(t))!=LOG) return false;
    while(op(t)==LOG) { tick(); t=left(t); }
    return slope(t,x)!=0;
}

/* A sum of logs of positive-slope linear factors has rational DT
   with strictly positive residues. An atan of a linear argument
   contributes a pair of nonreal poles, also simple. */
static bool simple(E t,E x,bool angles,int budget) {
    if(!budget) return false;
    if(op(t)==ADD) {
        if(!simple(left(t),x,angles,budget-1)) return false;
        /* Only permit an atan by itself or after logs, guarding
           cancellation between opposing angles. */
        return simple(right(t),x,angles && !contains_kind(left(t),ATAN),budget-1);
    }
    if(op(t)==ATAN && angles) return slope(left(t),x)!=0;
    return op(t)==LOG && cas_exact_num(slope(left(t),x))>0;
}

/* y^n=P with squarefree nonconstant P is irreducible over C(x).
   On this curve count distinct finite x coordinates supporting poles
   of DT. For log(g) they are the zeros of g=u+y, u=x or 0.
   For atan(g) the fibres g=i and g=-i supply them instead. */
static int support(E t,E x) {
    int kind=op(t);
    if(kind!=LOG && kind!=ATAN) return 0;
    E f=left(t);
    bool shift=op(f)==ADD;
    if(shift) {
        if(left(f)==x) f=right(f);
        else if(right(f)==x) f=left(f);
        else return 0;
    }
    QPoly p;
    int n=radical(f,x,&p);
    if(!n) return 0;
    if(kind==ATAN && shift) {
        /* P-(i-x)^n and its conjugate cannot both be powers of the
           same linear factor: the leading coefficient is real while
           the coefficient at n-1 has nonzero imaginary part. */
        if(p.d==n && isint(p.c[n],n%2?-1:1)) return 0;
        return 2;
    }
    QPoly d,g;
    qp_set(&d,O);
    if(kind==ATAN) {
        if(n%2) return 2; /* disjoint fibres P=+i and P=-i */
        if(!qp_addmul(&p,&d,0,integer(n%4?1:-1))) return 0;
    } else if(shift && !qp_addmul(&p,&d,n,integer(n%2?1:-1))) return 0;
    if(!p.d || !qp_deriv(&d,&p) || !qp_gcd(&g,&p,&d)) return 0;
    return p.d-g.d;
}

/* If DT has a finite pole and A has none then c=0 by residues.
   For A a product of fractional powers of coprime squarefree
   polynomials, projecting B to A's character yields A R, R rational,
   D R + (D A/A) R = 1. The fractional residues force R to have
   no finite poles and to vanish at every root. At infinity deg R=1,
   excluding two or more roots. For a sum of two roots of different
   orders the characters are distinct, so project to either one. */
static bool amplitude(E a,E x) {
    QPoly p,q,g;
    int n=radical(a,x,&p);
    if(n) return p.d>=2;
    int k=op(a);
    if(k!=MUL && k!=ADD && k!=SUB) return false;
    n=radical(left(a),x,&p);
    int m=radical(right(a),x,&q);
    if(!m || !n) return false;
    if(k==MUL) return qp_gcd(&g,&p,&q) && !g.d;
    return n!=m && (p.d>=2 || q.d>=2);
}
static bool coefficient(E a,E t,E x) {
    if(op(t)==POW && cas_exact_den(right(t))==1 && num(right(t))>0) t=left(t);
    if(op(a)==EXP) {
        /* H=exp(kx+h). An elementary primitive H R would require
           DR+kR=T^m. R is polynomial in T as all its finite primes
           are normal. Its leading rational coefficient is 1/k,
           and the next equation has a simple pole -m DT/k, which
           a rational derivative plus k times that rational cannot. */
        return slope(left(a),x) && simple(t,x,false,8);
    }
    return amplitude(a,x) && (simple(t,x,true,8) || support(t,x)>=1);
}
static bool lifted(E f,E x) {
    E a=0;
    if(op(f)==DIV) {
        if(!slope(right(f),x)) return false;
        a=right(f); f=left(f);
    }
    int m=1;
    if(op(f)==POW && cas_exact_den(right(f))==1) {
        m=num(right(f)); f=left(f);
    }
    if(m<=0) return false;
    if(!a && tower(f,x)) return true;
    /* For A=1/L a pole of DT away from L forces c=0, leaving
       A with a simple pole. For A=1 and m>=2, B=x+b. Exactness of
       (x+b) DT requires all finite poles to lie over the same -b. */
    return (a || m>=2) && support(f,x)>=2;
}

/* Remove a logarithmic exact part before testing the algebraic
   remainder. Store each expression as (u, v, j): its value is
   u*y^j, v is u with formal log generators set to zero, y=sqrt(P).
   Divisors cannot contain log generators, so evaluation at zero does
   not silently cancel a pole. Check proportionality against the whole
   derivative in Q(x)[T1,T2] before acting on the remainder. */
typedef struct { E u,v; int j; } Term;
typedef struct { E x,y,l,t; int budget; } Extract;
static bool split(Extract *s,E f,Term *out) {
    tick();
    if(--s->budget<0) return false;
    int k=op(f);
    E a=left(f),b=right(f);
    if(f==s->x || k==NUM) { *out=(Term){f,f,0}; return true; }
    if(k==SQRT) {
        if(s->y && s->y!=f) return false;
        s->y=f; *out=(Term){O,O,1}; return true;
    }
    if(k==LOG) {
        if(!s->l) s->l=f;
        if(f!=s->l) {
            if(s->t && s->t!=f) return false;
            s->t=f;
        }
        *out=(Term){f,Z,0}; return true;
    }
    if(k==POW) {
        if(a!=s->x || cas_exact_den(b)!=1 || num(b)<-ROOT_DEG || num(b)>ROOT_DEG) return false;
        *out=(Term){f,f,0}; return true;
    }
    if(k==NEG) {
        if(!split(s,a,out)) return false;
        out->u=neg(out->u); out->v=neg(out->v);
        return true;
    }
    if(k!=ADD && k!=SUB && k!=MUL && k!=DIV) return false;
    Term l,r;
    if(!split(s,a,&l) || !split(s,b,&r)) return false;
    if(k==DIV && (contains_kind(b,LOG) || zero(r.v))) return false;
    if((k==ADD || k==SUB) && l.j!=r.j) return false;
    out->u=binary(k,l.u,r.u);
    out->v=l.v==l.u && r.v==r.u?out->u:binary(k,l.v,r.v);
    out->j=l.j;
    if((k==MUL || k==DIV) && r.j) {
        if((k==MUL)==(l.j!=0)) {
            out->u=binary(k,out->u,left(s->y));
            out->v=binary(k,out->v,left(s->y));
        }
        out->j^=1;
    }
    return true;
}
static E extract(E f,E x,bool *proved) {
    if(!contains_kind(f,SQRT) || !contains_kind(f,LOG) || scratch_available()<12000) return 0;
    Extract s={x,0,0,0,95};
    Term a;
    if(!split(&s,f,&a) || !a.j || !s.t || !s.l) return 0;
    QPoly p;
    if(!radical(s.y,x,&p) || cas_exact_num(slope(left(s.t),x))<=0 ||
       cas_exact_num(slope(left(s.l),x))<=0) return 0;
    E base=left(s.y),t=mul(s.l,s.t),dt=diff(t,x);
    E target=add(mul(base,dt),mul(divide(diff(base,x),integer(2)),t));
    E c=qf_proportion(mul(sub(a.u,a.v),base),target,x);
    if(!c || zero(c) || op(c)!=NUM) return 0;
    E y=mul(c,mul(t,s.y));
    if(zero(a.v)) return y;
    /* For x^j/sqrt(A*x^n+B) use the binomial criterion:
       (j+1)/n or (j+1)/n-1/2 has to be integral. */
    QFrac r;
    if(zero(p.c[0]) || !qf_read(mul(a.v,base),x,&r)) return 0;
    if(qp_zero(&r.p)) return y;
    for(int i=1;i<p.d;i++) if(!zero(p.c[i])) return 0;
    for(int i=0;i<r.p.d;i++) if(!zero(r.p.c[i])) return 0;
    for(int i=0;i<r.q.d;i++) if(!zero(r.q.c[i])) return 0;
    int j=r.p.d-r.q.d;
    if(2*(j+1)%p.d) { *proved=true; return 0; }
    if(j==p.d-1) {
        E c=divide(r.p.c[r.p.d],mul(r.q.c[r.q.d],p.c[p.d]));
        return add(y,mul(mul(c,rat(2,p.d)),s.y));
    }
    if(j!=-1) return 0;
    /* dy=n(y^2-B)dx/(2xy). */
    E b=p.c[0],z=unary(SQRT,num(b)>0?b:neg(b));
    /* Use (y-z)/(y+z)=A*x^n/(y+z)^2 near x=0. */
    E v=num(b)>0?cas_log_abs(divide(mul(p.c[p.d],cas_pow_int(x,p.d)),cas_pow_int(add(s.y,z),2))):
                  cas_scale(2,unary(ATAN,divide(s.y,z)));
    E w=divide(r.p.c[r.p.d],r.q.c[r.q.d]);
    return add(y,mul(divide(w,cas_scale(p.d,z)),v));
}

E risch_log623(E f,E x,bool *proved) {
    if(!contains_kind(f,LOG) && !contains_kind(f,ATAN)) return 0;
    if(scratch_available()<3800) return 0;
    if(lifted(f,x)) *proved=true;
    if(op(f)==MUL) {
        E a=left(f),b=right(f);
        if(coefficient(a,b,x) || coefficient(b,a,x)) *proved=true;
        else if(op(a)==MUL && op(b)!=MUL) {
            E u=left(a),v=right(a);
            if((op(u)==LOG || op(u)==ATAN) && coefficient(node(MUL,v,b),u,x)) *proved=true;
            if((op(v)==LOG || op(v)==ATAN) && coefficient(node(MUL,u,b),v,x)) *proved=true;
        }
    }
    return *proved?0:extract(f,x,proved);
}

/* Ordinary integration only. For L=a*x+b, substituting u=log L
   gives int log u exp(u) du = exp(u) log u - Ei(u).
   For H=exp(kx+h), integrate H log L by parts at the root of L. */
static E terms(E t,E q,E k,E x,int depth) {
    if(depth>7) return 0;
    if(op(t)==ADD || op(t)==SUB) {
        E a=terms(left(t),q,k,x,depth+1),b=terms(right(t),q,k,x,depth+1);
        return a && b?binary(op(t),a,b):0;
    }
    if(op(t)!=LOG) return 0;
    E l=left(t),m=slope(l,x);
    if(!m || num(m)<=0) return 0;
    E z=divide(neg(subst(l,x,Z)),m),c=unary(EXP,subst(q,x,z));
    return mul(c,unary(EINT,divide(mul(k,l),m)));
}
E cas_log_special623(E f,E x) {
    if(op(f)==LOG && op(left(f))==LOG) {
        E t=left(f),l=left(t),m=slope(l,x);
        if(m) return divide(sub(mul(l,f),unary(EINT,t)),m);
    }
    if(op(f)!=MUL || !contains_kind(f,LOG)) return 0;
    E a=left(f),t=right(f);
    if(op(t)==EXP) { E tmp=a;a=t;t=tmp; }
    if(op(a)!=EXP || (op(t)!=ADD && op(t)!=SUB)) return 0;
    E q=left(a),k=slope(q,x);
    if(!k) return 0;
    E w=terms(t,q,k,x,0);
    return w?divide(sub(f,w),k):0;
}
