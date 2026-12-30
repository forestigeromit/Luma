/* Real differentials pulled back from a conic or an even rational
   function. All tests on coefficients are identities in Q[x]. */
#include "qfield.h"

#define Z integer(0)
#define O integer(1)
#define TWO integer(2)
static E sq(E a) { return cas_pow_int(a,2); }
static bool zero(E a) { return isint(a,0); }
static E root(E a) { return unary(SQRT,a); }
static bool poly(E f,E x,QPoly *p) {
    QFrac q;
    if(!qf_read(f,x,&q) || q.q.d) return false;
    *p=q.p;return true;
}
/* Reduce before completing the square: this also works if a*a
   or the discriminant would not fit in a coefficient. */
static E inverse(E t,E a,E b,E c,E original,bool *empty) {
    if(!cas_exact_num(a) || op(b)!=NUM || op(c)!=NUM) return 0;
    E h=divide(divide(b,a),TWO),k=sub(divide(c,a),sq(h));
    if(op(h)!=NUM || op(k)!=NUM) return 0;
    E u=add(t,h);
    if(num(a)<0) {
        if(num(k)>=0) { *empty=true; return 0; }
        return divide(unary(ASIN,divide(u,root(neg(k)))),root(neg(a)));
    }
    if(zero(k)) return 0;
    E q=(original && isint(a,1) && zero(b))?original:add(sq(u),k);
    return divide(cas_log_abs(add(u,root(q))),root(a));
}
static E conic(E p,E q,E x,bool *empty) {
    /* t=1/L changes dx / sqrt(L^2 Q) into -dt/(L' sqrt(Q/L^2)).
       The square of L cancels without a choice of sign on either side. */
    if(op(p)==NUM && op(q)==MUL) {
        E a=left(q),b=right(q);
        if(op(a)!=POW || !isint(right(a),2)) { a=right(q); b=left(q); }
        QPoly v,w;
        if(op(a)==POW && isint(right(a),2) && polynomial_order(left(a),x)==1 &&
           polynomial_order(b,x)==2 && poly(left(a),x,&v) && v.d==1 &&
           poly(b,x,&w) && w.d==2) {
            E d=v.c[1],e=v.c[0],A=divide(w.c[2],sq(d)),B=divide(w.c[1],d);
            E j=sub(add(mul(A,sq(e)),w.c[0]),mul(B,e)), k=sub(B,cas_scale(2,mul(A,e)));
            E y=inverse(divide(O,left(a)),j,k,A,0,empty);
            return y?mul(neg(divide(p,d)),y):0;
        }
    }
    /* t=x^m. Require the numerator and all three possible powers
       of the radicand to match, including terms absent on input. */
    int degree=polynomial_order(p,x);
    if(degree<1 || degree>=ROOT_DEG/2) return 0;
    int m=degree+1;
    if(polynomial_order(q,x)!=2*m) return 0;
    QPoly v,w;
    if(!poly(p,x,&v) || v.d!=m-1 || !poly(q,x,&w) || w.d!=2*m) return 0;
    for(int i=0;i<m-1;i++) if(!zero(v.c[i])) return 0;
    for(int i=1;i<2*m;i++) if(i!=m && !zero(w.c[i])) return 0;
    if(!(m%2) && num(w.c[2*m])<0 && num(w.c[m])<=0 && num(w.c[0])<=0) {
        *empty=true;return 0;
    }
    E y=inverse(cas_pow_int(x,m),w.c[2*m],w.c[m],w.c[0],q,empty);
    return y?mul(divide(v.c[m-1],integer(m)),y):0;
}

/* If D is a polynomial and A=x+h, set t=A/sqrt(D). Then
   2 D sqrt(D) dt=(2D-A D') dx, z=t^2=F/B after cancellation.
   Recover P and Q in P(z)/Q(z) by triangular coefficient matching
   against B^n, B^(n-1) F, ..., F^n. A possible generator alone
   proves nothing: the last remainder must vanish exactly. */
static bool chart(QPoly *out,const QPoly *p,const QPoly *B,const QPoly *F,int n) {
    QPoly rem=*p;
    qp_set(out,Z);
    for(int i=0;i<=n;i++) {
        QPoly h;
        qp_set(&h,O);
        for(int j=0;j<n;j++) if(!qp_mul(&h,&h,j<i?F:B)) return false;
        if(rem.d>h.d) return false;
        E c=divide(qp_at(&rem,h.d),h.c[h.d]);
        if(op(c)!=NUM || !qp_addmul(&rem,&h,0,neg(c))) return false;
        out->c[i]=c;
        if(!zero(c)) out->d=i;
    }
    return qp_zero(&rem);
}
extern int rational_factor(const E *,int,E *);
static E rational_zero(const QPoly *q) {
    E c[3];
    if(zero(q->c[0])) return Z;
    int d=rational_factor(q->c,q->d,c);
    if(d==1 && cas_exact_num(c[1])) return divide(neg(c[0]),c[1]);
    if(d!=2 || !cas_exact_num(c[2])) return 0;
    E t=sub(sq(c[1]),cas_scale(4,mul(c[2],c[0])));
    if(cas_exact_num(t)<=0 || op(t=root(t))!=NUM) return 0;
    return divide(sub(t,c[1]),cas_scale(2,c[2]));
}
static E value(const QPoly *p,E t) {
    E y=p->c[p->d];
    for(int i=p->d-1;i>=0;i--) {
        y=cas_add_mul(p->c[i],t,y);
        if(op(y)!=NUM) return 0;
    }
    return y;
}
/* Simple rational poles in z. For a positive pole use the ratio
   (A - sqrt(c) sqrt(D))/(A + sqrt(c) sqrt(D)) even when A crosses 0. */
static E prim(QPoly *p,QPoly *q,E a,E r) {
    if(q->d<=p->d || qp_zero(p)) return 0;
    QPoly dq;
    if(!qp_deriv(&dq,q)) return 0;
    E y=Z;
    while(q->d) {
        E c=rational_zero(q);
        if(!c || op(c)!=NUM) return 0;
        QPoly m={.d=1,.c={neg(c),O}};
        if(!qp_div(q,q,&m)) return 0;
        E j=value(p,c),k=value(&dq,c);
        if(!j || !k || zero(k)) return 0;
        E u=divide(j,k),v;
        if(zero(c)) v=neg(divide(r,a));
        else if(num(c)>0) {
            E s=root(c),t=mul(s,r);
            v=cas_log_abs(divide(sub(a,t),add(a,t)));
            u=divide(divide(u,TWO),s);
        } else {
            E s=root(neg(c));
            v=unary(ATAN,divide(a,mul(s,r)));
            u=divide(u,s);
        }
        y=cas_add_mul(y,u,v);
    }
    return y;
}
static E reduce(const QPoly *p,const QPoly *q,const QPoly *D,E x,E r,E h,bool common) {
    QPoly a={.d=1,.c={h,O}},B,F,V;
    if(common) {
        if(!qp_div(&B,D,&a)) return 0;
        F=a;
    } else {
        B=*D;
        if(!qp_mul(&F,&a,&a)) return 0;
    }
    if(B.d<=F.d || q->d%B.d) return 0;
    int n=q->d/B.d;
    if(n<1 || n>4) return 0;
    if(!qp_deriv(&V,D) || (!common && !qp_mul(&V,&V,&a)) ||
       !qp_scale(&V,integer(-1)) || !qp_addmul(&V,&B,0,TWO)) return 0;
    QPoly g,P,Q;
    if(!qp_div(&g,p,&V) || !qp_scale(&g,TWO) || !chart(&P,&g,&B,&F,n-1) ||
       !chart(&Q,q,&B,&F,n)) return 0;
    return prim(&P,&Q,add(x,h),r);
}
static E pull(E a,E b,E r,E x) {
    int d=polynomial_order(left(r),x),m=polynomial_order(b,x);
    if(d<3 || d>7 || m<d-1 || m>16 || m!=polynomial_order(a,x) ||
       (m%d && m%(d-1))) return 0;
    QPoly p,q,D;
    if(!poly(a,x,&p) || !poly(b,x,&q) || !poly(left(r),x,&D) ||
       D.d!=d || p.d!=m || q.d!=m) return 0;
    /* For odd d, D has a positive half-line. Otherwise only proceed
       when there is a real interval for the original square root. */
    if(!(d&1) && num(D.c[d])<0 && num(D.c[0])<=0) return 0;
    if(!(m%(d-1))) {
        E t=rational_zero(&D);
        if(t && op(t)==NUM) {
            E y=reduce(&p,&q,&D,x,r,neg(t),true);
            if(y) return y;
        }
    }
    if(m%d || m/d>4) return 0;
    /* When gcd(A,D)=1, W=2D-A D' divides both the numerator and
       D q' - n D' q. Its two leading coefficients determine h. */
    QPoly u,v,g;
    if(!qp_deriv(&u,&q) || !qp_deriv(&v,&D) || !qp_mul(&u,&u,&D) ||
       !qp_mul(&v,&v,&q) || !qp_addmul(&u,&v,0,integer(-m/d)) ||
       !qp_gcd(&g,&p,&u)) return 0;
    if(g.d!=d) {
        /* Equal weights can give the full numerator as the gcd.
           Its cofactor in the denominator derivative is then A. */
        if(!qp_div(&v,&u,&g) || v.d!=1) return 0;
        E h=divide(v.c[0],v.c[1]);
        return op(h)==NUM?reduce(&p,&q,&D,x,r,h,false):0;
    }
    E h=divide(sub(cas_scale(3-d,divide(D.c[d-1],D.c[d])),
                   cas_scale(2-d,divide(g.c[d-1],g.c[d]))),integer(d));
    return op(h)==NUM?reduce(&p,&q,&D,x,r,h,false):0;
}

/* Integrate G'/G^j without expanding a common radical denominator.
   For A=u^r, A' = r u' / u^(1-r), with the real odd-root convention.
   Requiring distinct affine zeros rules out G identically zero. */
typedef struct { E comp,rate,b,k; bool even; } Term;
static bool term(E a,E x,Term *p) {
    E e;
    if(op(a)==SQRT) e=rat(1,2);
    else if(op(a)==POW) e=right(a);
    else return false;
    E u=left(a);
    if(cas_exact_num(e)<=0 || num(e)>=den(e) || polynomial_order(u,x)!=1) return false;
    QPoly c;
    if(!poly(u,x,&c) || c.d!=1) return false;
    p->b=c.c[0];p->k=c.c[1];p->even=!(den(e)%2);
    p->comp=den(e)==2?root(u):power(u,sub(O,e));
    p->rate=mul(p->k,e);
    return cas_exact_num(p->rate)!=0;
}
static E coefficient(E a,E v) {
    if(a==v) return O;
    if(op(a)==NEG && left(a)==v) return integer(-1);
    if(op(a)==MUL && op(left(a))==NUM && right(a)==v) return left(a);
    return 0;
}
static E chain(E n,E b,E x,bool *empty) {
    E g=right(b),d=left(b);
    int j=1;
    if(op(g)==POW) {
        E e=right(g);
        if(cas_exact_den(e)!=1 || num(e)<1 || num(e)>48) return 0;
        j=num(e);
        g=left(g);
    }
    if((op(g)!=ADD && op(g)!=SUB) || op(d)!=MUL || (op(n)!=ADD && op(n)!=SUB)) return 0;
    Term a,v;
    if(!term(left(g),x,&a) || !term(right(g),x,&v)) return 0;
    if(!((left(d)==a.comp && right(d)==v.comp) ||
         (left(d)==v.comp && right(d)==a.comp))) return 0;
    E first=divide(neg(a.b),a.k),second=divide(neg(v.b),v.k);
    E span=sub(second,first);
    if(!cas_exact_num(span)) return 0;
    if(a.even && v.even && (num(a.k)>0)!=(num(v.k)>0) &&
       ((num(span)>0)!=(num(a.k)>0))) { *empty=true;return 0; }
    for(int i=0;i<2;i++) {
        E c=coefficient(i?right(n):left(n),v.comp),e=coefficient(i?left(n):right(n),a.comp);
        if(!c || !e) continue;
        if(op(n)==SUB) { if(i) c=neg(c); else e=neg(e); }
        if(op(g)==SUB) e=neg(e);
        E scale=divide(c,a.rate);
        if(op(scale)!=NUM || scale!=divide(e,v.rate)) return 0;
        if(j==1) return mul(scale,cas_log_abs(g));
        return divide(divide(scale,integer(1-j)),cas_pow_int(g,j-1));
    }
    return 0;
}

/* Between the zero and the pole of a real linear fraction set
   y=(x-pole)/(zero-pole). Then |u/v| is a positive constant times
   |y-1|/|y|. Integrate y/(m y+c) and match at both ends, including
   the removable hole at the original pole. */
static E join(E y,E m,E c) {
    if(zero(m)) return divide(sq(y),cas_scale(2,c));
    E t=cas_add_mul(O,divide(m,c),y);
    return divide(sub(y,mul(divide(c,m),cas_log_abs(t))),m);
}
static E modulus(E n,E d,E x) {
    if(op(d)!=ADD) return 0;
    E a=left(d),r=right(d),b=O;
    if(op(a)!=NUM) { a=right(d);r=left(d); }
    if(op(r)==MUL) { b=left(r);r=right(r); }
    if(cas_exact_num(a)<=0 || cas_exact_num(b)<=0 || op(r)!=ABS) return 0;
    QFrac f;
    if(op(left(r))!=DIV || polynomial_order(left(left(r)),x)!=1 ||
       polynomial_order(right(left(r)),x)!=1 || !qf_read(left(r),x,&f) ||
       f.p.d!=1 || f.q.d!=1) return 0;
    E p=divide(neg(f.q.c[0]),f.q.c[1]),z=divide(neg(f.p.c[0]),f.p.c[1]);
    E span=sub(z,p),c=mul(b,unary(ABS,divide(f.p.c[1],f.q.c[1])));
    E m=add(a,c),l=sub(a,c);
    if(!cas_exact_num(span) || cas_exact_num(c)<=0 || op(m)!=NUM || op(l)!=NUM) return 0;
    E y=divide(sub(x,p),span);
    E out=join(y,m,neg(c)),in=join(y,l,c);
    E delta=sub(join(O,l,c),join(O,m,neg(c)));
    E v=piece(node(LT,y,Z),out,piece(node(LT,y,O),in,add(out,delta)));
    return mul(mul(n,span),v);
}
static bool apart(E f,E *a,E *r) {
    if(op(f)!=MUL) return false;
    E v=left(f),u=right(f);
    if(op(v)!=SQRT) {u=left(f);v=right(f);}
    if(op(v)!=SQRT) return false;
    *a=u;*r=v;
    return true;
}
static E region(E p,E v) { return piece(node(GT,p,Z),v,node(NO_REAL,0,0)); }
/* |u|+s*u is nonzero precisely on s*u>0. For affine u,v substitute
   t=sqrt(v), reducing the residual to dt/(t^2-v(root(u))). */
static E signed_factor(E n,E d,E x,bool *proved,bool *empty) {
    E r=0;
    if(op(d)==MUL && !apart(d,&d,&r)) return 0;
    if(op(d)!=ADD && op(d)!=SUB) return 0;
    E a=left(d),b=right(d);
    if(!r && op(a)==MUL && op(b)==MUL) {
        E t;
        if(!apart(a,&a,&r) || !apart(b,&b,&t) || t!=r) return 0;
    }
    int sign=op(d)==ADD?1:-1;
    if(op(b)==ABS && left(b)==a) {
        E u=a;a=b;b=u;
        if(sign<0) n=neg(n);
    }
    if(op(a)!=ABS || left(a)!=b) return 0;
    QPoly p,q;
    if(!r && op(b)==LOG) {
        E u=left(b);
        if(polynomial_order(u,x)!=1 || !poly(u,x,&p) || p.d!=1) return 0;
        E v=mul(divide(n,cas_scale(2*sign,p.c[1])),unary(EINT,b));
        *proved=true;  /* only the ordinary integral admits Ei */
        return sign>0?region(sub(u,O),v):region(u,region(sub(O,u),v));
    }
    if(!r || polynomial_order(b,x)!=1 || polynomial_order(left(r),x)!=1 ||
       !poly(b,x,&p) || !poly(left(r),x,&q) || p.d!=1 || q.d!=1) return 0;
    E z=divide(neg(p.c[0]),p.c[1]),c=cas_add_mul(q.c[0],q.c[1],z);
    if(op(c)!=NUM) return 0;
    bool same_ray=(num(q.c[1])>0)==((num(p.c[1])>0)==(sign>0));
    if(!same_ray && num(c)<=0) { *empty=true; return 0; }
    E target;
    if(zero(c)) target=neg(divide(O,r));
    else if(num(c)>0) {
        E s=root(c);
        target=divide(cas_log_abs(divide(sub(r,s),add(r,s))),cas_scale(2,s));
    } else {
        E s=root(neg(c));
        target=divide(unary(ATAN,divide(r,s)),s);
    }
    E v=mul(divide(n,cas_scale(sign,p.c[1])),target);
    if(!same_ray || num(c)<0) v=region(left(r),v);
    return region(cas_scale(sign,b),v);
}

E risch_alg623(E f,E x,bool *proved,bool *empty) {
    if(op(f)!=DIV || scratch_available()<4096) return 0;
    E a=left(f),b=right(f);
    if(op(b)==SQRT) return conic(a,left(b),x,empty);
    if(op(a)==NUM && contains_kind(b,ABS)) {
        E v=modulus(a,b,x);
        if(!v) v=signed_factor(a,b,x,proved,empty);
        if(v) return v;
    }
    if(op(b)!=MUL) return 0;
    E r=right(b),d=left(b);
    if(op(r)!=SQRT) { r=left(b);d=right(b); }
    return op(r)==SQRT?pull(a,d,r,x):chain(a,b,x,empty);
}

