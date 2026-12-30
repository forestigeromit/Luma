/* Hyperexponential powers. Only use exact constants and prove that
   each proposed obstruction has a nonempty open real domain. */
#include "qfield.h"

#define O integer(1)
#define Z integer(0)

/* Degree of a pure nested root. If a valuation of the radicand is
   coprime to the reduced denominator n, taking norms forces every
   extension containing the result to have degree divisible by n. */
static int root_degree(E f) {
    E e=O;
    while(op(f)==SQRT || op(f)==POW) {
        E t=op(f)==SQRT?rat(1,2):right(f);
        if(!cas_exact_num(t) || op(e=mul(e,t))!=NUM || den(e)>1024) return 0;
        f=left(f);
    }
    if(cas_exact_num(f)<=0 || den(e)<2) return 0;
    for(int i=2;i<=31;i++) {
        int k=0,n=den(e);
        /* Test only primes: a local valuation is required. */
        bool prime=true;
        for(int j=2;j*j<=i;j++) if(i%j==0) {prime=false;break;}
        if(!prime) continue;
        for(int a=num(f); a%i==0; a/=i) k++;
        for(int a=den(f); a%i==0; a/=i) k--;
        if(k<0) k=-k;
        while(k) { int r=n%k;n=k;k=r; }
        if(n==1) return den(e);
    }
    return 0;
}
/* Affine rational maps and reciprocation preserve the field. -1
   means transcendental, 0 unknown. No independence of pi and e. */
static int degree(E c) {
    tick();
    int k=op(c);
    E a=left(c),b=right(c);
    if(k==NUM) return 1;
    if(k==PI || k==EULER || (k==LOG && cas_exact_num(a)>0 && !isint(a,1))) return -1;
    if(k==NEG) return degree(a);
    if(k==SQRT || k==POW) return root_degree(c);
    if(k<ADD || k>DIV) return 0;
    if(cas_exact_num(a)) return degree(b);
    if(cas_exact_num(b)) return degree(a);
    return 0;
}
static bool irrational(E e) {
    int d=degree(e);
    return d && d!=1;
}
/* Substitute t=log x. The frequencies a-k-1 and b-k-1 must be
   Q-independent for x^k/(x^a +/- x^b). A nonzero rational difference
   and one irrational frequency also imply independence. With U,V
   the resulting separate exponentials, the residue on U +/- V = 0
   is 1/((a-b)U), not a constant. */
static bool independent(E f,E x) {
    E g=right(f),h=left(f),a=left(g),b=right(g);
    if(op(f)!=DIV || (op(g)!=ADD && op(g)!=SUB) || op(a)!=POW || op(b)!=POW ||
       left(a)!=x || left(b)!=x) return false;
    E shift=O;
    if(h==x) shift=integer(2);
    else if(op(h)==POW && left(h)==x && op(right(h))==NUM) shift=add(O,right(h));
    else if(!cas_exact_num(h)) return false;
    if(op(shift)!=NUM) return false;
    a=right(a); b=right(b);
    int m=degree(a),n=degree(b);
    if(!m || !n || (m==1 && op(a)!=NUM) || (n==1 && op(b)!=NUM) ||
       a==shift || b==shift) return false;
    if(m!=n) return true;
    if(m==1) return false;
    E delta=risch_const68(node(SUB,a,b));
    return delta && cas_exact_num(delta);
}

typedef struct { E x,r,h; int budget; } Power;
static bool separate(Power *p,E f,bool inv) {
    if(--p->budget<0) return false;
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==MUL || k==DIV)
        return separate(p,a,inv) && separate(p,b,inv!=(k==DIV));
    if(k==NEG) { p->r=neg(p->r);return separate(p,a,inv); }
    if(k==POW && depends(a,p->x) && irrational(b)) {
        if(p->h) return false;
        p->h=inv?power(a,neg(b)):f;
    } else p->r=binary(inv?DIV:MUL,p->r,f);
    return true;
}
/* Integral of R(x) (ax+b)^s with s irrational. A simple pole of R
   away from -b/a forces a nonconstant logarithmic residue, or,
   equivalently, an unsolvable rational Risch equation. For Laurent
   polynomials in ax+b all Euler pivots are nonzero and explicit. */
static E affine(E f,E x,bool *proved) {
    Power p={x,O,0,40};
    if(!separate(&p,f,false) || !p.h) return 0;
    E u=left(p.h),s=right(p.h);
    if(polynomial_order(u,x)!=1) return 0;
    int d;
    E *v=cas_dense_poly(u,x,&d);
    if(d!=1 || !cas_exact_num(v[1]) || !degree(v[0])) return 0;
    E r=p.r;
    int k=0;
    if(op(r)==DIV) {
        E q=right(r);
        if(q==u) k=1;
        else if(op(q)==POW && left(q)==u && cas_exact_den(right(q))==1 &&
                num(right(q))>0 && num(right(q))<=1024) k=num(right(q));
        if(k) r=left(r);
    }
    QFrac t;
    if(!qf_read(r,x,&t) || qp_zero(&t.p)) return 0;
    if(t.q.d) {
        QPoly derivative,g,rad,rep;
        /* rad(Q) / gcd(rad(Q), gcd(Q,Q')) is the product of
           precisely the simple factors. The affine base can
           intersect at most one of their distinct zeros. */
        if(!qp_deriv(&derivative,&t.q) || !qp_gcd(&g,&t.q,&derivative) ||
           !qp_div(&rad,&t.q,&g) || !qp_gcd(&rep,&rad,&g)) return 0;
        if(rad.d>rep.d+1) *proved=true;
        else if(rad.d==rep.d+1 && qp_div(&g,&rad,&rep)) {
            E off=sub(mul(g.c[0],v[1]),mul(g.c[1],v[0]));
            if(cas_exact_num(off) || irrational(v[0])) *proved=true;
        }
        return 0;
    }
    if(t.p.d>10 || scratch_available()<5400) return 0;
    r=subst(qp_expr(&t.p,x),x,divide(sub(x,v[0]),v[1]));
    int n;
    E *c=cas_dense_poly(r,x,&n);
    E y=Z,m=add(s,integer(1-k));
    for(int i=0;i<=n;i++) if(!isint(c[i],0))
        y=cas_add_mul(y,divide(c[i],add(m,integer(i))),cas_pow_int(u,i));
    y=divide(mul(y,power(u,m)),v[1]);
    return contains_kind(y,REAL) || contains_kind(y,WIDE)?0:y;
}

enum { ROOTS=4 };
typedef struct { E x,h,r,p,b,w,root[ROOTS],ex[ROOTS];int n,budget; } Moving;
static bool split(Moving *z,E f,bool inv) {
    if(--z->budget<0) return false;
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==NEG) { z->r=neg(z->r);return split(z,a,inv); }
    if(k==MUL || k==DIV) return split(z,a,inv) && split(z,b,inv!=(k==DIV));
    if((k==POW || k==SQRT) && depends(a,z->x)) {
        if(k==SQRT) b=rat(1,2);
        if(depends(b,z->x)) {
            if(z->p) return false;
            z->p=a;z->b=inv?neg(b):b;
        } else if(cas_exact_den(b)>1) {
            if(z->n==ROOTS) return false;
            z->root[z->n]=a;z->ex[z->n++]=inv?neg(b):b;
        } else goto ordinary;
        z->h=binary(inv?DIV:MUL,z->h,f);
        return true;
    }
ordinary:
    z->r=binary(inv?DIV:MUL,z->r,f);
    return true;
}
static bool positive_arc(Moving *z) {
    QPoly p[1+ROOTS];
    const QPoly *v[1+ROOTS];
    int n=0;
    for(int i=-1;i<z->n;i++) {
        QFrac a;
        E r=i<0?z->p:z->root[i];
        if(!qf_read(r,z->x,&a) || qp_zero(&a.p) || (!a.p.d && !a.q.d)) return false;
        if(i>=0 && (den(z->ex[i])&1)) continue;
        if(!qp_mul(p+n,&a.p,&a.q)) return false;
        v[n]=p+n;
        n++;
    }
    return qp_common_interval(v,n)==1;
}

/* L=log(P) is primitive over C(x) and admits no invariant finite
   L-divisor, since P'/P has a nonzero residue. For T=A P^B where
   A is a product of rational powers of rational functions and B
   is nonconstant rational, T'/T=B' L+lambda. No multiple of this
   has the form Dlog(R) in C(x,L) (degree at infinity in L).
   Thus the required exact part is Y T, with Y rational in x,L.
   For polynomial input T F(L) any finite L-pole of Y would create
   a higher pole in Y'. Y is polynomial and all coefficients are
   forced in descending order by B'. The last equation is a test. */
static E moving(E f,E x,bool *proved) {
    Moving a={.x=x,.r=O,.h=O,.budget=64};
    if(!split(&a,f,false) || !a.p || !positive_arc(&a)) return 0;
    QFrac speed,r;
    if(!qf_read(a.b,x,&speed) || (!speed.p.d && !speed.q.d)) return 0;
    E l=unary(LOG,a.p);
    int d=polynomial_order(a.r,l);
    if(d<0 || d>6) return 0;
    if(!d) {
        if(qf_read(a.r,x,&r) && !qp_zero(&r.p)) *proved=true;
        return 0;
    }
    E *c=cas_dense_poly(a.r,l,&d);
    QFrac *b=scratch_try((d+1)*sizeof *b);
    if(!b || scratch_available()<4300) return 0;
    for(int i=0;i<=d;i++) if(!qf_read(c[i],x,b+i)) return 0;
    QFrac logd,lambda;
    E u=divide(diff(a.p,x),a.p);
    E rate=mul(u,a.b);
    for(int i=0;i<a.n;i++) {
        E p=a.root[i];
        rate=cas_add_mul(rate,a.ex[i],divide(diff(p,x),p));
    }
    if(!qf_read(u,x,&logd) || !qf_read(rate,x,&lambda) ||
       !qf_deriv(&speed,&speed) || qp_zero(&speed.p)) return 0;
    E y=Z;
    for(int i=d;i>0;i--) {
        QFrac t;
        if(!qf_op(&r,DIV,b+i,&speed) || !qf_deriv(&t,&r) ||
           !qf_op(b+i-1,SUB,b+i-1,&t) ||
           !qf_op(&t,MUL,&lambda,&r) || !qf_op(b+i-1,SUB,b+i-1,&t)) return 0;
        if(i>1 && (!qf_op(&t,MUL,&logd,&r) || !qp_scale(&t.p,integer(i-1)) ||
                   !qf_op(b+i-2,SUB,b+i-2,&t))) return 0;
        y=cas_add_mul(qf_expr(&r,x),y,l);
    }
    if(!qp_zero(&b->p)) { *proved=true;return 0; }
    return mul(a.h,y);
}

/* Set t=log x, U=atan(a t+b), V=log(c t+d), lambda=1+k.
   In the primitive tower C(t,U,V), DU and DV have disjoint simple
   poles. There is no nonconstant invariant polynomial in U,V:
   normalize its highest coefficient and differentiate. The next
   degree would integrate a nonzero linear combination of DU,DV
   in C(t), impossible by residues. The same leading comparison
   rules out a rational logarithmic derivative equal to any nonzero
   multiple of lambda. Thus for x^k R(t) U^m V^n, with R polynomial,
   a primitive must have the form x^lambda Y(t,U,V), Y polynomial
   in U,V with rational coefficients in t. At each descending step
   Y_ij' + lambda Y_ij has at most simple poles. Any such pole is an
   obstruction. Otherwise the polynomial coefficients are forced. */
typedef struct { E x,t,r,k,u,v; int m,n,steps; } Logs;
static bool logs(Logs *s,E f,bool inv) {
    if(--s->steps<0) return false;
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==NEG) { s->r=neg(s->r);return logs(s,a,inv); }
    if(k==MUL || k==DIV) return logs(s,a,inv) && logs(s,b,inv!=(k==DIV));
    if(f==s->x || (k==POW && a==s->x && op(b)==NUM)) {
        E d=f==s->x?O:b;
        s->k=binary(inv?SUB:ADD,s->k,d);
        return op(s->k)==NUM;
    }
    E g=f;
    int p=1;
    if(k==POW && cas_exact_den(b)==1 && num(b)>0 && num(b)<=6) {
        p=num(b);
        g=a;
    }
    if(!inv && op(g)==ATAN && (!s->u || s->u==g)) {
        s->u=g;s->m+=p;return s->m<=6;
    }
    if(!inv && op(g)==LOG && g!=s->t && (!s->v || s->v==g)) {
        s->v=g;s->n+=p;return s->n<=6;
    }
    s->r=binary(inv?DIV:MUL,s->r,f);
    return true;
}
static E lograte(E g,E t,QPoly *d) {
    QFrac a;
    if(!qf_read(left(g),t,&a) || a.q.d || a.p.d!=1) return 0;
    if(op(g)==ATAN) {
        if(!qp_mul(d,&a.p,&a.p) || op(d->c[0]=add(d->c[0],O))!=NUM) return 0;
    } else *d=a.p;
    return a.p.c[1];
}
static bool next_log(QPoly *r,const QPoly *y,QPoly *denom,E factor,bool *proved) {
    QPoly q,b=*y;
    if(!qp_divrem(&b,denom,&q)) return false;
    if(!qp_zero(&b)) { *proved=true;return false; }
    return qp_addmul(r,&q,0,factor);
}
static E mixed_log(E f,E x,bool *proved) {
    if(cas_degrees() || !contains_kind(f,LOG)) return 0;
    Logs s={.x=x,.t=unary(LOG,x),.r=O,.k=O,.steps=44};
    if(!logs(&s,f,false) || !cas_exact_num(s.k) || !(s.m+s.n)) return 0;
    QFrac r;
    if(!qf_read(s.r,s.t,&r) || r.q.d || qp_zero(&r.p) || r.p.d>16) return 0;
    QPoly a,b;
    E u=s.u?lograte(s.u,s.t,&a):0,v=s.v?lograte(s.v,s.t,&b):0;
    if((s.m && !u) || (s.n && !v)) return 0;
    QPoly *row=scratch_try((s.n+1)*sizeof *row);
    if(!row || scratch_available()<3800) return 0;
    E ans=Z;
    for(int i=s.m;i>=0;i--) {
        E w=Z;
        for(int j=s.n;j>=0;j--) {
            tick();
            QPoly p;
            if(i==s.m && j==s.n) p=r.p;
            else qp_set(&p,Z);
            if(i<s.m && !next_log(&p,row+j,&a,cas_scale(-i-1,u),proved)) return 0;
            if(j<s.n && !next_log(&p,row+j+1,&b,cas_scale(-j-1,v),proved)) return 0;
            for(int h=p.d;h>=0;h--) {
                E c=divide(p.c[h],s.k);
                if(op(c)!=NUM) return 0;
                p.c[h]=c;
                if(h) {
                    E d=cas_scale(h,c);
                    if(op(d)!=NUM || op(p.c[h-1]=sub(p.c[h-1],d))!=NUM) return 0;
                }
            }
            row[j]=p;
            E q=qp_expr(&p,s.t);
            w=j==s.n?q:cas_add_mul(q,w,s.v);
        }
        ans=i==s.m?w:cas_add_mul(w,ans,s.u);
    }
    return mul(power(x,s.k),ans);
}

E risch_pow627(E f,E x,bool *proved) {
    int k=op(f);
    if(op(x)!=VAR || scratch_available()<8700 || (k!=MUL && k!=DIV && k!=POW)) return 0;
    if(contains_kind(f,LOG)) {
        CasCheckpoint prev=cas_checkpoint();
        E z=mixed_log(f,x,proved);
        if(z || *proved) return z;
        cas_rewind(prev.mem,prev.pool);
    }
    if(!contains_kind(f,POW)) return 0;
    if(independent(f,x)) { *proved=true;return 0; }
    CasCheckpoint save=cas_checkpoint();
    E y=affine(f,x,proved);
    if(y || *proved) return y;
    cas_rewind(save.mem,save.pool);
    return moving(f,x,proved);
}

