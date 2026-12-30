/* Monomial differentials over y^n=P(x). All tests are over Q, with
   the character decomposition and the residue argument over C. */
#include "qfield.h"

extern int rational_factor(const E *c,int degree,E *out);
static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool zero(E a) { return isint(a,0); }
static bool exact(E a) { return op(a)==NUM; }

/* Extract f=C*P^r, including sums whose exponents differ by integers. */
static E extract(E f,E x,E *rad,E *r) {
    tick();
    *r=z();
    if(f==x || exact(f) || op(f)==WIDE) return f;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==SQRT || k==ABS || (k==POW && exact(b) && den(b)>1)) {
        if(k==ABS) a=power(a,integer(2));
        if(*rad && *rad!=a) return 0;
        *rad=a;
        *r=k==POW?b:rat(1,2);
        return one();
    }
    if(k<ADD || k>NEG) return 0;
    E i,j,u=extract(a,x,rad,&i);
    if(!u) return 0;
    if(k==NEG) { *r=i; return neg(u); }
    if(k==POW) {
        if(!exact(b) || den(b)!=1 || (zero(u) && num(b)<0)) return 0;
        *r=mul(i,b);
        return exact(*r)?power(u,b):0;
    }
    E v=extract(b,x,rad,&j);
    if(!v || (k==DIV && zero(v))) return 0;
    if(k==ADD || k==SUB) {
        E shift=sub(i,j);
        if(!exact(shift) || den(shift)!=1) return 0;
        if(num(shift)>0) u=mul(u,power(*rad,shift));
        if(num(shift)<0) v=mul(v,power(*rad,neg(shift)));
        *r=num(shift)<0?i:j;
    } else *r=k==MUL?add(i,j):sub(i,j);
    return exact(*r)?binary(k,u,v):0;
}

static bool accumulate(E *v,E a,E b) {
    if(zero(a) || zero(b)) return true;
    if(!exact(a) || !exact(b)) return false;
    E t=mul(a,b);
    if(!exact(t)) return false;
    *v=*v?add(*v,t):t;
    return exact(*v);
}

/* Let Y=product F_i^a_i, 0<a_i<1, with coprime square-free F_i.
   Write P=product F_i, T=P Y'/Y. For (N/D) Y dx/P seek
       N D = P (D A' - D' A) + T D A + D^2 Q,   deg A < deg D.
   At a root of P a pole of D of order l needs at most order l
   in A/D, and at any other root order l-1 suffices. Matching modulo
   D^2 removes all finite principal parts. A simple residue that cannot
   be removed leads to an inconclusive return, never an obstruction. */
static bool finite_part(const QFrac *f,const QPoly *p,const QPoly *t,
                        QPoly *A,QPoly *q) {
    const QPoly *u=&f->p,*v=&f->q;
    int n=v->d;
    if(!n) {
        qp_set(A,z());
        *q=*u;
        return qp_scale(q,divide(one(),v->c[0]));
    }
    int d=p->d,rows=2*n+d-1;
    if(rows<=u->d+n) rows=u->d+n+1;
    /* Match the quotient Q as well. Reducing each column modulo D^2
       separately can inflate small integral coefficients enormously. */
    int cols=rows-n,step=cols+1;
    if((size_t)rows*step*2*sizeof(E)>scratch_available()) return false;
    E *data=scratch_try(((size_t)rows*step+2*(d+n+1)+2*n+1)*sizeof(E));
    if(!data) return false;
    E *prod=data+rows*step,*der=prod+d+n+1,*sq=der+d+n+1;
    for(int i=0;i<=n;i++) if(!zero(v->c[i])) {
        for(int j=0;j<=n;j++)
            if(!accumulate(sq+i+j,v->c[i],v->c[j])) return false;
        for(int j=0;j<=u->d;j++)
            if(!accumulate(data+(i+j)*step+cols,v->c[i],u->c[j])) return false;
        for(int j=0;j<=d;j++) {
            E c=mul(v->c[i],p->c[j]);
            E h=sub(qp_at(t,j-1),mul(p->c[j],integer(i)));
            if(!accumulate(prod+i+j,c,one()) || !accumulate(der+i+j,v->c[i],h))
                return false;
        }
    }
    for(int j=0;j<n;j++) {
        for(int i=j?0:1;i<=d+n;i++) {
            E *slot=data+(i+j-1)*step+j;
            *slot=der[i];
            if(prod[i] && !accumulate(slot,integer(j),prod[i])) return false;
        }
    }
    for(int j=n;j<cols;j++) for(int i=0;i<=2*n;i++)
        data[(i+j-n)*step+j]=sq[i];
    E y[2*ROOT_DEG+1];
    if(exact_solve(data,rows,cols,y)!=1) return false;
    for(int i=0;i<rows;i++) {
        int saved=mark();
        E *row=data+i*step,t=z();
        for(int j=0;j<cols;j++) if(row[j] && !accumulate(&t,row[j],y[j]))
            return false;
        if(t!=(row[cols]?row[cols]:z())) return false;
        rewind_pool(saved);
    }
    A->d=n-1;
    memcpy(A->c,y,n*sizeof(E));
    while(A->d && zero(A->c[A->d])) A->d--;
    qp_set(q,z());
    if(cols>n) {
        q->d=cols-n-1;
        memcpy(q->c,y+n,(cols-n)*sizeof(E));
    }
    while(q->d && zero(q->c[q->d])) q->d--;
    return true;
}

/* Descending reduction Q=P H'+T H + B, deg B<=d-2.
   T_(d-1)/P_d=sum a_i deg F_i > 0. */
static bool polynomial_part(QPoly *q,const QPoly *p,const QPoly *t,QPoly *h) {
    int d=p->d;
    qp_set(h,z());
    if(q->d<d-1 || qp_zero(q)) return true;
    h->d=q->d-d+1;
    for(int j=h->d;j>=0;j--) {
        E lead=add(cas_scale(j,p->c[d]),t->c[d-1]);
        if(!exact(lead) || zero(lead)) return false;
        E c=h->c[j]=divide(q->c[j+d-1],lead);
        if(!exact(c)) return false;
        for(int i=j?0:1;i<=d;i++) {
            E v=add(cas_scale(j,p->c[i]),qp_at(t,i-1));
            if(!accumulate(q->c+i+j-1,neg(c),v)) return false;
        }
        if(!zero(q->c[j+d-1])) return false;
    }
    while(q->d && zero(q->c[q->d])) q->d--;
    return true;
}

static bool real_branch(const QPoly *p) {
    if(p->d%2 || num(p->c[p->d])>0) return true;
    for(int i=-2;i<=2;i++) {
        E y=z(),t=integer(i);
        for(int j=p->d;j>=0;j--) y=add(mul(y,t),p->c[j]);
        if(exact(y) && num(y)>0) return true;
    }
    return false;
}

extern bool risch_cartier_kummer(const QPoly *,const QPoly *,const QPoly *,
                                 const QPoly *,int);

/* Keep one copy of every pole away from P in S. With D=S*D0
   finite_part on (N/D0, P*S, T*S) matches exactly
       N/D0 = P*S*(A/D0)' + T*S*A/D0 + Q .
   After subtracting d(Y*A/D0) divide Q by S, then remove the
   polynomial exact part. Keep both contributions for reconstruction. */
static __attribute__((noinline)) E residual(const QFrac *r,const QPoly *p,
                     const QPoly *t,int m,E rad,E a,E x,bool *proved,const QChart *chart) {
    QPoly s,b,u,h,q,A;
    QFrac v=*r;
    /* A square-free certificate avoids overflowing the integer
       coefficients of S' when S itself is still representable. */
    if(squarefree_mod(v.q.c,v.q.d)) s=v.q;
    else {
        int saved=mark();
        if(!chart) {
            E y=risch_repeated_fibre(p,r,rad,a,x,m,chart,proved);
            if(y || *proved) return y;
        }
        rewind_pool(saved);
        if(!qp_deriv(&b,&v.q) || !qp_gcd(&u,&v.q,&b) || !qp_div(&s,&v.q,&u)) return 0;
    }
    if(!qp_gcd(&u,&s,p) || !qp_div(&s,&s,&u) || !s.d || !qp_div(&v.q,&v.q,&s)) return 0;
    if(v.q.d && (!qp_mul(&b,p,&s) || !qp_mul(&u,t,&s))) return 0;
    int mem=scratch_mark();
    bool ok=finite_part(&v,&b,&u,&A,&q);
    scratch_release(mem);
    if(!ok) return 0;
    /* A repeated pole may be entirely exact. Delete the now
       removable factors before interpolating logarithmic residues. */
    if(v.q.d) {
        QFrac reduced={q,s};
        if(!qf_reduce(&reduced)) return 0;
        q=reduced.p; s=reduced.q;
    }
    if(q.d<s.d+p->d-1) {
        b=q;
        qp_set(&h,z());
    } else if(!qp_divrem(&q,&s,&b) || !polynomial_part(&b,p,t,&h) ||
              !qp_mul(&b,&b,&s) || !qp_addmul(&b,&q,0,one())) return 0;
    /* A pole above infinity of order >1 cannot be produced by logs.
       The degree reduction also puts it strictly below every possible
       polynomial exact part, as in reduce() below. */
    E order=divide(t->c[t->d],p->c[p->d]);
    if(!qp_zero(&b) && exact(order)) {
        order=add(order,integer(b.d+1-p->d-s.d));
        if(exact(order) && num(order)>0) { *proved=true; return 0; }
    }
    E tail=z();
    if(!qp_zero(&b)) {
        int saved=mark();
        tail=risch_fibre(p,&b,&s,t,rad,a,x,m,proved,chart);
        if(!tail && !*proved) {
            rewind_pool(saved);
            *proved=risch_cartier_kummer(&b,&s,p,t,m);
        }
    }
    if(!tail) return 0;
    if(!qp_mul(&v.p,&h,&v.q) || !qp_addmul(&v.p,&A,0,one())) return 0;
    if(qp_zero(&v.p)) return tail;
    if(!qf_reduce(&v)) return 0;
    return add(mul(qf_expr(&v,x),a?power(rad,a):rad),tail);
}

static __attribute__((noinline)) E reduce(QFrac *r,const QPoly *p,const QPoly *t,
                                         E rad,E a,E x,int m,bool *proved,const QChart *chart) {
    if(t->d!=p->d-1 || qp_zero(t)) return 0;
    QPoly A,q,h;
    int mem=scratch_mark(),saved=mark();
    /* A uniform multiple fibre is much cheaper to check before
       constructing the full finite-part Hermite system. */
    if(chart && r->q.d>1 && !squarefree_mod(r->q.c,r->q.d)) {
        E y=risch_repeated_fibre(p,r,rad,a,x,m,chart,proved);
        if(y || *proved) return y;
        rewind_pool(saved);
    }
    /* Distinct poles off P cannot come from an exact differential.
       Avoid a full elimination against D^2 in this common case. */
    if(r->q.d && squarefree_mod(r->q.c,r->q.d) &&
       qp_gcd(&h,p,&r->q) && !h.d && qp_gcd(&h,&r->p,&r->q) && !h.d) {
        rewind_pool(saved);
        return residual(r,p,t,m,rad,a,x,proved,chart);
    }
    rewind_pool(saved);
    bool solved=finite_part(r,p,t,&A,&q);
    scratch_release(mem);
    if(!solved) {
        rewind_pool(saved);
        if(r->q.d) return residual(r,p,t,m,rad,a,x,proved,chart);
        return 0;
    }
    if(!polynomial_part(&q,p,t,&h)) return 0;
    E tail=z();
    if(!qp_zero(&q)) {
        /* B Y dx/P is regular at all finite places (local order at
           F_i=0 is at least e*a_i-1, e the local ramification index).
           Trace an elementary primitive to C(x,Y) and project to the
           character of Y. The exact part H Y cannot have finite poles,
           so H is polynomial because each a_i<1. At infinity write
           L=sum a_i deg F_i. A nonzero d(H Y) has pole order >=1+e*L,
           strictly larger than 1+e*(L+deg B+1-d) of the reduced form.
           Logs have at most simple poles. Without poles their sum
           vanishes by grouping constants over Q and taking divisors.
           The sole inconclusive case here is a simple pole at infinity. */
        E lead=mul(integer(p->d-1-q.d),p->c[p->d]);
        *proved=exact(lead) && lead!=t->c[t->d];
        if(lead==t->c[t->d]) {
            QPoly unit;
            qp_set(&unit,one());
            tail=risch_fibre(p,&q,&unit,t,rad,a,x,m,proved,chart);
            if(!tail) {
                if(!*proved) *proved=risch_cartier_kummer(&q,&unit,p,t,m);
                return 0;
            }
        } else return 0;
    }
    if(!qp_mul(&r->p,&h,&r->q) || !qp_addmul(&r->p,&A,0,one())) return 0;
    if(qp_zero(&r->p)) return tail;
    QFrac shorter=*r;
    if(qf_reduce(&shorter)) *r=shorter;
    if(!a) return add(divide(mul(qp_expr(&r->p,x),rad),qp_expr(&r->q,x)),tail);
    while(r->p.d>=p->d && qp_div(&r->p,&r->p,p)) a=add(a,one());
    while(r->q.d>=p->d && qp_div(&r->q,&r->q,p)) a=sub(a,one());
    if(!exact(a)) return 0;
    E u=qp_expr(&r->p,x),v=qp_expr(&r->q,x);
    E part=num(a)<0?divide(u,mul(v,power(rad,neg(a)))):divide(mul(u,power(rad,a)),v);
    return add(part,tail);
}

/* The next Yun factor contains exactly the roots of multiplicity i. */
static bool next_factor(QPoly *w,QPoly *g,QPoly *t) {
    QPoly b;
    if(!qp_gcd(&b,w,g) || !qp_div(t,w,&b) || !qp_div(g,g,&b)) return false;
    *w=b;
    return true;
}

/* Square-free decomposition of P=H^2 S. Z records only the factors
   whose multiplicities in H are odd. Thus sign(H)=sign(Z) off H=0. */
static bool decompose(const QPoly *p,QPoly *g,QPoly *h,QPoly *s,QPoly *sign) {
    QPoly w,t;
    if(!qp_div(&w,p,g)) return false;
    qp_set(h,one()); qp_set(s,one()); qp_set(sign,one());
    for(int i=1;w.d;i++) {
        if(i>p->d || !next_factor(&w,g,&t)) return false;
        if(i%2 && !qp_mul(s,s,&t)) return false;
        for(int k=0;k<i/2;k++) if(!qp_mul(h,h,&t)) return false;
        if((i/2)%2 && !qp_mul(sign,sign,&t)) return false;
    }
    return qp_mul(&t,h,h) && qp_mul(&t,&t,s) &&
           qp_addmul(&t,p,0,integer(-1)) && qp_zero(&t);
}

static int sign_cuts(QPoly *s,E *cuts,bool polynomial) {
    int n=0;
    while(s->d) {
        bool positive=true;
        for(int i=0;i<=s->d;i++) if(num(s->c[i])<0 || (i%2 && !zero(s->c[i])))
            positive=false;
        if(positive) break;
        QPoly factor;
        factor.d=rational_factor(s->c,s->d,factor.c);
        if(!factor.d || !qp_div(s,s,&factor)) return -1;
        if(factor.d==2) {
            E disc=sub(mul(factor.c[1],factor.c[1]),
                       mul(integer(4),mul(factor.c[0],factor.c[2])));
            if(!exact(disc) || zero(disc)) return -1;
            if(num(disc)>0) {
                /* An isolated quadratic factor needs no approximate
                   ordering. Admit irrational cuts for a polynomial
                   primitive, whose substitution cannot have a pole. */
                if(!polynomial || n || s->d) return -1;
                E root=unary(SQRT,disc),b=neg(factor.c[1]);
                E a=mul(integer(2),factor.c[2]);
                if(!exact(a) || num(a)<=0) return -1;
                cuts[0]=divide(sub(b,root),a);
                cuts[1]=divide(add(b,root),a);
                return 2;
            }
            continue;
        }
        E c=divide(neg(factor.c[0]),factor.c[1]);
        if(!exact(c)) return -1;
        int j=n++;
        while(j && (int64_t)num(c)*den(cuts[j-1]) < (int64_t)num(cuts[j-1])*den(c)) {
            cuts[j]=cuts[j-1]; j--;
        }
        cuts[j]=c;
    }
    return n;
}

/* sqrt(H^2 S)=|H| sqrt(S). On crossing a simple sign cut reflect
   the primitive about its value there, not about zero. If an endpoint
   value is unavailable, leave the integral unresolved. */
static E join(E answer,E x,const E *cuts,int n,const QPoly *s) {
    E out=answer,offset=z();
    int sign=1;
    while(n) {
        E c=cuts[--n],value=z();
        for(int j=s->d;j>=0;j--) value=add(mul(value,c),s->c[j]);
        if(!exact(value)) return 0;
        if(num(value)>=0) {
            if(!isfinite(numeric(answer,x,numeric(c,0,0)))) return 0;
            E at=subst(answer,x,c);
            offset=cas_add_mul(offset,integer(2*sign),at);
        }
        sign=-sign;
        E branch=sign>0?add(offset,answer):sub(offset,answer);
        out=piece(node(LT,x,c),branch,out);
    }
    return out;
}
static __attribute__((noinline)) E repeated(const QPoly *p,QPoly *g,E coeff,
                                           E exponent,E x,bool *proved) {
    QPoly h,s,sign;
    if(!decompose(p,g,&h,&s,&sign) || !real_branch(&s)) return 0;
    E v=mul(coeff,power(qp_expr(&h,x),integer(num(exponent))));
    E cuts[ROOT_DEG];
    int n=0;
    if(sign.d) {
        QFrac *r=scratch_try(sizeof *r);
        if(!r || !qf_read(v,x,r)) return 0;
        n=sign_cuts(&sign,cuts,!s.d && !r->q.d);
        if(n<0) return 0;
        for(int i=0;i<n;i++) {
            E d=z();
            for(int j=r->q.d;j>=0;j--) d=add(mul(d,cuts[i]),r->q.c[j]);
            if(!exact(d) || zero(d)) return 0;
        }
    }
    E answer=0;
    if(!s.d) {
        E base=risch_base(v,x);
        if(base) answer=mul(power(s.c[0],exponent),base);
    } else {
        E t=mul(v,power(qp_expr(&s,x),exponent));
        answer=radical_int(t,x);
        if(!answer) answer=binomial_int(t,x,proved);
        if(!answer && !*proved) answer=algebraic_int(t,x,proved);
    }
    return answer?join(answer,x,cuts,n,&s):0;
}

/* Replace F^(m/n) by an integral power in N/D and (F^a/F) when
   a=frac(m/n) is positive. The returned zero rational means F does
   not ramify. A null handle is failure. */
static E normalize(QFrac *r,const QPoly *f,int64_t m,int n) {
    int k=m%n;
    if(k<0) k+=n;
    int64_t shift=(m-k)/n+(k!=0);
    QPoly *top=shift>0?&r->p:&r->q,*bottom=shift>0?&r->q:&r->p;
    if(shift<0) shift=-shift;
    /* Cancel before expanding. Otherwise normalizing a repeated pole
       can need a large gcd even when the primitive has tiny coefficients. */
    while(shift && bottom->d>=f->d && qp_div(bottom,bottom,f)) shift--;
    while(shift-- > 0) if(!qp_mul(top,top,f)) return 0;
    return rat(k,n);
}

/* Odd real roots distribute over all real factors, including negative
   ones. Decompose P=c product F_i^i and keep the nonintegral characters.
   Adding F^a changes (S,T) to (S F, T F + a S F'). The case S=1 is
   rational, and a single common exponent gives Y=S^a. */
static __attribute__((noinline)) E odd_factors(const QPoly *p,QPoly *g,QFrac *r,
                                               E e,E x,bool *proved) {
    QPoly w,s,t,f,q;
    E c=p->c[p->d],a=0,y=one(),chart=0;
    if(!qp_div(&w,p,g) || !qp_scale(&w,divide(one(),c))) return 0;
    qp_set(&s,one()); qp_set(&t,z());
    for(int i=1;w.d;i++) {
        if(i>p->d || !next_factor(&w,g,&f)) return 0;
        if(!f.d) continue;
        E u=normalize(r,&f,(int64_t)i*num(e),den(e));
        if(!u) return 0;
        if(zero(u)) continue;
        /* Two linear factors with complementary exponents admit the
           rationalizing map t^n=F_1/F_2. Record Y/S for that chart. */
        E v=qp_expr(&f,x);
        if(s.d==1 && f.d==1 && isint(add(u,a),1)) {
            E b=qp_expr(&s,x);
            chart=divide(power(divide(b,v),a),b);
        }
        if(!qp_deriv(&q,&f) || !qp_mul(&q,&q,&s) || !qp_mul(&t,&t,&f) ||
           !qp_addmul(&t,&q,0,u) || !qp_mul(&s,&s,&f)) return 0;
        y=mul(y,power(v,u));
        if(!a) a=u;
        else if(a!=u) a=z();
    }
    if(g->d) return 0;
    QFrac shorter=*r;
    if(qf_reduce(&shorter)) *r=shorter;
    else shorter=*r;
    int saved=mark();
    E answer;
    if(!s.d) answer=risch_base(qf_expr(r,x),x);
    else if(zero(a)) answer=reduce(r,&s,&t,y,0,x,den(e),proved,NULL);
    else answer=reduce(r,&s,&t,qp_expr(&s,x),a,x,den(e),proved,NULL);
    if(!answer && !*proved && s.d<=2) {
        rewind_pool(saved);
        if(s.d==1) chart=power(qp_expr(&s,x),sub(a,one()));
        if(chart) answer=puiseux_int(mul(qf_expr(&shorter,x),chart),x);
    }
    return answer?mul(power(c,e),answer):0;
}

/* At a simple pole H=x-a, test whether P=C*N^m+B*H^m with N affine,
   N(a)=1. The first two Taylor coefficients force C and N. Verify
   the whole polynomial before substituting t=N/P^(1/m). Then
       t^(s-1) dt/(C*t^m-1) = N^(s-1) dx/(H*P^(s/m)).
   This includes tangent lines with full contact at a finite fibre. */
static __attribute__((noinline)) E power_chart(const QFrac *r,const QPoly *p,
                                               E rad,E a,E x) {
    int m=den(a),s=m-num(a);
    if(m<3 || m>ROOT_DEG || p->d>m || r->q.d!=1 || r->p.d>s-1 ||
       !isint(r->q.c[1],1)) return 0;
    QPoly rest=*p,v,n;
    if(!qp_divrem(&rest,&r->q,&v) || qp_zero(&rest) ||
       !qp_divrem(&v,&r->q,NULL)) return 0;
    E c=rest.c[0],slope=divide(divide(v.c[0],c),integer(m));
    n=r->q;
    if(!qp_scale(&n,slope) || !exact(n.c[0]=add(n.c[0],one()))) return 0;
    qp_set(&v,one());
    E scale=0;
    for(int j=0;j<m;j++) {
        if(j==s-1) {
            QPoly u;
            if(!qp_div(&u,&r->p,&v) || u.d) return 0;
            scale=u.c[0];
        }
        if(!qp_mul(&v,&v,&n)) return 0;
    }
    rest=*p;
    if(!scale || !qp_addmul(&rest,&v,0,neg(c)) || rest.d!=m) return 0;
    while(rest.d) if(!qp_div(&rest,&rest,&r->q)) return 0;
    E t=var('~');
    E g=divide(cas_pow_int(t,s-1),sub(mul(c,cas_pow_int(t,m)),one()));
    E y=rational_int(g,t);
    if(!y) {
        extern E risch_rational_extra(E,E);
        y=risch_rational_extra(g,t);
    }
    E back=divide(qp_expr(&n,x),power(rad,rat(1,m)));
    return y?mul(scale,subst(y,t,back)):0;
}

/* Clearing a common V can push some coefficients above 32 bits.
   Cancel this factor before entering QFrac. Allow WIDE in the working
   dividend, and require a small exact quotient and zero remainder. */
static bool cancel_wide(E f,E x,const QPoly *v,QPoly *out) {
    int n=polynomial_order(f,x);
    if(n<v->d || n>ROOT_DEG) return false;
    E *w=cas_dense_poly(f,x,&n);
    if(n<v->d) return false;
    for(int i=0;i<=n;i++) if(!exact(w[i]) && op(w[i])!=WIDE) return false;
    out->d=n-v->d;
    for(int i=n;i>=v->d;i--) {
        E q=divide(w[i],v->c[v->d]);
        if(!exact(q)) return false;
        out->c[i-v->d]=q;
        for(int j=0;j<v->d;j++) {
            E t=mul(q,v->c[j]);
            if(!exact(t) && op(t)!=WIDE) return false;
            E z=w[i-v->d+j]=sub(w[i-v->d+j],t);
            if(!exact(z) && op(z)!=WIDE) return false;
        }
    }
    for(int i=0;i<v->d;i++) if(!isint(w[i],0)) return false;
    return true;
}

/* A quotient under a root must keep its real branch. Write
   y^m=P/V and the normalized integrand as R/(V y^k). Set
        W = V y^(m-k),    U = PV,
        T = U W'/W = ((m-k)P'V+k PV')/m .
   Then R W/U is the required differential. On a square-free U
   the same Hermite equations apply at zeros of P and at poles of
   P/V, with complementary weights. Do not split even roots. */
static __attribute__((noinline)) E quotient(const QFrac *base,E coeff,
                                           E rad,E e,E x,bool *proved) {
    const QPoly *p=&base->p,*v=&base->q;
    int m=den(e);
    if(m<3 || m>ROOT_DEG || !p->d) return 0;
    QPoly u,t,g;
    QFrac r;
    if(!qp_mul(&u,p,v) || (!(m%2) && !real_branch(&u) &&
       qp_common_interval((const QPoly *[]){&u},1)!=1)) return 0;
    if(!qf_read(coeff,x,&r) && !qf_sparse(coeff,x,&r) &&
       !(op(coeff)==DIV && cancel_wide(right(coeff),x,v,&r.q) && !qp_zero(&r.q) &&
         cancel_wide(left(coeff),x,v,&r.p)))
        return risch_wide_fibre(base,coeff,rad,e,x,squarefree_mod(u.c,u.d)?proved:NULL);
    E a=normalize(&r,p,num(e),m);
    if(!a || !normalize(&r,v,-(int64_t)num(e),m) || !qf_reduce(&r)) return 0;
    QChart chart={base,power(rad,rat(1,m)),m-num(a)};
    if(!squarefree_mod(u.c,u.d) &&
       (!qp_deriv(&g,&u) || !qp_gcd(&g,&g,&u) || g.d))
        return risch_fibre(&u,&r.p,&r.q,NULL,0,0,x,m,NULL,&chart);
    if(!qp_deriv(&t,p) || !qp_mul(&t,&t,v) || !qp_scale(&t,a) ||
       !qp_deriv(&g,v) || !qp_mul(&g,&g,p) ||
       !qp_addmul(&t,&g,0,sub(one(),a))) return 0;
    E w=mul(qp_expr(v,x),power(rad,a));
    return reduce(&r,&u,&t,w,0,x,m,proved,&chart);
}

static E integrate(E f,E x,bool *proved) {
    E rad=0,e;
    E coeff=extract(f,x,&rad,&e);
    if(!coeff || !rad || !exact(e) || den(e)==1) return 0;
    if(op(rad)==DIV && op(coeff)==DIV && num(e)<0) {
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        E y=risch_curve_poly(coeff,rad,e,x,proved);
        scratch_release(mem);
        if(y || *proved) return y;
        rewind_pool(saved);
    }
    QFrac curve,r;
    if(!qf_read(rad,x,&curve) || !curve.p.d) return 0;
    if(curve.q.d) return quotient(&curve,coeff,rad,e,x,proved);
    QPoly *p=&curve.p,d,g;
    qp_set(&g,one());
    if(!squarefree_mod(p->c,p->d)) {
        if(!qp_deriv(&d,p) || !qp_gcd(&g,p,&d)) return 0;
        if(g.d && den(e)==2) return repeated(p,&g,coeff,e,x,proved);
    }
    if(den(e)==2 || (!(den(e)%2) && !real_branch(p))) return 0;
    int saved=mark();
    if(!qf_read(coeff,x,&r)) {
        rewind_pool(saved);
        if(!qf_sparse(coeff,x,&r)) return risch_wide_fibre(&curve,coeff,rad,e,x,g.d?NULL:proved);
    }
    if(qp_zero(&r.p)) return z();
    /* Do not expand a large integral power in an obvious substitution. */
    if(!r.q.d && r.p.d==p->d-1 && qp_deriv(&d,p)) {
        E k=divide(r.p.c[r.p.d],d.c[d.d]),h=add(e,one());
        if(exact(k) && exact(h) && qp_scale(&d,k) &&
           !memcmp(d.c,r.p.c,(d.d+1)*sizeof(E))) {
            E scale=divide(k,mul(r.q.c[0],h));
            if(exact(scale)) return mul(scale,power(rad,h));
        }
    }
    if(g.d && den(e)%2) return odd_factors(p,&g,&r,e,x,proved);
    E a=normalize(&r,p,num(e),den(e));
    if(!a || !qp_deriv(&d,p) || !qp_scale(&d,a)) return 0;
    /* At a multiple zero of an even radicand the normalized
       fractional factors may change real branches. Work directly
       with the original positive root and accept identities only. */
    if(g.d) return risch_fibre(p,&r.p,&r.q,&d,rad,a,x,den(e),NULL,NULL);
    if(r.q.d==1) {
        CasCheckpoint check_base=cas_checkpoint();
        int base=check_base.pool,mem=check_base.mem;
        E y=power_chart(&r,p,rad,a,x);
        scratch_release(mem);
        if(y) return retain_expr(base,y);
        rewind_pool(base);
    }
    return reduce(&r,p,&d,rad,a,x,den(e),proved,NULL);
}

E kummer_int(E f,E x,bool *proved) {
    int saved=mark(),mem=scratch_mark();
    *proved=false;
    E answer=integrate(f,x,proved);
    scratch_release(mem);
    if(!answer) rewind_pool(saved);
    if(!answer && !*proved) {
        E rad=0,e;
        E coefficient=extract(f,x,&rad,&e);
        extern bool risch_curve621(E,E,E,E);
        if(coefficient && rad) {
            *proved=risch_curve621(coefficient,rad,e,x);
            /* Distinct logarithmic substitutions may share one root.
               Only keep a split when both primitives are found. A
               negative result on either summand alone proves nothing. */
            int k=op(coefficient);
            if(!*proved && (k==ADD || k==SUB) && exact(e) && den(e)>=3 &&
               den(e)<=ROOT_DEG && num(e)<0 && num(e)>-den(e)) {
                bool ignore=false;
                E w=power(rad,e);
                int keep=mark();
                E a=integrate(mul(left(coefficient),w),x,&ignore);
                scratch_release(mem);
                if(a) {
                    a=retain_expr(keep,a);
                    ignore=false;
                    E b=integrate(mul(right(coefficient),w),x,&ignore);
                    if(b) answer=binary(k,a,b);
                }
            }
        }
        scratch_release(mem);
        if(answer) return retain_expr(saved,answer);
        rewind_pool(saved);
    }
    return answer;
}

/* The caller has already combined repeated and shared factors and
   certified an open real branch. The same Hermite reduction applies
   to any nonconstant character, even without a single radicand. */
E cas_kummer_product(QFrac *r,const QPoly *p,const QPoly *t,E y,E x,int m,bool *proved) {
    return reduce(r,p,t,y,0,x,m,proved,NULL);
}
