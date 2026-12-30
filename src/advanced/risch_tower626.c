/* Risch reduction on an exponential hidden by an algebraic generator.
   t=x or t=log(x), Y=exp(A(t)), W^n=P(t)+cY, P,A in Q[t].
   C(t,W) is rational, DW=(A' W^n + H)/(n W^(n-1)), H=P'-A'P.
   Accept a polynomial in t,Y times W^m, m>-n, after changing dx to dt. */
#include "qfield.h"

#define Z integer(0)
#define O integer(1)
#define M integer(-1)
enum { TERMS=6 };
typedef struct { E t,y; int steps; } Chart;
typedef struct { QPoly p[TERMS]; int d; } Coeff;

static bool poly(E f,E t,QPoly *p) {
    QFrac v;
    if(!qf_read(f,t,&v) || v.q.d || !isint(v.q.c[0],1)) return false;
    *p=v.p;
    return true;
}
static bool product(Coeff *a,const Coeff *b) {
    int d=a->d+b->d;
    if(d>=TERMS) return false;
    for(int k=d;k>=0;k--) {
        QPoly p,tmp;
        qp_set(&p,Z);
        for(int j=0;j<=k && j<=b->d;j++) if(k-j<=a->d) {
            if(!qp_mul(&tmp,a->p+k-j,b->p+j) || !qp_addmul(&p,&tmp,0,O)) return false;
        }
        a->p[k]=p;
    }
    a->d=d;
    return true;
}
static __attribute__((noinline)) bool read_mode(const Chart *s,E f,Coeff *a) {
    int j=1;
    if(f!=s->y) {
        /* The simplifier contracts Y^j to exp(j A). */
        QPoly u,v;
        if(!poly(left(s->y),s->t,&u) || !poly(left(f),s->t,&v) ||
           u.d!=v.d) return false;
        E r=divide(v.c[v.d],u.c[u.d]);
        if(cas_exact_den(r)!=1 || num(r)<1 || num(r)>=TERMS ||
           !qp_addmul(&v,&u,0,neg(r)) || !qp_zero(&v)) return false;
        j=num(r);
    }
    for(int i=0;i<j;i++) qp_set(a->p+i,Z);
    a->d=j;
    qp_set(a->p+j,O);
    return true;
}
/* Read t atomically, including when it contains Y syntactically. */
static bool read_poly(Chart *s,E f,Coeff *a) {
    if(--s->steps<0 || scratch_available()<1600) return false;
    tick();
    a->d=0;
    if(f==s->y || (op(f)==EXP && op(s->y)==EXP)) {
        return read_mode(s,f,a);
    }
    if(poly(f,s->t,a->p)) return true;
    int k=op(f);
    if(k<ADD || k>NEG || !read_poly(s,left(f),a)) return false;
    E g=right(f);
    if(k==NEG || k==DIV) {
        if(k==DIV && !cas_exact_num(g)) return false;
        E scale=k==NEG?M:divide(O,g);
        for(int i=0;i<=a->d;i++) if(!qp_scale(a->p+i,scale)) return false;
        return true;
    }
    int mem=scratch_mark();
    Coeff *b=scratch_try(sizeof *b);
    if(!b) return false;
    if(k==POW) {
        if(cas_exact_den(g)!=1 || num(g)<1 || num(g)>=TERMS) return false;
        *b=*a;
        for(int i=1;i<num(g);i++) if(!product(a,b)) return false;
    } else {
        if(!read_poly(s,g,b)) return false;
        if(k==MUL) {
            if(!product(a,b)) return false;
        } else {
            while(a->d<b->d) qp_set(a->p+(++a->d),Z);
            for(int i=0;i<=b->d;i++)
                if(!qp_addmul(a->p+i,b->p+i,0,k==ADD?O:M)) return false;
        }
    }
    scratch_release(mem);
    return true;
}
/* Replace Y by (W^n-P)/c in place. */
static bool shift(Coeff *a,const QPoly *p,E c) {
    E v=divide(O,c);
    for(int i=1;i<=a->d;i++) for(int j=0;j<i;j++)
        if(!qp_scale(a->p+i,v)) return false;
    for(int i=a->d-1;i>=0;i--) for(int j=i;j<a->d;j++) {
        QPoly q;
        if(!qp_mul(&q,a->p+j+1,p) || !qp_addmul(a->p+j,&q,0,M)) return false;
    }
    return true;
}
/* g'+j/n A'g=b. A finite pole of g would give a pole of larger
   order than b has, so g is polynomial. Leading terms force every
   coefficient. Never infer impossibility on an arithmetic overflow. */
static bool solve(QPoly *g,QPoly *b,const QPoly *rate,E e,bool *proved) {
    qp_set(g,Z);
    E scale=mul(e,rate->c[rate->d]);
    if(!cas_exact_num(scale)) return false;
    while(!qp_zero(b)) {
        int d=b->d-rate->d;
        if(d<0) { *proved=true;return false; }
        E c=divide(b->c[b->d],scale);
        if(!cas_exact_num(c)) return false;
        while(g->d<d) g->c[++g->d]=Z;
        g->c[d]=c;
        int old=b->d;
        E v=mul(c,e);
        if(op(v)!=NUM || !qp_addmul(b,rate,d,neg(v))) return false;
        if(d) {
            QPoly q;
            qp_set(&q,c);
            if(!qp_addmul(b,&q,d-1,integer(-d))) return false;
        }
        if(!qp_zero(b) && b->d>=old) return false;
    }
    return true;
}
/* The logarithmic remainder is R W^(-k), 0<k<n, (k,n)=1.
   At any normal W-divisor other than W=0 the input has no poles.
   The exact part in Liouville's theorem cannot have one there,
   since its derivative would have a higher-order pole, and logarithmic
   residues must sum to zero. The only invariant divisors are W-beta
   with beta^n=P: otherwise (beta^n-P)'=A'(beta^n-P) has a nonzero
   algebraic solution, impossible at infinity. The exact part cannot
   have a pole there either (its principal coefficient in W^n-P would
   solve the corresponding homogeneous exponential equation). At W=0
   a pole is impossible as D raises its order by n and the input has
   order <n. Hence the exact part is polynomial in W.
   Dlog(W) has only the trivial character. For beta^n=P,
   [W^(-k)]Dlog(W-beta)=-H beta^(k-n)/n. Thus for nonzero R we need
   R/H times beta^(n-k) constant. This implies P=c L^n, L monic, and
   R L^(n-k) proportional to H. Conversely v=L/W reduces this term to
   a rational integral. */
static E remainder_log(const QPoly *r,const QPoly *h,const QPoly *p,
                       int k,int n,E t,E w,bool *proved) {
    int d=p->d;
    if(d%n || r->d+(n-k)*(d/n)!=h->d) { *proved=true;return 0; }
    int m=d/n;
    E c=p->c[d];
    QPoly l,b;
    l.d=m; l.c[m]=O;
    /* n P L' = P' L fixes the monic candidate at infinity. */
    for(int i=m-1;i>=0;i--) {
        E z=Z;
        for(int j=i+1;j<=m;j++) {
            E a=mul(l.c[j],p->c[d+i-j]);
            if(op(a)!=NUM || op(a=cas_scale(d+i-j-n*j,a))!=NUM ||
               op(z=add(z,a))!=NUM) return 0;
        }
        E a=cas_scale(n*i-d,c);
        if(!cas_exact_num(a) || op(l.c[i]=divide(z,a))!=NUM) return 0;
    }
    qp_set(&b,c);
    for(int i=0;i<n;i++) if(!qp_mul(&b,&b,&l)) return 0;
    if(!qp_addmul(&b,p,0,M)) return 0;
    if(!qp_zero(&b)) { *proved=true;return 0; }
    b=*r;
    for(int i=0;i<n-k;i++) if(!qp_mul(&b,&b,&l)) return 0;
    E q=divide(b.c[b.d],h->c[h->d]);
    if(!cas_exact_num(q) || !qp_addmul(&b,h,0,neg(q))) return 0;
    if(!qp_zero(&b)) { *proved=true;return 0; }
    E lead=mul(c,q);
    if(!cas_exact_num(lead) || !cas_exact_num(lead=cas_scale(n,lead))) return 0;
    E v=divide(qp_expr(&l,t),w);
    if(n<=8) {
        E z=var('x');
        E f=divide(mul(lead,cas_pow_int(z,k-1)),sub(O,mul(c,cas_pow_int(z,n))));
        E y=rational_int(f,z);
        if(y) return subst(y,z,v);
    }
    E a=cons(lead,0),bq=cons(neg(c),0);
    for(int i=1;i<k;i++) a=cons(Z,a);
    for(int i=1;i<n;i++) bq=cons(Z,bq);
    return root_log_sum(a,cons(O,bq),v);
}
static E find_exp(E f) {
    if(op(f)==EXP) return f;
    if(op(f)<ADD || op(f)>NEG) return 0;
    E y=find_exp(left(f));
    return y || !right(f)?y:find_exp(right(f));
}
typedef struct { E base,power,coef; bool jac; int budget; } Input;
static bool peel(Input *a,E f,E x,bool inv) {
    if(--a->budget<0) return false;
    int k=op(f);
    if(k==MUL || k==DIV)
        return peel(a,left(f),x,inv) && peel(a,right(f),x,k==DIV?!inv:inv);
    if(k==NEG) { a->coef=neg(a->coef);return peel(a,left(f),x,inv); }
    if(k==SQRT || (k==POW && cas_exact_den(right(f))>1)) {
        if(a->base) return false;
        a->base=left(f);
        a->power=k==SQRT?rat(1,2):right(f);
        if(inv) a->power=neg(a->power);
        return true;
    }
    if(inv && f==x && !a->jac) { a->jac=true;return true; }
    if(inv && !cas_exact_num(f)) return false;
    a->coef=inv?divide(a->coef,f):mul(a->coef,f);
    return true;
}
/* Allocate this chart's local arrays only when it is selected. */
__attribute__((noinline)) E risch_tower626(E f,E x,bool *proved) {
    if(op(x)!=VAR || scratch_available()<6200 ||
       (!contains_kind(f,SQRT) && !contains_kind(f,POW)) ||
       (!contains_kind(f,LOG) && !contains_kind(f,EXP))) return 0;
    Input a={0,0,O,false,48};
    if(!peel(&a,f,x,false) || !a.base || !cas_exact_num(a.power)) return 0;
    int n=den(a.power),m=num(a.power);
    if(n<2 || n>512 || m<=-n) return 0;
    Chart s={x,find_exp(a.base),48};
    QPoly p,rate,h,tmp;
    bool logarithm=!s.y;
    if(logarithm) {
        if(!contains_kind(a.base,LOG)) return 0;
        s.t=unary(LOG,x); s.y=x;
        qp_set(&rate,O);
        if(!a.jac) a.coef=mul(a.coef,x);
    } else {
        if(a.jac || !poly(left(s.y),x,&tmp) || !tmp.d || !qp_deriv(&rate,&tmp)) return 0;
    }
    Coeff *b=scratch_try(sizeof *b);
    if(!b || !read_poly(&s,a.base,b) || b->d!=1 || b->p[1].d || !b->p[0].d) return 0;
    p=b->p[0];
    E c=b->p[1].c[0];
    if(!cas_exact_num(c)) return 0;
    if(!(n&1)) {
        /* Require a real arc, by growth at infinity or the value at 0. */
        bool arc=num(c)>0 && num(p.c[0])>=0;
        for(int sign=-1;sign<=1;sign+=2) {
            int e=num(rate.c[rate.d])>0?1:-1;
            int z=num(p.c[p.d])>0?1:-1;
            if((rate.d+1)&1) e*=sign;
            if(p.d&1) z*=sign;
            if(e>0?num(c)>0:z>0) arc=true;
        }
        if(!arc) return 0;
    }
    if(!read_poly(&s,a.coef,b)) return 0;
    /* A single positive power with nonzero polynomial coefficient
       cannot terminate: every forced lower equation has nonzero RHS
       because H is nonzero. For Y R(t) W^m with t=log x, solve the
       top equation g'+s g=R/c, s=1+m/n. At W^m the remaining RHS is
       -P g'-s P'g of degree deg P+deg R-1, hence never zero. Even if
       m<0 it cannot be logarithmic: this would force deg R=0 and
       s deg P=1, P=c0 L^n with L monic linear. Then P' L is a
       multiple of P, not proportional to H=P'-P. */
    if((!b->d && !qp_zero(b->p) && m>0) ||
       (logarithm && b->d==1 && qp_zero(b->p) && !qp_zero(b->p+1))) {
        *proved=true; return 0;
    }
    if(m>9*n || !qp_deriv(&h,&p) || !qp_mul(&tmp,&p,&rate) ||
       !qp_addmul(&h,&tmp,0,M) || qp_zero(&h) || !shift(b,&p,c)) return 0;
    E y=Z;
    int i=b->d;
    for(int j=m+i*n;;j-=n) {
        tick();
        QPoly g,*r=b->p+i;
        if(j<0) {
            if(qp_zero(r)) return y;
            E tail=remainder_log(r,&h,&p,-j,n,s.t,power(a.base,rat(1,n)),proved);
            return tail?add(y,tail):0;
        }
        E e=rat(j,n);
        if(!solve(&g,r,&rate,e,proved)) return 0;
        if(!qp_zero(&g)) {
            y=cas_add_mul(y,qp_expr(&g,s.t),power(a.base,e));
            if(!qp_mul(&tmp,&h,&g) || !qp_scale(&tmp,neg(e))) return 0;
            if(i>0) {
                if(!qp_addmul(b->p+i-1,&tmp,0,O)) return 0;
            } else if(j<n) {
                /* R/H=-e*g is polynomial, P nonconstant. */
                *proved=true; return 0;
            }
        } else qp_set(&tmp,Z);
        if(i>0) i--;
        else {
            if(j<n) return y;
            b->p[0]=tmp;
        }
    }
}

