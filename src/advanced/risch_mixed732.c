/* Pull a rational differential back through a pair of arbitrary
   elementary generators. Write t=u/v and J=v u' - u v'. For a
   homogeneous denominator Q of degree m and numerator J P with
   P homogeneous of degree m-2, f dx=P(t,1)/Q(t,1) dt. Require
   a chart free of poles and an exact Jacobian identity. No
   independence assumptions, inverse substitution or sampling. */
#include "qfield.h"
extern E risch_rational_extra(E,E);
extern bool cas_formal_equal621(E,E);
extern bool risch_identity611(E,E);
extern bool cas_limit_equal710(E,E);
extern bool risch_candidate617(E,int,int *);

enum { LIMIT=8, DEGREE=12 };
typedef struct {
    E x,t,u,v,p,rest,scale,cand[LIMIT];
    int count,degree;
    bool mixed;
} Form;
#define ONE integer(1)

/* 0 unknown, 1 nonnegative, 2 strictly positive on the input domain. */
static int sign_bound(E f) {
    tick();
    if(op(f)==NUM) return num(f)>0?2:num(f)==0;
    if(op(f)==EXP || op(f)==COSH) return 2;
    E a=left(f),b=right(f);
    if(op(f)==SQRT) return sign_bound(a)==2?2:1;
    if(op(f)==POW && cas_exact_den(b)==1 && num(b)>0 && !(num(b)%2))
        return sign_bound(a)==2?2:1;
    if(op(f)!=ADD && op(f)!=MUL) return 0;
    int l=sign_bound(a),r=sign_bound(b);
    if(!l || !r) return 0;
    return op(f)==ADD?(l>r?l:r):(l<r?l:r);
}
static bool small(E b) {
    return cas_exact_den(b)==1 && num(b)>0 && num(b)<=DEGREE;
}
/* Powers of exp(w) are normally stored as exp(k w). */
static int exp_order(E f,E *base) {
    E a=left(f);
    if(op(a)!=MUL || !small(left(a))) return 0;
    *base=unary(EXP,right(a));
    return num(left(a));
}
static void include(Form *s,E f) {
    if(s->count==LIMIT || !depends(f,s->x)) return;
    for(int i=0;i<s->count;i++) if(s->cand[i]==f) return;
    s->cand[s->count++]=f;
}
static bool scan(Form *s,E f,int *room) {
    tick();
    if(--*room<0) return false;
    int k=op(f);
    if(k==NUM || k==VAR || k==PI || k==EULER) return true;
    E a=left(f),b=right(f);
    if(k>=SIN && k<=SQRT) {
        s->mixed=true;
        E h=0;
        if(k==EXP && exp_order(f,&h)) include(s,h);
    } else if(k<ADD || k>NEG) return false;
    if(k==POW) {
        if(small(b) && num(b)>1) {
            include(s,a);
            /* A nested integer power may have been evaluated before
               reaching the integrator, e.g. (x^2)^4 became x^8. */
            for(int j=2;3*j<=num(b);j++) if(!(num(b)%j))
                include(s,cas_pow_int(a,j));
        }
        if(cas_exact_den(b)!=1) s->mixed=true;
    }
    return scan(s,a,room) && (!b || scan(s,b,room));
}
/* A successful return certifies f=v^d h(t), h in Q[t]. */
static E homogeneous(Form *s,E f,int *d) {
    tick();
    int k=op(f);
    if(k==NUM) { *d=0;return f; }
    if(f==s->u || f==s->v) { *d=1;return f==s->u?s->t:ONE; }
    E a=left(f),b=right(f);
    if(k==EXP) {
        E h=0;
        *d=exp_order(f,&h);
        if(*d && h==s->u) return cas_pow_int(s->t,*d);
        return *d && h==s->v?ONE:0;
    }
    if(k==POW && small(b) && op(s->u)==POW && a==left(s->u) &&
       small(right(s->u)) && !(num(b)%num(right(s->u)))) {
        *d=num(b)/num(right(s->u));
        return cas_pow_int(s->t,*d);
    }
    if(k<ADD || k>NEG || k==DIV || (k==POW && !small(b))) return 0;
    int i,j;
    E p=homogeneous(s,a,&i);
    if(!p) return 0;
    if(k==NEG) { *d=i;return neg(p); }
    if(k==POW) {
        *d=i*num(b);
        return *d<=DEGREE?power(p,b):0;
    }
    E q=homogeneous(s,b,&j);
    if(!q || (k!=MUL && i!=j)) return 0;
    *d=k==MUL?i+j:i;
    return *d<=DEGREE?binary(k,p,q):0;
}
static void factors(Form *s,E f) {
    tick();
    if(op(f)!=NUM && !depends(f,s->x)) {
        s->scale=mul(s->scale,f);
        return;
    }
    if(op(f)==MUL && f!=s->u && f!=s->v) {
        factors(s,left(f)); factors(s,right(f));
        return;
    }
    int d;
    E p=homogeneous(s,f,&d);
    if(p) { s->p=mul(s->p,p); s->degree+=d; }
    else s->rest=mul(s->rest,f);
}

/* Check components separately when the full Wronskian has more
   generators than a sparse field can hold at once. */
static bool equal(E a,E b,E x) {
    if(a==b) return true;
    if(op(a)==MUL && op(b)==MUL && left(a)==right(b) && right(a)==left(b)) return true;
    E d=sub(a,b);
    return risch_identity611(d,x) || cas_formal_equal621(d,x) || cas_limit_equal710(a,b);
}
static E coefficient(Form *s,E a,E b,E j) {
    E r=s->rest;
    if(op(r)==SUB) {
        if(equal(left(r),a,s->x) && equal(right(r),b,s->x)) return ONE;
        if(equal(left(r),b,s->x) && equal(right(r),a,s->x)) return integer(-1);
    }
    E c=qf_proportion(r,j,s->x);
    if(!c && equal(r,j,s->x)) c=ONE;
    return c;
}

/* Before comparing expanded terms, express exp(k*w) and exp(w)^k
   with the same generator, without simplifying the formal powers. */
static E normalize(Form *s,E n) {
    tick();
    int k=op(n);
    if(k==EXP) {
        E base=0;
        int d=exp_order(n,&base);
        if(d && (base==s->u || base==s->v)) return node(POW,base,integer(d));
    }
    if(k<ADD || k>NEG || (k==POW && !small(right(n)))) return n;
    E a=normalize(s,left(n)),b=right(n)?normalize(s,right(n)):0;
    return a==left(n) && b==right(n)?n:node(k,a,b);
}

/* An expanded numerator has lost its visible factor J. Solve
   N=sum c_i J u^i v^(d-i) over the exact formal sparse field.
   The lattice solver adds a constant column; require it to vanish. */
static E recover(Form *s,E n,E j,int d) {
    if(d+1>=QF_DIM || (op(n)!=ADD && op(n)!=SUB)) return 0;
    E basis[QF_DIM];
    int c[QF_DIM];
    for(int i=0;i<=d;i++) {
        E mon=mul(cas_pow_int(s->u,i),cas_pow_int(s->v,d-i));
        basis[i]=mul(j,mon);
    }
    if(op(s->u)==EXP || op(s->v)==EXP) {
        n=normalize(s,n);
        for(int i=0;i<=d;i++) basis[i]=normalize(s,basis[i]);
    }
    if(!qf_relation722(n,basis,d+1,s->x,c) || c[d+1]) return 0;
    E p=integer(0);
    for(int i=d;i>=0;i--) p=add(mul(s->t,p),integer(c[i]));
    return p;
}
static E descend(Form *s,E f) {
    int m;
    E den=right(f),q=homogeneous(s,den,&m);
    if(!q || m<3 || !depends(q,s->t) || contains_kind(q,REAL)) return 0;
    /* Keep the existing compact formula for repeated quadratic forms. */
    if(op(den)==POW && small(right(den)) && m<=2*num(right(den))) return 0;
    s->p=s->rest=s->scale=ONE;
    s->degree=0;
    factors(s,left(f));
    E a=mul(s->v,diff(s->u,s->x)),b=mul(s->u,diff(s->v,s->x));
    E j=sub(a,b);
    if(isint(j,0) || contains_kind(j,REAL)) return 0;
    E c=s->degree==m-2 && depends(s->rest,s->x)?coefficient(s,a,b,j):0;
    if(!c) {
        s->p=recover(s,left(f),j,m-2);
        if(!s->p) return 0;
        s->scale=c=ONE;
    }
    if(contains_kind(s->p,REAL)) return 0;
    E kernel=divide(s->p,q);
    QFrac r;
    if(!qf_read(kernel,s->t,&r) || qp_zero(&r.q)) return 0;
    E y=r.q.d<=8?rational_int(kernel,s->t):0;
    if(!y) y=risch_rational_extra(kernel,s->t);
    if(!y || contains_kind(y,ROOTSUM) || contains_kind(y,POLE_TRACE) ||
       contains_kind(y,REAL) || contains_kind(y,ALG_ROOT)) return 0;
    return mul(mul(s->scale,c),subst(y,s->t,divide(s->u,s->v)));
}

E risch_mixed732(E f,E x) {
    if(op(f)!=DIV || op(left(f))==NUM || !contains_kind(right(f),POW) || scratch_available()<8192) return 0;
    CasCheckpoint start=cas_checkpoint();
    Form s={.x=x,.t=var('~')};
    int room=96,budget=220;
    E y=0;
    if(x!=s.t && !depends(f,s.t) && scan(&s,right(f),&room) && s.mixed && s.count>=2 &&
       risch_candidate617(f,30,&budget)) {
        int saved=mark();
        for(int j=0;j<s.count && !y;j++) {
            s.v=s.cand[j];
            if(sign_bound(s.v)!=2) continue;
            for(int i=0;i<s.count && !y;i++) if(i!=j) {
                s.u=s.cand[i];
                y=descend(&s,f);
                scratch_release(start.mem);
                if(!y) rewind_pool(saved);
            }
        }
        if(y && !cas_branch_input(f,x,0,0)) y=0;
    }
    scratch_release(start.mem);
    return retain_expr(start.pool,y);
}
