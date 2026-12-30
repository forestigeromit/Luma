/* Hermite-Horowitz reduction and exact logarithmic residues in Q[x]/S.
   Only used after the smaller partial-fraction and RDE paths decline. */
#include "integrate.h"

extern int rational_factor(const E *coef,int degree,E *out);
enum { N=8 };
typedef struct { int d; E c[N+1]; } P;
typedef union {
    E row[N*(N+1)];
    struct { P value[N],rule[N]; } basis;
} Work;

static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool zero(E a) { return isint(a,0); }
static bool empty(const P *p) { return !p->d && zero(p->c[0]); }
static E at(const P *p,int i) { return i<0 || i>p->d ? z():p->c[i]; }
static bool trim(P *p) {
    while(p->d && zero(p->c[p->d])) p->d--;
    for(int i=0;i<=p->d;i++) if(op(p->c[i])!=NUM) return false;
    return true;
}
static E expr(const P *p,E x) {
    E r=z();
    for(int i=p->d;i>=0;i--) if(!zero(p->c[i]))
        r=add(r,mul(p->c[i],i?cas_pow_int(x,i):one()));
    return r;
}
static bool derivative(const P *p,P *d) {
    d->d=p->d?p->d-1:0;
    d->c[0]=z();
    for(int i=1;i<=p->d;i++) d->c[i-1]=cas_scale(i,p->c[i]);
    return trim(d);
}
static bool subtract(P *p,E scale,const P *q) {
    if(op(scale)!=NUM) return false;
    if(zero(scale)) return true;
    for(int i=0;i<=q->d;i++) p->c[i]=sub(at(p,i),mul(scale,q->c[i]));
    if(p->d<q->d) p->d=q->d;
    return trim(p);
}
/* Remainder overwrites a. A non-null quotient is optional. */
static bool divrem(P *a,const P *b,P *q) {
    if(empty(b)) return false;
    int top=a->d-b->d;
    if(q) { q->d=top>0?top:0; q->c[0]=z(); }
    for(int i=top;i>=0;i--) {
        E v=divide(a->c[i+b->d],b->c[b->d]);
        if(op(v)!=NUM) return false;
        if(q) q->c[i]=v;
        if(!zero(v)) for(int j=0;j<b->d;j++)
            a->c[i+j]=cas_sub_mul(a->c[i+j],v,b->c[j]);
        a->c[i+b->d]=z();
    }
    return trim(a) && (!q || trim(q));
}
static bool quotient(P a,const P *b,P *q) {
    return divrem(&a,b,q) && empty(&a);
}

/* A square-free reduction at a prime of good degree proves that Q is
   square-free over Q. A bad prime or a repeated factor is inconclusive.
   Clear denominators and use pseudo-remainders to avoid fractions. */
static bool squarefree_at(const E *q,int n,int prime) {
    if(n<1 || n>ROOT_DEG) return false;
    int buf[2][ROOT_DEG+1],*a=buf[0],*b=buf[1];
    for(int i=0;i<=n;i++) if(op(q[i])!=NUM || !(den(q[i])%prime)) return false;
    for(int i=0;i<=n;i++) {
        int v=num(q[i])%prime;
        for(int j=0;j<=n;j++) if(i!=j) v=v*(den(q[j])%prime)%prime;
        a[i]=v;
        if(i) b[i-1]=(i*v)%prime;
    }
    if(!a[n]) return false;
    int d=n-1;
    while(d) {
        for(int i=n;i>=d;i--) if(a[i]) {
            int h=i-d;
            for(int j=0;j<i;j++)
                a[j]=(a[j]*b[d]-(j<h?0:a[i]*b[j-h]))%prime;
        }
        n=d;
        do d--; while(d>=0 && !a[d]);
        if(d<0) return false;
        int *t=a; a=b; b=t;
    }
    return true;
}

bool squarefree_mod(const E *q,int n) {
    /* A prime dividing the discriminant can hide square-freeness. */
    return squarefree_at(q,n,8191) || squarefree_at(q,n,4093);
}

static bool gcd_poly(P a,P b,P *g) {
    while(!empty(&b)) {
        if(!b.d) { *g=(P){0,{one()}}; return true; }
        E scale=b.c[b.d];
        if(!isint(scale,1)) {
            for(int i=0;i<=b.d;i++) b.c[i]=divide(b.c[i],scale);
            if(!trim(&b)) return false;
        }
        if(!divrem(&a,&b,NULL)) return false;
        P t=b; b=a; a=t;
    }
    if(empty(&a)) return false;
    for(int i=0;i<=a.d;i++) a.c[i]=divide(a.c[i],a.c[a.d]);
    *g=a;
    return trim(g);
}

/* Multiply by x in Q[x]/S. All moduli here are monic. */
static bool shift(P *p,const P *s) {
    for(int i=++p->d;i>0;i--) p->c[i]=p->c[i-1];
    p->c[0]=z();
    return p->d==s->d?subtract(p,p->c[p->d],s):trim(p);
}
static bool product(P *out,const P *a,const P *b,const P *s) {
    P t={0,{z()}};
    for(int i=a->d;i>=0;i--) {
        if(!shift(&t,s) || !subtract(&t,neg(a->c[i]),b)) return false;
    }
    *out=t;
    return true;
}

/* Both linear systems are nonsingular by construction. */
static bool solve(Work *w,int n,const P *rhs,E *out) {
    for(int i=0;i<n;i++) w->row[i*(n+1)+n]=at(rhs,i);
    return exact_solve(w->row,n,n,out)==1;
}

/* If Euclid's intermediate fractions overflow, S is also the least
   monic polynomial with S Q' = 0 mod Q. Column j stores x^j Q' mod Q.
   The shared solver can use wider intermediate integers on this path. */
static bool repeated_part(const P *q,const P *d,P *g,Work *work) {
    if(gcd_poly(*q,*d,g)) return true;
    P *col=work->basis.value;
    col[0]=*d;
    int n=q->d;
    E *a=scratch(n*n*sizeof(E));
    for(int j=1;j<n;j++) {
        col[j]=col[j-1];
        if(!shift(&col[j],q)) return false;
        for(int i=0;i<n;i++) {
            for(int k=0;k<j;k++) a[i*(j+1)+k]=at(&col[k],i);
            a[i*(j+1)+j]=neg(at(&col[j],i));
        }
        P s={.d=j};
        int saved=mark();
        int result=exact_solve(a,n,j,s.c);
        if(!result) return false;
        if(result==1) {
            s.c[j]=one();
            return quotient(*q,&s,g);
        }
        rewind_pool(saved);
    }
    *g=(P){0,{one()}};
    return true;
}

/* W=gcd(Q,Q'), S=Q/W, T=Q'/W-S'=S*W'/W.
   P/Q = (A/W)' + B/S iff P=A'S-AT+BW. The bounds deg A<deg W,
   deg B<deg S give a single system of order deg Q, even for high poles. */
static bool hermite(P *p,P *q,E x,E *answer,Work *work) {
    P d,w,s,t,a;
    if(squarefree_mod(q->c,q->d)) return true;
    if(!derivative(q,&d) || !repeated_part(q,&d,&w,work)) return false;
    if(!w.d) return true;
    if(!quotient(*q,&w,&s) || !quotient(d,&w,&t) ||
       !derivative(&s,&d) || !subtract(&t,one(),&d)) return false;
    for(int i=0;i<q->d;i++) {
        for(int j=0;j<w.d;j++) {
            E v=sub(mul(integer(j),at(&s,i-j+1)),at(&t,i-j));
            if(op(v)!=NUM) return false;
            work->row[i*(q->d+1)+j]=v;
        }
        for(int j=0;j<s.d;j++) work->row[i*(q->d+1)+w.d+j]=at(&w,i-j);
    }
    E v[N];
    if(!solve(work,q->d,p,v)) return false;
    a.d=w.d-1; p->d=s.d-1;
    memcpy(a.c,v,w.d*sizeof(E));
    memcpy(p->c,v+w.d,s.d*sizeof(E));
    *q=s;
    if(!trim(&a) || !trim(p)) return false;
    *answer=add(*answer,divide(expr(&a,x),expr(&w,x)));
    return true;
}

/* K(alpha)=B(alpha)/S'(alpha) for every root of square-free S.
   Compute K by solving multiplication by S' in the power basis. */
static bool residues(const P *b,const P *s,P *k,Work *w) {
    P d;
    if(!derivative(s,&d)) return false;
    for(int j=0;j<s->d;j++) {
        if(j && !shift(&d,s)) return false;
        for(int i=0;i<s->d;i++) w->row[i*(s->d+1)+j]=at(&d,i);
    }
    k->d=s->d-1;
    return solve(w,s->d,b,k->c) && trim(k);
}

/* The first dependence among 1,K,K^2,... modulo S gives the monic
   square-free part of Res_x(S,B-t*S'). This equivalent of the
   Rothstein-Trager resultant never builds a Sylvester matrix. */
static bool minimal(const P *s,const P *k,P *m,Work *w,int limit) {
    P power_k={0,{one()}};
    unsigned used=0;
    for(int j=0;j<=s->d;j++) {
        if(mark()>limit || (j && !product(&power_k,&power_k,k,s))) return false;
        P v=power_k,r={.d=j};
        for(int i=0;i<=j;i++) r.c[i]=integer(i==j);
        while(!empty(&v)) {
            int pivot=v.d;
            P *a=&w->basis.value[pivot],*b=&w->basis.rule[pivot];
            if(!(used&(1u<<pivot))) {
                used|=1u<<pivot;
                *a=v; *b=r;
                break;
            }
            E scale=divide(v.c[pivot],a->c[pivot]);
            if(!subtract(&v,scale,a) || !subtract(&r,scale,b)) return false;
        }
        if(empty(&v)) { *m=r; return true; }
    }
    return false;
}

/* For a factor F of S, the numerator of its simple-pole contribution
   is K F' mod F. This retains the original residues without factoring F. */
static bool numerator(const P *k,const P *f,P *b) {
    P d;
    return derivative(f,&d) && product(b,k,&d,f);
}
static E logabs(E u) { return cas_log_abs(u); }
static bool sign_definite(const P *p) {
    if(zero(p->c[0])) return false;
    for(int i=1;i<=p->d;i++) if(!zero(p->c[i]) &&
        (i%2 || (num(p->c[i])<0)!=(num(p->c[0])<0))) return false;
    return true;
}

/* Two conjugate residues h +/- y, y^2=D, belong to factors A +/- y C
   of F. With H=B-hF', the monic G=A+yC satisfies
       2 F G' = (F' + H/y) G.
   Compare coefficients from the top down using only rational numbers. */
static E conjugates(const P *f,const P *k,const P *factor,E x) {
    P H,d,A,C;
    if((f->d&1) || !numerator(k,f,&H) || !derivative(f,&d)) return 0;
    E h=divide(neg(factor->c[1]),mul(integer(2),factor->c[2]));
    E D=sub(mul(h,h),divide(factor->c[0],factor->c[2]));
    if(op(D)!=NUM || zero(D) || !subtract(&H,h,&d) || H.d>=d.d) return 0;
    int n=f->d/2;
    A.d=C.d=n; A.c[n]=one(); C.c[n]=z();
    for(int i=n-1;i>=0;i--) {
        E a=z(),c=z();
        for(int j=i+1;j<=n;j++) {
            int t=f->d+i-j;
            E v=mul(integer(2*j-t),f->c[t]),u=at(&H,t-1);
            a=add(a,sub(mul(v,A.c[j]),mul(u,C.c[j])));
            c=add(c,sub(mul(v,C.c[j]),divide(mul(u,A.c[j]),D)));
        }
        E scale=integer(f->d-2*i);
        A.c[i]=divide(a,scale); C.c[i]=divide(c,scale);
        if(op(A.c[i])!=NUM || op(C.c[i])!=NUM) return 0;
    }
    if(!trim(&C) || empty(&C)) return 0;
    E r=unary(ABS,D),y;
    if(den(r)>1 && num(r)<=INT32_MAX/den(r))
        y=mul(rat(1,den(r)),unary(SQRT,integer(num(r)*den(r))));
    else y=unary(SQRT,r);
    E u=expr(&A,x),v=mul(y,expr(&C,x)),F=expr(f,x);
    if(num(D)>0) {
        E ratio=divide(add(u,v),sub(u,v));
        return add(mul(h,logabs(F)),mul(y,logabs(ratio)));
    }
    /* Avoid an artificial branch jump of atan at a real zero. */
    E angle;
    if(sign_definite(&C)) angle=unary(ATAN,divide(u,v));
    else if(sign_definite(&A)) angle=neg(unary(ATAN,divide(v,u)));
    else return 0;
    return add(mul(h,unary(LOG,F)),mul(mul(integer(2),y),angle));
}

static E root_sum(const P *p,const P *q,E x) {
    return root_log_sum(list(p->c,p->d+1),list(q->c,q->d+1),x);
}
static E logarithms(const P *p,const P *s,E x,Work *w) {
    int saved=mark();
    P k,m,rest=*s;
    E ans=z();
    if(!residues(p,s,&k,w) || !minimal(s,&k,&m,w,saved+320)) goto compact;
    while(m.d) {
        P t,g={0,{z()}},f;
        t.d=rational_factor(m.c,m.d,t.c);
        if(!t.d) {
            if(rest.d==s->d || !numerator(&k,&rest,&g)) goto compact;
            return add(ans,root_sum(&g,&rest,x));
        }
        /* Roots of gcd(S,t(K)) have exactly the selected residues. */
        for(int i=t.d;i>=0;i--) {
            if(!product(&g,&k,&g,s)) goto compact;
            g.c[0]=add(g.c[0],t.c[i]);
            if(op(g.c[0])!=NUM) goto compact;
        }
        if(!gcd_poly(rest,g,&f) || !f.d || !quotient(rest,&f,&rest) ||
           !quotient(m,&t,&m)) goto compact;
        E term;
        if(t.d==1) {
            E h=divide(neg(t.c[0]),t.c[1]);
            term=mul(h,logabs(expr(&f,x)));
        } else term=conjugates(&f,&k,&t,x);
        if(!term) goto compact;
        ans=add(ans,term);
    }
    if(!rest.d) return ans;
compact:
    /* Direct residue formula is also exact for nonsolvable polynomials
       and for intermediate coefficients beyond the NUM range. */
    rewind_pool(saved);
    return root_sum(p,s,x);
}

static E integrate(E f,E x) {
    P p,q,t;
    if(!rational_parts(f,x,p.c,&p.d,q.c,&q.d) || !q.d) return 0;
    rational_cancel(p.c,&p.d,q.c,&q.d);
    E lead=q.c[q.d],ans=z();
    for(int i=0;i<=p.d;i++) p.c[i]=divide(p.c[i],lead);
    for(int i=0;i<=q.d;i++) q.c[i]=divide(q.c[i],lead);
    if(!trim(&p) || !trim(&q) || !divrem(&p,&q,&t)) return 0;
    for(int i=t.d;i>=0;i--) if(!zero(t.c[i])) {
        E n=integer(i+1),v=divide(t.c[i],n);
        if(op(v)!=NUM) return 0;
        ans=cas_add_mul(ans,v,power(x,n));
    }
    if(empty(&p)) return ans;
    Work *w=scratch(sizeof *w);
    if(!hermite(&p,&q,x,&ans,w)) return 0;
    if(empty(&p)) return ans;
    return add(ans,logarithms(&p,&q,x,w));
}

E residue_int(E f,E x) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,base=check_saved.mem;
    E result=integrate(f,x);
    scratch_release(base);
    if(!result) rewind_pool(saved);
    return result;
}
