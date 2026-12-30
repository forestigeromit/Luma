/* First-order Risch differential equations in Q(x).
   Solve y' + a y = b, with a=A/B, b=C/D in lowest terms. A failed
   arithmetic operation or an incomplete denominator/degree bound must
   never turn a failed linear solve into a nonexistence certificate. */
#include "qfield.h"

typedef struct {
    QFrac a,b;
    QPoly L,simple;
    QPoly work[10];
} Equation;

static E one(void) { return integer(1); }
static bool exact(const QPoly *p) {
    for(int i=0;i<=p->d;i++) if(op(p->c[i])!=NUM) return false;
    return true;
}

/* At a pole of y of order m>0, y' has order m+1. If a has a pole
   of order r>=2, a y dominates and b has order m+r. Otherwise b
   has order m+1, except at simple poles where res(a)=m. Write
   G_P=gcd(P,P'). The ordinary bound is G_D/gcd(G_D,G_B).
   S=(B/G_B)/gcd(B/G_B,G_B) consists of just the simple factors. */
static bool finite_bound(Equation *e) {
    QPoly *p=e->work,*g=p+1,*h=p+2,*s=p+3;
    QPoly *B=&e->a.q,*D=&e->b.q;
    return qp_deriv(p,B) && qp_gcd(g,B,p) &&
           qp_deriv(p,D) && qp_gcd(h,D,p) &&
           qp_gcd(p,g,h) && qp_div(&e->L,h,p) &&
           qp_div(s,B,g) && qp_gcd(p,s,g) && qp_div(&e->simple,s,p);
}

/* Multiply by x in Q[x]/S. S is monic. */
static bool advance(QPoly *a,const QPoly *s) {
    if(qp_zero(a)) return true;
    for(int i=a->d;i>=0;i--) a->c[i+1]=a->c[i];
    a->c[0]=integer(0);
    a->d++;
    return a->d<s->d || qp_addmul(a,s,0,neg(a->c[a->d]));
}
/* Compute R=A/B' in Q[x]/S. Values of R at the roots of S are the
   residues. This works for irreducible factors of arbitrary degree,
   without naming their roots or rounding any of the residues. */
static bool residues(Equation *e,QPoly *r) {
    QPoly *a=e->work,*b=a+1,*s=&e->simple;
    *a=e->a.p;
    if(!qp_deriv(b,&e->a.q) || !qp_divrem(a,s,NULL) ||
       !qp_divrem(b,s,NULL) || qp_zero(b)) return false;
    if(!b->d) {
        *r=*a;
        return qp_scale(r,divide(one(),b->c[0]));
    }
    int d=s->d;
    E (*m)[d+1]=scratch(d*(d+1)*sizeof(E));
    for(int j=0;j<d;j++) {
        for(int i=0;i<d;i++) m[i][j]=qp_at(b,i);
        m[j][d]=qp_at(a,j);
        if(j+1<d && !advance(b,s)) return false;
    }
    if(exact_solve(&m[0][0],d,d,r->c)!=1) return false;
    while(d>1 && isint(r->c[d-1],0)) d--;
    r->d=d-1;
    return true;
}

/* A nonconstant monic divisor of S and R-m over Q stays monic with
   the same degree at primes where S and R are integral (Gauss lemma).
   A modular gcd can therefore exclude candidates, including the case
   of large nonreal residues. It never certifies an actual pole. */
static int inverse(int d,int p) {
    for(int i=1;i<p;i++) if((d*i)%p==1) return i;
    return 0;
}
static bool reduce_mod(const QPoly *v,int p,uint8_t *a) {
    for(int i=0;i<=v->d;i++) {
        E c=v->c[i];
        int inv=inverse(den(c)%p,p);
        if(!inv) return false;
        a[i]=((num(c)%p+p)*inv)%p;
    }
    return true;
}
static bool common_mod(const uint8_t *s,int n,const uint8_t *r,int m,int k,int p) {
    uint8_t tmp[2][ROOT_DEG+1],*a=tmp[0],*b=tmp[1];
    memcpy(a,s,n+1); memcpy(b,r,m+1);
    b[0]=(p+b[0]-k)%p;
    for(;;) {
        while(m && !b[m]) m--;
        if(!m) return !b[0] && n>0;
        int inv=inverse(b[m],p);
        while(n>=m) {
            int c=(p-a[n]*inv%p)%p;
            for(int j=0;j<m;j++) a[n-m+j]=(a[n-m+j]+c*b[j])%p;
            n--;
        }
        uint8_t *t=a; a=b; b=t;
        int d=n; n=m; m=d;
    }
}
static const uint8_t primes[]={2,3,5,7,11,13,17,19,23,29,31};
/* Euclidean reduction over Q may exhaust the small coefficient range
   even for coprime inputs. An unreduced denominator of b only enlarges
   the ordinary bound. For a, first certify coprimality at a good prime. */
static bool read_ratio(E f,E x,QFrac *v,bool need_reduced) {
    int nodes=mark();
    if(qf_read(f,x,v)) return exact(&v->p) && exact(&v->q) &&
                              isint(v->q.c[v->q.d],1);
    rewind_pool(nodes);
    if(!rational_parts(f,x,v->p.c,&v->p.d,v->q.c,&v->q.d) &&
       !qf_sparse(f,x,v)) return false;
    if(!exact(&v->p) || !exact(&v->q) || qp_zero(&v->q)) return false;
    E c=divide(one(),v->q.c[v->q.d]);
    if(!qp_scale(&v->p,c) || !qp_scale(&v->q,c)) return false;
    if(!need_reduced || !v->q.d) return true;
    uint8_t a[ROOT_DEG+1],b[ROOT_DEG+1];
    for(unsigned i=0;i<sizeof(primes);i++) {
        int p=primes[i];
        if(reduce_mod(&v->q,p,a) && reduce_mod(&v->p,p,b) &&
           !common_mod(a,v->q.d,b,v->p.d,0,p)) return true;
    }
    return false;
}
static uint32_t sieve(const QPoly *r,const QPoly *s,uint32_t mask,bool *complete) {
    uint8_t a[ROOT_DEG+1],b[ROOT_DEG+1];
    for(unsigned i=0;i<sizeof(primes) && (mask || !*complete);i++) {
        int p=primes[i];
        if(!reduce_mod(s,p,a) || !reduce_mod(r,p,b)) continue;
        uint32_t possible=0;
        for(int k=0;k<p;k++) {
            tick();
            if(common_mod(a,s->d,b,r->d,k,p)) possible|=(uint32_t)1<<k;
        }
        if(!possible) { *complete=true; return 0; }
        for(int j=1;j<=ROOT_DEG;j++)
            if(!(possible & ((uint32_t)1<<(j%p)))) mask&=~((uint32_t)1<<j);
    }
    return mask;
}

/* An integer residue is an eigenvalue of multiplication by R. Use
   column Gershgorin discs with outward-rounded integer radii to
   enumerate every possible positive integer. If even one possible
   order exceeds ROOT_DEG we can still find a particular solution. */
static uint32_t candidates(const QPoly *r,const QPoly *s,bool *complete) {
    if(!r->d) {
        E c=r->c[0];
        if(den(c)!=1 || num(c)<=0) return 0;
        if(num(c)>ROOT_DEG) { *complete=false; return 0; }
        return (uint32_t)1<<num(c);
    }
    QPoly col=*r;
    uint32_t mask=0;
    for(int j=0;j<s->d;j++) {
        int64_t radius=0;
        for(int i=0;i<=col.d;i++) if(i!=j) {
            E c=col.c[i];
            int64_t n=num(c),d=den(c);
            radius+=((n<0?-n:n)+d-1)/d;
        }
        E c=qp_at(&col,j);
        int64_t n=num(c),d=den(c);
        int64_t lo=n/d+(n%d>0)-radius,hi=n/d-(n%d<0)+radius;
        if(hi>ROOT_DEG) *complete=false;
        for(int k=1;k<=ROOT_DEG;k++) if(lo<=k && k<=hi) mask|=(uint32_t)1<<k;
        if(j+1<s->d && !advance(&col,s)) { *complete=false; break; }
    }
    return sieve(r,s,mask,complete);
}
/* For the order m adjoin gcd(S,R-m)^m by lcm, not multiplication:
   an exceptional pole may already appear in the ordinary bound. */
static bool exceptions(Equation *e) {
    QPoly *r=e->work+2,*v=r+1,*g=r+2,*power=r+3,*factor=r+4;
    if(!residues(e,r)) return false;
    bool complete=true;
    int saved=mark();
    uint32_t mask=candidates(r,&e->simple,&complete);
    rewind_pool(saved);
    int remaining=e->simple.d;
    for(int m=1;m<=ROOT_DEG;m++) if(mask & ((uint32_t)1<<m)) {
        int before=mark();
        *v=*r;
        v->c[0]=sub(v->c[0],integer(m));
        if(op(v->c[0])!=NUM || !qp_gcd(g,&e->simple,v)) return false;
        if(!g->d) { rewind_pool(before); continue; }
        if(m*g->d>ROOT_DEG) return false;
        qp_set(power,one());
        for(int j=0;j<m;j++) if(!qp_mul(power,power,g)) return false;
        if(!qp_gcd(v,&e->L,power) || !qp_div(factor,power,v) ||
           !qp_mul(&e->L,&e->L,factor)) return false;
        remaining-=g->d;
    }
    return complete || !remaining;
}

/* At infinity let y~c x^n and deg b=d. If a grows or is constant,
   n=d-deg a. If a=O(x^-2), allow n=0 as well as d+1. For a~r/x
   the leading term may disappear at n=-r, including negative n. */
static int degree(const Equation *e,bool *complete) {
    int m=e->a.p.d-e->a.q.d,d=e->b.p.d-e->b.q.d;
    int n=d+1;
    if(qp_zero(&e->a.p) || m< -1) {
        if(n<0) n=0;
    } else if(m>=0) n=d-m;
    else {
        E r=e->a.p.c[e->a.p.d];
        int64_t exceptional=-(int64_t)num(r);
        if(den(r)==1 && exceptional>n) {
            if(exceptional+e->L.d>ROOT_DEG) *complete=false;
            else n=(int)exceptional;
        }
    }
    n+=e->L.d;
    if(n>ROOT_DEG) { *complete=false; return ROOT_DEG; }
    return n;
}

/* Put y=Y/L. Let S=D/gcd(D,L), V=L/gcd(D,L), H=L'/L reduced.
   Clear denominators in Y'+(A/B-H)Y=C V/S by M=lcm(B,S).
   Each factor of L occurs in B or S, hence den(H) divides M.
   Explicit division also checks this invariant. */
static bool equation(Equation *e,QPoly *M,QPoly *N,QPoly *P) {
    QPoly *B=&e->a.q,*D=&e->b.q;
    QPoly *g=e->work,*s=g+1,*v=g+2,*u=g+3,*w=g+4,*t=g+5;
    if(!qp_gcd(g,D,&e->L) || !qp_div(s,D,g) || !qp_div(v,&e->L,g) ||
       !qp_gcd(g,B,s) || !qp_div(u,s,g) || !qp_div(w,B,g) ||
       !qp_mul(M,B,u) || !qp_mul(N,&e->a.p,u) ||
       !qp_mul(t,&e->b.p,v) || !qp_mul(P,t,w)) return false;
    if(!e->L.d) return true;
    return qp_deriv(u,&e->L) && qp_gcd(g,&e->L,u) &&
           qp_div(s,&e->L,g) && qp_div(v,u,g) && qp_div(w,M,s) &&
           qp_mul(t,v,w) && qp_addmul(N,t,0,integer(-1));
}
static int solve(Equation *e,E x,E *out,bool complete) {
    int d=degree(e,&complete);
    if(d<0) return complete?2:0;
    QPoly *M=e->work+6,*N=M+1,*P=N+1;
    if(!equation(e,M,N,P)) return 0;
    int n=d+1,rows=n+(M->d>N->d?M->d:N->d);
    if(rows<=P->d) rows=P->d+1;
    E (*a)[n+1]=scratch(rows*(n+1)*sizeof(E));
    for(int i=0;i<rows;i++) {
        for(int j=0;j<n;j++) {
            E c=mul(integer(j),qp_at(M,i-j+1));
            if(op(c)!=NUM) return 0;
            a[i][j]=add(c,qp_at(N,i-j));
            if(op(a[i][j])!=NUM) return 0;
        }
        a[i][n]=qp_at(P,i);
    }
    QFrac *y=&e->b;
    int status=exact_solve(&a[0][0],rows,n,y->p.c);
    if(status!=1) return complete?status:0;
    while(d && isint(y->p.c[d],0)) d--;
    y->p.d=d;
    y->q=e->L;
    QFrac raw=*y;
    if(!qf_reduce(y)) *y=raw;
    *out=qf_expr(y,x);
    return 1;
}

int rational_rde(E a,E b,E x,E *sol) {
    int nodes=mark(),mem=scratch_mark(),status=0;
    Equation *e=scratch(sizeof *e);
    if(read_ratio(a,x,&e->a,true) && read_ratio(b,x,&e->b,false)) {
        if(qp_zero(&e->b.p)) { *sol=integer(0); status=1; }
        else if(finite_bound(e)) {
            int temp=scratch_mark();
            bool complete=!e->simple.d || exceptions(e);
            scratch_release(temp);
            status=solve(e,x,sol,complete);
        }
    }
    scratch_release(mem);
    if(status==1) *sol=retain_expr(nodes,*sol);
    else rewind_pool(nodes);
    return status;
}
