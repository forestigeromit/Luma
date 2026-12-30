/* Real logarithmic traces over a polynomial map. Let U be monic,
   Q=R(U) and P=U' V(U). At every preimage of a simple root z of R
   the residue is V(z)/R'(z). Multiplying t-r over that fibre gives
   U(t)-z with no scale factor. For nonreal z the log branches agree
   along the entire real line by continuation from positive infinity.
   For real z the paired real parts add to ln|U(t)-z|. */
#include "qfield.h"
#define O integer(1)
#define Z integer(0)
extern E cas_orbit627(E,E,E);
extern E cas_orbit621(E,E,int,E);
extern E cas_split_log621(E,E,E);
extern E cas_real_ring71(E,E,int,int,const E *,int,int,E,E);

static bool limited(E y,int *budget,int depth) {
    if(!y) return true;
    if(depth>58 || --*budget<0) return false;
    int k=op(y);
    if(k==REAL || k==INF || k==IMAG || k==ROOTSUM || k==ALG_ROOT) return false;
    return k<ADD || (limited(left(y),budget,depth+1) && limited(right(y),budget,depth+1));
}
static int sign(E x) {
    int c=cas_exact_num(x);
    return (c>0)-(c<0);
}
static bool zero(E a) { return isint(a,0); }

/* The two real roots of y^2+h y+c have opposite derivative signs.
   Obtain the smaller magnitude by the product identity, avoiding
   cancellation in the displayed expression near an unbalanced pair. */
static E real_pair(const QPoly *p,E h,E c,int m,int shift,E t) {
    E disc=sub(cas_pow_int(h,2),cas_scale(4,c));
    if(!sign(c) || !sign(h) || sign(disc)<=0) return 0;
    E w=unary(SQRT,disc);
    int s=-sign(h);
    E big=mul(rat(1,2),add(unary(ABS,h),w));
    E a=cas_scale(s,big),b=cas_scale(s*sign(c),divide(unary(ABS,c),big));
    E u=cas_real_ring71(t,a,s,m,p->c,p->d+1,shift,0,0);
    if(!u) return 0;
    E v=cas_real_ring71(t,b,s*sign(c),m,p->c,p->d+1,shift,0,0);
    return v?divide(s>0?sub(u,v):sub(v,u),w):0;
}

static bool read_poly(QPoly *v,E row) {
    v->d=length(row)-1;
    if(v->d<0 || v->d>ROOT_DEG) return false;
    for(int i=0;i<=v->d;i++,row=right(row)) {
        E c=left(row);
        if(op(c)!=NUM) return false;
        v->c[i]=c;
    }
    while(v->d && zero(v->c[v->d])) v->d--;
    return true;
}
static E sparse_pair(const QPoly *p,E q,E t) {
    E row=left(q),index=right(q);
    if(length(q)!=2 || length(row)!=4 || length(left(index))!=1) return 0;
    int64_t n=num64(left(row)),s=num64(left(left(index)));
    if(n<6 || n>INT32_MAX || n%2 || num64(nth(row,1))!=n/2 ||
       s<0 || s>=n || p->d>=n-s) return 0;
    return real_pair(p,nth(row,2),nth(row,3),n/2,s,t);
}

/* Triangular shift P(y-a) in place. Both numerator and denominator
   must stay rational, including intermediate coefficients. */
static bool translate(QPoly *p,E a) {
    for(int i=p->d-1;i>=0;i--) {
        tick();
        for(int j=i;j<p->d;j++) {
            E c=cas_sub_mul(p->c[j],a,p->c[j+1]);
            if(op(c)!=NUM) return false;
            p->c[j]=c;
        }
    }
    return true;
}

/* Read a polynomial in U by Euclidean division, accepting constant
   remainders only. This verifies the whole proposed decomposition. */
static bool collect(QPoly *out,const QPoly *p,const QPoly *u) {
    QPoly r=*p,b;
    if(r.d%u->d) return false;
    out->d=r.d/u->d;
    for(int j=0;j<=out->d;j++) {
        if(!qp_divrem(&r,u,&b) || r.d) return false;
        out->c[j]=r.c[0];
        r=b;
    }
    return qp_zero(&r);
}
bool cas_poly_pull711(const QFrac *f,int m,QPoly *u,QFrac *g) {
    int n=f->q.d,d=n/m;
    /* The first m reversed coefficients of Q equal those of U^d.
       Equate coefficients of U Q' = d U' Q in that truncated ring.
       The additive constant of U is absorbed into R. */
    u->d=m;
    u->c[m]=O; u->c[0]=Z;
    for(int k=1;k<m;k++) {
        E a=cas_scale(k,f->q.c[n-k]);
        for(int j=1;j<k;j++) {
            E b=mul(u->c[m-j],f->q.c[n-k+j]);
            a=cas_add_mul(a,integer(k-(d+1)*j),b);
        }
        if(op(a)!=NUM) return false;
        u->c[m-k]=divide(a,integer(d*k));
        if(op(u->c[m-k])!=NUM) return false;
    }
    QPoly du,v;
    return qp_deriv(&du,u) && qp_div(&v,&f->p,&du) &&
           collect(&g->p,&v,u) && collect(&g->q,&f->q,u);
}
/* For Q=A(t+h)^n+B(t+k)^n the reversed coefficients divided
   by binom(n,j) are A h^j+B k^j. Determine h+k and h*k from
   three moments and verify the recurrence through the constant.
   Use y=(t+h)/(t+k) only to compute the residues. Mapping each pole
   back before taking logarithms avoids a spurious cut at t=-k. */
static E two_centres(const QFrac *f,E t) {
    int n=f->q.d;
    if(n>14) return 0;
    E v[15];
    v[0]=O;
    int bin=1;
    for(int i=1;i<=n;i++) {
        bin=bin*(n+1-i)/i;
        v[i]=divide(f->q.c[n-i],integer(bin));
        if(op(v[i])!=NUM) return 0;
    }
    E a=cas_sub_mul(v[2],v[1],v[1]);
    if(!sign(a)) return 0;
    E s=divide(cas_sub_mul(v[3],v[1],v[2]),a),d=sub(mul(s,v[1]),v[2]);
    if(op(s)!=NUM || op(d)!=NUM) return 0;
    for(int i=4;i<=n;i++) {
        E u=cas_sub_mul(mul(s,v[i-1]),d,v[i-2]);
        if(op(u)!=NUM || u!=v[i]) return 0;
    }
    E disc=cas_sub_mul(cas_pow_int(s,2),integer(4),d);
    if(sign(disc)<=0) return 0;
    E gap=unary(SQRT,disc);
    if(op(gap)!=NUM) return 0;
    E h=mul(rat(1,2),sub(s,gap)),k=mul(rat(1,2),add(s,gap));
    E lead=sub(k,v[1]);
    if(!sign(lead) || op(h)!=NUM || op(k)!=NUM) return 0;
    E lambda=divide(sub(h,v[1]),lead);
    if(!sign(lambda) || isint(lambda,1)) return 0;
    /* In the new variable the numerator is
       (1-y)^(n-2) P((ky-h)/(1-y)) / ((k-v1) (k-h)^(n-2)). */
    QPoly p,b,l={1,{neg(h),k}},r={1,{O,integer(-1)}};
    /* Separate the residue at infinity first. This avoids introducing
       a denominator 1-y for a numerator of degree n-1. */
    QPoly lower=f->p;
    E log=Z;
    if(lower.d==n-1) {
        E w=divide(lower.c[n-1],integer(n));
        if(op(w)!=NUM || !qp_deriv(&b,&f->q) || !qp_addmul(&lower,&b,0,neg(w))) return 0;
        log=mul(w,cas_log_abs(qp_expr(&f->q,t)));
        if(qp_zero(&lower)) return log;
    }
    qp_set(&p,Z);
    for(int j=0;j<=lower.d;j++) if(!zero(lower.c[j])) {
        tick();
        qp_set(&b,lower.c[j]);
        for(int i=0;i<n-2;i++) if(!qp_mul(&b,&b,i<j?&l:&r)) return 0;
        if(!qp_addmul(&p,&b,0,O)) return 0;
    }
    E scale=mul(lead,cas_pow_int(gap,n-2));
    if(!sign(scale)) return 0;
    E y=cas_real_ring71(t,lambda,sign(lambda),n,p.c,p.d+1,0,gap,k);
    return y?add(log,divide(y,scale)):0;
}

enum { ORIGINAL, SHIFTED, COMPOSED };
static E solve(const QFrac *f,E t,int depth,int mode) {
    if(depth>4 || scratch_available()<3600) return 0;
    int n=f->q.d;
    if(n<5) return cas_split_log621(list(f->p.c,f->p.d+1),list(f->q.c,n+1),t);
    E c=f->q.c[0],h=Z;
    bool quadratic=true;
    for(int j=1;j<n;j++) if(!zero(f->q.c[j])) {
        if(2*j!=n) { quadratic=false; break; }
        h=f->q.c[j];
    }
    if(quadratic && !zero(c)) {
        if(mode==ORIGINAL) {
            if(n<=12 || zero(h)) return 0;
            return real_pair(&f->p,h,c,n/2,0,t);
        }
        if(zero(h)) return cas_real_ring71(t,neg(c),-sign(c),n,f->p.c,f->p.d+1,0,0,0);
        E y=real_pair(&f->p,h,c,n/2,0,t);
        if(y) return y;
        return cas_orbit627(list(f->p.c,f->p.d+1),list(f->q.c,n+1),t);
    }
    if(mode==SHIFTED) return 0;
    if(!zero(f->q.c[n-1])) {
        CasCheckpoint cut=cas_checkpoint();
        E a=divide(f->q.c[n-1],integer(n));
        QFrac *g=scratch_try(sizeof *g);
        if(g && op(a)==NUM) {
            *g=*f;
            if(translate(&g->q,a) && translate(&g->p,a)) {
                E y=solve(g,add(t,a),depth+1,SHIFTED);
                if(y) return y;
            }
        }
        cas_rewind(cut.mem,cut.pool);
    }
    for(int m=n;m>=2;m--) if(!(n%m) && !((f->p.d+1)%m)) {
        CasCheckpoint cut=cas_checkpoint();
        QFrac *g=scratch_try(sizeof *g);
        QPoly *u=scratch_try(sizeof *u);
        if(g && u && cas_poly_pull711(f,m,u,g)) {
            E y=solve(g,qp_expr(u,t),depth+1,COMPOSED);
            if(y) return y;
        }
        cas_rewind(cut.mem,cut.pool);
    }
    E pair=two_centres(f,t);
    if(pair) return pair;
    if(mode==COMPOSED && n<=12) {
        E p=list(f->p.c,f->p.d+1),q=list(f->q.c,n+1);
        E y=cas_orbit621(p,q,n,t);
        return y?y:cas_split_log621(p,q,t);
    }
    return 0;
}
/* Dense traces can be much wider than the rational polynomial
   workspace. Recognize two real orbits in a single scan. */
static E wide_pair(QPoly *p,E q,E t) {
    int n=length(q)-1;
    if(n%2 || n<=ROOT_DEG || p->d>=n) return 0;
    E h=Z,c=left(q);
    for(int i=1;i<=n;i++) {
        if(!(i&63)) tick();
        q=right(q);
        if(i==n) break;
        if(2*i==n) h=left(q);
        else if(!zero(left(q))) return 0;
    }
    E k=left(q);
    if(!sign(k) || !sign(c) || !sign(h)) return 0;
    if(!qp_scale(p,divide(O,k))) return 0;
    return real_pair(p,divide(h,k),divide(c,k),n/2,0,t);
}
E cas_pull_trace71(E p,E q,E t) {
    if(scratch_available()<5100) return 0;
    QFrac f;
    if(!read_poly(&f.p,p) || qp_zero(&f.p)) return 0;
    E y;
    if(op(left(q))==LIST) y=sparse_pair(&f.p,q,t);
    else if(length(q)>ROOT_DEG+1) y=wide_pair(&f.p,q,t);
    else {
        if(!read_poly(&f.q,q) || f.q.d<5 || f.p.d>=f.q.d) return 0;
        E v=divide(O,f.q.c[f.q.d]);
        if(op(v)!=NUM || !qp_scale(&f.p,v) || !qp_scale(&f.q,v)) return 0;
        y=solve(&f,t,0,ORIGINAL);
    }
    int budget=2300;
    return y && limited(y,&budget,0)?y:0;
}
