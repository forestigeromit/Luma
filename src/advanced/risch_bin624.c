/* Shorten indefinite real primitives. If Q=t^s (a t^(2n)+b t^n+c)
   and P=t^(s+n-1)(p+r t^n), then a logarithmic trace has differential
       (p+r u) du / (n (a u^2+b u+c)),  u=t^n.
   Check every exponent, including the cancelled t factor. No interval
   endpoints or independent constants can be substituted with this rule. */
#include "integrate.h"

#define Z integer(0)
static bool zero(E x) { return isint(x,0); }
static E sq(E x) { return cas_pow_int(x,2); }
static E twice(E x) { return cas_scale(2,x); }

/* For d=u+b/(2a), integrate 1/(d^2+w). The real logarithm has
   no artificial cut at d=0. A double pole has a rational primitive. */
static E phase(E d,E w,bool nonzero,E k) {
    if(zero(w)) return neg(divide(integer(1),d));
    int sign=cas_strict_sign(w);
    E pos=0,negv=0;
    if(sign>=0) {
        E z=unary(SQRT,w);
        pos=divide(unary(ATAN,divide(d,z)),z);
        if(sign) return pos;
    }
    E z=unary(SQRT,neg(w));
    negv=divide(cas_log_abs(divide(sub(d,z),add(d,z))),twice(z));
    if(sign<0) return negv;
    E y=piece(node(GT,w,Z),pos,negv);
    if(nonzero) return y;
    /* If the numerator vanishes with w, the coalesced rational
       term is identically zero. Avoid introducing 0 * (1/d). */
    bool vanish=k==w || (op(k)==NEG && left(k)==w) ||
        (op(k)==MUL && op(left(k))==NUM && right(k)==w);
    return piece(node(EQ,w,Z),vanish?Z:neg(divide(integer(1),d)),y);
}

/* If a high binomial orbit has a smaller period, use the exact
   substitution u=t^g and let the existing real orbit formula handle it.
   Only materialize reduced orders small enough for natural input. */
static E orbit(E p,E q,E t,int m) {
    E a=left(q),b=nth(q,m);
    if(op(a)!=NUM || op(b)!=NUM || zero(a) || zero(b)) return 0;
    int g=m,i=1;
    for(E u=p;u;u=right(u),i++) {
        if(op(left(u))!=NUM) return 0;
        if(!zero(left(u)))
            for(int k=i;k;) { int h=g%k; g=k; k=h; }
    }
    int n=m/g;
    if(n<3 || n>10 || g<2) return 0;
    for(E r=right(q);right(r);r=right(r)) if(!zero(left(r))) return 0;
    E *u=scratch(n*sizeof *u),*v=scratch((n+1)*sizeof *v);
    for(int j=0;j<n;j++) u[j]=v[j]=Z;
    v[0]=a; v[n]=b;
    i=1;
    for(;p;p=right(p),i++) if(!zero(left(p)))
        u[i/g-1]=divide(left(p),integer(g));
    while(n>1 && zero(u[n-1])) n--;
    return root_log_sum(list(u,n),list(v,m/g+1),cas_pow_int(t,g));
}

static E reduce(E f,E x,E nz1,E nz2) {
    E t=left(f),p=left(right(f)),q=right(right(f));
    if(op(p)!=LIST || op(q)!=LIST || op(left(q))==LIST ||
       !depends(t,x) || depends(p,x) || depends(q,x)) return 0;
    int s=zero(left(q)),m=length(q)-1-s;
    if(m<2 || m>512 || length(p)>s+m) return 0;
    if(!s && m>64) {
        E small=orbit(p,q,t,m);
        if(small) return small;
    }
    if(m%2) return 0;
    int n=m/2;
    if(n==1 && !contains_kind(q,VAR)) return 0;
    E a=Z,b=Z,c=Z,v=Z,r=Z;
    for(int j=-s;q;q=right(q),j++) {
        E h=left(q);
        if(!j) c=h;
        else if(j==n) b=h;
        else if(j==m) a=h;
        else if(!zero(h)) return 0;
    }
    if(zero(c) || zero(a) || (!cas_strict_sign(a) && a!=nz1 && a!=nz2)) return 0;
    for(int j=1-s;p;p=right(p),j++) {
        E h=left(p);
        if(j==n) v=h;
        else if(j==m) r=h;
        else if(!zero(h)) return 0;
    }
    E u=cas_pow_int(t,n),h=divide(b,twice(a)),d=add(u,h),w=sub(divide(c,a),sq(h));
    if(!cas_strict_sign(w) && !zero(w) && !contains_kind(w,VAR)) return 0;
    E den=cas_scale(n,a),k=divide(divide(cas_sub_mul(v,r,h),integer(n)),a),result=Z;
    if(!zero(r)) {
        E poly=cas_add_mul(c,u,cas_add_mul(b,a,u));
        result=mul(divide(r,twice(den)),cas_log_abs(poly));
    }
    if(!zero(k)) {
        bool regular=zero(b) && (c==nz1 || c==nz2);
        result=cas_add_mul(result,k,phase(d,w,regular,k));
    }
    return contains_kind(result,REAL)?0:result;
}

/* Only additive terms and parameter-only case splits permit a change
   of primitive constant. Retain both cases of every existing guard. */
static E visit(E f,E x,E nz1,E nz2,int depth) {
    if(!depth || !f || scratch_available()<3600) return f;
    int k=op(f);
    if(k==ROOTSUM) {
        CasCheckpoint saved=cas_checkpoint();
        E v=reduce(f,x,nz1,nz2);
        scratch_release(saved.mem);
        if(v) return retain_expr(saved.pool,v);
        rewind_pool(saved.pool);
        return f;
    }
    E a=left(f),b=right(f);
    if(k==PIECE && op(a)==EQ && zero(right(a)) && !depends(a,x)) {
        E u=visit(right(b),x,left(a),nz1,depth-1);
        return u==right(b)?f:piece(a,left(b),u);
    }
    if(k!=ADD && k!=SUB && k!=NEG && k!=MUL && k!=DIV) return f;
    E u=a,v=b;
    if(k==ADD || k==SUB || k==NEG || !depends(b,x)) u=visit(a,x,nz1,nz2,depth-1);
    if(k==ADD || k==SUB || (k==MUL && !depends(a,x))) v=visit(b,x,nz1,nz2,depth-1);
    return u==a && v==b?f:node(k,u,v);
}

E cas_degree_primitive624(E value,E x) {
    if(op(x)!=VAR || contains_kind(value,IMAG) || contains_kind(value,REAL) ||
       contains_kind(value,INF)) return value;
    return visit(value,x,0,0,14);
}

