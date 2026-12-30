/* GIII base differential field. The smaller fixed-degree routines run
   first. This fallback allocates only the degrees actually encountered.
   With Q=G*S, G=gcd(Q,Q'), write P/Q = (U/G)' + B/S. Multiplication
   by Q gives S U' - (S G'/G) U + G B = P. The last integral is a
   square-free logarithmic sum. All polynomial zero tests are exact. */
#include "qfield.h"

typedef struct { E *c; int d; } RPoly;
static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool zero(E a) { return isint(a,0); }
static bool exact(E a) { return op(a)==NUM; }
static bool coefficient(E a) { return exact(a) || op(a)==WIDE; }
static bool rational(RPoly a) {
    for(int i=0;i<=a.d;i++) if(!exact(a.c[i])) return false;
    return true;
}
static E at(RPoly a,int i) { return (i<0 || i>a.d)?z():a.c[i]; }
static void trim(RPoly *a) {
    while(a->d && zero(a->c[a->d])) a->d--;
}
static RPoly blank(int n) {
    E *p=scratch((n+1)*sizeof(E)),v=z();
    for(int i=0;i<=n;i++) p[i]=v;
    return (RPoly){p,n};
}
static RPoly copy(RPoly a) {
    RPoly b=blank(a.d);
    memcpy(b.c,a.c,(a.d+1)*sizeof(E));
    return b;
}
static RPoly derivative(RPoly a) {
    RPoly b=blank(a.d?a.d-1:0);
    for(int j=1;j<=a.d;j++) b.c[j-1]=cas_scale(j,a.c[j]);
    return b;
}
static bool divrem(RPoly *a,RPoly b,RPoly *q) {
    if(!exact(b.c[b.d]) || zero(b.c[b.d])) return false;
    if(q) *q=blank(a->d>b.d?a->d-b.d:0);
    for(int i=a->d-b.d;i>=0;i--) {
        tick();
        E v=divide(a->c[i+b.d],b.c[b.d]);
        if(!coefficient(v)) return false;
        if(q) q->c[i]=v;
        if(zero(v)) continue;
        for(int j=0;j<b.d;j++) if(!zero(b.c[j])) {
            E t=mul(v,b.c[j]);
            if(!coefficient(t)) return false;
            E w=sub(a->c[i+j],t);
            if(!coefficient(w)) return false;
            a->c[i+j]=w;
        }
        a->c[i+b.d]=z();
    }
    trim(a);
    return true;
}
static bool quotient(RPoly a,RPoly b,RPoly *q) {
    RPoly r=copy(a);
    return divrem(&r,b,q) && !r.d && zero(r.c[0]);
}
static bool monic(RPoly *a) {
    E d=a->c[a->d];
    if(zero(d) || !exact(d)) return false;
    if(isint(d,1)) return true;
    for(int i=0;i<=a->d;i++) {
        a->c[i]=divide(a->c[i],d);
        if(!exact(a->c[i])) return false;
    }
    return true;
}
static bool gcdpoly(RPoly a,RPoly b,RPoly *g) {
    a=copy(a); b=copy(b);
    for(;;) {
        if(!b.d && zero(b.c[0])) { *g=a; return monic(g); }
        if(!monic(&b) || !divrem(&a,b,NULL)) return false;
        RPoly t=a; a=b; b=t;
    }
}

/* A good-degree square-free image is sufficient. Unlucky reductions
   are inconclusive and fall through to exact characteristic-zero gcd.
   Prefix/suffix products clear all coefficient denominators in O(n). */
static bool square_image(const E *c,int n) {
    if(n<=ROOT_DEG) return squarefree_mod(c,n);
    enum { P=8191 };
    int *a=scratch(2*(n+1)*sizeof(int)),*b=a+n+1;
    int p=1;
    for(int i=0;i<=n;i++) {
        if(op(c[i])==WIDE) a[i]=p*(int)(num64(c[i])%P)%P;
        else {
            a[i]=p*(num(c[i])%P)%P;
            p=p*(den(c[i])%P)%P;
        }
    }
    if(!p || !a[n]) return false;
    p=1;
    for(int i=n;i>=0;i--) {
        a[i]=a[i]*p%P;
        if(op(c[i])!=WIDE) p=p*(den(c[i])%P)%P;
        if(i) b[i-1]=(i%P)*a[i]%P;
    }
    int d=n-1;
    while(d>=0 && !b[d]) d--;
    while(d>0) {
        for(int i=n;i>=d;i--) if(a[i]) {
            tick();
            int h=i-d;
            for(int j=0;j<i;j++) a[j]=(a[j]*b[d]-(j<h?0:a[i]*b[j-h]))%P;
        }
        n=d;
        do d--; while(d>=0 && !a[d]);
        int *t=a; a=b; b=t;
    }
    return d==0;
}
static bool square_test(RPoly q) {
    int mem=scratch_mark();
    bool ok=square_image(q.c,q.d);
    scratch_release(mem);
    return ok;
}
bool cas_squarefree(E *a,int n) {
    RPoly q={a,n},g;
    if(n<1 || zero(a[n])) return false;
    if(!rational(q)) {
        if(n<=ROOT_DEG) return false;
        for(int i=0;i<=n;i++) if(!coefficient(a[i])) return false;
        return square_test(q);
    }
    return square_test(q) || (gcdpoly(q,derivative(q),&g) && !g.d);
}

/* Express a fraction before expansion. Only integer powers are legal in
   the field. Constants such as parameters are allowed for polynomial
   integration but never silently treated as rational gcd coefficients. */
static bool split(E f,E x,E *p,E *q) {
    tick();
    if(f==x || !depends(f,x)) {
        if(op(f)==LIST || op(f)==INF || (op(f)>=EQ && op(f)<=NE)) return false;
        *p=f; *q=one(); return true;
    }
    int k=op(f);
    if(k<ADD || k>NEG) return false;
    E a,b,c,d;
    if(!split(left(f),x,&a,&b)) return false;
    if(k==NEG) { *p=neg(a); *q=b; return true; }
    if(k==POW) {
        E e=right(f);
        if(!exact(e) || den(e)!=1) return false;
        int j=num(e);
        if(j<0) { E t=a; a=b; b=t; j=-j; }
        if((size_t)j>scratch_available()/sizeof(E)) return false;
        *p=cas_pow_int(a,j); *q=cas_pow_int(b,j); return true;
    }
    if(!split(right(f),x,&c,&d)) return false;
    if(k==DIV) { E t=c; c=d; d=t; }
    if(k==DIV || k==MUL) { *p=mul(a,c); *q=mul(b,d); return true; }
    if(b==d) { *p=binary(k,a,c); *q=b; }
    else { *p=binary(k,mul(a,d),mul(b,c)); *q=mul(b,d); }
    return true;
}

static E expression(RPoly p,E x,bool integrate) {
    E bins[24]={0},result=0;
    for(int i=p.d;i>=0;i--) if(!zero(p.c[i])) {
        int j=i+integrate;
        E c=integrate?divide(p.c[i],integer(j)):p.c[i];
        if(integrate && op(c)==REAL && op(p.c[i])!=REAL)
            c=node(DIV,p.c[i],integer(j));
        E term=j?mul(c,cas_pow_int(x,j)):c;
        int k=0;
        while(bins[k]) { term=add(bins[k],term); bins[k++]=0; }
        bins[k]=term;
    }
    for(int i=0;i<24;i++) if(bins[i]) result=result?add(bins[i],result):bins[i];
    return result?result:z();
}
static E logs(RPoly p,RPoly q,E x) {
    trim(&p);
    if(!p.d && zero(p.c[0])) return z();
    if(!rational(p)) {
        for(int i=0;i<=p.d;i++) if(!coefficient(p.c[i])) return 0;
        return root_log_sum(list(p.c,p.d+1),list(q.c,q.d+1),x);
    }
    if(p.d+1==q.d) {
        RPoly d=derivative(q);
        E c=divide(p.c[p.d],d.c[d.d]);
        bool ok=exact(c) && rational(d);
        for(int i=0;i<=p.d && ok;i++) ok=mul(c,d.c[i])==p.c[i];
        if(ok) return mul(c,cas_log_abs(expression(q,x,false)));
    }
    if(q.d<=8) {
        E t=risch_base(divide(expression(p,x,false),expression(q,x,false)),x);
        if(t) return t;
    }
    return root_log_sum(list(p.c,p.d+1),list(q.c,q.d+1),x);
}
static E hermite(RPoly p,RPoly q,E x) {
    if(square_test(q)) return logs(p,q,x);
    RPoly g,s,v;
    if(!gcdpoly(q,derivative(q),&g)) return 0;
    if(!g.d) return logs(p,q,x);
    if(!quotient(q,g,&s)) return 0;
    /* S*G'/G = Q'/G - S'. Compute a polynomial quotient exactly. */
    if(!quotient(derivative(q),g,&v)) return 0;
    RPoly ds=derivative(s);
    for(int i=0;i<=v.d;i++) v.c[i]=sub(v.c[i],at(ds,i));
    if(!rational(v)) return 0;
    int n=q.d;
    if((size_t)n>scratch_available()/(n+1)/sizeof(E)/2) return 0;
    E (*eq)[n+1]=scratch(n*(n+1)*sizeof(E)),*y=scratch(n*sizeof(E));
    for(int i=0;i<n;i++) {
        tick();
        for(int j=0;j<g.d;j++) {
            E a=mul(integer(j),at(s,i-j+1));
            if(!exact(a)) return 0;
            eq[i][j]=sub(a,at(v,i-j));
            if(!exact(eq[i][j])) return 0;
        }
        for(int j=0;j<s.d;j++) eq[i][g.d+j]=at(g,i-j);
        eq[i][n]=at(p,i);
    }
    if(exact_solve(&eq[0][0],n,n,y)!=1) return 0;
    RPoly u={y,g.d-1},b={y+g.d,s.d-1};
    E head=divide(expression(u,x,false),expression(g,x,false));
    return add(head,logs(b,s,x));
}
/* A repeated square-free denominator Q^m need not be expanded. Keep
   just two Euclidean remainders and the coefficients of Q' in them.
   The coefficient vectors have degree at most deg Q - 1. */
static bool shift_add(RPoly *a,RPoly b,E c,int k) {
    if(zero(c)) return true;
    for(int i=0;i<=b.d;i++) if(!zero(b.c[i])) {
        E u=mul(c,b.c[i]);
        if(!coefficient(u)) return false;
        int j=i+k;
        while(a->d<j) a->c[++a->d]=z();
        if(!coefficient(a->c[j]=add(a->c[j],u))) return false;
    }
    trim(a);
    return true;
}
static bool inverse_derivative(RPoly q,RPoly dq,RPoly *out) {
    RPoly r=copy(q),s=copy(dq),u=blank(q.d),v=blank(q.d);
    u.d=v.d=0;
    v.c[0]=one();
    while(s.d) {
        while(r.d>=s.d) {
            tick();
            int k=r.d-s.d;
            E c=divide(neg(r.c[r.d]),s.c[s.d]);
            if(!exact(c) || v.d+k>q.d || !shift_add(&r,s,c,k) ||
               !shift_add(&u,v,c,k)) return false;
        }
        RPoly a=r;r=s;s=a;
        a=u;u=v;v=a;
    }
    if(zero(s.c[0])) return false;
    for(int j=0;j<=v.d;j++) if(!exact(v.c[j]=divide(v.c[j],s.c[0]))) return false;
    *out=v;
    return true;
}
static int64_t divisor(int64_t a,int64_t b) {
    if(b<0) b=-b;
    while(b) { int64_t t=a%b; a=b; b=t; }
    return a;
}
static bool integers_only(RPoly p) {
    for(int i=0;i<=p.d;i++) if(op(p.c[i])!=WIDE &&
          (!exact(p.c[i]) || den(p.c[i])!=1)) return false;
    return true;
}
/* With a monic integer Q, clearing the inverse denominator once lets
   the whole recurrence use integer operations, including 64-bit nodes. */
static E clear_inverse(RPoly inv) {
    int64_t d=1;
    for(int i=0;i<=inv.d;i++) {
        int t=den(inv.c[i]);
        d=d/divisor(d,t)*t;
        if(d>INT32_MAX) return 0;
    }
    E v=integer((int)d);
    for(int i=0;i<=inv.d;i++) inv.c[i]=mul(v,inv.c[i]);
    return v;
}
static E content(RPoly a) {
    int64_t g=0;
    for(int i=0;i<=a.d;i++) g=divisor(g,num64(a.c[i]));
    if(!g) return 0;
    if(num64(a.c[a.d])<0) g=-g;
    if(g!=1) for(int i=0;i<=a.d;i++) a.c[i]=integer64(num64(a.c[i])/g);
    return integer64(g);
}
/* Combine affine maps h+s*y in a balanced tree. Preserve an explicit
   product when merging two exact scales would round to double. */
static E exact_product(E a,E b) {
    if(zero(a) || zero(b)) return z();
    if(isint(a,1)) return b;
    if(isint(b,1)) return a;
    if(coefficient(a) && coefficient(b)) {
        E c=mul(a,b);
        if(coefficient(c)) return c;
    }
    return node(MUL,a,b);
}
static E compose(E *h,E *s,int n,E y) {
    while(n>1) {
        int j=0;
        for(int i=0;i<n;i+=2,j++) {
            tick();
            if(i+1==n) { h[j]=h[i]; s[j]=s[i]; }
            else {
                h[j]=add(h[i+1],exact_product(s[i+1],h[i]));
                s[j]=exact_product(s[i+1],s[i]);
            }
        }
        n=j;
    }
    return add(*h,exact_product(*s,y));
}
/* For Q=a*x^d+b the powers x^j do not mix. Reducing them separately
   avoids forcing unrelated rational scales into a common numerator.
   d*k*b I(j,k+1) = x^(j+1)/Q^k + (d*k-j-1) I(j,k). */
static E binomial_block(RPoly p,RPoly q,E base,E x,int m) {
    if(p.d>=q.d || zero(q.c[0])) return 0;
    for(int i=1;i<q.d;i++) if(!zero(q.c[i])) return 0;
    E *h=scratch(2*m*sizeof(E)),*s=h+m,*parts=scratch((p.d+1)*sizeof(E));
    int count=0;
    for(int i=0;i<=p.d;i++) if(!zero(p.c[i])) {
        int mem=scratch_mark();
        RPoly a=blank(i);
        a.c[i]=one();
        E y=logs(a,q,x),power_x=cas_pow_int(x,i+1);
        if(!y) return 0;
        for(int k=1;k<m;k++) {
            tick();
            int64_t d=(int64_t)q.d*k;
            E den=exact_product(integer64(d),q.c[0]);
            h[k-1]=divide(power_x,mul(den,cas_pow_int(base,k)));
            E b=integer64(d-i-1);
            E r=divide(b,den);
            s[k-1]=op(r)==REAL?node(DIV,b,den):r;
        }
        parts[count++]=exact_product(p.c[i],compose(h,s,m-1,y));
        scratch_release(mem);
    }
    while(count>1) {
        int n=0;
        for(int i=0;i<count;i+=2) parts[n++]=i+1<count?add(parts[i],parts[i+1]):parts[i];
        count=n;
    }
    return count?parts[0]:z();
}
/* For k=m-1 take U=-P/Q' mod Q. Then
      k P/Q^(k+1) = (U/Q^k)' + (k(P+U Q')/Q-U') / Q^k .
   Normalize the new numerator before each step. The scale remains
   outside the next integral, so its denominators do not accumulate. */
static E lower_power(RPoly p,RPoly q,E base,E x,int m) {
    if(!q.d || !rational(q) || !rational(p) ||
       (size_t)m>scratch_available()/(2*sizeof(E))) return 0;
    RPoly inv,dq=derivative(q);
    if(!rational(dq)) return 0;
    if(p.d==dq.d) {
        E ratio=divide(p.c[p.d],dq.c[p.d]);
        bool matches=exact(ratio);
        for(int i=0;matches && i<=p.d;i++) matches=p.c[i]==mul(ratio,dq.c[i]);
        if(matches) {
            E k=integer(m-1);
            return divide(neg(ratio),mul(k,power(base,k)));
        }
    }
    E direct=binomial_block(p,q,base,x,m);
    if(direct) return direct;
    if(!inverse_derivative(q,dq,&inv)) return 0;
    bool integral=isint(q.c[q.d],1) && integers_only(p) && integers_only(q);
    E scale=integral?clear_inverse(inv):one();
    if(!scale) return 0;
    E *heads=scratch(2*m*sizeof(E)),*scales=heads+m;
    int bound=p.d>2*q.d?p.d:2*q.d;
    RPoly next=blank(bound);
    int last=1;
    for(int k=m-1;k>0;k--) {
        int mem=scratch_mark();
        RPoly r=copy(p),u=blank(2*q.d),a=blank(bound),b;
        u.d=a.d=0;
        if(!divrem(&r,q,NULL)) return 0;
        for(int i=0;i<=r.d;i++) if(!zero(r.c[i]) &&
            !shift_add(&u,inv,neg(r.c[i]),i)) return 0;
        if(!divrem(&u,q,NULL) || !shift_add(&a,p,scale,0)) return 0;
        for(int i=0;i<=u.d;i++) if(!zero(u.c[i]) &&
            !shift_add(&a,dq,u.c[i],i)) return 0;
        if(!divrem(&a,q,&b) || a.d || !zero(a.c[0])) return 0;
        E j=integer(k),denom=mul(scale,j);
        heads[k]=divide(expression(u,x,false),mul(denom,power(base,j)));
        next.d=0; next.c[0]=z();
        RPoly du=derivative(u);
        if(!(integral?integers_only(du):rational(du)) || !shift_add(&next,b,j,0) ||
           !shift_add(&next,du,integer(-1),0)) return 0;
        if(!next.d && zero(next.c[0])) {
            scales[k]=z(); last=k;
            scratch_release(mem);
            break;
        }
        E lead=integral?content(next):next.c[next.d];
        if(!lead || (!integral && !monic(&next))) return 0;
        scales[k]=divide(lead,denom);
        if(!coefficient(scales[k])) scales[k]=node(DIV,lead,denom);
        p=next;
        scratch_release(mem);
    }
    E y=z();
    if(!zero(scales[last])) {
        RPoly polynomial;
        if(!divrem(&p,q,&polynomial)) return 0;
        E l=logs(p,q,x);
        if(!l) return 0;
        y=add(expression(polynomial,x,true),l);
    }
    return compose(heads+last,scales+last,m-last,y);
}
/* Solve A R' - k B R = P from highest degree to lowest, consuming
   the caller's copy of P.  Here deg B = deg A - 1.  For the direct
   reduction the pivots are proportional to j-(m-1)deg Q.  For the
   repeated-root reduction they are proportional to j+deg A-m deg Q.
   A zero pivot at a smaller multiplicity may signal a logarithm.
   Decline it here.  The low-degree residual must vanish identically. */
static E rational_head(RPoly p,RPoly q,RPoly dq,int k,E x) {
    if(p.d<dq.d) return 0;
    RPoly r=blank(p.d-dq.d);
    E lead=cas_scale(k,dq.c[dq.d]);
    for(int j=r.d;j>=0;j--) {
        if(j+dq.d>p.d) continue;
        E pivot=sub(cas_scale(j,q.c[q.d]),lead);
        if(!coefficient(pivot) || zero(pivot)) return 0;
        E c=r.c[j]=divide(p.c[j+dq.d],pivot);
        if(!coefficient(c) || (j && !shift_add(&p,q,cas_scale(-j,c),j-1)) ||
           !shift_add(&p,dq,cas_scale(k,c),j)) return 0;
    }
    if(p.d || !zero(p.c[0])) return 0;
    return expression(r,x,false);
}
static E power_series753(RPoly s,RPoly q,E u,int64_t m) {
    E y=z();
    while(s.d || !zero(s.c[0])) {
        RPoly next;
        if(!divrem(&s,q,&next) || s.d) return 0;
        E c=s.c[0];
        m--;
        if(!m) y=cas_add_mul(y,c,cas_log_abs(u));
        else if(!zero(c)) {
            E n=integer64(m),d=mul(n,power(u,n));
            y=zero(y) || num64(c)<0?add(y,divide(neg(c),d)):sub(y,divide(c,d));
        }
        s=next;
    }
    return y;
}
/* The power-substitution caller checked the contracted polynomial
   orders and the repeated factor's positive integral multiplicity. */
E risch_power748(E a,E b,E x,bool definite,bool early) {
    RPoly p,q;
    p.c=cas_dense_poly(a,x,&p.d);
    q.c=cas_dense_poly(left(b),x,&q.d);
    int m=num(right(b));
    if(m<=ROOT_DEG && !early) return lower_power(p,q,left(b),x,m);
    /* P = Q' S(Q). Divide by Q' exactly, then read the coefficients
       of S in ascending order as constant remainders modulo Q.
       Work is bounded by deg(P), independently of the multiplicity. */
    if(!q.d || !rational(q)) return 0;
    for(int i=0;i<=p.d;i++) if(!coefficient(p.c[i])) return 0;
    RPoly s,dq=derivative(q);
    int k=m-1;
    /* At finite endpoints, combine powers of the common denominator
       before taking their difference. The degree check excludes a
       vanishing pivot and a logarithmic term. */
    if(definite && (q.d>1 || p.d<k)) {
        CasCheckpoint cp=cas_checkpoint();
        E r=rational_head(copy(p),q,dq,k,x);
        if(r) return divide(r,cas_pow_int(left(b),k));
        cas_rewind(cp.mem,cp.pool);
    }
    if(quotient(p,dq,&s)) {
        E y=power_series753(s,q,left(b),m);
        if(y) return y;
    }
    if(q.d<2) return 0;
    E r=definite?0:rational_head(copy(p),q,dq,k,x),extra=one();
    if(!r) {
        /* With G=gcd(Q,Q'), A=Q/G and B=Q'/G, the complete
           denominator for a rational primitive is G Q^(m-1).
           Differentiating A R/Q^m gives [A R'+(A'-mB) R]/Q^m. */
        if(!rational(dq) || square_test(q)) return 0;
        /* The degree is already bounded by ROOT_DEG. Reuse the exact
           small-polynomial GCD, which can also recover large intermediate
           coefficients and checks the result by exact division. */
        QPoly *factor=scratch(2*sizeof *factor);
        factor[0].d=q.d; factor[1].d=dq.d;
        memcpy(factor[0].c,q.c,(q.d+1)*sizeof(E));
        memcpy(factor[1].c,dq.c,(dq.d+1)*sizeof(E));
        if(!qp_gcd(factor,factor,factor+1) || !factor->d) return 0;
        RPoly g={factor->c,factor->d},u,v;
        if(!monic(&g) || !quotient(q,g,&u) || !quotient(dq,g,&v)) return 0;
        if(u.d==1) {
            /* Q=c(t-a)^d: reduce directly in t-a, without combining
               adjacent large integer denominators. */
            E c=u.c[1];
            if(!monic(&u)) return 0;
            E y=power_series753(p,u,expression(u,x,false),(int64_t)q.d*m);
            return y?divide(y,cas_pow_int(c,m)):0;
        }
        RPoly w=derivative(u);
        if(!shift_add(&w,v,integer(-k-1),0)) return 0;
        r=rational_head(p,u,w,-1,x);
        if(!r) return 0;
        if(definite) return divide(mul(expression(u,x,false),r),b);
        /* G is monic and has degree at most 30.  Descending signed
           terms stay identical on linear re-entry, including -1-x. */
        extra=qp_expr(factor,x);
    }
    return divide(r,mul(extra,cas_pow_int(left(b),k)));
}
static E repeated_power(RPoly p,E b,E x,bool large) {
    if(op(b)!=POW || !exact(right(b)) || den(right(b))!=1 || num(right(b))<2) return 0;
    RPoly q;
    int m=num(right(b));
    q.c=cas_dense_poly(left(b),x,&q.d);
    if(q.d<3 || ((int64_t)m*q.d>=64)!=large) return 0;
    return lower_power(p,q,left(b),x,m);
}
/* P/(t^m Q), Q(0)!=0. Divide from the low end, thereby
   computing U=P/Q mod t^m and B=(P-U*Q)/t^m in a single array.
   Integrate U/t^m directly; the remaining proper fraction B/Q
   has no pole at zero. Keeping the pole separate avoids the
   coefficient growth of the full Hermite linear system. */
static E origin(RPoly p,RPoly q,E t) {
    int m=0;
    while(m<q.d && zero(q.c[m])) m++;
    if(m<2 || m==q.d || (size_t)q.d>scratch_available()/sizeof(E)) return 0;
    E *v=scratch(q.d*sizeof(E));
    for(int j=0;j<q.d;j++) v[j]=at(p,j);
    q.c+=m; q.d-=m;
    E y=z();
    for(int j=0;j<m;j++) {
        tick();
        if(zero(v[j])) continue;
        E c=divide(v[j],q.c[0]);
        if(!exact(c)) return 0;
        for(int i=1;i<=q.d;i++) if(!zero(q.c[i])) {
            E a=mul(c,q.c[i]);
            if(!exact(a) || !exact(v[j+i]=sub(v[j+i],a))) return 0;
        }
        int n=m-j-1;
        if(!n) y=cas_add_mul(y,c,cas_log_abs(t));
        else {
            E a=divide(c,integer(n));
            if(!exact(a)) return 0;
            E h=cas_pow_int(t,n);
            y=num(a)<0?add(y,divide(neg(a),h)):sub(y,divide(a,h));
        }
    }
    RPoly b={v+m,q.d-1};
    trim(&b);
    if(!b.d && zero(b.c[0])) return y;
    E tail=hermite(b,q,t);
    return tail?add(y,tail):0;
}
static E reduce_fraction(E f,E x,bool local) {
    E a,b;
    if(!split(f,x,&a,&b)) return 0;
    RPoly p,q;
    p.c=cas_dense_poly(a,x,&p.d);
    if(!local && op(b)==POW) {
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        E y=repeated_power(p,b,x,true);
        scratch_release(mem);
        if(y) return y;
        rewind_pool(saved);
    }
    q.c=cas_dense_poly(b,x,&q.d);
    if(local && (q.d<3 || !zero(q.c[0]) || !zero(q.c[1]))) return 0;
    if(!q.d) return divide(expression(p,x,true),q.c[0]);
    if(!rational(p) || !rational(q)) {
        if(local) return 0;
        E y=0;
        if(q.d==1 && !p.d)
            y=mul(divide(p.c[0],q.c[1]),cas_log_abs(b));
        E at_zero=0;
        if(q.d>=3) y=cas_simple_parameters(p.c,p.d,q.c,q.d,x,&at_zero);
        if(y && at_zero) {
            if(!cas_strict_sign(q.c[q.d]))
                return piece(node(EQ,at_zero,z()),divide(expression(p,x,true),q.c[0]),y);
            /* If the constant term vanishes the simple roots coalesce.
               Integrate P/(a*x^n) as a finite Laurent polynomial. */
            E h=z();
            for(int i=0;i<=p.d;i++) if(!zero(p.c[i])) {
                int j=q.d-1-i;
                E c=divide(p.c[i],q.c[q.d]);
                if(!j) h=cas_add_mul(h,c,cas_log_abs(x));
                else h=sub(h,divide(c,cas_scale(j,cas_pow_int(x,j))));
            }
            return piece(node(EQ,at_zero,z()),h,y);
        }
        if(y && isnan(numeric(q.c[q.d],0,0)) && !zero(q.c[0])) {
            for(int j=1;j<q.d;j++) if(!zero(q.c[j])) return y;
            return piece(node(EQ,q.c[q.d],z()),divide(expression(p,x,true),q.c[0]),y);
        }
        return y;
    }
    if(q.d==1 && !p.d) return mul(divide(p.c[0],q.c[1]),cas_log_abs(b));
    RPoly t,original=p;
    if(!local && op(b)==POW) original=copy(p);
    if(!divrem(&p,q,&t)) return 0;
    E head=expression(t,x,true);
    if(!p.d && zero(p.c[0])) return head;
    E tail=local?origin(p,q,x):hermite(p,q,x);
    if(!tail && !local && op(b)==POW) return repeated_power(original,b,x,false);
    return tail?add(head,tail):0;
}

E risch_rational_extra(E f,E x) { return reduce_fraction(f,x,false); }
E risch_origin617(E f,E x) { return reduce_fraction(f,x,true); }
