/* High derivatives with a finite set of coefficients. No division by
   a frequency, exponential rate or quadratic discriminant is needed. */
#include "integrate.h"

extern E cas_logpower710(E logarithm,int m,int p,int n);
static E one(void) { return integer(1); }
static E zero(void) { return integer(0); }
static E fact(int n) { return unary(FACT,integer(n)); }
static E sq(E v) { return power(v,integer(2)); }
static bool integer_arg(E c) { return cas_exact_den(c)==1; }
static E product(E a,E b) {
    E v=mul(a,b);
    if((op(v)==REAL || (op(v)==MUL && op(left(v))==REAL)) && op(a)!=REAL && op(b)!=REAL) return node(MUL,a,b);
    return v;
}
static E sum(E a,E b) {
    E v=add(a,b);
    if(op(v)==REAL && op(a)!=REAL && op(b)!=REAL) return node(ADD,a,b);
    return v;
}
static E choose(int n,int k) {
    if(k>n-k) k=n-k;
    int64_t c=1;
    for(int i=1;i<=k;i++) {
        int a=n-i+1,b=i;
        while(b) { int t=a%b;a=b;b=t; }
        c/=i/a;
        if(__builtin_mul_overflow(c,(int64_t)((n-i+1)/a),&c))
            return node(DIV,fact(n),product(fact(k),fact(n-k)));
    }
    return integer64(c);
}
static E slope(E u,E x) {
    return polynomial_order(u,x)==1?diff(u,x):0;
}
static E falling(int m,int n) {
    if(m>=0 && m<n) return zero();
    if(m==n) return fact(n);
    if(m>=0 && n<=20) {
        int64_t c=1;
        int i=0;
        while(i<n && !__builtin_mul_overflow(c,(int64_t)(m-i),&c)) i++;
        if(i==n) return integer64(c);
    }
    if(m>=0 && m<=2000) return product(choose(m,n),fact(n));
    if(m<0 && m>-2000) {
        E c=product(choose(n-m-1,n),fact(n));
        return n&1?neg(c):c;
    }
    return 0;
}

typedef struct { E base,log,c,alpha; int m,p; } Form;
static bool collect(Form *t,E f,E x,int side,int depth) {
    if(depth>12) return false;
    tick();
    if(!depends(f,x)) {
        t->c=side<0?divide(t->c,f):product(t->c,f);
        return true;
    }
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==NEG) { t->c=neg(t->c);return collect(t,a,x,side,depth+1); }
    if(k==MUL || k==DIV)
        return collect(t,a,x,side,depth+1) && collect(t,b,x,k==DIV?-side:side,depth+1);
    int m=side;
    if(k==POW && integer_arg(b)) {
        if(num(b)<-2000 || num(b)>2000) return false;
        m*=num(b);f=a;
    } else if(k==SQRT || (k==POW && !depends(b,x) && op(a)!=LOG)) {
        if(t->alpha) return false;
        t->alpha=k==SQRT?rat(1,2):b;
        if(side<0) t->alpha=neg(t->alpha);
        m=0; f=a;
    }
    if(op(f)==LOG) {
        if(m<=0 || m>24 || (t->log && t->log!=f)) return false;
        t->log=f;t->p+=m;
        f=left(f);
        if(op(f)==ABS) { if(contains_kind(f,IMAG)) return false; f=left(f); }
    } else t->m+=m;
    if(t->base && t->base!=f) return false;
    t->base=f;
    return true;
}
/* Coefficients through z^p in product_j (alpha-j+z).
   Splitting the product keeps the expression shallow and never
   divides by a possibly vanishing factor at integral alpha. */
static bool shifted(E *out,E alpha,int lo,int n,int p) {
    if(n==1) {
        out[0]=sub(alpha,integer(lo));
        if(p) out[1]=one();
        return true;
    }
    int h=n/2,mem=scratch_mark();
    E *b=scratch_try((p+1)*sizeof(E));
    if(!b || !shifted(out,alpha,lo,h,p) || !shifted(b,alpha,lo+h,n-h,p)) return false;
    for(int j=p<n?p:n;j>=0;j--) {
        E c=zero();
        for(int i=0;i<=j;i++) if(i<=h && j-i<=n-h)
            c=sum(c,product(out[i],b[j-i]));
        out[j]=c;
    }
    scratch_release(mem);
    return true;
}
static E parameter(Form *t,E a,int n) {
    if(t->p>3 || n>80 || (t->p>1 && n>48) || (!t->p && op(t->alpha)!=NUM)) return 0;
    E v[4],s=zero(),alpha=sum(t->alpha,integer(t->m));
    if(!shifted(v,alpha,0,n,t->p)) return 0;
    for(int i=0;i<=t->p;i++) {
        if(i) s=product(s,t->log);
        s=sum(s,product(falling(t->p,i),v[i]));
    }
    E scale=product(t->c,cas_pow_int(a,n));
    return product(product(scale,s),power(t->base,sub(alpha,integer(n))));
}
static E power_log(E f,E x,int n) {
    Form t={.c=one()};
    if(!collect(&t,f,x,1,0) || !t.base) return 0;
    E a=slope(t.base,x);
    if(!a) return 0;
    if(t.alpha) return parameter(&t,a,n);
    E v=0;
    if(!t.p) v=falling(t.m,n);
    else if(t.p==1 && t.m>=0 && n>t.m) {
        v=product(fact(t.m),fact(n-1-t.m));
        if((n-t.m-1)&1) v=neg(v);
    } else v=cas_logpower710(t.log,t.m,t.p,n);
    if(!v || isint(v,0)) return v;
    v=product(product(t.c,cas_pow_int(a,n)),v);
    int d=t.m-n;
    return d<0?divide(v,cas_pow_int(t.base,-d)):product(v,cas_pow_int(t.base,d));
}

/* Large alternating binomial sums can lose many digits when
   coefficients become approximate after substituting a point.
   Binary powering in the real basis 1,r (r^2=d) avoids that sum. */
static void pair_power(E t,E d,int n,E *re,E *im) {
    E a=t,b=one();
    int bit=1;
    while(bit<=n/2) bit*=2;
    for(bit/=2;bit;bit/=2) {
        tick();
        E c=sum(sq(a),product(d,sq(b)));
        E e=product(integer(2),product(a,b));
        if(n&bit) {
            a=sum(product(t,c),product(d,e));
            b=sum(c,product(t,e));
        } else { a=c;b=e; }
    }
    *re=a;*im=b;
}
/* Even or odd binomial block of (t+r)^n with r^2=d. In the odd
   block the single r has been removed. Horner in t^2 keeps a
   quadratic pole rational even at a repeated pole (d=0). */
static E block(E t,E d,int n,int parity) {
    if(n<parity) return zero();
    if(n>24) {
        E a,b;
        pair_power(t,d,n,&a,&b);
        return parity?b:a;
    }
    int m=(n-parity)/2;
    E a=sq(t),s=integer(parity?n:1);
    for(int k=1;k<=m;k++) {
        tick();
        E c=product(choose(n,2*k+parity),cas_pow_int(d,k));
        s=sum(product(s,a),c);
    }
    return (n-parity)&1?product(s,t):s;
}
static E reciprocal(E q,E x,int n,E scale,E intercept,E slope0) {
    int degree;
    if(n>160 || polynomial_order(q,x)!=2) return 0;
    E *p=cas_dense_poly(q,x,&degree);
    if(degree!=2) return 0;
    E b=divide(p[1],integer(2)),t=cas_add_mul(b,p[2],x);
    E delta=cas_sub_mul(sq(b),p[2],p[0]);
    E v=product(intercept,block(t,delta,n+1,1));
    if(!isint(slope0,0))
        v=sub(v,product(product(q,slope0),block(t,delta,n,1)));
    if(n&1) v=neg(v);
    return divide(product(product(scale,fact(n)),v),cas_pow_int(q,n+1));
}
static E quotient(E f,E x,int n) {
    E a=left(f),b=right(f);
    if(op(f)==POW && isint(b,-1)) return reciprocal(a,x,n,one(),one(),zero());
    if(op(f)==DIV && polynomial_order(b,x)==2) {
        int d=polynomial_order(a,x);
        if(d==0 || d==1) return reciprocal(b,x,n,one(),a,d?diff(a,x):zero());
    }
    if(op(f)==ATAN) {
        E c=slope(a,x);
        if(c) return reciprocal(sum(one(),sq(a)),x,n-1,c,one(),zero());
    }
    if(op(f)==LOG) {
        if(op(a)==ABS) a=left(a);
        if(polynomial_order(a,x)==2) {
            E h=diff(a,x);
            return reciprocal(a,x,n-1,one(),h,diff(h,x));
        }
    }
    return 0;
}

typedef struct { E p,c,exp,rate,angle,b;int wave,m; } Mode;
static bool wave(int k) { return k==SIN || k==COS || k==SINH || k==COSH; }
static bool factors(Mode *t,E f,E x,int depth) {
    if(depth>12) return false;
    int k=op(f);
    E a=left(f),b=right(f);
    if(!depends(f,x)) { t->c=product(t->c,f);return true; }
    if(k==NEG) { t->c=neg(t->c);return factors(t,a,x,depth+1); }
    if(k==MUL) return factors(t,a,x,depth+1) && factors(t,b,x,depth+1);
    if(k==DIV && !depends(b,x)) { t->c=divide(t->c,b); return factors(t,a,x,depth+1); }
    if(k==EXP && !t->exp) {
        t->exp=f;t->rate=slope(a,x);
        return t->rate!=0;
    }
    if(k==POW && wave(op(a)) && integer_arg(b) && num(b)>0 && num(b)<=31) {
        t->m=num(b);
        k=op(a);a=left(a);
    }
    if(wave(k) && !t->wave) {
        t->wave=k;t->angle=a;t->b=slope(a,x);
        return t->b!=0;
    }
    int d=polynomial_order(f,x);
    if(d<0 || (d>24 && (k!=POW || !integer_arg(b) || num(b)>2000 || polynomial_order(a,x)!=1))) return false;
    t->p=product(t->p,f);
    return true;
}
/* D^n(exp(A) W(B)) / exp(A), where A'=a and B'=b. */
static E oscillation(E a,int k,E angle,E b,int n) {
    bool odd=k==SIN || k==SINH,hyp=k==SINH || k==COSH;
    int pair=odd?k+1:k-1;
    if(!n) return unary(k,angle);
    if(isint(a,0)) {
        E z=product(cas_pow_int(b,n),unary(n&1?pair:k,angle));
        return !hyp && ((n+!odd)&2)?neg(z):z;
    }
    if(n>160) return 0;
    E delta=sq(b);
    if(!hyp) delta=neg(delta);
    E u,v;
    if(n>24) pair_power(a,delta,n,&u,&v);
    else {u=block(a,delta,n,0); v=block(a,delta,n,1);}
    v=product(b,v);
    if(!hyp && !odd) v=neg(v);
    return sum(product(u,unary(k,angle)),product(v,unary(pair,angle)));
}
static E mode(Mode *s,int n) {
    if(!s->wave) return cas_pow_int(s->rate,n);
    if(s->m==1) return oscillation(s->rate,s->wave,s->angle,s->b,n);
    if(!n) return cas_pow_int(unary(s->wave,s->angle),s->m);
    int m=s->m;
    bool trig=s->wave==SIN || s->wave==COS;
    int odd=(s->wave==SIN || s->wave==SINH) && (m&1);
    int k=trig?(odd?SIN:COS):(odd?SINH:COSH);
    E answer=zero();
    for(int j=0;j<=(m-1)/2;j++) {
        int r=m-2*j;
        E v=oscillation(s->rate,k,cas_scale(r,s->angle),cas_scale(r,s->b),n);
        if(!v) return 0;
        v=product(choose(m,j),v);
        if((s->wave==SIN && ((m/2-j)&1)) || (s->wave==SINH && (j&1))) v=neg(v);
        answer=sum(answer,v);
    }
    /* The constant Fourier mode survives an exponential carrier. */
    if(!(m&1) && !isint(s->rate,0)) {
        E v=product(choose(m,m/2),cas_pow_int(s->rate,n));
        if(s->wave==SINH && ((m/2)&1)) v=neg(v);
        answer=sum(answer,divide(v,integer(2)));
    }
    return product(rat(1,1u<<(m-1)),answer);
}
static E exponential(E f,E x,int n) {
    Mode t={.p=one(),.c=one(),.rate=zero(),.m=1};
    if(!factors(&t,f,x,0)) return 0;
    int d=polynomial_order(t.p,x);
    bool monomial=op(t.p)==POW && integer_arg(right(t.p)) && num(right(t.p))==d
                  && d>0 && d<=2000 && polynomial_order(left(t.p),x)==1;
    if(d<0 || (d>24 && (!monomial || n>60))) return 0;
    if(!t.exp && !t.wave && d<n) return zero();
    if(t.exp && t.wave && (d+1)*t.m*n>720) return 0;
    int degree=d;
    E *p=monomial?NULL:cas_dense_poly(t.p,x,&degree);
    E b=monomial?slope(left(t.p),x):0;
    E result=zero();
    for(int k=0;k<=degree && k<=n;k++) {
        E wavelet=mode(&t,n-k);
        if(!wavelet) return 0;
        if(isint(wavelet,0)) continue;
        E v=zero();
        if(monomial) {
            E c=falling(degree,k);
            if(!c) return 0;
            v=product(product(c,cas_pow_int(b,k)),cas_pow_int(left(t.p),degree-k));
        } else for(int j=degree;j>=k;j--)
            v=sum(product(v,x),product(p[j],falling(j,k)));
        result=sum(result,product(product(v,choose(n,k)),wavelet));
    }
    return product(t.c,t.exp?product(t.exp,result):result);
}

static E high(E f,E x,int n,int depth) {
    if(depth>8 || n<7 || n>4096) return 0;
    tick();
    if(!depends(f,x)) return zero();
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==NEG) {
        E g=high(a,x,n,depth+1);
        return g?neg(g):0;
    }
    if(k==ADD || k==SUB) {
        E u=high(a,x,n,depth+1);
        E v=u?high(b,x,n,depth+1):0;
        return v?binary(k,u,v):0;
    }
    if(k==MUL || k==DIV) {
        if(!depends(b,x)) {
            E u=high(a,x,n,depth+1);
            return u?binary(k,u,b):0;
        }
        if(k==MUL && !depends(a,x)) {
            E v=high(b,x,n,depth+1);
            return v?product(a,v):0;
        }
    }
    E r=power_log(f,x,n);
    if(!r) r=quotient(f,x,n);
    if(!r) r=exponential(f,x,n);
    if(!r) r=cas_high_quad712(f,x,n,0);
    if(!r) r=cas_high_tan712(f,x,n);
    if(!r) r=cas_high_dynamic712(f,x,n);
    if(!r) {
        extern E cas_compose_sum713(E,E,int);
        r=cas_compose_sum713(f,x,n);
    }
    return r;
}
E cas_high_diff710(E f,E x,int n) {
    if(n<7 || op(x)!=VAR) return 0;
    CasCheckpoint cp=cas_checkpoint();
    E y=high(f,x,n,0);
    scratch_release(cp.mem);
    return retain_expr(cp.pool,y);
}
