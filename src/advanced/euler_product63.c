/* A binomial 1+c/k^n is absolutely summable away from zero for n>1.
   Pair its n-th roots before evaluating the product, so no divergent
   product of individual linear factors is ever formed. */
#include "product64.h"
#ifdef CAS_GIII
static E one(void) { return integer(1); }
static E zero(void) { return integer(0); }
static E pi(void) { return cas_pi(); }
static E square(E x) { return power(x,integer(2)); }
static bool whole(E x) { return cas_exact_den(x)==1; }

/* Apply a positive integer root to a nonnegative value. Keep a nest of
   square roots so that substitution of 16 for a in a^(1/4) becomes 2.
   The even-degree kernels are even in a root, so x may represent a
   signed real in (x/k)^n without any restriction on its sign. */
static E radius(E a,int n) {
    if(n==1) return a;
    if(op(a)==POW && isint(right(a),n)) return left(a);
    if(op(a)==REAL && fabs(scalar(a))<0x1p53 && floor(scalar(a))==scalar(a))
        a=integer64((int64_t)scalar(a));
    if(op(a)==REAL && scalar(a)>0 && n<=62) {
        /* Reuse the calculator's power evaluation for an approximate
           coefficient. Never round a nearby, distinct value onto a pole. */
        double t=pow(scalar(a),1./n)+.5;
        if(t>=1 && t<0x1p53) {
            int64_t u=(int64_t)t;
            if(pow((double)u,n)==scalar(a)) return integer64(u);
        }
    }
    if(op(a)==WIDE && num64(a)>0 && n<63) {
        /* Only use the floating root to nominate a candidate. The
           integer check is decisive near a zero or a pole. */
        int64_t u=(int64_t)(pow(scalar(a),1./n)+.5),v=1;
        for(int i=0;i<n;i++) {
            if(__builtin_mul_overflow(v,u,&v)) {v=0;break;}
        }
        if(v==num64(a)) return integer64(u);
    }
    if(n&1) return power(a,rat(1,n));
    return unary(SQRT,radius(a,n/2));
}

/* Polynomial pairs z,-z give sinc(pi*z). Pairing each remaining
   complex argument z with its conjugate gives a strictly real factor.
   The sin^2+sinh^2 form avoids loss from cosh(t)-cos(t) near zero. */
static E circle_factor(E h,E theta) {
    E u=mul(h,unary(COS,theta)),v=mul(h,unary(SIN,theta));
    return divide(add(square(unary(SIN,u)),square(unary(SINH,v))),square(h));
}
static E circle(E a,E r,E j,int n,bool plus) {
    if(isint(r,0)) return one();
    int skip=0;
    if(!plus && (whole(r) || op(r)==WIDE)) {
        if(op(r)==WIDE || num(r)>=num(a) || -num(r)>=num(a)) return zero();
        skip=num(r)<0?-num(r):num(r);
    }
    E h=mul(pi(),r);
    int m=n/2,count=(m-1+plus)/2,start=!plus;
    /* If a skipped factor vanishes at x=m, divide its linear zero
       out of sinc(pi*x) first. The derivative ratio is (-1)^(m+1)/n. */
    E y=plus?one():skip?rat(skip%2?1:-1,n):divide(unary(SIN,h),h);
    if((m&1)==plus) y=mul(y,divide(unary(SINH,h),h));
    if(count>4) {
        E t=add(mul(integer(2),j),integer(plus));
        E term=circle_factor(h,divide(mul(pi(),t),integer(n)));
        y=mul(y,cas_finite_fold(FINITE_PRODUCT,term,j,integer(start),integer(start+count-1)));
    } else for(int k=start;k<start+count;k++) {
        E theta=mul(rat(2*k+plus,n),pi());
        y=mul(y,circle_factor(h,theta));
    }
    if(num(a)>1) {
        E t=power(divide(r,j),integer(n));
        E f=plus?add(one(),t):sub(one(),t);
        E prefix=one();
        if(skip>1) prefix=cas_product(f,j,one(),integer(skip-1));
        if(skip+1<num(a))
            prefix=mul(prefix,cas_product(f,j,integer(skip+1),integer(num(a)-1)));
        y=divide(y,prefix);
    }
    return contains_kind(r,VAR)?piece(node(EQ,r,zero()),one(),y):y;
}

/* From k=a on, the balanced product equals Gamma(a)^n divided
   by the product of Gamma(a-z) over z^n=-c. Reflection at nonpositive
   real arguments keeps a vanishing product a genuine zero, not a pole. */
static E real_root(E a,E x) {
    E t=sub(a,x),g=unary(GAMMA_FN,a);
    if(whole(t) && num(t)<=0) return zero();
    double z=numeric(t,0,0);
    if(z>0) return divide(g,unary(GAMMA_FN,t));
    E reflected=divide(mul(g,mul(unary(SIN,mul(pi(),t)),
                         unary(GAMMA_FN,sub(one(),t)))),pi());
    if(z<=0) return reflected;
    return piece(node(LE,t,zero()),reflected,divide(g,unary(GAMMA_FN,t)));
}
static E pair_factor(E a,E x,E theta) {
    E r=cas_sub_mul(a,x,unary(COS,theta));
    E v=mul(mul(x,unary(SIN,theta)),node(IMAG,0,0));
    E den=mul(unary(GAMMA_FN,add(r,v)),unary(GAMMA_FN,sub(r,v)));
    return divide(square(unary(GAMMA_FN,a)),den);
}
static E gamma_form(E a,E r,E j,int n,bool plus) {
    if(isint(r,0)) return one();
    /* Odd n has a single signed real root. */
    if(n&1) { if(plus) r=neg(r); plus=false; }
    E y=one();
    if(!plus) {
        y=real_root(a,r);
        if(!(n&1) && !isint(y,0)) y=mul(y,real_root(a,neg(r)));
        if(isint(y,0)) return y;
    }
    int count=(n-1+plus)/2,start=!plus;
    if(count>4) {
        E t=add(mul(integer(2),j),integer(plus));
        E term=pair_factor(a,r,divide(mul(pi(),t),integer(n)));
        y=mul(y,cas_finite_fold(FINITE_PRODUCT,term,j,integer(start),integer(start+count-1)));
    } else for(int k=start;k<start+count;k++) {
        E theta=mul(rat(2*k+plus,n),pi());
        y=mul(y,pair_factor(a,r,theta));
    }
    return contains_kind(r,VAR)?piece(node(EQ,r,zero()),one(),y):y;
}
static E kernel(E a,E r,E j,int n,bool plus) {
    if(!plus && op(r)!=NUM && op(r)!=WIDE && !contains_kind(r,VAR)) {
        /* Reflection near an unresolved lattice root amplifies even one
           ulp of roundoff into a spurious zero or a false finite value. */
        double offset=fabs(numeric(r,0,0))-scalar(a);
        if(offset>=-1e-9 && fabs(offset-floor(offset+.5))<1e-9)
            return fail("No product rule");
    }
    if(!(n&1) && whole(a) && (isint(a,1) || plus || whole(r) || op(r)==WIDE))
        return circle(a,r,j,n,plus);
    return gamma_form(a,r,j,n,plus);
}
E cas_euler_factor(E a,E c,E j,int n) {
    if(isint(c,0)) return one();
    bool plus=op(c)!=NEG;
    if(!plus) c=left(c);
    /* Keep the exact signed root of a matched power. Moving the sign
       outside an odd power first hides integer zeros from radius(). */
    if(op(c)==POW && isint(right(c),n))
        return kernel(a,left(c),j,n,plus);
    int sign=cas_strict_sign(c);
    if(op(c)==REAL || op(c)==WIDE) sign=(scalar(c)>0)-(scalar(c)<0);
    if(sign<0) { c=neg(c); plus=!plus; }
    if((n&1) || sign || (op(c)==POW && whole(right(c)) && num(right(c))%2==0)
       || op(c)==ABS || op(c)==EXP || op(c)==SQRT)
        return kernel(a,radius(c,n),j,n,plus);
    E r=radius(unary(ABS,c),n);
    return piece(node(LT,c,zero()),kernel(a,r,j,n,!plus),kernel(a,r,j,n,plus));
}

/* Return A and p for A*(j+h)^n+p with a rational shift h. */
bool cas_euler_binomial(E f,E j,Bin *b) {
    E p=zero(),A=one(),h=zero();
    if(op(f)==ADD || op(f)==SUB) {
        if(!depends(right(f),j)) {
            p=op(f)==SUB?neg(right(f)):right(f);
            f=left(f);
        } else {
            if(op(f)==SUB) A=integer(-1);
            p=left(f);f=right(f);
        }
    }
    if(op(f)==NEG) { A=neg(A);f=left(f); }
    if(op(f)==MUL && op(left(f))==NUM) { A=mul(A,left(f));f=right(f); }
    if(op(f)!=POW || !whole(right(f)) || num(right(f))<2 || depends(p,j)) return false;
    int n=num(right(f));
    E w=left(f);
    if(op(w)==ADD || op(w)==SUB) {
        h=op(w)==SUB?neg(right(w)):right(w);
        w=left(w);
    }
    if(op(w)==MUL && op(left(w))==NUM && right(w)==j) {
        E scale=left(w);
        A=mul(A,cas_pow_int(scale,n));
        h=divide(h,scale);
        w=j;
    }
    if(w!=j || op(h)!=NUM || op(A)!=NUM || isint(A,0)) return false;
    *b=(Bin){A,p,h,n};
    return true;
}
E cas_euler_product(E f,E j,E start) {
    int saved=mark();
    Bin b,t;
    E c,d;
    bool flip=op(f)==NEG;
    if(flip) f=left(f);
    if(flip && op(f)!=DIV) goto miss;
    if(op(f)==ADD || op(f)==SUB) {
        E v=right(f);
        if(op(f)==ADD && isint(v,1)) v=left(f);
        else if(!isint(left(f),1)) goto miss;
        if(op(v)==DIV && right(v)==j && num(start)>0 && !depends(left(v),j)) {
            E t=op(f)==SUB?neg(left(v)):left(v);
            if(contains_kind(t,INF) || contains_kind(t,IMAG)) goto miss;
            double y=numeric(t,0,0);
            if(isfinite(y)) return y>0?fail("Divergent product"):integer(y==0);
            if(!contains_kind(t,VAR)) goto miss;
            return piece(node(EQ,t,zero()),one(),
                         piece(node(LT,t,zero()),zero(),node(DIVERGES,0,0)));
        }
        if(op(v)==DIV && cas_euler_binomial(right(v),j,&b) && !depends(left(v),j))
            c=divide(left(v),b.A);
        else if(op(v)==POW && whole(right(v)) && num(right(v))>=2 &&
                op(left(v))==DIV && !depends(left(left(v)),j)) {
            E ratio=left(v);
            if(!cas_euler_binomial(power(right(ratio),right(v)),j,&b)) goto miss;
            c=isint(b.A,1)?node(POW,left(ratio),right(v)):
                           divide(power(left(ratio),right(v)),b.A);
        } else {
            E t=one();
            if(op(v)==MUL) {
                if(depends(right(v),j)) { t=left(v);v=right(v); }
                else { t=right(v);v=left(v); }
            }
            if(depends(t,j) || op(v)!=POW || !whole(right(v)) || num(right(v))>-2 ||
               !cas_euler_binomial(power(left(v),neg(right(v))),j,&b)) goto miss;
            c=divide(t,b.A);
        }
        if(op(f)==SUB) c=neg(c);
        d=divide(b.p,b.A);
        c=add(c,d);
    } else if(op(f)==DIV && cas_euler_binomial(left(f),j,&t) && cas_euler_binomial(right(f),j,&b)
              && t.n==b.n && t.h==b.h && (flip?neg(t.A):t.A)==b.A) {
        c=divide(t.p,t.A);d=divide(b.p,b.A);
    } else goto miss;
    if(contains_kind(c,IMAG) || contains_kind(c,INF) ||
       contains_kind(d,IMAG) || contains_kind(d,INF)) goto miss;
    E a=add(start,b.h);
    if(op(a)!=NUM) goto miss;
    if(num(a)<=0) {
        if(isint(d,0) && whole(a)) return fail("Divide by zero");
        goto miss;
    }
    if(num(a)>CAS_OUTPUT/2) goto miss;
    E bot=cas_euler_factor(a,d,j,b.n);
    if(isint(bot,0)) return fail("Divide by zero");
    E top=cas_euler_factor(a,c,j,b.n);
    if(contains_kind(d,VAR)) return node(DIV,top,bot);
    return divide(top,bot);
miss:
    rewind_pool(saved);
    return 0;
}

/* Real norm of Gamma(x+i*y) by recurrence and twice the real part
   of Stirling's log series. Shift right first, then the first omitted
   Bernoulli term is below 3e-14 throughout the right half-plane. */
static double gamma_norm(double x,double y) {
    if(!isfinite(x) || !isfinite(y) || fabs(x)>512 || fabs(y)>512) return NAN;
    double offset=0;
    for(;x<14;x++) {
        tick();
        offset+=log(x*x+y*y);
    }
    double m=x*x+y*y;
    double a=x/m,b=-y/m,c=a*a-b*b,d=2*a*b;
    static const double h[]={1./6,-1./180,1./630,-1./840,1./594,-691./180180};
    double s=1.83787706640934548-offset+(x-.5)*log(m)-2*(x+y*atan2(y,x));
    for(unsigned k=0;k<sizeof h/sizeof *h;k++) {
        s+=h[k]*a;
        double t=a*c-b*d;
        b=a*d+b*c;a=t;
    }
    return exp(s);
}
extern bool cas_solve_value(E,CasRoot *);
static bool gamma_pair(E f) {
    return op(f)==MUL && op(left(f))==GAMMA_FN && op(right(f))==GAMMA_FN;
}
bool cas_gamma_conjugates(E f,CasRoot *v) {
    double result;
    if(gamma_pair(f)) {
        CasRoot a,b;
        if(!cas_solve_value(left(left(f)),&a) || !cas_solve_value(left(right(f)),&b)
           || a.x!=b.x || a.y!=-b.y || !a.y) return false;
        result=gamma_norm(a.x,a.y);
    } else if(op(f)==FINITE_PRODUCT && op(left(f))==DIV && gamma_pair(right(left(f)))) {
        E t=right(f),lo=left(right(t)),hi=right(right(t));
        if(!whole(lo) || !whole(hi) || num(lo)<0 || num(hi)>1024) return false;
        result=1;
        for(int i=num(lo);i<=num(hi);i++) {
            int saved=mark();
            E item=subst(left(f),left(t),integer(i));
            CasRoot z;
            bool ok=cas_solve_value(item,&z);
            rewind_pool(saved);
            if(!ok || z.y) return false;
            result*=z.x;
        }
    } else return false;
    if(!(result>0) || !isfinite(result)) return false;
    *v=(CasRoot){result,0};
    return true;
}
#endif
