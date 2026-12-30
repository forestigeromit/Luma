/* Polynomial differentials P(x) Q(x)^(s-1/2) dx on a real conic.
   Coefficients are constant with respect to the chosen variable. Reduce
   the numerator in the original variable, so translating a polynomial
   never needs a dense binomial expansion. All exceptional coefficients
   belong to the answer itself and survive copying as plain text. */
#include "integrate.h"
#ifdef CAS_GIII

typedef struct { E x,q,a,b,c,v,h; } Curve;
static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static E two(void) { return integer(2); }
static E root(E v) { return unary(SQRT,v); }
static E log_abs(E v) { return cas_log_abs(v); }
static bool zero(E v) { return isint(v,0) || (op(v)==REAL && scalar(v)==0); }
static E empty(void) { return node(NO_REAL,0,0); }
static E test(E a,int k,E yes,E no) { return piece(node(k,a,z()),yes,no); }

/* One radical, possibly in a denominator, times a polynomial.
   Keep the half-integer exponent doubled until the whole product
   has been inspected. Never treat a variable divisor as a coefficient. */
static E separate(E f,E x,E *q,int *degree,int sign) {
    tick();
    int k=op(f),d=0;
    E a=left(f),b=right(f);
    if(!depends(f,x)) return f;
    if(k==SQRT) d=1;
    if(k==POW && op(b)==NUM) {
        if(den(b)==2) d=num(b);
        if(den(b)==1 && op(a)==SQRT) { a=left(a); d=num(b); }
    }
    if(d) {
        if(d < -31 || d>31 || (*q && *q!=a)) return 0;
        *q=a;
        *degree+=sign*d;
        return one();
    }
    if(k==NEG) {
        E y=separate(a,x,q,degree,sign);
        return y?neg(y):0;
    }
    if(k==DIV || k==MUL) {
        E p=separate(a,x,q,degree,sign);
        E r=p?separate(b,x,q,degree,k==DIV?-sign:sign):0;
        if(!r || (k==DIV && depends(r,x))) return 0;
        return binary(k,p,r);
    }
    return f;
}

/* Q^(j+1/2) on the positive sheet. */
static E odd(E q,int j) {
    E y=root(q);
    if(j>=0) return j?mul(cas_pow_int(q,j),y):y;
    return divide(one(),j==-1?y:mul(cas_pow_int(q,-1-j),y));
}

/* Q=a v^2+h, v=x+b/(2a). A double root has two components with
   opposite signs of v. The logarithm valid for h!=0 would have
   an identically zero argument on the negative component. */
static E basic(const Curve *t,bool rising) {
    E v=t->v,a=t->a,h=t->h;
    int sign=cas_strict_sign(a);
    E up=0,down=0;
    if(sign>=0) {
        E w=root(a);
        if(rising) up=z();
        else {
            E l=log_abs(v);
            up=divide(test(v,LT,neg(l),l),w);
        }
        if(!zero(h)) {
            E u=divide(log_abs(add(mul(w,v),root(t->q))),w);
            up=rising?u:test(h,EQ,up,u);
        }
    }
    if(sign<=0) {
        if(zero(h)) down=empty();
        else {
            E w=root(neg(a));
            down=divide(unary(ASIN,divide(mul(w,v),root(h))),w);
        }
    }
    return sign>0?up:sign<0?down:test(a,GT,up,down);
}

/* D(v Q^(j-1/2)) = 2j Q^(j-1/2) - (2j-1)h Q^(j-3/2).
   The downward recurrence starts algebraically at j=0. */
static E moment(const Curve *t,int s) {
    E q=t->q,v=t->v,h=t->h;
    if(s>=0) {
        E y=basic(t,s>0);
        for(int j=1;j<=s;j++)
            y=divide(add(mul(v,odd(q,j-1)),mul(mul(integer(2*j-1),h),y)),integer(2*j));
        /* When h=0 the log coefficient vanishes, but the log itself
           need not exist. Take the double-root primitive directly,
           including v=0, before evaluating any logarithm. */
        if(s && cas_strict_sign(t->a)>=0) {
            E flat=mul(v,unary(ABS,v));
            if(s>1) flat=mul(flat,power(mul(t->a,power(v,two())),integer(s-1)));
            E at_zero=divide(mul(root(t->a),flat),integer(2*s));
            return zero(h)?at_zero:test(h,EQ,at_zero,y);
        }
        return y;
    }
    E special=divide(mul(v,odd(q,s-1)),integer(2*s));
    if(zero(h)) return special;
    E y=z();
    for(int j=0;j>s;j--)
        y=divide(sub(mul(integer(2*j),y),mul(v,odd(q,j-1))),mul(integer(2*j-1),h));
    return test(h,EQ,special,y);
}

/* For negative s reduce P modulo Q before lowering its degree.
   This avoids dividing by k+2s at a resonance. */
static E quadratic(Curve *t,E *p,int n,int s) {
    E a=t->a,b=t->b,c=t->c,x=t->x,q=t->q;
    E shift=divide(b,mul(two(),a));
    t->v=add(x,shift);
    t->h=sub(c,divide(power(b,two()),cas_scale(4,a)));
    E out=z();
    while(s<0 && n>=0) {
        for(int k=n;k>=2;k--) {
            E r=p[k]=divide(p[k],a);
            p[k-1]=cas_sub_mul(p[k-1],b,r);
            p[k-2]=cas_sub_mul(p[k-2],c,r);
        }
        E r=p[0];
        if(n>=1 && !zero(p[1])) {
            r=cas_sub_mul(r,shift,p[1]);
            E m=divide(p[1],mul(integer(2*s+1),a));
            out=add(out,mul(m,odd(q,s)));
        }
        if(!zero(r)) out=add(out,mul(r,moment(t,s)));
        if(n<2) break;
        p+=2; n-=2; s++;
    }
    if(s>=0) {
        E poly=z();
        for(int k=n;k>=1;k--) {
            E r=divide(p[k],mul(integer(k+2*s),a));
            poly=add(mul(x,poly),r);
            p[k-1]=cas_sub_mul(p[k-1],mul(rat(2*(k+s)-1,2),b),r);
            if(k>1) p[k-2]=cas_sub_mul(p[k-2],cas_scale(k-1,c),r);
        }
        if(!zero(poly)) out=add(out,mul(poly,odd(q,s)));
        if(!zero(p[0])) out=add(out,mul(p[0],moment(t,s)));
    }
    /* A concave quadratic must have a strictly positive maximum.
       Apply the domain test even when the basic moment cancelled. */
    int sign=cas_strict_sign(a);
    if(sign<=0) {
        E bound=sign<0?t->h:test(a,GT,one(),t->h);
        if(op(bound)==NEG && op(left(bound))==POW && isint(right(left(bound)),2)) return empty();
        out=test(bound,GT,out,empty());
    }
    return out;
}

/* The same elimination with Q=b x+c remains nonsingular for all
   integer s, since every denominator has an odd half-integer factor. */
static E affine(Curve *t,const E *p,int n,int s) {
    E b=t->b,c=t->c,x=t->x,constant=0;
    if(!cas_strict_sign(b)) {
        if(zero(c)) constant=s>0?z():empty();
        else {
            E r=z();
            for(int k=n;k>=0;k--) r=add(mul(x,r),divide(p[k],integer(k+1)));
            constant=test(c,s>0?GE:GT,mul(mul(x,r),odd(c,s-1)),empty());
        }
        if(zero(b)) return constant;
    }
    E y=z(),u=z();
    for(int k=n;k>=0;k--) {
        E d=mul(b,rat(2*(s+k)+1,2));
        u=divide(cas_sub_mul(p[k],cas_scale(k+1,c),u),d);
        y=add(mul(x,y),u);
    }
    y=mul(y,odd(add(mul(b,x),c),s));
    return constant?test(b,EQ,constant,y):y;
}

static E reduce(E f,E x) {
    int d=0,n=0,m=0;
    Curve t={.x=x};
    E numerator=separate(f,x,&t.q,&d,1);
    if(!numerator || !t.q || !(d&1) || d < -15 || d>15 ||
       polynomial_order(t.q,x)!=2 || !cas_sum_parameters(t.q,x)) return 0;
    n=polynomial_order(numerator,x);
    if(n<0 || n>ROOT_DEG || contains_kind(f,PIECE) || contains_kind(f,IMAG) ||
       contains_kind(f,INF) || contains_kind(f,LIST)) return 0;
    E *coef=cas_dense_poly(t.q,x,&m);
    if(m!=2) return 0;
    t.a=coef[2]; t.b=coef[1]; t.c=coef[0];
    E *p=cas_dense_poly(numerator,x,&n);
    int s=(d+1)/2;
    E low=cas_strict_sign(t.a)?0:affine(&t,p,n,s);
    if(zero(t.a)) return low;
    E y=quadratic(&t,p,n,s);
    return low?test(t.a,EQ,low,y):y;
}

/* On [0,u] (and its reflection) Q=a*x^2+c is monotone.
   Check the minimum before using the two endpoint values. For a
   collapsed radius the answer is the integral over an empty interval.
   An integrable simple root at an endpoint is allowed. */
static E arc(E f,E x,E lo,E hi) {
    E u=hi;
    int scale=1;
    if(zero(hi)) { u=lo; scale=-1; }
    else if(!zero(lo)) {
        if(lo!=neg(hi)) return 0;
        scale=2;
    }
    Curve t={.x=x};
    int d=0,n;
    E p=separate(f,x,&t.q,&d,1);
    if(!p || !t.q || d < -1 || d>15 || !(d&1) || depends(p,x) ||
       polynomial_order(t.q,x)!=2 ||
       contains_kind(f,PIECE) || contains_kind(f,IMAG) ||
       contains_kind(f,INF) || contains_kind(f,LIST)) return 0;
    E *coef=cas_dense_poly(t.q,x,&n);
    if(n!=2 || !zero(coef[1]) || op(coef[2])!=NUM || zero(coef[2])) return 0;
    E a=coef[2],c=coef[0],end=add(mul(a,power(u,two())),c);
    bool concave=num(a)<0;
    E w=root(unary(ABS,a)),v=mul(w,u);
    int s=(d+1)/2;
    bool square=op(c)==POW && isint(right(c),2);
    E y;
    if(concave && zero(end) && isint(a,-1) && square && left(c)==u) {
        /* R is the signed integration bound. R*abs(R) includes
           the orientation even when the substituted radius is negative. */
        E k=rat(scale,2);
        for(int j=1;j<=s;j++) k=mul(k,rat(2*j-1,2*j));
        E h=mul(k,cas_pi());
        if(s) return mul(mul(p,h),mul(mul(u,unary(ABS,u)),cas_pow_int(c,s-1)));
        return test(u,EQ,z(),mul(p,test(u,LT,neg(h),h)));
    }
    if(concave) {
        if(zero(c)) return test(u,EQ,z(),empty());
        if(zero(end)) {
            E h=divide(cas_pi(),mul(two(),w));
            y=op(u)==SQRT?h:test(u,LT,neg(h),h);
        } else y=divide(unary(ASIN,divide(v,root(c))),w);
    } else if(zero(c)) y=z();
    else {
        /* Rationalize the log argument on the negative ray to
           avoid cancellation of two large, opposite quantities. */
        E h=divide(unary(LOG,divide(add(root(end),unary(ABS,v)),root(c))),w);
        y=test(u,LT,neg(h),h);
    }
    for(int j=1;j<=s;j++)
        y=divide(add(mul(u,odd(end,j-1)),mul(mul(integer(2*j-1),c),y)),integer(2*j));
    if(scale==2) y=mul(two(),y);
    else if(scale<0) y=neg(y);
    y=mul(p,y);
    if(concave) {
        if(!zero(end)) y=test(end,GE,y,empty());
        y=test(c,GT,y,empty());
    } else {
        if(s) {
            E flat=divide(mul(cas_scale(scale,u),odd(mul(a,power(u,two())),s-1)),integer(2*s));
            y=test(c,EQ,mul(p,flat),y);
        } else {
            E inf=node(INF,0,0);
            E direction=scale<0?neg(mul(u,p)):mul(u,p);
            E ray=test(direction,GT,inf,test(direction,LT,neg(inf),z()));
            y=test(c,EQ,ray,y);
        }
        if(!square) y=test(c,GE,y,empty());
    }
    /* If the bound is itself a square root, c<0 must be excluded
       before evaluating the bound or the sign of a half-circle. */
    y=test(u,EQ,z(),y);
    if(op(u)==SQRT && left(u)==c) y=test(c,LT,empty(),y);
    return y;
}
E cas_param_arc(E f,E x,E lo,E hi) {
    if(op(lo)==INF || op(hi)==INF || contains_kind(lo,INF) || contains_kind(hi,INF) ||
       (!cas_sum_parameters(f,x) && !contains_kind(lo,VAR) && !contains_kind(hi,VAR))) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,space=check_saved.mem;
    E y=arc(f,x,lo,hi);
    scratch_release(space);
    if(op(y)==NO_REAL) return fail("No real interval");
    return retain_expr(saved,y);
}

E cas_param_conic(E f,E x) {
    int k=op(f);
    if((k!=SQRT && k!=POW && k!=DIV && k!=MUL && k!=NEG) ||
       !cas_sum_parameters(f,x)) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,space=check_saved.mem;
    E y=reduce(f,x);
    scratch_release(space);
    /* Resolve parameter cases across the whole weighted primitive
       before a later derivative can encounter a removable 0/0. */
    if(y && op(y)!=PIECE) y=cas_case_view(y);
    if(op(y)==NO_REAL) return fail("No real interval");
    return retain_expr(saved,y);
}
#endif

