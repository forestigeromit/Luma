/* Identities in sums of products of exponentials and real powers.
   Work on the common domain of the original input.  A failed formal
   comparison says nothing about independence or integrability. */
#include "qfield.h"

extern bool risch_identity611(E,E);
extern bool risch_candidate617(E,int,int *);

static E zero(void) { return integer(0); }
static E one(void) { return integer(1); }

/* Keep an unfactored cofactor formal when trial division is expensive.
   It need not be prime: this only loses possible identifications. */
static E log_int(int n) {
    E y=zero();
    for(int p=2;n>1;p+=p==2?1:2) {
        tick();
        if(p>127 || p>n/p) p=n;
        if(n%p) continue;
        int d=0;
        do { n/=p; d++; } while(n%p==0);
        y=add(y,cas_scale(d,node(LOG,integer(p),0)));
    }
    return y;
}

/* A formal identity over Q suffices after reducing radical constants.
   Expose the square of a radical in a conjugate pair even when the
   other factor is transcendental. */
static E expand(E f) {
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==LOG && cas_exact_num(a)>0) return sub(log_int(num(a)),log_int(den(a)));
    if(k==SQRT && op(a)==SQRT && cas_exact_num(left(a))>0)
        return power(left(a),rat(1,4));
    if(k<ADD || k>NEG) return f;
    if(k==MUL) {
        if(op(b)==ADD && op(a)==SUB) { E t=a; a=b; b=t; }
        if(op(a)==ADD && op(b)==SUB && left(a)==left(b) && right(a)==right(b)) {
            E u=expand(left(a)),v=expand(right(a));
            return node(SUB,node(POW,u,integer(2)),node(POW,v,integer(2)));
        }
        if(op(a)==EXP && op(b)==EXP && op(left(a))==NUM && op(left(b))==NUM) {
            E w=add(left(a),left(b));
            if(op(w)==NUM) return unary(EXP,w);
        }
    }
    E u=expand(a),v=b?expand(b):0;
    if(k==DIV && op(v)!=NUM && contains_kind(v,SQRT)) {
        E c=risch_const68(node(DIV,one(),v));
        if(c) return node(MUL,u,c);
    }
    return u==a && v==b?f:node(k,u,v);
}

static bool equal(E a,E b,E x) {
    if(a==b) return true;
    int s=mark();
    E f=expand(node(SUB,a,b)),g=risch_const68(f);
    bool ok=risch_identity611(g?g:f,x);
    rewind_pool(s);
    return ok;
}

/* Use one independent formal log per base, including signed bases.
   A product of real odd-denominator powers has the sign given by
   the sum of its exponents. Never move a noninteger exponent through
   an inner power: (x^2)^(1/2) may be -x. */
static E phase(E f) {
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==EXP) return a;
    if(k==EULER) return one();
    if(k==SQRT) {
        if(op(a)==SQRT) return node(MUL,rat(1,4),node(LOG,left(a),0));
        return node(MUL,rat(1,2),node(LOG,a,0));
    }
    if(k==MUL || k==DIV) {
        E u=phase(a),v=phase(b);
        return u && v?node(k==MUL?ADD:SUB,u,v):0;
    }
    if(k==POW && cas_exact_den(b)==1 && (op(a)==POW || op(a)==EXP)) {
        E u=phase(a);
        return u?node(MUL,u,b):0;
    }
    if(k==NUM) return num(f)>0?node(LOG,f,0):0;
    if(k!=POW) return 0;
    if(cas_exact_den(b)==1 && num(b)%2==0) {
        a=node(POW,a,integer(2));
        b=integer(num(b)/2);
    }
    return node(MUL,b,node(LOG,a,0));
}

/* Raise both sides of a proposed identity to a common power. For
   odd orders this map is injective on R. For even orders the sides
   must have the same certified weak sign on their common domain. */
static int order(E f) {
    int k=op(f);
    if(k==SQRT) return 2;
    if(k==POW && cas_exact_den(right(f))>1) return den(right(f));
    if(k!=MUL && k!=DIV && k!=NEG) return 0;
    int d=order(left(f));
    return d || k==NEG?d:order(right(f));
}
static int sign_from_root(E f,E v) {
    int k=op(f);
    E a=left(f);
    if(k==SQRT || (k==POW && cas_exact_den(right(f))>0 && den(right(f))%2==0)) {
        if(a==v) return 1;
        if(op(a)==SUB && op(v)==SUB && left(a)==right(v) && right(a)==left(v)) return -1;
    }
    if(k!=MUL && k!=DIV && k!=NEG) return 0;
    int s=sign_from_root(a,v);
    return s || k==NEG?s:sign_from_root(right(f),v);
}
static E raised(E f,E context,int d,int *sign) {
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==MUL || k==DIV || k==NEG) {
        E u=raised(a,context,d,sign);
        if(!u) return 0;
        if(k==NEG) { *sign=-*sign; return d%2?node(NEG,u,0):u; }
        E v=raised(b,context,d,sign);
        return v?node(k,u,v):0;
    }
    if(k==SQRT || (k==POW && cas_exact_den(b)>1)) {
        if(k==SQRT) b=rat(1,2);
        if(den(b)!=d || num(b)<-32 || num(b)>32) return 0;
        f=a;d=num(b);
    } else if(d%2==0) {
        int s=cas_strict_sign(f);
        if(!s) s=sign_from_root(left(context),f);
        if(!s) s=sign_from_root(right(context),f);
        if(!s) return 0;
        *sign*=s;
    }
    return d==1?f:node(POW,f,integer(d));
}

static bool radical(E f,E x) {
    int d=order(left(f));
    if(!d) d=order(right(f));
    if(!d || d>32) return false;
    int s=mark(),sign=op(f)==ADD?-1:1;
    E a=raised(left(f),f,d,&sign),b=a?raised(right(f),f,d,&sign):0;
    if(b && d%2 && op(f)==ADD) b=node(NEG,b,0);
    bool ok=b && (d%2 || sign==1) && equal(a,b,x);
    rewind_pool(s);
    return ok;
}

static bool cancellation(E a,E b,E x) {
    int s=mark();
    E u=phase(a),v=u?phase(b):0;
    bool ok=v && equal(u,v,x);
    rewind_pool(s);
    return ok;
}

/* exp(u + log r) = r exp(u) for positive rational r. */
static E shift(E f) {
    int k=op(f);
    if(k!=ADD && k!=SUB) return 0;
    E a=left(f),b=right(f);
    if(k==ADD && op(a)==LOG) { E t=a;a=b;b=t; }
    E c=one();
    if(op(b)==MUL && cas_exact_den(left(b))==1) { c=left(b);b=right(b); }
    if(op(b)!=LOG || cas_exact_num(left(b))<=0 || num(c)>16 || num(c)<-16) return 0;
    E q=power(left(b),k==ADD?c:neg(c));
    return op(q)==NUM?mul(q,unary(EXP,a)):0;
}

/* Strip a common multiplier before combining logarithms. This avoids
   introducing one generator per prime and per radical at once. Keep
   any leading summand independent of this cancellation. */
static E group(E f,E x) {
    E b=right(f);
    if(op(b)!=MUL || op(right(b))!=LOG) return 0;
    E c=left(b),p=0;
    while(op(f)==ADD || op(f)==SUB) {
        b=right(f);
        if(op(b)!=MUL || left(b)!=c || op(right(b))!=LOG) break;
        E t=left(right(b));
        if(!p) p=op(f)==ADD?t:node(DIV,one(),t);
        else p=node(op(f)==ADD?MUL:DIV,p,t);
        f=left(f);
    }
    if(op(f)==MUL && left(f)==c && op(right(f))==LOG) {
        p=node(MUL,p,left(right(f)));
        f=zero();
    }
    return equal(p,one(),x)?f:0;
}

static __attribute__((noinline)) bool safe_factor(E f,E x,bool divisor) {
    if(cas_strict_sign(f)) return true;
    QFrac q;
    return qf_read(f,x,&q) && (!divisor || !qp_zero(&q.p));
}

static E reduce(E f,E x,bool *empty) {
    tick();
    int k=op(f);
    if(k<ADD || k>ABS) return f;
    E a=left(f),b=right(f);
    E u=reduce(a,x,empty),v=b?reduce(b,x,empty):0;
    if(!u || (b && !v)) return 0;
    /* Test the new real domain before ordinary simplification could
       convert a negative square root to a complex constant. */
    if(k==POW && isint(u,0)) {
        int sign=cas_strict_sign(v);
        if(sign<0) *empty=true;
        return sign>0?zero():0;
    }
    if((k==DIV && isint(v,0)) || (k==LOG && isint(u,0)) ||
       ((k==ASIN || k==ACOS) && op(u)==NUM && (num(u)>den(u) || num(u)<-den(u)))) {
        *empty=true;
        return 0;
    }
    if(k==SQRT || k==LOG || (k==POW && cas_exact_den(v)%2==0)) {
        int sign=cas_strict_sign(u);
        if(sign<0) {
            if(k!=POW || op(v)==NUM) *empty=true;
            return 0;
        }
        if(!sign && u!=a && !isint(u,0) && !depends(u,x)) return 0;
    }
    /* A zero multiplier does not give a real domain to the other
       operand. In particular a still unresolved divisor could vanish
       identically. Never erase it by simplifying 0/q to zero. */
    if((k==DIV || k==MUL) && isint(u,0) && !safe_factor(v,x,k==DIV)) return 0;
    if(k==MUL && isint(v,0) && !safe_factor(u,x,false)) return 0;
    if(k==DIV && op(u)==POW && op(v)==POW && left(u)==left(v)) {
        E delta=node(SUB,right(u),right(v));
        if(equal(delta,one(),x)) return left(u);
        if(equal(delta,zero(),x)) return one();
    }
    if(k==ADD || k==SUB) {
        if(k==SUB && cancellation(u,v,x)) return zero();
        if(op(u)==ADD || op(u)==SUB) {
            if(op(u)!=k && cancellation(right(u),v,x)) return left(u);
            if(k==SUB && cancellation(left(u),v,x))
                return op(u)==ADD?right(u):neg(right(u));
        }
        if(op(v)==ADD || op(v)==SUB) {
            if(op(v)!=k && cancellation(u,right(v),x))
                return k==ADD?left(v):neg(left(v));
            if(k==SUB && cancellation(u,left(v),x))
                return op(v)==ADD?neg(right(v)):right(v);
        }
        int s=mark();
        E h=node(k,u,v);
        E product=risch_log_product(h,1);
        if(!product) product=risch_log_product(h,2);
        E w=product?0:group(h,x);
        if((product && equal(product,one(),x)) || radical(h,x)) w=zero();
        rewind_pool(s);
        if(w) return w;
    }
    if(k==EXP || (k==POW && op(v)!=NUM)) {
        E e=k==EXP?u:v;
        if(contains_kind(e,LOG)) {
            if(equal(e,zero(),x)) return one();
            if(k==EXP) {
                E y=shift(e);
                if(y) return y;
            } else if(equal(e,one(),x)) return u;
            else if(equal(e,integer(-1),x) && !isint(u,0)) return divide(one(),u);
        }
    }
    return u==a && v==b?f:b?binary(k,u,v):unary(k,u);
}

E risch_identity619(E f,E x,bool *proved,bool *empty) {
    (void)proved;
    int budget=100;
    if(scratch_available()<6200 || !risch_candidate617(f,18,&budget)) return 0;
    int s=mark();
    E g=reduce(f,x,empty);
    if(!g || g==f || contains_kind(g,REAL) || contains_kind(g,IMAG) ||
       contains_kind(g,INF)) { rewind_pool(s);return 0; }
    g=retain_expr(s,g);
    if(!cas_branch_input(g,x,0,0)) { *empty=true;return 0; }
    if(!depends(g,x)) return mul(g,x);
    bool ignored=false;
    return cas_risch_mode(g,x,&ignored,true);
}
