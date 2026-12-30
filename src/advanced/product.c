/* Finite products are binders, just like finite sums. Reduce proven
   rational shifts first, then fold short ranges and keep others compact. */
#include "qfield.h"
#include "product64.h"
#ifdef CAS_GIII
extern int rational_factor(const E *,int,E *);
static E one(void) { return integer(1); }
static E zero(void) { return integer(0); }
static bool whole(E n) { return cas_exact_den(n)==1; }
static bool literal(E n) { return whole(n) || op(n)==WIDE; }
static E count(E a,E b) { return add(b,sub(one(),a)); }
static E raised(E base,E exponent) {
    if(isint(base,-1) && literal(exponent)) return integer(num64(exponent)%2?-1:1);
    return power(base,exponent);
}
static E fold(E f,E x,int64_t a,unsigned n) {
    tick();
    if(n==1) return subst(f,x,integer64(a));
    int saved=mark();
    unsigned h=n/2;
    E l=fold(f,x,a,h),r=fold(f,x,a+h,n-h),y=mul(l,r);
    return mark()-saved>192?retain_expr(saved,y):y;
}
/* Reject nested inverses before polynomial conversion. Otherwise a
   vanished denominator might survive only as a zero of the numerator. */
bool cas_product_simple(E f,E x) {
    tick();
    if(f==x || op(f)==NUM) return true;
    if(op(f)<ADD || op(f)>NEG) return false;
    E a=left(f),b=right(f);
    if(op(f)==NEG) return cas_product_simple(a,x);
    if(op(f)==DIV && polynomial_order(b,x)<0) return false;
    if(op(f)==POW && whole(b) && num(b)<0 && polynomial_order(a,x)<0) return false;
    return cas_product_simple(a,x) && cas_product_simple(b,x);
}
static bool shifts(QPoly *p,E *r) {
    QPoly h;
    while(p->d) {
        if(rational_factor(p->c,p->d,h.c)!=1) return false;
        h.d=1;
        *r=divide(h.c[0],h.c[1]);
        if(op(*r++)!=NUM || !qp_div(p,p,&h)) return false;
    }
    return true;
}
static E gamma_at(E x,E r) {
    if(whole(r)) return unary(FACT,add(x,sub(r,one())));
    return unary(GAMMA_FN,add(x,r));
}
/* Euler's sine product and its hyperbolic continuation. */
static E sine_product(E t,bool plus) {
    if(isint(t,0)) return one();
    if(cas_exact_num(t)<0) { t=neg(t); plus=!plus; }
    E y=op(t)==POW && isint(right(t),2)?left(t):unary(SQRT,t);
    if(!plus && whole(y)) return zero();
    E h=mul(cas_pi(),y),v=divide(unary(plus?SINH:SIN,h),h);
    return contains_kind(y,VAR)?piece(node(EQ,y,zero()),one(),v):v;
}
/* For each monic linear factor k+r, use Gamma(b+1+r)/Gamma(a+r).
   Pair factors one step apart before evaluating the endpoints.
   For equal degrees and leading coefficients the exponent at infinity
   is the difference of the two sums of shifts, by Stirling's formula. */
static __attribute__((noinline)) E rational(E f,E x,E a,E b) {
    if(!whole(a) || !cas_product_simple(f,x)) return 0;
    QPoly p,q;
    if(!rational_parts(f,x,p.c,&p.d,q.c,&q.d)) return 0;
    int m=p.d,n=q.d;
    E lead=divide(p.c[m],q.c[n]);
    if(op(lead)!=NUM) return 0;
    E u[ROOT_DEG],v[ROOT_DEG];
    bool inf=op(b)==INF;
    if(inf && isint(a,1) && isint(lead,1) && m==2 && n==2 &&
       isint(p.c[1],0) && isint(q.c[1],0)) {
        E j=divide(p.c[0],p.c[2]),k=divide(q.c[0],q.c[2]);
        if(op(j)!=NUM || op(k)!=NUM) return 0;
        if(num(j)>0 || num(k)>0)
            return divide(sine_product(j,true),sine_product(k,true));
    }
    if(!shifts(&q,v)) return 0;
    for(int i=0;i<n;i++) if(whole(v[i])) {
        int64_t root=-(int64_t)num(v[i]);
        if(root>=num(a)) {
            if(inf || (literal(b) && root<=num64(b))) return fail("Divide by zero");
            return 0;
        }
    }
    if(!shifts(&p,u)) return 0;
    for(int i=0;i<m;i++) if(whole(u[i]) && -(int64_t)num(u[i])>=num(a)) {
        if(inf || (literal(b) && -(int64_t)num(u[i])<=num64(b))) return zero();
        return 0;
    }
    if(inf) {
        E d=zero();
        for(int i=0;i<m;i++) d=add(d,u[i]);
        for(int i=0;i<n;i++) d=sub(d,v[i]);
        if(op(d)!=NUM) return 0;
        E c=unary(ABS,lead);
        if(m<n || (m==n && (num(c)<den(c) || (isint(c,1) && num(d)<0)))) return zero();
        if(m!=n || !isint(lead,1) || !isint(d,0)) return fail("Divergent product");
    }
    E top=inf?one():raised(lead,count(a,b)),bot=one();
    for(int i=0;i<m;i++) {
        if(!inf) for(int j=0;j<n;j++) if(v[j]) {
            E t=sub(u[i],v[j]);
            if(isint(t,1) || isint(t,-1) || isint(t,0)) {
                if(isint(t,1)) { top=mul(top,add(b,u[i])); bot=mul(bot,add(a,v[j])); }
                if(isint(t,-1)) { top=mul(top,add(a,u[i])); bot=mul(bot,add(b,v[j])); }
                u[i]=v[j]=0;
                break;
            }
        }
        if(!u[i]) continue;
        if((int64_t)num(a)+num(u[i])>CAS_OUTPUT/2 ||
           (literal(b) && num64(b)>CAS_OUTPUT/2-(int64_t)num(u[i]))) return 0;
        bot=mul(bot,gamma_at(a,u[i]));
        if(!inf) top=mul(top,gamma_at(b,add(one(),u[i])));
    }
    for(int i=0;i<n;i++) if(v[i]) {
        if((int64_t)num(a)+num(v[i])>CAS_OUTPUT/2 ||
           (literal(b) && num64(b)>CAS_OUTPUT/2-(int64_t)num(v[i]))) return 0;
        top=mul(top,gamma_at(a,v[i]));
        if(!inf) bot=mul(bot,gamma_at(b,add(one(),v[i])));
    }
    return divide(top,bot);
}
extern E cas_product721(E,E,E);
static E closed(E f,E x,E a,E b) {
    bool inf=op(b)==INF;
    if(!depends(f,x)) {
        if(!inf) return raised(f,count(a,b));
        if(isint(f,1)) return one();
        if(op(f)!=NUM) return cas_product721(f,x,a);
        return num(unary(ABS,f))<den(f)?zero():fail("Divergent product");
    }
    E u=left(f),v=right(f);
    if(inf && whole(a)) {
        extern E cas_euler_product(E,E,E);
        /* A telescoping rational product may be much shorter. */
        int saved=mark();
        E y=rational(f,x,a,b);
        if(y) return y;
        rewind_pool(saved);
        y=cas_euler_product(f,x,a);
        if(!y) y=cas_factor_product(f,x,a);
        if(y) return y;
        rewind_pool(saved);
        int mem=scratch_mark();
        y=cas_product721(f,x,a);
        scratch_release(mem);
        if(y) return y;
        rewind_pool(saved);
        extern E cas_product_tail721(E,E,E);
        return cas_product_tail721(f,x,a);
    }
    if(!inf && whole(a)) {
        if(f==x || (op(f)==POW && u==x && !depends(v,x) && num(a)>0)) {
            if(num(a)<=0) {
                if(!num(a) && op(b)==VAR) return zero();
                if(!literal(b)) return 0;
                if(num64(b)>=0) return zero();
                if(num(a)<-CAS_OUTPUT/2) return 0;
                E y=divide(unary(FACT,neg(a)),unary(FACT,sub(neg(b),one())));
                return (num64(b)-num(a))%2?y:neg(y);
            }
            if(num(a)>CAS_OUTPUT/2 || (literal(b) && num64(b)>CAS_OUTPUT/2)) return 0;
            E y=divide(unary(FACT,b),unary(FACT,sub(a,one())));
            return f==x?y:power(y,v);
        }
        if((op(f)==EXP && u==x) || (op(f)==POW && !depends(u,x) && v==x && num(a)>=0)) {
            /* Consecutive-index sums may exceed int64. For (-1)^k only
               their parity is needed, which repeats every four indices. */
            if(isint(u,-1) && literal(b)) {
                int l=(num(a)+3u)%4,h=(int)(num64(b)%4);
                return integer(((l==1 || l==2)!=(h==1 || h==2))?-1:1);
            }
            E total=divide(mul(count(a,b),add(b,a)),integer(2));
            if(op(total)==REAL) return 0;
            return op(f)==EXP?unary(EXP,total):raised(u,total);
        }
    }
    return rational(f,x,a,b);
}
E cas_product(E f,E x,E a,E b) {
    if(op(x)!=VAR || op(f)==LIST) return fail("Need free variable");
    if(depends(a,x) || depends(b,x)) return fail("Bound uses variable");
    if(op(b)==INF) {
        if(!literal(a)) return fail("Need integer bounds");
        E y=closed(f,x,a,b);
        return y?y:fail("No product rule");
    }
    E hold=cas_finite_fold(FINITE_PRODUCT,f,x,a,b);
    if(op(hold)!=FINITE_PRODUCT) return hold;
    E indexed=cas_index_fold(FINITE_PRODUCT,f,x,a,b);
    if(indexed) return indexed;
    bool finite=literal(a) && literal(b);
    uint64_t delta=finite?(uint64_t)num64(b)-(uint64_t)num64(a):0;
    if(a==b) return subst(f,x,a);
    if(finite && delta>=INT64_MAX) return hold;
    /* Preserve the central coefficient of finite quadratic reductions
       on re-entry. The two gamma values can overflow separately even
       though their product ratio has a small, finite value. */
    if(finite && delta>=20 && delta<4096 && isint(a,1) && op(f)==DIV &&
       op(left(f))==SUB && isint(right(left(f)),1) &&
       op(left(left(f)))==MUL && isint(left(left(left(f))),2) &&
       right(left(left(f)))==x && op(right(f))==MUL &&
       op(left(right(f)))==NUM && right(right(f))==x) return hold;
    if(finite && delta<20) {
        int m=mark();
        E y=fold(f,x,num64(a),(unsigned)delta+1);
        if(op(y)==NUM || op(y)==WIDE || (delta<12 && op(y)!=REAL) || contains_kind(f,REAL)) return y;
        rewind_pool(m);
    }
    int saved=mark();
    E y=closed(f,x,a,b);
    if(y) {
        if(finite || (op(b)==VAR && (isint(a,0) || isint(a,1)))) return y;
        return piece(node(LT,b,a),one(),y);
    }
    rewind_pool(saved);
    if(finite && delta<32 && !cas_sum_held(f)) return fold(f,x,num64(a),(unsigned)delta+1);
    return hold;
}
#endif

