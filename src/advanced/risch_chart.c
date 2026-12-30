/* Rational pullbacks beyond a fixed coefficient field. Identify a
   common real root of an affine expression, or an exponential of a
   rational multiple of x. Exponent offsets remain in the constant field. */
#include "integrate.h"
extern E risch_rational_extra(E,E);
extern E risch_coeff_extra(E,E);

typedef struct { E x,t,base,slope,offset; int scale; bool exp; } Chart;
static E one(void) { return integer(1); }
static E zero(void) { return integer(0); }
static bool affine(E a,E x) {
    if(a==x || op(a)==NUM) return true;
    E l=left(a),r=right(a);
    switch(op(a)) {
    case NEG: return affine(l,x);
    case ADD: case SUB: return affine(l,x) && affine(r,x);
    case MUL: return (op(l)==NUM && affine(r,x)) || (op(r)==NUM && affine(l,x));
    case DIV: return op(r)==NUM && !isint(r,0) && affine(l,x);
    default: return false;
    }
}
/* Collect all fractional powers of one affine radicand.  In the
   first pass x itself contributes no denominator.  In the second
   pass, t^N=a*x+b recovers the uncovered x as (t^N-b)/a.  Never
   split a fractional power over products or nested roots. */
static E convert(Chart *c,E f) {
    tick();
    E x=c->x,t=c->t;
    if(!depends(f,x)) return f;
    int k=op(f);
    E a=left(f),b=right(f),u=0,offset=zero();
    if(c->exp && k==EXP) {
        if(!affine(a,x)) return 0;
        E slope=diff(a,x);
        if(op(slope)!=NUM || isint(slope,0)) return 0;
        if(t) {
            offset=subst(a,x,zero());
            if(op(offset)!=NUM) return 0;
        }
        u=slope;
    }
    if(!c->exp) {
        if(f==x && (!t || c->base!=x)) {
            if(!t) return one();
            if(!cas_strict_sign(c->slope)) return 0;
            return divide(sub(power(t,integer(c->scale)),c->offset),c->slope);
        }
        if(f==c->base) u=one();
        else if(k==SQRT || (k==POW && cas_exact_den(b)>1)) {
            if(!c->base) c->base=a;
            if(a!=c->base) return 0;
            u=k==SQRT?rat(1,2):b;
        } else if(t && k==POW && a==c->base && cas_exact_den(b)==1) u=b;
    }
    if(u) {
        if(!t) {
            int r=den(u),s=c->scale;
            while(s) { int v=r%s; r=s; s=v; }
            int64_t m=(int64_t)c->scale/r*den(u);
            if(m>INT32_MAX) return 0;
            c->scale=(int)m;
            return one();
        }
        int64_t e=(int64_t)(c->scale/den(u))*num(u);
        if(e< -INT32_MAX || e>INT32_MAX) return 0;
        E v=power(t,integer((int)e));
        return c->exp && !isint(offset,0)?mul(unary(EXP,offset),v):v;
    }
    if(k<ADD || k>NEG || (k==POW && (cas_exact_den(b)!=1))) return 0;
    E leftpart=convert(c,a);
    if(!leftpart) return 0;
    if(k==NEG) return t?neg(leftpart):one();
    E rightpart=convert(c,b);
    if(!rightpart) return 0;
    return t?binary(k,leftpart,rightpart):one();
}
static E chart(E f,E x,bool exponential) {
    Chart c={.x=x,.scale=1,.exp=exponential,.slope=one()};
    if(!convert(&c,f) || (!exponential && c.scale==1)) return 0;
    c.t=var('#');
    if(!exponential && c.base!=x) {
        /* A lone power already has the shorter real power rule,
           including when it appears as one summand of a larger input. */
        if(op(f)==SQRT || (op(f)==POW && left(f)==c.base)) return 0;
        if(polynomial_order(c.base,x)!=1 || depends(f,c.t) ||
           contains_kind(f,REAL) || contains_kind(f,IMAG) ||
           contains_kind(f,INF) || contains_kind(f,PIECE)) return 0;
        c.slope=diff(c.base,x);
        c.offset=subst(c.base,x,zero());
        if(isint(c.slope,0) || depends(c.slope,x) ||
           contains_kind(c.slope,REAL) || contains_kind(c.offset,REAL)) return 0;
    }
    E v=convert(&c,f);
    if(!v || (!exponential && c.base!=x && (depends(v,x) || contains_kind(v,REAL)))) return 0;
    if(exponential) {
        E scale=integer(c.scale);
        if(op(v)==DIV) v=divide(mul(scale,divide(left(v),c.t)),right(v));
        else v=mul(scale,divide(v,c.t));
    }
    else v=mul(v,mul(integer(c.scale),power(c.t,integer(c.scale-1))));
    E a=risch_rational_extra(v,c.t);
    if(!a) a=risch_coeff_extra(v,c.t);
    if(!a) return 0;
    E back=exponential?unary(EXP,divide(x,integer(c.scale))):power(c.base,rat(1,c.scale));
    E y=divide(subst(a,c.t,back),c.slope);
    /* A zero slope makes the entire integrand constant if every x
       was covered. Retain f instead of eagerly evaluating a possibly
       singular specialization on an inactive branch. */
    return cas_strict_sign(c.slope)?y:piece(node(EQ,c.slope,zero()),mul(x,f),y);
}
/* sqrt(x^(2p/q)) for q odd must become |x|^(p/q). If the entire
   integrand is even and regular at zero, integrate on the positive
   side and reflect its primitive after matching the constant there. */
static E find_even(E f,E x) {
    if(!depends(f,x) || op(f)<ADD || op(f)>ABS) return 0;
    E a=left(f);
    if(op(f)==ABS && a==x) return f;
    if(op(f)==SQRT && op(a)==POW && left(a)==x && op(right(a))==NUM) {
        E p=right(a);
        if(den(p)%2 && num(p)>0 && num(p)%2==0) return f;
    }
    E t=find_even(a,x);
    return t?t:find_even(right(f),x);
}
static E reflect(E f,E x) {
    E u=find_even(f,x);
    if(!u) return 0;
    E t=var('#'),v=t;
    if(op(u)==SQRT) v=power(t,divide(right(left(u)),integer(2)));
    E g=subst(f,u,v);
    if(depends(g,x) || !isfinite(numeric(g,t,0))) return 0;
    bool proved=false;
    E y=risch_int(g,t,&proved);
    if(!y || !isfinite(numeric(y,t,0))) return 0;
    y=sub(y,subst(y,t,zero()));
    return piece(node(LT,x,zero()),neg(subst(y,t,neg(x))),subst(y,t,x));
}
E risch_chart_extra(E f,E x) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    for(int i=0;i<2;i++) {
        E result=chart(f,x,i);
        scratch_release(mem);
        if(result) return result;
        rewind_pool(saved);
    }
    return reflect(f,x);
}
