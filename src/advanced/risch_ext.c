/* A failed extension is not a non-elementarity certificate. Keep each
   attempt in a separate lifetime so large fields do not accumulate. */
#include "qfield.h"
typedef E (*Extra)(E f,E x);
extern E risch_rational_extra(E,E);
extern E risch_coeff_extra(E,E);
extern E risch_algebraic_extra(E,E);
extern E risch_trig_extra(E,E);
extern E risch_tower_decide(E,E,bool *);
extern bool risch_modes_obstruction(E,E);
extern E risch_cycle(E,E,bool *);
extern E risch_cycle_polynomial(E,E,bool *);
extern E risch_log_power(E,E,bool *);
extern E risch_cycle_root(E,E,bool *);
extern E risch_cycle_primitive(E,E,bool *);
extern bool risch_cycle_ladder(E,E);
extern E risch_chart_extra(E,E);
extern E risch_polynomial_exp(E,E,bool *);
extern E risch_angles(E,E);
extern E risch_angle_harmonic(E,E,E);
extern E risch_principal(E,E);
extern E risch_exact(E,E);
E risch_cancel_factor_product(E f,E u);
/* Remove a known factor without distributing products over sums. */
static E cancel_factor(E f,E v) {
    if(f==v) return integer(1);
    if(op(v)==NEG) {
        E q=cancel_factor(f,left(v));
        return q?neg(q):0;
    }
    E a=left(f),b=right(f);
    if(op(f)==NEG) {
        E q=cancel_factor(a,v);
        return q?neg(q):0;
    }
    if(op(v)==NUM && num(v)) {
        E c=op(f)==MUL && op(a)==NUM?a:integer(1);
        E t=divide(c,v);
        if(op(t)!=NUM) return 0;
        return mul(t,c==a && op(f)==MUL?b:f);
    }
    if(op(f)==POW && a==v && cas_exact_den(b)==1 && num(b)>1)
        return power(a,integer(num(b)-1));
    if(op(f)!=MUL) return 0;
    E q=cancel_factor(a,v);
    if(q) return mul(q,b);
    q=cancel_factor(b,v);
    return q?mul(a,q):0;
}
/* Recover g/h^n from the normalized derivative or from the unreduced
   quotient rule. Only accept if the coefficient of h is exactly Dg. */
static E quotient_derivative(E f,E x) {
    E d0=op(f)==NEG?left(f):f;
    if(op(d0)==DIV && op(right(d0))==POW) {
        E q=right(d0),k=right(q);
        if(cas_exact_den(k)==1 && num(k)>0 && !(num(k)%2) && depends(q,x)) {
            E v=divide(integer(1),power(left(q),integer(num(k)/2)));
            E dv=diff(v,x);
            if(dv==f) return v;
            if(neg(dv)==f) return neg(v);
        }
    }
    E p=left(f),q=right(f);
    if(op(f)!=DIV || (op(p)!=ADD && op(p)!=SUB) || op(q)!=POW) return 0;
    E d=right(q),h=left(q);
    if(cas_exact_den(d)!=1 || num(d)<2 || !depends(h,x)) return 0;
    for(int i=0;i<2;i++) {
        int n=i?num(d)/2:num(d)-1;
        if(i && (num(d)%2 || num(d)==2)) break;
        E base=power(h,integer(num(d)-n));
        for(int j=0;j<2;j++) {
            E a=j?right(p):left(p),b=j?left(p):right(p);
            E da=cancel_factor(a,base);
            if(!da) continue;
            E dh=diff(h,x);
            if(isint(dh,0)) return 0;
            E g=risch_cancel_factor_product(b,dh);
            if(g && i) g=cancel_factor(g,cas_pow_int(h,n-1));
            if(!g) continue;
            g=cancel_factor(g,integer(n));
            if(!g) continue;
            if(op(p)==ADD || j) g=neg(g);
            if(j && op(p)==SUB) da=neg(da);
            if(diff(g,x)==da) return divide(g,cas_pow_int(h,n));
        }
    }
    return 0;
}
/* A quotient-rule term and a product-rule term need not stay grouped
   in a sum. Peel off only individually verified quotients and pass the
   signed remainder to the product search as one expression. */
typedef struct { E x,exact,rest; int room; } Parts;
static bool separate(Parts *s,E f,bool minus) {
    int k=op(f);
    if(--s->room<0) return false;
    if(k==ADD || k==SUB)
        return separate(s,left(f),minus) && separate(s,right(f),minus!=(k==SUB));
    if(k==NEG) return separate(s,left(f),!minus);
    E y=0;
    if(k==DIV && op(right(f))==POW && op(left(f))==SUB) {
        int saved=mark();
        y=quotient_derivative(f,s->x);
        if(y && diff(y,s->x)!=f) y=0;
        if(!y) rewind_pool(saved);
    }
    E *p=y?&s->exact:&s->rest;
    *p=binary(minus?SUB:ADD,*p,y?y:f);
    return true;
}
static E parts(E f,E x) {
    if(op(f)!=ADD && op(f)!=SUB) return 0;
    Parts s={x,integer(0),integer(0),20};
    if(!separate(&s,f,false) || isint(s.exact,0)) return 0;
    if(isint(s.rest,0)) return s.exact;
    E y=risch_exact(s.rest,x);
    return y?add(s.exact,y):0;
}
/* Reduce a local circle/hyperbola identity before counting independent
   modes. The outer dispatcher reuses the existing one-mode integrators. */
static E identity(E f) {
    int k=op(f);
    if(k<ADD || k>ABS) return 0;
    E a=left(f),b=right(f);
    if((k==ADD || k==SUB) && op(a)==POW && op(b)==POW &&
       isint(right(a),2) && isint(right(b),2) && left(left(a))==left(left(b))) {
        int u=op(left(a)),v=op(left(b));
        if((k==ADD && ((u==SIN && v==COS) || (u==COS && v==SIN))) ||
           (k==SUB && u==COSH && v==SINH)) return f;
    }
    E t=identity(a);
    return t || !b?t:identity(b);
}
static const Extra extra[]={
    risch_rational_extra, risch_coeff_extra, risch_algebraic_extra,
    risch_trig_extra, cas_constant_integral, quotient_derivative
};
static E attempt(E f,E x,int depth,bool *proved) {
    tick();
    CasCheckpoint check_base=cas_checkpoint();
    int base=check_base.pool,mem=check_base.mem;
    *proved=false;
    E value=risch_cycle(f,x,proved);
    scratch_release(mem);
    if(value) return retain_expr(base,value);
    rewind_pool(base);
    if(*proved) return 0;
    value=risch_int(f,x,proved);
    scratch_release(mem);
    if(value) return retain_expr(base,value);
    rewind_pool(base);
    if(*proved) return 0;
    value=risch_polynomial_exp(f,x,proved);
    scratch_release(mem);
    if(value) return retain_expr(base,value);
    rewind_pool(base);
    if(*proved) return 0;
    for(size_t i=0;i<sizeof extra/sizeof *extra;i++) {
        value=extra[i](f,x);
        scratch_release(mem);
        if(value) return retain_expr(base,value);
        rewind_pool(base);
    }
    value=risch_tower_decide(f,x,proved);
    scratch_release(mem);
    if(value) return retain_expr(base,value);
    rewind_pool(base);
    if(*proved) return 0;
    value=risch_chart_extra(f,x);
    scratch_release(mem);
    if(value) return retain_expr(base,value);
    rewind_pool(base);
    if(risch_modes_obstruction(f,x)) { *proved=true; return 0; }
    value=risch_log_power(f,x,proved);
    scratch_release(mem);
    if(value) return retain_expr(base,value);
    rewind_pool(base);
    if(*proved) return 0;
    value=risch_cycle_polynomial(f,x,proved);
    scratch_release(mem);
    if(value) return retain_expr(base,value);
    rewind_pool(base);
    if(*proved) return 0;
    value=risch_cycle_root(f,x,proved);
    scratch_release(mem);
    if(value) return retain_expr(base,value);
    rewind_pool(base);
    if(*proved) return 0;
    *proved=risch_cycle_ladder(f,x);
    cas_rewind(mem,base);
    if(*proved) return 0;
    /* A known elementary summand cannot cancel a certified obstruction.
       Two unknown remainders, on the other hand, might cancel. */
    int k=op(f);
    if((k==ADD || k==SUB) && depth<8) {
        bool p=false,q=false;
        E a=attempt(left(f),x,depth+1,&p);
        E b=attempt(right(f),x,depth+1,&q);
        if(a && b) return retain_expr(base,binary(k,a,b));
        *proved=(a && q) || (b && p);
        rewind_pool(base);
    }
    return 0;
}
E risch_plain(E f,E x,bool *proved) {
    E y=attempt(f,x,0,proved);
    if(y || *proved) return y;
    E pair=identity(f);
    if(!pair) return 0;
    do { f=subst(f,pair,integer(1)); } while((pair=identity(f)));
    return attempt(f,x,0,proved);
}
extern E risch_scale(E,E,bool *,bool);
extern E risch_inverse(E,E,bool *);
extern E risch_conic(E,E);
extern E risch_nested(E,E,bool *);
extern E risch_mixed_front(E,E,bool *);
extern E risch_parts(E,E,bool *);
/* Factor a known chain derivative without relying on multiplication
   order. Only cancel a product that occurs literally in the input. */
E risch_cancel_factor_product(E f,E u) {
    tick();
    if(op(u)!=MUL) return cancel_factor(f,u);
    E v=risch_cancel_factor_product(f,left(u));
    return v?risch_cancel_factor_product(v,right(u)):0;
}
static E chain(E f,E term,E x) {
    tick();
    int k=op(term);
    if(k==MUL) {
        E a=chain(f,left(term),x);
        return a?a:chain(f,right(term),x);
    }
    if(k!=EXP && k!=SIN && k!=COS && k!=SINH && k!=COSH) return 0;
    E u=left(term);
    if(!depends(u,x)) return 0;
    E r=cancel_factor(f,term);
    if(!r) return 0;
    E du=diff(u,x);
    E c=isint(du,1)?r:risch_cancel_factor_product(r,du);
    if(!c && !isint(du,0) && tower_zero(sub(r,du),x)) c=integer(1);
    if(!c || depends(c,x)) return 0;
    E y=k==EXP?term:k==SIN?neg(unary(COS,u)):k==COS?unary(SIN,u):
        unary(k==SINH?COSH:SINH,u);
    return mul(c,y);
}
/* Do not keep a dense rational polynomial pair alive on every link
   of a sum while looking for a substitution. The degrees alone are
   needed here, before recursing or taking the pullback. */
static __attribute__((noinline)) bool rational_generator(E a,E x) {
    QFrac q;
    return qf_read(a,x,&q) && (q.p.d || q.q.d);
}
/* Try a single lower generator not reached by the pure log/exp
   solver. After exact cancellation x is algebraic over an elementary
   extension of C(t), so negative certificates also transfer. */
static E pull(E f,E h,E x,bool *proved) {
    tick();
    int k=op(h);
    if(k<ADD || k>ABS) return 0;
    E a=left(h),b=right(h);
    if((k==LOG || k==EXP || k==ATAN) && depends(a,x)) {
        if(rational_generator(a,x)) {
            E t=var(':'),scale,g=cas_pull_factor(f,x,h,t,&scale,NULL);
            if(!g || isint(scale,0)) return 0;
            E y=risch_plain(g,t,proved);
            return y?mul(scale,subst(y,t,h)):0;
        }
    }
    E y=pull(f,a,x,proved);
    return y || *proved || !b?y:pull(f,b,x,proved);
}
/* Syntactically separate exponentials may otherwise force an extra
   level, or hide a cancellation in the logarithmic derivative. */
E collect_exp(E f,E *phase,int *count,bool inverse) {
    tick();
    int k=op(f);
    if(k==EXP) {
        *phase=binary(inverse?SUB:ADD,*phase,left(f));
        ++*count;
        return integer(1);
    }
    if(k==NEG) return neg(collect_exp(left(f),phase,count,inverse));
    if(k!=MUL && k!=DIV) return f;
    E a=collect_exp(left(f),phase,count,inverse);
    E b=collect_exp(right(f),phase,count,inverse!=(k==DIV));
    return binary(k,a,b);
}
/* A rational summand can hide an exact product or quotient.
   Integrate it separately only when both pieces are constructive. */
static E residual_sum(E f,E x) {
    if(op(f)!=ADD && op(f)!=SUB) return 0;
    for(int i=0;i<=1;i++) {
        E a=i?right(f):left(f),b=i?left(f):right(f);
        QFrac q;
        if(!qf_read(b,x,&q)) continue;
        E u=risch_exact(a,x);
        if(!u) u=risch_principal(a,x);
        if(!u) continue;
        bool ignored=false;
        E v=risch_plain(b,x,&ignored);
        if(v) return i?binary(op(f),v,u):binary(op(f),u,v);
    }
    return 0;
}
static E attempt_mode(E f,E x,bool *proved,bool strict) {
    CasCheckpoint check_before=cas_checkpoint();
    int before=check_before.pool,arena=check_before.mem;
    *proved=false;
    E y=risch_mixed_front(f,x,proved);
    if(!y && !*proved) y=risch_weighted(f,x,proved,true);
    scratch_release(arena);
    y=retain_expr(before,y);
    if(y || *proved) return y;
    y=risch_plain(f,x,proved);
    if(y || *proved) return y;
    E initial=f,reduced=risch_angles(f,x);
    if(reduced!=f) {
        f=reduced;
        /* Retry a newly exposed log|F| resonance constructively, without
           re-entering this dispatcher or transferring a negative result. */
        y=risch_angle_harmonic(initial,f,x);
        if(y) return y;
        y=risch_plain(f,x,proved);
        if(y || *proved) return y;
    }
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    y=risch_exact(initial,x);
    if(!y) y=residual_sum(initial,x);
    scratch_release(mem);
    y=retain_expr(saved,y);
    if(y) return y;
    y=risch_principal(f,x);
    if(y) return y;
    y=risch_parts(f,x,proved);
    scratch_release(mem);
    y=retain_expr(saved,y);
    if(y || *proved) return y;
    y=risch_cycle_primitive(f,x,proved);
    scratch_release(mem);
    y=retain_expr(saved,y);
    if(y || *proved) return y;
    y=risch_inverse(f,x,proved);
    scratch_release(mem);
    y=retain_expr(saved,y);
    if(y || *proved) return y;
    y=risch_conic(f,x);
    scratch_release(mem);
    y=retain_expr(saved,y);
    if(y) return y;
    y=risch_reverse(f,x);
    if(y) return y;
    y=risch_nested(f,x,proved);
    scratch_release(mem);
    y=retain_expr(saved,y);
    if(y || *proved) return y;
    if(op(f)==MUL) y=chain(f,f,x);
    if(!y) y=pull(f,f,x,proved);
    scratch_release(mem);
    y=retain_expr(saved,y);
    if(!y && !*proved && (op(f)==MUL || op(f)==DIV)) {
        int count=0;
        E phase=integer(0),r=collect_exp(f,&phase,&count,false);
        if(count>1) y=risch_plain(mul(r,unary(EXP,phase)),x,proved);
        scratch_release(mem);
        y=retain_expr(saved,y);
    }
    return y || *proved?y:risch_scale(f,x,proved,strict);
}
extern E risch_log_factors(E);
extern E curve_log_modes(E,E,bool *);
extern E risch_log_rates(E,E,bool *);
static bool sum_factor(E f) {
    if(op(f)==MUL) return sum_factor(left(f)) || sum_factor(right(f));
    return op(f)==ADD || op(f)==SUB;
}
E cas_risch_mode(E f,E x,bool *proved,bool strict) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    extern E risch_curve_early(E,E);
    *proved=false;
    extern E risch_hom611(E,E);
    extern E risch_exact611(E,E);
    extern E risch_affine612(E,E);
    extern E risch_square72(E,E);
    E y=risch_square72(f,x);
    scratch_release(mem);
    if(y) return retain_expr(saved,y);
    rewind_pool(saved);
    y=risch_affine612(f,x);
    scratch_release(mem);
    if(y) return retain_expr(saved,y);
    rewind_pool(saved);
    /* Test high normal poles before allocating a full field basis. */
    bool early_pole=op(f)==DIV && op(left(f))==NUM && op(right(f))==POW &&
        op(left(right(f)))==ADD && op(right(right(f)))==NUM && den(right(right(f)))==1;
    if(early_pole) {
        risch_mixed68(f,x,proved);
        cas_rewind(mem,saved);
        if(*proved) return 0;
    }
    /* Try direct descent before allocating a general curve basis. */
    bool graded=op(f)==DIV && op(right(f))==MUL &&
        (op(left(f))==SUB || op(left(f))==ADD) && sum_factor(right(f));
    bool exp_exact=op(f)==DIV && op(left(f))==MUL && op(left(left(f)))==EXP;
    if(graded) y=risch_hom611(f,x);
    else if(exp_exact) y=risch_exact611(f,x);
    scratch_release(mem);
    if(y) return retain_expr(saved,y);
    rewind_pool(saved);
    y=risch_curve_early(f,x);
    scratch_release(mem);
    if(y) return retain_expr(saved,y);
    rewind_pool(saved);
    /* A conic chart can have far greater nesting depth than the
       original product. Reduce the shared cyclic character first. */
    extern E risch_curve_product(E,E,bool *,bool);
    y=risch_curve_product(f,x,proved,true);
    scratch_release(mem);
    if(y || *proved) return retain_expr(saved,y);
    rewind_pool(saved);
    y=attempt_mode(f,x,proved,strict);
    if(y || *proved) return y;
    cas_rewind(mem,saved);
    y=risch_weighted(f,x,proved,false);
    if(y || *proved) return y;
    cas_rewind(mem,saved);
    E g=risch_log_factors(f);
    if(g!=f) {
        y=attempt_mode(g,x,proved,strict);
        if(y || *proved) return y;
    }
    cas_rewind(mem,saved);
    y=curve_log_modes(f,x,proved);
    if(y || *proved) return y;
    cas_rewind(mem,saved);
    y=risch_log_rates(f,x,proved);
    scratch_release(mem);
    if(!y && !*proved) {
        extern E risch_curve_weight(E,E);
        rewind_pool(saved);
        y=risch_curve_weight(f,x);
        if(!y) {
            cas_rewind(mem,saved);
            y=risch_curve_product(f,x,proved,false);
        }
        scratch_release(mem);
    }
    if(!y && !*proved) {
        rewind_pool(saved);
        y=risch_real_rate67(f,x,proved);
        scratch_release(mem);
    }
    if(!y && !*proved) {
        rewind_pool(saved);
        y=risch_power_poly(f,x,proved);
        E normalized=y || *proved?0:risch_power_exp(f,x);
        if(normalized) y=attempt_mode(normalized,x,proved,strict);
        scratch_release(mem);
    }
    if(!y && !*proved) {
        rewind_pool(saved);
        y=risch_split67(f,x);
        scratch_release(mem);
    }
    if(!y && !*proved) {
        rewind_pool(saved);
        E v=risch_const68(f);
        if(v) y=attempt_mode(v,x,proved,strict);
        scratch_release(mem);
    }
    if(!y && !*proved) {
        rewind_pool(saved);
        y=risch_pull68(f,x);
        scratch_release(mem);
    }
    if(!y && !*proved) {
        rewind_pool(saved);
        y=risch_cover68(f,x);
        scratch_release(mem);
    }
    if(!y && !*proved) {
        rewind_pool(saved);
        extern E risch_logpower69(E,E,bool *);
        y=risch_logpower69(f,x,proved);
        scratch_release(mem);
    }
    if(!y && !*proved) {
        rewind_pool(saved);
        extern E risch_logode69(E,E,bool *);
        y=risch_logode69(f,x,proved);
        scratch_release(mem);
    }
    if(!y && !*proved) {
        rewind_pool(saved);
        extern E risch_conic610(E,E);
        y=risch_conic610(f,x);
        scratch_release(mem);
    }
    if(!y && !*proved) {
        rewind_pool(saved);
        extern E risch_log610(E,E);
        y=risch_log610(f,x);
        scratch_release(mem);
    }
    if(!y && !*proved && !graded) {
        rewind_pool(saved);
        y=risch_hom611(f,x);
        scratch_release(mem);
    }
    if(!y && !*proved) {
        rewind_pool(saved);
        extern E risch_binomial611(E,E,bool *);
        y=risch_binomial611(f,x,proved);
        scratch_release(mem);
    }
    if(!y && !*proved && !exp_exact) {
        rewind_pool(saved);
        y=risch_exact611(f,x);
        scratch_release(mem);
    }
    if(!y && !*proved) {
        rewind_pool(saved);
        extern E risch_gauge612(E,E);
        y=risch_gauge612(f,x);
        scratch_release(mem);
    }
    if(!y && !*proved) {
        rewind_pool(saved);
        y=parts(f,x);
        scratch_release(mem);
    }
    if(!y && !*proved) {
        rewind_pool(saved);
        extern E risch_composite614(E,E);
        y=risch_composite614(f,x);
        scratch_release(mem);
    }
    if(!y && !*proved && !early_pole) {
        rewind_pool(saved);
        y=risch_mixed68(f,x,proved);
        scratch_release(mem);
    }
    if(!y && !*proved) {
        rewind_pool(saved);
        extern E risch_logphase610(E,E,bool *,E *);
        E v=risch_logphase610(f,x,proved,&y);
        if(v) y=attempt_mode(v,x,proved,strict);
        scratch_release(mem);
    }
    if(!y && !*proved && op(f)==DIV) {
        extern E risch_origin617(E,E);
        cas_rewind(mem,saved);
        extern E risch_exponential617(E,E);
        y=contains_kind(f,EXP)?risch_exponential617(f,x):risch_origin617(f,x);
        scratch_release(mem);
    }
    if(!y && !*proved) {
        extern E risch_recorded617(E,E);
        cas_rewind(mem,saved);
        y=risch_recorded617(f,x);
        scratch_release(mem);
    }
    if(!y && !*proved) {
        extern E risch_single735(E,E);
        rewind_pool(saved);
        y=risch_single735(f,x);
        scratch_release(mem);
    }
    return retain_expr(saved,y);
}
E cas_risch(E f,E x,bool *proved) {
    extern E risch_large_tangent(E,E,bool *);
    *proved=false;
    E y=risch_large_tangent(f,x,proved);
    if(y || *proved) return y;
    y=cas_risch_mode(f,x,proved,false);
    if(!y && !*proved) y=risch_gain(f,x,0,0,proved);
    return y || *proved?y:risch_rad_laurent(f,x,0,0,proved);
}
