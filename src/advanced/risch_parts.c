/* A single primitive factor. All reductions here are equivalences:
   d(V L) = L dV + V dL, or a locally invertible change of variable.
   An obstruction for dV alone would say nothing about L dV. */
#include "qfield.h"
extern E risch_plain(E,E,bool *);
extern E risch_affine_slope(E,E);
extern E risch_primitive_term(E,E);
extern bool risch_log_wave(E,E);
extern E risch_log_harmonic(E,E,bool *);
extern bool risch_upper_log(E,E);
extern bool risch_primitive_pole(E,E);
extern bool risch_moving_log(E,E,E,bool);

static E take(E f,E x,E *l)
{
    tick();
    if(*l) return f;
    int k=op(f);
    if((k==LOG || (k>=ASIN && k<=ATAN)) && depends(f,x)) {
        *l=f;
        return integer(1);
    }
    if(k==NEG) return neg(take(left(f),x,l));
    if(k!=MUL && k!=DIV) return f;
    E a=take(left(f),x,l);
    E b=k==MUL?take(right(f),x,l):right(f);
    return binary(k,a,b);
}

/* For L' in Q(x) with simple poles, L is transcendental. If R L is
   elementary, the coefficient of L in Liouville's decomposition gives
   R = Y' + c L' with Y rational. With square-free denominators the
   proper parts must therefore be proportional. */
static bool incompatible(E r,E h,E x)
{
    QFrac a,b;
    if(!qf_read(r,x,&a) || !a.q.d || !qf_read(h,x,&b) || !b.q.d ||
       !squarefree_mod(a.q.c,a.q.d) || !squarefree_mod(b.q.c,b.q.d) ||
       !qp_divrem(&a.p,&a.q,NULL) || !qp_divrem(&b.p,&b.q,NULL) ||
       qp_zero(&a.p) || qp_zero(&b.p)) return false;
    if(a.q.d!=b.q.d || memcmp(a.q.c,b.q.c,(a.q.d+1)*sizeof(E))) return true;
    if(a.p.d!=b.p.d) return true;
    E c=divide(a.p.c[a.p.d],b.p.c[b.p.d]);
    return op(c)==NUM && qp_scale(&b.p,c) && memcmp(a.p.c,b.p.c,(a.p.d+1)*sizeof(E));
}

/* A logarithm or arctangent with a genuine simple pole in its rational
   derivative remains primitive in a tower of algebraic and exponential
   generators. At an algebraic step use normalized trace. At a purely
   transcendental exponential step z, Dz/z in the lower field, the
   constant Laurent coefficient at z=0 commutes with D. Both descend a
   hypothetical primitive through one step. This also covers nested
   circular and hyperbolic functions via complex exponentials. */
static bool exponential_field(E f,E x)
{
    tick();
    int k=op(f);
    if(k==NUM || k==PI || k==EULER || k==WIDE || f==x) return true;
    if((k>=SIN && k<=TAN) || (k>=SINH && k<=EXP))
        return exponential_field(left(f),x);
    if(k==POW && cas_exact_num(left(f))>0)
        return exponential_field(right(f),x);
    if(k==NEG || k==SQRT || (k==POW && op(right(f))==NUM))
        return exponential_field(left(f),x);
    return k>=ADD && k<=DIV && exponential_field(left(f),x) &&
        exponential_field(right(f),x);
}
static E single(E f,E x,bool *proved)
{
    E l=0,r=take(f,x,&l);
    if(!l) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E h=diff(l,x);
    if(incompatible(r,h,x)) { *proved=true; return 0; }
    bool ignored=false;
    E v=depends(r,x)?risch_plain(r,x,&ignored):mul(x,r);
    scratch_release(mem);
    QFrac q;
    if(ignored && qf_read(h,x,&q) && q.q.d && squarefree_mod(q.q.c,q.q.d) &&
       exponential_field(r,x)) { *proved=true; return 0; }
    if(v) {
        E rest=risch_plain(mul(v,h),x,proved);
        if(rest) return sub(mul(l,v),rest);
        if(*proved) return 0;
    }
    rewind_pool(saved);
    scratch_release(mem);
    if(left(l)!=x || op(l)==LOG || !qf_read(r,x,&q)) return 0;
    E t=var('@');
    E u=unary(op(l)==ASIN?SIN:op(l)==ACOS?COS:TAN,t);
    E g=mul(mul(t,subst(r,x,u)),diff(u,t));
    E y=risch_plain(g,t,proved);
    return y?subst(y,t,l):0;
}

/* Multiplication may pull the numeric coefficient of DU to the
   outside of DU*wave. Put it back before comparing the derivative. */
static E coefficient(E *f) {
    if(op(*f)==NEG) {
        *f=left(*f);
        return integer(-1);
    }
    if(op(*f)==MUL && op(left(*f))==NUM) {
        E c=left(*f);
        *f=right(*f);
        return c;
    }
    return integer(1);
}
static E derivative_scale(E f,E u,E x)
{
    E h=diff(u,x);
    if(tower_zero(sub(f,h),x)) return integer(1);
    E a=coefficient(&f),b=coefficient(&h);
    if(a==b || isint(b,0)) return 0;
    return tower_zero(sub(f,h),x)?divide(a,b):0;
}

/* Positive pullback through a mixed primitive or its argument.
   For example U'=1+cos(x)+(1+cos(x))/(x+sin(x)) cancels exactly
   from U' log(U)^n with U=x+sin(x)+log(x+sin(x)). The inverse of
   U need not be elementary, so never transfer a negative answer. */
static E log_pull(E f,E x,E l)
{
    E a=left(l),t=var('~');
    if(op(l)==LOG && op(a)==ABS) a=left(a);
    if(x==t) return 0;
    if(op(f)==DIV) {
        E d=right(f),c=derivative_scale(left(f),d,x);
        if(c) return mul(c,cas_log_abs(d));
        if(op(d)==ADD && (isint(left(d),1) || isint(right(d),1))) {
            E p=isint(left(d),1)?right(d):left(d);
            if(op(p)==POW && isint(right(p),2) &&
               (c=derivative_scale(left(f),left(p),x)))
                return mul(c,unary(ATAN,left(p)));
        }
    }
    if(a==x) return 0;
    for(int j=0;j<2;j++) {
        E u=j?l:a,c;
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        E g=cas_pull_factor(f,x,u,t,&c,NULL);
        /* A reordered rational factor can hide the exact derivative. */
        if(!g && op(f)==MUL) for(int i=0;i<2;i++) {
            E v=subst(i?left(f):right(f),u,t),w=i?right(f):left(f);
            if(!depends(v,x) && depends(v,t) && (c=derivative_scale(w,u,x))) {
                g=v; break;
            }
        }
        bool ignore=false;
        E y=g?risch_plain(g,t,&ignore):0;
        scratch_release(mem);
        if(y) return mul(c,subst(y,t,u));
        rewind_pool(saved);
    }
    return 0;
}

/* If L'=h and L is primitive over K, translation L -> L+1 fixes K.
   The n-th forward difference of P(L) is n! times its leading
   coefficient. Thus an obstruction for that coefficient is decisive.
   If it instead has a primitive v in K, subtract D(v L^n) and descend.
   Each step also constructs a verifiable positive answer. */
static E log_polynomial(E f,E x,bool *proved)
{
    E l=risch_primitive_term(f,x);
    if(!l) return 0;
    E h=diff(l,x);
    E t=var('~'),g=subst(f,l,t);
    int n=polynomial_order(g,t);
    if(n<1 || n>ROOT_DEG) return 0;
    E *b=cas_dense_poly(g,t,&n);
    if(n<1) return risch_plain(b[0],x,proved);
    QFrac q;
    if(!qf_read(h,x,&q)) {
        /* For P(x,L) in the moving-pole case, translate L by 1
           repeatedly. The (n-1)-st difference is n! b_n L plus
           a rational function, so the linear obstruction suffices. */
        bool rational=qf_read(b[n],x,&q) && !qp_zero(&q.p);
        bool poles=rational && q.q.d;
        for(int i=n-1;i>=0 && rational;i--) rational=qf_read(b[i],x,&q);
        if(rational && risch_moving_log(l,h,x,poles)) { *proved=true; return 0; }
        if(n!=1) return 0;
        /* Integrate P*L+Q as V*L + integral(Q-V*DL). In
           particular Q can cancel a non-elementary remainder. */
        bool ignored=false;
        E v=risch_plain(b[1],x,&ignored);
        if(!v) return 0;
        E r=cas_sub_mul(b[0],v,h);
        if(isint(r,0) || tower_zero(r,x)) return mul(v,l);
        if(isint(b[0],0)) return 0;
        E u=risch_plain(r,x,proved);
        return u?add(mul(v,l),u):0;
    }
    if(!q.q.d || !squarefree_mod(q.q.c,q.q.d)) return 0;
    for(int i=0;i<=n;i++) if(!exponential_field(b[i],x)) return 0;
    E out=integer(0);
    for(int i=n;i>=0;i--) {
        if(isint(b[i],0)) continue;
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        E v=risch_plain(b[i],x,proved);
        scratch_release(mem);
        if(!v || (i && !exponential_field(v,x))) return 0;
        v=retain_expr(saved,v);
        out=cas_add_mul(out,v,cas_pow_int(l,i));
        if(i) b[i-1]=sub(b[i-1],mul(integer(i),mul(v,h)));
    }
    return out;
}
/* Apply the exact substitution U' U^c on each valid open real
   branch, retaining the calculator's odd-denominator convention. */
static E algebraic_chain(E f,E x) {
    E scale=coefficient(&f);
    int k=op(f);
    if(k!=DIV && k!=MUL) return 0;
    for(int i=0;i<1+(k==MUL);i++) {
        E w=i?left(f):right(f),r=i?right(f):left(f),c=0;
        if(op(w)==SQRT) c=rat(1,2);
        if(op(w)==POW && op(right(w))==NUM) c=right(w);
        if(!c || !depends(left(w),x)) continue;
        E u=left(w);
        if(!risch_primitive_term(u,x)) continue;
        E a=derivative_scale(mul(scale,r),u,x);
        if(!a) continue;
        E p=binary(k==DIV?SUB:ADD,integer(1),c);
        if(op(p)!=NUM) continue;
        return mul(a,isint(p,0)?cas_log_abs(u):divide(power(u,p),p));
    }
    return 0;
}
/* U' times a wave of c log|U| + b. Preserve the original wave and
   the actual sign of U, including on negative real branches. */
static E logarithmic_chain(E f,E x) {
    E factor=coefficient(&f);
    bool product=op(f)==MUL;
    for(int i=0;i<(product?2:1);i++) {
        E w=!product?f:i?left(f):right(f),r=!product?integer(1):i?right(f):left(f);
        int k=op(w);
        if(k!=SIN && k!=COS && k!=SINH && k!=COSH && k!=EXP) continue;
        E p=left(w),l=risch_primitive_term(p,x),t=var('~');
        if(!l || op(l)!=LOG || x==t) continue;
        E g=subst(p,l,t);
        if(depends(g,x) || polynomial_order(g,t)!=1) continue;
        E c=diff(g,t),u=left(l);
        if(op(c)!=NUM || !num(c)) continue;
        if(op(u)==ABS) u=left(u);
        r=mul(factor,r);
        E a=derivative_scale(r,u,x);
        if(!a && !product) {
            E scale=risch_affine_slope(u,x);
            if(scale) a=divide(r,scale);
        }
        if(!a) continue;
        E one=integer(1);
        if(k==SIN || k==COS) {
            E v=mul(c,unary(k==SIN?COS:SIN,p));
            return mul(mul(a,u),divide(k==SIN?sub(w,v):add(w,v),cas_add_mul(one,c,c)));
        }
        E b=isint(c,-1)?l:divide(one,add(one,c));
        E y=mul(unary(EXP,p),b);
        if(k!=EXP) {
            E d=isint(c,1)?l:divide(one,sub(one,c));
            y=mul(rat(1,2),binary(k==SINH?SUB:ADD,y,mul(unary(EXP,neg(p)),d)));
        }
        return mul(mul(a,u),y);
    }
    return 0;
}
E risch_mixed_front(E f,E x,bool *proved)
{
    if(risch_log_wave(f,x)) { *proved=true; return 0; }
    E y=risch_log_harmonic(f,x,proved);
    if(y || *proved) return y;
    E l=op(f)==MUL?right(f):f;
    if((op(l)!=LOG && op(l)!=ATAN) || !risch_upper_log(l,x)) return 0;
    if(f==l) *proved=true;
    else if(left(f)==diff(left(l),x)) return log_pull(f,x,l);
    return 0;
}
E risch_parts(E f,E x,bool *proved)
{
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E y=single(f,x,proved);
    if(y || *proved) return y;
    cas_rewind(mem,saved);
    y=log_polynomial(f,x,proved);
    if(y || *proved) return y;
    cas_rewind(mem,saved);
    E l=op(f)==POW?left(f):f,u=0;
    if(op(l)==LOG || op(l)==ATAN) {
        u=left(l);
        if(op(l)==LOG && op(u)==ABS) u=left(u);
    } else if(op(f)==DIV && !depends(left(f),x)) u=right(f);
    if(u) {
        E c=risch_affine_slope(u,x),t=var('~');
        if(c && t!=x) {
            E g=subst(f,u,t);
            bool ignored=false;
            y=!depends(g,x)?risch_plain(g,t,&ignored):0;
            if(y) return divide(subst(y,t,u),c);
        }
        cas_rewind(mem,saved);
    }
    if(op(f)==MUL || op(f)==DIV || op(f)==NEG || op(f)==SIN || op(f)==COS ||
       op(f)==SINH || op(f)==COSH || op(f)==EXP) {
        y=algebraic_chain(f,x);
        if(!y) y=logarithmic_chain(f,x);
        if(y) return y;
        cas_rewind(mem,saved);
        l=risch_primitive_term(f,x);
        if(l && (y=log_pull(f,x,l))) return y;
        if(risch_primitive_pole(f,x)) *proved=true;
    }
    return 0;
}
