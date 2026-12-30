#include "integrate.h"
static E one(void) { return integer(1); }
static E zero(void) { return integer(0); }
static E sq(E x) { return power(x,integer(2)); }
static E infinity(int sign) {
    E r=node(INF,0,0);
    return sign<0?neg(r):r;
}
static bool whole(E e) { return cas_exact_den(e)==1; }

/* A closed form for sums of powers. Higher powers use finite differences. */
static E prefix(E t,int d) {
    if(!d) return t;
    E a=mul(t,add(t,one()));
    if(d==1) return divide(a,integer(2));
    if(d==2) return divide(mul(a,add(mul(integer(2),t),one())),integer(6));
    if(d==3) return sq(divide(a,integer(2)));
    E vals[9],ans=zero(),choose=one();
    for(int i=0;i<=d;i++) vals[i]=power(integer(i+1),integer(d));
    for(int j=0;j<=d;j++) {
        choose=divide(mul(choose,sub(t,integer(j))),integer(j+1));
        ans=cas_add_mul(ans,vals[0],choose);
        for(int i=0;i<d-j;i++) vals[i]=sub(vals[i+1],vals[i]);
    }
    return ans;
}
static E sum_terms(E f,E x,E a,E b) {
    tick();
    bool inf=op(b)==INF;
    E len=add(sub(b,a),one());
    if(whole(a)&&whole(b)&&num(b)<num(a)) return zero();
#ifdef CAS_GIII
    if(inf && whole(a) && num(a)<0)
        return sum_terms(cas_sum_replace(f,x,add(x,a),false),x,zero(),b);
    if(inf && whole(a) && contains_kind(f,ABS) && !cas_sum_held(f))
        f=cas_sum_replace(f,unary(ABS,x),x,false);
    /* Re-enter a real logarithmic trace as one finite sum. The
       trigonometric angle and the bounds enumerate conjugate pairs. */
    if((isint(a,0) || isint(a,1)) && whole(b) && num(b)>=1 &&
       (((op(f)==ADD || op(f)==SUB) && op(left(f))==MUL) ||
        (op(f)==MUL && op(left(f))==POW && isint(left(left(f)),-1) &&
         right(left(f))==x && isint(a,0))) &&
       contains_kind(f,ATAN) && contains_kind(f,LOG) &&
       contains_kind(f,SIN) && contains_kind(f,COS) &&
       (contains_kind(f,PI) || contains_kind(f,REAL)) && depends(f,x) &&
       cas_sum_parameters(f,x))
        return cas_finite_sum(f,x,a,b);
    E picked=cas_index_fold(FINITE_SUM,f,x,a,b);
    if(picked) return picked;
    /* The symbolic constant must stay inside this binder. In particular
       do not split a large factorial out as a standalone coefficient. */
    if(!inf && ((whole(a) && whole(b) && num(b)-((int64_t)num(a))>=2 &&
        op(f)==MUL && contains_kind(f,POW) && cas_nested_weight712(f,x)) ||
        cas_logrow713(f,x,a,b,NULL,NULL) || cas_sinhrow713(f,x,a,b) || cas_keep_factorials(f,b) || cas_odd_arg(f,x,a,b) ||
       (whole(b) && num(b)>=15 && (op(f)==MUL || op(f)==NEG) && cas_sec_keep(f,x,a,b))))
        return cas_finite_sum(f,x,a,b);
#endif
    if(!depends(f,x)) {
#ifdef CAS_GIII
        if(inf && contains_kind(f,VAR) && !contains_kind(f,IMAG))
            return piece(node(EQ,f,zero()),zero(),node(DIVERGES,0,0));
#endif
        if(inf && !isint(f,0)) return fail("Divergent series");
        return mul(len,f);
    }
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E u=view_f.x,v=view_f.y;
#ifdef CAS_GIII
    if(!inf && (k==FINITE_SUM || (k==DIV && op(u)==POLE_TRACE)))
        return cas_finite_sum(f,x,a,b);
    int save=mark();
    E extended=sum_extended(f,x,a,b);
    if(extended) return extended;
    rewind_pool(save);
    if(inf && whole(a) && num(a)>1 && k==DIV &&
       ((op(v)==FACT && left(v)==x) ||
        (op(v)==POW && left(v)==x && whole(right(v)) && num(right(v))>1))) {
        E total=sum_terms(f,x,one(),b);
        return sub(total,sum_terms(f,x,one(),integer(num(a)-1)));
    }
    if((k==DIV || k==MUL) && (op(u)==ADD || op(u)==SUB) &&
       ((op(v)==POW && right(v)==x && !depends(left(v),x)) ||
        (k==DIV && op(v)==FACT && left(v)==x))) {
        E l=sum_terms(binary(k,left(u),v),x,a,b);
        E r=sum_terms(binary(k,right(u),v),x,a,b);
        return binary(op(u),l,r);
    }
    if(k==DIV && op(v)==POW && right(v)==x && !depends(left(v),x) &&
       op(u)==POW && right(u)==x && !depends(left(u),x))
        return sum_terms(power(divide(left(u),left(v)),x),x,a,b);
#endif
    if(inf && k==DIV && op(v)==FACT && left(v)==x && (isint(a,0)||isint(a,1))) {
        E base=isint(u,1)?one():op(u)==POW && right(u)==x?left(u):0;
        if(base && !depends(base,x)) return sub(unary(EXP,base),a);
    }
    if(k==NEG) return neg(sum_terms(u,x,a,b));
    if(k==MUL && !depends(u,x)) return mul(u,sum_terms(v,x,a,b));
    if(k==MUL && !depends(v,x)) return mul(v,sum_terms(u,x,a,b));
    if(k==DIV && !depends(v,x)) return divide(sum_terms(u,x,a,b),v);
    if(k==DIV && !depends(u,x) && v==mul(x,add(x,one())))
        return sum_terms(sub(divide(u,x),divide(u,add(x,one()))),x,a,b);
    if(k==SUB && op(u)==DIV && !depends(left(u),x) && right(u)==x &&
       subst(u,x,add(x,one()))==v && whole(a)) {
        if(num(a)<=0 && (inf || (whole(b) && num(b)>=-1))) return fail("Divide by zero");
        if(!inf) return sub(subst(u,x,a),subst(u,x,add(b,one())));
        if(num(a)>0) return subst(u,x,a);
    }
    if(k==ADD || k==SUB) return binary(k,sum_terms(u,x,a,b),sum_terms(v,x,a,b));
    if(!inf && (f==x || (k==POW && u==x && whole(v) && num(v)>0 && num(v)<=8))) {
        int d=f==x ? 1 : num(v);
        return sub(prefix(b,d),prefix(sub(a,one()),d));
    }
    if(k==DIV && !depends(u,x) && op(v)==POW && right(v)==x && !depends(left(v),x))
        return mul(u,sum_terms(power(divide(one(),left(v)),x),x,a,b));
    if(k==POW && !depends(u,x) && (op(v)==ADD || op(v)==SUB) &&
       left(v)==x && !depends(right(v),x))
        return sum_terms(power(u,x),x,binary(op(v),a,right(v)),
                         inf?b:binary(op(v),b,right(v)));
    if(k==POW && !depends(u,x) && v==x) {
        if(isint(u,1)) return inf?fail("Divergent series"):len;
#ifdef CAS_GIII
        if(inf && contains_kind(u,VAR) && !contains_kind(u,IMAG)) {
            extern E cas_series_ratio73(E,E,int);
            return cas_series_ratio73(u,divide(power(u,a),sub(one(),u)),0);
        }
#endif
        if(inf && op(u)!=VAR && !(fabs(numeric(u,0,0))<1)) return fail("Need |ratio| < 1");
        return divide(sub(power(u,a),inf?zero():power(u,add(b,one()))),sub(one(),u));
    }
#ifdef CAS_GIII
    if(inf && (f==x || (k==POW && u==x && whole(v) && num(v)>0)))
        return fail("Divergent series");
#endif
    if(inf && isint(a,1)) {
        E p=cas_pi();
        int d=0;
        if(k==DIV && isint(u,1) && op(v)==POW && left(v)==x && whole(right(v)))
            d=num(right(v));
        if(k==POW && u==x && whole(v)) d=-num(v);
        if(d==2 || d==4 || d==6)
            return divide(cas_pow_int(p,d),integer(d==2?6:d==4?90:945));
    }
#ifdef CAS_GIII
    if(!inf && (!whole(a)||!whole(b))) return cas_finite_sum(f,x,a,b);
#endif
    if(!whole(a)||!whole(b)) return fail("No series rule");
    int64_t count=(int64_t)num(b)-num(a)+1;
#ifndef CAS_GIII
    if(count>4096) return fail("Sum work limit");
#else
    E variable;
    if(count>16384 || (count>32 && cas_sum_parameters(f,x)) ||
       (count<=32 && isint(a,0) && cas_mode_rate(f,x,b,&variable)))
        return cas_finite_sum(f,x,a,b);
#endif
    if(count<=64) {
        E z=zero();
        for(int i=0;i<count;i++) z=add(z,subst(f,x,integer(num(a)+i)));
        return z;
    }
    double s=0,c=0;
    for(int64_t i=0;i<count;i++) {
        double t=numeric(f,x,(double)(num(a)+i))-c, next=s+t;
        c=(next-s)-t; s=next;
    }
    return real(s);
}

#ifdef CAS_GIII
E advanced_limit(E f,E x,E point,int side);
static E limit(E f,E x,E to,int side,int fuel) {
    (void)fuel;
    if(contains_kind(f,DIVERGES)) {
        extern void cas_limit_domain710(E,E,E,int);
        cas_limit_domain710(f,x,to,side);
    }
    if(op(f)==PIECE && op(left(right(f)))==FINITE_SUM) {
        extern E cas_tail_limit73(E,E,E,int);
        E tail=cas_tail_limit73(f,x,to,side);
        if(tail) return tail;
    }
    extern E cas_param_limit72(E,E,E,int);
    extern E cas_limit_zeta710(E,E,E,int);
    extern E cas_limit_sum710(E,E,E,int);
    E value=cas_limit_zeta710(f,x,to,side);
    if(!value && contains_kind(f,FINITE_SUM)) value=cas_limit_sum710(f,x,to,side);
    if(!value && contains_kind(f,FINITE_SUM)){
        extern E cas_limit_order711(E,E,E,int);
        value=cas_limit_order711(f,x,to,side);
    }
    if(!value && contains_kind(f,LOG)) {
        extern E cas_power_log710(E,E,E,int);
        CasCheckpoint c=cas_checkpoint();
        extern E cas_log_jet710(E,E,E,int);
        value=cas_power_log710(f,x,to,side);
        if(!value) value=cas_log_jet710(f,x,to,side);
        scratch_release(c.mem);
        if(value) value=retain_expr(c.pool,value);
        else rewind_pool(c.pool);
    }
    if(!value) value=cas_param_limit72(f,x,to,side);
    if(!value) value=advanced_limit(f,x,to,side);
    if(op(value)==DIVERGES) return fail("Limit domain");
    if(op(value)==INF) return infinity(1);
    if(op(value)==NEG && op(left(value))==INF) return infinity(-1);
    return value;
}
#else
/* Determine the local sign from the first nonzero coefficient of
   p(at+h). Synthetic division by x-at strips one zero at a time. */
static int poly_sign(E *p,int d,E at,int side) {
    int sign=1;
    while(d>=0) {
        E v=p[d];
        for(int i=d-1;i>=0;i--) {
            E c=p[i];
            p[i]=v;
            v=cas_add_mul(c,at,v);
            if(op(v)!=NUM) return 0;
        }
        if(!isint(v,0)) return num(v)>0?sign:-sign;
        sign*=side;
        d--;
    }
    return 0;
}
static int near_sign(E f,E x,E at,int side) {
    if(op(f)==ABS) return near_sign(left(f),x,at,side)!=0;
    if(op(f)==SQRT) return near_sign(left(f),x,at,side)>0;
    if(op(f)==EXP) return 1;
    if(op(f)==NEG) return -near_sign(left(f),x,at,side);
    if(op(f)==POW && whole(right(f))) {
        int s=near_sign(left(f),x,at,side);
        return num(right(f))%2?s:s*s;
    }
    if(op(f)==MUL || op(f)==DIV)
        return near_sign(left(f),x,at,side)*near_sign(right(f),x,at,side);
    if((op(f)==SIN || op(f)==TAN) && isint(subst(left(f),x,at),0))
        return near_sign(left(f),x,at,side);
    if(op(at)!=NUM) return 0;
    E p[9],q[9];
    int m,n;
    if(!rational_parts(f,x,p,&m,q,&n)) return 0;
    return poly_sign(p,m,at,side)*poly_sign(q,n,at,side);
}
static E signed_limit(E f,E x,E at,int side,int direction,bool pole) {
    int a=near_sign(f,x,at,side?side:-1);
    int b=side?a:near_sign(f,x,at,1);
    if(!a || !b) return fail("Limit unresolved");
    if(a!=b) return fail("Unequal limits");
    return pole?infinity(direction*a):integer(direction*a);
}
static E limit(E f,E x,E to,int side,int fuel) {
    tick();
    if(!depends(f,x)) return f;
    if(f==x) return to;
    double t=numeric(to,0,0);
    E a=left(f),b=right(f);
    int k=op(f);
    if(isnan(t)) return fail("Need numeric point");
    E p=split_piece(f,x);
    if(p) {
        if(op(p)!=PIECE || op(left(p))!=LT || left(left(p))!=x)
            return limit(p,x,to,side,fuel);
        double c=numeric(right(left(p)),0,0);
        if(!isfinite(c)) return fail("Need numeric cut");
        E l=left(right(p)),r=right(right(p));
        if(c==t && !side) {
            l=limit(l,x,to,-1,fuel); r=limit(r,x,to,1,fuel);
            return l==r?l:fail("Unequal limits");
        }
        return limit(t<c || (t==c&&side<0)?l:r,x,to,side,fuel);
    }
    if(k==NEG) return neg(limit(a,x,to,side,fuel));
    if(k==ATAN && a==x && isinf(t))
        return divide(cas_pi(),integer(t>0?2:-2));
    if(k==SUB && op(a)==SQRT && op(b)==SQRT && isinf(t) && fuel>0 &&
       numeric(a,x,t)==INFINITY && numeric(b,x,t)==INFINITY)
        return limit(divide(sub(left(a),left(b)),add(a,b)),x,to,side,fuel-1);
    if(k==MUL && t==0 && ((a==x && (op(b)==SIN || op(b)==COS)) ||
       (b==x && (op(a)==SIN || op(a)==COS)))) return zero();
    if(k==LOG && numeric(a,x,t)==0) {
        int left_sign=side>0?1:near_sign(a,x,to,-1);
        int right_sign=side<0?1:near_sign(a,x,to,1);
        if(!left_sign || !right_sign) return fail("Limit unresolved");
        if(left_sign<0 || right_sign<0) return fail("Limit domain");
        return infinity(-1);
    }
    if(k==MUL && t==0 && side>0 &&
       ((a==x && op(b)==LOG && left(b)==x)||(b==x && op(a)==LOG && left(a)==x)))
        return zero();
    if(k==TAN && isfinite(t) && isfinite(numeric(a,x,t)) &&
       isint(unary(COS,subst(a,x,to)),0)) {
        E d=diff(a,x);
        if(op(d)!=NUM || !num(d)) return fail("Limit unresolved");
        if(!side) return fail("Unequal limits");
        return infinity(num(d)>0?-side:side);
    }
    if(k==POW && whole(b) && num(b)<0 && isfinite(t) && numeric(a,x,t)==0)
        return signed_limit(f,x,to,side,1,true);
    if(k==DIV && fuel>0) {
        double u=numeric(a,x,t),v=numeric(b,x,t);
        if(v==0 && isfinite(u) && u!=0 && t==0 && side>0 &&
           ((op(b)==SQRT && left(b)==x) ||
            (op(b)==POW && left(b)==x && numeric(right(b),0,0)>0)))
            return infinity(u<0?-1:1);
        if(isfinite(t) && v==0 && isfinite(u) && u!=0)
            return signed_limit(b,x,to,side,u>0?1:-1,true);
        if(isfinite(t) && v==0 && op(a)==ABS && left(a)==b)
            return signed_limit(b,x,to,side,1,false);
        if(isfinite(t) && v==0 && op(b)==ABS && left(b)==a)
            return signed_limit(a,x,to,side,1,false);
        if(isinf(v) && (op(a)==SIN || op(a)==COS)) return zero();
        if((u==0&&v==0)||(isinf(u)&&isinf(v))) {
            E d=diff(b,x);
            if(!isint(d,0)) return limit(divide(diff(a,x),d),x,to,side,fuel-1);
        }
        if(isinf(v)&&isfinite(u)) return zero();
    }
    if(k==POW && fuel>0) {
        if(isint(a,0) && numeric(b,x,t)==0)
            return b==x && side>0 ? zero():fail("Limit domain");
        if(numeric(a,x,t)==1 && (isinf(numeric(b,x,t)) ||
           (op(b)==DIV && numeric(right(b),x,t)==0)) && op(b)!=INF) {
            E z=sub(a,one());
            if(op(b)==DIV) z=divide(mul(z,left(b)),right(b));
            else if(op(z)==DIV) z=mul(left(z),divide(b,right(z)));
            else if(op(z)==NEG && op(left(z))==DIV)
                z=neg(mul(left(left(z)),divide(b,right(left(z)))));
            else z=mul(z,b);
            E r=limit(z,x,to,side,fuel-1);
            if(op(r)==INF) return r;
            if(op(r)==NEG && op(left(r))==INF) return zero();
            return unary(EXP,r);
        }
    }
    double y=numeric(f,x,t);
    if(isfinite(t) && isfinite(y) && k!=PIECE) return subst(f,x,to);
    if(isinf(t)) {
        if(isinf(y)) return infinity(y<0?-1:1);
        if(isfinite(y)) return y==0?zero():real(y);
    }
    return fail("Limit unresolved");
}
#endif
E analysis(const char *s,E *a,int n) {
#ifdef CAS_GIII
    if(!strcmp(s,"prod")) return n==4?cas_product(a[0],a[1],a[2],a[3]):fail("prod(f,k,a,b)");
#endif
    bool der=!strcmp(s,"diff"), integral=!strcmp(s,"int");
    bool summation=!strcmp(s,"sum"), lim=!strcmp(s,"limit");
    bool strict=!strcmp(s,"risch");
    if(!(der||integral||summation||lim||strict)) return 0;
#ifdef CAS_GIII
    E ordered[3];
    if(der && n==2 && op(a[1])!=VAR) {
        if(!whole(a[1]) || num(a[1])<0) return fail("Need integer order");
        ordered[0]=a[0]; ordered[1]=var('x'); ordered[2]=a[1];
        a=ordered; n=3;
    }
#endif
    if(n<2||op(a[1])!=VAR || op(a[0])==LIST) return fail("Need free variable");
    E x=a[1],f=a[0];
#ifdef CAS_GIII
    if(der && n==3 && (!whole(a[2]) || num(a[2])<0)) return fail("Need integer order");
    /* Reflect a negative tail about 0. Keep the original index bound
       under substitution so nested sums still protect their indices. */
    E reflected[4];
    if(summation && n==4 && op(a[2])==NEG && op(left(a[2]))==INF &&
       op(a[3])==INF && contains_kind(f,ABS)) {
        extern bool cas_even_index73(E,E,E);
        E norm=unary(ABS,x);
        if(depends(f,norm) && cas_even_index73(f,x,norm)) {
            E center=cas_sum_replace(f,x,zero(),false);
            return add(center,cas_scale(2,sum_terms(f,x,one(),a[3])));
        }
    }
    if(summation && n==4 && op(a[2])==NEG && op(left(a[2]))==INF &&
       whole(a[3])) {
        reflected[0]=f=cas_sum_replace(f,x,neg(x),false);
        reflected[1]=x;
        reflected[2]=neg(a[3]);
        reflected[3]=infinity(1);
        a=reflected;
    }
    if(summation && n==4 && (!cas_index_bound(a[2]) ||
       (op(a[3])!=INF && !cas_index_bound(a[3])))) return fail("Need integer bounds");
#endif
    if(der && (n==2 || (n==3 && whole(a[2]) && num(a[2])>=0
#ifndef CAS_GIII
       && num(a[2])<=10
#endif
       ))) {
        int d=n==2?1:num(a[2]);
#ifdef CAS_GIII
        if(d && (op(f)==DIRAC || op(f)==STEP) && left(f)==x)
            return cas_signal(DIRAC,x,op(f)==STEP?integer(d-1):add(right(f),integer(d)));
        if(d>10 && op(f)==POW && left(f)==x && whole(right(f)) && num(right(f))>=0) {
            int p=num(right(f));
            if(d>p) return zero();
            if(d==p) return unary(FACT,integer(p));
        }
        if(d==5 || d==6) {
            E fast=cas_high_quad712(f,x,d,0);
            if(fast) return fast;
        }
        if(d>=7) {
            extern E cas_high_diff710(E,E,int);
            E fast=cas_high_diff710(f,x,d);
            if(fast) return fast;
        }
        if(d>4 && left(f)==x) {
            if(op(f)==SIN || op(f)==COS) d%=4;
            if(op(f)==SINH || op(f)==COSH) d%=2;
            if(op(f)==EXP) return f;
        }
#endif
        while(d-- && !isint(f,0)) f=diff(f,x);
        return f;
    }
#ifdef CAS_GIII
    if((integral || strict) && (n==2 || n==3 || (integral && n==4)) &&
       contains_kind(f,IMAG) && !cas_has_signal(f) && depends(f,x)) {
        extern E cas_complex_integral71(const char *,E *,int);
        E y=cas_complex_integral71(s,a,n);
        if(y) return y;
        if(n==4 || contains_kind(f,DIV) || contains_kind(f,LOG) || contains_kind(f,POW))
            return fail("Complex integral");
    }
    if((strict || integral) && (n==2 || n==3)) {
        extern E risch_compact744(E,E);
        if(n==2 && op(f)==DIV) f=risch_compact744(f,x);
        extern bool cas_empty_constant623(E,E);
        if(cas_empty_constant623(f,x)) return fail("No real interval");
    }
    if((strict || integral) && n==2 && !cas_has_signal(f)) {
        if(op(f)==DIV || op(f)==MUL) {
            CasCheckpoint start=cas_checkpoint();
            E y=risch_square731(f,x,false);
            scratch_release(start.mem);
            if(y) return retain_expr(start.pool,y);
            rewind_pool(start.pool);
        }
        if(op(f)==DIV) {
            if(op(right(f))==MUL || op(right(f))==POW) {
                extern E cas_quad_power732(E,E);
                extern E cas_blocks732(E,E,bool);
                CasCheckpoint start=cas_checkpoint();
                E v=op(right(f))==POW?cas_quad_power732(f,x):cas_blocks732(f,x,false);
                scratch_release(start.mem);
                if(v) return retain_expr(start.pool,v);
                rewind_pool(start.pool);
            }
            extern E risch_mixed732(E,E);
            E mixed=risch_mixed732(f,x);
            if(mixed) return mixed;
            extern E cas_pull_power711(E,E,E,E);
            E reduced=cas_pull_power711(f,x,0,0);
            if(reduced) return reduced;
        }
        if((op(f)==LOG || op(f)==MUL || op(f)==NEG) && contains_kind(f,LOG) &&
           (contains_kind(f,SQRT) || contains_kind(f,POW))) {
            extern E risch_alglog71(E,E,bool *);
            CasCheckpoint frame=cas_checkpoint();
            bool proved=false;
            E v=risch_alglog71(f,x,&proved);
            scratch_release(frame.mem);
            if(v) return retain_expr(frame.pool,v);
            rewind_pool(frame.pool);
            if(proved) return fail("Non-elementary");
        }
        extern E cas_param_conic(E,E);
        extern E cas_affine622(E,E,E,E);
        extern E cas_zero_base622(E,E,E,E);
        E y=cas_zero_base622(f,x,0,0);
        if(!y) y=cas_affine622(f,x,0,0);
        if(!y && op(f)==DIV && (contains_kind(right(f),ABS) ||
            (op(right(f))==MUL && op(left(right(f)))!=SQRT && op(right(right(f)))!=SQRT) ||
            (op(right(f))==SQRT && op(left(right(f)))==MUL))) {
            extern E risch_alg623(E,E,bool *,bool *);
            CasCheckpoint frame=cas_checkpoint();
            bool proved=false,empty=false;
            y=risch_alg623(f,x,&proved,&empty);
            scratch_release(frame.mem);
            if(y && (!strict || !contains_kind(y,EINT))) return retain_expr(frame.pool,y);
            rewind_pool(frame.pool);
            y=0;
            if(empty) return fail("No real interval");
            if(proved) return fail("Non-elementary");
        }
        if(!y) y=cas_param_conic(f,x);
        if(!y) y=cas_trig_param(f,x,0,0);
        if(y) return y;
        if(op(f)==DIV) {
            extern E risch_rad622(E,E,bool *,bool *);
            CasCheckpoint frame=cas_checkpoint();
            bool proved=false,empty=false;
            y=risch_rad622(f,x,&proved,&empty);
            if(y) return y;
            cas_rewind(frame.mem,frame.pool);
            if(empty) return fail("No real interval");
            if(proved) return fail("Non-elementary");
        }
    }
    if((strict && (n==2 || n==3)) || (integral && n==3 && !cas_has_signal(f)))
        return cas_branch_integral(f,x,n==3?a[2]:0,strict);
#else
    if(strict && n==2) {
        bool proved;
        E result=risch_int(f,x,&proved);
        if(result) return result;
        return fail(proved?"Non-elementary":"Risch unresolved");
    }
#endif
    for(int i=2;i<n;i++) if(depends(a[i],x)) return fail("Bound uses variable");
#ifdef CAS_GIII
    if(integral && n==4) for(int i=2;i<4;i++)
        if(contains_kind(a[i],IMAG) || (!contains_kind(a[i],VAR) && isnan(numeric(a[i],0,0))))
            return fail("Need real bounds");
    if(integral && (n==2 || n==4) && cas_has_signal(f))
        return cas_signal_integral(f,x,n==4?a[2]:0,n==4?a[3]:0,0,false);
#endif
    if(integral && n==2) return calculus(f,x);
#ifdef CAS_GIII
    if(integral && n==4) {
        /* This path proves that the original rational denominator
           never vanishes on the real axis. Variable bounds are safe. */
        if(op(f)==DIV && !contains_kind(left(f),DIV) && !contains_kind(right(f),DIV) &&
           !contains_kind(f,IMAG) && !contains_kind(a[2],INF) && !contains_kind(a[3],INF)) {
            CasCheckpoint start=cas_checkpoint();
            E y=risch_square731(f,x,true);
            if(!y && op(right(f))==MUL && (contains_kind(a[2],VAR) || contains_kind(a[3],VAR))) {
                extern E cas_blocks732(E,E,bool);
                cas_rewind(start.mem,start.pool);
                y=cas_blocks732(f,x,true);
                if(y) {
                    extern E cas_blocks_interval732(E,E,E,E);
                    scratch_release(start.mem);
                    y=cas_blocks_interval732(y,x,a[2],a[3]);
                    return retain_expr(start.pool,y);
                }
            }
            scratch_release(start.mem);
            if(y) return retain_expr(start.pool,sub(subst(y,x,a[3]),subst(y,x,a[2])));
            rewind_pool(start.pool);
        }
        extern E cas_interval(E f,E x,E lo,E hi);
        return cas_interval(f,x,a[2],a[3]);
    }
#else
    if(integral && n==4) return definite(f,x,a[2],a[3]);
#endif
    if(summation && n==4) {
#ifdef CAS_GIII
        int saved=mark();
        if(op(a[3])==INF && whole(a[2]) && num(a[2])>=0) {
            /* A limit evaluated inside a sum can have exceptional
               indices. Drop an arm only if the whole range excludes it. */
            while(op(f)==PIECE) {
                E c=left(f);
                E label=left(c);
                if(isint(right(c),0) && num(a[2])>0) {
                    while((op(label)==POW && cas_exact_num(right(label))>0) ||
                          op(label)==ABS || op(label)==SQRT) label=left(label);
                }
                if(label!=x || !whole(right(c)) || num(right(c))>=num(a[2])) break;
                int k=op(c);
                if(k<EQ || k>NE) break;
                f=(k==GT||k==GE||k==NE)?left(right(f)):right(right(f));
            }
            if(op(f)==EXP && depends(f,x) && polynomial_order(left(f),x)==1) {
                int d,mem=scratch_mark();
                E *p=cas_dense_poly(left(f),x,&d);
                if(d==1 && !contains_kind(f,IMAG) && !isint(p[1],0)) {
                    E q=unary(EXP,p[1]),start=unary(EXP,cas_add_mul(p[0],p[1],a[2]));
                    E den=sub(one(),q);
                    if(!isint(den,0) && op(den)!=REAL)
                        return piece(node(LT,p[1],zero()),divide(start,den),node(DIVERGES,0,0));
                }
                scratch_release(mem);
            }
        }
        E y=isint(f,0)?zero():sum_terms(f,x,a[2],a[3]);
        /* A partial reduction must not expose a pole in a prefactor
           when an empty range would never evaluate the summand. */
        if(op(a[3])!=INF && op(y)!=FINITE_SUM && cas_sum_held(y)) {
            rewind_pool(saved);
            return cas_finite_sum(f,x,a[2],a[3]);
        }
        /* A closed form obtained as a difference of primitives extends
           to reversed intervals with a minus sign. Our finite sum is
           empty there. Keep the usual nonnegative upper-index notation
           for sums starting at 0 or 1. A held sum already checks its
           bounds, unless it now runs over a different boundary strip. */
        E lo=a[2],hi=a[3];
        if(op(hi)!=INF && !(whole(lo) && (whole(hi) ||
           (op(hi)==VAR && (isint(lo,0) || isint(lo,1))))) &&
           !(op(y)==FINITE_SUM && left(right(right(y)))==lo &&
             right(right(right(y)))==hi))
            return piece(node(LT,hi,lo),zero(),y);
        return y;
#else
        return sum_terms(f,x,a[2],a[3]);
#endif
    }
    if(lim && (n==3 || (n==4 && (isint(a[3],1)||isint(a[3],-1)))))
        return limit(f,x,a[2],n==4?num(a[3]):0,6);
    return fail("Check arguments");
}
