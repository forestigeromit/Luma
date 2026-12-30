/* Real Mellin moments with unresolved shape or scale. A divergent
   nonnegative integral has value +inf. A non-converging oscillatory
   integral has no value, even when a symmetric principal value exists. */
#include "moments.h"

static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static E two(void) { return integer(2); }
static E pi(void) { return cas_pi(); }
static E inf(void) { return node(INF,0,0); }
static E diverges(void) { return node(DIVERGES,0,0); }
static E sq(E a) { return power(a,two()); }
static E gamma_of(E a) { return unary(GAMMA_FN,a); }
static E pos(E a,E yes,E no) { return piece(node(GT,a,z()),yes,no); }
static E ifzero(E a,E yes,E no) { return piece(node(EQ,a,z()),yes,no); }
static E gap(E x,E y) {
    if(op(x)==ADD && right(x)==y) return left(x);
    if(op(x)==ADD && left(x)==y) return right(x);
    return sub(x,y);
}
static E beta_of(E s,E t,E m) {
    if(isint(s,1)) return divide(one(),t);
    if(isint(t,1)) return divide(one(),s);
    return divide(mul(gamma_of(s),gamma_of(t)),gamma_of(m));
}
static bool real_kernel(E f) {
    return !contains_kind(f,IMAG) && !contains_kind(f,PIECE) &&
           !contains_kind(f,INF) && !contains_kind(f,DIRAC);
}

/* For x^p (1-x^n)^q on (0,1) the substitution u=x^n gives
   B((p+1)/n,q+1)/n. The logarithmic moments are derivatives
   of the q=0 case with respect to p. */
typedef struct { E x,p,q,n,c; int logs,end_logs; } Unit;
static bool read_unit(Unit *v,E f,bool inv) {
    tick();
    int k=op(f); E a=left(f),b=right(f),x=v->x;
    if(!depends(f,x)) {
        v->c=binary(inv?DIV:MUL,v->c,f);
        return true;
    }
    if(k==NEG) { v->c=neg(v->c);return read_unit(v,a,inv); }
    if(k==MUL || k==DIV) return read_unit(v,a,inv) && read_unit(v,b,inv!=(k==DIV));
    E d=one(),u=f;
    if(k==POW && !depends(b,x)) { d=b;u=a; }
    else if(k==SQRT) { d=rat(1,2);u=a; }
    if(inv) d=neg(d);
    if(u==x) { v->p=add(v->p,d); return true; }
    if(op(u)==LOG && left(u)==x && cas_exact_den(d)==1 &&
       num(d)>0 && num(d)<=170 && v->logs<=170-num(d)) {
        v->logs+=num(d);return true;
    }
    bool logend=op(u)==LOG;
    if(logend){
        if(cas_exact_den(d)!=1 || num(d)<1 || num(d)>8-v->end_logs) return false;
        v->end_logs+=num(d);u=left(u);
    }
    if(op(u)!=SUB || !isint(left(u),1)) return false;
    E y=right(u),n=y==x?one():op(y)==POW && left(y)==x?right(y):0;
    if(!n || depends(n,x) || (v->n && v->n!=n)) return false;
    v->n=n;if(!logend) v->q=add(v->q,d);
    return true;
}

static E unit_moment(E f,E x) {
    Unit v={.x=x,.p=z(),.q=z(),.c=one()};
    if(!read_unit(&v,f,false)) return 0;
    if(!v.n && !cas_sum_parameters(f,x)) return 0;
    E s=add(v.p,one()),t=add(v.q,one());
    if(v.n && cas_strict_sign(v.n)!=1) {
        /* For n<0 replace 1/(1-x^n) by -x^(-n)/(1-x^(-n)). */
        if(!isint(v.q,-1) || v.logs<1 || v.logs>8 || v.end_logs) return 0;
        if(isint(v.n,0)) return fail("Divide by zero");
        E u=unary(ABS,v.n);
        E shifted=add(s,u);
        E edge=v.logs%2?neg(inf()):inf();
        E p=integer(v.logs),d=cas_pow_int(u,v.logs+1);
        E a=numeric(s,0,0)<=0?edge:pos(s,neg(divide(binary(PSI720,p,divide(s,u)),d)),edge);
        E b=numeric(shifted,0,0)<=0?neg(edge):
            pos(shifted,divide(binary(PSI720,p,divide(shifted,u)),d),neg(edge));
        E y=ifzero(v.n,node(NO_REAL,0,0),piece(node(GT,v.n,z()),a,b));
        return contains_kind(v.c,VAR)?ifzero(v.c,z(),node(MUL,v.c,y)):mul(v.c,y);
    }
    if(!contains_kind(s,VAR) && !contains_kind(t,VAR) && !v.end_logs && !v.logs) return 0;
    E value;
    if(v.end_logs || (v.logs && !isint(v.q,0))) {
        extern E cas_beta_log720(E,E,int,int,E);
        if(!v.n || v.logs+v.end_logs>8) return 0;

        value=cas_beta_log720(divide(s,v.n),t,v.logs,v.end_logs,z());
        if(!value) return 0;
        extern E cas_positive_scale720(E,E,bool);
        value=cas_positive_scale720(value,cas_pow_int(v.n,v.logs+1),true);
    } else if(v.logs) {
        if(!isint(v.q,0)) return 0;
        E m=integer(v.logs);
        E fac=v.logs<13?unary(FACT,m):node(FACT,m,0);
        value=numeric(s,0,0)<=0?inf():pos(s,divide(fac,power(s,integer(v.logs+1))),inf());
        if(v.logs%2) value=neg(value);
    } else {
        if(!v.n) return 0;
        s=divide(s,v.n);
        if(numeric(s,0,0)<=0 || numeric(t,0,0)<=0) return mul(v.c,inf());
        value=divide(beta_of(s,t,add(s,t)),v.n);
        value=pos(s,pos(t,value,inf()),inf());
    }
    if(contains_kind(v.c,VAR)) return ifzero(v.c,z(),node(MUL,v.c,value));
    return mul(v.c,value);
}

/* Half-line complex moments are projected on the real or imaginary
   axis. Integer orders use real arithmetic. At s=0 the sine integral
   is the removable limit atan(w/a), not gamma(0)*0. */
static E projection(E a,E b,E s,bool sine) {
    E d=add(sq(a),sq(b));
    if(isint(s,1)) return divide(sine?b:a,d);
    if(isint(s,2)) return divide(sine?mul(two(),mul(a,b)):sub(sq(a),sq(b)),sq(d));
    E theta=unary(ATAN,divide(b,a));
    if(isint(s,0)) return theta;
    E phase=unary(sine?SIN:COS,mul(s,theta));
    E r=divide(mul(gamma_of(s),phase),power(d,divide(s,two())));
    return sine && contains_kind(s,VAR)?ifzero(s,theta,r):r;
}
static E undamped(E b,E s,bool sine) {
    E half=divide(pi(),two()),bad=diverges();
    double v=numeric(s,0,0);
    if(v>=1 || v<=(sine?-1:0)) return bad;
    E w=unary(ABS,b);
    E sign=piece(node(LT,b,z()),integer(-1),one());
    E y=half;
    if(!isint(s,0)) {
        E phase=unary(sine?SIN:COS,mul(s,half));
        y=divide(mul(gamma_of(s),phase),power(w,s));
        if(sine && contains_kind(s,VAR)) y=ifzero(s,half,y);
    }
    if(sine) y=mul(sign,y);
    return piece(node(LT,s,one()),y,bad);
}

static E waves(E a,E b,E s,bool sine,bool laplace) {
    E bad=diverges(),value;
    double v=numeric(s,0,0),d=numeric(a,0,0);
    if(v<=(sine?-1:0)) {
        if(sine) return ifzero(b,z(),bad);
        if(laplace) return bad;
        return ifzero(b,inf(),bad);
    }
    if(laplace) value=projection(a,b,s,sine);
    else if(d<0) value=bad;
    else if(d==0) value=undamped(b,s,sine);
    else {
        value=projection(a,b,s,sine);
        if(!isfinite(d)) {
            E edge=undamped(b,s,sine);
            value=pos(a,value,edge==bad?bad:ifzero(a,edge,bad));
        }
    }
    if(contains_kind(s,VAR)) value=piece(node(GT,s,integer(sine?-1:0)),value,bad);
    if(sine && (contains_kind(s,VAR) || !laplace || isint(s,0)) && contains_kind(b,VAR))
        value=ifzero(b,z(),value);
    if(!sine && !laplace && contains_kind(b,VAR) && (!(d>0) || contains_kind(s,VAR))) {
        E dc=d<=0?inf():pos(a,pos(s,divide(gamma_of(s),power(a,s)),inf()),inf());
        value=ifzero(b,dc,value);
    }
    return value;
}

E cas_wave_laplace(E f,E x,E s) {
    if(!real_kernel(f)) return 0;
    Moment v={.x=x,.weight=one(),.p=z(),.parameters=true};
    if(!cas_read_mellin(&v,f,false) || v.c || v.thermal || !v.frequency ||
       !isint(v.wave_power,1) || (v.rate && !isint(v.n,1))) return 0;
    if(!contains_kind(v.p,VAR)) {
        if(!(numeric(v.p,0,0)<=(v.sine?-2:-1))) return 0;
        if(v.sine && contains_kind(v.frequency,VAR))
            return ifzero(v.frequency,z(),diverges());
        return fail("Laplace diverges");
    }
    E a=v.rate?add(s,v.rate):s;
    return mul(v.weight,waves(a,v.frequency,add(v.p,one()),v.sine,true));
}


/* Constant, translated and linearly modulated Gaussians. For the
   half-line allow a linear term by completing the square, and at
   zero quadratic coefficient return to the affine exponential. */
static E gaussian(E f,E x,bool plus,bool minus) {
    E g=f,w=0;
    if(op(f)==MUL) {
        g=left(f);w=right(f);
        if(op(g)!=EXP) { E t=w;w=g;g=t; }
        if((op(w)!=SIN && op(w)!=COS) || polynomial_order(left(w),x)!=1) return 0;
    }
    if(op(g)!=EXP || polynomial_order(left(g),x)!=2) return 0;
    E p=left(g),d=diff(p,x);
    E a=neg(divide(diff(d,x),two())),b=subst(d,x,z()),c=subst(p,x,z());
    if(depends(a,x) || depends(b,x) || depends(c,x) || isint(a,0)) return 0;
    if(!w && isint(b,0) && isint(c,0)) return 0; /* Mellin rule also covers powers. */
    E mid=cas_quadratic_center(p,x,d,neg(a));
    E h=op(p)==ADD || op(p)==SUB ? add(c,divide(sq(b),cas_scale(4,a))) :
        subst(p,x,mid);
    E base=divide(unary(SQRT,pi()),unary(SQRT,a)),value;
    if(w) {
        E r=diff(left(w),x),shift=subst(left(w),x,z());
        if(depends(r,x) || depends(shift,x) || isint(r,0)) return 0;
        if(!(plus && minus) && (!isint(b,0) || !isint(shift,0) || op(w)!=COS)) return 0;
        h=sub(h,divide(sq(r),cas_scale(4,a)));
        value=mul(mul(base,unary(EXP,h)),unary(op(w),cas_add_mul(shift,r,mid)));
        if(!(plus && minus)) value=divide(value,two());
        /* At frequency zero the wave is a constant. The ordinary
           Gaussian diverges with its sign when the width vanishes. */
        E other=diverges();
        if(contains_kind(r,VAR) && isint(shift,0) && op(w)==COS)
            other=ifzero(r,inf(),other);
        value=pos(a,value,other);
        if(op(w)==SIN && isint(shift,0)) value=ifzero(r,z(),value);
    } else {
        value=mul(base,unary(EXP,h));
        E other=inf();
        if(!(plus && minus)) {
            E slope=minus?neg(b):b;
            E erf=unary(ERF_FN,divide(slope,mul(two(),unary(SQRT,a))));
            value=mul(divide(value,two()),add(one(),erf));
            if(!isint(slope,0)) {
                E line=piece(node(LT,slope,z()),divide(unary(EXP,c),neg(slope)),inf());
                other=ifzero(a,line,inf());
            }
        }
        value=pos(a,value,other);
    }
    return value;
}

/* Keep an unknown positive divisor inside a finite branch. Dividing
   inf by |n| before n=0 is excluded would require its sign too early. */
static E scale_valid(E v,E speed) {
    tick();
    if(op(v)==PIECE) return piece(left(v),scale_valid(left(right(v)),speed),
                                  scale_valid(right(right(v)),speed));
    return op(v)==INF || op(v)==DIVERGES?v:divide(v,speed);
}

/* For t=x^n the measure x^p dx becomes t^(s-1) dt/n.
   A negative n reverses the limits on the positive half-line. */
static E mellin(E f,E x,bool plus,bool minus) {
    Moment v={.x=x,.p=z(),.weight=one(),.parameters=true};
    if(!cas_read_mellin(&v,f,false) || !v.rate || v.thermal ||
       (v.frequency && (v.c || v.n!=v.wave_power)) || !v.n) return 0;
    if(minus && (v.even_root || op(v.n)!=NUM || den(v.n)%2==0)) return 0;
    if(v.c && v.frequency) return 0;
    if(!v.frequency && op(v.p)==NUM && op(v.n)==NUM &&
       (!v.m || op(v.m)==NUM) && (v.c?cas_strict_sign(v.c)>0:true) &&
       (cas_strict_sign(v.rate)>0 || (op(v.rate)==POW && isint(right(v.rate),2)))) return 0;
    /* Keep the legacy exact simplifications for a^2 or |a|. */
    if(v.c && !v.frequency && op(v.p)==NUM && op(v.m)==NUM &&
       !contains_kind(v.n,VAR) && op(v.c)==POW && isint(right(v.c),2) &&
       cas_strict_sign(v.rate)>0) return 0;
    bool flip=minus && num(v.n)%2!=0;
    if(flip && plus) return 0;
    if(flip) {
        v.rate=neg(v.rate);
        if(v.sine) v.negative=!v.negative;
    }
    E s=divide(add(v.p,one()),v.n),value;
    double sv=numeric(s,0,0),av=numeric(v.rate,0,0);
    bool odd=plus && minus && v.negative;
    E bad=odd || v.frequency?diverges():inf();
    if(v.frequency) {
        if(odd) return 0;
        value=waves(v.rate,v.frequency,s,v.sine,false);
    } else if(v.c) {
        if(v.negative || (cas_strict_sign(v.c)!=1 && cas_strict_sign(v.rate)!=1)) return 0;
        E t=gap(v.m,s);
        if(sv<=0 || numeric(t,0,0)<=0 || av<=0 || numeric(v.c,0,0)<=0) return 0;
        E beta=beta_of(s,t,v.m);
        value=divide(beta,mul(power(v.rate,s),power(v.c,t)));
        value=pos(s,pos(t,value,inf()),inf());
        if(contains_kind(v.rate,VAR) || contains_kind(v.c,VAR)) {
            /* A sign change introduces a pole. Fractional denominators
               require a separate analysis of the real branch. */
            if(cas_exact_den(v.m)!=1) return 0;
            E c=contains_kind(v.rate,VAR)?v.rate:v.c;
            value=pos(c,value,ifzero(c,inf(),diverges()));
        }
    } else if(sv<=0 || av<=0) value=bad;
    else {
        value=odd?z():divide(gamma_of(s),power(v.rate,s));
        value=pos(s,pos(v.rate,value,bad),bad);
    }
    E speed=op(v.n)==NUM?v.n:unary(ABS,v.n);
    if(!isint(speed,1) && op(value)!=INF && op(value)!=DIVERGES) {
        if(plus && minus && isint(speed,2)) speed=one();
        else if(plus && minus) speed=divide(speed,two());
        value=contains_kind(speed,VAR)?scale_valid(value,speed):divide(value,speed);
    } else if(plus && minus && !odd && op(value)!=DIVERGES) value=mul(two(),value);
    if(contains_kind(v.n,VAR)) value=ifzero(v.n,bad,value);
    if(minus && v.negative && !plus) value=neg(value);
    if(contains_kind(v.weight,VAR)) value=ifzero(v.weight,z(),mul(v.weight,value));
    else value=mul(v.weight,value);
    return value;
}

E cas_param_tail(E f,E x,E lo,E hi) {
    if(!real_kernel(f)) return 0;
    if(isint(lo,0) && isint(hi,1)) return unit_moment(f,x);
    bool plus=op(hi)==INF,minus=op(lo)==NEG && op(left(lo))==INF;
    if(!(plus || isint(hi,0)) || !(minus || isint(lo,0))) return 0;
    E y=gaussian(f,x,plus,minus);
    if(!y) y=mellin(f,x,plus,minus);
    if(op(y)==DIVERGES) return fail("Diverges");
    return y;
}

/* On finite intervals these primitives are continuous, including
   their parameter-zero branch. Subtract like branches only. */
static E ends619(E F,E x,E l,E h) {
    if(op(F)!=PIECE) return sub(subst(F,x,h),subst(F,x,l));
    E y=right(F);
    return piece(left(F),ends619(left(y),x,l,h),ends619(right(y),x,l,h));
}
static E nonnegative619(E a,E y) {
    return piece(node(LT,a,z()),node(NO_REAL,0,0),y);
}
static E logedge619(E t) {
    if(isint(t,0)) return z();
    return ifzero(t,z(),mul(t,sub(unary(LOG,t),one())));
}

/* Check both ends of each affine denominator. A sign change cannot
   be repaired by subtracting two local logarithms across a pole. */
static E line619(E u,int k,E x,E l,E h) {
    if(polynomial_order(u,x)!=1) return 0;
    E a=subst(u,x,l),b=subst(u,x,h),m=diff(u,x),d=sub(h,l);
    if(isint(m,0)) return 0;
    if(k==DIV) {
        if(isint(a,0) || isint(b,0)) return diverges();
        E y=divide(unary(LOG,divide(b,a)),m);
        if(!cas_strict_sign(m)) y=ifzero(m,divide(d,a),y);
        return pos(mul(a,b),y,diverges());
    }
    if(cas_strict_sign(a)<0 || cas_strict_sign(b)<0) return node(NO_REAL,0,0);
    E y;
    if(k==LOG) {
        y=divide(sub(logedge619(b),logedge619(a)),m);
        if(!cas_strict_sign(m) && !isint(a,0))
            y=ifzero(m,mul(d,unary(LOG,a)),y);
    } else {
        if(isint(a,0) && isint(b,0)) return node(NO_REAL,0,0);
        y=divide(cas_scale(2,d),add(unary(SQRT,a),unary(SQRT,b)));
    }
    if(!cas_strict_sign(a) && !cas_strict_sign(b) && !cas_strict_sign(m))
        y=ifzero(add(a,b),node(NO_REAL,0,0),y);
    return nonnegative619(a,nonnegative619(b,y));
}
static E osc_edge619(E a,E t,bool gap) {
    if(isint(t,0)) return z();
    if(op(t)==INF || (op(t)==NEG && op(left(t))==INF)) {
        E c=divide(pi(),two());
        if(op(t)==NEG) c=neg(c);
        return gap?mul(unary(ABS,a),c):
            ifzero(a,z(),piece(node(LT,a,z()),neg(c),c));
    }
    E u=mul(a,t),y=unary(SINT,u);
    if(!gap) return y;
    return ifzero(t,z(),sub(mul(a,y),divide(sub(one(),unary(COS,u)),t)));
}
static E wave619(E f,E d,E x,E l,E h) {
    bool gap=d==sq(x);
    if(!gap && d!=x) return 0;
    if(!gap && isint(l,0) && !contains_kind(h,INF) && op(f)==SUB &&
       op(left(f))==EXP && isint(right(f),1)) {
        E q=left(left(f));
        if(polynomial_order(q,x)!=1 || !isint(subst(q,x,z()),0)) return 0;
        E u=subst(q,x,h);
        if(isint(u,0)) return z();
        return ifzero(u,z(),sub(sub(unary(EINT,u),node(EULERG,0,0)),cas_log_abs(u)));
    }
    if(gap && op(f)==SUB && isint(left(f),1) && op(right(f))==COS) f=right(f);
    else if(!gap && op(f)==SUB && op(left(f))==op(right(f)) &&
            (op(left(f))==EXP || op(left(f))==COS) && isint(l,0) && op(h)==INF) {
        E u=left(left(f)),v=left(right(f));
        if(polynomial_order(u,x)!=1 || polynomial_order(v,x)!=1 ||
           !isint(subst(u,x,z()),0) || !isint(subst(v,x,z()),0)) return 0;
        bool exp=op(left(f))==EXP;
        E a=diff(u,x),b=diff(v,x);
        a=exp?neg(a):unary(ABS,a);
        b=exp?neg(b):unary(ABS,b);
        if(isint(a,0) || isint(b,0)) return 0;
        E y=unary(LOG,divide(b,a));
        return piece(node(EQ,a,b),z(),pos(a,pos(b,y,diverges()),diverges()));
    } else if(gap || op(f)!=SIN) return 0;
    E u=left(f);
    if(polynomial_order(u,x)!=1 || !isint(subst(u,x,z()),0)) return 0;
    E a=diff(u,x);
    return sub(osc_edge619(a,h,gap),osc_edge619(a,l,gap));
}

static E quadratic619(E d,E x,E l,E h) {
    if(op(d)!=ADD) return 0;
    E a=left(d),b=right(d);
    if(depends(a,x)) { E t=b;b=a;a=t; }
    if(depends(a,x)) return 0;
    if(b==sq(x) && (op(a)==POW && isint(right(a),2))) {
        E r=left(a);
        E other=diverges();
        if(!isint(l,0) && !isint(h,0))
            other=pos(mul(l,h),sub(divide(one(),l),divide(one(),h)),other);
        E g=sub(unary(ATAN,divide(h,r)),unary(ATAN,divide(l,r)));
        return ifzero(r,other,divide(g,r));
    }
    if(isint(a,1) && b==sq(x)) return sub(unary(ATAN,h),unary(ATAN,l));
    if(!isint(l,0) || !isint(a,1) || op(b)!=MUL) return 0;
    E c=left(b);
    if(right(b)!=sq(x) || depends(c,x) || !contains_kind(c,VAR)) return 0;
    E r=unary(SQRT,c),s=unary(SQRT,neg(c)),w=mul(s,h);
    E y=divide(unary(ATAN,mul(r,h)),r);
    E v=divide(unary(LOG,divide(add(one(),w),sub(one(),w))),cas_scale(2,s));
    return ifzero(c,h,pos(c,y,pos(add(one(),mul(c,sq(h))),v,diverges())));
}

/* Extend the ordinary half-line formulas by translation, retaining
   the linear exponential branch when the quadratic term vanishes. */
E cas_interval619(E f,E x,E l,E h) {
    if(!real_kernel(f) || contains_kind(l,IMAG) || contains_kind(h,IMAG)) return 0;
    bool plus=op(h)==INF,minus=op(l)==NEG && op(left(l))==INF;
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==DIV) {
        E y=wave619(a,b,x,l,h);
        if(y) return y;
    }
    if(plus || minus) {
        if(plus && minus) return 0;
        E e=plus?l:h;
        if(k==EXP && polynomial_order(a,x)==2 && !isint(e,0))
            return gaussian(subst(f,x,add(x,e)),x,plus,minus);
        if(plus && isint(l,0) && k==DIV && isint(a,1) && op(b)==ADD) {
            E u=left(b),v=right(b);
            if(depends(v,x)) { E t=u;u=v;v=t; }
            if(op(u)==EXP && left(u)==x && !depends(v,x) && contains_kind(v,VAR))
                return piece(node(GT,v,integer(-1)),ifzero(v,one(),divide(unary(LOG,add(one(),v)),v)),diverges());
        }
        return 0;
    }
    if(k==LOG) return line619(a,LOG,x,l,h);
    if(k==DIV && isint(a,1)) {
        if(op(b)==SQRT) return line619(left(b),SQRT,x,l,h);
        E y=quadratic619(b,x,l,h);
        return y?y:line619(b,DIV,x,l,h);
    }
    if(isint(l,0) && contains_kind(f,LOG) && !isint(h,1)) {
        Unit u={.x=x,.p=z(),.q=z(),.c=one()};
        if(read_unit(&u,f,false) && !u.n && u.logs && u.logs<=8 && isint(u.c,1)) {
            E m=add(u.p,one());
            if(isint(m,0)) return 0;
            E t=unary(LOG,h),s=one();
            for(int i=1;i<=u.logs;i++) s=sub(cas_pow_int(t,i),divide(cas_scale(i,s),m));
            E y=pos(m,divide(mul(power(h,m),s),m),u.logs%2?neg(inf()):inf());
            return ifzero(h,z(),nonnegative619(h,y));
        }
    }
    if(k==EXP || (k==MUL && (op(a)==EXP || op(b)==EXP))) {
        extern E cas_param619(E,E);
        E y=cas_param619(f,x);
        if(y) return ends619(y,x,l,h);
        if(k==EXP && polynomial_order(a,x)==2) {
            extern E cas_special619(E,E);
            y=cas_special619(f,x);
            if(y) return ends619(y,x,l,h);
        }
    }
    return 0;
}
