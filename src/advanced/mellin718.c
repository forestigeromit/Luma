/* Real Mellin integrals. Positive-axis monomials can be divided
   without making a choice of complex branch. */
#include "moments.h"
#define Z integer(0)
#define O integer(1)
#define TWO integer(2)
#define INFV node(INF,0,0)
#define BAD node(DIVERGES,0,0)
#define EMPTY node(NO_REAL,0,0)
static bool zero(E t){return isint(t,0) || (op(t)==REAL && !scalar(t));}
static int sign(E t){
    if(op(t)==REAL || op(t)==WIDE) return (scalar(t)>0)-(scalar(t)<0);
    return cas_strict_sign(t);
}
static E cond(int k,E a,E b,E v,E other){
    if(v==other) return v;
    return piece(node(k,a,b),v,other);
}
static E eq(E a,E b,E yes,E no){return cond(EQ,a,b,yes,no);}
static E weighted(E c,E value){
    if(!value || isint(c,1)) return value;
    if(contains_kind(c,VAR)) return eq(c,Z,Z,node(MUL,c,value));
    return mul(c,value);
}

/* Identify at most one denominator or logarithm of an exponential,
   one matching numerator and powers of log(x). All remaining factors
   must be a single monomial in x. */
typedef struct {
    E x,c,p,den,num;
    int logs,m; bool log;
} Product;
static bool mono(E f,E x,E *p,E *c){
    Moment v={.x=x,.weight=O,.p=Z,.parameters=true};
    if(!cas_read_mellin(&v,f,false) || v.rate || v.frequency) return false;
    *p=v.p;*c=v.weight;
    return true;
}
static bool factors(Product *t,E f,bool inv){
    tick();
    E a=left(f),b=right(f);
    int k=op(f);
    if(!depends(f,t->x)){
        if(inv && !sign(f)) return false;
        t->c=binary(inv?DIV:MUL,t->c,f); return true;
    }
    if(k==NEG){t->c=neg(t->c);return factors(t,a,inv);}
    if(k==MUL || k==DIV) return factors(t,a,inv) && factors(t,b,inv!=(k==DIV));
    if(!inv && k==EXP && !t->num){t->num=a;return true;}
    if(!inv && !t->den && k==TANH){t->den=f;t->m=1;return true;}
    if(!inv && (k==LOG || (k==POW && op(a)==LOG && cas_exact_den(b)==1))){
        int m=k==LOG?1:num(b);
        E u=k==LOG?a:left(a);
        if(u==t->x && m>=1 && m<=8-t->logs){t->logs+=m;return true;}
        if(m!=1 || t->den || (op(u)!=ADD && op(u)!=SUB)) return false;
        t->den=u;t->log=true;t->m=1;return true;
    }
    if(k==POW && cas_exact_den(b)==1 &&
       (op(a)==ADD || op(a)==SUB || op(a)==SINH || op(a)==COSH)){
        int m=inv?num(b):-num(b);
        if(t->den || m<1 || m>2) return false;
        t->den=a;t->m=m;return true;
    }
    if(inv && !t->den && (k==ADD || k==SUB || k==SINH)){
        t->den=f;t->m=1;return true;
    }
    E d,c;
    if(!mono(f,t->x,&d,&c)) return false;
    t->c=binary(inv?DIV:MUL,t->c,c);
    t->p=binary(inv?SUB:ADD,t->p,d);
    return true;
}

/* eta(t) is regular at t=1. For the squared kernel 0<s<1
   requires -1<t=s-1<0, where zeta(t) is evaluated by reflection.
   Do not construct poles even in inactive constant branches. */
static E alternating(E t,bool extended,bool log){
    E h=sub(O,t);
    double d=numeric(t,0,0);
    if(d==1) return unary(LOG,TWO);
    if(d==0) return rat(1,2);
    E u=0,v=0;
    if(!(d<0)) u=unary(ZETA_FN,t);
    if(extended && !(d>0)){
        E pi=cas_pi();
        v=mul(divide(power(TWO,t),power(pi,h)),
              mul(unary(SIN,mul(divide(pi,TWO),t)),mul(unary(GAMMA_FN,h),unary(ZETA_FN,h))));
    }
    E y=u&&v?cond(GT,t,Z,u,v):u?u:v;
    y=mul(sub(O,power(TWO,h)),y);
    if(!log && contains_kind(t,VAR)) y=eq(t,O,unary(LOG,TWO),y);
    return extended && contains_kind(t,VAR)?eq(t,Z,rat(1,2),y):y;
}
/* Integrating tanh(t) by parts gives the sech-squared moment.
   Reflection cancels the two gamma factors on -1<s<0, leaving
   a zeta argument strictly above 1. Outside the strip both
   endpoint divergences have the sign of the original rate. */
static E saturated(Product *v){
    E n,r;
    if(v->num || !mono(left(v->den),v->x,&n,&r)) return 0;
    if(zero(r)) return Z;
    E y=INFV;
    if(!zero(n)){
        E s=divide(add(v->p,O),n);
        double d=numeric(s,0,0);
        if(!(d<=-1 || d>=0)){
            E h=sub(O,s),pi=cas_pi();
            E z=mul(sub(power(TWO,h),O),unary(ZETA_FN,h));
            E den=mul(unary(ABS,n),unary(COS,mul(divide(pi,TWO),s)));
            y=divide(mul(z,power(divide(pi,unary(ABS,r)),s)),den);
            y=cond(GT,s,integer(-1),cond(LT,s,Z,y,INFV),INFV);
            if(contains_kind(n,VAR)) y=eq(n,Z,INFV,y);
        }
    }
    return eq(r,Z,Z,cond(GT,r,Z,y,neg(y)));
}
static E thermal(Product *v){
    E a=left(v->den),b=right(v->den);
    int kind=op(v->den);
    bool minus=kind==SUB || kind==SINH,log=v->log,deriv=v->m==2;
    if(v->logs) return 0;
    if(kind==TANH) return saturated(v);
    bool hyp=kind==SINH || kind==COSH;
    bool pair=op(a)==EXP && op(b)==EXP && left(b)==neg(left(a));
    bool odd=(hyp || pair) && !deriv;
    bool square=deriv && !v->num && !hyp && !pair;
    E n,r;
    if(hyp || pair){
        if(v->num || log || (odd && !minus) || !mono(hyp?a:left(a),v->x,&n,&r)) return 0;
        /* Equal and opposite exponents. For m=2 the squared
           hyperbolic kernel is 4 exp(2t)/(exp(2t) +/- 1)^2. */
        if(deriv){
            r=mul(TWO,r);
        }
    } else {
        if((isint(a,1) && (!minus || deriv)) || (log && minus)){E k=a;a=b;b=k;}
        if(op(a)!=EXP || !isint(b,1) || (v->num && (!deriv || v->num!=left(a))) ||
           !mono(left(a),v->x,&n,&r)) return 0;
    }
    if(log) r=neg(r);
    bool param=cas_sum_parameters(v->den,v->x) || contains_kind(v->p,VAR);
    /* Preserve the existing low-order exact factorizations and
       diagnostics for ordinary positive numeric moments. */
    if(!param && !deriv && !odd && sign(n)>0 && sign(r)<0) return 0;
    if(!param && !deriv && !odd && sign(n)>0 && sign(r)>0 && op(n)==NUM &&
       op(v->p)==NUM && (log || minus || scalar(v->p)+1>=scalar(n))) return 0;
    E outside=minus&&log?neg(INFV):INFV;
    E off=minus?(log?EMPTY:deriv?INFV:neg(INFV)):INFV;
    E null=minus?EMPTY:INFV;
    if(zero(r)) return null;
    E no_order=minus?eq(r,Z,null,cond(GT,r,Z,outside,off)):INFV;
    if(zero(n)) return no_order;
    E s=divide(add(v->p,O),n);
    int lower=minus&&!log?1+deriv:0;
    double d=numeric(s,0,0);
    E value=outside;
    if(!(d<=lower) && (deriv || odd || !(sign(r)<0))){
        /* t = r x^n. The squared kernel with an exp(t) numerator
           is even. Its Mellin transform shifts the zeta argument
           down by one. A logarithm shifts it up by one. */
        E t=log?add(s,O):deriv?sub(s,O):s;
        E z=minus?unary(ZETA_FN,t):alternating(t,deriv,log);
        if(log && minus) z=neg(z);
        /* Odd positive integers contribute to 1/sinh(t). Without
           exp(t) in the squared Bose kernel the kth weight is k-1. */
        if(odd) z=mul(mul(hyp?TWO:O,sub(O,power(TWO,neg(s)))),z);
        if(hyp && deriv) z=cas_scale(4,z);
        if(square){
            /* Keep adjacent zeta orders paired for compensated
               evaluation beyond the small exact even powers. */
            E low=0,high=0;
            if(!minus && !(d>2)){
                E at_one=sub(unary(LOG,TWO),rat(1,2));
                if(d==1) low=at_one;
                else {
                    E eta=mul(sub(O,power(TWO,neg(t))),unary(ZETA_FN,s));
                    low=eq(t,Z,at_one,sub(eta,z));
                }
            }
            if(minus || !(d<=2)){
                E u=d>=13?node(ZETA_FN,t,0):unary(ZETA_FN,t);
                E w=d>=13?node(ZETA_FN,s,0):unary(ZETA_FN,s);
                high=sub(u,w);
                if(!minus){
                    /* eta(s)-eta(s-1) in the absolutely convergent
                       strip, without subtracting two values near 1. */
                    E h=power(TWO,neg(t));
                    high=sub(mul(h,u),mul(sub(O,h),high));
                }
            }
            z=low && high?cond(GT,s,TWO,high,low):low?low:high;
        }
        E scale=(deriv || odd)?unary(ABS,r):r;
        value=divide(mul(unary(GAMMA_FN,s),z),mul(unary(ABS,n),power(scale,s)));
        if(!isfinite(d)) value=cond(GT,s,integer(lower),value,outside);
    }
    if(odd) value=cond(GT,r,Z,value,neg(value));
    else if(!deriv || square) value=cond(GT,r,Z,value,off);
    if(hyp || pair || square){
        /* A zero denominator is invalid at every order. Test it
           before the unresolved exponent can guard the error. */
        if(contains_kind(n,VAR)) value=eq(n,Z,odd?cond(GT,r,Z,INFV,neg(INFV)):INFV,value);
        return eq(r,Z,null,value);
    }
    if(minus || deriv) value=eq(r,Z,null,value);
    if(contains_kind(n,VAR)) value=eq(n,Z,no_order,value);
    return value;
}
/* Differentiate the integral in p inside its open convergence
   strip. Positive logarithmic order removes the simple pole at
   x=1 in the minus case. No principal value is used. */
static E logarithmic(Product *v){
    if(v->log || v->num || !v->logs || v->m!=1) return 0;
    E a=left(v->den),b=right(v->den),n,r;
    if(op(v->den)==SUB) b=neg(b);
    if(depends(a,v->x)){E k=a;a=b;b=k;}
    if(depends(a,v->x) || !mono(b,v->x,&n,&r) || zero(n)) return 0;
    if(sign(a)<0){a=neg(a);r=neg(r);v->c=neg(v->c);}
    if(sign(a)!=1 || !sign(r)) return 0;
    bool plus=sign(r)>0;
    if(!plus && !zero(add(a,r))) return 0;
    E ratio=plus?divide(a,r):O;
    if(isint(a,1) && isint(ratio,1) && op(v->p)==NUM && op(n)==NUM &&
       num(n)>0 && op(v->c)==NUM) return 0;
    E s=divide(add(v->p,O),n),pi=cas_pi();
    double d=numeric(s,0,0);
    if(d<=0 || d>=1) return BAD;
    E sn=unary(SIN,mul(pi,s)),cot=divide(unary(COS,mul(pi,s)),sn);
    E scale=divide(pi,n),base=divide(pi,mul(a,unary(ABS,n)));
    if(plus) base=divide(base,sn);
    int m=v->logs;
    extern E cas_cot_poly718(int,bool,E);
    E y=cas_cot_poly718(m,plus,cot);
    if(!isint(ratio,1)){
        E shift=divide(unary(LOG,ratio),pi);
        int coeff=1;
        for(int j=1;j<=m;j++){
            coeff=coeff*(m+1-j)/j;
            E t=cas_cot_poly718(m-j,plus,cot);
            y=cas_add_mul(y,cas_scale(coeff,t),cas_pow_int(shift,j));
        }
        base=mul(base,power(ratio,s));
    }
    y=mul(base,mul(y,cas_pow_int(scale,m)));
    if(!isfinite(d)) y=cond(GT,s,Z,cond(LT,s,O,y,BAD),BAD);
    if(contains_kind(n,VAR)) y=eq(n,Z,plus?BAD:EMPTY,y);
    return y;
}
/* x=l+(h-l)u. Each nonconstant factor is reduced to
   c*u^p*(1-u)^q on the open unit interval. Keep the sign of
   each base until its exponent has been applied. Negative bases
   only admit real powers when (-1)^p is itself real. */
extern E cas_simple_terms710(E);
typedef struct { E x,l,h,width,guard[4],arg; int dir,count,logs; } Chart;
typedef struct { E c,p,q; int sign; } Edge;
static bool affine(Chart *v,E f,Edge *w){
    E x=v->x;
    if(polynomial_order(f,x)!=1) return false;
    E slope=diff(f,x);
    int s=sign(slope);
    if(!s || depends(slope,x)) return false;
    bool low=zero(subst(f,x,v->l));
    if(!low && !zero(subst(f,x,v->h))) return false;
    *w=(Edge){unary(ABS,slope),low?O:Z,low?Z:O,s*v->dir*(low?1:-1)};
    return true;
}
static bool edge(Chart *v,E f,Edge *w,int depth){
    tick();
    if(!depth) return false;
    int k=op(f);
    E a=left(f),b=right(f);
    if(!depends(f,v->x)){
        int s=sign(f);
        if(!s) return false;
        *w=(Edge){s<0?neg(f):f,Z,Z,s};return true;
    }
    if(k==LOG || (k==POW && op(a)==LOG && cas_exact_den(b)==1)){
        E arg=k==LOG?a:left(a);
        int n=k==LOG?1:num(b);
        if(n<1 || n>8-v->logs || (v->arg && v->arg!=arg)) return false;
        v->arg=arg;v->logs+=n;
        *w=(Edge){O,Z,Z,1};
        return true;
    }
    if(k==MUL || k==DIV){
        if(k==DIV && contains_kind(b,LOG)) return false;
        Edge t;
        if(!edge(v,a,w,depth-1) || !edge(v,b,&t,depth-1)) return false;
        w->c=binary(k,w->c,t.c); w->sign*=t.sign;
        int addsub=k==MUL?ADD:SUB;
        w->p=binary(addsub,w->p,t.p);
        w->q=binary(addsub,w->q,t.q);
        return true;
    }
    if(k==NEG || k==ABS || k==SQRT || (k==POW && !depends(b,v->x))){
        if(k!=NEG && contains_kind(a,LOG)) return false;
        int before=v->count;
        if(!edge(v,a,w,depth-1)) return false;
        if(k==ABS || k==NEG){
            if(k==ABS && v->count!=before) return false;
            w->sign=k==ABS?1:-w->sign;
            return true;
        }
        if(v->count!=before) return false;
        E d=k==POW?b:rat(1,2);
        w->c=power(w->c,d);
        if(w->sign<0){
            if(op(d)==NUM){
                if(!(den(d)%2)){v->count=-1;return false;}
                w->sign=num(d)%2?-1:1;
            }else if(contains_kind(d,VAR)){
                if(v->count>=4) return false;
                E unit=power(integer(-1),d);
                v->guard[v->count++]=unit;
                w->sign=1;
            }else return false;
        }
        w->p=mul(w->p,d);w->q=mul(w->q,d);
        return true;
    }
    return affine(v,f,w);
}
/* On t in (0,1), integrate t^(s-1) (1-t)^m log(L t)^k.
   Differentiation in s, or k integrations by parts, gives a
   terminating recurrence. Form the lower boundary only for s>0. */
static E log_poly(E s,E L,int k) {
    E v=O;
    for(int j=1;j<=k;j++){
        tick();
        v=sub(cas_pow_int(L,j),mul(divide(integer(j),s),v));
    }
    return divide(v,s);
}
static E log_segment(Chart *v,Edge w){
    Edge t;
    if(!affine(v,v->arg,&t)) return 0;
    if(t.sign<0) return EMPTY;
    if(v->count) return 0;
    if(isint(t.q,1)){ E a=w.p;w.p=w.q;w.q=a; }
    if(cas_exact_den(w.q)!=1 || num(w.q)<0 || num(w.q)>10) {
        extern E cas_beta_log720(E,E,int,int,E);
        E s=add(w.p,O),l=unary(LOG,mul(t.c,v->width));
        E u=cas_beta_log720(s,add(w.q,O),v->logs,0,l);
        if(!u || op(u)==DIVERGES) return u;
        extern E cas_positive_scale720(E,E,bool);
        E y=cas_positive_scale720(u,mul(w.c,power(v->width,add(s,w.q))),false);
        return w.sign<0?neg(y):y;
    }
    E s=add(w.p,O),pole=v->logs%2?neg(INFV):INFV,y=pole;
    if(!(numeric(s,0,0)<=0)){
        E L=unary(LOG,mul(t.c,v->width));
        int m=num(w.q),c=1;
        y=Z;
        for(int j=0;j<=m;j++){
            E u=log_poly(add(s,integer(j)),L,v->logs);
            y=add(y,cas_scale(c,u));
            c=-c*(m-j)/(j+1);
        }
        y=mul(w.c,mul(power(v->width,add(s,w.q)),y));
        y=cond(GT,w.p,integer(-1),y,pole);
    }
    return w.sign<0?neg(y):y;
}
static E segment(Chart *v,E f){
    Edge w;
    v->count=v->logs=0;v->arg=0;
    if(!edge(v,f,&w,16)) return v->count<0?EMPTY:0;
    if(v->logs) return log_segment(v,w);
    E p=w.p,q=w.q;
    if(!contains_kind(p,VAR) && !contains_kind(q,VAR)) return 0;
    E s=add(p,O),t=add(q,O),e=add(cas_simple_terms710(add(p,q)),O),total=add(e,O);
    E unit=O,pole=INFV;
    /* On a real branch each sign is ±1 and is its own inverse. */
    for(int i=0;i<v->count;i++) unit=mul(unit,v->guard[i]);
    if(v->count) pole=cond(LT,unit,Z,neg(INFV),INFV);
    E y=pole;
    if(!(numeric(s,0,0)<=0 || numeric(t,0,0)<=0 || numeric(total,0,0)<=0)){
        y=mul(unit,mul(w.c,power(v->width,e)));
        if(isint(t,1)) y=divide(y,s);
        else if(isint(s,1)) y=divide(y,t);
        else if(isint(total,1)) y=mul(y,divide(cas_pi(),unary(SIN,mul(cas_pi(),s))));
        else y=mul(y,divide(mul(unary(GAMMA_FN,s),unary(GAMMA_FN,t)),unary(GAMMA_FN,total)));
        y=cond(GT,q,integer(-1),y,pole);
        y=cond(GT,p,integer(-1),y,pole);
    }
    if(w.sign<0) y=neg(y);
    for(int i=0;i<v->count;i++)
        y=eq(unary(IM_FN,v->guard[i]),Z,y,EMPTY);
    return y;
}
static E edges(E f,E x,E lo,E hi){
    if(contains_kind(lo,IMAG) || contains_kind(hi,IMAG) ||
       (isint(lo,0) && isint(hi,1)) || !contains_kind(f,POW)) return 0;
    if(isint(lo,0) && contains_kind(f,LOG) &&
       !contains_kind(f,SUB) && !contains_kind(f,ADD)) return 0;
    E width=cas_simple_terms710(sub(hi,lo));
    if(zero(width)) return Z;
    int s=sign(width);
    if(isint(lo,0) && s==1 && (f==x || (op(f)==POW && left(f)==x))) return 0;
    Chart v={.x=x,.l=lo,.h=hi,.width=s==1?width:unary(ABS,width),.dir=1};
    E y=segment(&v,f);
    if(!y || s==1) return y;
    v.dir=-1;
    E other=segment(&v,f);
    if(!other) return 0;
    if(op(other)!=NO_REAL) other=neg(other);
    if(v.logs) return eq(width,Z,Z,cond(GT,width,Z,y,other));
    return eq(width,Z,Z,cond(LT,lo,hi,y,other));
}
/* Distance t from the zero of an affine logarithm. Check the
   infinite endpoint first, then handle a lower cutoff at t=0
   separately. No continuation through a negative log argument. */
static E first_log(E f,E x,int depth) {
    if(depth<=0 || !depends(f,x)) return 0;
    int k=op(f);
    if(k==LOG) return left(f);
    if(k!=MUL && k!=DIV && k!=NEG && k!=POW) return 0;
    E a=first_log(left(f),x,depth-1);
    return a || k!=MUL?a:first_log(right(f),x,depth-1);
}
static E log_ray(E f,E x,E endpoint,int dir){
    if(contains_kind(endpoint,INF)) return 0;
    E arg=first_log(f,x,16);
    if(!arg || polynomial_order(arg,x)!=1) return 0;
    E scale=diff(arg,x);
    int slope=sign(scale);
    if(!slope || depends(scale,x)) return 0;
    E root=neg(divide(subst(arg,x,Z),scale));
    Chart v={.x=x,.l=root,.h=root,.dir=dir};
    Edge w;
    if(!edge(&v,f,&w,16) || !v.logs || v.arg!=arg) return 0;
    if(slope!=dir) return EMPTY;
    if(v.count) return 0;
    E t=cas_simple_terms710(dir==1?sub(endpoint,root):sub(root,endpoint));
    if(sign(t)<0) return EMPTY;
    E s=add(w.p,O),pos=w.sign<0?neg(INFV):INFV;
    /* For p=-1 and odd k the two divergences have opposite signs. */
    E both=v.logs%2?cond(LT,s,Z,neg(pos),cond(GT,s,Z,pos,BAD)):pos;
    if(zero(t)) return both;
    E y=pos;
    if(!(numeric(s,0,0)>=0)){
        E L=unary(LOG,mul(unary(ABS,scale),t));
        E z=mul(w.c,mul(power(t,s),log_poly(s,L,v.logs)));
        y=cond(LT,s,Z,w.sign<0?z:neg(z),pos);
    }
    if(sign(t)==1) return y;
    return eq(t,Z,both,cond(GT,t,Z,y,EMPTY));
}
E cas_mellin718(E f,E x,E lo,E hi){
    if(contains_kind(f,PIECE) || contains_kind(f,IMAG) || contains_kind(f,INF) ||
       contains_kind(f,DIRAC) || cas_has_signal(f)) return 0;
    if((op(hi)==INF || (op(lo)==NEG && op(left(lo))==INF)) &&
       contains_kind(f,LOG) && contains_kind(f,POW) &&
       (cas_sum_parameters(f,x) || contains_kind(lo,VAR) || contains_kind(hi,VAR))){
        E y=op(hi)==INF?log_ray(f,x,lo,1):log_ray(f,x,hi,-1);
        if(y) return y;
    }
    if(op(hi)!=INF) return contains_kind(lo,INF)?0:edges(f,x,lo,hi);
    if(!isint(lo,0)) return 0;
    Product v={.x=x,.p=Z,.c=O};
    if(!factors(&v,f,false) || !v.den) return 0;
    E y=v.logs?logarithmic(&v):thermal(&v);
    return weighted(v.c,y);
}

