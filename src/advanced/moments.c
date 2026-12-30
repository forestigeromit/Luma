/* Half-line moments. Separate the two tails before using parity:
   a divergent odd integral does not have value zero. */
#include "qfield.h"

#include "moments.h"

static E one(void) { return integer(1); }
static E zero(void) { return integer(0); }

static E degree(E f,E x) {
    if(f==x) return one();
    if(left(f)!=x) return 0;
    if(op(f)==SQRT) return rat(1,2);
    if(op(f)==POW && op(right(f))==NUM) return right(f);
    return 0;
}

/* Read a*x^n. Keep coefficients symbolic, including a^2. */
enum { PARAMETER=1, RECIPROCAL=2 };
static E monomial(E f,E x,E *n,int parameters) {
    if(op(f)==NEG) {
        E a=monomial(left(f),x,n,parameters);
        return a?neg(a):0;
    }
    if(op(f)==MUL || op(f)==DIV) {
        E a=left(f),b=right(f);
        if(op(f)==MUL && !depends(a,x)) { E t=a; a=b; b=t; }
        if(depends(b,x)) {
            if(!parameters) return 0;
            if(!depends(a,x)) {
                if(!(parameters&RECIPROCAL) || op(f)!=DIV) return 0;
                E v=monomial(b,x,n,parameters);
                if(!v) return 0;
                *n=neg(*n);
                return divide(a,v);
            }
            E p,q,u=monomial(a,x,&p,parameters),v=monomial(b,x,&q,parameters);
            if(!u || !v) return 0;
            *n=binary(op(f)==MUL?ADD:SUB,p,q);
            return isint(*n,0)?0:binary(op(f),u,v);
        }
        E c=monomial(a,x,n,parameters);
        return c?binary(op(f),c,b):0;
    }
    if(parameters && op(f)==POW && left(f)==x && op(right(f))!=NUM && !depends(right(f),x)) {
        *n=right(f);
        return one();
    }
    *n=degree(f,x);
    return *n && (num(*n)>0 || ((parameters&RECIPROCAL) && num(*n)<0))?one():0;
}

static E coefficient(E f,E x,E *n) {
    return monomial(f,x,n,false);
}

bool cas_read_mellin(Moment *v,E f,bool inverse) {
    tick();
    int k=op(f);
    E a=left(f),b=right(f),x=v->x;
    if(!depends(f,x)) {
        v->weight=binary(inverse?DIV:MUL,v->weight,f);
        return true;
    }
    if(k==NEG) {
        v->weight=neg(v->weight);
        return cas_read_mellin(v,a,inverse);
    }
    if(k==MUL || k==DIV)
        return cas_read_mellin(v,a,inverse) && cas_read_mellin(v,b,inverse!=(k==DIV));
    if(v->parameters && k==POW && a==x && op(b)!=NUM && !depends(b,x)) {
        v->p=binary(inverse?SUB:ADD,v->p,b);
        v->even_root=true; /* No automatic continuation across x=0. */
        return true;
    }
    E d=degree(f,x);
    if(d) {
        v->even_root|=den(d)%2==0;
        v->negative^=num(d)%2!=0;
        v->p=binary(inverse?SUB:ADD,v->p,d);
        return v->parameters || op(v->p)==NUM;
    }
    if(!inverse && !v->frequency && (k==SIN || k==COS)) {
        v->frequency=monomial(a,x,&v->wave_power,v->parameters);
        v->sine=k==SIN;
        return v->frequency && (v->parameters || isint(v->wave_power,1));
    }
    if(v->rate) return false;
    if((inverse && (k==ADD || k==SUB)) || (!inverse && k==LOG)) {
        bool logarithm=k==LOG;
        E u=logarithm?a:f,h=left(u),g=right(u);
        if(op(u)==ADD && isint(h,1)) { E t=h; h=g; g=t; }
        if(logarithm && op(u)==SUB) { E t=h; h=g; g=t; }
        if((op(u)==ADD || op(u)==SUB) && op(h)==EXP && isint(g,1)) {
            E c=coefficient(left(h),x,&v->n);
            if(!c) return false;
            v->rate=logarithm?neg(c):c;
            v->thermal=(op(u)==ADD?1:-1)*(logarithm?2:1);
            return true;
        }
    }
    int mode=(v->parameters?PARAMETER:0)|(v->reciprocal?RECIPROCAL:0);
    if(k==EXP) {
        E c=monomial(a,x,&v->n,mode);
        if(!c) return false;
        v->rate=inverse?c:neg(c);
        return true;
    }
    E m=one();
    if(k==POW && (op(b)==NUM || (v->parameters && !depends(b,x)))) { m=b; f=a; }
    else if(k==SQRT) { m=rat(1,2); f=a; }
    if(!inverse) m=neg(m);
    if((!v->parameters && op(m)!=NUM) || (op(m)==NUM && num(m)<=0) ||
       (op(f)!=ADD && op(f)!=SUB)) return false;
    bool minus=op(f)==SUB;
    a=left(f); b=right(f);
    if(minus) b=neg(b);
    if(depends(a,x)) { E t=a; a=b; b=t; }
    if(depends(a,x)) return false;
    v->m=m; v->c=a;
    v->rate=monomial(b,x,&v->n,mode);
    return v->rate!=0;
}

/* Only signs with a structural justification are used. A bare real
   parameter squared or in abs is generic nonzero, as in 1/abs(a). */
static int sign_of(E a) {
    int k=op(a);
    if(k==NUM || k==WIDE || k==REAL) return (scalar(a)>0)-(scalar(a)<0);
    if(k==PI || k==EULER) return 1;
    if(k==NEG) return -sign_of(left(a));
    if(op(left(a))==VAR && (k==ABS || (k==POW && isint(right(a),2)))) return 1;
    return 0;
}

/* B(s,m-s). For integer m use the reflection formula and cancel
   recurrence factors in Q, retaining gamma for larger general orders. */
static E beta(E s,E t,E m) {
    if(den(s)==1) { E tmp=t; t=s; s=tmp; }
    if(den(t)==1 && num(t)<=16) {
        E value=divide(one(),s);
        for(int j=1;j<num(t);j++)
            value=mul(value,divide(integer(j),add(s,integer(j))));
        if(op(value)==NUM) return value;
    }
    if(den(m)==1 && den(s)>1 && num(m)<=16) {
        E p=one(),pi=cas_pi();
        for(int j=1;j<num(m);j++) {
            p=mul(p,divide(sub(integer(j),s),integer(j)));
            if(op(p)!=NUM) break;
        }
        if(op(p)==NUM) {
            E y=unary(SIN,mul(s,pi));
            if(op(y)==NEG) { y=left(y); p=neg(p); }
            if(op(y)==MUL && op(left(y))==NUM) { p=divide(p,left(y)); y=right(y); }
            if(op(y)==SQRT && op(left(y))==NUM)
                return mul(divide(p,left(y)),mul(pi,y));
            return divide(mul(p,pi),y);
        }
    }
    return divide(mul(unary(GAMMA_FN,s),unary(GAMMA_FN,t)),unary(GAMMA_FN,m));
}

/* A real sine or cosine over an even Cauchy denominator. The cosine
   recurrence integrates the derivative of x/(x^2+b^2)^j by parts.
   Keep the conditional j=1 sine integral separate from the zero mode. */
static E cauchy_wave(const Moment *v,bool plus,bool minus)
{
    if(!v->c || !isint(v->n,2) || den(v->m)!=1 || op(v->frequency)!=NUM ||
       !isint(v->p,v->sine?1:0)) return 0;
    E z=v->frequency,a=unary(ABS,z),b2=divide(v->c,v->rate),b=unary(SQRT,b2);
    E pi=cas_pi(),decay=unary(EXP,neg(mul(b,a)));
    E y=divide(mul(pi,decay),mul(integer(2),b));
    int m=num(v->m),n=m-v->sine;
    if(n>=2) {
        E prev=y;
        y=divide(mul(y,add(one(),mul(b,a))),mul(integer(2),b2));
        for(int j=2;j<n;j++) {
            tick();
            E q=integer64(2*(int64_t)j),r=integer64(2*(int64_t)j-2);
            E t=add(mul(sub(q,one()),y),mul(divide(power(z,integer(2)),r),prev));
            prev=y;
            y=divide(t,mul(q,b2));
        }
    }
    if(v->sine) {
        if(!num(z)) return zero();
        y=mul(y,n?divide(z,integer64(2*(int64_t)n)):mul(integer(num(z)>0?1:-1),b));
    }
    if(plus && minus) y=mul(integer(2),y);
    return mul(v->weight,divide(y,power(v->rate,v->m)));
}

/* t=a*x^n. Integrate the geometric series of 1/(exp(t) +/- 1)
   or log(1 +/- exp(-t)) against t^(s-1). At s=1 the alternating
   series is ln 2, not 0*zeta(1). */
static E thermal_moment(const Moment *v,E s)
{
    int k=v->thermal;
    E t=k==2 || k==-2?add(s,one()):s;
    if(op(t)!=NUM) return 0;
    if(k==-1 && num(t)<=den(t)) return fail("Diverges");
    E factor;
    if(k==1 && isint(t,1)) factor=unary(LOG,integer(2));
    else {
        if(num(t)<=den(t)) return 0;
        factor=unary(ZETA_FN,t);
        if(k>0) factor=mul(sub(one(),power(integer(2),sub(one(),t))),factor);
        if(k==-2) factor=neg(factor);
    }
    E g=unary(GAMMA_FN,s);
    return op(factor)==DIV?divide(mul(g,left(factor)),right(factor)):mul(g,factor);
}

E cas_moment(E f,E x,bool plus,bool minus) {
    Moment v={.x=x,.p=zero(),.weight=one()};
    if(!cas_read_mellin(&v,f,false) || !v.rate) return 0;
    if(v.frequency && (!v.c || !isint(v.n,2))) return 0;
    if(minus && (v.even_root || den(v.n)%2==0)) return fail("Outside real domain");
    bool flip=minus && num(v.n)%2!=0;
    int a=sign_of(v.rate),c=v.c?sign_of(v.c):1;
    if(!a || !c) return 0;
    if(c<0) {
        if(den(v.m)!=1) return 0;
        v.c=neg(v.c); v.rate=neg(v.rate); a=-a;
        if(num(v.m)%2) v.weight=neg(v.weight);
    }
    if(flip && !plus) { v.rate=neg(v.rate); a=-a; }
    if(v.thermal && (a<0 || (flip && plus))) return 0;
    if(a<0 || (flip && plus)) {
        if(v.c && scalar(v.m)<1) return 0;
        return fail(v.c?"Pole in interval":"Diverges");
    }
    if(v.frequency) return cauchy_wave(&v,plus,minus);
    E s=divide(add(v.p,one()),v.n);
    if(op(s)!=NUM) return 0;
    if(num(s)<=0) return fail("Diverges");
    E t=v.c?sub(v.m,s):0;
    if(v.c && op(t)!=NUM) return 0;
    if(t && num(t)<=0) return fail("Diverges");
    E value=v.thermal?thermal_moment(&v,s):t?beta(s,t,v.m):unary(GAMMA_FN,s);
    if(!value) return 0;
    if(plus && minus && v.negative) return zero();
    if(minus && v.negative) v.weight=neg(v.weight);
    E scale=divide(plus && minus?integer(2):one(),v.n);
    E bottom=power(v.rate,s);
    if(t) bottom=mul(bottom,power(v.c,t));
    /* Keep simple reciprocal factors as divisions, e.g. pi/2. */
    if(op(scale)==NUM && num(scale)==1)
        bottom=mul(integer(den(scale)),bottom);
    else value=mul(scale,value);
    E result=mul(v.weight,divide(value,bottom));
    /* For a vanishing scale every nonzero pure-power moment diverges
       at one end. Cancellation by parity is not a convergent integral. */
    E params[]={v.rate,v.c};
    for(int i=0;i<2;i++) {
        E q=params[i];
        if((op(q)==ABS || (op(q)==POW && isint(right(q),2))) &&
           op(left(q))==VAR && !v.thermal && !contains_kind(v.weight,VAR)) {
            E bad=(plus && minus && v.negative)?node(DIVERGES,0,0):node(INF,0,0);
            if(op(bad)==INF && sign_of(v.weight)<0) bad=neg(bad);
            result=piece(node(EQ,left(q),zero()),bad,result);
        }
    }
    return result;
}

/* Endpoint weights C (x-l)^p (h-x)^q, extended on the unit interval
   to C x^p (1-x^n)^q. Track the real sign of each factor before raising
   the product to a fractional power. */
typedef struct { E c,p,q,n; } Weight;

static __attribute__((noinline)) bool endpoint_poly(Weight *w,E f,E x,E l,E h) {
    int order=polynomial_order(f,x);
    QFrac r;
    if(order<1 || order>ROOT_DEG || !qf_read(f,x,&r) || r.q.d || qp_zero(&r.p))
        return false;
    QPoly d={.d=1,.c={neg(l),one()}};
    int p=0;
    while(r.p.d && qp_div(&r.p,&r.p,&d)) p++;
    d.c[0]=h; d.c[1]=integer(-1);
    int q=r.p.d;
    while(r.p.d) if(!qp_div(&r.p,&r.p,&d)) return false;
    *w=(Weight){r.p.c[0],integer(p),integer(q),q?one():0};
    return true;
}

static bool weight(Weight *w,E f,E x,E l,E h) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(op(f)==NUM) { *w=(Weight){f,zero(),zero(),0}; return true; }
    if(k==MUL || k==DIV) {
        Weight t;
        if(!weight(w,a,x,l,h) || !weight(&t,b,x,l,h) ||
           (w->n && t.n && w->n!=t.n)) return false;
        w->c=binary(k,w->c,t.c);
        int combine=k==DIV?SUB:ADD;
        w->p=binary(combine,w->p,t.p);
        w->q=binary(combine,w->q,t.q);
        if(t.n) w->n=t.n;
        return op(w->p)==NUM && op(w->q)==NUM;
    }
    if(k==NEG || k==ABS || k==SQRT || (k==POW && op(b)==NUM)) {
        if(!weight(w,a,x,l,h)) return false;
        if(k==NEG || k==ABS) { w->c=unary(k,w->c); return true; }
        E d=k==SQRT?rat(1,2):b;
        if(den(d)%2==0 && numeric(w->c,0,0)<0) fail("Outside real domain");
        w->c=power(w->c,d);
        w->p=mul(w->p,d); w->q=mul(w->q,d);
        return op(w->c)!=REAL && op(w->p)==NUM && op(w->q)==NUM;
    }
    if(isint(l,0) && isint(h,1) && k==SUB && isint(a,1)) {
        E n=degree(b,x);
        if(n && num(n)>0) { *w=(Weight){one(),zero(),one(),n}; return true; }
    }
    return endpoint_poly(w,f,x,l,h);
}

static E finite_beta(E f,E x,E l,E h) {
    Weight w;
    if(op(l)!=NUM || op(h)!=NUM || !weight(&w,f,x,l,h)) return 0;
    if(!w.n) w.n=one();
    if(num(w.p)<=-den(w.p) || num(w.q)<=-den(w.q)) return fail("Pole in interval");
    /* Leave the elementary one-endpoint and polynomial primitives intact. */
    if(!num(w.q) || (!num(w.p) && isint(w.n,1)) ||
       (num(w.p)>=0 && num(w.q)>=0 && den(w.p)==1 && den(w.q)==1) ||
       (op(f)==SQRT && w.p==rat(1,2) && w.q==w.p && isint(w.n,1))) return 0;
    E s=divide(add(w.p,one()),w.n),t=add(w.q,one()),m=add(s,t);
    if(op(s)!=NUM || op(t)!=NUM || op(m)!=NUM) return 0;
    if(isint(add(w.q,w.q),-1) && isint(add(s,s),1) && !isint(w.n,1) &&
       !isint(w.p,0)) return 0;
    E scale=power(sub(h,l),sub(m,one()));
    E value=beta(s,t,m);
    return divide(mul(w.c,mul(scale,value)),w.n);
}

/* On (0,1), x^(n-1) log(x)^j/(1 +/- x^n) reduces by u=x^n
   to the zeta or alternating zeta integral. */
typedef struct { E p,c,n; int logs,sign; } Logs;
static E binomial_rate(E f,E x,int *sign) {
    E a=left(f),b=right(f);
    if(op(f)==ADD && isint(b,1)) { E t=a; a=b; b=t; }
    if((op(f)!=SUB && op(f)!=ADD) || !isint(a,1)) return 0;
    *sign=op(f)==ADD?1:-1;
    E n=degree(b,x);
    return n && num(n)>0?n:0;
}
static bool logs(Logs *w,E f,E x,bool inverse) {
    tick();
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==NEG) { w->c=neg(w->c); return logs(w,a,x,inverse); }
    if(k==MUL || k==DIV) return logs(w,a,x,inverse) && logs(w,b,x,inverse!=(k==DIV));
    if(k==NUM) {
        w->c=binary(inverse?DIV:MUL,w->c,f);
        return op(w->c)==NUM;
    }
    E p=degree(f,x);
    if(p) {
        w->p=binary(inverse?SUB:ADD,w->p,p);
        return op(w->p)==NUM;
    }
    if(inverse && !w->n && (w->n=binomial_rate(f,x,&w->sign))) return true;
    if(k==LOG && a==x) p=one();
    else if(k==POW && op(a)==LOG && left(a)==x && cas_exact_den(b)==1) p=b;
    else return false;
    int64_t m=w->logs+(int64_t)(inverse?-1:1)*num(p);
    if(m<=-INT32_MAX || m>=INT32_MAX) return false;
    w->logs=(int)m;
    return true;
}

/* On the open strip 0<p+1<n differentiate the Mellin kernel.
   For 1-x^n a positive power of log x removes the singularity at 1.
   Differentiate cot(theta) for this case, csc(theta) otherwise. */
E cas_log_weights619(E f,E x) {
    Logs w={.c=one(),.p=zero()};
    if(!logs(&w,f,x,false) || !w.n || w.logs<1 || w.logs>8) return 0;
    E a=add(w.p,one()),gap=sub(w.n,a);
    if(op(a)!=NUM || op(gap)!=NUM) return 0;
    if(num(a)<=0 || num(gap)<=0) return fail("Diverges");
    E s=divide(cas_pi(),w.n),r=divide(a,w.n);
    if(op(r)!=NUM) return 0;
    E theta=mul(r,cas_pi()),sn=unary(SIN,theta);
    E t=divide(unary(COS,theta),sn);
    extern E cas_cot_poly718(int,bool,E);
    E p=cas_cot_poly718(w.logs,w.sign>0,t);
    if(w.sign>0) p=divide(p,sn);
    return mul(mul(w.c,p),cas_pow_int(s,w.logs+1));
}

/* D cot = -1-cot^2. Include the logarithmic derivative of csc
   in the plus case. The polynomial coefficients remain integral. */
E cas_cot_poly718(int logs,bool plus,E t) {
    int j=!plus;
    int coeff[10]={0};
    coeff[j]=1;
    for(int i=0;i<logs;i++) {
        tick();
        int last=0;
        for(int k=0;k<=j+1;k++) {
            int v=coeff[k];
            coeff[k]=last-(k<j?(k+1)*coeff[k+1]:0);
            last=-(k+plus)*v;
        }
        j++;
    }
    E p=zero();
    for(int k=j;k>=0;k--) p=cas_add_mul(integer(coeff[k]),p,t);
    return p;
}

static E log_moment(E f,E x,E l,E h) {
    bool unit=isint(l,0) && isint(h,1);
    if(unit && op(f)==DIV && right(f)==x && op(left(f))==LOG) {
        int sign;
        E n=binomial_rate(left(left(f)),x,&sign);
        if(n) return divide(zeta_integer(2),sign>0?mul(integer(2),n):neg(n));
    }
    if(unit && op(f)==MUL && op(left(f))==LOG && op(right(f))==LOG) {
        E a=left(left(f)),b=left(right(f));
        if(b==x) { E tmp=a; a=b; b=tmp; }
        if(a==x && b==sub(one(),x)) return sub(integer(2),zeta_integer(2));
    }
    Logs w={.c=one(),.p=zero()};
    if(!logs(&w,f,x,false) || !w.logs) return 0;
    int j=w.logs;
    if(!w.n && isint(w.p,-1)) {
        /* t=log(x). The endpoints 0 and infinity are both infinite
           in t, while x=1 is an ordinary finite-power singularity. */
        double lo=numeric(l,0,0),hi=numeric(h,0,0);
        if(lo<0) return fail("Outside real domain");
        if(lo<=1 && hi>=1 && j<0) return fail("Pole in interval");
        if((lo==0 || isinf(hi)) && j>=-1) return fail("Diverges");
        if(j==-1) {
            E a=unary(ABS,unary(LOG,l)),b=unary(ABS,unary(LOG,h));
            return mul(w.c,unary(LOG,divide(b,a)));
        }
        E d=integer(j+1);
        E a=lo==0?zero():power(unary(LOG,l),d);
        E b=isinf(hi)?zero():power(unary(LOG,h),d);
        return mul(w.c,divide(sub(b,a),d));
    }
    if(!unit && !w.n && j>=1 && j<=16 && (op(h)==INF || isint(l,0))) {
        /* P(log x) x^p has a single finite boundary term whenever
           p+1 has the right sign. Build P by integration by parts. */
        bool tail=op(h)==INF;
        E x0=tail?l:h,a=add(w.p,one());
        if(op(a)!=NUM || numeric(l,0,0)<0) return 0;
        if((tail && isint(l,0)) || (tail?num(a)>=0:num(a)<=0)) return fail("Diverges");
        E t=unary(LOG,x0),p=one();
        for(int k=1;k<=j;k++) {
            tick();
            p=sub(cas_pow_int(t,k),mul(divide(integer(k),a),p));
            if(contains_kind(p,REAL)) return 0;
        }
        return mul(divide(w.c,tail?neg(a):a),mul(power(x0,a),p));
    }
    if(!unit || j<1) return 0;
    E a=add(w.p,one());
    if(op(a)!=NUM) return 0;
    if(num(a)<=0) return fail("Diverges");
    bool odds=w.n && w.sign<0 && w.n==add(a,a);
    if(w.n && a!=w.n && !odds) return 0;
    E scale=unary(FACT,integer(j));
    if(j%2) scale=neg(scale);
    E value=divide(mul(w.c,scale),cas_pow_int(a,j+1));
    if(w.n) {
        if(w.sign>0 || odds) value=mul(value,sub(one(),power(integer(2),integer(odds?-j-1:-j))));
        value=mul(value,zeta_integer(j+1));
    }
    return value;
}

/* Frullani differences and one integration by parts for the squared
   denominator. Each half-line has to converge separately. */
static E differences(E f,E x,E l,E h) {
    bool pos=op(h)==INF,negside=op(l)==NEG && op(left(l))==INF;
    if(!(pos && (negside || isint(l,0))) && !(negside && isint(h,0))) return 0;
    if(op(f)!=DIV || op(left(f))!=SUB) return 0;
    bool square=right(f)==power(x,integer(2));
    if(!square && right(f)!=x) return 0;
    E a=left(left(f)),b=right(left(f)),m,n;
    int k=isint(a,1)?op(b):op(a);
    if((k!=COS && k!=EXP) || (square && k!=COS)) return 0;
    if(!(isint(a,1) || op(a)==k) || !(isint(b,1) || op(b)==k)) return 0;
    if(!isint(a,1)) {
        a=coefficient(left(a),x,&m);
        if(!a || !isint(m,1)) return 0;
    } else a=zero();
    if(!isint(b,1)) {
        b=coefficient(left(b),x,&n);
        if(!b || !isint(n,1)) return 0;
    } else b=zero();
    if(op(a)!=NUM || op(b)!=NUM) return 0;
    if(square) {
        E v=mul(cas_pi(),sub(unary(ABS,b),unary(ABS,a)));
        return pos && negside?v:divide(v,integer(2));
    }
    if(!num(a) || !num(b)) return fail("Diverges");
    if(k==EXP && ((pos && (num(a)>0 || num(b)>0)) ||
                 (negside && (num(a)<0 || num(b)<0)))) return fail("Diverges");
    if(pos && negside) return zero();
    return cas_log_abs(pos?divide(b,a):divide(a,b));
}

/* The quarter-wave substitution u=sin(x)^2 yields a beta integral.
   Use the same periods for log|sin| and log|cos|. */
static E wave(E f,E x,E l,E h) {
    if(!isint(l,0)) return 0;
    E pi=cas_pi();
    int units=h==pi?2:(h==divide(pi,integer(2))?1:(h==mul(integer(2),pi)?4:0));
    if(!units) return 0;
    E d=one();
    if(op(f)==DIV && isint(left(f),1)) { d=integer(-1); f=right(f); }
    bool logarithm=op(f)==LOG;
    if(logarithm || op(f)==SQRT) {
        if(logarithm && !isint(d,1)) return 0;
        f=left(f);
        d=divide(d,integer(2));
    } else if(op(f)==POW && op(right(f))==NUM) {
        d=mul(d,right(f)); f=left(f);
    }
    bool absolute=op(f)==ABS;
    if(absolute) f=left(f);
    if(op(f)!=SIN && op(f)!=COS) return 0;
    E n,c=coefficient(left(f),x,&n);
    if(!c || !isint(n,1) || cas_exact_den(c)!=1 || num(c)<=0) return 0;
    bool signed_wave=!absolute && num(c)*((int64_t)units)>(op(f)==SIN?2:1);
    if(logarithm) {
        if(signed_wave) return fail("Outside real domain");
        return neg(mul(h,unary(LOG,integer(2))));
    }
    if(den(d)==1 || signed_wave) return 0;
    if(num(d)<=-den(d)) return fail("Diverges");
    E s=divide(add(d,one()),integer(2)),t=rat(1,2);
    if(op(s)!=NUM || op(add(s,t))!=NUM) return 0;
    return mul(rat(units,2),beta(s,t,add(s,t)));
}

E cas_bound_moment(E f,E x,E lo,E hi) {
    E value=differences(f,x,lo,hi);
    if(value) return value;
    value=wave(f,x,lo,hi);
    if(value) return value;
    E result=log_moment(f,x,lo,hi);
    if(!result) result=finite_beta(f,x,lo,hi);
    extern E cas_oscillatory(E,E,E,E);
    return result?result:cas_oscillatory(f,x,lo,hi);
}
