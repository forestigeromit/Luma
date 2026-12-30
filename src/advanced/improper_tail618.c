/* One-sided moments at arbitrary rational endpoints. Strip only
   multiplicative factors: neither splitting divergent sums nor using
   parity to cancel a pair of divergent tails is valid here. */
#include "moments.h"
#include <float.h>

static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static E sq(E a) { return cas_pow_int(a,2); }
static E root(E a) { return unary(SQRT,a); }

typedef struct { E q,x; int logs; } Kernel;
static E strip(Kernel *s,E f,bool inverse) {
    tick();
    CasView u=cas_view(f);
    int k=u.kind;
    E a=u.x,b=u.y;
    if(k==NEG) return neg(strip(s,a,inverse));
    if(k==MUL || k==DIV) {
        E t=strip(s,a,inverse);
        return binary(k,t,strip(s,b,inverse!=(k==DIV)));
    }
    if(!inverse && (k==LOG || (k==POW && isint(b,2) && op(a)==LOG)) &&
       left(k==LOG?f:a)==s->x) {
        s->logs+=k==LOG?1:2;
        return one();
    }
    if(k==POW && op(a)==NUM && num(a)>0 && depends(b,s->x)) a=mul(unary(LOG,a),b);
    else if(k!=EXP) return f;
    s->q=inverse?sub(s->q,a):add(s->q,a);
    return one();
}

/* Integrate P exp(q) by eliminating the highest power of P against
   q' at each step. Collect the boundary term via Horner's scheme.
   Only a constant Gaussian moment can remain. */
static E polynomial(E p,E x,E q,E d,int side,int n,bool single) {
    int m=polynomial_order(p,x);
    if(m<0 || m>16) return 0;
    E v=diff(q,x),b=subst(v,x,z()),c=n==2?neg(diff(v,x)):neg(b);
    int sign=cas_strict_sign(c);
    if(!sign || (n==2 && !isint(b,0) && !cas_strict_sign(b))) return 0;
    E *r=cas_dense_poly(p,x,&m);
    if(!m && isint(r[0],0)) return z();
    for(int i=0;i<=m;i++)
        if(!isint(r[i],0) && !cas_strict_sign(r[i])) return 0;
    if((n==2 && sign<0) || (n==1 && sign!=side)) return single?fail("Diverges"):0;
    E y=z();
    for(int j=m;j>=n-1;j--) {
        tick();
        int i=j-n+1;
        E t=divide(r[j],c);
        if(side) y=cas_add_mul(t,y,d);
        if(i) r[i-1]=add(r[i-1],cas_scale(i,t));
        if(n==2) r[i]=cas_add_mul(r[i],b,t);
    }
    if(side && !isint(y,0)) {
        y=mul(y,unary(EXP,subst(q,x,d)));
        if(side<0) y=neg(y);
    }
    if(n==1 || isint(r[0],0)) return y;
    E a=divide(c,integer(2)),h=cas_quadratic_center(q,x,v,neg(a));
    E width=root(a);
    E g=divide(mul(root(cas_pi()),unary(EXP,subst(q,x,h))),width);
    if(side) {
        E t=mul(width,side>0?sub(h,d):sub(d,h));
        /* The evaluator now computes the exact tree 1-erf(t) by
           Laplace's continued fraction. Retain it even for small
           tails unless the separate factors or their sum are unsafe. */
        double u=numeric(t,0,0);
        if(u< -26) return 0;
        E erf=u<0?sub(one(),unary(ERF_FN,neg(t))):add(one(),unary(ERF_FN,t));
        g=mul(divide(g,integer(2)),erf);
        if(u< -3.5 || (m>1 && u< -2.25)) {
            double p=numeric(y,0,0),r0=numeric(r[0],0,0)*numeric(g,0,0);
            if(!isfinite(p+r0) || fabs(r0)<DBL_MIN ||
               fabs(p+r0)<0.125*(fabs(p)+fabs(r0))) return 0;
        }
    }
    return cas_add_mul(y,r[0],g);
}

/* Derivatives of Gamma(s) / (n a^s) under s=(p+1)/n. For positive
   integer and half-integer s the first two logarithmic moments reduce
   to a short recurrence from psi and psi' at 1 and 1/2. */
static E logs(E s,E a,E n,int count) {
    if(count>2 || den(s)>2 || scalar(s)>16) return 0;
    E psi=neg(node(EULERG,0,0)),r=divide(sq(cas_pi()),integer(den(s)==2?2:6));
    if(den(s)==2) psi=sub(psi,cas_scale(2,unary(LOG,integer(2))));
    for(int j=1;j<num(s);j+=den(s)) {
        tick();
        E h=rat(den(s),j);
        psi=add(psi,h);
        if(count==2) r=sub(r,sq(h));
    }
    psi=sub(psi,unary(LOG,a));
    E h=count==1?psi:add(sq(psi),r);
    return mul(unary(GAMMA_FN,s),divide(h,cas_pow_int(n,count)));
}

/* Upper incomplete Gamma(s,t). Recur from Gamma(0,t)=-Ei(-t),
   Gamma(1,t)=exp(-t) and Gamma(1/2,t)=sqrt(pi)*(1-erf(sqrt(t))). */
static E upper(E s,E t) {
    if(den(s)>2 || scalar(s)>16 || scalar(s)<-8) return 0;
    double u=numeric(t,0,0);
    if(!(u>0) || (den(s)==2 && u>12) || (num(s)<0 && u>2)) return 0;
    E h=unary(EXP,neg(t)),v,y;
    if(den(s)==2) {
        v=rat(1,2);
        y=mul(root(cas_pi()),sub(one(),unary(ERF_FN,root(t))));
    } else if(num(s)>0) { v=one(); y=h; }
    else { v=z(); y=neg(unary(EINT,neg(t))); }
    while(v!=s) {
        tick();
        if(scalar(v)<scalar(s)) {
            y=cas_add_mul(mul(v,y),power(t,v),h);
            v=add(v,one());
        } else {
            v=sub(v,one());
            y=divide(cas_sub_mul(y,power(t,v),h),v);
        }
    }
    return y;
}

static E gaussian_term(E f,E x,E d,int side,int depth) {
    if(op(f)==ADD || op(f)==SUB) {
        if(!depth) return 0;
        /* Exclude growing or unresolved summands before any split:
           they may cancel in the original sum. */
        E l=gaussian_term(left(f),x,d,side,depth-1);
        E r=l?gaussian_term(right(f),x,d,side,depth-1):0;
        return r?binary(op(f),l,r):0;
    }
    Kernel k={z(),x,0};
    E p=strip(&k,f,false);
    int n=polynomial_order(k.q,x);
    if(k.logs || n<1 || n>2) return 0;
    return polynomial(p,x,k.q,d,side,n,false);
}

/* Scaled upper incomplete gamma F0 = exp(t) t^(-s) Gamma(s,t).
   With Fj = integral_0^inf exp(-t*y)(1+y)^(s-1)(y/(1+y))^j dy,
   integration by parts yields h_j = j(j-s)/(t+2j+1-s-h_(j+1))
   for h_j=(j-s)Fj/F_(j-1), and F0=1/(t+1-s-h_1).
   Reduce s to at most 1 first. Then 0 <= h_j <= j-s, so propagate
   both bounds backwards until the truncation error is at roundoff.
   No subtraction of nearly equal Ei moments or tiny integrands. */
static E scaled_tail(const Moment *m,E d,E s,E t,E c)
{
    double a=scalar(s),u=numeric(t,0,0);
    if(!(u>=2) || !isfinite(u) || a>32 || a< -64) return 0;
    int n=0;
    while(a>1) { a-=1; n++; }
    for(int depth=8;depth<=256;depth*=2) {
        double l=0,h=depth+1-a;
        for(int j=depth;j>=1;j--) {
            if(!(j&7)) tick();
            double p=j*(j-a),b=u+2*j+1-a;
            l=p/(b-l);
            h=p/(b-h);
        }
        double den=u+1-a-h;
        if(!(den>0) || h-l>4*DBL_EPSILON*den) continue;
        double v=1/den;
        for(int j=0;j<n;j++) v=(1+(a+j)*v)/u;
        /* t=rate*d^n. Combine t^s with rate^(-s) algebraically
           and halve the exponential to avoid premature underflow. */
        double e=exp(.5*numeric(sub(c,t),0,0));
        v*=numeric(m->weight,0,0)/scalar(m->n)*pow(scalar(d),scalar(m->p)+1);
        v=(v*e)*e;
        return isfinite(v) && fabs(v)>=DBL_MIN?real(v):0;
    }
    return 0;
}

/* Positive half-line. The reflected ray and a translated endpoint
   also use this chart, so the Jacobian is always one. */
static E gamma_ray(E f,E x,E d) {
    Kernel k={z(),x,0};
    E p=strip(&k,f,false);
    int n=polynomial_order(k.q,x);
    if(n<1 || n>31 || num(d)<0) return 0;
    E c=subst(k.q,x,z()),q=n==1?mul(diff(k.q,x),x):sub(k.q,c);
    Moment m={.x=x,.weight=one(),.p=z()};
    if(!cas_read_mellin(&m,p,false) || m.rate || m.frequency ||
       !cas_read_mellin(&m,unary(EXP,q),false) || !m.rate || m.thermal ||
       !cas_strict_sign(m.weight) || !cas_strict_sign(m.rate)) return 0;
    E s=divide(add(m.p,one()),m.n);
    if(op(s)!=NUM) return 0;
    if(cas_strict_sign(m.rate)<0 || (!num(d) && num(s)<=0)) return fail("Diverges");
    E v;
    if(!num(d)) v=k.logs?logs(s,m.rate,m.n,k.logs):unary(GAMMA_FN,s);
    else {
        E t=mul(m.rate,power(d,m.n));
        if(!k.logs) {
            v=upper(s,t);
            if(!v) {
                E y=scaled_tail(&m,d,s,t,c);
                if(y) return y;
                /* Underflow is not a convergence test. When all
                   factors are certified, keep the exact upper tail. */
                if(!(numeric(t,0,0)>700) || !isint(c,0)) return 0;
                v=node(GAMMA_UPPER,s,t);
            }
        } else {
            /* Differentiate the upper Gamma recurrence. After subtracting
               Gamma(s,t) log(t), the inhomogeneous term is Gamma(s,t). */
            if(k.logs>1 || den(s)!=1 || num(s)<1 || num(s)>12) return 0;
            E w=unary(EXP,neg(t)),g=w;
            v=neg(unary(EINT,neg(t)));
            for(int j=1;j<num(s);j++) {
                tick();
                v=add(cas_scale(j,v),g);
                g=cas_add_mul(cas_scale(j,g),cas_pow_int(t,j),w);
            }
            v=cas_add_mul(divide(v,m.n),g,unary(LOG,d));
        }
    }
    return v?mul(mul(m.weight,unary(EXP,c)),divide(v,mul(m.n,power(m.rate,s)))):0;
}

static E evaluate(E f,E x,E lo,E hi) {
    bool plus=op(hi)==INF,minus=op(lo)==NEG && op(left(lo))==INF;
    int side=(int)plus-(int)minus;
    E d=!side?z():plus?lo:hi;
    if(op(d)!=NUM) return 0;
    if(op(f)==ADD || op(f)==SUB) return gaussian_term(f,x,d,side,4);
    Kernel k={z(),x,0};
    E p=strip(&k,f,false);
    int n=polynomial_order(k.q,x);
    if(n<1 || n>31) return 0;
    if(!k.logs) {
        if(isint(d,0)) {
            E v=cas_moment(f,x,plus,minus);
            if(v) return v;
        }
        if(n<=2) {
            E y=polynomial(p,x,k.q,d,side,n,true);
            if(y) return y;
        }
    }
    if(!side) return 0;
    if(side<0) { f=subst(f,x,neg(x)); d=neg(d); }
    E v=gamma_ray(f,x,d);
    if(v || isint(d,0)) return v;
    return gamma_ray(subst(f,x,add(x,d)),x,z());
}

E cas_improper_tail618(E f,E x,E lo,E hi) {
    if((!contains_kind(f,EXP) && !contains_kind(f,POW)) ||
       cas_sum_parameters(f,x) || contains_kind(f,REAL) || contains_kind(f,IMAG)) return 0;
    return evaluate(f,x,lo,hi);
}

