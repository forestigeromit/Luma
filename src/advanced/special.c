/* Special functions used as exact results of integrals and transforms.
   No separate interpreter, global tables or persistent scratch storage. */
#include "integrate.h"

static E one(void) { return integer(1); }
static E zero(void) { return integer(0); }
static E pi(void) { return cas_pi(); }
static E sq(E a) { return power(a,integer(2)); }
static E root(E a) { return unary(SQRT,a); }
static const double gamma0=0.57721566490153286061;

/* Continued fraction for exp(z)*E1(z) on the real and imaginary axes:
   E1(z)*exp(z) = 1/(z+1-1/(z+3-4/(z+5-9/...))). */
typedef struct { double r,i; } Cx;
static Cx mulc(Cx a,Cx b) {
    return (Cx){a.r*b.r-a.i*b.i,a.r*b.i+a.i*b.r};
}
static Cx invc(Cx a) {
    double s=a.r*a.r+a.i*a.i;
    return (Cx){a.r/s,-a.i/s};
}
static Cx fraction(Cx z,double order) {
    Cx c={1e60,0},d=invc((Cx){z.r+1-order,z.i}),h=d;
    for(int j=1;j<=160;j++) {
        tick();
        double a=-(double)j*(j-order),b=z.r+2*j+1-order;
        d=invc((Cx){b+a*d.r,z.i+a*d.i});
        c=invc(c);
        c=(Cx){b+a*c.r,z.i+a*c.i};
        Cx delta=mulc(c,d);
        h=mulc(h,delta);
        if(fabs(delta.r-1)+fabs(delta.i)<2e-15) return h;
    }
    return (Cx){NAN,NAN};
}

/* Principal Ei, with an optional cut correction on the negative
   ray. Keep exp(-Re z) inside the evaluation for translated kernels.
   On the left the imaginary part can be many orders smaller than pi.
   Subtract the jump analytically rather than after rounding. */
static Cx scaled_ei(double x,double y,bool tail) {
    const double pi=3.14159265358979323846;
    double r=hypot(x,y);
    if(!(r>0) || !isfinite(r)) return (Cx){NAN,NAN};
    double jump=y>0?pi:y<0?-pi:0;
    if((x<0 && r<=2.5) || (x>=0 && x<=36 && r-x<=5)) {
        Cx z={x,y},v=z;
        Cx h={gamma0+log(r),tail?atan2(-y,-x):atan2(y,x)};
        if(!y) h.i=0;
        for(int n=1;n<=148;n++) {
            if(!(n&7)) tick();
            h.r+=v.r/n; h.i+=v.i/n;
            v=mulc(v,z); v.r/=n+1; v.i/=n+1;
            if(n>r && fabs(v.r)+fabs(v.i)<1e-18*(fabs(h.r)+fabs(h.i))) break;
        }
        double e=exp(-x);
        return (Cx){e*h.r,e*h.i};
    }
    if(x>36 && r-x<=5) {
        /* Stop at the smallest term of the asymptotic expansion.
           The omitted lateral constant is <= pi exp(-36). */
        Cx inv={(x/r)/r,(-y/r)/r},v=inv,h=v;
        for(int j=1;j<=40 && j<r;j++) {
            if(!(j&7)) tick();
            v=mulc(inv,v); v.r*=j;v.i*=j;
            h.r+=v.r;h.i+=v.i;
            if(fabs(v.r)+fabs(v.i)<1e-18*(fabs(h.r)+fabs(h.i))) break;
        }
        return mulc((Cx){cos(y),sin(y)},h);
    }
    /* Ei(z) = sign(Im z) i pi - E1(-z). */
    Cx h=mulc((Cx){-cos(y),-sin(y)},fraction((Cx){-x,-y},0));
    if(!tail && jump) h.i+=jump*exp(-x);
    return h;
}
bool cas_ei623(CasRoot z,CasRoot *v) {
    if(!z.y) {
        *v=(CasRoot){special_value(EINT,z.x),0};
    } else if(z.x < -2) {
        Cx h=scaled_ei(z.x,z.y,true);
        double p=copysign(3.14159265358979323846,z.y);
        *v=(CasRoot){h.r*exp(z.x),p+h.i*exp(z.x)};
    } else {
        Cx h=scaled_ei(z.x,z.y,false);
        double e=exp(z.x*.5);
        *v=(CasRoot){(h.r*e)*e,(h.i*e)*e};
    }
    return isfinite(v->x) && isfinite(v->y);
}
double cas_sinc623(double s,double a,double h,bool cosine) {
    if(!(s>=0) || !isfinite(a) || !isfinite(h)) return NAN;
    if(!a && !cosine) return 0;
    if(!h) return cosine?NAN:atan2(a,s);
    Cx m=scaled_ei(h*s,h*a,h<0);
    return cosine?-m.r:m.i;
}

/* Normalized Fresnel integrals. At the origin, integrate the Taylor
   series. Elsewhere evaluate the remaining tail via Gamma(1/2,-i*u).
   The two parts are also useful separately on a short, distant ray. */
static Cx fresnel_pair(double r,bool tail,double phase) {
    const double halfpi=1.57079632679489661923;
    if(r<1.5) {
        double t=r,u=halfpi*r*r;
        Cx s={0,0};
        for(int j=0;j<52;j++) {
            if(!(j&15)) tick();
            double v=(j&2?-t:t)/(2*j+1);
            if(j&1) s.i+=v;
            else s.r+=v;
            t*=u/(j+1);
            if(fabs(t)<1e-18) break;
        }
        return tail?(Cx){.5-s.r,.5-s.i}:s;
    }
    if(r>1e16 && !tail) return (Cx){.5,.5};
    if(r>1e70) return (Cx){NAN,NAN};
    double p=r*r;
    if(isnan(phase)) {
        /* Split the product so that even a large integer square keeps
           its two low phase bits. Only reduce exact multiples of four. */
        double c=134217729.*r,h=c-(c-r),l=r-h;
        double err=((h*h-p)+2*h*l)+l*l;
        phase=halfpi*(fmod(p,4.)+fmod(err,4.));
    }
    Cx q=fraction((Cx){0,-halfpi*p},.5);
    Cx t=mulc((Cx){r*.5*cos(phase),r*.5*sin(phase)},q);
    return tail?t:(Cx){.5-t.r,.5-t.i};
}

/* For q(x)=a*(x-h)^2+v, use the original polynomial's phase at the
   endpoints. This avoids a round trip through sqrt(2*a/pi) when the
   input represents many millions of periods. */
double cas_fresnel_end(double radius,double phase,bool sine,bool tail) {
    Cx f=fresnel_pair(fabs(radius),tail,phase);
    double v=sine?f.i:f.r;
    return radius<0?-v:v;
}

/* Monomial phases. For large t evaluate the incomplete gamma
   remainder, using the original phase rather than pow(t,1/n)^n. */
double cas_monomial620(double a,double t,int n,bool sine) {
    if(t==0) return 0;
    double r=fabs(t),v=fabs(a)*pow(r,n),s=1./n;
    if(!isfinite(v) || v<8 || v>1e14) return NAN;
    Cx e={cos(v),sin(v)},u=mulc(e,fraction((Cx){0,-v},s));
    double phi=1.57079632679489661923*s;
    double y=(tgamma(s)*pow(fabs(a),-s)*(sine?sin(phi):cos(phi))-r*(sine?u.i:u.r))*s;
    if(sine && ((a<0)!=(t<0 && (n&1)))) y=-y;
    return t<0?-y:y;
}

double special_value(int k,double x) {
    if(k==EULERG) return gamma0;
    if(k==ERF_FN) return erf(x);
    if(k==GAMMA_FN) return tgamma(x);
    if(k==ZETA_FN) return zeta_value(x);
    if(k==FRESNEL_C || k==FRESNEL_S)
        return cas_fresnel_end(x,NAN,k==FRESNEL_S,false);
    if(!isfinite(x)) return NAN;
    double r=fabs(x);
    if((k==EINT || k==CINT) && r==0) return -INFINITY;
    if(k==ERFI_FN) {
        if(r>27) return copysign(INFINITY,x);
        double term=x,sum=x;
        for(int j=1;j<1200;j++) {
            if(!(j&31)) tick();
            term*=x*x/j;
            double add=term/(2*j+1);
            sum+=add;
            if(fabs(add)<=fabs(sum)*1e-16) break;
        }
        return 1.12837916709551257*sum;
    }
    if(k==EINT && x< -2) return x< -745?0:-exp(x)*fraction((Cx){-x,0},0).r;
    if(k==EINT && x>717) return INFINITY;
    if((k==SINT || k==CINT) && r>3) {
        if(r>1e150) return k==SINT?copysign(1.57079632679489661923,x):0;
        Cx h=mulc((Cx){cos(r),sin(r)},fraction((Cx){0,-r},0));
        return k==SINT?copysign(1.57079632679489661923-h.i,x):-h.r;
    }
    if(k==EINT && x>650) {
        double sum=1,t=1;
        for(int j=1;j<=10;j++) { t*=j/x; sum+=t; }
        return exp(x-log(x))*sum;
    }
    double sum=k==SINT?0:gamma0+log(r),term=1;
    for(int j=1;j<=1200;j++) {
        if(!(j&31)) tick();
        term*=x/j;
        if(k!=EINT && (j%2)!=(k==SINT)) continue;
        double part=term/j;
        sum+=k!=EINT && (j&2)?-part:part;
        if(fabs(part)<=fabs(sum)*1e-16) break;
    }
    return sum;
}

/* Reduce positive integer and half-integer Gamma using its recurrence. */
E special_apply(int k,E x) {
    if(k==ZETA_FN) {
        if(cas_exact_den(x)==1) return zeta_integer(num(x));
        double d=numeric(x,0,0);
        if(d<=0 || d==1) return fail(d==1?"Zeta pole":"Need zeta s>0");
        if(op(x)!=REAL) return node(k,x,0);
    }
    if(op(x)==REAL) return real(special_value(k,scalar(x)));
    if(k==GAMMA_FN && op(x)==NUM) {
        if(den(x)==1) {
            if(num(x)<=0) return fail("Gamma pole");
            return unary(FACT,integer(num(x)-1));
        }
        if(den(x)==2 && num(x)>=-17 && num(x)<=19) {
            E m=one();
            for(int i=1;i<num(x);i+=2) m=mul(m,rat(i,2));
            for(int i=-1;i>=num(x);i-=2) m=divide(m,rat(i,2));
            return mul(m,root(pi()));
        }
    }
    if(isint(x,0)) {
        if(k==EINT || k==CINT) return fail("Logarithmic pole");
        return zero();
    }
    if(op(x)==NEG && (k==SINT || k==ERF_FN || k==ERFI_FN || k==FRESNEL_C || k==FRESNEL_S))
        return neg(special_apply(k,left(x)));
    return node(k,x,0);
}
E special_derivative(int k,E v,E d) {
    if(k==FRESNEL_C || k==FRESNEL_S)
        return mul(unary(k==FRESNEL_C?COS:SIN,mul(divide(pi(),integer(2)),sq(v))),d);
    if(k==SINT || k==CINT || k==EINT) {
        int f=k==SINT?SIN:k==CINT?COS:EXP;
        return mul(divide(unary(f,v),v),d);
    }
    if(k==ERF_FN || k==ERFI_FN) {
        E h=sq(v);
        if(k==ERF_FN) h=neg(h);
        return mul(mul(divide(integer(2),root(pi())),unary(EXP,h)),d);
    }
    return fail("No derivative rule");
}
static E linear_multiple(E f,E x) {
    if(f==x) return one();
    if(op(f)==NEG) {
        E m=linear_multiple(left(f),x);
        return m?neg(m):0;
    }
    if(op(f)==MUL) {
        if(left(f)==x && !depends(right(f),x)) return right(f);
        if(right(f)==x && !depends(left(f),x)) return left(f);
    }
    if(op(f)==DIV && left(f)==x && !depends(right(f),x)) return divide(one(),right(f));
    return 0;
}

/* Recognize sin(a*x)/(b*x) without evaluating at its removable hole. */
static E sinc_rate(E f,E x,E *scale) {
    if(op(f)!=DIV) return 0;
    E top=left(f),weight=one();
    if(op(top)==NEG) { weight=integer(-1); top=left(top); }
    if(op(top)==MUL && !depends(left(top),x)) {
        weight=mul(weight,left(top)); top=right(top);
    }
    if(op(top)!=SIN) return 0;
    E a=linear_multiple(left(top),x), b=linear_multiple(right(f),x);
    if(!a || !b) return 0;
    *scale=divide(b,weight);
    return a;
}
E sinc_integral(E f,E x,E w,bool laplace) {
    bool square=op(f)==POW && isint(right(f),2);
    E b,a=sinc_rate(square?left(f):f,x,&b);
    /* Non-real rates have exponentially growing sine tails. They do
       not define a rectangular real-frequency spectrum. */
    if(!a || (!laplace && contains_kind(a,IMAG))) return 0;
    if(laplace) return square?0:divide(unary(ATAN,divide(a,w)),b);
    E aw=unary(ABS,w),aa=unary(ABS,a);
    if(square) {
        E width=mul(integer(2),aa);
        E z=divide(mul(pi(),sub(width,aw)),mul(integer(2),sq(b)));
        return piece(node(LT,aw,width),z,zero());
    }
    E sign=piece(node(LT,a,zero()),integer(-1),one());
    E full=divide(mul(sign,pi()),b);
    E edge=piece(node(EQ,aw,aa),divide(full,integer(2)),zero());
    E result=piece(node(LT,aw,aa),full,edge);
    return piece(node(EQ,a,zero()),zero(),result);
}
E special_definite(E f,E x,E lo,E hi) {
    bool plus=op(hi)==INF,minus=op(lo)==NEG && op(left(lo))==INF;
    if(!(plus && (minus || isint(lo,0))) && !(minus && isint(hi,0))) return 0;
    if(op(f)==NEG) {
        E v=special_definite(left(f),x,lo,hi);
        return v?neg(v):0;
    }
    if(op(f)==MUL && !depends(left(f),x)) {
        E v=special_definite(right(f),x,lo,hi);
        return v?mul(left(f),v):0;
    }
    E value=sinc_integral(f,x,zero(),false);
    if(!value) {
        int base=mark();
        value=cas_moment(f,x,plus,minus);
        if(!value) rewind_pool(base);
        return value;
    }
    return plus && minus?value:divide(value,integer(2));
}

/* Only used after the elementary primitive search has failed. */
E special_primitive(E f,E x) {
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==NEG) {
        E v=special_primitive(a,x);
        return v?neg(v):0;
    }
    if(k==MUL && (!depends(a,x) || !depends(b,x))) {
        if(depends(a,x)) { E tmp=a; a=b; b=tmp; }
        E v=special_primitive(b,x);
        return v?mul(a,v):0;
    }
    if(k==DIV && op(b)==LOG && left(b)==x && !depends(a,x))
        return mul(a,unary(EINT,unary(LOG,x)));
    if(k==DIV && (op(a)==EXP || op(a)==SIN || op(a)==COS)) {
        E rate=linear_multiple(left(a),x),scale=linear_multiple(b,x);
        if(rate && scale) return divide(unary(op(a)==EXP?EINT:op(a)==SIN?SINT:CINT,left(a)),scale);
    }
    if(k==EXP) {
        E h=a,scale=one();
        if(op(h)==NEG) { h=left(h); scale=integer(-1); }
        if(op(h)==MUL && !depends(left(h),x)) { scale=mul(scale,left(h)); h=right(h); }
        if(op(h)==POW && isint(right(h),2)) {
            E arg=left(h),slope=diff(arg,x);
            double c=numeric(scale,0,0);
            if(!isfinite(c) || !c || isint(slope,0) || depends(slope,x)) return 0;
            E width=root(unary(ABS,scale));
            E v=unary(c<0?ERF_FN:ERFI_FN,mul(width,arg));
            return divide(mul(root(pi()),v),mul(integer(2),mul(slope,width)));
        }
    }
    return 0;
}
