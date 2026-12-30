/* Ordinary integrals on a ray through a common removable zero.
   A single divergent summand has no integral here. We use the same
   lower cutoff for every frequency, after proving cancellation of the
   entire singular part. */
#include "wave.h"
#define Z integer(0)
#define O integer(1)
static bool zero(E a){ return isint(a,0) || (op(a)==REAL && scalar(a)==0); }
static bool unit(E a){ return isint(a,1) || (op(a)==REAL && scalar(a)==1); }
extern E cas_simplify710(E,bool);

/* Recognize a complete Taylor subtraction by matching its phase,
   even when the phase contains a decimal coefficient. A rounded
   comparison of independent coefficients cannot certify a hole. */
static int taylor(E f,E x) {
    E phase=0;
    int high=0,prev=0;
    while(op(f)==ADD || op(f)==SUB) {
        E t=right(f);
        if(op(t)!=DIV || op(left(t))!=POW) break;
        E p=right(left(t)),u=left(left(t));
        int d=cas_exact_num(p);
        if(cas_exact_den(p)!=1 || d<2 || d>12 || (prev && d!=prev-2) ||
           (phase && phase!=u) || (op(f)==ADD)!=((d&2)!=0) ||
           right(t)!=unary(FACT,p)) return 0;
        if(!high) high=d;
        phase=u; prev=d;
        f=left(f);
    }
    if(!high || prev>3 || op(f)!=SUB || !zero(subst(phase,x,Z))) return 0;
    if(left(f)==unary(high%2?SIN:COS,phase) &&
       right(f)==(high%2?phase:O)) return high+2;
    return 0;
}

/* A proved lower bound. For a difference of waves beyond this bound
   test derivatives of the intact numerator at zero, never a tolerance. */
static int order(E f,E x) {
    int k=op(f);
    E a=left(f),b=right(f);
    if(f==x) return 1;
    if(k==MUL) {
        int r=order(a,x)+order(b,x);
        return r>16?16:r;
    }
    if(k==POW && cas_exact_den(b)==1 && num(b)>0 && num(b)<=16) {
        int r=num(b)*order(a,x);
        return r>16?16:r;
    }
    if(k==NEG) return order(a,x);
    if(k==ADD || k==SUB) {
        int d=taylor(f,x);
        if(d) return d;
    }
    if(k==SIN && zero(subst(a,x,Z))) return 1;
    if(k==SUB) {
        if(unit(b)){ E t=a; a=b; b=t; }
        if((unit(a) || (op(a)==COS && zero(subst(left(a),x,Z)))) &&
            op(b)==COS && zero(subst(left(b),x,Z))) return 2;
        if(op(a)==SIN && left(a)==b && zero(subst(b,x,Z))) return 3;
        if(op(b)==SIN && left(b)==a && zero(subst(a,x,Z))) return 3;
    }
    return 0;
}
static bool removable(E g,E x,int n) {
    if(order(g,x)>=n) return true;
    if(n>10 || contains_kind(g,REAL)) return false;
    for(int i=0;i<n;i++) {
        tick();
        E r=subst(g,x,Z);
        if(!zero(r) && !zero(cas_simplify710(r,true))) return false;
        if(i+1<n) g=diff(g,x);
    }
    return true;
}
static E slope(E u,E x) {
    if(zero(u)) return Z;
    if(polynomial_order(u,x)!=1) return 0;
    E v=subst(u,x,Z);
    if(!zero(v)) return 0;
    return cas_simplify710(subst(u,x,O),true);
}

/* Strip only explicit powers of the integration variable. Combine
   separate sinc factors before testing the common origin. */
static E strip(E f,E x,int mult,int *den,bool build) {
    if(*den<0) return f;
    int k=op(f);
    if(k!=POW && k!=MUL && k!=DIV) return f;
    E a=left(f),b=right(f);
    if(k==POW) {
        if(cas_exact_den(b)!=1 || num(b)<=0 || num(b)>16/mult) return f;
        E v=strip(a,x,mult*num(b),den,build);
        return !build || v==a?f:power(v,b);
    }
    if(k==DIV) {
        if(b==x) *den+=mult;
        else if(op(b)==POW && left(b)==x && cas_exact_den(right(b))==1 &&
                num(right(b))>0 && num(right(b))<=16) *den+=mult*num(right(b));
        else {
            /* An additional variable denominator has its own domain,
               even when another factor also contributes 1/x^n. */
            if(!build && depends(b,x)) *den=-1;
            return f;
        }
        return strip(a,x,mult,den,build);
    }
    E u=strip(a,x,mult,den,build),v=strip(b,x,mult,den,build);
    return !build || (u==a && v==b)?f:mul(u,v);
}
static E mag(E a) { return unary(ABS,a); }
static E split(E a,E b,E yes,E no) { return piece(node(EQ,a,b),yes,no); }
static E gate(E a,E y) { return piece(node(GE,a,Z),y,node(DIVERGES,0,0)); }
static E gap(E f,E x,E *weight) {
    if(op(f)==POW && isint(right(f),2) && op(left(f))==SIN) {
        E b=slope(left(left(f)),x);
        if(!b) return 0;
        *weight=mul(*weight,rat(1,2));
        return cas_scale(2,b);
    }
    if(op(f)!=SUB) return 0;
    E a=left(f),b=right(f);
    if(unit(b)) { *weight=neg(*weight); b=a; a=O; }
    return unit(a) && op(b)==COS?slope(left(b),x):0;
}
/* The centered second difference of |u| or |u|^3 is evaluated
   without subtracting two nearly equal large powers. */
static E dual(E f,E x,int n,bool whole) {
    if((n!=2 && n!=4) || (op(f)!=MUL && !(op(f)==POW && isint(right(f),2)))) return 0;
    E w=whole?O:rat(1,2);
    E a=gap(left(f),x,&w),b=gap(op(f)==MUL?right(f):left(f),x,&w);
    if(!a || !b) return 0;
    a=mag(a); b=mag(b);
    E r=binary(MIN_FN,a,b);
    if(n==4) {
        E m=binary(MAX_FN,a,b);
        r=mul(rat(1,6),mul(cas_pow_int(r,2),sub(cas_scale(3,m),r)));
    }
    return mul(w,mul(cas_pi(),r));
}

/* A common exponential envelope. When the frequency vanishes the
   whole product is zero even on the nominally growing side. */
static E envelope(E f,E x,int n,bool plus,bool whole) {
    if(n!=2 || op(f)!=MUL) return 0;
    E a=left(f),b=right(f),w=O;
    if(op(b)==EXP) { E t=a; a=b; b=t; }
    if(op(a)!=EXP) return 0;
    E s=slope(left(a),x),u=gap(b,x,&w);
    if(!s || !u) return 0;
    if(plus) s=neg(s);
    if(!whole) {
        double d=numeric(s,0,0),v=numeric(u,0,0);
        if(d>0 && isfinite(d) && fabs(v)<.1*d) {
            double r=v/d;
            return mul(w,real(v*atan(r)-.5*d*log1p(r*r)));
        }
    }
    E border=mul(mag(u),mul(cas_pi(),whole?O:rat(1,2)));
    E z=node(DIVERGES,0,0);
    if(!whole && !zero(s)) {
        E r=divide(u,s);
        E t=sub(mul(u,unary(ATAN,r)),mul(mul(rat(1,2),s),unary(LOG,add(O,cas_pow_int(r,2)))));
        z=gate(s,mul(w,t));
    }
    return split(u,Z,Z,split(s,Z,mul(w,border),z));
}
static E xlog(E a,int k) {
    if(zero(a)) return Z;
    E r=mul(cas_pow_int(a,k),cas_log_abs(a));
    return contains_kind(a,VAR)?split(a,Z,Z,r):r;
}
static E decay(E a,E x,bool plus) {
    if(unit(a)) return Z;
    if(op(a)!=EXP) return 0;
    E t=slope(left(a),x);
    return t && plus?neg(t):t;
}
/* Evaluate the complete difference on a positive scale before taking
   any powers. Let d=|b-a|, h=d+m*min(a,b) and t=h*x. The normalized
   integrand is t^(m-n) exp(-m*min(a,b)*t/h) exprel(-d*t/h)^m.
   This representation avoids a high-order finite difference of logs
   both near a=b and when just one exponential tends to a constant. */
extern const double cas_nodes78[],cas_weights78[];
static E close_rates(E a,E b,int m,int n) {
    double u=numeric(a,0,0),v=numeric(b,0,0);
    if(!(u>=0 && v>=0) || !isfinite(u+v)) return 0;
    double delta=numeric(sub(b,a),0,0);
    if(!isfinite(delta)) return 0;
    if(!delta) return Z;
    double d=fabs(delta),decay=m*fmin(u,v),h=d+decay,r=d/h,q=decay/h;
    if(m<=3 && r>=.3 && h<=1000 && h>=.001 && op(a)!=REAL && op(b)!=REAL) return 0;
    double area=0,c=0;
    int l=m-n;
    for(double lo=0,hi=1;lo<1e20 && q*lo<76;lo=hi,hi*=1.5) {
        tick();
        if(!q && lo>40) {
            area+=pow(lo,1-n)/(n-1);
            break;
        }
        double half=(hi-lo)/2,mid=lo+half,sum=0;
        for(int i=0;i<6;i++) for(int j=-1;j<=1;j+=2) {
            double t=mid+j*half*cas_nodes78[i],w=r*t;
            double y=w?-expm1(-w)/w:1.;
            sum+=cas_weights78[i]*pow(t,l)*exp(-q*t)*pow(y,m);
        }
        double part=half*sum-c,next=area+part;
        c=(next-area)-part;
        area=next;
    }
    double y=area*pow(r,m)*pow(h,n-1);
    if(!isfinite(y) || !y) y=exp(log(area)+m*log(d)-(l+1)*log(h));
    if(m%2 && delta<0) y=-y;
    return isfinite(y)?real(y):fail("Not finite");
}
/* (exp(-a*x)-exp(-b*x))^m annihilates the moments below m.
   x^k ln|x| has its continuous value 0 at the origin, k>0. */
static E differences(E f,E x,int n,bool plus,bool whole) {
    if(op(f)!=POW || op(left(f))!=SUB || cas_exact_den(right(f))!=1) return 0;
    int m=num(right(f)),k=n-1;
    if(m<n || m>12) return 0;
    E a=decay(left(left(f)),x,plus),b=decay(right(left(f)),x,plus);
    if(!a || !b) return 0;
    if(!whole) {
        E r=close_rates(a,b,m,n);
        if(r) return r;
    }
    E no=node(DIVERGES,0,0),y=Z;
    if(whole) return split(a,b,Z,no);
    int c=1;
    for(int j=0;j<=m;j++) {
        tick();
        E r=add(cas_scale(m-j,a),cas_scale(j,b));
        if(zero(a) || zero(b)) {
            /* Factor out the only scale before taking logs. */
            int i=zero(a)?j:m-j;
            r=integer(i);
        }
        E h=(j==0 || j==m || zero(a) || zero(b))?xlog(r,k):
            zero(r)?Z:mul(cas_pow_int(r,k),cas_log_abs(r));
        y=add(y,cas_scale(c,h));
        c=-c*(m-j)/(j+1);
    }
    y=divide(n%2?neg(y):y,unary(FACT,integer(k)));
    if(zero(a) || zero(b)) {
        E u=zero(a)?b:a;
        return gate(u,mul(cas_pow_int(u,k),y));
    }
    return split(a,b,Z,gate(a,gate(b,y)));
}

extern E cas_simple_terms710(E);
/* Merge conjugate frequencies before constructing |u| or ln|u|.
   Test equality in the exact coefficient ring. */
static bool normalize(Series *s,E x,int k) {
    int count=0;
    for(int i=0;i<s->n;i++) {
        Mode t=s->t[i];
        if(!zero(t.v) || !(t.u=slope(t.u,x))) return false;
        if(zero(t.u)) {
            int d=polynomial_order(t.a,x);
            if(d<0 || d>=k) return false;
            continue;
        }
        int d=polynomial_order(t.a,x),e=polynomial_order(t.b,x);
        if(d<0 || e<0 || d>k || e>k) return false;
        if(op(t.u)==NEG || (op(t.u)==MUL && cas_exact_num(left(t.u))<0)) {
            t.u=neg(t.u);
            t.b=neg(t.b);
        }
        int j=0;
        for(;j<count;j++) {
            Mode *p=&s->t[j];
            int saved=mark();
            bool same=p->u==t.u || zero(cas_simple_terms710(sub(p->u,t.u)));
            bool flip=!same && zero(cas_simple_terms710(add(p->u,t.u)));
            rewind_pool(saved);
            if(same || flip) {
                p->a=add(p->a,t.a);
                p->b=flip?sub(p->b,t.b):add(p->b,t.b);
                break;
            }
        }
        if(j==count) s->t[count++]=t;
    }
    s->n=count;
    return true;
}

/* If all frequencies are rational multiples of one parameter, factor
   out its magnitude once. The coefficient of ln|scale| is zero. */
static E common(Series *s) {
    E base=0;
    for(int i=0;i<s->n;i++) {
        E u=s->t[i].u;
        if(op(u)==MUL && op(left(u))==NUM) u=right(u);
        if(!base) base=u;
        if(base!=u) return 0;
    }
    if(!base || !contains_kind(base,VAR)) return 0;
    for(int i=0;i<s->n;i++) s->t[i].u=s->t[i].u==base?O:left(s->t[i].u);
    return base;
}
/* k=n-1. For exp(i*b*x)/x^n the surviving part is
   (i*b)^k (i*pi*sign(b)/2 - log|b|)/k!.
   The common constant times (i*b)^k vanishes by the zero of order n.
   Nonoscillating polynomial corrections have degree < k. */
static E sign(E a) {
    return split(a,Z,Z,piece(node(LT,a,Z),integer(-1),O));
}
/* A polynomial wave amplitude changes the exponent of x in
   individual terms. The constant part H_k then differs from one
   term to the next and must be included before summing. */
static E moment(Series *s,E x,E base,int k,E harmonic,bool rightward,bool whole) {
    E regular=Z,logs=Z;
    for(int j=0;j<s->n;j++) {
        tick();
        Mode t=s->t[j];
        if(x) {
            t.a=subst(t.a,x,Z);
            t.b=subst(t.b,x,Z);
        }
        E even=k%2?t.a:t.b;
        E odd=k%2?neg(t.b):t.a;
        E v=t.u;
        if(!zero(even)) {
            E w=mag(v);
            E r=!k?sign(v):k%2?cas_pow_int(w,k):mul(v,cas_pow_int(w,k-1));
            regular=cas_add_mul(regular,even,r);
        }
        if(!whole && !zero(odd)) {
            E t=xlog(v,k);
            if(!zero(harmonic)) t=cas_sub_mul(t,harmonic,cas_pow_int(v,k));
            logs=cas_add_mul(logs,odd,t);
        }
    }
    if(base) {
        E w=mag(base);
        regular=mul(regular,!k?sign(base):k%2?cas_pow_int(w,k):mul(base,cas_pow_int(w,k-1)));
        if(k) logs=mul(logs,cas_pow_int(base,k));
    }
    E y=mul(regular,whole?cas_pi():mul(rat(1,2),cas_pi()));
    y=rightward?add(y,logs):sub(y,logs);
    if(!(k&2)) y=neg(y);
    return divide(y,unary(FACT,integer(k)));
}

static E spectrum(Series *s,E x,int n,bool rightward,bool whole) {
    E base=common(s);
    int d=0;
    for(int j=0;j<s->n;j++) {
        int a=polynomial_order(s->t[j].a,x),b=polynomial_order(s->t[j].b,x);
        /* The cosine / x tail must disappear when a symbolic
           frequency vanishes. A sine / x tail is zero there. */
        if(a==n-1) {
            E u=base?base:s->t[j].u;
            if(contains_kind(u,VAR)) {
                E atzero=subst(s->t[j].a,u,Z);
                int q=polynomial_order(atzero,x);
                if(q<0 || q>=a) return 0;
            } else if(!cas_strict_sign(u)) return 0;
        }
        if(a>d) d=a;
        if(b>d) d=b;
    }
    if(!d) return moment(s,0,base,n-1,Z,rightward,whole);
    E y=Z,h=Z;
    for(int i=1;i<n;i++) h=add(h,rat(1,i));
    for(int i=0;i<=d;i++) {
        int k=n-1-i;
        E v=moment(s,x,base,k,h,rightward,whole);
        y=add(y,divide(v,unary(FACT,integer(i))));
        if(i==d) break;
        h=sub(h,rat(1,k));
        for(int j=0;j<s->n;j++) {
            Mode *t=s->t+j;
            t->a=diff(t->a,x);
            t->b=diff(t->b,x);
        }
    }
    return cas_simplify710(y,true);
}

static E evaluate(E f,E x,E lo,E hi,bool forced) {
    bool plus=op(hi)==INF,minus=op(lo)==NEG && op(left(lo))==INF;
    bool whole=plus && minus;
    if((!plus && !minus) || (!plus && !zero(hi)) || (!minus && !zero(lo))) return 0;
    if(!contains_kind(f,DIV) || cas_degrees() || contains_kind(f,IMAG) ||
       contains_kind(f,INF) || contains_kind(f,PIECE)) return 0;
    bool param=cas_sum_parameters(f,x);
    if(forced && param) return 0;
    int n=0;
    E a=strip(f,x,1,&n,true);
    if(n<2 || n>16) return 0;
    if(contains_kind(a,EXP)) {
        E y=envelope(a,x,n,plus,whole);
        if(!y) y=differences(a,x,n,plus,whole);
        if(!param && op(y)!=REAL && !contains_kind(a,REAL)) {
            if(forced || !y || op(y)==DIVERGES || op(a)!=POW || num(right(a))<3) return 0;
        }
        return y;
    }
    E r=dual(a,x,n,whole);
    if(r) return r;
    if(n==2 && contains_kind(a,REAL)) {
        E w=whole?O:rat(1,2);
        E u=gap(a,x,&w);
        if(u) return mul(w,mul(cas_pi(),mag(u)));
    }
    if(!param && !contains_kind(a,REAL)) return 0;
    Series *s=curve_expand(a);
    if(!s || !s->n || !normalize(s,x,n-1)) return 0;
    int m=mark();
    if(!removable(a,x,n)) return 0;
    rewind_pool(m);
    return spectrum(s,x,n,plus,whole);
}
bool cas_ray_guard726(E f,E x,E l,E h) {
    /* Replay only rays with a power of x in the denominator. For
       example, x^p/(exp(b*x^n)-1) needs its own domain when b=0.
       Test the denominator without allocating a new numerator. */
    if(cas_degrees() || (!contains_kind(l,INF) && !contains_kind(h,INF)) ||
       !contains_kind(f,DIV) || !contains_kind(f,EXP)) return false;
    int n=0;
    strip(f,x,1,&n,false);
    return n>=2 && n<=16;
}
E cas_ray726(E f,E x,E lo,E hi,bool forced) {
    if(op(lo)==INF || (op(hi)==NEG && op(left(hi))==INF)) {
        if(lo==hi) return Z;
        E y=cas_ray726(f,x,hi,lo,forced);
        return y?neg(y):0;
    }
    CasCheckpoint cp=cas_checkpoint();
    E y=evaluate(f,x,lo,hi,forced);
    if(op(y)==DIVERGES) return fail("Diverges");
    scratch_release(cp.mem);
    return retain_expr(cp.pool,y);
}
