/* Power and logarithmic moments on a positive ray. After the change
   u=log x (or u=-log x), check both ends in u before forming gamma.
   A vanishing exponential rate changes the convergence threshold. */
#include "integrate.h"

static E zero(void){return integer(0);}
static E one(void){return integer(1);}
static E inf(void){return node(INF,0,0);}
static E guarded(E u,E v){
    if(!contains_kind(u,VAR)) return v;
    if(op(u)==SUB) return piece(node(GT,left(u),right(u)),v,inf());
    return piece(node(GT,u,zero()),v,inf());
}
static E weighted(E w,E v){
    if(!contains_kind(w,VAR)) return mul(w,v);
    return piece(node(EQ,w,zero()),zero(),node(MUL,w,v));
}

/* Separate the exponents of x, log(x), log(log(x)), ... . Refuse
   products of unknown powers of negative numbers on (0,1). */
enum { DEPTH=5 };
typedef struct {
    E x,w,p[DEPTH],rate,n;
    int depth;
    bool down;
} Tail;
static bool factors(Tail *t,E f,bool inv,bool damping){
    tick();
    E a=left(f),b=right(f),d=one(),u=f;
    int k=op(f);
    if(!depends(f,t->x)){
        t->w=binary(inv?DIV:MUL,t->w,f);
        return true;
    }
    if(k==NEG){t->w=neg(t->w);return factors(t,a,inv,damping);}
    if(k==MUL || k==DIV)
        return factors(t,a,inv,damping) && factors(t,b,inv!=(k==DIV),damping);
    if(k==EXP && !damping && !t->rate){
        Tail v={.x=t->x,.w=one(),.p={zero()}};
        if(!factors(&v,a,false,true) || v.depth || !(numeric(v.p[0],0,0)<0)) return false;
        t->rate=inv?v.w:neg(v.w); t->n=neg(v.p[0]);
        return true;
    }
    if(k==POW && !depends(b,t->x)){d=b;u=a;}
    if(k==SQRT){d=rat(1,2);u=a;}
    if(inv) d=neg(d);
    int j=0;
    while(u!=t->x){
        if(damping || ++j==DEPTH) return false;
        if(t->down && op(u)==NEG && op(left(u))==LOG && left(left(u))==t->x){
            u=t->x;
        } else if(t->down && op(u)==LOG && op(left(u))==DIV &&
                  isint(left(left(u)),1) && right(left(u))==t->x){
            u=t->x;
        } else {
            if(op(u)!=LOG) return false;
            if(t->down && left(u)==t->x) {
                if(j>1 || cas_exact_den(d)!=1) return false;
                if(num(d)%2) t->w=neg(t->w);
            }
            u=left(u);
        }
    }
    if(j>t->depth) t->depth=j;
    t->p[j]=t->p[j]?add(t->p[j],d):d;
    return true;
}

/* Integral from zero to infinity of u^(s-1) exp(-r*u). */
static E gamma_ray(E s,E r){
    double a=numeric(s,0,0),b=numeric(r,0,0);
    if(a<=0 || b<=0) return inf();
    if((!isfinite(a) && !contains_kind(s,VAR)) ||
       (!isfinite(b) && !contains_kind(r,VAR))) return 0;
    E v=divide(unary(GAMMA_FN,s),power(r,s));
    return guarded(s,guarded(r,v));
}

/* At a strictly positive cutoff, use the elementary upper gamma
   recurrence for integer shape and Ei for shape zero. */
static E from_positive(E s,E r,E l){
    double b=numeric(r,0,0),a=numeric(s,0,0);
    if(b<0) return inf();
    if(isint(r,0)){
        if(a>=0) return inf();
        E pos=op(s)==SUB?sub(right(s),left(s)):neg(s);
        return guarded(pos,divide(power(l,s),pos));
    }
    if(cas_exact_den(s)!=1 || num(s)>8 || num(s)<-4){
        E value=divide(node(GAMMA_UPPER,s,mul(r,l)),power(r,s));
        if(!contains_kind(r,VAR)) return value;
        if(a>=0) return guarded(r,value);
        E pos=op(s)==SUB?sub(right(s),left(s)):neg(s);
        E edge=guarded(pos,divide(power(l,s),pos));
        E match=op(r)==SUB?node(EQ,left(r),right(r)):node(EQ,r,zero());
        return piece(match,edge,guarded(r,value));
    }
    E h=mul(r,l),e=unary(EXP,neg(h)),v;
    int n=num(s);
    if(n>0){
        v=divide(e,r);
        for(int j=1;j<n;j++)
            v=divide(add(mul(integer(j),v),mul(power(l,integer(j)),e)),r);
    }else{
        v=neg(unary(EINT,neg(h)));
        for(int j=-1;j>=n;j--)
            v=divide(sub(mul(r,v),mul(power(l,integer(j)),e)),integer(j));
    }
    if(n<0 && contains_kind(r,VAR))
        return piece(node(EQ,r,zero()),divide(power(l,s),neg(s)),guarded(r,v));
    return guarded(r,v);
}

E cas_convergence74(E f,E x,E lo,E hi){
    bool ray=op(hi)==INF,down=!ray && isint(lo,0);
    if((!ray && !down) || contains_kind(f,IMAG) || contains_kind(f,INF) ||
       contains_kind(f,PIECE) || contains_kind(f,DIRAC)) return 0;
    bool damp=ray && isint(lo,0) && contains_kind(f,EXP);
    if(!damp && !contains_kind(f,LOG)) return 0;
    Tail v={.x=x,.w=one(),.p={zero()},.down=down};
    if(!factors(&v,f,false,false)) return 0;
    E y;
    if(damp){
        if(!v.rate || v.depth) return 0;
        E s=divide(sub(neg(v.p[0]),one()),v.n);
        y=gamma_ray(s,v.rate);
        if(!y) return 0;
        return weighted(v.w,divide(y,v.n));
    }
    if(v.rate || !v.depth) return 0;
    /* Keep the existing exact elementary and beta formulas when
       the logarithmic powers are already ordinary constants. */
    if(!cas_sum_parameters(f,x) && v.depth==1 && cas_exact_den(v.p[1])==1 &&
       num(v.p[1])>=-1) return 0;
    E t=down?hi:lo;
    if(contains_kind(t,VAR)) return 0;
    for(int i=1;i<=v.depth;i++){
        if(!(numeric(t,0,0)>0)) return 0;
        if(down && i==1 && op(t)==DIV && isint(left(t),1))
            t=unary(LOG,right(t));
        else {
            t=unary(LOG,t);
            if(down && i==1) t=neg(t);
        }
        if(i<v.depth && !isint(v.p[i-1],-1)) return 0;
    }
    E p=v.p[v.depth-1]?v.p[v.depth-1]:zero();
    E r=(down && v.depth==1)?add(p,one()):sub(neg(p),one());
    E s=add(v.p[v.depth],one());
    if(isint(t,0)){
        if(down && v.depth==1 && cas_exact_den(v.p[1])==1 && num(v.p[1])>=0 &&
           contains_kind(p,VAR) && !contains_kind(v.w,VAR)) return 0;
        y=gamma_ray(s,r);
    } else if(numeric(t,0,0)>0) y=from_positive(s,r,t);
    else return 0;
    return y?weighted(v.w,y):0;
}

/* For x>0 the upper incomplete gamma is positive even for s<=0.
   In log t, subtract the maximum of s*log(t)-t and integrate away
   from it on both sides. A tangent to this concave exponent gives
   an exponential bound for the omitted tail. */
static double loss(double a,double s,double u){
    if(fabs(u)<1e-3){
        double v=.5+u*(1./6+u*(1./24+u*(1./120+u*(1./720+u/5040))));
        return u*((a-s)+a*u*v);
    }
    return (u>700?exp(log(a)+u)-a:a*expm1(u))-s*u;
}
double cas_gamma_tail74(double s,double x){
    if(!isfinite(s) || !(x>=0)) return NAN;
    if(x==0) return s>0?tgamma(s):INFINITY;
    if(isinf(x)) return 0;
    double a=fmax(x,s),top=s*log(a)-a;
    if(!isfinite(top) || top>760 || top< -800) return top>0?INFINITY:0;
    const double p[]={.09501250983763744,.2816035507792589,.4580167776572274,
        .6178762444026438,.755404408355003,.8656312023878318,
        .9445750230732326,.9894009349916499};
    const double w[]={.1894506104550685,.1826034150449236,.16915651939500254,
        .14959598881657673,.12462897125553387,.09515851168249278,
        .06225352393864789,.027152459411754095};
    double sum=0,carry=0;
    for(int side=1;side>=-1;side-=2){
        double limit=side<0?log(a)-log(x):INFINITY;
        double step=1/fmax(1,fmax(sqrt(a),a-s));
        double b=0;
        for(int j=0;b<limit;j++){
            if(j>1024 || !(step>0)) return NAN;
            tick();
            double h=.5*fmin(step,limit-b),m=b+h,y=0;
            for(int i=0;i<8;i++) y+=w[i]*(exp(-loss(a,s,side*(m-h*p[i])))+
                                             exp(-loss(a,s,side*(m+h*p[i]))));
            double adj=h*y-carry,newsum=sum+adj;
            carry=(newsum-sum)-adj;
            sum=newsum;
            b+=2*h;
            double v=loss(a,s,side*b);
            if(v>36 && b*exp(-v)/v<1e-16*sum) break;
        }
    }
    return exp(top+log(sum));
}
