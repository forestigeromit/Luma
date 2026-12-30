/* A short elementary antiderivative evaluated at close endpoints can
   lose all its digits in the final subtraction.  Re-evaluate small real
   arithmetic expressions in approx() with one extra residual per value.
   This is a bounded fallback, not a second expression representation. */
#include "integrate.h"

typedef struct { double hi,lo; } Pair;
static Pair val(double x) { return (Pair){x,0}; }
static Pair sum(Pair a,Pair b) {
    double h=a.hi+b.hi,t=h-a.hi;
    double e=(a.hi-(h-t))+(b.hi-t)+(a.lo+b.lo);
    double r=h+e;
    return (Pair){r,(h-r)+e};
}
static Pair change(Pair a) { return (Pair){-a.hi,-a.lo}; }
static double head(double v) {
    volatile double t=v*134217729.;
    return t-(t-v);
}
static Pair times(Pair a,Pair b) {
    double x=head(a.hi),y=head(b.hi),l=a.hi-x,r=b.hi-y;
    volatile double p=a.hi*b.hi;
    double e=(((x*y-p)+x*r)+l*y)+l*r+(a.hi*b.lo+a.lo*b.hi);
    return sum(val(p),val(e));
}
static Pair ratio(Pair a,Pair b) {
    Pair q=val(a.hi/b.hi),r=sum(a,change(times(q,b)));
    return sum(q,val(r.hi/b.hi));
}
static Pair series(Pair a,int k) {
    /* Reduce exponentials by powers of two, keeping both parts.
       The parser also canonicalizes exp(1) to the constant e. */
    if(fabs(a.hi)>(k==EXP?700:8)) return val(NAN);
    int n=0;
    while(k==EXP && fabs(a.hi)>1) {
        a.hi*=0.5;
        a.lo*=0.5;
        n++;
    }
    bool odd=k==SIN || k==SINH;
    int step=k==EXP?1:2;
    Pair u=step==1?a:times(a,a);
    if(k==SIN || k==COS) u=change(u);
    Pair t=odd?a:val(1),y=t;
    for(int i=odd+step;i<=72;i+=step) {
        t=ratio(times(t,u),val(step==1?i:i*(i-1)));
        y=sum(y,t);
        if(fabs(t.hi)<1e-34) break;
    }
    while(n--) y=times(y,y);
    return y;
}
static Pair precise(E f,int depth,int *fuel,bool peak) {
    if(!depth || --*fuel<0) return val(NAN);
    tick();
    int k=op(f);
    /* Decimal chunks can carry an exact unit difference far below the
       low word of a compensated sum. Keep the exact subtraction used
       by numeric() inside larger products and quotients as well. */
    if(!peak && k==SUB && (op(left(f))==SQRT || op(right(f))==SQRT ||
        op(left(f))==EXP || op(right(f))==EXP) && contains_kind(f,BIGLIT))
        return val(numeric(f,0,0));
    /* A proved sqrt Taylor residual can be below the second
       word of the sum as well. Keep its leading significant bits. */
    if(!peak && (k==ADD || k==SUB) && contains_kind(f,SQRT)) {
        extern double cas_gap743(E);
        double d=cas_gap743(f);
        if(fabs(d)<1e-18) return val(d);
    }
    if(peak && k==REAL) return val(scalar(f));
    if(peak && k==POW && cas_exact_den(right(f))==1){
        int n=num(right(f));
        if(n>=-512 && n<=512){
            Pair t=precise(left(f),depth-1,fuel,true),r=val(1);
            int i=n<0?-n:n;
            while(i){
                if(i&1) r=times(r,t);
                i/=2;
                if(i) t=times(t,t);
            }
            return n<0?ratio(val(1),r):r;
        }
    }
    if(k==NUM) return ratio(val(num(f)),val(den(f)));
    if(k==EULER) return series(val(1),EXP);
    if(k==WIDE || k==BIGLIT) {
        Pair s=val(0);
        int j=k==BIGLIT?(den(f)+3)/4:1;
        do {
            int64_t n=k==BIGLIT?cas_chunk_value(f,NULL,j-1):num64(f);
            Pair v=sum(val((double)(n/65536)*65536),val(n%65536));
            s=sum(times(s,val(1e16)),v);
        } while(--j);
        return s;
    }
    if(k!=SQRT && k!=COS && k!=SIN && k!=COSH && k!=SINH && k!=EXP &&
       k!=NEG && (k<ADD || k>DIV)) return val(NAN);
    Pair a=precise(left(f),depth-1,fuel,peak);
    if(!isfinite(a.hi)) return a;
    if(k==NEG) return change(a);
    if(k==SQRT) {
        /* Correct sqrt(u) by (u-r*r)/(2*r) before a subtraction.
           The residual needs both parts of u and the exact square. */
        if(a.hi<=0) return val(sqrt(a.hi));
        Pair r=val(sqrt(a.hi));
        return sum(r,ratio(sum(a,change(times(r,r))),val(2*r.hi)));
    }
    if(k>=SIN) return series(a,k);
    Pair b=precise(right(f),depth-1,fuel,peak);
    if(k==MUL) return times(a,b);
    if(k==DIV) return ratio(a,b);
    return sum(a,k==ADD?b:change(b));
}
double cas_peak_sum76(E f,double normal) {
    int fuel=128;
    Pair r=precise(f,28,&fuel,true);
    return isfinite(r.hi)?r.hi:normal;
}
double cas_accurate_sum(E f,double normal) {
    /* An orientation reversal wraps the sum in NEG. A constant
       multiplier can also sit outside the primitive difference. */
    int k=op(f);
    if(k!=SUB && k!=ADD && k!=NEG && k!=MUL && k!=DIV) return normal;
    int fuel=128;
    Pair r=precise(f,28,&fuel,false);
    return isfinite(r.hi)?r.hi:normal;
}

