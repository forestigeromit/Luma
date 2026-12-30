/* Oscillation with displaced centres. Keep the principal-value test
   separate from endpoint evaluation: neither a Cauchy cancellation nor
   a numerically small residue certifies an ordinary integral. */
#include "integrate.h"

static E z(void) { return integer(0); }
static E two(void) { return integer(2); }
static E sq(E a) { return cas_pow_int(a,2); }
static E absval(E a) { return unary(ABS,a); }
static E root(E a) { return unary(SQRT,a); }

static bool unbounded(E a)
{
    return op(a)==INF || (op(a)==NEG && op(left(a))==INF);
}

static E shift(E e,E c)
{
    return unbounded(e)?e:sub(e,c);
}

/* sin(a t+b) or cos(a t+b) on a ray, divided by t. The cosine
   coefficient is exactly the obstruction when the ray touches 0. */
static E edge(E u,E a,E s,E c)
{
    if(unbounded(u)) {
        E v=divide(mul(s,cas_pi()),two());
        return (cas_strict_sign(a)<0)!=(op(u)==NEG)?neg(v):v;
    }
    if(isint(u,0)) return z();
    E w=mul(a,u);
    E v=mul(s,unary(SINT,w));
    if(!isint(c,0)) v=cas_add_mul(v,c,unary(CINT,absval(w)));
    return v;
}

static E shifted(E f,E x,E lo,E hi)
{
    bool both=op(f)==POW && isint(right(f),2);
    if(both) f=left(f);
    if(op(f)!=DIV) return 0;
    E d=right(f),g=left(f);
    bool second=both || (op(d)==POW && isint(right(d),2));
    if(second && !both) d=left(d);
    if(polynomial_order(d,x)!=1) return 0;
    bool square=both || (op(g)==POW && isint(right(g),2));
    bool gap=!square && op(g)==SUB && isint(left(g),1) && op(right(g))==COS;
    if(square && !both) g=left(g);
    if(gap) g=right(g);
    int k=op(g);
    if((k!=SIN && k!=COS) || polynomial_order(left(g),x)!=1) return 0;
    E a=diff(left(g),x),m=diff(d,x);
    if(!cas_strict_sign(a) || !cas_strict_sign(m)) return 0;
    E centre=divide(neg(subst(d,x,z())),m);
    E b=subst(left(g),x,centre);
    if(!isfinite(numeric(b,0,0))) return 0;
    E l=shift(lo,centre),h=shift(hi,centre);
    double L=numeric(l,0,0),H=numeric(h,0,0);
    if(!(L<H)) return 0;
    bool contact=L<=0 && H>=0;
    if(!second && (square || gap)) return fail("Diverges");
    /* Leave the unshifted ordinary rational-frequency moments alone,
       except where one finite endpoint crosses the origin. */
    if(isint(centre,0) && isint(b,0) && op(a)==NUM && op(m)==NUM &&
       !(contact && ((L<0 && !unbounded(l)) || (H>0 && !unbounded(h))))) return 0;
    if(isint(centre,0) && isint(b,0) && k==SIN && (both || !second) &&
       (isint(lo,0) || isint(hi,0) || (unbounded(lo) && unbounded(hi)))) return 0;
    E p=cas_pi_turns(b);
    if(p) b=mul(p,cas_pi());
    E value=unary(k,b);
    if(contact && (!isint(value,gap?1:0) || (second && !(square || gap))))
        return fail("Pole in interval");
    E rate=square?mul(two(),a):a;
    E t=square?mul(two(),b):b;
    E s=unary(COS,t),c=unary(SIN,t);
    if(k==COS && !gap && !square) { E v=neg(c); c=s; s=v; }
    if(second) {
        /* Integrate by parts. The original numerator divided by t
           vanishes at both infinite ends and also at a removable zero. */
        if(!square && !gap) { E v=neg(c); c=s; s=v; }
        if(square && k==COS) { s=neg(s); c=neg(c); }
        s=mul(a,s); c=mul(a,c);
    }
    if(contact) c=z();
    E y=unbounded(l) && unbounded(h)?mul(cas_pi(),cas_strict_sign(a)<0?neg(s):s)
        :sub(edge(h,rate,s,c),edge(l,rate,s,c));
    if(second) {
        E u=op(hi)==INF?l:h;
        if(!unbounded(u) && !isint(u,0)) {
            E v=subst(left(f),x,op(hi)==INF?lo:hi);
            v=divide(both?sq(v):v,u);
            y=op(hi)==INF?add(y,v):sub(y,v);
        }
    }
    return divide(y,second?sq(m):m);
}

/* Evaluate a shifted Fresnel ray directly. Subtracting two full
   integrals can lose all the significant digits of a small tail. */
extern double cas_fresnel_end(double,double,bool,bool);
static E fresnel(E phase,int k,E x,E lo,E hi)
{
    int n=polynomial_order(phase,x);
    if(n!=1 && n!=2) return 0;
    E d=diff(phase,x);
    if(n==1) return cas_strict_sign(d)?fail("Diverges"):0;
    E a=divide(diff(d,x),two());
    int sign=cas_strict_sign(a);
    if(!sign) return 0;
    E c=divide(neg(subst(d,x,z())),mul(two(),a));
    E b=subst(phase,x,c);
    if(!isfinite(numeric(b,0,0))) return 0;
    if(isint(b,0) && isint(c,0) && op(a)==NUM &&
       (isint(lo,0) || isint(hi,0) || (unbounded(lo) && unbounded(hi)))) return 0;
    E t=cas_pi_turns(b);
    E u=unary(k,t?mul(add(t,rat(sign,4)),cas_pi()):cas_add_mul(b,rat(sign,4),cas_pi()));
    E w=root(absval(a)),y=mul(root(cas_pi()),u);
    if(unbounded(lo) && unbounded(hi)) return divide(y,w);
    y=divide(y,two());
    E off=op(hi)==INF?sub(lo,c):sub(c,hi);
    if(!isint(off,0)) {
        double r=numeric(mul(off,w),0,0);
        double shift=numeric(b,0,0),scale=numeric(w,0,0);
        if(!isfinite(r) || !isfinite(shift) || !(scale>0)) return 0;
        double s=1.2533141373155002512,z=fabs(r)/s;
        /* Far from the vertex multiply the tail by exp(i*q(end))
           directly. A huge vertex rotation can erase q(end). */
        double theta=sign*numeric(phase,x,numeric(op(hi)==INF?lo:hi,0,0));
        if(z>=1.5) shift=0;
        if(!isfinite(theta)) return 0;
        double cs=cas_fresnel_end(z,theta,false,true);
        double sn=cas_fresnel_end(z,theta,true,true)*sign;
        double v=s*(k==SIN?cos(shift)*sn+sin(shift)*cs:cos(shift)*cs-sin(shift)*sn);
        return real((r<0?2*numeric(y,0,0)-v:v)/scale);
    }
    return divide(y,w);
}

/* On the line or a ray based at the vertex, split the wave into
   even/odd parts. Odd Gaussian and Cauchy half transforms are real
   erfi and Ei differences respectively. */
static E modulated(E f,E x,E lo,E hi)
{
    int h=op(f);
    if(h!=MUL && h!=DIV) return 0;
    E u=left(f),q=right(f);
    bool gauss=h==MUL;
    if(gauss) {
        if(op(u)==EXP) { E tmp=q; q=u; u=tmp; }
        if(op(q)!=EXP) return 0;
        q=left(q);
    }
    int k=op(u);
    if((k!=SIN && k!=COS) || polynomial_order(left(u),x)!=1) return 0;
    E w=diff(left(u),x);
    int ws=cas_strict_sign(w);
    if(!ws) return 0;
    bool rightward=op(hi)==INF,both=rightward && unbounded(lo);
    int n=polynomial_order(q,x);
    if(n!=2 && !(gauss && n==1)) return 0;
    E d=diff(q,x);
    if(n==1) {
        int ds=cas_strict_sign(d);
        if(!ds) return 0;
        if(both || (rightward?ds>0:ds<0)) return fail("Diverges");
        E at=rightward?lo:hi;
        E p=subst(left(u),x,at);
        /* At the origin the unshifted moment evaluator keeps large
           rational denominators exact even beyond the NUM range. */
        if(isint(at,0) && isint(p,0) && isint(subst(q,x,at),0) &&
           op(w)==NUM && op(d)==NUM) return 0;
        E y=mul(d,unary(k,p));
        E t=mul(w,unary(k==SIN?COS:SIN,p));
        y=mul(unary(EXP,subst(q,x,at)),k==SIN?sub(y,t):add(y,t));
        return divide(rightward?neg(y):y,add(sq(d),sq(w)));
    }
    E a=divide(diff(d,x),two());
    int as=cas_strict_sign(a);
    if(!as) return 0;
    if(gauss && as>0) return fail("Diverges");
    E centre=cas_quadratic_center(q,x,d,a);
    if(!both && !isint(sub(rightward?lo:hi,centre),0)) return 0;
    E b=subst(q,x,centre);
    E t=subst(left(u),x,centre);
    if(!isfinite(numeric(t,0,0)) || !isfinite(numeric(b,0,0))) return 0;
    E c=unary(k,t),s=k==SIN?unary(COS,t):neg(unary(SIN,t));
    bool odd=!both && !isint(s,0);
    E y,r=0;
    if(gauss) {
        a=neg(a);
        E rate=divide(sq(w),cas_scale(4,a));
        y=mul(root(divide(cas_pi(),a)),unary(EXP,sub(b,rate)));
        if(odd) r=mul(y,unary(ERFI_FN,divide(w,mul(two(),root(a)))));
    } else {
        if(as!=cas_strict_sign(b)) return 0;
        if(k==COS && !odd && isint(t,0) && isint(centre,0) && op(w)==NUM && op(a)==NUM && op(b)==NUM) return 0;
        E width=root(divide(b,a)),scale=mul(a,width),v=mul(width,absval(w));
        E e=unary(EXP,neg(v));
        y=divide(mul(cas_pi(),e),scale);
        if(odd) {
            E j=sub(mul(e,unary(EINT,v)),mul(unary(EXP,v),unary(EINT,neg(v))));
            r=divide(ws<0?neg(j):j,scale);
        }
    }
    y=mul(y,c);
    if(odd) y=binary(rightward?ADD:SUB,y,mul(s,r));
    return both?y:divide(y,two());
}

/* Cancellation of the common Ci logarithm is legal only after
   matching the two zero-frequency Taylor coefficients exactly. */
static E frullani(E f,E x,E lo,E hi)
{
    if(op(f)!=DIV || right(f)!=x || op(left(f))!=SUB) return 0;
    bool rightward=op(hi)==INF,both=rightward && unbounded(lo);
    if(!both && !isint(rightward?lo:hi,0)) return 0;
    E a[2]={left(left(f)),right(left(f))},w[2],s[2],c[2];
    for(int i=0;i<2;i++) {
        int k=op(a[i]);
        E p=left(a[i]);
        if((k!=SIN && k!=COS) || polynomial_order(p,x)!=1) return 0;
        w[i]=diff(p,x);
        int sign=cas_strict_sign(w[i]);
        if(!sign) return 0;
        E b=subst(p,x,z());
        if(!isfinite(numeric(b,0,0))) return 0;
        c[i]=unary(k,b);
        s[i]=k==SIN?unary(COS,b):neg(unary(SIN,b));
        if(sign<0) s[i]=neg(s[i]);
    }
    if(c[0]!=c[1]) return 0;
    E y=mul(cas_pi(),sub(s[0],s[1]));
    if(both) return y;
    E t=mul(c[0],cas_log_abs(divide(w[1],w[0])));
    return binary(rightward?ADD:SUB,divide(y,two()),t);
}

static E solve(E f,E x,E lo,E hi)
{
    int k=op(f);
    if(k==NEG) {
        E y=solve(left(f),x,lo,hi);
        return y?neg(y):0;
    }
    if(k==MUL && !depends(left(f),x) && cas_strict_sign(left(f))) {
        E y=solve(right(f),x,lo,hi);
        return y?mul(left(f),y):0;
    }
    if(k==MUL) {
        E a=left(f),b=right(f);
        if(op(b)==DIV) { E t=a; a=b; b=t; }
        if(op(a)==DIV && isint(left(a),1)) f=node(DIV,b,right(a));
    }
    if(k==SIN || k==COS) return fresnel(left(f),k,x,lo,hi);
    if(op(f)==DIV && op(right(f))==SQRT && left(right(f))==x &&
       (op(left(f))==SIN || op(left(f))==COS) &&
       polynomial_order(left(left(f)),x)==1 && op(hi)==INF &&
       numeric(lo,0,0)>=0) {
        E y=fresnel(subst(left(left(f)),x,sq(x)),op(left(f)),x,root(lo),hi);
        return y?mul(two(),y):0;
    }
    E v=frullani(f,x,lo,hi);
    if(!v) v=modulated(f,x,lo,hi);
    return v?v:shifted(f,x,lo,hi);
}

E cas_improper_osc618(E f,E x,E lo,E hi)
{
    if(cas_sum_parameters(f,x) ||
       contains_kind(f,IMAG) || contains_kind(f,INF) || contains_kind(f,REAL)) return 0;
    return solve(f,x,lo,hi);
}

