/* Series over the reals. Factor a term as C q^k times a polynomial,
   wave, factorial quotient and rational denominator.
   No convergence decision is inferred from a finite sample. */
#include "qfield.h"
extern E sum_moment(E,E,E,E,E);
extern E cas_series_zero73(E,E);
extern E cas_poly_zero73(E,E);
extern E cas_series_ratio73(E,E,int);
extern E cas_p_tail73(E,E,E,E,E,E);
extern E cas_wave_bound73(E,E,E,int,E,bool);
static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static E sq(E x) { return power(x,integer(2)); }
static E pi(void) { return cas_pi(); }
static bool whole(E x) { return cas_exact_den(x)==1; }
typedef struct {
    E x,c,q,p,wave,linear,order,top,fact,divisor;
    E lo,amplitude;
    bool geometric,hole,skip_zero;
    int bottom,extra;
} Series;

static bool read_term(Series *s,E f,bool inv)
{
    tick();
    E x=s->x,u=left(f),v=right(f);
    int k=op(f);
    if(!depends(f,x)) {
        s->c=binary(inv?DIV:MUL,s->c,f);
        if(!inv && s->lo && contains_kind(f,VAR)) s->amplitude=mul(s->amplitude,f);
        return true;
    }
    if(k==NEG) { s->c=neg(s->c); return read_term(s,u,inv); }
    if(k==MUL || k==DIV)
        return read_term(s,u,inv) && read_term(s,v,inv!=(k==DIV));
    /* exp(k*h) = exp(h)^k for every integer k. Keep the open-disk
       and endpoint guards of the ordinary geometric kernel. */
    if(k==EXP && s->lo && polynomial_order(u,x)==1 && isint(subst(u,x,z()),0)) {
        E h=diff(u,x);
        if(depends(h,x) || !contains_kind(h,VAR)) return false;
        s->q=mul(s->q,unary(EXP,inv?neg(h):h));
        s->geometric=true;
        return true;
    }
    if(k==POW && !depends(u,x) && polynomial_order(v,x)==1) {
        E d=diff(v,x),h=subst(v,x,z());
        if(!whole(d) || !whole(h)) return false;
        if(num(h)<0 && op(u)!=NUM && !s->lo) return false;
        /* q^(k-1) starts with one at k=1 even for q=0. Isolating
           q^(-1) creates a pole which the input did not have. */
        if(s->lo && !inv && num(d)>0 && num(h)<0 &&
           (int64_t)num(h)+(int64_t)num(d)*num(s->lo)>=0) {
            s->hole=true;
            if(isint(u,0) || (op(u)==REAL && !scalar(u))) return true;
        }
        s->geometric=true;
        s->q=binary(inv?DIV:MUL,s->q,power(u,d));
        s->c=binary(inv?DIV:MUL,s->c,power(u,h));
        return true;
    }
    if(k==FACT) {
        if(inv && u==x) { ++s->bottom; return true; }
        if(inv && u==add(x,one())) { ++s->extra; return true; }
        if(!inv && !s->top) { s->top=u; return true; }
        if(inv && !s->fact) { s->fact=u; return true; }
        return false;
    }
    if(inv && k==POW && op(u)==FACT && left(u)==x && isint(v,2)) {
        s->bottom+=2;
        return true;
    }
    if(s->lo && !s->linear &&
       (k==SQRT || (k==POW && !depends(v,x) && !inv &&
        (!whole(v) || num(v)<0))) && polynomial_order(u,x)==1) {
        s->linear=u;
        s->order=k==SQRT?rat(1,2):v;
        if(!inv) {
            /* k^p at k=0 and 1/k^(-p) have different domains.
               Shift past a genuine zero numerator only after proving
               the exponent positive and the other factors regular. */
            E start=subst(u,x,s->lo);
            if(op(start)==NUM && num(start)<=0) {
                double exponent=numeric(s->order,0,0);
                if(!(exponent<0)) {
                    if(!(exponent>0) || num(start)<0) return false;
                    s->skip_zero=true;
                }
            }
            s->order=neg(s->order);
        }
        return true;
    }
    if(inv) {
        E l=k==POW?u:f;
        if(!s->linear && polynomial_order(l,x)==1 && (k!=POW || !depends(v,x))) {
            s->linear=l; s->order=k==POW?v:one();
        } else {
            if(polynomial_order(f,x)<1) return false;
            s->divisor=s->divisor?mul(s->divisor,f):f;
        }
        return true;
    }
    if(!inv && !s->wave && (k==SIN || k==COS) && polynomial_order(u,x)==1) {
        s->wave=f;
        return true;
    }
    if(!inv && polynomial_order(f,x)>=0) { s->p=mul(s->p,f); return true; }
    return false;
}

/* sec(t) cos(t)=1 gives the Euler numbers. The beta value for
   s=2m+1 is |E_(2m)| pi^s/(2^(s+1) (s-1)!). E_24 exceeds int64. */
static E beta_odd(int s)
{
    if(s<1 || s>23 || !(s%2)) return 0;
    int64_t e[12]={1};
    for(int n=1;n<=s/2;n++) {
        int64_t b=1;
        for(int j=0;j<n;j++) {
            e[n]-=b*e[j];
            b=b*(2*n-2*j)*(2*n-2*j-1)/((2*j+1)*(2*j+2));
        }
    }
    int64_t c=e[s/2];
    E d=mul(integer(1<<(s+1)),unary(FACT,integer(s-1)));
    return divide(mul(integer64(c<0?-c:c),power(pi(),integer(s))),d);
}

/* Integral from 0 to 1 of (1-q*t^2)^(-p), p=1 or 1/2.
   Both branches have value 1 at q=0. */
static E odd_kernel(E q,bool half)
{
    if(isint(q,0)) return one();
    double d=numeric(q,0,0);
    if(d==0) return one();
    E positive=0,negative=0;
    if(!(d<0)) {
        E a=unary(SQRT,q);
        E y=half?unary(ASIN,a):
            divide(unary(LOG,divide(add(one(),a),sub(one(),a))),integer(2));
        positive=divide(y,a);
        if(d>=0) return positive;
    }
    E b=unary(SQRT,neg(q));
    E y=half?unary(LOG,add(b,unary(SQRT,sub(one(),q)))):unary(ATAN,b);
    negative=divide(y,b);
    if(d<0) return negative;
    return piece(node(EQ,q,z()),one(),piece(node(LT,q,z()),negative,positive));
}

static E odd_series(const Series *s,E lo)
{
    E d=diff(s->linear,s->x),p=s->order,q=s->q;
    if(cas_exact_num(d)<=0) return 0;
    if(isint(q,1) && numeric(p,0,0)<=1 && numeric(subst(s->linear,s->x,lo),0,0)>0
       && isint(s->c,1)) return fail("Divergent series");
    E start=divide(mul(integer(2),subst(s->linear,s->x,lo)),d);
    if(!whole(start) || num(start)<1 || !(num(start)%2)) return 0;
    int skip=num(start)/2;
    if(skip>64) return 0;
    E y=0;
    if(isint(q,1)) {
        if(numeric(p,0,0)<=1) return 0;
        E m=power(integer(2),neg(p));
        E r=unary(ZETA_FN,p),c=sub(one(),m);
        if(op(r)==DIV && op(right(r))==NUM && op(c)==NUM) {
            E t=divide(c,right(r));
            y=op(t)==NUM && num(t)==1?divide(left(r),integer(den(t))):mul(t,left(r));
        } else y=mul(c,r);
    } else if(isint(q,-1) && whole(p)) {
        if(num(p)<=0) return fail("Divergent series");
        y=beta_odd(num(p));
    } else if(isint(p,1) && (!skip || (skip==num(lo) && isint(d,2)))) {
        double r=numeric(q,0,0);
        if(r>=1 || r< -1) return fail("Divergent series");
        if(skip==num(lo) && isint(d,2)) {
            if(q==neg(sq(s->c))) y=unary(ATAN,s->c);
            else if(q==sq(s->c)) y=divide(unary(LOG,
                divide(add(one(),s->c),sub(one(),s->c))),integer(2));
            else y=mul(s->c,odd_kernel(q,false));
            for(int j=0;j<skip;j++)
                y=sub(y,divide(mul(s->c,cas_pow_int(q,j)),integer(2*j+1)));
            return y;
        }
        y=odd_kernel(q,false);
    }
    if(!y) return 0;
    for(int j=0;j<skip;j++) {
        E term=divide(integer(isint(q,-1) && j%2?-1:1),power(integer(2*j+1),p));
        y=sub(y,term);
    }
    if(isint(q,-1) && skip%2) y=neg(y);
    E c=divide(mul(s->c,power(q,lo)),power(divide(d,integer(2)),p));
    y=mul(c,y);
    if(isint(q,1) && contains_kind(p,VAR))
        y=piece(node(GT,p,one()),y,node(DIVERGES,0,0));
    return y;
}

/* Central binomial, Catalan and integrated central binomial series.
   At |4q|=1 the base coefficients decay as k^(-1/2) and a further
   linear denominator gives absolute convergence at both ends. */
static E binomial(const Series *s,E lo)
{
    E x=s->x,t=s->top,h=add(x,one()),odd=add(mul(integer(2),x),one());
    if(s->wave) return 0;
    if(t==x && !s->bottom && !s->linear && isint(s->c,1) && isint(s->q,1) &&
       (s->p==x || isint(s->p,1)) && s->extra<=1)
        return fail("Divergent series"); /* k!, k*k!, 1/(k+1), k/(k+1) */
    if(!isint(s->p,1) || num(lo)>1) return 0;
    E r=cas_scale(4,s->q),c=s->c,y;
    int endpoints=0;
    if(!s->linear && s->bottom==1 && !s->extra &&
       op(t)==ADD && left(t)==x && whole(right(t)) && num(right(t))>0) {
        if(fabs(numeric(s->q,0,0))>=1) return fail("Divergent series");
        c=mul(c,unary(FACT,right(t)));
        y=divide(one(),power(sub(one(),s->q),add(right(t),one())));
    } else {
        if(t!=mul(integer(2),x) || s->bottom+s->extra!=2 || s->extra>1) return 0;
        bool catalan=s->extra || s->linear==h;
        if(s->linear && (s->extra || !isint(s->order,1) ||
           (s->linear!=odd && s->linear!=h))) return 0;
        endpoints=catalan || s->linear?2:1;
        double ratio=numeric(r,0,0);
        if(fabs(ratio)>1 || (ratio==1 && !catalan && !s->linear))
            return fail("Divergent series");
        if(s->linear==odd) {
            if(r==sq(c)) return cas_series_ratio73(r,sub(unary(ASIN,c),mul(lo,c)),2);
            y=odd_kernel(r,true);
        } else {
            E gap=unary(SQRT,sub(one(),r));
            y=catalan?divide(integer(2),add(one(),gap)):divide(one(),gap);
        }
    }
    return cas_series_ratio73(endpoints?r:s->q,mul(c,sub(y,lo)),endpoints);
}

/* Integrating the Abel limit of the sawtooth gives C2, S3, C4.
   acos(cos(a)) folds the argument into [0,pi] without introducing
   an artificial restriction on the number of periods. */
static E periodic_sum(int k,E a,E n)
{
    E t=unary(ACOS,unary(COS,a)),p=pi();
    E u=mul(t,sub(mul(integer(2),p),t));
    if(k==COS && isint(n,2)) return sub(zeta_integer(2),divide(u,integer(4)));
    if(k==COS && isint(n,4)) return sub(zeta_integer(4),divide(sq(u),integer(48)));
    if(k==SIN && isint(n,3)) {
        E y=divide(mul(u,sub(p,t)),integer(12));
        return piece(node(LT,unary(SIN,a),z()),neg(y),y);
    }
    return 0;
}

/* Put t=q*exp(i*a). The logarithmic kernel is -log(1-t), with
   argument in [-pi/2,pi/2] for |q|<=1 away from resonance.
   For a degree-d polynomial P, (1-t)^(d+1) sum P(k+l)t^k is a
   polynomial of degree <=d by finite differences. Multiply its
   numerator by (1-conj(t))^(d+1) and project onto the requested wave. */
static E waves(const Series *s,E lo,bool finite)
{
    E x=s->x,q=s->q,h=left(s->wave),a=diff(h,x),b=subst(h,x,z());
    int k=op(s->wave),d=polynomial_order(s->p,x);
    bool log=s->linear;
    if(d<0 || d>8 || (log && (d || s->linear!=x || !isint(lo,1)))) return 0;
    if(isint(unary(SIN,a),0) && isint(unary(k,b),0)) return z();
    if(log && !isint(s->order,1)) {
        if(!isint(b,0) || (!isint(q,1) && !isint(q,-1))) return 0;
        E y=periodic_sum(k,isint(q,1)?a:add(a,pi()),s->order);
        return y?mul(s->c,y):0;
    }
    double r=fabs(numeric(q,0,0));
    if(!finite && (log?r>1:r>=1)) {
        E y=cas_wave_bound73(q,a,b,k,node(DIVERGES,0,0),log);
        y=cas_series_zero73(s->amplitude,y);
        if(op(y)!=DIVERGES) return y;
        return fail(log?"Need |ratio| <= 1":"Need |ratio| < 1");
    }
    E t=mul(q,unary(COS,a)),D=sub(add(one(),sq(q)),mul(integer(2),t));
    if(log) {
        E u=sub(one(),t),m=unary(k,b),n=unary(k==SIN?COS:SIN,b);
        if(isint(u,0)) {
            if(isint(m,0)) return z();
            return isfinite(numeric(m,0,0))?fail("Divergent series"):0;
        }
        E l=neg(divide(unary(LOG,D),integer(2)));
        E v=unary(ATAN,divide(mul(q,unary(SIN,a)),u));
        if(isint(m,0)) v=piece(node(EQ,u,z()),z(),v);
        E y=mul(s->c,binary(k==SIN?ADD:SUB,mul(m,l),mul(n,v)));
        return finite?y:cas_wave_bound73(q,a,b,k,y,true);
    }
    E start=subst(h,x,lo),c[10],v[9],y=z();
    c[0]=one();
    for(int i=1;i<=d+1;i++) c[i]=mul(c[i-1],rat(i-d-2,i));
    for(int i=0;i<=d;i++) {
        v[i]=z();
        for(int j=0;j<=i;j++)
            v[i]=add(v[i],mul(c[j],subst(s->p,x,add(lo,integer(i-j)))));
    }
    for(int i=-d-1;i<=d;i++) {
        E value=z();
        for(int j=0;j<=d;j++) if(j-i>=0 && j-i<=d+1)
            value=add(value,mul(mul(v[j],c[j-i]),power(q,integer(2*j-i))));
        E theta=add(start,cas_scale(i,a));
        y=cas_add_mul(y,value,unary(k,theta));
    }
    y=divide(mul(mul(s->c,power(q,lo)),y),cas_pow_int(D,d+1));
    return finite?y:cas_wave_bound73(q,a,b,k,y,false);
}

/* Entire generating functions for (2k)! and (2k+1)!.
   Use the real continuation on the negative half-axis. */
static E parity_kernel(E q,bool odd) {
    double value=numeric(q,0,0);
    if(value==0) return one();
    E a=0,b=0;
    if(!(value<0)) {
        E t=unary(SQRT,q);
        a=odd?divide(unary(SINH,t),t):unary(COSH,t);
        if(value>0) return a;
    }
    E t=unary(SQRT,neg(q));
    b=odd?divide(unary(SIN,t),t):unary(COS,t);
    return value<0?b:piece(node(LT,q,z()),b,a);
}

/* Tiny q and a long removed prefix make exp(q)-prefix or
   -log(1-q)-prefix numerically unusable. Once the denominator and
   convergence are proved, directly accumulate the rapidly decaying
   tail for numeric arguments. Keep symbolic expressions unchanged. */
static E small_tail(const Series *s,E lo,E den,int d,int first) {
    double q=numeric(s->q,0,0);
    if(!isfinite(q) || !q || fabs(q)>.5 || num(lo)>24 ||
       polynomial_order(s->p,s->x)>8) return 0;
    double scale=pow(q,num(lo)),total=0,err=0;
    if(d) for(int j=2;j<=first;j++) scale/=j;
    for(int j=0;j<(d?40:144);j++) {
        tick();
        double k=num(lo)+j,t=numeric(s->p,s->x,k)*scale;
        if(!d) t/=numeric(den,s->x,k);
        if(!isfinite(t)) return 0;
        double y=t-err,z=total+y;
        err=(z-total)-y; total=z;
        scale*=q;
        for(int l=1;l<=d;l++) scale/=first+j*d+l;
    }
    return isfinite(total)?mul(s->c,real(total)):0;
}

/* Expand P((h-m)/d) in falling factorials of h=d k+m. The j-th
   moment cancels j factors of h!, shifting the lower bound to h>=j.
   Each remaining residue class is an exponential or a parity kernel. */
static E factorial_series(const Series *s,E lo) {
    E x=s->x,p=s->p,q=s->q,arg=s->fact;
    if(s->bottom+s->extra+(arg!=0)!=1 || s->wave || s->divisor || s->linear)
        return 0;
    if(!arg) arg=s->extra?add(x,one()):x;
    if(polynomial_order(arg,x)!=1) return 0;
    E slope=diff(arg,x),offset=subst(arg,x,z());
    if(!whole(offset) || !(isint(slope,1) || isint(slope,2))) return 0;
    int d=num(slope),m=num(offset),degree=polynomial_order(p,x);
    int64_t first=(int64_t)d*num(lo)+m;
    if(first<0 || first>20 || degree<0 || degree>12 || m< -20) return 0;
    E head=num(lo)?z():divide(subst(p,x,z()),unary(FACT,offset));
    if(isint(q,0)) return mul(s->c,head);
    double r0=fabs(numeric(q,0,0)),size=pow(r0,(int)first/d);
    for(int k=2;k<=first;k++) size/=k;
    if(size<1e-6) {
        E y=small_tail(s,lo,0,d,first);
        if(y) return y;
    }
    E v[13],kernel[2]={0},sum=z(),scale=one();
    bool guard=false;
    for(int i=0;i<=degree;i++) v[i]=subst(p,x,rat(i-m,d));
    for(int j=0;j<=degree;j++) {
        if(!isint(v[0],0)) {
            int r=d==1?0:(m-j+32)%2,k=(j+r-m)/d;
            if(d==2 && r) guard=true;
            if(!kernel[r]) kernel[r]=d==1?unary(EXP,q):parity_kernel(q,r);
            E term=kernel[r];
            for(int t=0;t<num(lo)-k;t++)
                term=sub(term,divide(cas_pow_int(q,t),unary(FACT,integer(d*t+r))));
            if(k<0) guard=true;
            term=mul(cas_pow_int(q,k),term);
            sum=cas_add_mul(sum,mul(scale,v[0]),term);
        }
        for(int i=0;i<degree-j;i++) v[i]=sub(v[i+1],v[i]);
        scale=divide(scale,integer(j+1));
    }
    if(guard && isnan(numeric(q,0,0))) sum=piece(node(EQ,q,z()),head,sum);
    return mul(s->c,sum);
}

extern int rational_factor(const E *,int,E *);
/* Partial fractions of P(k)/D(k) with distinct integral shifts k+h.
   For M=lo+h>0, the tail equals q^-h[-log(1-q)-sum_{j<M} q^j/j].
   At q=1 the common logarithm disappears iff the residues sum to
   zero and there is no polynomial part. At q=-1 a proper fraction
   always gives a convergent alternating series. */
static __attribute__((noinline)) E logarithmic(const Series *s,E lo) {
    if(s->linear && !isint(s->order,1)) return 0;
    E den=s->linear?s->linear:one(),x=s->x,q=s->q;
    if(s->divisor) den=mul(den,s->divisor);
    int d=polynomial_order(den,x),e=polynomial_order(s->p,x);
    if(d<1 || d>12 || e<0 || e>ROOT_DEG) return 0;
    QPoly p,v,a,b;
    E *t=cas_dense_poly(den,x,&d);
    if(d<1) return 0;
    v.d=d;
    for(int j=0;j<=d;j++) if(op(v.c[j]=t[j])!=NUM) return 0;
    t=cas_dense_poly(s->p,x,&e);
    p.d=e;
    for(int j=0;j<=e;j++) if(op(p.c[j]=t[j])!=NUM) return 0;
    E head=num(lo)||isint(v.c[0],0)?z():divide(p.c[0],v.c[0]);
    if(!qp_deriv(&a,&v) || !qp_divrem(&p,&v,&b)) return 0;
    int h[12];
    E residue[12],at_one=z(),total=z();
    for(int i=0;i<d;i++) {
        E u[3];
        if(rational_factor(v.c,v.d,u)!=1) return 0;
        E shift=divide(u[0],u[1]);
        if(!whole(shift)) return 0;
        int64_t m=(int64_t)num(lo)+num(shift);
        if(m<=0) return fail("Divide by zero");
        if(m>64 || num(shift)< -64) return 0;
        h[i]=num(shift);
        QPoly factor={.d=1,.c={shift,one()}};
        if(!qp_div(&v,&v,&factor)) return 0;
        E bottom=qp_expr(&a,neg(shift)),top=qp_expr(&p,neg(shift));
        if(op(bottom)!=NUM || !num(bottom) || op(top)!=NUM) return 0;
        if(op(residue[i]=divide(top,bottom))!=NUM ||
           op(total=add(total,residue[i]))!=NUM) return 0;
        for(int j=1;j<m;j++)
            at_one=sub(at_one,divide(residue[i],integer(j)));
    }
    bool proper=qp_zero(&b),absolute=proper && isint(total,0);
    double r=numeric(q,0,0);
    if(r==1 && absolute) return mul(s->c,at_one);
    if(fabs(r)>1 || r==1 || (r==-1 && !proper)) return fail("Divergent series");
    if(r==0) return mul(s->c,head);
    if(fabs(r)<=.5) for(int i=0;i<d;i++)
        if(pow(fabs(r),num(lo)+h[i]-1)<1e-6) {
            E value=small_tail(s,lo,den,0,0);
            if(value) return value;
            break;
        }
    E y=proper?z():sum_moment(qp_expr(&b,x),q,x,lo,node(INF,0,0));
    if(!y) return 0;
    E log=neg(unary(LOG,sub(one(),q)));
    bool guard=false;
    for(int i=0;i<d;i++) if(!isint(residue[i],0)) {
        E w=log;
        for(int j=1;j<num(lo)+h[i];j++)
            w=sub(w,divide(cas_pow_int(q,j),integer(j)));
        if(h[i]>0) guard=true;
        y=cas_add_mul(y,residue[i],mul(power(q,integer(-h[i])),w));
    }
    if(guard && isnan(r)) y=piece(node(EQ,q,z()),head,y);
    if(absolute && isnan(r)) y=piece(node(EQ,q,one()),at_one,y);
    return cas_series_ratio73(q,mul(s->c,y),absolute?2:proper?1:0);
}

/* Fourier coefficients of cosh((pi-t)*sqrt(u)) on [0,2*pi]:
     1/u + 2 sum cos(k*t)/(k^2+u) =
         pi cosh((pi-t)*sqrt(u)) / (sqrt(u) sinh(pi*sqrt(u))).
   The negative u-derivative supplies the squared denominator. For
   negative rational u use the real trigonometric continuation, excluding
   integer poles. No approximate detection of integral roots is used. */
static E quadratic_kernel(const Series *s,E lo) {
    E f=s->divisor,x=s->x,q=s->q;
    if(s->linear || !isint(s->p,1) || (!isint(q,1) && !isint(q,-1))) return 0;
    bool second=op(f)==POW && isint(right(f),2) && polynomial_order(left(f),x)==2;
    if(second) f=left(f);
    int d=polynomial_order(f,x);
    if(d!=2) return 0;
    E *v=cas_dense_poly(f,x,&d);
    if(d!=2 || op(v[2])!=NUM || op(v[1])!=NUM) return 0;
    E h=divide(v[1],mul(integer(2),v[2]));
    if(!whole(h)) return 0;
    int64_t start=(int64_t)num(lo)+num(h);
    if(start<0 || start>24) return 0;
    E angle=z();
    if(s->wave) {
        if(op(s->wave)!=COS) return 0;
        E phase=left(s->wave);
        angle=diff(phase,x);
        if(!same(subst(phase,x,z()),mul(h,angle))) return 0;
    }
    if(isint(q,-1)) angle=add(angle,pi());
    E u=sub(divide(v[0],v[2]),sq(h));
    bool parameter=op(u)==POW && isint(right(u),2);
    if(op(u)!=NUM && !parameter) return 0;
    E base=periodic_sum(COS,angle,integer(second?4:2)),y=base;
    if(!isint(u,0)) {
        bool trig=cas_exact_num(u)<0;
        E r=unary(SQRT,trig?neg(u):u);
        if(trig && whole(r)) return start<=num(r)?fail("Divide by zero"):0;
        int sine=trig?SIN:SINH,cosine=trig?COS:COSH;
        E a=mul(pi(),r),b=mul(sub(pi(),unary(ACOS,unary(COS,angle))),r);
        double theta=numeric(angle,0,0);
        if(!parameter && isfinite(theta) && fabs(scalar(u))<(second?1e-4:1e-7)) {
            /* Subtract the exactly known u=0 Fourier coefficient.
               The correction tail is at most |u|/N^3 or |u|/N^5. */
            double v=scalar(u),delta=0;
            for(int k=96;k>=1;k--) {
                double t=k*k,w=t+v;
                delta-=cos(k*theta)*v/(t*w)*(second?1/t+1/w:1);
            }
            y=add(base,real(delta));
        } else {
            E w,deriv=z();
            if(!trig && !parameter && scalar(u)>10000) {
                E plus=unary(EXP,sub(b,a)),minus=unary(EXP,neg(add(a,b)));
                E t=divide(a,sub(one(),unary(EXP,cas_scale(-2,a))));
                w=mul(t,add(plus,minus));
                if(second) deriv=sub(mul(w,divide(a,unary(TANH,a))),mul(mul(t,b),sub(plus,minus)));
            } else {
                E t=divide(a,unary(sine,a));
                w=mul(t,unary(cosine,b));
                if(second) deriv=a==b?sq(t):binary(trig?ADD:SUB,
                    mul(w,mul(t,unary(cosine,a))),mul(mul(t,b),unary(sine,b)));
            }
            y=second?divide(sub(add(w,deriv),integer(2)),mul(integer(4),sq(u))):
                divide(sub(w,one()),mul(integer(2),u));
        }
        if(parameter && start>0) y=piece(node(EQ,u,z()),base,y);
    }
    if(!start) y=add(y,divide(one(),second?sq(u):u));
    for(int j=1;j<start;j++) {
        E p=add(integer(j*j),u);
        y=sub(y,divide(unary(COS,cas_scale(j,angle)),second?sq(p):p));
    }
    if(isint(q,-1) && num(h)%2) y=neg(y);
    return mul(s->c,divide(y,second?sq(v[2]):v[2]));
}

/* For finite intervals the two rational tails cancel even when |q|>=1.
   At resonance q exp(i a)=1, take a plain polynomial sum instead. */
static E finite_wave(const Series *s,E lo,E hi) {
    E x=s->x,q=s->q,h=left(s->wave),a=diff(h,x);
    E u=mul(q,unary(COS,a)),gap=sub(add(one(),sq(q)),mul(integer(2),u));
    E flat=0;
    if(isint(gap,0) || isnan(numeric(gap,0,0))) {
        flat=sum_moment(s->p,one(),x,lo,hi);
        if(!flat) return 0;
        flat=mul(flat,mul(s->c,mul(power(q,lo),unary(op(s->wave),subst(h,x,lo)))));
        if(isint(gap,0)) return flat;
    }
    E l=waves(s,lo,true),r=waves(s,add(hi,one()),true);
    if(!l || !r) return 0;
    E y=sub(l,r);
    return flat?piece(node(EQ,gap,z()),flat,y):y;
}

E sum_kernels(E f,E x,E lo,E hi)
{
    bool inf=op(hi)==INF;
    if((inf && (!whole(lo) || num(lo)<0)) ||
       (op(f)!=MUL && op(f)!=DIV && op(f)!=SIN && op(f)!=COS &&
        op(f)!=FACT && op(f)!=POW && !(inf && op(f)==SQRT)) ||
       depends(f,node(IMAG,0,0))) return 0;
    if(!inf && (op(f)==SIN || op(f)==COS)) return 0;
    Series s={.x=x,.p=one(),.q=one(),.c=one(),.lo=inf?lo:0,.amplitude=one()};
    if(!read_term(&s,f,false)) return 0;
    if(s.hole && num(lo)>0)
        return sum_kernels(cas_sum_replace(f,x,add(x,lo),false),x,z(),hi);
    if(s.skip_zero) {
        if(s.divisor || s.wave || s.top || s.fact || s.bottom || s.extra ||
           !isint(s.p,1) || num(lo)==INT32_MAX || cas_strict_sign(diff(s.linear,x))<=0)
            return 0;
        lo=add(lo,one());
    }
    /* Numeric finite intervals already have compensated summation.
       Avoid subtracting two huge tails at nearly resonant frequencies. */
    if(!inf && whole(lo) && whole(hi) && (s.wave ||
        (s.geometric && fabs(numeric(s.q,0,0)-1)<0.125))) return 0;
    if(s.top) return inf && !s.fact && !s.divisor?cas_series_zero73(s.amplitude,binomial(&s,lo)):0;
    if(s.fact || s.bottom || s.extra) return inf?factorial_series(&s,lo):0;
    if(inf && s.divisor) {
        E y=quadratic_kernel(&s,lo);
        if(y) return y;
    }
    if(s.wave) return s.divisor?0:inf?cas_series_zero73(s.amplitude,waves(&s,lo,false)):
        s.linear?0:finite_wave(&s,lo,hi);
    E y=0;
    if(s.linear || s.divisor) {
        if(!inf) return 0;
        if(!s.divisor && isint(s.p,1)) {
            y=cas_p_tail73(s.linear,x,lo,s.order,s.q,s.c);
            if(y) return y;
            y=odd_series(&s,lo);
            if(y) y=cas_series_ratio73(s.q,y,1);
        }
        if(!y) y=logarithmic(&s,lo);
    } else {
        if(!s.geometric) return 0;
        if(inf && (contains_kind(s.q,VAR) || fabs(numeric(s.q,0,0))>=1))
            s.amplitude=mul(s.amplitude,cas_poly_zero73(s.p,x));
        if(inf && fabs(numeric(s.q,0,0))>=1 && !isint(s.amplitude,1)) {
            y=cas_series_zero73(s.amplitude,node(DIVERGES,0,0));
            if(op(y)!=DIVERGES) return y;
        }
        y=sum_moment(s.p,s.q,x,lo,hi);
        if(y) y=mul(s.c,y);
        if(inf) y=cas_series_ratio73(s.q,y,0);
    }
    if(!y || !inf) return y;
    return cas_series_zero73(s.amplitude,y);
}
