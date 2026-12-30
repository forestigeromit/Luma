/* For y=tan(u) or tanh(u), write s=+1 or -1, respectively.
   P_0(y)=y and P_{r+1}=(1+s*y^2)P'_r. The coefficient of
   y^(r+1-2j) has sign s^(r-j), so absolute values share one
   row of nonnegative integers. No differentiation tree is needed. */
#include "integrate.h"

enum { BITS=21, MASK=(1u<<BITS)-1 };

/* The two source multipliers total at most 2*(n+1); n<=512. */
static void update(uint32_t *a,const uint32_t *b,int size,unsigned m,unsigned k) {
    uint32_t carry=0;
    for(int i=0;i<size;i++) {
        unsigned t=m*a[i]+k*b[i]+carry;
        a[i]=t&MASK;
        carry=t>>BITS;
    }
    if(carry) fail("Integer size");
}

/* Point values up to 448 digits can be printed as one decimal
   integer. Convert every 21-bit limb exactly, using base 1000 so the
   carry fits a 32-bit word. Longer answers retain their binary form. */
static E decimal_point(const uint32_t *a,int n) {
    while(n && !a[n-1]) n--;
    if(n<=3 || n>70) return 0;
    int mem=scratch_mark();
    uint16_t *p=scratch_try(150*sizeof *p);
    char *text=scratch_try(450);
    if(!p || !text) {scratch_release(mem);return 0;}
    int used=0;
    while(n) {
        uint32_t t=a[--n];
        for(int j=0;j<used;j++) {
            t+=((uint32_t)p[j])<<BITS;
            p[j]=t%1000; t/=1000;
        }
        while(t) { p[used++]=t%1000; t/=1000; }
    }
    int k=0;
    while(used) {
        int v=p[--used];
        text[k++]='0'+v/100;
        text[k++]='0'+(v/10)%10;
        text[k++]='0'+v%10;
    }
    E y=cas_long_literal712(text,k);
    scratch_release(mem);
    return y;
}
static E integer_value(const uint32_t *a,int size) {
    while(size && !a[size-1]) size--;
    E value=0;
    /* Very long point values would exceed the parser's nesting limit
       in Horner form. Use an explicit power for each nonzero group. */
    bool flat=size>120;
    while(size) {
        int count=(size-1)%3+1;
        int64_t group=0;
        while(count--) group=(group<<BITS)+a[--size];
        if(flat) {
            if(!group) continue;
            E term=integer64(group);
            if(size) term=node(MUL,term,cas_pow_int(integer(2),size*BITS));
            value=value?node(ADD,value,term):term;
            continue;
        }
        if(value) value=node(MUL,value,node(POW,integer(2),integer(63)));
        if(group) value=value?node(ADD,value,integer64(group)):integer64(group);
    }
    return value?value:integer(0);
}

/* Bound sum |coeff(P_r)| <= 2^r*r!. One scratch row in descending
   powers, updated from the right so c[j-1] always holds the old value. */
static E polynomial(E y,int n,bool hyper,E *slope) {
    bool zero=isint(y,0),unit=!hyper && (isint(y,1) || isint(y,-1));
    if(zero && !(n&1)) return integer(0);
    if(n>512 || (n>128 && !zero && !unit)) return 0;
    int bits=1,total=0;
    for(int j=1;j<=n;j++) {
        if(!(j&(j-1))) bits++;
        total+=bits;
    }
    int factor=(unit || zero) && cas_exact_den(*slope)==1?num(*slope):1;
    if(factor>1023 || factor< -1023) factor=1;
    int magnitude=factor<0?-factor:factor;
    for(int j=magnitude-1;j>0;j>>=1) total+=n;
    int size=1+total/BITS,top=(n+1)/2;
    uint32_t *c=scratch_try((top+1)*size*sizeof *c);
    if(!c) return 0;
    c[0]=1;
    for(int r=1;r<=n;r++) {
        tick();
        for(int j=(r+1)/2;j>=0;j--) {
            int m=r-2*j;
            update(c+j*size,c+(j?j-1:0)*size,size,m>0?m:0,j?m+2:0);
        }
    }
    if(zero || unit) {
        if(unit) for(int j=1;j<=top;j++) update(c,c+j*size,size,1,1);
        uint32_t *out=c+(zero?top*size:0);
        bool minus=(zero && hyper && ((n/2)&1)) ||
                   (unit && !(n&1) && isint(y,-1));
        if(factor!=1) {
            for(int j=0;j<n;j++) update(out,out,size,magnitude,0);
            if(factor<0 && (n&1)) minus=!minus;
            *slope=integer(1);
        }
        E v=decimal_point(out,size);
        if(!v) v=integer_value(out,size);
        return minus?neg(v):v;
    }
    /* Keep sums shallow enough to differentiate or read back. */
    E *terms=scratch_try((top+1)*sizeof(E));
    if(!terms) return 0;
    /* Factor out common whole groups. This reduces both the printed
       polynomial and the scratch needed to re-enter it on a small heap. */
    int drop=0;
    while(drop+3<size) {
        int j=0;
        for(;j<=top;j++) {
            const uint32_t *p=c+j*size+drop;
            if(p[0] || p[1] || p[2]) break;
        }
        if(j<=top) break;
        drop+=3;
    }
    for(int j=0;j<=top;j++) {
        E coef=integer_value(c+j*size+drop,size-drop);
        E term=mul(coef,cas_pow_int(y,n+1-2*j));
        terms[j]=hyper && ((n-j)&1)?neg(term):term;
    }
    for(int h=1;h<=top;h*=2)
        for(int j=0;j+h<=top;j+=2*h) terms[j]=add(terms[j],terms[j+h]);
    return drop?mul(cas_pow_int(integer(2),drop*BITS),terms[0]):terms[0];
}

/* The alternating tanh polynomial is an exact symbolic answer but
   not a safe floating evaluator at a nonzero point. For moderate real
   arguments pair the conjugate poles i*pi*(k+1/2). In the far tail
   the exponential series is shorter, with only a few significant terms.
   Neither representation subtracts nearly equal saturated tanh values. */
static double hyperbolic(double x,int n) {
    double z=fabs(x),sum=0,weight=0;
    if(z>=sqrt((double)n)) {
        /* 2*(-2)^n sum_{k>=1} (-1)^k k^n exp(-2*k*z). */
        for(int k=1;k<=128;k++) {
            double v=exp(n*log(2.*k)-2*k*z);
            sum+=k&1?-v:v;
            weight+=v;
            if(2*k*z>n && v<=1e-17*fabs(sum)) break;
        }
        sum*=2;
        if(fabs(sum)<1e-6*weight) return NAN;
    } else {
        /* (-1)^n*n! sum_{k in Z} (z+i*pi*(k+1/2))^(-n-1).
           Keep the nearest pole at unit norm throughout exponentiation. */
        const double pi=3.14159265358979323846;
        double scale=sqrt(z*z+pi*pi*.25);
        for(int k=0;k<1024;k++) {
            double t=(k+.5)*pi,w=scale/(z*z+t*t);
            double a=w*z,b=w*t,r=1,i=0;
            for(int j=n+1;j;j>>=1) {
                if(j&1) {
                    double u=r*a-i*b;
                    i=i*a+r*b;
                    r=u;
                }
                double u=a*a-b*b;
                b*=2*a;
                a=u;
            }
            sum+=r;
            double mag=fabs(r)+fabs(i);
            weight+=mag;
            /* Past t>=z the magnitude decreases at least as fast
               as t^(-(n+1)/2), so k*mag also bounds the omitted tail. */
            if(k && t>=z && k*mag<=1e-17*fabs(sum)) break;
        }
        if(fabs(sum)<1e-6*weight) return NAN;
        sum*=2/scale;
        for(int j=1;j<=n;j++) sum*=j/scale;
    }
    if(!sum || !isfinite(sum)) return NAN;
    if(n&1) sum=-sum;
    else if(x<0) sum=-sum;
    return sum;
}

/* Simplify exact sums of turns before testing cos(u)=0. In particular
   a shifted argument may reach a pole at a parameter-dependent point. */
static E phase(E z) {
    E turns=cas_pi_turns(z),pi=cas_pi();
    if(!turns && contains_kind(z,PI) && polynomial_order(z,pi)==1) {
        int mem=scratch_mark(),d;
        E *p=cas_dense_poly(z,pi,&d);
        extern bool cas_limit_equal710(E,E);
        if(d==1 && op(p[1])==NUM && (isint(p[0],0) ||
           cas_limit_equal710(p[0],integer(0)))) turns=p[1];
        scratch_release(mem);
    }
    return op(turns)==NUM?mul(turns,pi):z;
}

static E tangent(E f,E x,E p,int n) {
    int k=op(f);
    if((k!=TAN && k!=TANH) || n<1 || op(x)!=VAR) return 0;
    E u=left(f);
    if(polynomial_order(u,x)!=1) return 0;
    CasCheckpoint cp=cas_checkpoint();
    E slope=diff(u,x),y=f,v=0;
    if(p) {
        E z=subst(u,x,p);
        if(k==TAN) {
            z=phase(z);
            if(isint(unary(COS,z),0)) fail("Undefined at point");
            E ratio=cas_pi_turns(z);
            if(cas_exact_den(ratio)==4) y=integer((num(ratio)&2)?-1:1);
        } else if(n>=7 && n<=128 && !contains_kind(z,VAR)) {
            double point=numeric(z,0,0);
            if(isfinite(point) && n*fabs(point)>2) {
                double value=hyperbolic(point,n);
                if(!isfinite(value)) return fail("Numeric range");
                v=real(value);
            }
        }
        if(!v && y==f) y=unary(k,z);
    }
    if(!v) v=polynomial(y,n,k==TANH,&slope);
    scratch_release(cp.mem);
    if(v && !isint(v,0) && !isint(slope,1)) {
        E d=cas_pow_int(slope,n);
        E t=mul(d,v);
        v=op(t)==REAL && op(d)!=REAL && op(v)!=REAL?node(MUL,d,v):t;
    }
    return retain_expr(cp.pool,v);
}

E cas_high_tan712(E f,E x,int n) { return tangent(f,x,0,n); }
E cas_at_tan712(E f,E x,E p,int n) {
    E v=tangent(op(f)==NEG?left(f):f,x,p,n);
    return v && op(f)==NEG?neg(v):v;
}
