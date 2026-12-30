/* One-sided Cartier test after normalized trace to Y^2=P(x).
   Write w=T dx/(Y S). Require P and S of unchanged degree mod p,
   with P square-free unless T is a multiple of P'. Choose an
   ordinary a in F_p away from P S and a lift of Frobenius sigma to a
   finite Galois extension containing all poles and both lifts of a.

   If w is elementary, w=dF+sum c_i dlog f_i as in risch_cartier.c.
   The c_i can be taken in the rational span of residues. Above a
   degree-j factor of S mod p of multiplicity r there are at most r
   distinct lifts of each x-value. Thus sigma acts on the points there
   in cycles of length dividing 2*j*k for some 1<=k<=r. The two points
   at infinity contribute 2. A(z), the product of z^(2jk)-1 for the
   maximal such exponents under divisibility, kills all c_i under
   sigma or its inverse. This avoids computing a huge splitting degree.

   At t=x-a, F has bounded coefficients and f_i scale to integral
   units: clear finite poles by powers of P S and use the power basis
   1,Y. After scaling to have a unit coefficient the norm is nonzero
   mod p by integrality of the reduced curve. Its zeros for f_i lie
   over P S, so its value at a is a unit. As in risch_cartier.c expand
   each unit into factors 1-u_j t^j. For b_m the coefficient of
   t^(m-1) dt in dlog f_i, b_(mp^e)-sigma^e(b_m) tends to zero
   uniformly as v_p(m) grows. Indeed u_j^(p^e)-sigma^e(u_j) lies in
   the maximal ideal, even in a ramified extension, and each further
   p-th power improves the valuation by at least 1/ramification.
   The terms indexed by j with high v_p(j) already have a factor j.
   The exact differential's coefficients tend to zero as well.

   For even e, sigma^e fixes the expansion of w. Apply sigma^-e at
   index mp^e and sum with coefficients of A. The c_i terms cancel
   in the limit, regardless of their denominators. Reducing gives
   C^k A(C)w=0 for large k. The numerator action of C preserves the
   space below, so its dimension suffices for k. A failure of this
   necessary condition certifies non-elementarity. */
#include "tower_mod.h"

static int inv(int a,int p) {
    int b=1;
    for(int n=p-2;n;n>>=1,a=a*a%p) if(n&1) b=b*a%p;
    return b;
}

/* Write out the actual gcd for division. */
static int divisor(uint8_t *a,uint8_t *b,int d,int p) {
    uint8_t *out=a;
    int k=d-1;
    while(k>=0 && !b[k]) k--;
    while(k>0) {
        tick();
        int u=inv(b[k],p);
        for(int i=d;i>=k;i--) if(a[i]) {
            int q=p-a[i]*u%p;
            for(int j=0;j<k;j++) a[i-k+j]=(a[i-k+j]+q*b[j])%p;
        }
        uint8_t *tmp=a; a=b; b=tmp;
        d=k;
        do k--; while(k>=0 && !b[k]);
    }
    if(k==0) return 0;
    if(a!=out) memcpy(out,a,d+1);
    return d;
}

/* If the dense Frobenius map does not fit, evaluate the same map
   by powering modulo S. The two future Euclidean rows are adjacent
   and can hold all 2*n-1 product coefficients until gcd starts. */
static void mod_times(uint8_t *v,const uint8_t *u,uint8_t *tmp,
                      const uint8_t *s,int n,int z,int p) {
    tick();
    memset(tmp,0,2*n);
    for(int i=0;i<n;i++) if(v[i]) for(int j=0;j<n;j++) if(u[j])
        tmp[i+j]=(tmp[i+j]+v[i]*u[j])%p;
    for(int i=2*n-2;i>=n;i--) if(tmp[i]) {
        int q=p-tmp[i]*z%p;
        for(int j=0;j<n;j++) tmp[i-n+j]=(tmp[i-n+j]+q*s[j])%p;
    }
    memcpy(v,tmp,n);
}

/* Distinct-degree factorization with multiplicities. Keep the
   Frobenius map fixed modulo the original S during deflation. */
static bool cycles(const uint8_t *s,int n,int p,uint8_t *period,int min) {
    if(n<1) return false;
    period[1]=1;
    if(n<=1) return true;
    int w=n+1,z=inv(s[n],p);
    uint8_t *u=scratch_try(5*w);
    if(!u) return false;
    if((size_t)n*n>scratch_available()) scratch_reclaim();
    uint8_t *map=(size_t)n*n<=scratch_available()?scratch_try(n*n):NULL;
    uint8_t *v=u+w,*r=v+w,*a=r+w,*b=a+w;
    u[0]=1;
    if(map) for(int j=0;j<n;j++) {
        tick();
        for(int i=0;i<n;i++) map[i*n+j]=u[i];
        for(int k=0;k<p;k++) {
            int f=p-u[n-1]*z%p;
            for(int i=n-1;i>=0;i--) u[i]=((i?u[i-1]:0)+f*s[i])%p;
        }
    }
    int d=n;
    memcpy(r,s,w);
    memset(u,0,w);
    u[1]=1;
    for(int j=1;j<=n && d;j++) {
        tick();
        if(map) for(int i=0;i<n;i++) {
            int t=0;
            for(int k=0;k<n;k++) t+=map[i*n+k]*u[k];
            v[i]=t%p;
        } else {
            memcpy(v,u,n);
            int bit=1;
            while(2*bit<=p) bit*=2;
            for(bit>>=1;bit;bit>>=1) {
                mod_times(v,v,a,s,n,z,p);
                if(bit&p) mod_times(v,u,a,s,n,z,p);
            }
        }
        memcpy(u,v,n);
        v[1]=(v[1]+p-1)%p;
        for(int m=1;d;m++) {
            memcpy(a,r,d+1);
            memcpy(b,v,n);
            int c=inv(r[d],p);
            for(int i=n-1;i>=d;i--) if(b[i]) {
                int q=p-b[i]*c%p;
                for(int k=0;k<d;k++) b[i-d+k]=(b[i-d+k]+q*r[k])%p;
            }
            int g=divisor(a,b,d,p);
            if(!g) break;
            if(g%j || m*j>n) return false;
            if(!(m%min)) period[m/min*j]=1;
            c=inv(a[g],p);
            for(int i=d;i>=g;i--) {
                int q=r[i]*c%p;
                for(int k=0;k<g;k++) r[i-g+k]=(r[i-g+k]+(p-q)*a[k])%p;
                r[i]=q;
            }
            d-=g;
            memmove(r,r+g,d+1);
        }
    }
    for(int i=1;i<=n/2;i++) for(int k=2*i;k<=n;k+=i)
        if(period[k]) period[i]=0;
    return !d;
}

bool cas_trace_cycles(const uint8_t *s,int n,int p,uint8_t *period) {
    int mem=scratch_mark();
    bool ok=cycles(s,n,p,period,1);
    scratch_release(mem);
    return ok;
}
uint8_t *cas_pole_power(const uint8_t *s,int n,int p,int extra) {
    int len=n*(p-1),z=inv(s[n],p);
    uint8_t *weight=scratch_try(len+extra+1);
    if(!weight) return NULL;
    for(int i=len;i>=0;i--) {
        if(!(i&31)) tick();
        int t=(i+n)%p?0:s[(i+n)/p];
        for(int j=1;j<=n && i+j<=len;j++) t-=s[n-j]*weight[i+j];
        weight[i]=(p+t%p)*z%p;
    }
    return weight;
}
static int lcm(int a,int b) {
    int x=a,y=b;
    while(y) { int t=x%y; x=y; y=t; }
    return a/x*b;
}
/* Only repeated roots in characteristic zero can project a pole
   from a ramification denominator. Each consumes at least two
   roots with multiplicity, including those reducing to infinity. */
int cas_multiple_period(const uint8_t *f,int d,int p,int k) {
    int n=d;
    while(n>=0 && !f[n]) n--;
    if(n<0) return 0;
    for(int i=2;i<=(d-n)/2;i++) if((k=lcm(k,i))>256) return 0;
    if(n<=1) return k;
    uint8_t *period=scratch_try(n+1);
    if(!period || !cycles(f,n,p,period,2)) return 0;
    for(int i=2;i<=n;i++) if(period[i] && (k=lcm(k,i))>256) return 0;
    return k;
}
bool cas_trace_obstruction(const uint8_t *num,int width,const uint8_t *s,
                           int n,const uint8_t *base,int d,int p,bool derivative) {
    if(!s[n] || !base[d] || n<1) return false;
    uint8_t *period=scratch_try(n+1);
    if(!period) return false;
    int mem=scratch_mark();
    uint64_t ordinary=(UINT64_C(1)<<p)-1;
    if(derivative) {
        /* A multiple of P'(x) dx/Y = 2 dY has no finite pole over
           P=0 away from S. Repeated factors are therefore harmless.
           Opposite nonzero quadratic characters certify that P is
           not a square over the algebraic closure of the constants. */
        int signs=0;
        for(int x=0;x<p;x++) {
            int v=0;
            for(int i=d;i>=0;i--) v=(v*x+base[i])%p;
            if(!v) ordinary &= ~(UINT64_C(1)<<x);
            else {
                int t=1;
                for(int i=0;i<(p-1)/2;i++) t=t*v%p;
                signs|=t==1?1:2;
            }
        }
        if(signs!=3) return false;
    } else {
        uint8_t a[ROOT_DEG+1],b[ROOT_DEG+1];
        if(d>ROOT_DEG) return false;
        memcpy(a,base,d+1);
        if(!cas_tower_squarefree(a,b,d,p,&ordinary)) return false;
    }
    for(int x=0;x<p;x++) {
        int t=s[n];
        for(int i=n-1;i>=0;i--) t=(t*x+s[i])%p;
        if(!t) ordinary &= ~(UINT64_C(1)<<x);
    }
    if(!ordinary || !cycles(s,n,p,period,1)) return false;
    scratch_release(mem);
    int len=n*(p-1),max=len+d*((p-1)/2);
    uint8_t *weight=cas_pole_power(s,n,p,max-len);
    if(!weight) return false;
    /* S^(p-1)=S(x^p)/S, then multiply by P^((p-1)/2). */
    for(int j=0;j<(p-1)/2;j++) {
        tick();
        for(int i=len+d;i>=0;i--) {
            int t=0;
            for(int k=i>len?i-len:0;k<=d && k<=i;k++) t+=base[k]*weight[i-k];
            weight[i]=t%p;
        }
        len+=d;
    }
    /* Width bounds deg T + 1 and is at least n+floor(d/2). */
    if(width<n+d/2) return false;
    uint8_t *v=scratch_try(3*width);
    if(!v) return false;
    uint8_t *u=v+width,*old=u+width;
    memcpy(v,num,width);
    for(int j=0;j<=n;j++) if(!j || period[j]) {
        if(j) memcpy(old,v,width);
        int count=j?2*j:width;
        for(int k=0;k<count;k++) {
            tick();
            for(int i=0;i<width;i++) {
                int t=0,h=p*(i+1)-1;
                for(int r=h>max?h-max:0;r<width && r<=h;r++)
                    t+=v[r]*weight[h-r];
                u[i]=t%p;
            }
            uint8_t *tmp=v; v=u; u=tmp;
        }
        bool nonzero=false;
        for(int i=0;i<width;i++) {
            if(j) v[i]=(p+v[i]-old[i])%p;
            nonzero |= v[i]!=0;
        }
        if(!nonzero) return false;
    }
    return true;
}
