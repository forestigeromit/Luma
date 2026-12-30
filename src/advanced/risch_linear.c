/* Sparse triangular fallback for large coefficient systems in the
   algebraic Risch equation. Reduce one row at a time, retaining only
   pivot tails. A nonzero augmented minor of size n+1 is a proof of
   inconsistency over Q. A rank drop or a bad denominator proves nothing.
   For a consistent image, lift small fractions and check every original
   equation over Q before using the candidate. */
#include "integrate.h"

static int inverse(int a,int p) {
    int v=1;
    for(int n=p-2;n;n>>=1,a=a*a%p) if(n&1) v=v*a%p;
    return v;
}
static E fraction(int p,int r,int limit) {
    int u=0,v=1;
    while(r>limit) {
        int q=p/r,t=p%r,w=u-q*v;
        p=r; r=t; u=v; v=w;
    }
    return rat(r,v);
}
static bool verify(const E *a,int rows,int n,const E *y) {
    int saved=mark();
    for(int i=0;i<rows;i++,a+=n+1) {
        tick();
        E v=integer(0);
        for(int j=0;j<n;j++) if(a[j] && !isint(a[j],0) && !isint(y[j],0)) {
            E t=mul(a[j],y[j]);
            if(op(t)!=NUM || op(v=add(v,t))!=NUM) return false;
        }
        if(v!=(a[n]?a[n]:integer(0))) return false;
        rewind_pool(saved);
    }
    return true;
}
enum { FIRST=32749, SECOND=32719 };
static int reduce(const E *a,int rows,int n,E *y,int p,uint16_t *first,int need) {
    /* Row j has an occupancy flag, then n-j off-diagonal entries
       including its right side. Keep the whole triangle in one block. */
    size_t triangle=(size_t)n*(n+3)/2;
    uint16_t *base=scratch_try((triangle+n+1)*sizeof *base);
    if(!base) return 0;
    uint16_t *r=base+triangle;
    int rank=0;
    bool inconsistent=false;
    for(int i=0;i<rows;i++) {
        tick();
        for(int j=0;j<=n;j++) {
            E x=a[i*(n+1)+j];
            if(!x) { r[j]=0; continue; }
            if(op(x)!=NUM) return 0;
            int d=den(x)%p;
            if(!d) return 0;
            int b=(num(x)%p+p)%p;
            r[j]=d==1?b:b*inverse(d,p)%p;
        }
        int j=0;
        for(;j<n;j++) if(r[j]) {
            uint16_t *v=base+j*(2*n+3-j)/2;
            if(!*v++) {
                v[-1]=1;
                int d=inverse(r[j],p);
                for(int k=j+1;k<=n;k++) *v++=r[k]*d%p;
                rank++;
                break;
            }
            for(int k=j+1;k<=n;k++) r[k]=(r[k]+(p-r[j]) * (*v++))%p;
        }
        if(j==n && r[n]) inconsistent=true;
        if(inconsistent && rank==n) return 2;
    }
    if(rank<n) return 0;
    for(int i=n-1;i>=0;i--) {
        const uint16_t *v=base+i*(2*n+3-i)/2+1;
        int t=v[n-i-1];
        for(int j=i+1;j<n;j++) t=(t+(p-r[j]) * (*v++))%p;
        r[i]=t;
    }
    int width=need?need:n;
    if(p==FIRST) {
        memcpy(first,r,n*sizeof *r);
        first[n]=1;
        if(need) return 0;
    }
    /* Reconstruct over the product only after the first exact check
       failed. floor(sqrt(FIRST*SECOND/2))=23146. */
    if(p==SECOND && first[n]) {
        int inv=inverse(FIRST-SECOND,SECOND);
        for(int i=0;i<width;i++) {
            int k=((2*p+r[i]-first[i])%p)*inv%p;
            y[i]=fraction(FIRST*SECOND,first[i]+FIRST*k,23146);
        }
    } else for(int i=0;i<width;i++) y[i]=fraction(p,r[i],127);
    return need || verify(a,rows,n,y)?1:0;
}
static int solve(const E *a,int rows,int n,E *y,int need) {
    if(n<1 || rows<n) return 0;
    int entry=scratch_mark(),saved=mark(),status=0;
    uint16_t *first=scratch_try((n+1)*sizeof *first);
    if(!first) return 0;
    int mem=scratch_mark();
    for(int j=0;j<2;j++) {
        status=reduce(a,rows,n,y,j?SECOND:FIRST,first,need);
        scratch_release(mem);
        if(status!=1) rewind_pool(saved);
        if(status) break;
    }
    scratch_release(entry);
    return status;
}

int curve_linear(const E *a,int rows,int n,E *y) {
    return solve(a,rows,n,y,0);
}
/* An interpolation hint is not a solution or an obstruction. The
   caller must check the complete pulled-back differential over Q.
   Avoid constructing the (possibly very large) quotient coefficients. */
bool curve_hint(const E *a,int rows,int n,E *y,int need) {
    return need>0 && need<=n && solve(a,rows,n,y,need)==1;
}

/* If the rational coefficient array itself is too large, write a
   one-byte image directly. Full column rank of [A|b] still certifies
   inconsistency. A vanished denominator or rank drop is inconclusive.
   This path never constructs a primitive from the image. */
enum { BYTE_PRIME=251 };
bool curve_residue(uint8_t *out,E x) {
    if(!x) { *out=0; return true; }
    if(op(x)!=NUM) return false;
    int d=den(x)%BYTE_PRIME;
    if(!d) return false;
    int v=(num(x)%BYTE_PRIME+BYTE_PRIME)%BYTE_PRIME;
    *out=d==1?v:v*inverse(d,BYTE_PRIME)%BYTE_PRIME;
    return true;
}
bool curve_full(uint8_t *a,int rows,int width) {
    for(int j=0;j<width;j++,a+=width) {
        tick();
        int i=j;
        while(i<rows && !a[(i-j)*width+j]) i++;
        if(i==rows) return false;
        uint8_t *u=a+(i-j)*width;
        if(i!=j) for(int k=j;k<width;k++) {
            uint8_t t=a[k]; a[k]=u[k]; u[k]=t;
        }
        int inv=inverse(a[j],BYTE_PRIME);
        u=a+width;
        for(i=j+1;i<rows;i++,u+=width) if(u[j]) {
            int v=BYTE_PRIME-u[j]*inv%BYTE_PRIME;
            for(int k=j+1;k<width;k++) u[k]=(u[k]+v*a[k])%BYTE_PRIME;
        }
    }
    return true;
}
