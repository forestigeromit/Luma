/* Exact fallback for Risch differential equations over Q. Only the input
   matrix and the final reduced fractions are CAS nodes. In particular a
   large intermediate minor must never become a floating-point pivot. */
#include "integrate.h"

/* Integers are a sign/length word followed by little-endian base-65536
   digits. Store only the actual digits of completed rows. The incoming
   row and the four arithmetic temporaries are reused throughout. */
typedef uint16_t W;
enum { SIGN=0x8000, SMALL=24, LIMBS=72, COLS=34, BYTES=28*1024 };
typedef struct {
    const W *basis[COLS];
    uint8_t pivot[COLS];
    int width;
    W *p,*q,*t,*u;
    W data[];
} Work;
static W *cell(Work *w,int i) {
    return w->data+i*(w->width+1);
}
static int len(const W *a) { return a[0] & (SIGN-1); }
static void trim(W *a,int n,W sign) {
    while(n && !a[n]) n--;
    a[0]=n ? (sign & SIGN) | n : 0;
}
static void small(W *a,int v) {
    uint32_t d=v<0 ? 0u-(uint32_t)v : (uint32_t)v;
    a[1]=d; a[2]=d>>16;
    trim(a,2,v<0 ? SIGN:0);
}
static int compare(const W *a,const W *b) {
    int n=len(a);
    if(n!=len(b)) return n-len(b);
    while(n && a[n]==b[n]) n--;
    return n ? (int)a[n]-(int)b[n] : 0;
}
static void product(W *out,const W *a,const W *b) {
    int m=len(a),n=len(b);
    if(!m || !n) { out[0]=0; return; }
    memset(out+1,0,(m+n)*sizeof(W));
    for(int i=1;i<=m;i++) {
        uint32_t carry=0;
        for(int j=1;j<=n;j++) {
            uint32_t t=(uint32_t)a[i]*b[j]+out[i+j-1]+carry;
            out[i+j-1]=t; carry=t>>16;
        }
        out[i+n]=carry;
    }
    trim(out,m+n,a[0]^b[0]);
}
/* a <- a-b. The extra digit in a covers a sum of up to COLS products. */
static void subtract(W *a,const W *b) {
    const W *x=a,*y=b;
    bool add=((a[0]^b[0]) & SIGN)!=0;
    W sign=a[0];
    if(compare(a,b)<0) {
        x=b; y=a;
        if(!add) sign^=SIGN;
    }
    int n=len(x),m=len(y);
    uint32_t carry=0;
    for(int i=1;i<=n;i++) {
        uint32_t v=(i<=m ? y[i]:0)+carry;
        carry=add ? ((uint32_t)x[i]+v)>>16 : x[i]<v;
        a[i]=add ? x[i]+v : x[i]-v;
    }
    if(carry) a[++n]=carry;
    trim(a,n,sign);
}
/* Long division on magnitudes. Each step subtracts a positive lower
   bound on a quotient digit, using the top divisor word plus one as
   an upper bound on its normalized value. Retain the remainder in a.
   A null quotient requests only the remainder (Euclidean algorithm). */
static bool divide_words(W *q,int capacity,W *a,const W *b) {
    int n=len(a),m=len(b),width=n-m+1;
    if(!m) return false;
    W sign=a[0]^b[0];
    if(q) {
        if(width<1) width=0;
        if(width>capacity) width=capacity;
        memset(q,0,(width+1)*sizeof(W));
    }
    uint32_t upper=(uint32_t)b[m]+(m>1);
    unsigned steps=0;
    while(n>=m) {
        if(!(++steps & 15)) tick();
        int k=n-m;
        uint32_t head=a[n],digit;
        if(head>=upper) digit=head/upper;
        else if(k) {
            k--;
            digit=((head<<16)|a[n-1])/upper;
        } else {
            if(compare(a,b)<0) break;
            digit=1;
        }
        uint32_t carry=0;
        for(int i=1;i<=m;i++) {
            uint32_t t=digit*b[i]+carry;
            carry=(t>>16)+(a[i+k]<(W)t);
            a[i+k]-=(W)t;
        }
        if(k+m<n) a[n]-=carry;
        while(n && !a[n]) n--;
        a[0]=n;
        if(q) while(digit) {
            if(++k>width) return false;
            digit+=q[k]; q[k]=digit; digit>>=16;
        }
    }
    if(q) trim(q,width,sign);
    return !n;
}
static void copy(W *out,const W *in) {
    memcpy(out,in,(len(in)+1)*sizeof(W));
}

/* Multiply each equation by the LCM of its denominators. */
static bool load(Work *w,const E *a,int n) {
    W *d=w->t;
    small(d,1);
    for(int i=0;i<=n;i++) if(a[i]) {
        uint32_t q=den(a[i]);
        if(q==1) continue;
        uint32_t r=0,g=q;
        for(int k=len(d);k;k--) r=(((uint64_t)r<<16)|d[k])%q;
        if(!r) continue;
        while(r) { uint32_t rem=g%r; g=r; r=rem; }
        small(w->u,q/g);
        product(w->p,d,w->u);
        if(len(w->p)>w->width) return false;
        copy(d,w->p);
    }
    for(int i=0;i<=n;i++) {
        W *v=cell(w,i);
        if(!a[i] || !num(a[i])) { v[0]=0; continue; }
        if(len(d)==1 && d[1]==1) { small(v,num(a[i])); continue; }
        copy(w->p,d);
        small(w->u,den(a[i]));
        if(!divide_words(w->q,w->width,w->p,w->u)) return false;
        small(w->u,num(a[i]));
        product(w->p,w->q,w->u);
        if(len(w->p)>w->width) return false;
        copy(v,w->p);
    }
    return true;
}

/* Each completed row represents minors after eliminating all earlier
   pivots. Even a row with zero in the pivot column must be rescaled.
   An exact division failure is inconclusive, never a contradiction. */
static bool eliminate(Work *w,int r,int n,const W *prev) {
    int k=w->pivot[r];
    const W *pivot=w->basis[r],*p=pivot,*factor=cell(w,k);
    for(int j=0;j<=n;j++) {
        W *v=cell(w,j);
        if(j!=k && (*v || (*factor && j>k && *p))) {
            tick();
            product(w->p,pivot,v);
            if(*factor && j>k && *p) {
                product(w->q,factor,p);
                subtract(w->p,w->q);
            }
            if(!divide_words(v,w->width,w->p,prev)) return false;
        }
        if(j>=k) p+=1+len(p);
    }
    cell(w,k)[0]=0;
    tick();
    return true;
}
/* The last pivot D is the signed determinant of the selected square
   subsystem. Solve for D*y, whose entries are integral by Cramer's rule.
   Non-pivot variables stay zero. */
static bool backsub(Work *w,int rank,int n,const W *d) {
    for(int j=0;j<n;j++) cell(w,j)[0]=0;
    while(rank) {
        int k=w->pivot[--rank];
        const W *pivot=w->basis[rank],*p=pivot+1+len(pivot);
        w->p[0]=0;
        for(int j=k+1;j<n;j++,p+=1+len(p)) if(*p && cell(w,j)[0]) {
            product(w->q,p,cell(w,j));
            subtract(w->p,w->q);
        }
        product(w->q,p,d);
        if(*w->q) *w->q^=SIGN;
        subtract(w->p,w->q);
        if(!divide_words(cell(w,k),w->width,w->p,pivot)) return false;
        tick();
    }
    return true;
}
static int narrow(const W *a) {
    uint32_t v=len(a) ? a[1]:0;
    if(len(a)>1) v|=(uint32_t)a[2]<<16;
    if(v>INT32_MAX) return 0;
    return *a & SIGN ? -(int)v : (int)v;
}
static E reduced(Work *w,const W *v,const W *d) {
    if(!*v) return integer(0);
    W *a=w->p,*b=w->q;
    copy(a,v); copy(b,d);
    a[0]=len(a); b[0]=len(b);
    while(*b) {
        divide_words(NULL,0,a,b);
        W *tmp=a; a=b; b=tmp;
        tick();
    }
    copy(w->t,v); copy(w->u,d);
    if(!divide_words(b,2,w->t,a)) return 0;
    int p=narrow(b);
    if(!divide_words(b,2,w->u,a)) return 0;
    int q=narrow(b);
    return p && q ? rat(p,q):0;
}
/* Start with short cells. A minor too wide for them restarts the
   same exact algorithm from the unmodified matrix at full precision.
   p and q hold products and sums, t and u only single-width operands. */
static int solve(const E *a,int rows,int n,E *y,int width) {
    int rank=0,temp=2*width+3;
    size_t bytes=sizeof(Work)+((n+3)*(width+1)+2*temp)*sizeof(W);
    /* Exact elimination is an optional route. If its rows do not fit,
       return unknown so the caller can try a different reduction.
       bigsolve releases this entire attempt, including earlier pivots. */
    Work *w=scratch_try(bytes);
    if(!w) return 0;
    w->width=width;
    w->t=cell(w,n+1); w->u=cell(w,n+2);
    w->p=cell(w,n+3); w->q=w->p+temp;
    const W unit[2]={1,1},*last=unit;
    for(int i=0;i<rows;i++,a+=n+1) {
        tick();
        if(!load(w,a,n)) return -1;
        for(int r=0;r<rank;r++)
            if(!eliminate(w,r,n,r?w->basis[r-1]:unit)) return -1;
        int k=0;
        while(k<n && !cell(w,k)[0]) k++;
        if(k==n) {
            if(cell(w,n)[0]) return 2;
            continue;
        }
        int size=0;
        for(int j=k;j<=n;j++) size+=1+len(cell(w,j));
        bytes+=size*sizeof(W);
        if(bytes>BYTES || rank==n) return 0;
        W *p=scratch_try(size*sizeof(W));
        if(!p) return 0;
        last=w->basis[rank]=p;
        w->pivot[rank++]=k;
        for(int j=k;j<=n;j++) {
            copy(p,cell(w,j));
            p+=1+len(p);
        }
    }
    if(!backsub(w,rank,n,last)) return -1;
    for(int j=0;j<n;j++) {
        y[j]=reduced(w,cell(w,j),last);
        if(!y[j]) return 0;
    }
    return 1;
}
int bigsolve(const E *a,int rows,int n,E *y) {
    if(n<1 || n>COLS || rows<0) return 0;
    /* Validate the entire matrix before reporting any obstruction. */
    for(int i=0;i<rows;i++) for(int j=0;j<=n;j++) {
        E e=a[i*(n+1)+j];
        if(e && (cas_exact_den(e)<1)) return 0;
    }
    CasCheckpoint check_nodes=cas_checkpoint();
    int nodes=check_nodes.pool,saved=check_nodes.mem;
    int status=solve(a,rows,n,y,SMALL);
    scratch_release(saved);
    if(status<0) {
        status=solve(a,rows,n,y,LIMBS);
        scratch_release(saved);
        if(status<0) status=0;
    }
    if(status!=1) rewind_pool(nodes);
    return status;
}
