/* Modular arithmetic for monic radical towers. Multiplication works in
   the free power basis and does not assume the tower is a field. */
#include "tower_mod.h"

static int inv(int a,int p) {
    int b=1;
    for(int n=p-2;n;n>>=1,a=a*a%p) if(n&1) b=b*a%p;
    return b;
}
bool cas_tower_squarefree(uint8_t *a,uint8_t *b,int d,int p,uint64_t *ordinary) {
    if(!a[d]) return false;
    for(int x=0;x<p;x++) {
        int v=a[d];
        for(int i=d-1;i>=0;i--) v=(v*x+a[i])%p;
        if(!v) *ordinary &= ~(UINT64_C(1)<<x);
    }
    if(!*ordinary) return false;
    for(int i=1;i<=d;i++) b[i-1]=i*a[i]%p;
    int k=d-1;
    while(k>=0 && !b[k]) k--;
    while(k>0) {
        int u=inv(b[k],p);
        for(int i=d;i>=k;i--) {
            int t=p-a[i]*u%p;
            for(int j=0;j<k;j++) a[i-k+j]=(a[i-k+j]+t*b[j])%p;
        }
        for(int j=0;j<=k;j++) {
            uint8_t t=a[j]; a[j]=b[j]; b[j]=t;
        }
        d=k;
        do k--; while(k>=0 && !b[k]);
    }
    return k==0;
}

/* Add into the destination, including when the caller accumulates
   a carry from the next power of a generator. */
static int accumulate(const uint8_t *a,uint8_t *tmp,const Map *matrix,
                      int s,int w,int p) {
    tick();
    bool nonzero=false;
    for(int i=0;i<s;i++) {
        const uint8_t *u=a+i*w;
        int end=w-1;
        while(end>=0 && !u[end]) end--;
        if(end<0) continue;
        nonzero=true;
        for(int j=matrix->offset[i];j<matrix->offset[i+1];j++) {
            Entry e=matrix->data[j];
            if(e.k+end>=w) return -1;
            uint8_t *v=tmp+e.dst*w+e.k;
            if(e.c==1) {
                for(int k=0;k<=end;k++) {
                    int a=v[k]+u[k];
                    v[k]=a>=p?a-p:a;
                }
            } else for(int k=0;k<=end;k++) if(u[k]) v[k]=(v[k]+u[k]*e.c)%p;
        }
    }
    return nonzero;
}

bool cas_tower_times(uint8_t *a,uint8_t *tmp,const Map *matrix,
                      int s,int count,int w,int p) {
    while(count-->0) {
        memset(tmp,0,s*w);
        int ok=accumulate(a,tmp,matrix,s,w,p);
        if(ok<=0) return ok==0;
        memcpy(a,tmp,s*w);
    }
    return true;
}

/* Auxiliary polynomials are independent of ROOT_DEG. The weight bound
   gives a degree bound on every partial product before reduction. */
static bool nonzero(const uint8_t *a,int n) {
    while(n--) if(*a++) return true;
    return false;
}
static bool add_product(const ModLayer *l,int h,uint8_t *r,const uint8_t *a,
                        const uint8_t *b,int w,int p) {
    tick();
    if(!h) {
        for(int i=0;i<w;i++) if(a[i]) for(int j=0;j<w;j++) if(b[j]) {
            if(i+j>=w) return false;
            r[i+j]=(r[i+j]+a[i]*b[j])%p;
        }
        return true;
    }
    const ModLayer *g=l+h-1;
    int k=w*g->step,m=g->m;
    for(int i=0;i<m;i++) if(nonzero(a+i*k,k)) {
        for(int j=0;j<m;j++) if(nonzero(b+j*k,k)) {
            uint8_t *t=r+((i+j)%m)*k;
            if(i+j<m) {
                if(!add_product(l,h-1,t,a+i*k,b+j*k,w,p)) return false;
            } else {
                int mem=scratch_mark();
                uint8_t *u=scratch_try(k);
                if(!u || !add_product(l,h-1,u,a+i*k,b+j*k,w,p) ||
                   accumulate(u,t,g->map,g->step,w,p)<0) return false;
                scratch_release(mem);
            }
        }
    }
    return true;
}
/* Clear the denominator B in A/(H B), H the last basis monomial.
   Keep just one digit after each relative adjugate. All later
   multipliers are in the lower ring so discarded digits never mix
   back in. The output is one coordinate of A adj(B) and the signed
   full norm of B. Signs are the same on both sides. */
bool cas_tower_fraction(const ModLayer *l,int h,int p,uint8_t *a,
                        uint8_t *b,int w,int target,int keep) {
    const ModLayer *top=l+h-1;
    int n=w*top->step*top->m;
    bool pair=n>keep*w && top->m==2;
    if(pair) n/=2;
    uint8_t *v=scratch_try(n),*t=scratch_try(n);
    if(!v || !t) return false;
    if(pair) {
        /* Top quadratic Y^2=G. Select one digit of (B1*Y-B0)*A,
           then the constant digit G*B1^2-B0^2 of (B1*Y-B0)*B.
           Both halves can reuse the scratch for the next layer. */
        --h;
        for(int j=0;j<2;j++) {
            int digit=j?0:target/top->step%2;
            uint8_t *x=j?b:a;
            memset(v,0,n);
            if(!add_product(l,h,v,b+n,x+(1-digit)*n,w,p)) return false;
            if(!digit && !cas_tower_times(v,t,top->map,top->step,1,w,p)) return false;
            memset(t,0,n);
            if(!add_product(l,h,t,b,x+digit*n,w,p)) return false;
            for(int i=0;i<n;i++) x[i]=(p+v[i]-t[i])%p;
        }
    }
    for(;h;h--) {
        int m=l[h-1].m,s=w*l[h-1].step,k=m*s;
        memcpy(v,b,k);
        for(int j=1;j<m;j++) {
            int scale=(j+p-m)*inv(j,p)%p;
            for(int i=0;i<s;i++) v[i]=v[i]*scale%p;
            memset(t,0,k);
            if(!add_product(l,h,t,v,b,w,p)) return false;
            if(j==m-1) {
                if(nonzero(t+s,k-s)) return false;
                memcpy(b,t,s);
                if(k>keep*w) {
                    memset(t,0,k);
                    if(!add_product(l,h,t,v,a,w,p)) return false;
                    memcpy(a,t+(target/l[h-1].step%m)*s,s);
                } else for(int i=0;i<keep*w;i+=k) {
                    memset(t,0,k);
                    if(!add_product(l,h,t,v,a+i,w,p)) return false;
                    memcpy(a+i,t,k);
                }
            }
            uint8_t *tmp=v; v=t; t=tmp;
        }
    }
    return true;
}
/* Descend relative norms via the trace, exactly as in characteristic
   zero. All denominators here are less than p. If a partial norm lies
   in the lower field, skip the corresponding power and record its
   multiplicity. The full degree must still be attained. */
static int project(const ModLayer *l,int i,int p,uint8_t *out,bool full) {
    const Map *map=l[i].map;
    /* A relative norm still in a rank-s subfield has weight
       at most d/s in x units. Widen the rows only as each digit
       is eliminated; each partial product fits the new bound. */
    int d=l[i].degree,w=1+d/l[i].step,n=w*l[i].step,repeat=1;
    for(int h=i;h;h--) {
        int m=l[h-1].m,s=l[h-1].step,len=m*s*(1+d/s);
        if(len>n) n=len;
    }
    uint8_t *a=scratch_try(3*n);
    if(!a) return 0;
    uint8_t *v=a+n,*t=v+n;
    for(int j=0;j<map->offset[1];j++) {
        Entry e=map->data[j];
        if(e.k>=w) return 0;
        a[e.dst*w+e.k]=e.c;
    }
    for(int h=i;h;h--) {
        int m=l[h-1].m,step=l[h-1].step,b=1+d/step;
        for(int j=m*step-1;j>=0;j--) {
            memmove(a+j*b,a+j*w,w);
            memset(a+j*b+w,0,b-w);
        }
        w=b;
        int s=w*step,k=m*s;
        if(!full && !nonzero(a+s,k-s)) { repeat*=m; continue; }
        memcpy(v,a,k);
        for(int j=1;j<m;j++) {
            int scale=(j+p-m)*inv(j,p)%p;
            for(int b=0;b<s;b++) v[b]=v[b]*scale%p;
            memset(t,0,k);
            if(!add_product(l,h,t,v,a,w,p)) return 0;
            uint8_t *tmp=v; v=t; t=tmp;
        }
        if(nonzero(v+s,k-s)) return 0;
        memcpy(a,v,s);
    }
    if(!full && (d%repeat || !a[d/repeat] || nonzero(a+d/repeat+1,d-d/repeat))) return 0;
    d/=repeat;
    memcpy(out,a,d+1);
    return d;
}
/* Sufficient test on the special fibre. Require square-free, mutually
   disjoint projected zero sets and disjoint poles. At a skipped norm
   step a zero therefore lifts unramified to distinct simple zeros.
   A simple zero makes the next equation Eisenstein geometrically.
   The leading coefficient of each full norm is a unit, so no finite
   zero escapes to infinity. Hensel lifting accounts for every zero
   with multiplicity and preserves smoothness in characteristic zero. */
bool cas_tower_good(const ModLayer *l,int start,int count,int p,
                    const uint8_t *marked,int degree) {
    int top=degree;
    for(int i=start;i<count;i++) {
        top+=l[i].degree;
        if(!l[i].degree || top>512) return false;
    }
    uint8_t *a=scratch_try(2*(top+1));
    if(!a) return false;
    uint8_t *b=a+top+1;
    memcpy(a,marked,degree+1);
    for(int i=start;i<count;i++) {
        int mem=scratch_mark(),d=project(l,i,p,b,false);
        scratch_release(mem);
        if(!d) return false;
        for(int j=degree;j>=0;j--) {
            int u=a[j];
            a[j]=0;
            if(u) for(int k=0;k<=d;k++) a[j+k]=(a[j+k]+u*b[k])%p;
        }
        degree+=d;
    }
    uint64_t ordinary=(UINT64_C(1)<<p)-1;
    return cas_tower_squarefree(a,b,degree,p,&ordinary);
}
/* Once geometric integrality is established separately, no
   smoothness hypothesis at the poles is needed. Find an ordinary
   x for local expansions and a period for the finite pole support. */
int cas_tower_period(const ModLayer *l,int count,int p,int mask,
                     const uint8_t *pole,int top) {
    uint64_t ordinary=(UINT64_C(1)<<p)-1;
    for(int x=0;pole && x<p;x++) {
        int t=0;
        for(int j=top;j>=0;j--) t=(t*x+pole[j])%p;
        if(!t) ordinary &= ~(UINT64_C(1)<<x);
    }
    int k=1;
    for(int i=0;i<count;i++) {
        int d=l[i].degree,mem=scratch_mark();
        if(d<=0 || d>512) return 0;
        uint8_t *v=scratch_try(d+1);
        int work=scratch_mark();
        if(!v || !project(l,i,p,v,true)) return 0;
        scratch_release(work);
        for(int x=0;x<p;x++) if(ordinary & (UINT64_C(1)<<x)) {
            int t=0;
            for(int j=d;j>=0;j--) t=(t*x+v[j])%p;
            if(!t) ordinary &= ~(UINT64_C(1)<<x);
        }
        if(!ordinary) return 0;
        if(mask&(1<<i)) k=cas_multiple_period(v,d,p,k);
        if(!k) return 0;
        scratch_release(mem);
    }
    return k;
}

/* An independent polynomial G_i need not have a rational zero.
   If it is square-free and does not divide the product of all prior
   norms, some geometric zero lies off every previous branch locus.
   Its lift is simple, giving Eisenstein at this layer. */
bool cas_tower_independent(const ModLayer *l,int i,int p) {
    const Map *map=l[i].map;
    int d=0;
    uint8_t a[ROOT_DEG+1]={0},b[ROOT_DEG+1],f[ROOT_DEG+1];
    for(int j=0;j<map->offset[1];j++) {
        Entry e=map->data[j];
        if(e.dst || e.k>ROOT_DEG) return false;
        a[e.k]=e.c;
        if(e.k>d) d=e.k;
    }
    if(!d) return false;
    uint64_t ordinary=~UINT64_C(0);
    memcpy(f,a,d+1);
    if(!cas_tower_squarefree(a,b,d,p,&ordinary)) return false;
    int r=inv(f[d],p);
    memset(a,0,d); a[0]=1;
    for(int j=0;j<i;j++) {
        int n=l[j].degree,mem=scratch_mark();
        if(n<=0 || n>512) return false;
        uint8_t *v=scratch_try(n+1);
        if(!v || !project(l,j,p,v,true)) return false;
        memset(b,0,d);
        for(int k=n;k>=0;k--) {
            int t=p-b[d-1]*r%p;
            for(int h=d-1;h>=0;h--)
                b[h]=((h?b[h-1]:0)+f[h]*t+a[h]*v[k])%p;
        }
        memcpy(a,b,d);
        scratch_release(mem);
    }
    return nonzero(a,d);
}
