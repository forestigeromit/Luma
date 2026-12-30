/* A second exact univariate path. Compact prime-field vectors replace
   the dense elimination matrix. Only primitive candidates that divide
   the original polynomial over Z are ever returned to the caller. */
#include "integrate.h"
#include <limits.h>

typedef int64_t Z;
typedef uint8_t F;
enum { PARTS=22, MAX_N=512 };
typedef struct {
    int p,n,count,end[PARTS],*budget;
    F *f,*t,*g,*a,*b,*u,*v,*tmp,*pieces,*inv,*delta;
    Z *lifted,*prod;
} Field;
static Z gcd(Z a,Z b) {
    while(b) { Z r=a%b; a=b; b=r; }
    return a<0?-a:a;
}
static Z primitive(Z *a,int d) {
    Z g=0;
    for(int i=0;i<=d;i++) g=gcd(g,a[i]);
    if(a[d]<0) g=-g;
    for(int i=0;i<=d;i++) a[i]/=g;
    return g;
}
static bool spend(int *budget,int cost) {
    tick();
    if(*budget<cost) return false;
    *budget-=cost;
    return true;
}
/* Descending long division checks every coefficient, including the
   low residual. Reject overflow rather than promoting to a double. */
static bool divides(const Z *a,int n,const Z *b,int d,Z *q) {
    if(!b[d] || d>n) return false;
    for(int k=n;k>=0;k--) {
        if(!(k&7)) tick();
        Z t=a[k];
        for(int j=k>n-d?k-(n-d):0;j<d && j<=k;j++) if(b[j] && q[k-j]) {
            Z v;
            if(__builtin_mul_overflow(b[j],q[k-j],&v) || __builtin_sub_overflow(t,v,&t))
                return false;
        }
        if(k<d) { if(t) return false; }
        else {
            if(t==INT64_MIN || t%b[d]) return false;
            q[k-d]=t/b[d];
        }
    }
    return true;
}
static bool accept(const Z *a,int n,Z *b,int d,Z *q) {
    if(!b[0] || !b[d]) return false;
    primitive(b,d);
    return !(a[n]%b[d]) && !(a[0]%b[0]) && divides(a,n,b,d,q);
}

static int mod(Z a,int p) { int r=a%p; return r<0?r+p:r; }
static int inv(int x,int p) {
    int u=1;
    for(int k=p-2;k;k/=2) {
        if(k&1) u=u*x%p;
        x=x*x%p;
    }
    return u;
}
static int degree(const F *f,int d) {
    while(d>=0 && !f[d]) d--;
    return d;
}
/* A=QB+R, with R left in A. */
static int rem(F *a,int n,const F *b,int m,F *q,int p) {
    int r=inv(b[m],p);
    for(int i=n;i>=m;i--) {
        if(!(i&15)) tick();
        int t=a[i]*r%p;
        if(q) q[i-m]=t;
        if(t) for(int j=0;j<=m;j++) a[i-m+j]=(a[i-m+j]+(p-t)*b[j])%p;
    }
    return degree(a,n<m?n:m-1);
}
static int common(Field *w,const F *f,int n,const F *g,int m,F *out) {
    F *a=w->a,*b=w->b;
    memcpy(a,f,n+1);
    if(m>=0) memcpy(b,g,m+1);
    m=degree(b,m);
    while(m>=0) {
        int d=rem(a,n,b,m,NULL,w->p);
        F *t=a;a=b;b=t;n=m;m=d;
    }
    int h=inv(a[n],w->p);
    for(int j=0;j<=n;j++) out[j]=a[j]*h%w->p;
    return n;
}
/* In characteristic p the p-th power substitutes x^p. Horner
   shifts one whole block of p slots at a time. Only touch nonzero
   entries of the modulus while reducing the high block. */
static bool frobenius(Field *w,F *a,const F *f,int n) {
    int p=w->p,nz=0,reciprocal=65536/p;
    F *r=w->a;
    uint16_t *idx=(uint16_t *)w->tmp;
    for(int i=0;i<n;i++) if(f[i]) idx[nz++]=i;
    if(!spend(w->budget,n*(n/16+p*nz/3+1))) return false;
    memset(r,0,n);
    for(int j=n-1;j>=0;j--) {
        if(!(j&7)) tick();
        for(int left=p;left>0;) {
            int m=left<n?left:n;
            left-=m;
            memmove(r+m,r,n);
            memset(r,0,m);
            for(int k=m-1;k>=0;k--) if(r[n+k]) {
                int h=p-r[n+k];
                for(int i=0;i<nz;i++) {
                    int t=idx[i];
                    /* h*f[t]+r is below p^2. A 16-bit reciprocal
                       underestimates the quotient by at most one. */
                    int v=r[k+t]+h*f[t];
                    v-=((v*reciprocal)>>16)*p;
                    r[k+t]=v<p?v:v-p;
                }
            }
        }
        r[0]=(r[0]+a[j])%p;
    }
    memcpy(a,r,n);
    return true;
}
static bool append(Field *w,F *f,int n) {
    if(w->count>=PARTS) return false;
    int s=w->count?w->end[w->count-1]:0;
    if(s+n>w->n) return false;
    memcpy(w->pieces+s,f,n);
    w->end[w->count++]=s+n;
    return true;
}
/* All irreducibles in this block have degree d. The field trace of a
   monomial is constant on each block component. Partition by its
   values. Every split is an exact finite-field gcd. */
static bool equal_degrees(Field *w,int n,int d) {
    int start=w->count,p=w->p;
    if(!append(w,w->g,n)) return false;
    if(n==d) return true;
    for(int j=1;j<n && j<12;j++) {
        if(j%p==0) continue;
        F *a=w->u,*trace=w->v;
        memset(a,0,n); a[j]=1;
        memcpy(trace,a,n);
        for(int k=1;k<d;k++) {
            if(!frobenius(w,a,w->g,n)) return false;
            for(int t=0;t<n;t++) trace[t]=(trace[t]+a[t])%p;
        }
        for(int k=start;k<w->count;k++) {
            int s=k?w->end[k-1]:0,h=w->end[k]-s;
            if(h==d) continue;
            for(int t=0;t<p;t++) {
                int c=trace[0]; trace[0]=(c+p-t)%p;
                memcpy(w->u,w->pieces+s,h); w->u[h]=1;
                int r=common(w,w->u,h,trace,n-1,w->tmp);
                trace[0]=c;
                if(r==h) break;
                if(!r) continue;
                if(w->count>=PARTS) return false;
                rem(w->u,h,w->tmp,r,w->a,p);
                memcpy(w->pieces+s,w->tmp,r);
                memcpy(w->pieces+s+r,w->a,h-r);
                memmove(w->end+k+1,w->end+k,(w->count-k)*sizeof(int));
                w->end[k]=s+r;
                w->count++;
                break;
            }
        }
        if((w->count-start)*d==n) return true;
    }
    return false;
}
static bool decompose(Field *w) {
    int p=w->p,n=w->n;
    F *a=w->f,*t=w->t;
    w->count=0;
    memset(t,0,n); t[1]=1;
    for(int j=1;2*j<=n;j++) {
        if(!frobenius(w,t,a,n)) return false;
        t[1]=(t[1]+p-1)%p;
        int r=common(w,a,n,t,n-1,w->g);
        t[1]=(t[1]+1)%p;
        if(!r) continue;
        if(!equal_degrees(w,r,j)) return false;
        if(r==n) return true;
        rem(a,n,w->g,r,w->b,p);
        memcpy(a,w->b,n-r+1);
        rem(t,n-1,a,n-r,NULL,p);
        n-=r;
    }
    return append(w,a,n);
}
/* Invert A/P modulo each irreducible P. The inverses occupy exactly
   n bytes and stay fixed for every lifted digit. */
static bool inverses(Field *w,const Z *z) {
    int p=w->p,n=w->n;
    for(int j=0,s=0;j<w->count;s=w->end[j++]) {
        int d=w->end[j]-s;
        F *a=w->b,*b=w->u,*l=w->t,*r=w->v,*q=w->a;
        memcpy(a,w->pieces+s,d); a[d]=1;
        for(int k=0;k<=n;k++) q[k]=mod(z[k],p);
        if(rem(q,n,a,d,b,p)>=0) return false;
        int h=d,m=rem(b,n-d,a,d,NULL,p);
        memset(l,0,d+1); memset(r,0,d+1); r[0]=1;
        while(m>0) {
            int next=rem(a,h,b,m,q,p);
            for(int i=0;i<=h-m;i++) if(q[i])
                for(int k=0;k+i<d;k++) l[k+i]=(l[k+i]+(p-q[i])*r[k])%p;
            F *t=a;a=b;b=t;t=l;l=r;r=t;
            h=m;m=next;
        }
        if(m<0) return false;
        int t=inv(b[0],p);
        for(int k=0;k<d;k++) w->inv[s+k]=t*r[k]%p;
    }
    return true;
}

/* Unsigned residues below 2^62. Ordinary short products take the
   fast path. For the last digits use checked modular doubling. */
static Z mulmod(Z a,Z b,Z m) {
    if(!a || !b) return 0;
    Z t;
    if(!__builtin_mul_overflow(a,b,&t)) return t%m;
    t=0;
    while(b) {
        if(b&1) { t+=a; if(t>=m) t-=m; }
        b>>=1;
        a+=a; if(a>=m) a-=m;
    }
    return t;
}
static int product(Field *w,unsigned mask,Z lead,Z m) {
    Z *a=w->prod;
    int n=0;
    a[0]=lead%m;
    for(int j=0,s=0;j<w->count;s=w->end[j++]) if(mask&(1u<<j)) {
        int d=w->end[j]-s;
        for(int i=d+n;i>=0;i--) {
            if(!(i&15)) tick();
            Z t=i>=d?a[i-d]:0;
            for(int k=i>n?i-n:0;k<d && k<=i;k++) {
                t+=mulmod(w->lifted[s+k],a[i-k],m);
                if(t>=m) t-=m;
            }
            a[i]=t;
        }
        n+=d;
    }
    return n;
}
/* If A=lead*product(P_i) mod m, the next correction for P_i is
   [(A-lead*product(P_i))/m] times inv(A/P_i) in F_p[x]/P_i. */
static bool lift(Field *w,const Z *z,Z m) {
    int p=w->p,n=w->n;
    if(!spend(w->budget,n*n*(m>INT_MAX?8:2))) return false;
    Z next=m*p;
    product(w,~0u,z[n],next);
    for(int i=0;i<n;i++) {
        Z t=z[i]%next;
        if(t<0) t+=next;
        t-=w->prod[i];
        if(t%m) return false;
        w->delta[i]=mod(t/m,p);
    }
    for(int j=0,s=0;j<w->count;s=w->end[j++]) {
        int d=w->end[j]-s;
        F *a=w->a,*b=w->b,*r=w->tmp;
        memcpy(a,w->delta,n);
        memcpy(b,w->pieces+s,d); b[d]=1;
        rem(a,n-1,b,d,NULL,p);
        memset(r,0,2*d);
        for(int k=0;k<d;k++) {
            if(!(k&15)) tick();
            if(a[k]) for(int h=0;h<d;h++) r[k+h]=(r[k+h]+a[k]*w->inv[s+h])%p;
        }
        rem(r,2*d-2,b,d,NULL,p);
        for(int k=0;k<d;k++) w->lifted[s+k]+=m*r[k];
    }
    return true;
}
/* The leading coefficient of the input can be much larger than
   that of the desired divisor. If scaling by it wraps modulo m,
   recover a smaller denominator from the monic coefficients. A
   Euclidean convergent is only a proposal. Check divisibility over Z. */
static Z denominator(Z v,Z m,Z lead) {
    Z a=m,r=0,s=1,bound=m/2;
    while(v && v>bound/v) {
        Z t=a/v;
        Z h=r+t*s;
        r=s;s=h;
        h=a%v;a=v;v=h;
    }
    return s<=bound/s && !(lead%s)?s:0;
}
static bool reconstruct(Field *w,const Z *a,Z *b,Z *q,unsigned mask,int d,Z m) {
    int n=w->n;
    product(w,mask,1,m);
    Z lead=1;
    for(int j=0;j<d;j++) {
        Z s=denominator(w->prod[j],m,a[n]);
        if(!s) return false;
        /* Both accumulated denominators divide a[n], so their
           least common multiple fits in the same signed word. */
        lead=lead/gcd(lead,s)*s;
    }
    for(int j=0;j<=d;j++) {
        Z t=mulmod(w->prod[j],lead,m);
        b[j]=t>m/2?t-m:t;
    }
    return accept(a,n,b,d,q);
}
static int combine(Field *w,const Z *a,Z *b,Z *q,Z m) {
    int n=w->n,sets=8192;
    unsigned stop=1u<<w->count;
    for(int size=1;size<w->count;size++) {
        for(unsigned mask=(1u<<size)-1;mask<stop;) {
            if(--sets<0 || !spend(w->budget,w->count)) return 0;
            int d=0;
            Z v=a[n]%m;
            for(int i=0,s=0;i<w->count;s=w->end[i++]) if(mask&(1u<<i)) {
                d+=w->end[i]-s;
                v=mulmod(v,w->lifted[s],m);
            }
            if(v>m/2) v-=m;
            if(2*d<=n && v && !(a[0]%(v/gcd(v,a[n])))) {
                if(!spend(w->budget,d*d*2)) return 0;
                product(w,mask,a[n],m);
                for(int i=0;i<=d;i++) b[i]=w->prod[i]>m/2?w->prod[i]-m:w->prod[i];
                if(accept(a,n,b,d,q)) return d;
            }
            if(2*d<=n && a[n]>1000000 && m>1000000000000000LL) {
                if(!spend(w->budget,4*d*d+16*d)) return 0;
                if(reconstruct(w,a,b,q,mask,d,m)) return d;
            }
            unsigned bit=mask&-mask,next=mask+bit;
            mask=next|(((next^mask)>>2)/bit);
        }
    }
    return 0;
}
static int modular(const Z *a,int n,Z *b,Z *q,int *budget) {
    static const F primes[]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97};
    int h=n+1,best=0,tried=0;
    Z *z=scratch_try(2*h*sizeof(Z)+12*h);
    if(!z) return 0;
    F *v=(F *)(z+2*h);
    Field w={.n=n,.budget=budget,.lifted=z,.prod=z+h,
             .f=v,.t=v+h,.g=v+2*h,.a=v+3*h,.b=v+4*h,.u=v+5*h,.v=v+6*h,
             .tmp=v+8*h,.pieces=v+7*h,.inv=v+10*h,.delta=v+11*h};
    Z M=1;
    for(size_t i=0;i<sizeof primes;i++) {
        int p=w.p=primes[i];
        if(!(a[n]%p) || !(a[0]%p)) continue;
        if(!spend(budget,n*n)) return 0;
        int invlead=inv(mod(a[n],p),p);
        for(int j=0;j<=n;j++) {
            w.f[j]=mod(a[j],p)*invlead%p;
            if(j) w.t[j-1]=j*w.f[j]%p;
        }
        int r=common(&w,w.f,n,w.t,n-1,w.g);
        if(r) {
            /* Repeated factors. Reconstruct the smaller of gcd(A,A')
               and A/gcd(A,A') by CRT, ignoring accidental collisions. */
            if(tried || r==n || n-r<best) continue;
            if(n-r>best) { best=n-r; M=1; memset(z,0,h*sizeof *z); }
            int d=r;
            F *t=w.g;
            if(2*d>n) { rem(w.f,n,w.g,r,w.b,p); t=w.b; d=n-r; }
            int u=inv(M%p,p);
            for(int j=0;j<=d;j++) {
                int c=mod(a[n],p)*t[j]%p;
                z[j]+=M*(u*mod(c-z[j],p)%p);
                b[j]=z[j]>M*p/2?z[j]-M*p:z[j];
            }
            M*=p;
            if(accept(a,n,b,d,q)) return d;
            if(M>((Z)1<<62)/100) return 0;
            continue;
        }
        if(++tried>3) return 0;
        if(!decompose(&w)) continue;
        if(w.count==1) return 0;
        if(!inverses(&w,a)) continue;
        for(int j=0;j<n;j++) z[j]=w.pieces[j];
        Z m=p;
        bool large=false;
        for(int k=0;k<=n;k++) if(a[k]>10000000 || a[k]<-10000000) large=true;
        for(int stage=0;stage<(large?2:1);stage++) {
            Z target=stage?((Z)1<<61):n>=85?100000:100000000;
            while(m<target && m<=((Z)1<<62)/p) {
                if(!lift(&w,a,m)) return 0;
                m*=p;
            }
            int d=combine(&w,a,b,q,m);
            if(d) return d;
        }
        if(w.count<=12) return 0;
    }
    return 0;
}

/* If the cofactor has no intermediate terms near one end, a boundary
   block already gives the primitive factor. Check either orientation.
   This also handles sparse degrees beyond the dense matrix budget. */
static int boundary(const Z *a,int n,Z *b,Z *q,int *budget) {
    if(!a[0]) { b[0]=0; b[1]=1; return divides(a,n,b,1,q)?1:0; }
    for(int d=1;2*d<=n;d++) {
        if(!a[d] && !a[n-d]) continue;
        if(!spend(budget,2*n)) return 0;
        if(a[n-d]) {
            memcpy(b,a+n-d,(d+1)*sizeof *b);
            if(accept(a,n,b,d,q)) return d;
        }
        if(a[d]) {
            memcpy(b,a,(d+1)*sizeof *b);
            if(accept(a,n,b,d,q)) return d;
        }
    }
    return 0;
}
static int split(const Z *a,int n,Z *b,Z *q,int *budget) {
    if(n<2 || *budget<=0) return 0;
    int d=boundary(a,n,b,q,budget);
    if(d) return d;
    int stride=n,mem=scratch_mark();
    for(int i=1;i<n && stride>1;i++) if(a[i]) stride=gcd(stride,i);
    if(stride>1 && stride<n) {
        int k=n/stride;
        Z *v=scratch_try((k+1)*sizeof *v);
        if(v) {
            for(int i=0;i<=k;i++) v[i]=a[i*stride];
            d=split(v,k,b,q,budget);
            if(d) {
                for(int i=d*stride;i>0;i--) b[i]=i%stride?0:b[i/stride];
                if(divides(a,n,b,d*stride,q)) { scratch_release(mem); return d*stride; }
            }
        }
        scratch_release(mem);
    }
    d=modular(a,n,b,q,budget);
    scratch_release(mem);
    return d;
}
/* Use a balanced sum for large dense factors. */
static E emit(const Z *a,int l,int r,E x) {
    if(r-l>18) {
        int m=(l+r)/2;
        E u=emit(a,m+1,r,x),v=emit(a,l,m,x);
        return add(u,v);
    }
    E y=integer(0);
    for(int i=r;i>=l;i--) if(a[i]) {
        E t=integer64(a[i]<0?-a[i]:a[i]);
        if(i) t=mul(t,cas_pow_int(x,i));
        y=binary(a[i]<0?SUB:ADD,y,t);
    }
    return y;
}
static E factor(const E *p,int n,E x) {
    if(n<2 || n>MAX_N) return 0;
    Z lcm=1;
    for(int i=0;i<=n;i++) {
        if(op(p[i])==WIDE) continue;
        if(op(p[i])!=NUM) return 0;
        Z d=den(p[i]);
        if(__builtin_mul_overflow(lcm/gcd(lcm,d),d,&lcm)) return 0;
    }
    int h=n+1;
    Z *a=scratch_try((2*h+n/2+1)*sizeof *a);
    if(!a) return 0;
    Z *q=a+h,*b=q+h;
    for(int i=0;i<=n;i++) {
        Z m=op(p[i])==WIDE?lcm:lcm/den(p[i]);
        if(__builtin_mul_overflow(num64(p[i]),m,a+i) || a[i]==INT64_MIN) return 0;
    }
    if(!a[n]) return 0;
    Z g=primitive(a,n),k=gcd(g,lcm);
    g/=k;lcm/=k;
    bool wide=false;
    for(int i=0;i<=n;i++) if(a[i]<-INT_MAX || a[i]>INT_MAX) wide=true;
    int budget=36000000;
    E product=0;
    while(n) {
        int d=split(a,n,b,q,&budget);
        if(!d) {
            if(!product && !wide) return 0;
            E tail=emit(a,0,n,x);
            product=product?mul(product,tail):tail;
            break;
        }
        /* Peel off one component of the returned divisor. Its quotient
           can be rebuilt from the untouched original, so reuse q here. */
        if(d>1) {
            int mem=scratch_mark();
            Z *t=scratch_try((d/2+1)*sizeof *t);
            if(t) {
                int j;
                while((j=split(b,d,t,q,&budget))) {
                    memcpy(b,t,(j+1)*sizeof *b);
                    d=j;
                }
            }
            scratch_release(mem);
            if(!divides(a,n,b,d,q)) return 0;
        }
        int multiplicity=0;
        do {
            tick();
            Z *tmp=a;a=q;q=tmp;
            n-=d; multiplicity++;
        } while(n>=d && divides(a,n,b,d,q));
        E y=cas_pow_int(emit(b,0,d,x),multiplicity);
        product=product?mul(product,y):y;
    }
    if(!product) return 0;
    E c=rational64(g,lcm);
    if(op(c)==REAL) return node(DIV,mul(integer64(g),product),integer64(lcm));
    return mul(c,product);
}

E cas_factor_uni620(const E *p,int n,E x) {
    CasCheckpoint frame=cas_checkpoint();
    E y=factor(p,n,x);
    scratch_release(frame.mem);
    return retain_expr(frame.pool,y);
}
