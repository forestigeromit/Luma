/* Lifted logarithm test on a cyclic cover y^m=P(x), P square-free.
   Input B(x) dx / (S(x) y^j), 0<j<m, S square-free prime to P,
   deg B+1 <= deg S + j deg(P)/m. Nonzero constant multiples are
   immaterial.
   At a finite branch the order is >=m-1-j. At the marked points,
   over S and at infinity, all poles are at most simple.

   Thus in Liouville's decomposition the exact part is constant.
   Group logarithms over Q and take the trace as in risch_cartier.c.
   Every unit then has divisor supported on the marked points, and
   coefficients are in the rational span of the residues. The units
   up to scale are defined over the field splitting the marked points
   (their divisor constraints are linear). A prime used below is odd,
   prime to m, with good reduction and split marked points over the
   unramified p-adic ring O of degree h. In the infinity chart we
   scale P to be monic, m divides its degree and h=ord_m(p). In the
   general chart we require S to split modulo p and choose h with
   m | (p^h-1)/(p-1), so every base-field unit has an mth root in O.

   The reduction of R=O[x,y,1/S]/(y^m-P) is smooth and integral.
   Normalize each unit by scaling its numerator in the polynomial
   basis 1,...,y^(m-1) to be primitive. Its norm is a constant times
   powers of split factors of S and nonzero modulo p. Thus unit and
   inverse are both integral and orders at marked points are unchanged
   by reduction: both Laurent series belong to O((t)). At infinity we
   may use x=t^(-m), y=t^(-deg P) times each mth root of the reversed
   polynomial in t^m. This repeats branches with a common ramification
   factor prime to p and preserves every order comparison below.

   We need an integral logarithm decomposition. Here is why the group
   of units modulo constants stays p-saturated on reduction.
   If a unit g reduces to a pth power, write its marked orders as
   p*r_i. Lift its reduced root to G in R (normality).
   Modulo p^2, G^p has order >=p*r_i at each marked point, since all terms
   of G below r_i are divisible by p. Thus (G^p-g)/(p*g) reduces to
   a constant; rescale g to have G^p=g mod p^2. Now suppose k>=2,
   G^p=g mod p^k and G has orders >=r_i mod p^(k-1). At each point
   write G=W+p^(k-1)V with ord(W)>=r_i. Modulo p^(k+1),
        G^p = W^p + p^k W^(p-1)V.
   Thus (G^p-g)/p^k divided by G^(p-1) modulo p is regular on the
   affine curve and equals V up to terms of order >=r_i. Lifting this
   element to H in R and replacing G by G-p^(k-1)H proves the next
   step. The limit lies in R: first multiply all approximants by
   a fixed S^N clearing the finite marked poles modulo p^k. This
   works coefficientwise since the m values of y above each zero
   of S give an invertible Vandermonde matrix. At infinity the same
   argument on the leading terms bounds the weighted degree
   m*i+deg(P)*l of x^i y^l uniformly modulo p^k. Thus g is a pth
   power up to a scalar, also in characteristic zero over the local
   field.

   If p^a times our integral differential is a sum of integral multiples
   of dlog units with a>0, reduce modulo p, expand the multipliers in an
   F_p basis, and group the corresponding integral powers of the units.
   Every group has zero dlog modulo p: locally the coefficients b_n
   of t^n dt/t in a dlog satisfy b_(pn)=b_n^p modulo p. Taking indices
   n,pn,...,p^(h-1)n gives the invertible Frobenius matrix of that basis.
   Thus each reduced unit is a pth power (kernel of d on the smooth
   function field), so the previous lifting argument divides out one p.
   Induction removes all p denominators.

   For a unit t^v c prod(1-u_k t^k), b_n = -sum_(k|n) k u_k^(n/k)
   for n>0. Since u^(p^h)=u mod p, this yields b_(n*p^(h+1))=b_(np)
   modulo p^2. The same must therefore hold for our differential.
   Testing just modulo p misses the common one-dimensional case d=m
   where the first Cartier cycle always returns the same residue. */
#include "qfield.h"

enum { CAP=ROOT_DEG+2 };
typedef uint16_t Word;
typedef struct {
    int d,p,mod,m,used,mixed;
    Word a[CAP],index[CAP];
    Word u[CAP],v[2*CAP],first[2*CAP];
    Word work[];
} Lift;

static int inverse(int a,int n) {
    int b=n,u=1,v=0;
    while(b) {
        int q=a/b,t=a-q*b; a=b; b=t;
        t=u-q*v; u=v; v=t;
    }
    return a==1?(u+n)%n:0;
}
static int residue(E a,int n) {
    if(op(a)!=NUM) return -1;
    int z=inverse(den(a)%n,n);
    return z?((num(a)%n+n)*z)%n:-1;
}
/* Check the original polynomial in the x coordinate. */
static bool smooth(const Word *a0,int d,int p) {
    Word a[CAP],b[CAP],*f=a,*g=b;
    for(int i=0;i<=d;i++) f[i]=a0[d-i]%p;
    for(int i=1;i<=d;i++) g[i-1]=i*f[i]%p;
    int k=d;
    for(;;) {
        do k--; while(k>=0 && !g[k]);
        if(k<=0) return !k;
        int u=inverse(g[k],p);
        for(int i=d;i>=k;i--) if(f[i]) {
            int c=p-f[i]*u%p;
            for(int j=0;j<k;j++) f[i-k+j]=(f[i-k+j]+c*g[j])%p;
        }
        Word *swap=f; f=g; g=swap; d=k;
    }
}

static int value(const Word *a,int d,int x,int p) {
    int u=0;
    while(d>=0) u=(x*u+a[d--])%p;
    return u;
}
static bool translate(Word *v,const QPoly *a,int t,int n) {
    for(int i=0;i<=a->d;i++) {
        int z=residue(a->c[i],n);
        if(z<0) return false;
        v[i]=z;
    }
    for(int i=1;i<=a->d;i++)
        for(int k=a->d-1;k>=i-1;k--)
            v[k]=(v[k]+t*v[k+1])%n;
    return true;
}
static void product(Word *v,int d,const Word *s,int b,int times,int n) {
    while(times-->0) {
        for(int i=d+b;i>=0;i--) {
            unsigned a=0;
            for(int k=0;k<=b && k<=i;k++) if(i-k<=d) a+=s[k]*v[i-k];
            v[i]=a%n;
        }
        d+=b;
    }
}
/* At an ordinary point x=t+a form A=P*S^m, U=t*B*S^(j-1),
   so the differential is U*A^(-j/m) dt/t. Check smoothness on P
   itself, before multiplying by any factors of S. */
static bool finite_chart(Lift *l,const QPoly *poly,const QFrac *amp,int j) {
    int p=l->p,n=l->mod,d=poly->d,b=amp->q.d;
    Word s[CAP];
    if(!translate(l->a,poly,0,n) || !(l->a[d]%p) ||
       !translate(s,&amp->q,0,n) || !(s[b]%p)) return false;
    int roots=0,t=-1;
    for(int i=0;i<p;i++) {
        int ok=value(l->a,d,i,p);
        if(!value(s,b,i,p)) {
            if(!ok) return false;
            roots++;
        } else if(ok && t<0) t=i;
    }
    if(roots!=b || t<0) return false;
    for(int i=0;i<=d;i++) l->u[i]=l->a[d-i];
    if(!smooth(l->u,d,p) || !translate(l->a,poly,t,n) ||
       !translate(s,&amp->q,t,n)) return false;
    memset(l->u,0,sizeof l->u);
    if(!translate(l->u+1,&amp->p,t,n)) return false;
    product(l->a,d,s,b,l->m,n);
    product(l->u,amp->p.d+1,s,b,j-1,n);
    return true;
}

static bool prepare(Lift *l,const QPoly *poly,const QFrac *amp,int d,int m,int j,int p) {
    int n=p*p;
    l->d=d; l->m=m; l->p=p; l->mod=n;
    if(amp->q.d && d>poly->d+1) {
        l->mixed=1;
        if(!finite_chart(l,poly,amp,j)) return false;
    } else if(amp->q.d) {
        /* Invert at the sole simple pole a: z=1/(x-a), Y=y*z^(d/m).
           The reversed polynomial may gain one simple zero at z=0. */
        int a=residue(amp->q.c[0],n);
        if(a<0 || !isint(amp->q.c[1],1) ||
           !translate(l->a,poly,n-a,n)) return false;
        l->u[0]=1;
    } else {
        for(int i=0;i<=d;i++) {
            int c=residue(poly->c[d-i],n);
            if(c<0) return false;
            l->a[i]=c;
        }
        int w=d/m*j;
        if(!amp->p.d) l->u[w-1]=1;
        else for(int i=0;i<=amp->p.d;i++) {
            int c=residue(amp->p.c[i],n);
            if(c<0) return false;
            l->u[w-1-i]=c;
        }
    }
    int inv=inverse(l->a[0],n);
    if(!inv) return false;
    for(int i=0;i<=d;i++) {
        l->a[i]=l->a[i]*inv%n;
        if(l->a[i]) l->index[l->used++]=i;
    }
    return l->mixed || smooth(l->a,d,p);
}
/* In-place descending convolution. For p<=113, 26 products fit in a
   32-bit unsigned sum, and at most 16 are needed even in product().
   Wider rows use p<=97. The witness guard enforces this bound. */
static void multiply(Lift *l,Word *v,int width,int times) {
    while(times-->0) {
        for(int i=width+l->d-1;i>=0;i--) {
            if(!(i&63)) tick();
            unsigned a=0;
            for(int j=0;j<l->used;j++) {
                int k=l->index[j];
                if(i<k) break;
                if(i-k<width) a+=(unsigned)l->a[k]*v[i-k];
            }
            v[i]=a%l->mod;
        }
        width+=l->d;
    }
}
static void combine(const Lift *l,Word *v) {
    int d=l->d;
    for(int i=0;i<2*d;i++) {
        unsigned t=l->v[i];
        for(int j=0;j<l->used;j++) {
            int k=l->index[j];
            if(k>i) break;
            if(i-k<d) t+=(unsigned)l->a[k]*l->u[i-k];
        }
        v[i]=t%l->mod;
    }
}
/* Lambda selects coefficients indexed by multiples of p. Maintain
   F=(U+V/A)*A^(-j/m), V=0 mod p, deg U<d, deg V<2d. Let
   pk=j+r*m. For r>0 write W=(AU+V)A^(r-1). Expanding at A(t^p)
   to first order in A^p-A(t^p) gives
       U' = Lambda(W)
       V' = (k/m) [A U' - Lambda(W A^p)].
   At r=0 use W=U and add Lambda(V A^(p-1)) to V'. The widths
   follow directly by degree. No coefficients indexed by p^h
   need to be materialized. */
static void step(Lift *l,int k,int r) {
    int d=l->d,p=l->p,n=l->mod;
    Word *w=l->work;
    if(r) {
        combine(l,w);
        multiply(l,w,2*d,r-1);
    } else memcpy(w,l->u,d*sizeof *w);
    int width=d*(1+r);
    for(int i=0;i<d;i++) l->u[i]=i*p<width?w[i*p]:0;
    multiply(l,w,width,p);
    width+=p*d;
    int scale=k*inverse(l->m,n)%n;
    Word prev[2*CAP];
    if(!r) memcpy(prev,l->v,2*d*sizeof *prev);
    memset(l->v,0,2*d*sizeof *l->v);
    combine(l,l->v);
    for(int i=0;i<2*d;i++) {
        int b=i*p<width?w[i*p]:0;
        l->v[i]=(l->v[i]+n-b)*scale%n;
    }
    if(!r) {
        memcpy(w,prev,2*d*sizeof *w);
        multiply(l,w,2*d,p-1);
        for(int i=0;i*p<(p+1)*d;i++) l->v[i]=(l->v[i]+w[i*p])%n;
    }
}
static bool witness(Lift *l,int j,int *fuel) {
    int p=l->p,m=l->m,d=l->d,u=inverse(p%m,m),k=j;
    if(!u || (p>97 && l->used>26)) return false;
    int phase=0;
    for(int i=0;i<=m;i++) {
        int v=k*u%m,r=(p*v-k)/m;
        int cost=(p+r)*(p+r+1)*d*l->used;
        if(cost>*fuel) return false;
        *fuel-=cost;
        step(l,v,r);
        if(i==0) combine(l,l->first);
        else if(k==j && (!l->mixed || !phase)) {
            combine(l,l->work);
            return memcmp(l->first,l->work,2*d*sizeof(Word))!=0;
        }
        phase=(p*phase+1)%m;
        k=v;
    }
    return false;
}

/* Distinct coefficients can fit individually even when clearing
   denominators in the whole polynomial overflows. */
static bool read_sum(E f,E x,QPoly *poly) {
    if(op(f)!=ADD && op(f)!=SUB) return false;
    qp_set(poly,integer(0));
    QFrac r;
    while(op(f)==ADD || op(f)==SUB) {
        if(!qf_read(right(f),x,&r) || r.q.d ||
           !qp_addmul(poly,&r.p,0,integer(op(f)==ADD?1:-1))) return false;
        f=left(f);
    }
    return qf_read(f,x,&r) && !r.q.d && qp_addmul(poly,&r.p,0,integer(1));
}

bool risch_curve621(E coeff,E rad,E e,E x) {
    if(op(e)!=NUM || den(e)<2 || den(e)>ROOT_DEG ||
       num(e)>=0 || num(e)<=-den(e)) return false;
    int m=den(e),j=-num(e);
    QFrac f,r;
    if(qf_read(rad,x,&f)) {
        if(f.q.d) return false;
    } else if(!read_sum(rad,x,&f.p)) return false;
    int d=f.p.d,s;
    if(!d || !qf_read(coeff,x,&r) || qp_zero(&r.p)) return false;
    s=r.q.d;
    if(r.p.d>=s+j*d/m) return false;
    /* A real open branch is required. Positive leading or constant
       term suffices, otherwise let the sign checker decide. */
    if(!(m%2) && !(f.p.d%2) && cas_exact_num(f.p.c[f.p.d])<0 &&
       cas_exact_num(f.p.c[0])<=0 &&
       qp_common_interval((const QPoly *[]){&f.p},1)!=1) return false;
    /* A nonzero holomorphic differential has neither exact nor
       logarithmic part. For S|P there is a higher pole at each zero
       of S since B/S is reduced. Project any possible exact part onto
       the y^(-j) character. Its primitive R(x)/y^j has order >=-j
       at these poles and is regular elsewhere. Thus R is polynomial,
       divisible by P/S, but m deg R <= j deg P at infinity. */
    if(!s && (r.p.d+1)*m<j*d && squarefree_mod(f.p.c,d)) return true;
    if(s && (d-s)*m>j*d && qp_div(&f.q,&f.p,&r.q) &&
       squarefree_mod(f.p.c,d)) return true;
    if(!s) {
        if(d%m) return false;
    } else if(s==1 && !r.p.d && (!(d%m) || !((d+1)%m))) {
        if(d%m) d++;
    } else {
        d+=m*s;
        if(d>=CAP) return false;
    }
    static const uint8_t primes[]={3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,
                                   71,73,79,83,89,97,101,103,107,109,113};
    int mem=scratch_mark(),fuel=10500000;
    for(unsigned i=0;i<sizeof primes;i++) {
        int p=primes[i];
        if(!(m%p)) continue;
        size_t bytes=sizeof(Lift)+2*d*p*sizeof(Word);
        if(bytes>scratch_available()) break;
        Lift *l=scratch_try(bytes);
        if(!l) break;
        bool proof=prepare(l,&f.p,&r,d,m,j,p) && witness(l,j,&fuel);
        scratch_release(mem);
        if(proof) return true;
        if(fuel<2*d*p*p) break;
    }
    return false;
}

