/* On a product of independent radical covers y_i^m_i=P_i(x) take
   f=U/(c + A_0 + ... + A_h), A_i = a_i y_i^r_i. P_i are square-free
   and mutually coprime. Independence follows by ramification over a
   simple zero of each P_i. The affine ring is smooth: at most one
   generator vanishes at a point, with nonzero x derivative there.
   Thus a rational function regular off infinity is a polynomial in
   the basis prod y_i^e_i, 0<=e_i<m_i.

   Verify that the denominator has only simple finite zeros. By
   Liouville and trace an elementary primitive has an exact part
   regular off infinity, plus logarithms. The latter can have only
   simple poles as differentials. Let w_i=r_i deg(P_i)/m_i and w_0
   be strictly maximal. Expand the reciprocal in powers of the other
   A_i divided by A_0. In the character of A_j^k/A_0^(1+k), k<m_j,
   this term alone is leading: any term of this character uses at
   least k copies of A_j, and any extra factors lower the weight.
   The projected differential has a pole of order above one if
        E=deg(U)+1+k*w_j-(k+1)*w_0 > 0.
   Its polynomial primitive must then have weight E. If the lowest
   possible weight B in that character exceeds E we are done. If
   B=E>1 even the second Laurent coefficient can rule out a primitive.
   The latter test uses two radicals only, with the next occurrence
   in the character at least two steps lower in the expansion. */
#include "qfield.h"

enum { RAD=4, DEG=3, SUPPORT=108, ORBIT=216 };
typedef uint16_t Word;
typedef struct {
    int m,r,d;
    E a,q[DEG+1];
    Word v[DEG+1];
} Root;
typedef struct {
    Root root[RAD];
    E u[2],constant;
    int cnt,size,g,degree,n,p,c;
    Word norm[SUPPORT+1];
} Sum;
static int gcd(int a,int b) {
    while(b) { int t=a%b; a=b; b=t; }
    return a;
}
static int raise_mod(int a,int k,int p) {
    int v=1;
    for(;k;k>>=1,a=a*a%p) if(k&1) v=v*a%p;
    return v;
}
static int inv(int a,int p) { return raise_mod(a,p-2,p); }
static int residue(E v,int p) {
    if(op(v)!=NUM || !(den(v)%p)) return -1;
    return (num(v)%p+p)*inv(den(v)%p,p)%p;
}
static bool terms(Sum *s,E f,E x,E a) {
    tick();
    if(op(a)!=NUM || isint(a,0)) return false;
    int k=op(f);
    E u=left(f),v=right(f);
    if(k==NEG) return terms(s,u,x,neg(a));
    if(k==ADD || k==SUB)
        return terms(s,u,x,a) && terms(s,v,x,k==ADD?a:neg(a));
    if(k==MUL && op(u)==NUM) return terms(s,v,x,mul(a,u));
    if(k==MUL && op(v)==NUM) return terms(s,u,x,mul(a,v));
    if(k==DIV && op(v)==NUM && !isint(v,0)) return terms(s,u,x,divide(a,v));
    if(k==NUM) {
        s->constant=cas_add_mul(s->constant,a,f);
        return op(s->constant)==NUM;
    }
    if(s->cnt==RAD) return false;
    if(k==SQRT) v=rat(1,2);
    else if(k!=POW || op(v)!=NUM || den(v)<2 || den(v)>31 ||
            num(v)<1 || num(v)>=den(v)) return false;
    int order=polynomial_order(u,x);
    if(order<1 || order>DEG) return false;
    QFrac t;
    if(!qf_read(u,x,&t) || t.q.d || !t.p.d || t.p.d>DEG) return false;
    Root *r=&s->root[s->cnt++];
    r->m=den(v); r->r=num(v); r->a=a; r->d=t.p.d;
    memcpy(r->q,t.p.c,(r->d+1)*sizeof(E));
    s->size*=r->m;
    s->g=gcd(s->g,r->m);
    return true;
}
/* Distinguish a negative polynomial with a large common denominator
   even if a dense representation cannot be formed. */
static int cone(E f,E x) {
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==NUM) return (num(f)>0)-(num(f)<0);
    if(k==WIDE) return (num64(f)>0)-(num64(f)<0);
    if(k==NEG) return -cone(a,x);
    if(k==POW && a==x && cas_exact_den(b)==1 && num(b)>0 && !(num(b)&1))
        return 1;
    if(k!=MUL && k!=ADD && k!=SUB && k!=DIV) return 0;
    int l=cone(a,x),r=cone(b,x);
    if(k==ADD || k==SUB) return l==(k==ADD?r:-r)?l:0;
    return l*r;
}
static bool open_branch(Sum *s) {
    int plus=1,minus=1,origin=1;
    for(int i=0;i<s->cnt;i++) {
        Root *r=s->root+i;
        if(r->m&1) continue;
        bool positive=cas_exact_num(r->q[r->d])>0;
        plus&=positive;
        minus&=positive!=!!(r->d&1);
        origin&=cas_exact_num(r->q[0])>0;
    }
    return plus || minus || origin;
}
static bool principal(Sum *s) {
    Root *a=s->root;
    int m=a->m,u=a->r*a->d;
    for(int i=1;i<s->cnt;i++) {
        Root *b=s->root+i;
        int n=b->m,v=b->r*b->d,step=u*n-v*m;
        for(int j=0;j<n;j++) {
            int e=(1+s->degree)*m*n-u*n-step*j;
            if(e<=0) break;
            int ca=(m-(j+1)*a->r%m)%m,cb=j*b->r%n;
            int w=ca*a->d*n+cb*b->d*m;
            if(w>e) return true;
            if(e==w && e>m*n && s->cnt==2 && isint(s->constant,0) &&
               step>gcd(m,n)) {
                /* Compare E*W and (E-1)*K where W and K are the next
                   coefficients divided by the leading coefficients of
                   the integrand and of the sole possible exact term. */
                int p=s->p;
                int x=a->v[a->d-1]*inv(a->v[a->d],p)%p;
                int y=b->v[b->d-1]*inv(b->v[b->d],p)%p;
                int z=s->degree?residue(s->u[0],p):0;
                int h=residue(s->u[s->degree],p);
                if(z<0 || h<=0) continue;
                int t=z*inv(h,p)%p;
                int W=(m*n*t-((j+1)*a->r*n%p)*x+(j*b->r*m%p)*y)%p;
                int K=(ca*n*x+cb*m*y)%p;
                if((e*W-(e-m*n)*K)%p) return true;
            }
        }
    }
    return false;
}
static int degree(Word *a,int d) {
    while(d>=0 && !a[d]) d--;
    return d;
}
static int common(Word *a,int d,Word *b,int e,int p) {
    while((e=degree(b,e))>=0) {
        int h=inv(b[e],p);
        for(int i=d;i>=e;i--) if(a[i]) {
            int c=p-a[i]*h%p;
            for(int j=0;j<e;j++) a[i-e+j]=(a[i-e+j]+b[j]*c)%p;
        }
        Word *t=a; a=b; b=t;
        int k=d; d=e; e=(k<e?k+1:e)-1;
    }
    return d;
}
static int repeats(const Word *q,int d,int p) {
    Word a[SUPPORT+1],b[SUPPORT];
    memcpy(a,q,(d+1)*sizeof(Word));
    for(int i=1;i<=d;i++) b[i-1]=i*q[i]%p;
    return common(a,d,b,d-1,p);
}
static void product(Word *v,int d,const Word *u,int n,int p) {
    for(int i=d+n;i>=0;i--) {
        unsigned z=0;
        for(int j=i>d?i-d:0;j<=n && j<=i;j++) z+=(unsigned)v[i-j]*u[j];
        v[i]=z%p;
    }
}
static bool prepare(Sum *s,int p,bool cartier) {
    Word union_poly[DEG*RAD+1]={1};
    int d=0;
    s->p=p; s->c=residue(s->constant,p);
    if(s->c<0) return false;
    for(int i=0;i<s->cnt;i++) {
        Root *r=s->root+i;
        int c=residue(r->a,p);
        if(c<=0) return false;
        for(int j=0;j<=r->d;j++) {
            int v=residue(r->q[j],p);
            if(v<0) return false;
            r->v[j]=v;
        }
        if(!r->v[r->d]) return false;
        product(union_poly,d,r->v,r->d,p); d+=r->d;
    }
    if(!repeats(union_poly,d,p)) return true;
    /* The Cartier test below only needs an integral product field
       and an etale basis away from the branch locus. In the coprime
       two-summand case degrees prime to the orders guarantee both
       extensions are full by the valuations at infinity. This allows
       repeated factors in the P_i: the projected numerator still has
       only nonnegative powers and S is prime to both P_i. */
    if(!cartier || s->cnt!=2 || s->g!=1) return false;
    Root a=s->root[0],b=s->root[1];
    return gcd(a.m,a.d)==1 && gcd(b.m,b.d)==1 && !common(a.v,a.d,b.v,b.d,p);
}
/* For two summands, the conjugate product is up to scale the
   g-th power of A^l-(-B)^l, l=lcm(m,n), g=gcd(m,n). */
static bool pair_norm(Sum *s) {
    int p=s->p,l=s->size/s->g;
    Word b[SUPPORT+1]={0};
    for(int i=0;i<2;i++) {
        Root *r=s->root+i;
        Word *q=i?b:s->norm;
        q[0]=raise_mod(residue(r->a,p),l,p);
        int n=r->r*l/r->m;
        for(int j=0;j<n;j++) product(q,j*r->d,r->v,r->d,p);
    }
    for(int i=0;i<=s->n;i++) s->norm[i]=(s->norm[i]+(l&1?b[i]:p-b[i]))%p;
    return !repeats(s->norm,s->n,p);
}

/* Larger sums. Evaluate the full norm in n+1 fibres, interpolating
   by forward differences. Its degree n is exact by the unique
   leading weight. Newton sums of all M conjugates are read from
   M exp(c t) prod_i sum_{j>=0} A_i^(m_i*j) t^(m_i*j)/(m_i*j)!.
   Since p>M all these factorials are units. */
typedef struct { Word a[5][ORBIT+1]; } Newton;
static int norm_at(Sum *s,Newton *w,int x) {
    Word *v=w->a[0],*f=w->a[1],*invf=w->a[2],*q=w->a[3],*e=w->a[4];
    int p=s->p,n=s->size;
    v[0]=n;
    for(int j=1;j<=n;j++) v[j]=v[j-1]*s->c%p*f[j-1]%p*invf[j]%p;
    for(int i=0;i<s->cnt;i++) {
        Root *r=s->root+i;
        int t=0,m=r->m;
        for(int j=r->d;j>=0;j--) t=(x*t+r->v[j])%p;
        t=raise_mod(t,r->r,p)*raise_mod(residue(r->a,p),m,p)%p;
        int a=1;
        for(int j=m;j<=n;j+=m) {
            a=a*t%p; q[j]=a*invf[j]%p;
        }
        for(int j=n;j>=m;j--) {
            if(!(j&63)) tick();
            unsigned h=v[j];
            for(int k=m;k<=j;k+=m) h+=v[j-k]*q[k];
            v[j]=h%p;
        }
    }
    e[0]=1;
    for(int j=1;j<=n;j++) v[j]=v[j]*f[j]%p;
    for(int j=1;j<=n;j++) {
        if(!(j&31)) tick();
        unsigned h=0;
        for(int k=1;k<=j;k++) h+=e[j-k]*v[k];
        e[j]=(p-h%p)*f[j-1]%p*invf[j]%p;
    }
    return e[n];
}
static bool full_norm(Sum *s,Newton *w) {
    Word *f=w->a[1],*h=w->a[2],a[SUPPORT+1];
    int p=s->p,n=s->size,d=s->n;
    f[0]=1;
    for(int i=1;i<=n;i++) f[i]=f[i-1]*i%p;
    h[n]=inv(f[n],p);
    for(int i=n;i;i--) h[i-1]=h[i]*i%p;
    for(int i=0;i<=d;i++) a[i]=norm_at(s,w,i);
    for(int k=0;k<=d;k++) {
        s->norm[k]=a[0]*h[k]%p;
        for(int i=0;i<d-k;i++) a[i]=(a[i+1]+p-a[i])%p;
    }
    for(int i=d-1;i>=0;i--)
        for(int j=i;j<d;j++) s->norm[j]=(s->norm[j]+(p-i)*s->norm[j+1])%p;
    /* For c=0, simultaneous scaling by g-th roots of unity permutes
       zeros freely (at most one y_i can vanish). Thus every projected
       zero has multiplicity at least g. Attaining d/g distinct zeros
       in reduction proves that each finite zero is simple. */
    if(!s->norm[d]) return false;
    int excess=repeats(s->norm,d,p);
    if(excess==d-d/s->g) return true;
    /* All finite zeros specialize, since the leading coefficient
       remains a unit. A multiple zero on the curve would specialize
       to a multiple zero at a smooth point. At P_i=0 with r_i=1,
       y_i is a parameter and dD/dy_i=a_i is a unit, even if several
       different points happen to have this same x-coordinate. */
    bool unramified=true;
    for(int i=0;i<s->cnt;i++) {
        Root *r=s->root+i;
        if(r->r!=1) { unramified=false; continue; }
        if(r->d!=1) continue;
        int t=(p-r->v[0])*inv(r->v[1],p)%p;
        while(d>0) {
            for(int j=d;j>=1;j--) a[j-1]=(s->norm[j]+(j<d?t*a[j]:0))%p;
            if((s->norm[0]+t*a[0])%p) break;
            memcpy(s->norm,a,d*sizeof(Word));
            d--;
        }
    }
    if(!(d%s->g) && (!d || repeats(s->norm,d,p)==d-d/s->g)) return true;
    /* A single double zero is also harmless to the obstruction.
       If present in characteristic zero, it is unramified, and the
       exact primitive would have exactly one finite simple pole.
       Every character projection then has a pole there by Fourier
       inversion on the fibre. In particular its highest character
       grows at least as x^(sum (m_i-1) deg(P_i)/m_i - 1), exceeding
       the global upper bound max(0,deg U+1-w_0) in the cases below. */
    if(!unramified || s->g!=1 || excess!=1) return false;
    int low=-n,high=(1+s->degree)*n-s->n;
    for(int i=0;i<s->cnt;i++) {
        Root *r=s->root+i;
        low+=(r->m-1)*r->d*(n/r->m);
    }
    return low>0 && low>high;
}

/* Two summands and coprime orders. Projecting onto one character
   gives the single term U*A^(mn-1-k)*(-B)^k/S, up to a scalar,
   S=A^(mn)-(-B)^(mn). Rewrite this as T dx/(S*y_0^a*y_1^b).
   Choose only terms with at most simple poles at infinity; the
   finite poles are simple over S and absent over P_0 P_1.

   Apply the eventual Cartier test from risch_cartier.c. Here the
   splitting degree h of S alone suffices. At every root, a choice
   with A=-B is unique by coprimality, and all other lifts differ
   by roots of unity in the residue field since p=1 mod mn. The
   infinity chart has a single point when deg(P_i) is prime to m_i;
   alternatively our test requires regularity at infinity, so it
   contributes no marked points. Normalizing units over the splitting
   field works as in the one-generator case since the product basis
   is integral and etale off the branch locus, and stays independent
   on reduction. Thus C^d(C^h-1) must vanish on an elementary form.

   For p=1 mod mn, C extracts coefficients [x^(ip+p-1)] of T*G,
       G = S^(p-1) F,  F = P_0^(a(p-1)/m) P_1^(b(p-1)/n).
   The stable dimension bound is d=deg S+floor(a deg P0/m+b deg P1/n).
   To avoid allocating all p*d coefficients of G, use G=S(x^p)*F/S
   and keep a sliding window on the power series F/S. */
enum { ROWS=68, MAXP=1303, STEPS=1024 };
typedef struct {
    Word u[ROWS],v[ROWS],save[ROWS],ring[ROWS+1],matrix[];
} Cartier;
static void apply(Cartier *c,int d,int p) {
    tick();
    for(int i=0;i<d;i++) {
        unsigned z=0;
        for(int j=0;j<d;j++) z+=c->matrix[i*d+j]*c->u[j];
        c->v[i]=z%p;
    }
    memcpy(c->u,c->v,d*sizeof(Word));
}
static int period(Cartier *c,const Sum *s) {
    int d=s->n,p=s->p;
    const Word *q=s->norm;
    int h=inv(q[d],p);
    memset(c->u,0,sizeof c->u);
    c->u[0]=1;
    for(int j=0;j<d;j++) {
        for(int i=0;i<d;i++) c->matrix[i*d+j]=c->u[i];
        for(int i=0;i<p;i++) {
            if(!(i&31)) tick();
            int v=p-c->u[d-1]*h%p;
            for(int k=d-1;k>0;k--) c->u[k]=(c->u[k-1]+v*q[k])%p;
            c->u[0]=v*q[0]%p;
        }
    }
    memset(c->u,0,sizeof c->u);
    c->u[1]=1;
    memcpy(c->save,c->u,d*sizeof(Word));
    for(int i=1;i<=STEPS;i++) {
        apply(c,d,p);
        if(!memcmp(c->save,c->u,d*sizeof(Word))) return i;
    }
    return 0;
}
/* Build the coefficient matrix without a dense p-fold power.
   p>d, and F has degree <(d-s+1)*p. */
static void action(const Sum *s,Cartier *c,int d,const int *weights) {
    int p=s->p,n=s->n,h=inv(s->norm[0],p),t=0;
    Word *F=c->matrix+d*d;
    F[0]=1;
    for(int i=0;i<s->cnt;i++) {
        const Root *a=s->root+i;
        int w=weights[i]*((p-1)/a->m);
        for(int l=0;l<w;l++) {
            if(!(l&3)) tick();
            product(F,t,a->v,a->d,p); t+=a->d;
        }
    }
    memset(c->ring,0,sizeof c->ring);
    for(int i=0;i<d;i++) for(int l=0;l<p;l++) {
        if(!(l&31)) tick();
        int pos=i*p+l;
        unsigned z=0;
        for(int k=1;k<=n;k++) z+=c->ring[k]*s->norm[k];
        int v=((pos<=t?F[pos]:0)+p-z%p)*h%p;
        for(int k=n;k>1;k--) c->ring[k]=c->ring[k-1];
        c->ring[1]=v;
        if(l>=p-d) c->matrix[i*d+(p-1-l)]=v;
    }
    for(int i=d-1;i>=0;i--)
        for(int j=0;j<d;j++) {
            unsigned z=0;
            for(int k=0;k<=i && k<=n;k++) z+=c->matrix[(i-k)*d+j]*s->norm[k];
            c->matrix[i*d+j]=z%p;
        }
}
static bool cartier(Sum *s,int *fuel) {
    if(!s->norm[0] || s->n<2) return false;
    int p=s->p,n=s->n,M=s->size;
    Root *a=s->root,*b=a+1;
    int mem=scratch_mark();
    Cartier *c=scratch_try(sizeof(Cartier)+n*n*sizeof(Word));
    if(!c) return false;
    int h=period(c,s);
    scratch_release(mem);
    if(!h) return false;
    int attempts=0;
    for(int i=1;i<M && attempts<3;i++) {
        int u=(M-1-i)*a->r,v=i*b->r;
        int j=(a->m-u%a->m)%a->m,k=(b->m-v%b->m)%b->m;
        if(!j || !k) continue;
        int l=(u+j)/a->m,r=(v+k)/b->m;
        int D=j*a->d*b->m+k*b->d*a->m,d=n+D/M;
        int t=s->degree+l*a->d+r*b->d;
        if(!D || D<M || d>ROWS || t>=d || (t==d-1 && !(D%M))) continue;
        int len=(p-1)*D/M+1;
        int cost=p*d*d*3+len*len;
        if(cost>*fuel) return false;
        *fuel-=cost; attempts++;
        c=scratch_try(sizeof(Cartier)+(d*d+len)*sizeof(Word));
        if(!c) return false;
        action(s,c,d,(int[]){j,k});
        memset(c->u,0,sizeof c->u);
        int width=s->degree;
        for(int w=0;w<=width;w++) {
            int y=residue(s->u[w],p);
            if(y<0) { scratch_release(mem); return false; }
            c->u[w]=y;
        }
        for(int w=0;w<l;w++) { product(c->u,width,a->v,a->d,p); width+=a->d; }
        for(int w=0;w<r;w++) { product(c->u,width,b->v,b->d,p); width+=b->d; }
        for(int w=0;w<d;w++) apply(c,d,p);
        memcpy(c->save,c->u,d*sizeof(Word));
        for(int w=0;w<h;w++) apply(c,d,p);
        bool obstruction=memcmp(c->save,c->u,d*sizeof(Word))!=0;
        scratch_release(mem);
        if(obstruction) return true;
    }
    return false;
}
static bool modular(Sum *s) {
    if(s->g!=1 || s->n>ROWS) return false;
    int fuel=15500000;
    for(int p=s->size+1;p<=MAXP && fuel>0;p+=s->size) {
        if(p<=s->n+2*DEG+1) continue;
        int d=2;
        while(d*d<=p && p%d) d++;
        if(d*d<=p || !prepare(s,p,true) || !pair_norm(s)) continue;
        if(cartier(s,&fuel)) return true;
    }
    return false;
}

/* For a sum of more than two roots of linear polynomials use the
   same projection without constructing the product field. With
   Y=prod A_i^j_i, write S=prod D_sigma. The coefficient of z^(M-1)
   in prod(1-z D_sigma) * avg(Y_sigma/(1-z D_sigma)) is, up to sign,
   S*avg(Y/D). Use factorial-weighted convolutions exactly as for
   the norm, retaining exponents congruent to -j_i. */
static int numerator(Sum *s,Newton *w,int x,const int *weights) {
    Word *v=w->a[0],*f=w->a[1],*invf=w->a[2],*q=w->a[3],*e=w->a[4];
    int p=s->p,n=s->size;
    memset(v,0,n*sizeof(Word)); v[0]=1;
    for(int i=0;i<s->cnt;i++) {
        Root *r=s->root+i;
        int m=r->m,j=m-weights[i];
        int t=(r->v[0]+x*r->v[1])%p*raise_mod(residue(r->a,p),m,p)%p;
        int a=t;
        for(int l=j;l<n;l+=m) {
            q[l]=a*invf[l]%p; a=a*t%p;
        }
        for(int l=n-1;l>=0;l--) {
            unsigned h=0;
            for(int k=j;k<=l;k+=m) h+=v[l-k]*q[k];
            v[l]=h%p;
        }
    }
    unsigned val=0;
    for(int i=0;i<n;i++) val+=v[i]*f[i]%p*e[n-1-i];
    return val%p;
}
static bool mixed_prime(Sum *s,int p,int d,int D,const int *weights) {
    int M=s->size,n=s->n;
    if(!prepare(s,p,false)) return false;
    int len=(p-1)*D/M+1;
    Cartier *c=scratch_try(sizeof(Cartier)+(d*d+len)*sizeof(Word));
    if(!c) return false;
    int mem=scratch_mark();
    Newton *w=scratch_try(sizeof(Newton));
    if(!w) return false;
    Word *f=w->a[1],*h=w->a[2];
    f[0]=1;
    for(int i=1;i<=M;i++) f[i]=f[i-1]*i%p;
    h[M]=inv(f[M],p);
    for(int i=M;i;i--) h[i-1]=h[i]*i%p;
    for(int i=0;i<d;i++) {
        c->v[i]=norm_at(s,w,i);
        c->save[i]=numerator(s,w,i,weights);
    }
    for(int i=0;i<d;i++) {
        if(i<=n) s->norm[i]=c->v[0]*h[i]%p;
        c->ring[i]=c->save[0]*h[i]%p;
        for(int j=0;j<d-i-1;j++) {
            c->v[j]=(c->v[j+1]+p-c->v[j])%p;
            c->save[j]=(c->save[j+1]+p-c->save[j])%p;
        }
    }
    scratch_release(mem);
    for(int i=d-2;i>=0;i--) for(int j=i;j<d-1;j++) {
        if(j<n) s->norm[j]=(s->norm[j]+(p-i)*s->norm[j+1])%p;
        c->ring[j]=(c->ring[j]+(p-i)*c->ring[j+1])%p;
    }
    /* Square-free norm: each lifted zero is alone in its fibre and
       hence all its coordinates split with its x coordinate. Other
       lifts are obtained by roots of unity in the prime field. */
    if(!s->norm[n] || !s->norm[0] || repeats(s->norm,n,p)) return false;
    for(int i=0;i<s->cnt;i++) {
        Root *r=s->root+i;
        int t=(p-r->v[0])*inv(r->v[1],p)%p,y=0;
        for(int j=n;j>=0;j--) y=(t*y+s->norm[j])%p;
        if(!y) return false;
    }
    int period_len=period(c,s);
    if(!period_len) return false;
    memcpy(c->u,c->ring,d*sizeof(Word));
    action(s,c,d,weights);
    for(int i=0;i<d;i++) apply(c,d,p);
    memcpy(c->save,c->u,d*sizeof(Word));
    for(int i=0;i<period_len;i++) apply(c,d,p);
    return memcmp(c->save,c->u,d*sizeof(Word))!=0;
}
static bool mixed(Sum *s) {
    if(s->cnt<3 || s->size>100 || s->degree || s->g!=1 || !isint(s->constant,0)) return false;
    int M=s->size,weights[RAD],D=0,E=M-s->n;
    for(int i=0;i<s->cnt;i++) {
        Root *r=s->root+i;
        if(r->d!=1 || r->r!=1) return false;
        weights[i]=(r->m+1)/2;
        D+=weights[i]*(M/r->m);
        /* At least m_i-j_i factors are needed in this character. */
        if(i) E-=(r->m-weights[i])*(s->n-M/r->m);
    }
    int d=s->n+D/M;
    if(E>=0 || D<=M || d>ROWS || d>=M || s->n<2) return false;
    for(int p=M+1;p<411;p+=M) {
        int l=2;
        while(l*l<=p && p%l) l++;
        if(l*l<=p) continue;
        int mem=scratch_mark();
        bool proof=mixed_prime(s,p,d,D,weights);
        scratch_release(mem);
        if(proof) return true;
    }
    return false;
}
static bool obstruction(Sum *s) {
    bool pair=s->cnt==2 && isint(s->constant,0);
    if(!pair && s->size>ORBIT) return false;
    if(!isint(s->constant,0)) s->g=1;
    Root *v=s->root;
    for(int i=1;i<s->cnt;i++) {
        Root *r=v+i;
        if(r->d*r->r*v->m>v->d*v->r*r->m) {
            Root t=*v; *v=*r; *r=t;
        }
    }
    for(int i=1;i<s->cnt;i++) {
        Root *r=v+i;
        if(r->d*r->r*v->m==v->d*v->r*r->m) return false;
    }
    s->n=v->d*v->r*(s->size/v->m)/(pair?s->g:1);
    if(s->n>SUPPORT || !open_branch(s)) return false;
    static const int primes[]={251,241,239,233,229};
    for(unsigned i=0;i<sizeof primes/sizeof *primes;i++) {
        if(!prepare(s,primes[i],false)) continue;
        if(!principal(s)) break;
        if(pair) {
            if(pair_norm(s)) return true;
        } else {
            int mem=scratch_mark();
            Newton *w=scratch_try(sizeof(Newton));
            if(!w) return false;
            bool good=full_norm(s,w);
            scratch_release(mem);
            if(good) return true;
        }
    }
    return pair?modular(s):mixed(s);
}

E risch_rad622(E f,E x,bool *proved,bool *empty) {
    if(op(f)!=DIV) return 0;
    E a=left(f),b=right(f);
    if((op(b)==POW && cas_exact_den(right(b))>1 && !(den(right(b))&1))
        || op(b)==SQRT) {
        if(cone(left(b),x)<0) *empty=true;
        return 0;
    }
    if(op(b)!=ADD && op(b)!=SUB) return 0;
    if(!contains_kind(b,SQRT) && !contains_kind(b,POW)) return 0;
    int order=polynomial_order(a,x);
    if(order<0 || order>1) return 0;
    QFrac q;
    if(!qf_read(a,x,&q) || q.q.d || q.p.d>1 || qp_zero(&q.p)) return 0;
    Sum *s=scratch_try(sizeof(Sum));
    if(!s) return 0;
    *s=(Sum){.constant=integer(0),.size=1,.degree=q.p.d};
    memcpy(s->u,q.p.c,(q.p.d+1)*sizeof(E));
    if(terms(s,b,x,integer(1)) && s->cnt>=2) *proved=obstruction(s);
    return 0;
}

