/* A one-sided Cartier obstruction on a cyclic cover. P=prod F_r is
   square-free, F_r has local weight 0<r<m, Y=prod F_r^((m-r)/m).
   The caller supplies T=P Y'/Y. Put Z=P/Y, D=sum r deg F_r, so
       w=B dx/(S Z), Z^m=prod F_r^r, deg B<n=deg S+floor(D/m).
   The square-root case has m=2, F_1=P. Ignore all scalar factors.
   Divide m and the weights by their common gcd if necessary: this
   leaves D/m unchanged and gives a geometrically integral Kummer
   cover, since the reduced product is no proper power for a prime
   dividing the reduced m. No explicit field construction is needed.

   Require P*S square-free. Over F_r=0 the local order is at least
   (m-r)/gcd(m,r)-1 >= 0. At infinity it is at least
   (m(deg S-deg B-1)+D)/gcd(m,D)-1 >= -1. Hence the only possible
   poles are simple, over S or at infinity. Liouville and trace imply an
   elementary w is a sum of logarithmic derivatives: an exact term
   with a pole would have a pole of order >=2. Group the logarithmic
   coefficients in a Q-basis extending a basis of the residues, and
   clear denominators in each group. Products with divisor zero are
   constant. The resulting w=sum c_i dlog f_i is defined over the
   splitting field of the marked points. Indeed c_i are rational
   multiples of residues and each f_i has a divisor supported at those
   points. A function with this divisor is unique up to a constant and
   descends by linear algebra (prescribe zeros and pole bounds).

   Take p=1 mod m of good reduction and k such that S splits over
   F_(p^k). For e=m*k, F_(p^e) contains all m-th roots of nonzero
   elements of F_(p^k), by the geometric series for (p^e-1)/(p^k-1).
   Thus all marked points lift by Hensel to the unramified extension
   of degree e, including at infinity (use roots of the leading unit).
   Pick x=a with P(a) S(a) nonzero mod p, possible since p>deg PS.
   Each f_i scales to an integral power series unit at t=x-a. Indeed
   clear finite poles by a power of P*S, including enough P factors
   to express the result in the polynomial power basis of Z (integral
   and etale off P). Scale coefficients to be integral, one a unit.
   Its norm is nonzero mod p by geometric integrality, and has zeros
   only over P*S, hence is a unit at a. Use the reduced m above.

   For such a unit f/f(0)=prod(1-u_j t^j), the coefficient b_m of
   t^(m-1) dt in dlog f is -sum_(j|m) j u_j^(m/j). Consequently
       b_(m p^e) = b_m mod p^(1+v_p(m))
   by u_j^(p^e)=u_j mod p and the binomial theorem. Even if a c_i
   has a p denominator this forces C^k(C^e-1)w=0 mod p for all large
   k, where C is Cartier (select indices divisible by p and take p-th
   roots). This eventual condition avoids assuming that all unknown
   c_i are integral at a particular prime.

   Cartier on B takes [x^(p*i+p-1)] of B*S^(p-1)*prod F_r^(r(p-1)/m)
   by clearing (S Z)^p. This also holds locally at a by translation.
   The degree bound makes C an F_p-linear endomorphism in dimension
   n. Its kernels stabilize by n, so k=n suffices. A zero result
   proves nothing. */
#include "qfield.h"

enum { CAP=ROOT_DEG+1 };
/* Field elements fit in a byte. Each convolution accumulates at most
   2*CAP products of two residues, safely within signed 32 bits. */
static const uint8_t primes[]={5,7,11,13,17,19,23,29,31,37,41,43,47,53,
    59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,
    149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,
    233,239,241,251};
static int inv(int a,int p) {
    int b=1;
    for(int n=p-2;n;n>>=1,a=a*a%p) if(n&1) b=b*a%p;
    return b;
}
static bool read_mod(uint8_t *v,const QPoly *q,int p) {
    for(int i=0;i<=q->d;i++) {
        E a=q->c[i];
        if(op(a)!=NUM || den(a)%p==0) return false;
        v[i]=(num(a)%p+p)*inv(den(a)%p,p)%p;
    }
    return true;
}
static void product(uint8_t *v,int d,const uint8_t *u,int n,int p) {
    /* Descending order lets v be its own input. */
    for(int i=d+n;i>=0;i--) {
        if(!(i&63)) tick();
        int a=0;
        for(int j=i>d?i-d:0;j<=n && j<=i;j++) a+=v[i-j]*u[j];
        v[i]=a%p;
    }
}
/* Return deg gcd(v,b), and leave a positive-degree gcd in b.
   Both inputs have degree at most d, with deg b strictly smaller. */
static int divisor(const uint8_t *v,int d,uint8_t *out,int p) {
    uint8_t tmp[2*CAP],*a=tmp,*b=out;
    memcpy(a,v,d+1);
    int n=d;
    for(;;) {
        do n--; while(n>=0 && !b[n]);
        if(n<0) {
            if(a!=out) memcpy(out,a,d+1);
            return d;
        }
        if(!n) return 0;
        int h=inv(b[n],p);
        for(int i=d;i>=n;i--) {
            int c=(p-a[i]*h%p)%p;
            for(int j=0;j<n;j++) a[i-n+j]=(a[i-n+j]+c*b[j])%p;
        }
        d=n;
        uint8_t *t=a; a=b; b=t;
    }
}
/* Find a small extension in which S splits, without factoring S.
   x^(p^k)=x mod S iff every root is fixed by Frobenius^k. Columns
   of the Frobenius matrix are x^(p*j) mod S. */
static int period(const uint8_t *s,int d,int p) {
    if(d<2) return 1;
    uint8_t *matrix=scratch_try(d*d);
    if(!matrix) return 0;
    uint8_t a[CAP]={1},b[CAP];
    int h=inv(s[d],p);
    for(int j=0;j<d;j++) {
        tick();
        for(int i=0;i<d;i++) matrix[i*d+j]=a[i];
        if(j+1==d) break;
        for(int k=0;k<p;k++) {
            int c=p-a[d-1]*h%p;
            for(int i=d-1;i>=0;i--) a[i]=((i?a[i-1]:0)+c*s[i])%p;
        }
    }
    memset(a,0,d);
    a[1]=1;
    for(int k=1;k<=64;k++) {
        tick();
        bool fixed=true;
        for(int i=0;i<d;i++) {
            int c=0;
            for(int j=0;j<d;j++) c+=matrix[i*d+j]*a[j];
            b[i]=c%p;
            if(b[i]!=(i==1)) fixed=false;
        }
        if(fixed) return k;
        memcpy(a,b,d);
    }
    return 0;
}
/* Independent test for a single rational finite fibre, m=3,
   P square-free of degree 2 or 3, all weights equal. Here B is a
   nonzero constant, S is linear and a its root. Scale the smooth
   projective cubic to y^3=P(x)/P(a). The only poles are above a,
   with residues proportional to 1,zeta,zeta^2 in some order. By
   grouping logarithms over Q as above, applying the trace on Q(zeta)
   to these normalized residues gives a torsion divisor 3A-H, where
   A=(a,1), H the hyperplane section x=a. Its class is rational.

   For a good p=2 mod 3 cubing is bijective, including for the leading
   homogeneous coefficient. Thus the genus-one curve has p+1 points
   over F_p. With origin A this also counts its degree-zero classes.
   The prime-to-p part of a rational torsion order divides p+1: the
   reduction kernel is pro-p (the formal parameter filtration). Two
   such good primes p,p+6 force the order to divide 6, since each is
   coprime to the other's count and gcd(p+1,p+7)=6.

   If 6(3A-H) is principal, 18A is cut by a sextic. Modulo the cubic
   these sections are U+V*y+W*y^2 of degrees <=6,5,4 in x-a. They
   span by pole bounds at infinity and Riemann-Roch (18 independent
   sections). U cancels the first seven Taylor coefficients. The next
   eleven must have a nontrivial null vector in V,W. Full rank at any
   good prime proves full rank in characteristic zero. */
static int cubic(const QPoly *q,const QPoly *s,const QPoly *t,int p) {
    uint8_t u[4]={0},v[4],root[2];
    int d=q->d;
    if(!read_mod(u,q,p) || !u[d] || !read_mod(root,s,p) || !root[1]) return -1;
    for(int i=1;i<=d;i++) v[i-1]=i*u[i]%p;
    if(divisor(u,d,v,p) || !read_mod(v,t,p)) return -1;
    int k=3*v[d-1]*inv(d*u[d]%p,p)%p;
    if(k!=1 && k!=2) return -1;
    for(int i=1;i<=d;i++)
        if((k*i*u[i]-3*v[i-1])%p) return -1; /* Reject mixed weights. */
    int a=(p-root[0])*inv(root[1],p)%p;
    for(int j=0;j<3;j++) for(int i=2;i>=j;i--) u[i]=(u[i]+a*u[i+1])%p;
    if(!u[0]) return -1;
    int scale=inv(u[0],p),third=inv(3,p);
    uint8_t y[18]={1},w[18]={1},mat[11][11];
    for(int j=1;j<18;j++) {
        int c=0,b=0;
        for(int i=1;i<j;i++) {
            c+=y[i]*y[j-i];
            b+=w[i]*y[j-i];
        }
        y[j]=((j<4?u[j]*scale:0)+p-(b+c)%p)*third%p;
        w[j]=(2*y[j]+c)%p;
    }
    for(int i=0;i<11;i++) for(int j=0;j<11;j++)
        mat[i][j]=j<6?y[7+i-j]:w[13+i-j];
    for(int i=0;i<11;i++) {
        tick();
        int r=i;
        while(r<11 && !mat[r][i]) r++;
        if(r==11) return 0;
        int h=inv(mat[r][i],p);
        /* Discard the pivot row, replacing it by row i if needed. */
        for(int j=i+1;j<11;j++) {
            int row=j==r?i:j,c=p-mat[row][i]*h%p;
            for(int l=i+1;l<11;l++) mat[row][l]=(mat[row][l]+c*mat[r][l])%p;
        }
        if(r!=i) memcpy(mat[r],mat[i],11);
    }
    return 1;
}
static bool obstruction(const QPoly *b,const QPoly *s,const QPoly *q,
                        const QPoly *t,int m,int p) {
    int d=q->d,sdeg=s->d,total=d+sdeg;
    /* The branch and pole polynomials separately fit the coefficient
       table. Their modular product can be twice as long. */
    uint8_t base[2*CAP],roots[CAP],v[2*CAP]={0};
    uint8_t next[2*CAP],first[2*CAP],factor[2*CAP];
    if(!read_mod(base,q,p) || !read_mod(roots,s,p) || !read_mod(v,b,p)) return false;
    product(base,d,roots,sdeg,p);
    if(!base[total]) return false;
    for(int j=1;j<=total;j++) factor[j-1]=j*base[j]%p;
    if(divisor(base,total,factor,p)) return false;
    int mem=scratch_mark();
    int e=m*period(roots,sdeg,p);
    scratch_release(mem);
    if(!e) return false;
    if(!read_mod(base,q,p) || (t && !read_mod(next,t,p))) return false;
    uint8_t *g=scratch_try(total*(p-1)+1);
    if(!g) return false;
    g[0]=1;
    int len=0,count=0;
    /* At a root of F_r, m*T/P'=m-r. Since p>m and P remains
       square-free, these gcds recover exactly the characteristic-zero
       weight groups up to units. Scaling any group only multiplies C
       by an m-th root of unity, leaving the test unchanged. */
    for(int r=1;r<m;r++) {
        for(int j=0;j<d;j++)
            factor[j]=t?((m-r)*(j+1)*base[j+1]+m*(p-next[j]))%p:0;
        int h=divisor(base,d,factor,p);
        if(!h) continue;
        count+=h;
        if(count>d) return false;
        for(int k=r*(p-1)/m;k>0;k--,len+=h) product(g,len,factor,h,p);
        if(count==d) break;
    }
    if(count!=d) return false;
    int n=sdeg+len/(p-1);
    if(n<1 || n>2*ROOT_DEG || b->d>=n) return false;
    if(sdeg) for(int k=1;k<p;k++,len+=sdeg) product(g,len,roots,sdeg,p);
    for(int k=0;k<n+e;k++) {
        tick();
        if(k==n) memcpy(first,v,n);
        for(int i=0;i<n;i++) {
            int h=(i+1)*p-1,c=0;
            for(int j=h>len?h-len:0;j<n;j++) c+=g[h-j]*v[j];
            next[i]=c%p;
        }
        memcpy(v,next,n);
        if(k>=n && !memcmp(v,first,n)) return e%(k+1-n)!=0;
    }
    return true;
}
bool risch_cartier_kummer(const QPoly *b,const QPoly *s,const QPoly *q,
                          const QPoly *t,int m) {
    if(m<2 || q->d<1 || q->d+s->d>2*ROOT_DEG || b->d>=q->d+s->d ||
       (t?t->d!=q->d-1:m!=2)) return false;
    bool test=m==3 && s->d==1 && !b->d && !qp_zero(b) && (q->d==2 || q->d==3);
    int last=0,full=0,bounded=0;
    int mem=scratch_mark();
    for(size_t k=0;k<sizeof primes;k++) {
        int p=primes[k];
        if((m==2 && p>43) || (m<7 && p>127)) break;
        if(test && p%3==2) {
            int ok=cubic(q,s,t,p);
            if(ok>=0) {
                bounded|=(p-last==6);
                last=p;
                full|=ok;
                if(bounded && full) return true;
            }
        }
        if(p<=q->d+s->d || (p-1)%m) continue;
        bool proof=obstruction(b,s,q,t,m,p);
        scratch_release(mem);
        if(proof) return true;
    }
    return false;
}
bool risch_cartier(const QPoly *b,const QPoly *s,const QPoly *q) {
    return q->d>=3 && b->d<q->d/2+s->d && risch_cartier_kummer(b,s,q,NULL,2);
}

/* Cartier on the smooth nested cover y^2=P, Y^m=A+B*y=G.
   W=(C+D*y) dx/(S*y*Y^(m-j)) has only simple poles over S and at
   infinity. As for the cyclic test above, after n iterations a
   logarithmic sum must be fixed by C^e. At infinity use x=t^-2 and
   first lift the leading unit of y, then that of Y. Over a root of
   S do the same with their constant terms. The marked points split
   over the unramified extension of degree e=2*m*period(S). This
   includes the roots of unity since p=1 mod m. Smooth affine good
   reduction follows from square-free P and Norm(G), the latter with
   a simple zero guaranteeing geometric integrality. At an unmarked
   x=a avoiding P, Norm(G), S the power basis {1,y}*{1,Y,...,Y^(m-1)}
   is etale. Clearing finite poles and scaling the coefficients
   therefore gives the same unit argument as for the cyclic cover.

   Write H=G^((m-j)(p-1)/m)*S^(p-1)=H0+H1*y. Multiply by P^((p-1)/2)
   to move the denominator outside Cartier as a p-th power. The
   coefficient of y then already contains y^p. Apply the ordinary
   x^(p*i+p-1) extraction to the two resulting polynomial components.
   Use the basis bound supplied by the infinity reduction. */
typedef struct {
    const QPoly *p,*a,*b,*norm,*s,*w,*marked,*den;
    int m,j,n0,n1,shared;
} Nested;
static bool good_pair(const QPoly *f,const uint8_t *s,int d,int p) {
    uint8_t a[2*CAP],t[2*CAP];
    int n=f->d+d;
    if(n>2*ROOT_DEG || !read_mod(a,f,p)) return false;
    product(a,f->d,s,d,p);
    if(!a[n]) return false;
    for(int i=1;i<=n;i++) t[i-1]=i*a[i]%p;
    return !divisor(a,n,t,p);
}
static int conv(const uint8_t *a,int m,const uint8_t *b,int n,int i) {
    int v=0;
    for(int j=i>m?i-m:0;j<=n && j<=i;j++) v+=a[i-j]*b[j];
    return v;
}
static bool nested_prime(const Nested *k,int p,int *attempts) {
    int d=k->p->d,s=k->s->d,n=k->n0+k->n1;
    uint8_t roots[CAP],P[CAP],A[CAP],B[CAP],BP[CAP];
    if(!read_mod(roots,k->s,p) || !roots[s] || !read_mod(P,k->p,p) ||
       !read_mod(A,k->a,p) || !read_mod(B,k->b,p)) return false;
    uint8_t D[CAP];
    int dden=k->den?k->den->d:0;
    if(dden && (!read_mod(D,k->den,p) || !D[dden])) return false;
    int e,mem=scratch_mark();
    if(k->shared) {
        /* If S divides one square-free branch polynomial over Q,
           checking that polynomial alone preserves the incidences.
           Require the other to stay disjoint. Regular differentials
           outside S and infinity need no other marked points. */
        const uint8_t one[]={1};
        if(!good_pair(k->p,k->shared==1?one:roots,k->shared==1?0:s,p) ||
           !good_pair(k->norm,k->shared==2?one:roots,k->shared==2?0:s,p)) return false;
        e=2*k->m*period(roots,s,p);
    } else if(k->marked) {
        uint8_t set[CAP],unit[]={1};
        int h=k->marked->d;
        if(!P[d] || !read_mod(BP,k->norm,p) || !BP[k->norm->d] ||
           !read_mod(set,k->marked,p) || !good_pair(k->marked,unit,0,p)) return false;
        e=2*k->m*period(set,h,p);
    } else {
        if(!good_pair(k->p,roots,s,p) || !good_pair(k->norm,roots,s,p)) return false;
        e=2*k->m*period(roots,s,p);
    }
    /* The period matrix is no longer needed by the coefficient
       convolution or by iteration of the reduced differential. */
    scratch_release(mem);
    if(!e || e>512) return false;
    int a=k->a->d,b=k->b->d;
    if(b+d>ROOT_DEG) return false;
    memcpy(BP,B,b+1); product(BP,b,P,d,p);
    int r=(p-1)/k->m*(k->m-k->j),half=(p-1)/2;
    int width=a>b+d?a:b+d,top=width*r+s*(p-1)+dden*(p-1-r);
    int cap=top+d*(half+1)+1;
    uint8_t *h=scratch_try(2*cap+n*n);
    if(!h) return false;
    uint8_t *u=h+cap,*mat=u+cap;
    int len=0;
    h[0]=1;
    for(int l=0;l<r;l++,len+=width) {
        for(int i=len+width;i>=0;i--) {
            if(!(i&63)) tick();
            int x=conv(h,len,A,a,i)+conv(u,len,BP,b+d,i);
            int y=conv(h,len,B,b,i)+conv(u,len,A,a,i);
            h[i]=x%p; u[i]=y%p;
        }
    }
    /* For Y^m=G/D take Z=G/Y^j. The extra factor in Z^(p-1)
       is D^(j*(p-1)/m). Keeping it separate avoids forming D^(m-1)
       over Q and retains the original branch at every zero of D. */
    if(dden) for(int i=r+1;i<p;i++,len+=dden) {
        product(h,len,D,dden,p);
        product(u,len,D,dden,p);
    }
    if(s) for(int i=1;i<p;i++,len+=s) {
        product(h,len,roots,s,p);
        product(u,len,roots,s,p);
    }
    /* Populate the lower block before multiplying by powers of P.
       Its coefficients are then dead, so the upper block can use
       the same two buffers without changing the matrix ordering. */
    for(int part=1;part>=0;part--) {
        if(!part) {
            for(int i=0;i<half;i++,len+=d) {
                product(h,len,P,d,p); product(u,len,P,d,p);
            }
            product(u,len,P,d,p);
        }
        int lo=part?k->n0:0,hi=part?n:k->n0;
        for(int i=lo;i<hi;i++) for(int j=0;j<n;j++) {
            int jx=j<k->n0?j:j-k->n0;
            int m=p*(i-lo+1)-1-jx;
            uint8_t *g=(j<k->n0)==part?u:h;
            mat[n*i+j]=m>=0 && m<cap?g[m]:0;
        }
    }
    uint8_t first[2*CAP],w[2*CAP]={0},z[2*CAP];
    if(!read_mod(w,k->w,p) || (k->n1 && !read_mod(w+k->n0,k->w+1,p)))
        return false;
    (*attempts)++;
    for(int l=0;l<n+e;l++) {
        tick();
        if(l==n) memcpy(first,w,n);
        for(int i=0;i<n;i++) {
            int f=0;
            for(int j=0;j<n;j++) f+=mat[i*n+j]*w[j];
            z[i]=f%p;
        }
        memcpy(w,z,n);
        if(l>=n && !memcmp(first,w,n)) return e%(l+1-n)!=0;
    }
    return true;
}
/* Work on the normalization, including a multiple zero of Norm(G)
   or a pole over a branch point. Mark all finite zeros of P, N and
   the actual denominator L. Retain a prime only if their union has
   distinct reduction and all three leading coefficients stay units.
   Then every multiplicity is preserved. An order of G contributes to
   the order of N at its image by addition. Thus gcd(m, orders of N)=1
   prevents G being a proper q-th power for any prime q dividing m,
   in both characteristics. The same check for P excludes squares.

   To split the points above a marked x use x-a=t^2 (or x=t^-2 at
   infinity). Extract the leading power of t in P before taking its
   square root. For G, the two conjugate leading coefficients multiply
   to the leading unit of N, so both are units as well. Hensel lifting
   again needs at most 2*m*period(marked) unramified degrees.

   The input may now include arbitrary higher poles. In Liouville's
   decomposition the exact part dF has poles only at marked points
   or infinity and descends by trace. Clear poles away from the etale
   locus as above; F has bounded p-denominators in the local power
   series at x=a off the marked set. Its derivative coefficient at
   t^(r*p^k-1) tends to zero modulo p for large k, because it contains
   r*p^k. The same eventual Cartier condition is therefore necessary. */
static int igcd(int x,int y) {
    while(y) { int t=x%y; x=y; y=t; }
    return x;
}
static bool mark_factors(QPoly *set,const QPoly *f,int m,int j) {
    int saved=mark(),order=m;
    if(!f->d) return m==1;
    QPoly h,r,g=*f;
    int previous=0;
    for(int i=1;g.d;i++) {
        tick();
        if(!qp_deriv(&h,&g) || !qp_gcd(&h,&g,&h)) return false;
        int count=g.d-h.d;
        if(i==1 && set) {
            QPoly shared;
            if(!qp_div(&r,&g,&h) || !qp_gcd(&shared,&r,set) ||
               !qp_div(&r,&r,&shared) || !qp_mul(set,set,&r)) return false;
        } else if(count<previous) {
            if(j && !(j*(i-1)%order)) return false;
            m=igcd(m,i-1);
        }
        /* Only the next gcd and the square-free marked set remain.
           Do not hold intermediate products across multiplicities. */
        CasRange live[]={{h.c,h.d+1},{set?set->c:NULL,set?set->d+1:0}};
        cas_retain_ranges(saved,live,2);
        /* count = number of roots of multiplicity at least i. */
        if(m==1 && !j) return true;
        if(!h.d) return (!j || j*i%order) && igcd(m,i)==1;
        previous=count;
        g=h;
    }
    return false;
}
bool risch_nested_orders(const QPoly *n,int m,int j) {
    return mark_factors(NULL,n,m,j);
}
bool risch_nested_cartier(const QPoly *p,const QPoly *a,const QPoly *b,
                          const QPoly *norm,const QPoly *s,const QPoly *w,
                          int m,int j,int n0,int n1,bool singular,const QPoly *den) {
    QPoly set;
    Nested k={p,a,b,norm,s,w,NULL,den,m,j,n0,n1,0};
    if(n0<1 || n0>CAP || n1<0 || n1>CAP || !norm->d || !p->d || j<=0 || j>=m ||
       w->d>=n0 || (!qp_zero(w+1) && w[1].d>=n1)) return false;
    /* With P and Norm(G) square-free, dx/y is regular on the
       affine base. Each zero of G is simple and the ramification of
       Y^m=G cancels the apparent pole Y^(j-m) dx/y. Thus all finite
       poles lie over S even for exact parts with higher poles.
       This also handles deg(P*Norm(G)) above the dense limit. */
    if(singular && !den && s->d && p->d+norm->d>ROOT_DEG)
        k.shared=qp_div(&set,p,s)?1:qp_div(&set,norm,s)?2:0;
    if(singular && !k.shared) {
        qp_set(&set,integer(1));
        if(!mark_factors(&set,p,2,0) || !mark_factors(&set,norm,m,0) ||
           !mark_factors(&set,s,1,0)) return false;
        if(den) {
            /* A simple zero of Norm(G) away from D gives an order-one
               place of G/D. Good reduction preserves that witness. */
            QPoly g;
            if(!mark_factors(&set,den,1,0) || !squarefree_mod(norm->c,norm->d) ||
               !qp_gcd(&g,norm,den) || g.d==norm->d) return false;
        }
        k.marked=&set;
    }
    int mem=scratch_mark(),attempts=0;
    for(size_t i=0;i<sizeof primes && attempts<8;i++) {
        int q=primes[i];
        if((q-1)%m || q<=p->d+norm->d+s->d+(den?den->d:0)) continue;
        bool proof=nested_prime(&k,q,&attempts);
        scratch_release(mem);
        if(proof) return true;
    }
    return false;
}
