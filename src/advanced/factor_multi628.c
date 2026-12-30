/* Bounded multivariate Hensel lift over small prime fields.
   Write P(a+bt+Y) with deg_t P equal to the total degree. Any
   factor can then be made monic in t, even if its leading coefficient
   in every original variable is a polynomial. At Y=0, split into
   coprime factors A0,B0. For every multi-index alpha in graded order

     B0 A_alpha + A0 B_alpha = P_alpha - sum A_beta B_(alpha-beta)

   where the sum omits beta=0 and alpha. One inverse matrix serves
   all orders. Stop at the total degree of A, set t=0 and undo the
   shift. A small modular image is only a proposal for exact division
   of P over Q. No modular quotient is ever returned. */
#include "factor_multi628.h"

enum { D=14, MAX_ROWS=768, P=251, Q=241, HINTS=6, TERMS=16 };
extern int cas_section628(const int *,int,int,int *,int *);
typedef struct {
    int n;
    uint32_t key[TERMS];
    uint8_t c[TERMS];
} Image;
typedef struct {
    int p,n,rows,budget,used;
    Image hints[HINTS];
    int f[D+1],end[D],section[D+1];
    uint8_t a[N],b[N],coeff[LIMIT],matrix[D][2*D];
    uint8_t bin[D+1][D+1];
    unsigned width;
    uint32_t masks[1<<N];
    uint8_t bound[1<<N];
    /* A row only needs deg(P) residues. Keep the aligned key array
       separate so short rows need no padding. */
    uint32_t *key;
    uint8_t *ab;
} Lift;
static int residue(int x,int p) {
    x%=p;
    return x<0?x+p:x;
}
static int inv(int x,int p) {
    int y=1;
    for(int k=p-2;k;k>>=1,x=x*x%p) if(k&1) y=y*x%p;
    return y;
}
static uint32_t unit(int i) { return (1u<<28)+(1u<<(24-4*i)); }
static int digit(uint32_t k,int i) { return (k>>(24-4*i))&15; }

/* Coefficients in Y computed directly from sparse terms. */
static bool projection(Lift *v,Field *s,uint32_t key,uint8_t *f) {
    int p=v->p;
    tick();
    if((v->budget-=s->p.n)<0) return false;
    memset(f,0,D+1);
    for(int j=0;j<s->p.n;j++) {
        uint32_t k=s->p.t[j].key;
        if(k<key) break;
        int c=v->coeff[j];
        for(int i=0;i<s->n && c;i++)
            c=c*v->bin[digit(k,i)][digit(key,i)]%p;
        if(!c) continue;
        int t[D+1]={c},d=0;
        for(int i=0;i<s->n;i++) {
            int e=digit(k-key,i);
            while(e--) {
                d++;
                for(int l=d;l>0;l--)
                    t[l]=(t[l]*v->a[i]+t[l-1]*v->b[i])%p;
                t[0]=t[0]*v->a[i]%p;
            }
        }
        for(int i=0;i<=d;i++) f[i]=(f[i]+t[i])%p;
    }
    return true;
}
static unsigned size(int n,int d) {
    int h=1;
    for(int i=1;i<=d;i++) h=h*(n+i)/i;
    return h;
}
/* For every subset of the variables, degrees add in a product.
   No coefficient of a factor or a directional derivative can exceed
   that degree of the input, even after affine translation. Removing
   those rows leaves a downward closed set of multi-indices.
   Base 16 is 1 modulo 15 and total degree never exceeds 14. */
static void bounds(Lift *v,Field *s) {
    v->width=0;
    for(int m=1;m<(1<<s->n);m++) {
        tick();
        uint32_t mask=0;
        for(int i=0;i<s->n;i++) if(m>>i&1) mask|=15u<<(24-4*i);
        int b=0;
        for(int j=0;j<s->p.n && b<v->n/2;j++) {
            int d=(s->p.t[j].key&mask)%15;
            if(d>b) b=d;
        }
        if(b<v->n/2) {
            v->masks[v->width]=mask;
            v->bound[v->width++]=b;
        }
    }
}
/* Successive rows multiply the preceding degree by each variable
   exactly once, excluding duplicate monomials. */
static bool rows(Lift *v,Field *s,int d,int cap) {
    int begin=0;
    v->rows=1;
    v->key[0]=0;
    for(int k=1;k<=d;k++) {
        tick();
        int end=v->rows;
        for(int i=s->n-1;i>=0;i--)
            for(int j=begin;j<end;j++) {
                uint32_t key=v->key[j]+unit(i);
                if((v->key[j] & 0x0fffffffu) >= (1u<<(28-4*i))) break;
                unsigned l=0;
                while(l<v->width && (v->masks[l]&key)%15<=v->bound[l]) l++;
                if(l<v->width) continue;
                if(v->rows==cap) return false;
                v->key[v->rows++]=key;
            }
        begin=end;
    }
    return true;
}
static bool invert(Lift *v,int n,int d,const int *a,const int *b) {
    int p=v->p;
    uint8_t (*m)[2*D]=v->matrix;
    memset(v->matrix,0,sizeof v->matrix);
    for(int i=0;i<n;i++) {
        m[i][n+i]=1;
        if(i<d) for(int j=0;j<=n-d;j++) m[i+j][i]=b[j];
        else for(int j=0;j<=d;j++) m[i-d+j][i]=a[j];
    }
    for(int i=0;i<n;i++) {
        int r=i;
        while(r<n && !m[r][i]) r++;
        if(r==n) return false;
        int u=inv(m[r][i],p);
        for(int j=i;j<2*n;j++) {
            int x=m[r][j];
            m[r][j]=m[i][j];
            m[i][j]=x*u%p;
        }
        for(int j=0;j<n;j++) if(j!=i && m[j][i]) {
            int x=p-m[j][i];
            for(int k=i;k<2*n;k++) m[j][k]=(m[j][k]+x*m[i][k])%p;
        }
    }
    return true;
}
/* Quotient of univariate polynomials, divisor monic. */
static bool divide_section(int *f,int n,const int *a,int d,int p) {
    for(int i=n;i>=d;i--) {
        int q=p-f[i];
        for(int j=0;j<d;j++) f[i-d+j]=(f[i-d+j]+q*a[j])%p;
    }
    for(int i=0;i<d;i++) if(f[i]) return false;
    memmove(f,f+d,(n-d+1)*sizeof *f);
    return true;
}
static bool lift(Lift *v,Field *s,int *a,int d) {
    int p=v->p,n=v->n;
    int b[D+1],scale[D+1];
    memcpy(b,v->section,sizeof b);
    /* A factor of multiplicity m is simple in D_t^(m-1) P, since
       deg_t A is preserved on the line and p exceeds the degree. */
    int m=0;
    while(n-m*d>=d && divide_section(b,n-m*d,a,d,p)) m++;
    if(!m) return false;
    m--;
    n-=m;
    for(int i=0;i<=n;i++) {
        scale[i]=v->bin[i+m][m];
        b[i]=scale[i]*v->section[i+m]%p;
    }
    if(!divide_section(b,n,a,d,p) || !invert(v,n,d,a,b)) return false;
    uint8_t (*ab)[v->n]=(void *)v->ab;
    ab[0][0]=a[0];
    for(int k=1;k<v->rows;k++) {
        tick();
        if((v->budget-=k+n)<0) return false;
        uint8_t *r=ab[k];
        int rhs[D],h=v->key[k]>>28;
        uint8_t f[D+1];
        if(!projection(v,s,v->key[k],f)) return false;
        for(int i=0;i<n;i++) rhs[i]=f[i+m]*scale[i];
        for(int i=1,j=k-1;i<k && j>0;i++) {
            uint32_t target=v->key[k]-v->key[i];
            while(j>0 && v->key[j]>target) j--;
            if(j<=0 || v->key[j]!=target) continue;
            for(int u=0;u<d;u++) if(ab[i][u])
                for(int w=0;w<n-d;w++)
                    rhs[u+w]-=ab[i][u]*ab[j][d+w];
        }
        for(int i=0;i<n;i++) rhs[i]=residue(rhs[i],p);
        for(int i=0;i<n;i++) {
            int y=0;
            for(int j=0;j<n;j++) y+=v->matrix[i][j+n]*rhs[j];
            r[i]=y%p;
            if(i+h>(i<d?d:n) && r[i]) return false;
        }
    }
    return true;
}

/* A small coefficient representative need not be unique modulo a
   single prime. Match sparse candidates on their leading monomial,
   then reconstruct on the combined modulus when available. Even a
   false match can only nominate an exact divisor for verification. */
static bool verify(Field *s,const uint16_t *a,int p) {
    int best=1<<25,scale=0;
    for(int i=1;i<=p/2 && i<=2048 && i*i<best;i++) {
        if(!(i&63)) tick();
        if(p==P*Q && (!(i%P) || !(i%Q))) continue;
        int norm=0;
        for(int j=0;j<s->count && norm<best;j++) {
            int x=a[j]*i%p;
            if(x>p/2) x-=p;
            norm+=x*x;
        }
        if(norm<best) { best=norm; scale=i; }
    }
    if(!scale) return false;
    int saved=mark();
    for(int i=0;i<s->count;i++) {
        int c=a[i]*scale%p;
        s->divisor[i].c=integer(c>p/2?c-p:c);
    }
    if(cas_div_multi620(s) && s->q.t[0].key) return true;
    rewind_pool(saved);
    return false;
}
static bool check(Lift *v,Field *s) {
    uint16_t a[64];
    int p=v->p,n=s->count,base=inv(s->divisor[0].c,p);
    for(int j=0;j<n;j++) a[j]=s->divisor[j].c*base%p;
    if(verify(s,a,p)) return true;
    if(n>TERMS || s->work<=0) return false;
    if(p==P && v->used<HINTS) {
        Image *h=v->hints+v->used++;
        h->n=n;
        for(int j=0;j<n;j++) {
            h->key[j]=s->divisor[j].key;
            h->c[j]=a[j];
        }
    } else if(p==Q) {
        int u=inv(P%Q,Q);
        uint32_t key[TERMS];
        for(int j=0;j<n;j++) key[j]=s->divisor[j].key;
        for(int i=0;i<v->used && s->work>0;i++) {
            Image *h=v->hints+i;
            if(h->key[0]!=key[0]) continue;
            /* Terms divisible by one prime vanish in just that image.
               Merge the ordered supports, filling those slots with 0. */
            uint16_t c[2*TERMS];
            int j=0,k=0;
            s->count=0;
            while(j<n || k<h->n) {
                uint32_t x=j<n?key[j]:0,y=k<h->n?h->key[k]:0;
                int q0=j<n && x>=y?a[j++]:0;
                int p0=k<h->n && y>=x?h->c[k++]:0;
                s->divisor[s->count].key=x>y?x:y;
                c[s->count++]=p0+P*residue((q0-p0)*u,Q);
            }
            if(verify(s,c,P*Q)) return true;
        }
    }
    return false;
}

/* Translate A(Y,0) back in place. Each axis changes only terms
   earlier in the graded order, already visited on that axis. */
static bool recover(Lift *v,Field *s) {
    int p=v->p;
    uint8_t (*ab)[v->n]=(void *)v->ab;
    for(int i=0;i<s->n;i++) for(int j=1;j<v->rows;j++) {
        int e=digit(v->key[j],i),c=ab[j][0];
        for(int k=1;k<=e && c;k++) {
            uint32_t key=v->key[j]-k*unit(i);
            int l=0,h=j;
            while(l<h) {
                int m=(l+h)/2;
                if(v->key[m]<key) l=m+1; else h=m;
            }
            c=c*(p-v->a[i])%p;
            ab[l][0]=(ab[l][0]+c*v->bin[e][k])%p;
        }
    }
    s->count=0;
    for(int j=v->rows-1;j>=0;j--) if(ab[j][0]) {
        if(s->count>=64) return false;
        s->divisor[s->count++]=(Term){v->key[j],ab[j][0]};
    }
    if(!s->count || !s->divisor[0].key) return false;
    return check(v,s);
}
static bool subsets(Lift *v,Field *s,int d,int count,int cap) {
    int p=v->p;
    if(!rows(v,s,d,cap)) return false;
    for(int mask=1;mask<(1<<count);mask++) {
        if(!(mask&63)) tick();
        if((v->budget-=count)<0 || s->work<0) return false;
        int n=0;
        for(int i=0;i<count;i++) if(mask>>i&1) n+=v->end[i]-(i?v->end[i-1]:0);
        if(n!=d) continue;
        int a[D+1]={1};
        n=0;
        for(int i=0;i<count;i++) if(mask>>i&1) {
            int start=i?v->end[i-1]:0,deg=v->end[i]-start;
            for(int j=n;j>=0;j--) {
                int t=a[j]; a[j]=0;
                a[j+deg]=(a[j+deg]+t)%p;
                for(int k=0;k<deg;k++) a[j+k]=(a[j+k]+t*v->f[start+k])%p;
            }
            n+=deg;
        }
        if(lift(v,s,a,d) && recover(v,s)) return true;
    }
    return false;
}
static bool attempt(Lift *v,Field *s,int seed) {
    int p=v->p;
    /* Vary the direction with the axis too. Setting b_i up to a
       fixed affine function of a_i forces every sampled line through
       the diagonal, where distinct homogeneous factors can meet. */
    for(int i=0;i<s->n;i++) {
        seed=(seed*89+41)%p; v->a[i]=seed;
        seed=(seed*53+17+i*i)%p; v->b[i]=seed;
    }
    for(int i=0;i<s->p.n;i++) {
        E c=s->p.t[i].c;
        int q=den(c)%p;
        if(!q) return false;
        v->coeff[i]=residue(num(c),p)*inv(q,p)%p;
    }
    memset(v->bin,0,sizeof v->bin);
    for(int i=0;i<=v->n;i++) {
        v->bin[i][0]=1;
        for(int j=1;j<=i;j++) v->bin[i][j]=(v->bin[i-1][j]+v->bin[i-1][j-1])%p;
    }
    uint8_t f[D+1];
    if(!projection(v,s,0,f) || !f[v->n]) return false;
    for(int i=0;i<=v->n;i++) v->section[i]=f[i];
    int count=cas_section628(v->section,v->n,p,v->f,v->end);
    if(!count) return false;
    unsigned degrees=1;
    for(int i=0;i<count;i++) degrees|=degrees<<(v->end[i]-(i?v->end[i-1]:0));
    for(int d=1;d<=v->n/2 && v->budget>0;d++) {
        if(!(degrees>>d&1)) continue;
        if(scratch_available()<1500) break;
        unsigned cap=size(s->n,d);
        unsigned bytes=sizeof(uint32_t)+v->n;
        unsigned room=(scratch_available()-1500)/bytes;
        if(cap>MAX_ROWS) cap=MAX_ROWS;
        if(cap>room) cap=room;
        if(!cap) break;
        int mem=scratch_mark();
        v->key=scratch_try(cap*bytes);
        if(!v->key) return false;
        v->ab=(uint8_t *)(v->key+cap);
        bool ok=subsets(v,s,d,count,cap);
        scratch_release(mem);
        if(ok) return true;
    }
    return false;
}
bool cas_lift_multi628(Field *s) {
    if(s->work<=0 || scratch_available()<sizeof(Lift)+2300) return false;
    int mem=scratch_mark();
    Lift *v=scratch_try(sizeof *v);
    if(!v) return false;
    v->n=s->p.t[0].key>>28;
    bounds(v,s);
    v->used=0;
    v->p=P;
    v->budget=440000;
    bool ok=attempt(v,s,3);
    if(!ok && s->work>0) {
        v->p=Q;
        v->budget=320000;
        ok=attempt(v,s,19);
    }
    scratch_release(mem);
    return ok;
}
