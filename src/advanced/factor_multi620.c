/* Small multivariate polynomials over Q. At a simple point on a
   component X+Q(Y)=0, its linear and quadratic terms follow from
   implicit differentiation. Use a small prime for discovery only:
   the original rational polynomial must divide with zero remainder.
   No discriminant, parameter denominator or assumed generic value
   appears in the answer. */
#include "factor_multi628.h"
#include "factor_form.h"
enum { PRIME=1009, BOUND=22 };

/* Graded lexicographic order. Total degree at most 14 guarantees
   no digit carries, also during polynomial long division. */
static uint32_t unit(int i) { return (1u<<28)+(1u<<(24-4*i)); }
static int digit(uint32_t k,int i) { return (k>>(24-4*i))&15; }
static int degree(E f,unsigned *mask,int *fuel)
{
    if(--*fuel<0) return -1;
    tick();
    int k=op(f);
    if(k==NUM) return 0;
    if(k==VAR) {
        unsigned i=letter(f)-'a';
        if(i>=26) return -1;
        *mask|=1u<<i;
        return 1;
    }
    if(k<ADD || k>NEG) return -1;
    int d=degree(left(f),mask,fuel);
    if(d<0) return -1;
    E b=right(f);
    if(k==NEG || (k==DIV && cas_exact_num(b))) return d;
    if(k==POW) {
        if(cas_exact_den(b)!=1 || num(b)<=0 || num(b)>UINT16_MAX) return -1;
        return d*num(b)>14?15:d*num(b);
    }
    if(k==DIV) return -1;
    int n=degree(b,mask,fuel);
    if(n<0) return -1;
    if(d>14 || n>14) return 15;
    return k==MUL?n+d:n>d?n:d;
}

static bool put(Poly *p,uint32_t key,E c)
{
    if(op(c)!=NUM) return false;
    if(c==Z) return true;
    int i=0;
    while(i<p->n && p->t[i].key>key) i++;
    Term *a=p->t+i;
    if(i<p->n && a->key==key) {
        E v=add(a->c,c);
        if(op(v)!=NUM) return false;
        a->c=v;
        if(v==Z) memmove(a,a+1,(--p->n-i)*sizeof *a);
    } else {
        if(p->n==LIMIT) return false;
        memmove(a+1,a,(p->n++-i)*sizeof *a);
        *a=(Term){key,c};
    }
    return true;
}

/* Distribute one term at a time. Refuse intermediate promotion
   out of NUM, even when a later cancellation would hide it. */
typedef struct Chain { E value; const struct Chain *next; } Chain;
static bool expand(Field *s,E f,uint32_t key,E c,const Chain *tail)
{
    while(1) {
        tick();
        if(--s->work<0 || op(c)!=NUM) return false;
        int k=op(f);
        E a=left(f),b=right(f);
        if(k==ADD || k==SUB) return expand(s,a,key,c,tail) &&
            expand(s,b,key,k==SUB?neg(c):c,tail);
        if(k==MUL || (k==POW && op(a)!=VAR)) {
            if(k==POW) {
                if(num(b)==1) { f=a; continue; }
                b=num(b)==2?a:node(POW,a,integer(num(b)-1));
            }
            Chain next={b,tail};
            return expand(s,a,key,c,&next);
        }
        if(k==DIV || k==NEG) {
            c=k==DIV?divide(c,b):neg(c);
            f=a;
            continue;
        }
        if(k==NUM) {
            c=mul(c,f);
            if(op(c)!=NUM) return false;
        } else {
            int i=0;
            E v=k==POW?a:f;
            while(i<s->n && s->var[i]!=v) i++;
            if(i==s->n) return false;
            key+=unit(i)*(k==POW?num(b):1);
        }
        if(!tail) return put(&s->p,key,c);
        f=tail->value;
        tail=tail->next;
    }
}

static E expression(Field *s,const Term *a,int n)
{
    E y=Z;
    for(int j=0;j<n;j++) {
        bool minus=num(a[j].c)<0;
        E t=minus?neg(a[j].c):a[j].c;
        for(int i=0;i<s->n;i++) {
            int d=digit(a[j].key,i);
            if(d) t=mul(t,cas_pow_int(s->var[i],d));
        }
        y=minus?sub(y,t):add(y,t);
    }
    return y;
}

bool cas_div_multi620(Field *s)
{
    Poly *q=&s->q,*r=&s->r;
    q->n=0;
    r->n=s->p.n;
    memcpy(r->t,s->p.t,r->n*sizeof(Term));
    Term a=s->divisor[0];
    while(r->n) {
        tick();
        if((s->work-=s->count)<0) return false;
        Term h=r->t[0];
        for(int i=0;i<s->n;i++) if(digit(h.key,i)<digit(a.key,i)) return false;
        E c=divide(h.c,a.c);
        if(!put(q,h.key-a.key,c)) return false;
        for(int i=0;i<s->count;i++) {
            Term f=s->divisor[i];
            if(!put(r,h.key-a.key+f.key,mul(neg(c),f.c))) return false;
        }
    }
    return q->n>0;
}

static int mod(int a) { return a%PRIME; }
static int power_mod(int a,int n)
{
    int y=1;
    while(n) {
        if(n&1) y=mod(y*a);
        n>>=1;
        a=mod(a*a);
    }
    return y;
}

typedef struct {
    int16_t at[N],inv[N],grad[N],h[N][N];
} Jet;

/* Compute the tangent and Hessian of D_X^(m-1) F. At an m-fold
   component this removes its multiplicity, away from intersections.
   Every coordinate of the sample point is nonzero in the small field. */
static bool derivatives(Field *s,Jet *p,int x,int m,const int16_t *coeff)
{
    p->inv[x]=power_mod(p->at[x],PRIME-2);
    memset(p->grad,0,sizeof p->grad);
    memset(p->h,0,sizeof p->h);
    for(int j=0;j<s->p.n;j++) {
        tick();
        uint32_t key=s->p.t[j].key;
        int n=digit(key,x),t=coeff[j];
        if(n<m) continue;
        for(int i=0;i<m;i++) t=mod(t*(n-i));
        t=mod(t*power_mod(p->at[x],n-m));
        for(int i=0;i<s->n;i++) {
            int d=digit(key,i)-(i==x?m:0);
            if(!d) continue;
            int u=mod(t*d*p->inv[i]);
            p->grad[i]=mod(p->grad[i]+u);
            for(int k=0;k<=i;k++) {
                int e=digit(key,k)-(k==x?m:0)-(k==i);
                p->h[i][k]=p->h[k][i]=mod(p->h[i][k]+u*e*p->inv[k]);
            }
        }
    }
    if(!p->grad[x]) return false;
    int v=power_mod(p->grad[x],PRIME-2);
    for(int i=0;i<s->n;i++) p->grad[i]=mod(p->grad[i]*v);
    int constant=0;
    /* Substitute dX = -sum g_i dY_i in the quadratic part and
       translate back from the sample point to the original variables. */
    for(int i=0;i<s->n;i++) if(i!=x)
        for(int j=0;j<=i;j++) if(j!=x) {
            int t=p->h[i][j]-p->grad[i]*p->h[x][j]-p->grad[j]*p->h[x][i]
                +mod(p->grad[i]*p->grad[j])*p->h[x][x];
            t=mod(mod(t)*v);
            if(i==j) t=mod(t*((PRIME+1)/2));
            p->h[i][j]=t;
        }
    s->count=0;
    for(int i=0;i<s->n;i++) constant=mod(constant-p->grad[i]*p->at[i]);
    for(int i=0;i<s->n;i++) if(i!=x)
        for(int j=0;j<=i;j++) if(j!=x && p->h[i][j]) {
            int c=p->h[i][j];
            p->grad[i]=mod(p->grad[i]-c*p->at[j]);
            p->grad[j]=mod(p->grad[j]-c*p->at[i]);
            constant=mod(constant+mod(c*p->at[i])*p->at[j]);
            s->divisor[s->count++]=(Term){unit(i)+unit(j),(E)(c+PRIME)};
        }
    for(int i=0;i<s->n;i++) if(p->grad[i])
        s->divisor[s->count++]=(Term){unit(i),(E)(p->grad[i]+PRIME)};
    if(constant) s->divisor[s->count++]=(Term){0,(E)(constant+PRIME)};
    return true;
}

/* Recover a primitive integer coefficient vector of small height.
   Reject rather than round when the exact division is not available. */
static bool recover(Field *s)
{
    int a=1;
    for(;a<=BOUND;a++) {
        int j=0;
        for(;j<s->count;j++) {
            int c=mod(a*s->divisor[j].c);
            if(c>BOUND && c<PRIME-BOUND) break;
        }
        if(j==s->count) break;
    }
    if(a>BOUND) return false;
    int first=0;
    for(int j=0;j<s->count;j++) {
        Term *v=s->divisor+j;
        int c=mod(a*v->c);
        v->c=integer(c>PRIME/2?c-PRIME:c);
        if(v->key>s->divisor[first].key) first=j;
    }
    Term t=s->divisor[first];
    s->divisor[first]=s->divisor[0];
    s->divisor[0]=t;
    return cas_div_multi620(s) && s->q.t[0].key;
}

static bool section(Field *s,int x,int seed)
{
    Jet p;
    int16_t coeff[LIMIT];
    int row[15]={0},d=0;
    for(int i=0;i<s->n;i++) {
        seed=1+(347*seed+53)%(PRIME-1);
        p.at[i]=seed;
        p.inv[i]=power_mod(seed,PRIME-2);
    }
    for(int j=0;j<s->p.n;j++) {
        Term t=s->p.t[j];
        if(!mod(den(t.c))) return false;
        int c=mod(mod(num(t.c))*power_mod(mod(den(t.c)),PRIME-2));
        for(int i=0;i<s->n;i++) if(i!=x) c=mod(c*power_mod(p.at[i],digit(t.key,i)));
        coeff[j]=c;
        int m=digit(t.key,x);
        row[m]=mod(row[m]+c);
        if(m>d) d=m;
    }
    while(d && !row[d]) d--;
    if(!d) return false;
    for(int r=1;r<PRIME && d;r++) {
        if(!(r&31)) tick();
        int m=0;
        while(d) {
            int y=row[d];
            for(int j=d-1;j>=0;j--) y=mod(y*r+row[j]);
            if(y) break;
            int h=row[d];
            for(int j=d-1;j>=0;j--) {
                int t=mod(h*r+row[j]); row[j]=h; h=t;
            }
            m++; d--;
        }
        if(!m) continue;
        p.at[x]=r;
        int saved=mark();
        if(derivatives(s,&p,x,m-1,coeff) && recover(s)) return true;
        rewind_pool(saved);
        if(s->work<0) return false;
    }
    return false;
}

static E factor(Field *s)
{
    E y=O;
    uint32_t common=0;
    for(int i=0;i<s->n;i++) {
        int d=14;
        for(int j=0;j<s->p.n;j++) {
            int e=digit(s->p.t[j].key,i);
            if(e<d) d=e;
        }
        if(d) {
            y=mul(y,cas_pow_int(s->var[i],d));
            common+=unit(i)*d;
        }
    }
    for(int i=0;i<s->p.n;i++) s->p.t[i].key-=common;
    while((s->p.t[0].key>>28)>=2 && s->work>0) {
        bool ok=false;
        for(int seed=1;seed<=2 && !ok;seed++)
            for(int i=0;i<s->n && !ok;i++) ok=section(s,i,seed);
        if(!ok && !cas_lift_multi628(s)) break;
        int m=0;
        do {
            m++;
            s->p.n=s->q.n;
            memcpy(s->p.t,s->q.t,s->q.n*sizeof(Term));
        } while(cas_div_multi620(s));
        E part=expression(s,s->divisor,s->count);
        y=mul(y,cas_pow_int(part,m));
    }
    return y==O?0:mul(y,expression(s,s->p.t,s->p.n));
}

/* High sparse powers need not consume a slot for every degree.
   First remove the least monomial, then use X_i=x_i^stride_i with
   stride_i dividing every residual exponent of x_i. Reconstruct
   factors by substitution only: no roots or divisions by x_i. */
typedef struct { uint16_t e[N]; E c; } WideTerm;

/* Distribute products through sums with the same term and work
   budgets as the small-degree reader. Never expand a high power
   of an additive block just to discover its exponents. */
static bool collect726(Field *s,WideTerm *terms,E f,const Chain *tail)
{
    WideTerm *t=terms+s->count;
    for(;;) {
        tick();
        if(--s->work<0 || op(t->c)!=NUM) return false;
        int k=op(f);
        E a=left(f),b=right(f);
        if(k==ADD || k==SUB) {
            WideTerm saved=*t;
            if(!collect726(s,terms,a,tail) || s->count==LIMIT) return false;
            t=terms+s->count;
            *t=saved;
            if(k==SUB) t->c=neg(t->c);
            f=b;
            continue;
        }
        /* Keep powers of sums opaque for the existing binary-form
           method, which can recover their full cyclotomic split. */
        if(k==POW && op(a)!=VAR) return false;
        if(k==MUL) {
            Chain next={b,tail};
            return collect726(s,terms,a,&next);
        }
        if(k==NEG || k==DIV) {
            t->c=k==NEG?neg(t->c):divide(t->c,b);
            f=a;
            continue;
        }
        if(k==NUM) {
            t->c=mul(t->c,f);
            if(op(t->c)!=NUM) return false;
        } else {
            E x=k==POW?a:f;
            int n=k==POW?num(b):1,i=0;
            while(i<s->n && x!=s->var[i]) i++;
            if(i==s->n || n>UINT16_MAX-t->e[i]) return false;
            t->e[i]+=n;
        }
        if(!tail) { s->count++; return true; }
        f=tail->value;
        tail=tail->next;
    }
}

/* Sparse translated products. Work in the Laurent chart obtained by
   dividing by the leading term c X^u. The offsets d_i=e_i-u are in
   descending lexicographic order, d_0=0. They need not have a small
   degree, a common stride, or even nonnegative coordinates.

   A row of a product support often occurs again with a fixed exponent
   shift and coefficient ratio. Use this only to propose a divisor.
   Recover its quotient by triangular convolution over Q, rejecting
   any product outside the observed support. This last condition is
   conservative in the presence of cancelling terms. */
typedef struct {
    WideTerm *t;
    int n,vars,fuel;
    E *base,scale;
} Chart;

/* Index of d_i + d_j - d_k. No mixed-radix encoding or wraparound. */
static int locate(Chart *v,int i,int j,int k)
{
    if(--v->fuel<0) return -1;
    tick();
    const WideTerm *t=v->t;
    int l=0,h=v->n;
    while(l<h) {
        int m=(l+h)/2,d=0;
        for(int a=0;a<v->vars && !d;a++)
            d=t[i].e[a]+t[j].e[a]-t[k].e[a]-t[m].e[a];
        if(!d) return m;
        if(d<0) l=m+1; else h=m;
    }
    return -1;
}

/* b starts as the dividend. Once coefficient i has been visited,
   subsequent products cannot change it, since every d_j (j>0) is
   negative in the monomial order. The untouched entries are the
   quotient, with a[0]=b[0]=1. */
static bool quotient731(Chart *v,const E *a,E *b)
{
    for(int i=0;i<v->n;i++) if(b[i]) {
        for(int j=1;j<v->n;j++) if(a[j]) {
            int k=locate(v,i,j,0);
            if(k<0) return false;
            E t=mul(b[i],a[j]);
            if(op(t)!=NUM) return false;
            t=b[k]?sub(b[k],t):neg(t);
            if(op(t)!=NUM) return false;
            b[k]=isint(t,0)?0:t;
        }
    }
    return true;
}

/* Repeated components can merge all translated rows. For P=A^m,
   P' A=m P A' gives the next coefficient of A from strictly earlier
   ones. Use the Euler derivative in any coordinate with d_i != 0.
   Division m times and a final quotient of 1 certify the identity. */
static bool root731(Chart *v,const E *p,E *a,E *b,int m)
{
    const WideTerm *t=v->t;
    a[0]=O;
    for(int i=1;i<v->n;i++) {
        int x=0;
        while(t[i].e[x]==t[0].e[x]) x++;
        int d=t[i].e[x]-t[0].e[x];
        E u=p[i]?cas_scale(d,p[i]):Z;
        if(op(u)!=NUM) return false;
        for(int j=1;j<i;j++) if(a[j]) {
            int k=locate(v,i,0,j);
            if(k<=0 || !p[k]) continue;
            int h=d-(m+1)*(t[j].e[x]-t[0].e[x]);
            u=add(u,cas_scale(h,mul(a[j],p[k])));
            if(op(u)!=NUM) return false;
        }
        E q=divide(u,integer(m*d));
        if(op(q)!=NUM) return false;
        a[i]=isint(q,0)?0:q;
    }
    memcpy(b,p,v->n*sizeof *b);
    for(int i=0;i<m;i++) if(!quotient731(v,a,b)) return false;
    for(int i=1;i<v->n;i++) if(b[i]) return false;
    return true;
}

static int gcd731(int a,int b)
{
    while(b) { int r=a%b;a=b;b=r; }
    return a;
}

/* The minimum and maximum exponents in each coordinate add in
   products. Thus the gcd of the coordinate widths bounds every
   possible perfect power. */
static int span731(Chart *v,const E *p,uint16_t *low)
{
    int g=0;
    for(int j=0;j<v->vars;j++) {
        int l=v->t[0].e[j],h=l;
        for(int i=1;i<v->n;i++) if(p[i]) {
            int d=v->t[i].e[j];
            if(d<l) l=d;
            if(d>h) h=d;
        }
        low[j]=l;
        g=gcd731(g,h-l);
    }
    return g;
}

/* Strip the Laurent shift and restore primitive integer coefficients
   when the common denominator and the outside scale fit exactly. */
static E leaf731(Chart *v,const E *p,int m)
{
    uint16_t low[N];
    span731(v,p,low);
    int l=1;
    for(int i=1;i<v->n;i++) if(p[i]) {
        int d=den(p[i]);
        d/=gcd731(l,d);
        if(l>INT32_MAX/d) { l=1;break; }
        l*=d;
    }
    E c=integer(l),scale=v->scale;
    for(int i=0;i<m && l>1;i++) {
        scale=divide(scale,c);
        if(op(scale)!=NUM) { c=O;scale=v->scale;break; }
    }
    v->scale=scale;
    E y=Z;
    for(int i=0;i<v->n;i++) if(p[i]) {
        E t=mul(c,p[i]);
        if(op(t)!=NUM) return 0;
        bool negative=num(t)<0;
        if(negative) t=neg(t);
        for(int j=0;j<v->vars;j++) {
            int d=v->t[i].e[j]-low[j];
            if(d) t=mul(t,cas_pow_int(v->base[j],d));
        }
        y=negative?sub(y,t):add(y,t);
    }
    return cas_pow_int(y,m);
}

static E sections731(Chart *v);
static E split731(Chart *v,const E *p,int m,int depth)
{
    int n=v->n,mem=scratch_mark();
    E *a=depth<7 && v->fuel>0?scratch_try(2*n*sizeof *p):NULL;
    if(a) {
        E *b=a+n;
        int saved=mark();
        for(int j=1;j<n && v->fuel>0;j++) if(p[j]) {
            a[0]=O;
            int found=0;
            for(int i=1;i<n;i++) {
                a[i]=0;
                if(!p[i]) continue;
                int k=locate(v,i,j,0);
                if(k<0 || !p[k] || mul(p[i],p[j])!=p[k]) continue;
                found++;
                a[i]=p[i];
            }
            if(found) {
                memcpy(b,p,n*sizeof *b);
                if(quotient731(v,a,b)) {
                    E x=split731(v,a,m,depth+1);
                    E y=x?split731(v,b,m,depth+1):0;
                    scratch_release(mem);
                    return x && y?mul(x,y):0;
                }
            }
            rewind_pool(saved);
        }
        uint16_t low[N];
        int span=span731(v,p,low);
        for(int k=2;k<=n && k<=13 && v->fuel>0;k++) if(!(span%k)) {
            if(root731(v,p,a,b,k)) {
                E r=split731(v,a,m*k,depth+1);
                scratch_release(mem);
                return r;
            }
            rewind_pool(saved);
        }
        scratch_release(mem);
    }
    if(!depth) return 0;
    /* A translated row can itself contain colliding products. The
       row uses offsets of the original table. Isolate and unshift
       its nonzero support before taking a quadratic section. */
    int rows=0;
    for(int i=0;i<n;i++) if(p[i]) rows++;
    if(rows>=5 && scratch_available()>8704) {
        Chart z={.n=0,.base=v->base,.vars=v->vars};
        CasCheckpoint cp=cas_checkpoint();
        z.t=scratch_try(rows*sizeof *z.t);
        if(z.t) {
            uint16_t low[N];
            span731(v,p,low);
            for(int i=0;i<n;i++) if(p[i]) {
                WideTerm *t=z.t+z.n++;
                t->c=p[i];
                for(int j=0;j<v->vars;j++) t->e[j]=v->t[i].e[j]-low[j];
            }
            E f=sections731(&z);
            scratch_release(cp.mem);
            if(f) return cas_pow_int(retain_expr(cp.pool,f),m);
        }
        cas_rewind(cp.mem,cp.pool);
    }
    return leaf731(v,p,m);
}

/* Quadratic sections also work when products overlap so extensively
   that no translated row survives. Strip the common monomial first.
   In U=x^g (or jointly in U=x^g,V=y^h) assume the homogeneous degree
   two part is a U^2 (or a UV), with a in Q. Put H=dP/dU (+ dP/dV).
   A sparse exact square root R of H^2-4aP certifies the two factors
   (H+R)(H-R)/(4a). All exponent sums below are checked before storage. */
static bool insert731(WideTerm *p,int *n,WideTerm a)
{
    if(op(a.c)!=NUM) return false;
    if(isint(a.c,0)) return true;
    int i=0;
    for(;i<*n;i++) {
        int d=0;
        for(int j=0;j<N && !d;j++) d=a.e[j]-p[i].e[j];
        if(d>0) break;
        if(!d) {
            E c=add(a.c,p[i].c);
            if(op(c)!=NUM) return false;
            p[i].c=c;
            if(isint(c,0)) memmove(p+i,p+i+1,(--*n-i)*sizeof a);
            return true;
        }
    }
    if(*n==LIMIT) return false;
    memmove(p+i+1,p+i,(*n-i)*sizeof a);
    p[i]=a;
    (*n)++;
    return true;
}
static bool cross731(WideTerm *p,int *n,WideTerm a,const WideTerm *b,int scale)
{
    for(int j=0;j<N;j++) {
        if(a.e[j]>UINT16_MAX-b->e[j]) return false;
        a.e[j]+=b->e[j];
    }
    E c=mul(a.c,b->c);
    if(op(c)!=NUM) return false;
    a.c=cas_scale(scale,c);
    return insert731(p,n,a);
}

static int square731(WideTerm *p,int n,WideTerm *r)
{
    int m=0;
    while(n) {
        tick();
        if(m==LIMIT) return -1;
        WideTerm a=p[0];
        for(int i=0;i<N;i++) {
            int b=m?r->e[i]:a.e[i]/2;
            if(b>a.e[i] || (!m && a.e[i]%2)) return -1;
            a.e[i]-=b;
        }
        if(!m && num(a.c)<0) return -1;
        a.c=m?divide(a.c,cas_scale(2,r->c)):unary(SQRT,a.c);
        if(op(a.c)!=NUM || isint(a.c,0)) return -1;
        for(int j=0;j<m;j++) if(!cross731(p,&n,a,r+j,-2)) return -1;
        if(!cross731(p,&n,a,&a,-1)) return -1;
        r[m++]=a;
    }
    return m;
}

static E quadratic731(Chart *v,WideTerm *h,int m,E a)
{
    WideTerm *d=h+LIMIT,*r=d+LIMIT;
    E k=cas_scale(4,a);
    if(op(k)!=NUM) return 0;
    int n=0;
    for(int i=0;i<v->n;i++) {
        WideTerm t=v->t[i];
        t.c=mul(neg(k),t.c);
        if(!insert731(d,&n,t)) return 0;
    }
    for(int i=0;i<m;i++) {
        tick();
        for(int j=0;j<=i;j++)
            if(!cross731(d,&n,h[i],h+j,i==j?1:2)) return 0;
    }
    int nr=square731(d,n,r);
    if(nr<0) return 0;
    Chart z={.t=d,.base=v->base,.vars=v->vars,.scale=divide(O,k)};
    E out=O;
    for(int sign=-1;sign<=1;sign+=2) {
        memcpy(d,h,m*sizeof *h);
        z.n=m;
        for(int i=0;i<nr;i++) {
            WideTerm t=r[i];
            if(sign<0) t.c=neg(t.c);
            if(!insert731(d,&z.n,t)) return 0;
        }
        if(!z.n) return 0;
        z.scale=mul(z.scale,d[0].c);
        if(op(z.scale)!=NUM) return 0;
        E p[LIMIT];
        for(int i=0;i<z.n;i++) {
            p[i]=divide(d[i].c,d[0].c);
            if(op(p[i])!=NUM) return 0;
        }
        E y=leaf731(&z,p,1);
        if(!y) return 0;
        out=mul(out,y);
    }
    return mul(z.scale,out);
}
static E sections731(Chart *v)
{
    WideTerm *h=scratch_try(3*LIMIT*sizeof *h);
    if(!h) return 0;
    int width[N]={0};
    for(int i=0;i<v->n;i++) for(int j=0;j<v->vars;j++)
        if(v->t[i].e[j]>width[j]) width[j]=v->t[i].e[j];
    int mark0=mark();
    for(int x=0;x<v->vars;x++) for(int y=x;y<v->vars;y++) {
        int u=width[x],w=width[y];
        if(x==y) { if(u%2) continue; u/=2; }
        if(!u || !w) continue;
        tick();
        rewind_pool(mark0);
        E a=0;
        int m=0,i=0;
        for(;i<v->n;i++) {
            WideTerm t=v->t[i];
            if(t.e[x]%u || (x!=y && t.e[y]%w)) break;
            int p=t.e[x]/u,q=x==y?0:t.e[y]/w;
            if(p+q==2) {
                if(a) break;
                bool pure=true;
                for(int j=0;j<v->vars;j++) if(j!=x && j!=y && t.e[j]) pure=false;
                if(!pure) break;
                a=t.c;
            }
            if(p) {
                WideTerm z=t;
                z.e[x]-=u;
                z.c=cas_scale(p,t.c);
                if(!insert731(h,&m,z)) break;
            }
            if(q) {
                t.e[y]-=w;
                if(!insert731(h,&m,t)) break;
            }
        }
        if(a && i==v->n) {
            E out=quadratic731(v,h,m,a);
            if(out) return out;
        }
    }
    return 0;
}

static E translated731(WideTerm *t,int rows,E *base,int vars)
{
    /* Sort and combine equal monomials before using ordered division. */
    int n=0;
    for(int i=0;i<rows;i++) if(!insert731(t,&n,t[i])) return 0;
    if(n<3) return 0;
    Chart v={t,n,vars,48000,base,t[0].c};
    E p[LIMIT];
    for(int i=0;i<n;i++) {
        p[i]=divide(t[i].c,v.scale);
        if(op(p[i])!=NUM) return 0;
    }
    E r=split731(&v,p,1,0);
    uint16_t low[N];
    span731(&v,p,low);
    if(!r) {
        for(int i=0;i<n;i++) for(int j=0;j<vars;j++) t[i].e[j]-=low[j];
        r=sections731(&v);
        if(!r) return 0;
        v.scale=O;
    }
    E c=v.scale;
    for(int j=0;j<vars;j++) if(low[j]) c=mul(c,cas_pow_int(base[j],low[j]));
    return mul(c,r);
}

static __attribute__((noinline)) E sparse726(Field *s,E f)
{
    WideTerm *t=scratch_try(LIMIT*sizeof *t);
    s->count=0;
    if(!t) return 0;
    t->c=O;
    if(!collect726(s,t,f,NULL) || s->count<3) return 0;
    int rows=s->count;
    uint16_t low[N],step[N],span[N];
    E base[N],front=O;
    for(int i=0;i<s->n;i++) {
        int a=t[0].e[i],b=a,g=0;
        for(int j=1;j<rows;j++) {
            int e=t[j].e[i],v=e>a?e-a:a-e;
            if(e<a) a=e;
            if(e>b) b=e;
            while(v) { int r=g%v; g=v; v=r; }
        }
        low[i]=a;
        step[i]=g?g:1;
        span[i]=(b-a)/step[i];
        base[i]=s->var[i];
        if(a) front=mul(front,cas_pow_int(base[i],a));
    }
    /* Full compression can hide a square or cube: e.g. X-(Y+Z)^2
       is irreducible until X is restored to a square. Prefer the
       compact lattice and refine axes whose degrees lost that power. */
    for(int p=1;p<=3 && s->work>0;p++) {
        int saved=mark();
        bool changed=false;
        uint16_t stride[N];
        for(int i=0;i<s->n;i++) {
            int d=step[i];
            if(d%p==0 && span[i]%p) { d/=p; changed=true; }
            stride[i]=d;
            s->var[i]=cas_pow_int(base[i],d);
        }
        if(p>1 && !changed) { rewind_pool(saved); continue; }
        s->p.n=0;
        int first=-1;
        bool binary=s->n==2;
        for(int j=0;j<rows;j++) {
            uint32_t key=0;
            int degree=0;
            for(int i=0;i<s->n;i++) {
                int e=(t[j].e[i]-low[i])/stride[i];
                degree+=e;
                key+=unit(i)*e;
            }
            if(first<0) first=degree;
            if(degree!=first) binary=false;
            if(degree>14 || !put(&s->p,key,t[j].c)) {
                s->p.n=0;
                break;
            }
        }
        /* Homogeneous binary forms have their own cyclotomic path. */
        if(p==1 && binary && s->p.n) return 0;
        if(s->p.n>1) {
            E out=factor(s);
            if(out) return mul(front,out);
        }
        rewind_pool(saved);
    }
    return translated731(t,rows,base,s->n);
}

/* Use the same exact multivariate division on functions and repeated
   blocks as on ordinary variables. Keep the original expression handles
   throughout, so no generated name can shadow a user's variable. */
E cas_split_form(const FormSum *sum)
{
    Field *s=scratch_try(sizeof *s);
    if(!s) return 0;
    s->n=s->p.n=0;
    s->work=16000;
    for(int i=0;i<sum->n;i++) {
        const FormalTerm *t=sum->t+i;
        int total=0;
        uint32_t key=0;
        for(int j=0;j<t->len;j++) {
            FormPower v=t->a[j];
            /* Restore a power only for radicals already in the input:
               sqrt(u)^2=u does not imply sqrt(u^2)=u. */
            for(int h=0;h<sum->n;h++) {
                const FormalTerm *q=sum->t+h;
                for(int r=0;r<q->len;r++) {
                    E u=q->a[r].u;
                    if(op(u)==SQRT && left(u)==v.u) {
                        v.u=u; v.n*=2;
                        goto matched;
                    }
                }
            }
matched:
            total+=v.n;
            if(total>14) return 0;
            int k=0;
            while(k<s->n && s->var[k]!=v.u) k++;
            if(k==N) return 0;
            if(k==s->n) s->var[s->n++]=v.u;
            key+=unit(k)*v.n;
        }
        if(!put(&s->p,key,t->c)) return 0;
    }
    return s->n>1 && s->p.n>1?factor(s):0;
}

E cas_factor_multi620(E f,E x)
{
    if(op(f)!=ADD && op(f)!=SUB) return 0;
    int fuel=1200;
    unsigned mask=0;
    int d=degree(f,&mask,&fuel);
    if(d<2 || !(mask&(mask-1))) return 0;
    unsigned selected=letter(x)-'a';
    if(selected>=26) return 0;
    unsigned axis=1u<<selected;
    unsigned other=mask&~axis;
    CasCheckpoint cp=cas_checkpoint();
    E result=0;
    Field *s=scratch_try(sizeof *s);
    if(s) {
        s->n=s->p.n=0;
        s->work=16000;
        if(mask&axis) s->var[s->n++]=x;
        for(int i=0;i<26;i++) if((other>>i)&1) {
            if(s->n==N) goto done;
            s->var[s->n++]=var('a'+i);
        }
        if(d>14) {
            result=sparse726(s,f);
            goto done;
        }
        if(!expand(s,f,0,O,NULL) || s->p.n<2) goto done;
        if(s->n==2) {
            bool homogeneous=true;
            for(int i=1;i<s->p.n;i++) if((s->p.t[i].key>>28)!=(s->p.t[0].key>>28))
                homogeneous=false;
            if(homogeneous) {
                if(axis&mask) goto done;
                /* Use the established binary-form path, including
                   its non-linear cyclotomic factors. */
                E a[]={f,s->var[0]};
                cas_rewind(cp.mem,cp.pool);
                return algebra("factor",a,2);
            }
        }
        if((mask&axis) && s->n<=4) {
            int width=1,m=0;
            bool symbolic=false;
            for(int i=0;i<s->n;i++) {
                int deg=0;
                for(int j=0;j<s->p.n;j++) {
                    uint32_t k=s->p.t[j].key;
                    int r=digit(k,i);
                    if(r>deg) deg=r;
                }
                if(!i) m=deg;
                else width*=deg+1;
            }
            for(int j=0;j<s->p.n;j++) {
                uint32_t k=s->p.t[j].key;
                if(digit(k,0)==m && (k>>28)>(unsigned)m) symbolic=true;
            }
            /* Keep the ordering of compact forms where mixed-radix
               encoding already handles the complete factorization. */
            if(width*m<=24 && (s->n==2 || !symbolic)) goto done;
        }
        result=factor(s);
        /* A low-degree modular image may conflate distinct factors
           or lose a large coefficient. Retry in the original field. */
        if(!result && s->p.n>=3) {
            WideTerm *t=scratch_try(s->p.n*sizeof *t);
            if(t) {
                for(int i=0;i<s->p.n;i++) {
                    Term u=s->p.t[i];
                    t[i].c=u.c;
                    for(int j=0;j<s->n;j++) t[i].e[j]=digit(u.key,j);
                }
                result=translated731(t,s->p.n,s->var,s->n);
            }
        }
    }
done:
    scratch_release(cp.mem);
    return retain_expr(cp.pool,result);
}
