/* Coefficients live in the caller's expression pool. Divisor searches use
   plain integers, so rejected candidates never consume expression nodes. */
#include "qfield.h"
#include <limits.h>

#ifdef CAS_GIII
#include "advanced/literal733.h"
/* This selects a faster path for structured expressions. Dense coefficient
   vectors can be longer and use the same transient allocator as matrices. */
enum { SPARSE_CUTOFF = 64 };
typedef struct { int d; E *c; } Poly;
typedef struct { int d; int c[]; } IntPoly;
static IntPoly *integers(int d)
{
    return scratch(sizeof(IntPoly)+((size_t)d+1)*sizeof(int));
}
static void copy_intpoly(IntPoly *dst,const IntPoly *src)
{
    memcpy(dst,src,sizeof *src+(src->d+1)*sizeof(int));
}
#else
enum { MAXDEG = 8, MAXVAR = 6, MAXEQ = 6 };
#define DEGREE_ERROR "Degree > 8"
typedef struct { int d; E c[MAXDEG + 1]; } Poly; /* lowest power first */
typedef struct { int d; int c[MAXDEG + 1]; } IntPoly;
#define copy_intpoly(dst,src) (*(dst)=*(src))
#endif

static bool zero(E x)
{
    return isint(x, 0) || (op(x) == REAL && scalar(x) == 0);
}

static void trim(Poly *p)
{
    while(p->d && zero(p->c[p->d])) p->d--;
}

static void product(Poly *p, const Poly *q)
{
#ifndef CAS_GIII
    if(p->d + q->d > MAXDEG) fail(DEGREE_ERROR);
#endif
    /* Descending order leaves all unconsumed terms intact. */
    for(int k = p->d + q->d; k >= 0; --k) {
        E t = integer(0);
#ifdef CAS_GIII
        for(int j=k>p->d?k-p->d:0;j<=q->d && j<=k;j++) {
            if(!(j&15)) tick();
            if(!zero(p->c[k-j]) && !zero(q->c[j]))
                t=cas_add_mul(t,p->c[k-j],q->c[j]);
        }
#else
        for(int j = 0; j <= q->d && j <= k; ++j)
            if(k-j <= p->d && !zero(p->c[k-j]) && !zero(q->c[j]))
                t = add(t, mul(p->c[k-j], q->c[j]));
#endif
        p->c[k] = t;
    }
    p->d += q->d;
    trim(p);
}

#ifdef CAS_GIII
/* Bound the degree before allocation. The same coefficient vector can
   then be reused for the entire left branch of a product or sum. */
static int degree_bound(E f,E x)
{
    /* depends() checks the actual SH stack and cancellation on entry. */
    if(f==x) return 1;
    if(!depends(f,x)) return 0;
    int k=op(f);
    E b=right(f);
    if(k!=ADD && k!=SUB && k!=MUL && k!=NEG && k!=DIV && k!=POW)
        return fail("Not polynomial");
    if(k==ADD || k==SUB) {
        int d=0;
        while(op(f)==ADD || op(f)==SUB) {
            int r=degree_bound(right(f),x);
            if(r>d) d=r;
            f=left(f);
        }
        int l=degree_bound(f,x);
        return l>d?l:d;
    }
    int l=degree_bound(left(f),x);
    if(k==NEG || k==DIV) return l;
    int max=(int)(scratch_available()/sizeof(E));
    if(k==POW) {
        if(cas_exact_den(b)!=1 || num(b)<0) return fail("Not polynomial");
        if(l && num(b)>max/l) return fail("Workspace limit");
        return num(b)?l*num(b):l;
    }
    int r=degree_bound(b,x);
    if(l>max-r) return fail("Workspace limit");
    return l+r;
}
#endif

static void combine(Poly *p,const Poly *q,int k)
{
    for(int j=0;j<=q->d;j++)
        p->c[j]=binary(k,j<=p->d?p->c[j]:integer(0),q->c[j]);
    if(p->d<q->d) p->d=q->d;
    trim(p);
}

static void extract(E f, E x, Poly *p, int depth)
{
#ifdef CAS_GIII
    if(!depth) {
        int d=degree_bound(f,x);
        p->c=scratch((d<2?3:d+1)*sizeof(E));
    }
#else
    if(depth > 17) fail("Poly too deep");
#endif
    if(!depends(f, x)) {
        p->d = 0;
        p->c[0] = f;
        return;
    }
    if(same(f, x)) {
        p->d = 1;
        p->c[0] = integer(0);
        p->c[1] = integer(1);
        return;
    }
    int k = op(f);
    E b = right(f);
    if(k != ADD && k != SUB && k != MUL && k != DIV && k != NEG && k != POW)
        fail("Not polynomial");
#ifdef CAS_GIII
    /* Left-associated sums can have as many terms as the input permits.
       Replay them in the original order without one SH frame per term. */
    if((k==ADD || k==SUB) && (op(left(f))==ADD || op(left(f))==SUB)) {
        int base=scratch_mark(),count=0;
        for(E h=f;op(h)==ADD || op(h)==SUB;h=left(h)) count++;
        E *ops=scratch(count*sizeof *ops);
        for(int i=0;i<count;i++) { ops[i]=f; f=left(f); }
        extract(f,x,p,depth+1);
        while(count) {
            int space=scratch_mark();
            E term=ops[--count],r=right(term);
            Poly q={0,scratch((degree_bound(r,x)+1)*sizeof(E))};
            extract(r,x,&q,depth+1);
            combine(p,&q,op(term));
            scratch_release(space);
        }
        scratch_release(base);
        return;
    }
#endif
    extract(left(f), x, p, depth+1);
    if(k == NEG || k == DIV) {
        if(k == DIV && depends(b,x)) fail("Not polynomial");
        for(int i = 0; i <= p->d; ++i)
            p->c[i] = k == NEG ? neg(p->c[i]) : divide(p->c[i],b);
        return;
    }
#ifdef CAS_GIII
    /* Do not reserve one maximum-sized polynomial per recursive SH frame. */
    int saved=scratch_mark();
    Poly *q=scratch(sizeof *q);
#else
    Poly local, *q=&local;
#endif
    if(k == POW) {
        if(op(b) != NUM || den(b) != 1 || num(b) < 0) fail("Not polynomial");
        int n = num(b);
#ifndef CAS_GIII
        if(n > MAXDEG || n*p->d > MAXDEG) fail(DEGREE_ERROR);
#endif
        if(!n) { p->d = 0; p->c[0] = integer(1); }
        else if(same(left(f),x)) {
            E z=integer(0);
            for(int i=0;i<n;i++) p->c[i]=z;
            p->d=n;
            p->c[n]=integer(1);
        } else {
            *q = *p;
#ifdef CAS_GIII
            q->c=scratch((p->d+1)*sizeof(E));
            memcpy(q->c,p->c,(p->d+1)*sizeof(E));
#endif
#ifdef CAS_GIII
            /* At each step of a high power only the original base and
               the current coefficient row are live. Discard stale
               intermediate products before growing the next row. */
            int base=mark();
            for(int j=1;j<n;j++) {
                product(p,q);
                if(p->d>8 && (int64_t)n*q->d>ROOT_DEG)
                    cas_retain_many(base,p->c,p->d+1);
            }
#else
            for(int j = 1; j < n; ++j) product(p,q);
#endif
        }
    } else {
#ifdef CAS_GIII
        q->c=scratch((degree_bound(b,x)+1)*sizeof(E));
#endif
        extract(b,x,q,depth+1);
        if(k == MUL) product(p,q);
        else combine(p,q,k);
    }
#ifdef CAS_GIII
    scratch_release(saved);
#endif
}

#ifdef CAS_GIII
/* Syntactic degree bound for callers that need to decline an
   unsupported coefficient field without raising an input error. */
int polynomial_order(E f,E x) {
    if(f==x) return 1;
    if(!depends(f,x)) return 0;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E u=view_f.x,v=view_f.y;
    if(k==NEG || (k==DIV && !depends(v,x))) return polynomial_order(u,x);
    if(k==POW && cas_exact_den(v)==1 && num(v)>0) {
        int m=polynomial_order(u,x);
        return m>=1 && m<=INT32_MAX/num(v)?m*num(v):-1;
    }
    if(k!=ADD && k!=SUB && k!=MUL) return -1;
    int m=polynomial_order(u,x),n=polynomial_order(v,x);
    if(m<0 || n<0) return -1;
    if(k==MUL) return m<=INT32_MAX-n?m+n:-1;
    return m>n?m:n;
}

/* Shared with the differential-field base case. The caller validates the
   polynomial syntax and owns the enclosing scratch mark. */
E *cas_dense_poly(E f,E x,int *d) {
    Poly p;
    extract(f,x,&p,0);
    *d=p.d;
    return p.c;
}
/* Combine successively doubled groups. Long sums and products need log n
   expression depth even though their printed order remains left to right. */
typedef struct { E part[32]; } Groups;
static void append_group(Groups *g,E a,int k)
{
    int i=0;
    while(g->part[i]) {
        a=binary(k,g->part[i],a);
        g->part[i++]=0;
    }
    g->part[i]=a;
}
static E take_groups(const Groups *g,int k)
{
    E a=0;
    for(int i=0;i<32;i++) if(g->part[i])
        a=a?binary(k,g->part[i],a):g->part[i];
    return a;
}
#endif

static E poly_expr(const Poly *p, E x)
{
    E f = integer(0);
#ifdef CAS_GIII
    Groups terms={{0}};
    int block=0;
#endif
    for(int j = p->d; j >= 0; --j) {
        E c = p->c[j];
        if(zero(c)) continue;
        bool minus = op(c) == NUM && num(c) < 0;
        E t = minus ? neg(c) : c;
        if(j) t = mul(t, j == 1 ? x : cas_pow_int(x,j));
        f = minus ? sub(f,t) : add(f,t);
#ifdef CAS_GIII
        if(p->d>SPARSE_CUTOFF && ++block==24) {
            append_group(&terms,f,ADD);
            block=0;
            f=integer(0);
        }
#endif
    }
#ifdef CAS_GIII
    if(p->d>SPARSE_CUTOFF) {
        if(block) append_group(&terms,f,ADD);
        return take_groups(&terms,ADD);
    }
#endif
    return f;
}

static int64_t gcd64(int64_t a, int64_t b)
{
    while(b) { int64_t t = a % b; a = b; b = t; }
    return a < 0 ? -a : a;
}

/* Strip denominator and content in one pass. Every coefficient is restricted
   to |c| <= INT_MAX, leaving one extra bit for a difference of products. */
static bool primitive(const int64_t *c, int d, IntPoly *p)
{
    while(d && !c[d]) --d;
    int64_t g = 0;
    for(int i = 0; i <= d; ++i) g = gcd64(g,c[i]);
    if(!g) g = 1;
    if(c[d] < 0) g = -g;
    p->d = d;
    for(int i = 0; i <= d; ++i) {
        int64_t v = c[i] / g;
        if(v > INT_MAX || v < -INT_MAX) return false;
        p->c[i] = (int)v;
    }
    return true;
}

static bool integer_poly(const Poly *p, IntPoly *a)
{
    int64_t lcm = 1;
    for(int j = 0; j <= p->d; ++j) {
        E e = p->c[j];
#ifdef CAS_GIII
        if(op(e)==WIDE) continue;
        if(op(e)!=NUM) return false;
        int q=den(e);
        if(__builtin_mul_overflow(lcm/gcd64(lcm,q),(int64_t)q,&lcm)) return false;
#else
        if(op(e) != NUM) return false;
        int q = den(e);
        lcm = lcm / gcd64(lcm,q) * q;
        if(lcm > INT_MAX) return false;
#endif
    }
#ifdef CAS_GIII
    int saved=scratch_mark();
    int64_t *c=scratch((p->d+1)*sizeof *c);
    for(int j=0;j<=p->d;j++) {
        E e=p->c[j];
        int64_t scale=op(e)==WIDE?lcm:lcm/den(e);
        if(__builtin_mul_overflow(num64(e),scale,c+j) || c[j]==INT64_MIN) {
            scratch_release(saved);
            return false;
        }
    }
#else
    int64_t c[MAXDEG+1];
    for(int j = 0; j <= p->d; ++j)
        c[j] = num(p->c[j]) * (lcm / den(p->c[j]));
#endif
    bool ok=primitive(c,p->d,a);
#ifdef CAS_GIII
    scratch_release(saved);
#endif
    return ok;
}

#ifdef CAS_GIII
/* Primitive integer coefficients with positive leading coefficient. */
bool cas_integer_coeffs(QPoly *p) {
    int mem=scratch_mark();
    IntPoly *z=integers(p->d);
    bool ok=integer_poly(&(Poly){p->d,p->c},z);
    if(ok) for(int i=0;i<=p->d;i++) p->c[i]=integer(z->c[i]);
    scratch_release(mem);
    return ok;
}
#endif

static void to_poly(const IntPoly *a, Poly *p)
{
    p->d = a->d;
    for(int j = 0; j <= p->d; ++j) p->c[j] = integer(a->c[j]);
}

static E poly_gcd(const Poly *p, const Poly *q, E x)
{
#ifdef CAS_GIII
    IntPoly *a=integers(p->d), *b=integers(q->d);
    int64_t *v=scratch(((p->d>q->d?p->d:q->d)+1)*sizeof *v);
#else
    IntPoly aa,bb,*a=&aa,*b=&bb;
    int64_t v[MAXDEG+1];
#endif
    if(!integer_poly(p,a) || !integer_poly(q,b))
        return fail("Need rational poly");
    while(b->d || b->c[0]) {
        /* Pseudo-remainders avoid fraction growth during long division. */
        while(a->d >= b->d && (a->d || a->c[0])) {
#ifdef CAS_GIII
            tick();
#endif
            int shift = a->d - b->d;
            for(int j = 0; j <= a->d; ++j) {
                v[j] = (int64_t)a->c[j] * b->c[b->d];
                if(j >= shift) v[j] -= (int64_t)b->c[j-shift] * a->c[a->d];
            }
            if(!primitive(v,a->d,a)) return fail("Poly overflow");
        }
        IntPoly *t = a; a = b; b = t;
    }
    if(!a->d) return integer(a->c[0] != 0);
    Poly r = {.d = a->d};
#ifdef CAS_GIII
    r.c=scratch((a->d+1)*sizeof(E));
#endif
    for(int j = 0; j <= a->d; ++j) r.c[j] = rat(a->c[j],a->c[a->d]);
    return poly_expr(&r,x);
}

/* Exact division by a trial factor. Check the accumulation as well as the
   quotient before narrowing, since rejected candidates can grow quickly. */
static bool divides(const IntPoly *a, const IntPoly *b, IntPoly *q)
{
    int d = b->d;
    q->d = a->d - d;
    for(int k = a->d; k >= 0; --k) {
        int64_t t = a->c[k];
#ifdef CAS_GIII
        if(!(k&31)) tick();
        for(int i=k>q->d?k-q->d:0;i<d && i<=k;i++) {
            if(!(i&63) && i) tick();
#else
        for(int i = 0; i < d && i <= k; ++i) {
            if(k-i > q->d) continue;
#endif
            int64_t v = (int64_t)b->c[i] * q->c[k-i];
            if(__builtin_sub_overflow(t,v,&t)) return false;
        }
        if(k < d) {
            if(t) return false;
        } else {
            int lead = b->c[d];
            if(t % lead) return false;
            t /= lead;
            if(t > INT_MAX || t < -INT_MAX) return false;
            q->c[k-d] = (int)t;
        }
    }
    return true;
}

/* Multiple roots spoil the conditioning of simultaneous iteration. Detect
   an exact perfect square by recovering its coefficients from the top. */
static bool square_factor(const IntPoly *a, IntPoly *b, IntPoly *q)
{
    int d = a->d/2;
    if(a->d < 6 || a->d != 2*d) return false;
    int lead = (int)sqrt((double)a->c[2*d]);
    if(!lead || lead*lead != a->c[2*d]) return false;
    b->d = d;
    b->c[d] = lead;
    for(int i = d-1; i >= 0; --i) {
        int64_t t = a->c[i+d];
        for(int j = i+1; j < d; ++j) {
#ifdef CAS_GIII
            if(!(j&63)) tick();
#endif
            int64_t v = (int64_t)b->c[j]*b->c[i+d-j];
            if(__builtin_sub_overflow(t,v,&t)) return false;
        }
        if(t % (2*lead)) return false;
        t /= 2*lead;
        if(t < -INT_MAX || t > INT_MAX) return false;
        b->c[i] = (int)t;
    }
    return divides(a,b,q) && !memcmp(b->c,q->c,(d+1)*sizeof(int));
}

/* Include complementary divisors as well as the small ones. Limiting this
   search never licenses a guessed factor: verify each by exact division. */
enum { DIVISORS = 40 };
static int divisors(int n, int *dest)
{
    if(n < 0) n = -n;
    int count = 0;
    for(int i = 1; i <= n/i && count < DIVISORS; ++i) {
        if((i & 255) == 0) tick();
        if(n % i) continue;
        dest[count++] = i;
        if(i != n/i && count < DIVISORS) dest[count++] = n/i;
    }
    return count;
}

#ifdef CAS_GIII
/* Kronecker interpolation at 0, 1, -1 and 2 for a possible quartic.
   The extra search is bounded and never accepts a rounded factor. */
static bool quartic_factor(const IntPoly *a,IntPoly *b,IntPoly *q,int *budget,
    const int *base,int nb,const int *lead,int nl,const int *pos,int np,
    const int *negval,int nn,int *two)
{
    int64_t f=0;
    for(int j=a->d;j>=0;j--) {
        f=2*f+a->c[j];
        if(f>INT_MAX || f< -INT_MAX) return false;
    }
    if(!f) return false;
    int nt=divisors((int)f,two);
    b->d=4;
    for(int h=0;h<nl;h++) for(int i=0;i<2*nb;i++) {
        int64_t top=lead[h], bottom=i&1?-base[i/2]:base[i/2];
        b->c[0]=(int)bottom; b->c[4]=(int)top;
        for(int j=0;j<2*np;j++) for(int k=0;k<2*nn;k++) {
            int64_t u=j&1?-pos[j/2]:pos[j/2],v=k&1?-negval[k/2]:negval[k/2];
            if((u+v)%2) continue;
            int64_t m=(u+v)/2-top-bottom,s=(u-v)/2;
            if(m>INT_MAX || m< -INT_MAX) continue;
            b->c[2]=(int)m;
            tick();
            for(int l=0;l<2*nt;l++) {
                if(--*budget<=0) return false;
                int64_t t=l&1?-two[l/2]:two[l/2];
                t-=16*top+4*m+2*s+bottom;
                if(t%6) continue;
                t/=6;
                if(t>INT_MAX || t< -INT_MAX || s-t>INT_MAX || s-t< -INT_MAX) continue;
                b->c[3]=(int)t; b->c[1]=(int)(s-t);
                if(divides(a,b,q)) return true;
            }
        }
    }
    return false;
}
#endif

static bool trial_factors(const IntPoly *a, IntPoly *b, IntPoly *q,int *work)
{
    if(a->d < 2) return false;
    b->d = 1;
    if(!a->c[0]) {
        b->c[0] = 0;
        b->c[1] = 1;
        return divides(a,b,q);
    }
    int *base=work,*lead=base+DIVISORS,*at1=lead+DIVISORS;
    int nb = divisors(a->c[0],base), nl = divisors(a->c[a->d],lead);
    for(int i = 0; i < nl; ++i) {
        tick();
        b->c[1] = lead[i];
        for(int j = 0; j < nb; ++j) {
            if(lead[i] != 1 && gcd64(lead[i],base[j]) != 1) continue;
            for(int s = -1; s <= 1; s += 2) {
                b->c[0] = s*base[j];
                if(divides(a,b,q)) return true;
            }
        }
    }
    if(a->d < 4) return false;
    if(square_factor(a,b,q)) return true;
    /* For ax^2+bx+c, a divides the leading coefficient, c divides
       the constant and a+b+c divides f(1). Filter at x=-1 as well. */
    int64_t pos = 0, negval = 0;
    for(int i = a->d; i >= 0; --i) {
        pos += a->c[i];
        negval = a->c[i] - negval;
    }
    if(!pos || pos > INT_MAX || pos < -INT_MAX) return false;
    int nv = divisors((int)pos,at1), budget = 20000;
    b->d = 2;
    for(int i = 0; i < nl; ++i) {
        b->c[2] = lead[i];
        for(int j = 0; j < nb*2; ++j) {
            tick();
            b->c[0] = (j&1) ? -base[j/2] : base[j/2];
            int64_t ac = (int64_t)b->c[0] + b->c[2];
            for(int k = 0; k < nv*2; ++k) {
                if(--budget == 0) return false;
                int64_t x = ((k&1) ? -at1[k/2] : at1[k/2]) - ac;
                if(x > INT_MAX || x < -INT_MAX || ac == x || negval % (ac-x)) continue;
                b->c[1] = (int)x;
                if(divides(a,b,q)) return true;
            }
        }
    }
    /* For a cubic trial factor, its values at +/-1, leading and constant
       coefficients determine the two middle coefficients by interpolation.
       Bound the total work for highly composite inputs. */
    if(a->d < 6 || negval > INT_MAX || negval < -INT_MAX) return false;
    int *other=at1+DIVISORS, no = divisors((int)negval,other);
    b->d = 3;
    for(int i = 0; i < nl; ++i) {
        b->c[3] = lead[i];
        for(int j = 0; j < nb*2; ++j) {
            b->c[0] = (j&1) ? -base[j/2] : base[j/2];
            for(int k = 0; k < nv*2; ++k) {
                int64_t u = (k&1) ? -at1[k/2] : at1[k/2];
                tick();
                for(int l = 0; l < no*2; ++l) {
                    if(--budget == 0) return false;
                    int64_t v = (l&1) ? -other[l/2] : other[l/2];
                    if((u+v)%2) continue;
                    int64_t b1 = (u-v)/2 - lead[i], b2 = (u+v)/2 - b->c[0];
                    if(b1 > INT_MAX || b1 < -INT_MAX || b2 > INT_MAX || b2 < -INT_MAX)
                        continue;
                    b->c[1] = (int)b1;
                    b->c[2] = (int)b2;
                    if(divides(a,b,q)) return true;
                }
            }
        }
    }
#ifdef CAS_GIII
    if(a->d>=8 && budget>0)
        return quartic_factor(a,b,q,&budget,base,nb,lead,nl,at1,nv,other,no,
                              other+DIVISORS);
#endif
    return false;
}

static bool split(const IntPoly *a,IntPoly *b,IntPoly *q)
{
#ifdef CAS_GIII
    int saved=scratch_mark();
    bool found=trial_factors(a,b,q,scratch(5*DIVISORS*sizeof(int)));
    scratch_release(saved);
    return found;
#else
    int work[4*DIVISORS];
    return trial_factors(a,b,q,work);
#endif
}

#ifdef CAS_GIII
/* Bounded Berlekamp / Hensel fallback for expanded rational polynomials.
   No modular answer is trusted: normalize the candidate and check its
   entire quotient and remainder with divides() over Z. */
static int residue(int v,int p)
{
    int r=v%p;
    return r<0?r+p:r;
}
static int recip(int a,int p)
{
    int b=1;
    for(int k=p-2;k;k>>=1,a=a*a%p) if(k&1) b=b*a%p;
    return b;
}

/* Reduce a by a monic polynomial. Both operands have canonical residues. */
static int reduce_mod(int *a,int n,const int *b,int d,int p,int *q)
{
    for(int i=n;i>=d;i--) {
        int c=a[i];
        if(q) q[i-d]=c;
        if(c) for(int j=0;j<d;j++) a[i-d+j]=(a[i-d+j]+(p-c)*b[j])%p;
    }
    if(n>=d) n=d-1;
    while(n>=0 && !a[n]) n--;
    return n;
}
static int gcd_mod(int *a,int n,int *b,int d,int p,int *g)
{
    for(;;) {
        while(d>=0 && !b[d]) d--;
        if(d<0) {
            int h=recip(a[n],p);
            for(int j=0;j<=n;j++) g[j]=h*a[j]%p;
            return n;
        }
        if(!d) return 0;
        int h=recip(b[d],p);
        for(int j=0;j<=d;j++) b[j]=b[j]*h%p;
        int rem=reduce_mod(a,n,b,d,p,NULL);
        int *t=a; a=b; b=t; n=d; d=rem;
    }
}

static E lift_fraction(int x,int y)
{
    int s=0,t=1;
    while(y>127) {
        int q=x/y,r=x-q*y,h=s-q*t;
        x=y; y=r; s=t; t=h;
    }
    return rat(y,t);
}

/* The primitive integer multiple of a monic Q-polynomial
   has leading coefficient L=lcm(denominators). By Gauss's lemma
   every monic factor has denominator dividing L. Try this bound
   when rational reconstruction loses a large numerator. */
static int factor_scale(const E *a,int n)
{
    if(!isint(a[n],1)) return 0;
    int d=1;
    for(int i=0;i<n;i++) {
        int v=den(a[i]);
        if(v>=32749) return 0;
        d=d/(int)gcd64(d,v)*v;
        if(d>=32749) return 0;
    }
    return d;
}
static E scaled_lift(int a,int d,int p)
{
    if(!d) return lift_fraction(p,a);
    int k=a*d%p;
    return rat(k>p/2?k-p:k,d);
}

/* Fallback for rational elimination. At a prime preserving both
   degrees the modular gcd bounds the degree over Q from above. The
   caller proves the matching lower bound by exact division. */
int cas_pair_gcd_mod(const E *a,int m,const E *b,int n,E *out,bool scaled)
{
    enum { prime=32749 };
    int save=scratch_mark(),size=(m>n?m:n)+1;
    int *u=scratch(3*size*sizeof(int)),*v=u+size,*g=v+size;
    int d=-1;
    for(int k=0;k<2;k++) {
        const E *p=k?b:a;
        int h=k?n:m,*r=k?v:u;
        for(int i=0;i<=h;i++) {
            int q=den(p[i])%prime;
            if(!q) goto done;
            r[i]=residue(num(p[i]),prime)*recip(q,prime)%prime;
        }
        if(!r[h]) goto done;
    }
    d=gcd_mod(u,m,v,n,prime,g);
    out[d]=integer(1);
    int l=scaled?factor_scale(a,m):0;
    if(scaled && !l) l=factor_scale(b,n);
    for(int i=0;i<d;i++) out[i]=scaled_lift(g[i],l,prime);
done:
    scratch_release(save);
    return d;
}

/* A/Q in Q[x]/S taking two values satisfies A^2=u A Q+v Q^2 mod S.
   Form the products at a prime 3 mod 4, where square roots need one
   powering. Only a factor hint is returned: the caller must check
   divisibility and the constant ratio on that block over Q. */
bool cas_two_values(const QPoly *a,const QPoly *q,const QPoly *s,QPoly *out)
{
    enum { p=32719 };
    int n=s->d;
    int *b=scratch_try((8*n+1)*sizeof(int));
    if(!b) return false;
    int *f=b+n,*g=f+n,*m=g+n+1,*w=m+3*n;
    for(int j=0;j<3;j++) {
        const QPoly *r=j==0?a:j==1?q:s;
        int *v=j==0?b:j==1?f:g;
        for(int i=0;i<=r->d;i++) {
            int d=den(r->c[i])%p;
            if(!d) return false;
            v[i]=residue(num(r->c[i]),p)*recip(d,p)%p;
        }
    }
    if(!g[n]) return false;
    int inv=recip(g[n],p);
    for(int i=0;i<=n;i++) g[i]=g[i]*inv%p;
    for(int j=0;j<3;j++) {
        int *l=j==1?f:b,*r=j==2?b:f;
        memset(w,0,2*n*sizeof(int));
        for(int i=0;i<n;i++) for(int k=0;k<n;k++) w[i+k]=(w[i+k]+l[i]*r[k])%p;
        reduce_mod(w,2*n-2,g,n,p,NULL);
        for(int i=0;i<n;i++) m[3*i+j]=w[i];
    }
    int *h=m;
    while(h<w && !h[1]) h+=3;
    if(h==w) return false;
    for(int *r=m;r<w;r+=3) {
        int det=residue(h[0]*r[1]-h[1]*r[0],p);
        if(!det) continue;
        inv=recip(det,p);
        int u=residue(h[2]*r[1]-h[1]*r[2],p)*inv%p;
        int v=residue(h[0]*r[2]-h[2]*r[0],p)*inv%p;
        int d=(u*u+4*v)%p,z=1;
        for(int i=(p+1)/4,t=d;i;i>>=1,t=t*t%p) if(i&1) z=z*t%p;
        if(!d || z*z%p!=d) return false;
        int c=(u+z)%p*((p+1)/2)%p;
        for(int i=0;i<n;i++) b[i]=residue(b[i]-c*f[i],p);
        int j=gcd_mod(g,n,b,n-1,p,w);
        if(!j || j==n) return false;
        out->d=j;
        out->c[j]=integer(1);
        for(int i=0;i<j;i++) out->c[i]=lift_fraction(p,w[i]);
        return true;
    }
    return false;
}

/* Recover the monic square-free layer of multiplicity e. Iterating
   G <- gcd(G,G') decreases every nonzero multiplicity by one. The
   ratio of two successive radicals gives exactly one layer. Only
   used to propose a substitution; callers recheck over Q. */
bool cas_fibre_layer(const QPoly *b,int e,QPoly *out)
{
    enum { p=32749 };
    int n=b->d;
    qp_set(out,integer(1));
    if(e<2 || n<e) return true;
    int *t=scratch_try(5*(n+1)*sizeof(int));
    if(!t) return false;
    int *v=t+n+1,*a=v+n+1,*d=a+n+1,*h=d+n+1;
    for(int i=0;i<=n;i++) {
        int w=den(b->c[i])%p;
        if(!w) return false;
        t[i]=residue(num(b->c[i]),p)*recip(w,p)%p;
    }
    if(!t[n]) return false;
    int z=recip(t[n],p);
    for(int i=0;i<=n;i++) t[i]=t[i]*z%p;
    int deg=0;
    for(int j=1;j<=e+1;j++) {
        if(!n) {
            if(j<=e) return true;
            break;
        }
        memcpy(a,t,(n+1)*sizeof(int));
        for(int i=1;i<=n;i++) d[i-1]=t[i]*i%p;
        int m=gcd_mod(a,n,d,n-1,p,h);
        if(!m) h[0]=1;
        if(j>=e) {
            reduce_mod(t,n,h,m,p,d);
            if(j==e) {
                deg=n-m;
                memcpy(v,d,(deg+1)*sizeof(int));
            } else {
                if(deg<n-m) return false;
                reduce_mod(v,deg,d,n-m,p,a);
                deg-=n-m;
                v=a;
            }
        }
        n=m;
        memcpy(t,h,(m+1)*sizeof(int));
    }
    out->d=deg;
    for(int i=0;i<=deg;i++) out->c[i]=lift_fraction(p,v[i]);
    return true;
}

/* On a cyclic cover y^m=P/V the m-th powers of residues over a
   finite simple pole take the rational function
        B^m / ((S')^m P^k V^(m-k))    mod S.
   For distinct rational values, a translated quadratic character
   often separates whole groups of poles, without factoring S.
   Only a hint: even a good image cannot replace exact division
   and reconstruction of the differential in characteristic zero. */
static void fibre_product(int *a,const int *b,int n,const int *s,int p,int *w)
{
    tick();
    memset(w,0,2*n*sizeof(int));
    for(int i=0;i<n;i++) if(a[i]) for(int j=0;j<n;j++)
        w[i+j]=(w[i+j]+a[i]*b[j])%p;
    reduce_mod(w,2*n-2,s,n,p,NULL);
    memcpy(a,w,n*sizeof(int));
}
bool cas_fibre_split(const QPoly *s,const QPoly *b,const QPoly *full,
                     const QPoly *rad,const QPoly *denom,int m,int k,QPoly *part)
{
    enum { p=32749 };
    int n=s->d;
    if(n<2) return false;
    int scale=factor_scale(s->c,n);
    int *x=scratch_try((9*n+ROOT_DEG+4)*sizeof(int));
    if(!x) return false;
    int *a=x+n,*h=a+n,*g=h+n,*u=g+n+1,*t=u+n,*w=t+n+1;
    x[0]=a[0]=1;
    for(int j=0;j<(denom?5:4);j++) {
        const QPoly *v=j==0?s:j==1?b:j==2?full:j==3?rad:denom;
        memset(w,0,(ROOT_DEG+1)*sizeof(int));
        for(int i=0;i<=v->d;i++) {
            int d=den(v->c[i])%p;
            if(!d) return false;
            w[i]=residue(num(v->c[i]),p)*recip(d,p)%p;
        }
        /* S' may exceed the small integer range. Only its image
           in this field is needed, even after splitting a sub-block. */
        if(j==2) {
            for(int i=1;i<=v->d;i++) w[i-1]=i*w[i]%p;
            w[v->d]=0;
        }
        if(!j) {
            if(!w[n]) return false;
            int inv=recip(w[n],p);
            for(int i=0;i<=n;i++) g[i]=w[i]*inv%p;
        } else {
            reduce_mod(w,v->d,g,n,p,NULL);
            memcpy(h,w,n*sizeof(int));
            for(int i=0;i<(j==4?m-k:j==3?k:m);i++) fibre_product(j==1?x:a,h,n,g,p,w);
        }
    }
    /* Compare (N+rD)^e to D^e. Even if the ratio is rational,
       D need not lie in the prime field at a non-rational pole. */
    int *rhs=scratch_try(n*sizeof(int));
    if(!rhs) return false;
    for(int r=-1;r<18;r++) {
        for(int i=0;i<n;i++) h[i]=r<0?a[i]:(x[i]+r*a[i])%p;
        memset(u,0,n*sizeof(int));
        u[0]=1;
        for(int e=(p-1)/2;e;e>>=1) {
            if(e&1) fibre_product(u,h,n,g,p,w);
            if(e>1) fibre_product(h,h,n,g,p,w);
        }
        if(r<0) { memcpy(rhs,u,n*sizeof(int)); continue; }
        for(int i=0;i<n;i++) u[i]=(u[i]+p-rhs[i])%p;
        memcpy(t,g,(n+1)*sizeof(int));
        int j=gcd_mod(t,n,u,n-1,p,w);
        if(j<=0 || j>=n) continue;
        if(j>n-j) {
            memcpy(t,g,(n+1)*sizeof(int));
            reduce_mod(t,n,w,j,p,h);
            j=n-j;
            memcpy(w,h,j*sizeof(int));
        }
        for(int mode=0;mode<(scale>1?3:2);mode++) {
            part->d=j;
            part->c[j]=integer(1);
            for(int i=0;i<j;i++) part->c[i]=scaled_lift(w[i],mode==2?scale:1-mode,p);
            QPoly test;
            if(qp_div(&test,s,part)) return true;
        }
    }
    return false;
}


/* Monic modular factors occupy consecutive intervals of f. Their
   leading ones are implicit, so the total number of slots is n. */
typedef struct { int n,p,*f,*end,*pivot,*a,*b,*c,*u; uint8_t *mat; } Berlekamp;
static int separate(Berlekamp *w,int count,int degree)
{
    int p=w->p,*f=w->f,*end=w->end,*a=w->a,*b=w->b,*g=w->c;
    for(int i=0,start=0;i<count;start=end[i++]) {
        for(int r=0;r<p && end[i]-start>1;r++) {
            tick();
            int d=end[i]-start;
            memcpy(a,f+start,d*sizeof(int)); a[d]=1;
            memcpy(b,w->u,(degree+1)*sizeof(int));
            b[0]=(b[0]+p-r)%p;
            int k=gcd_mod(a,d,b,degree,p,g);
            if(k==d) break;
            if(!k) continue;
            memcpy(a,f+start,d*sizeof(int)); a[d]=1;
            reduce_mod(a,d,g,k,p,b);
            memcpy(f+start,g,k*sizeof(int));
            memcpy(f+start+k,b,(d-k)*sizeof(int));
            memmove(end+i+1,end+i,(count-i)*sizeof(int));
            end[i++]=start+k;
            start+=k;
            count++;
        }
    }
    return count;
}

/* Nullspace of Frobenius-I. Each free column gives a function constant
   on every irreducible factor. Partition by its values in F_p. */
static int berlekamp(Berlekamp *w)
{
    int n=w->n,p=w->p,*a=w->a,*f=w->f,rank=0,count=1;
    uint8_t *m=w->mat;
    w->end[0]=n;
    memset(a,0,n*sizeof(int)); a[0]=1;
    for(int j=0;j<n;j++) {
        tick();
        for(int i=0;i<n;i++) m[i*n+j]=(a[i]+p-(i==j))%p;
        for(int k=0;k<p;k++) {
            int c=p-a[n-1];
            for(int i=n-1;i>=0;i--) a[i]=((i?a[i-1]:0)+c*f[i])%p;
        }
    }
    for(int j=1;j<n;j++) {
        tick();
        int r=rank;
        while(r<n && !m[r*n+j]) r++;
        if(r==n) {
            memset(w->u,0,j*sizeof(int));
            w->u[j]=1;
            for(int i=0;i<rank;i++) w->u[w->pivot[i]]=(p-m[i*n+j])%p;
            count=separate(w,count,j);
            continue;
        }
        int h=recip(m[r*n+j],p);
        for(int k=j;k<n;k++) {
            int t=m[r*n+k];
            m[r*n+k]=m[rank*n+k];
            m[rank*n+k]=t*h%p;
        }
        for(int i=0;i<n;i++) if(i!=rank && m[i*n+j]) {
            int t=p-m[i*n+j];
            for(int k=j;k<n;k++) m[i*n+k]=(m[i*n+k]+t*m[rank*n+k])%p;
        }
        w->pivot[rank++]=j;
    }
    return count==n-rank?count:0;
}

/* A projected multivariate polynomial may have persistent repeated
   factors. Split just its radical here. The caller lifts each candidate
   on the derivative where its multiplicity drops to one. */
int cas_section628(const int *poly,int n,int p,int *f,int *end)
{
    int saved=scratch_mark();
    int *mem=scratch_try(5*(n+1)*sizeof(int)+n*n);
    if(!mem) return 0;
    int *a=mem,*b=a+n+1,*g=b+n+1,*u=g+n+1,*pivot=u+n+1;
    memcpy(a,poly,(n+1)*sizeof *a);
    for(int i=1;i<=n;i++) b[i-1]=poly[i]*i%p;
    int d=gcd_mod(a,n,b,n-1,p,g);
    memcpy(a,poly,(n+1)*sizeof *a);
    g[d]=1;
    reduce_mod(a,n,g,d,p,f);
    int h=recip(f[n-d],p);
    for(int i=0;i<=n-d;i++) f[i]=f[i]*h%p;
    Berlekamp w={n-d,p,f,end,pivot,a,b,g,u,(uint8_t *)(pivot+n+1)};
    int count=berlekamp(&w);
    scratch_release(saved);
    return count;
}

/* Linearized product map: columns x^j F/f_i, j<deg f_i. Since the
   modular factors are coprime this is invertible by CRT. Retain the
   row permutation and elimination multipliers for every lifted digit. */
static bool correction(Berlekamp *w,const IntPoly *z,int count)
{
    int n=w->n,p=w->p,*a=w->a,*b=w->b,*q=w->c;
    uint8_t *m=w->mat;
    memset(m,0,n*n);
    for(int t=0,start=0;t<count;start=w->end[t++]) {
        int d=w->end[t]-start;
        for(int i=0;i<=n;i++) a[i]=residue(z->c[i],p);
        memcpy(b,w->f+start,d*sizeof(int)); b[d]=1;
        if(reduce_mod(a,n,b,d,p,q)>=0) return false;
        for(int j=0;j<d;j++) for(int i=0;i<=n-d;i++) m[(i+j)*n+start+j]=q[i];
    }
    for(int i=0;i<n;i++) w->pivot[i]=i;
    for(int i=0;i<n;i++) {
        tick();
        int r=i;
        while(r<n && !m[r*n+i]) r++;
        if(r==n) return false;
        int t=w->pivot[r]; w->pivot[r]=w->pivot[i]; w->pivot[i]=t;
        for(int j=0;j<n;j++) {
            int v=m[r*n+j]; m[r*n+j]=m[i*n+j]; m[i*n+j]=v;
        }
        int h=m[i*n+i]=recip(m[i*n+i],p);
        for(int j=i+1;j<n;j++) if(m[j*n+i]) {
            int c=m[j*n+i]=(p-m[j*n+i])*h%p;
            for(int k=i+1;k<n;k++) m[j*n+k]=(m[j*n+k]+c*m[i*n+k])%p;
        }
    }
    return true;
}

/* Products modulo a prime power M<=INT_MAX, one coefficient at a time.
   All operands are nonnegative and below M. */
static int subset(const Berlekamp *w,int count,unsigned mask,int lead,int mod)
{
    int *a=w->a,degree=0;
    a[0]=lead%mod;
    for(int j=0,start=0;j<count;start=w->end[j++]) if((mask>>j)&1) {
        int d=w->end[j]-start;
        for(int i=d+degree;i>=0;i--) {
            if(!(i&15)) tick();
            int t=i>=d?a[i-d]:0;
            for(int k=i>degree?i-degree:0;k<d && k<=i;k++)
                t=(t+(int64_t)w->f[start+k]*a[i-k])%mod;
            a[i]=t;
        }
        degree+=d;
    }
    return degree;
}
static int lift(Berlekamp *w,const IntPoly *z,int count)
{
    int n=w->n,p=w->p,mod=p,*v=w->b;
    uint8_t *m=w->mat;
    while(mod<=INT_MAX/p) {
        int next=mod*p;
        subset(w,count,~0u,z->c[n],next);
        for(int i=0;i<n;i++) {
            int r=w->pivot[i];
            int delta=residue(z->c[r],next)-w->a[r];
            if(delta%mod) return 0;
            int h=delta/mod+p;
            for(int j=0;j<i;j++) h+=m[i*n+j]*v[j];
            v[i]=h%p;
        }
        for(int i=n-1;i>=0;i--) {
            int h=v[i];
            for(int j=i+1;j<n;j++) h+=(p-m[i*n+j])*v[j];
            v[i]=h%p*m[i*n+i]%p;
            w->f[i]+=mod*v[i];
        }
        mod=next;
    }
    return mod;
}

static bool candidate(const IntPoly *a,IntPoly *b,IntPoly *q,const int *v,int d,int mod)
{
    if(!v[0] || !v[d]) return false;
    int g=0;
    b->d=d;
    for(int i=0;i<=d;i++) {
        b->c[i]=v[i]>mod/2?v[i]-mod:v[i];
        g=gcd64(g,b->c[i]);
    }
    if(b->c[d]<0) g=-g;
    for(int i=0;i<=d;i++) b->c[i]/=g;
    return !(a->c[0]%b->c[0]) && !(a->c[a->d]%b->c[d]) && divides(a,b,q);
}

/* Kronecker substitution uses mixed radix digits for the parameters,
   with the main variable above all those digits. Univariate factors can
   be spurious. Decoding is multiplicative only when the two degrees in
   each parameter sum to less than its radix (no carries). */
typedef struct { E name[8]; int radix[8],count,stride,shift; } Packing;

static int digit_degree(const IntPoly *a,int unit,int radix)
{
    int d=0;
    for(int i=0;i<=a->d;i++) if(a->c[i]) {
        int v=i/unit%radix;
        if(v>d) d=v;
    }
    return d;
}
static bool compatible(const IntPoly *b,const IntPoly *q,const Packing *pack)
{
    if(pack) for(int i=0,unit=1;i<pack->count;i++) {
        int r=pack->radix[i];
        if(digit_degree(b,unit,r)+digit_degree(q,unit,r)>=r) return false;
        unit*=r;
    }
    return true;
}

static bool modular(const IntPoly *z,IntPoly *out,IntPoly *q,const Packing *pack)
{
    static const uint8_t primes[]={3,5,7,11,13,17,19,23,29,31,37,41,43,47,53};
    int n=z->d,h=n+1;
    /* The dense elimination has cubic cost. Do not consume the entire
       calculator budget on an optional factorization. */
    if(n<4 || (uint64_t)n*n*n>8000000) return false;
    int *a=scratch_try((size_t)h*8*sizeof(int)+n*n);
    if(!a) return false;
    int *b=a+h,*g=b+h,*crt=g+h;
    Berlekamp w={n,0,a+4*h,a+5*h,a+6*h,a,b,g,a+7*h,(uint8_t *)(a+8*h)};
    int best=0,mod=1,attempts=0;
    for(size_t k=0;k<sizeof primes;k++) {
        tick();
        int p=w.p=primes[k],lead=z->c[n]%p;
        if(!lead) continue;
        for(int j=0;j<=n;j++) {
            a[j]=residue(z->c[j],p);
            if(j) b[j-1]=j*a[j]%p;
        }
        int r=gcd_mod(a,n,b,n-1,p,g);
        if(r) {
            /* Repeated factors: CRT-reconstruct F / monic gcd(F,F').
               Ignore degree drops from accidental modular collisions. */
            int d=n-r;
            if(!d || d<best) continue;
            if(d>best) { best=d; mod=1; memset(crt,0,h*sizeof(int)); }
            if(mod>INT_MAX/p) continue;
            for(int i=0;i<=n;i++) a[i]=residue(z->c[i],p);
            reduce_mod(a,n,g,r,p,b);
            int inv=recip(mod%p,p);
            for(int i=0;i<=d;i++) crt[i]+=mod*(residue(b[i]-crt[i],p)*inv%p);
            mod*=p;
            if(candidate(z,out,q,crt,d,mod) && compatible(out,q,pack)) return true;
            continue;
        }
        int inv=recip(lead,p);
        for(int j=0;j<n;j++) w.f[j]=residue(z->c[j],p)*inv%p;
        int count=berlekamp(&w);
        if(count==1) return false;
        if(++attempts>5) break;
        if(count<2 || count>30) continue;
        if(attempts<5 && (count>12 || (1u<<count)*n*n>2000000)) continue;
        if(!correction(&w,z,count)) continue;
        int m=lift(&w,z,count);
        if(!m) continue;
        /* Recombine in increasing subset size. A centered constant must
           divide the centered lead times F(0), even before content
           removal. Reject impossible combinations before convolution. */
        lead=z->c[n]%m; int work=2000000,sets=4096;
        int64_t scale=(int64_t)(lead>m/2?lead-m:lead)*z->c[0];
        for(int size=1;size<count;size++) {
            unsigned mask=(1u<<size)-1;
            while(mask<(1u<<count)) {
                if(--sets<0 || work<=0) return false;
                tick();
                int d=0,v=lead;
                for(int i=0,start=0;i<count;start=w.end[i++]) if((mask>>i)&1) {
                    d+=w.end[i]-start;
                    v=(int64_t)v*w.f[start]%m;
                }
                if(v>m/2) v-=m;
                if(d*2<=n && v && !(scale%v)) {
                    work-=d*d;
                    subset(&w,count,mask,z->c[n],m);
                    if(candidate(z,out,q,a,d,m) && compatible(out,q,pack)) return true;
                }
                /* Next mask with the same population count. */
                unsigned bit=mask&-mask,next=mask+bit;
                mask=next|(((next^mask)>>2)/bit);
            }
        }
        /* One complete recombination is usually enough. */
        if(m>100000000 || attempts>=2) return false;
    }
    return false;
}

static bool extended_split(const IntPoly *a,IntPoly *b,IntPoly *q,const Packing *pack)
{
    int saved=scratch_mark();
    bool ok=(split(a,b,q) && compatible(b,q,pack)) || modular(a,b,q,pack);
    scratch_release(saved);
    return ok;
}
static bool proper_factor(const IntPoly *a,IntPoly *b,IntPoly *q,const Packing *pack)
{
    if(!extended_split(a,b,q,pack)) return false;
    if(b->d<4 || scratch_available()<1024+(size_t)b->d*sizeof(int)) return true;
    /* A square root, square-free part or modular subset can still be
       composite. Descend iteratively before returning one factor. */
    int saved=scratch_mark();
    IntPoly *t=integers(b->d);
    while(b->d>=4 && extended_split(b,t,q,pack)) copy_intpoly(b,t);
    scratch_release(saved);
    return divides(a,b,q) && compatible(b,q,pack);
}
#else
#define proper_factor(a,b,q,pack) split(a,b,q)
#endif

/* One primitive linear or quadratic factor for rational integration.
   Keep the bounded divisor search and integer polynomial storage private. */
int rational_factor(const E *coef, int degree, E *out)
{
#ifdef CAS_GIII
    if(degree<1 || (size_t)degree>scratch_available()/sizeof(E)) return 0;
    int saved=scratch_mark();
    Poly p={degree,scratch((degree+1)*sizeof(E))};
    IntPoly *a=integers(degree),*b=integers(degree),*q=integers(degree);
#else
    if(degree < 1 || degree > MAXDEG) return 0;
    Poly p = {.d=degree};
    IntPoly aa,bb,qq,*a=&aa,*b=&bb,*q=&qq;
#endif
    for(int i=0;i<=degree;i++) p.c[i]=coef[i];
    int result=0;
    if(integer_poly(&p,a)) {
        while(a->d>1 && split(a,b,q)) { IntPoly *t=a; a=b; b=t; }
        if(a->d<=2) {
            result=a->d;
            for(int i=0;i<=a->d;i++) out[i]=integer(a->c[i]);
        }
    }
#ifdef CAS_GIII
    scratch_release(saved);
#endif
    return result;
}

#ifdef CAS_GIII
/* Factor a square-free primary polynomial without imposing the
   linear/quadratic restriction used by rational integration. Only
   return a monic divisor after exact division in the caller's field. */
bool cas_primary_split(QPoly *f,QPoly *part)
{
    int n=f->d,mem=scratch_mark();
    if(n<6 || n>ROOT_DEG || scratch_available()<1024u+32u*n) return false;
    Poly p={n,f->c};
    IntPoly *a=integers(n),*b=integers(n),*q=integers(n);
    bool ok=integer_poly(&p,a) && proper_factor(a,b,q,NULL) && b->d>0 && b->d<n;
    if(ok) {
        part->d=b->d;
        for(int i=0;i<=b->d;i++) part->c[i]=integer(b->c[i]);
        ok=qp_scale(part,divide(integer(1),part->c[part->d])) && qp_div(f,f,part);
    }
    scratch_release(mem);
    return ok;
}

static int moebius(int n)
{
    int mu=1;
    for(int p=2;p<=n/p;p++) if(n%p==0) {
        n/=p;
        if(n%p==0) return 0;
        mu=-mu;
    }
    return n>1?-mu:mu;
}

/* Phi_k(x) = Phi_rad(k)(x^(k/rad(k))). The coefficient buffer is sized
   for the square-free index, so even k=2^30 needs only a binomial. */
static E phi_factor(int k,E x,E y,int stride,bool plus)
{
    if(k==1) return binary(plus?ADD:SUB,cas_pow_int(x,stride),cas_pow_int(y,stride));
    int r=1,d=1,t=k;
    for(int j=2;j<=t/j;j++) if(t%j==0) {
        r*=j; d*=j-1;
        do { t/=j; } while(t%j==0);
    }
    if(t>1) { r*=t; d*=t-1; }
    stride*=k/r;
    if(r==2) return add(cas_pow_int(x,stride),cas_pow_int(y,stride));
    if((size_t)d+1>scratch_available()/sizeof(int)) return fail("Workspace limit");
    int saved=scratch_mark();
    int *c=scratch(((size_t)d+1)*sizeof *c);
    c[0]=1;
    /* Truncate the product of (1-x^m)^mu(r/m) at its known degree.
       A positive exponent is a backwards subtraction, a negative one
       forwards addition. Intermediate coefficients must fit in int. */
    for(int m=1;m<=d;m++) if(r%m==0) {
        tick();
        int mu=moebius(r/m);
        if(mu>0) for(int i=d;i>=m;i--) {
            if(__builtin_sub_overflow(c[i],c[i-m],c+i)) fail("Poly overflow");
        }
        if(mu<0) for(int i=m;i<=d;i++) {
            if(__builtin_add_overflow(c[i],c[i-m],c+i)) fail("Poly overflow");
        }
    }
    Groups sum={{0}};
    E block=integer(0);
    int terms=0;
    for(int i=d;i>=0;i--) if(c[i]) {
        if(c[i]==INT_MIN) fail("Poly overflow");
        int coefficient=plus && i%2?-c[i]:c[i];
        E a=integer(coefficient<0?-coefficient:coefficient);
        if(i<d && !isint(y,1)) a=mul(a,power(y,integer((d-i)*stride)));
        if(i) a=mul(a,power(x,integer(i*stride)));
        block=coefficient<0?sub(block,a):add(block,a);
        if(++terms==24) { append_group(&sum,block,ADD); block=integer(0); terms=0; }
    }
    if(terms) append_group(&sum,block,ADD);
    scratch_release(saved);
    return take_groups(&sum,ADD);
}

/* Homogeneous cyclotomic factors of x^n +/- y^n, with y a positive integer. */
E power_factors(int n,E x,E y,bool plus)
{
    /* For n=2^s*m with m odd, x^n+1 uses the odd divisors of m, with
       Phi_d(-x^(2^s)) for d>1. No doubling of a potentially large n. */
    int stride=1;
    if(plus) while(!(n&1)) { n/=2; stride*=2; }
    Groups product={{0}};
    int i=1;
    for(;i<=n/i;i++) {
        if(!(i&255)) tick();
        if(n%i==0) append_group(&product,phi_factor(i,x,y,stride,plus),MUL);
    }
    while(--i) {
        if(!(i&255)) tick();
        if(n%i==0 && i!=n/i)
            append_group(&product,phi_factor(n/i,x,y,stride,plus),MUL);
    }
    return take_groups(&product,MUL);
}

static E cyclotomic(const Poly *p,E x)
{
    int n=p->d;
    if(n<=8 || op(p->c[n])!=NUM || op(p->c[0])!=NUM) return 0;
    for(int j=1;j<n;j++) if(!zero(p->c[j])) return 0;
    bool plus=same(p->c[0],p->c[n]);
    if(!plus && !same(p->c[0],neg(p->c[n]))) return 0;
    return mul(p->c[n],power_factors(n,x,integer(1),plus));
}
#endif

#ifdef CAS_GIII
static E parameter_polynomial(const Poly *p,E x,E *out);
static E wide_binomial(const Poly *p,E x);
static E wide_composition(const Poly *p,E x);
bool cas_power_fibre(E value,int n,E *out);
static bool exact_number(E a) { return op(a)==NUM || op(a)==WIDE; }

/* Center a dense polynomial by a rational translation.  The leading
   coefficient does not change and the next one becomes zero.  A wide
   input can then fit the primitive integer factorizer again.  Never
   infer vanished coefficients from small floating-point numbers. */
static E center_poly(const Poly *p,Poly *q)
{
    int n=p->d;
    if(n<2 || n>32 || zero(p->c[n-1])) return 0;
    for(int i=0;i<=n;i++) if(!exact_number(p->c[i])) return 0;
    E h=divide(neg(p->c[n-1]),cas_scale(n,p->c[n]));
    if(!exact_number(h)) return 0;
    q->c=scratch_try((n+1)*sizeof(E));
    if(!q->c) return 0;
    q->d=n;
    memcpy(q->c,p->c,(n+1)*sizeof(E));
    for(int i=1;i<=n;i++) for(int j=n-1;j>=i-1;j--) {
        E t=cas_add_mul(q->c[j],h,q->c[j+1]);
        if(!exact_number(t)) return 0;
        q->c[j]=t;
    }
    return zero(q->c[n-1])?h:0;
}
E cas_center71(const E *p,int n,E **out) {
    Poly q;
    E h=center_poly(&(Poly){n,(E *)p},&q);
    if(h) *out=q.c;
    return h;
}
extern bool cas_dickson_roots71(const E *,int,E *);

/* A normalized polynomial may fit in int even when its scale has
   a wider denominator. Keep that denominator outside the product
   instead of silently rounding the rational content to a double. */
static E content(E lead,int primitive_lead,E *denominator)
{
    E a=divide(lead,integer(primitive_lead));
    *denominator=0;
    if(op(a)!=REAL) return a;
    int64_t g=gcd64(num64(lead),primitive_lead);
    int64_t d=op(lead)==NUM?den(lead):1;
    *denominator=integer64(d*(primitive_lead/g));
    return integer64(num64(lead)/g);
}
#endif
#ifdef CAS_GIII
extern E cas_factor_uni620(const E *,int,E);
#endif
static E factor_poly(const Poly *p, E x)
{
    if(p->d == 0) return p->c[0];
#ifdef CAS_GIII
    E special=cyclotomic(p,x);
    if(special) return special;
    if(p->d>200) {
        E factor=cas_factor_uni620(p->c,p->d,x);
        if(factor) return factor;
    }
    IntPoly *a=integers(p->d),*b=integers(p->d),*q=integers(p->d);
    E *coeff=scratch((p->d+1)*sizeof(E));
    if(!integer_poly(p,a)) {
        E f=wide_binomial(p,x);
        if(!f) f=parameter_polynomial(p,x,NULL);
        if(!f) f=wide_composition(p,x);
        if(!f) {
            Poly t;
            E h=center_poly(p,&t);
            if(h && integer_poly(&t,a)) f=factor_poly(&t,sub(x,h));
        }
        if(!f && p->d<=200) f=cas_factor_uni620(p->c,p->d,x);
        return f?f:fail("Need rational poly");
    }
    E denominator,product=content(p->c[p->d],a->c[a->d],&denominator);
#else
    IntPoly aa,bb,qq,*a=&aa,*b=&bb,*q=&qq;
    if(!integer_poly(p,a)) return fail("Need rational poly");
    E product = divide(p->c[p->d],integer(a->c[a->d]));
#endif
    while(a->d) {
        bool found = proper_factor(a,b,q,NULL);
        if(!found) copy_intpoly(b,a);
        Poly f;
#ifdef CAS_GIII
        f.c=coeff;
#endif
        to_poly(b,&f);
#ifdef CAS_GIII
        if(!found && f.d>=2 && f.d<=200) {
            E extra=cas_factor_uni620(f.c,f.d,x);
            if(extra) { product=mul(product,extra); break; }
        }
#endif
        E factor = poly_expr(&f,x);
        int multiplicity = 1;
        if(found) {
            copy_intpoly(a,q);
            while(a->d >= b->d && divides(a,b,q)) {
                ++multiplicity;
                copy_intpoly(a,q);
            }
        }
        if(multiplicity > 1) factor = cas_pow_int(factor,multiplicity);
        product = mul(product,factor);
        if(!found) break;
        if(!a->d) product = mul(product,integer(a->c[0]));
    }
#ifdef CAS_GIII
    if(denominator) return node(DIV,product,denominator);
#endif
    return product;
}

static E imaginary(E v)
{
    return mul(v,node(IMAG,0,0));
}

static E root2(E a)
{
    if(numeric(a,0,0) < 0) return imaginary(unary(SQRT,neg(a)));
    return unary(SQRT,a);
}

static void quadratic(const Poly *p, E *out)
{
    E a = p->c[2], b = p->c[1], c = p->c[0];
    E d = sub(mul(b,b),mul(integer(4),mul(a,c)));
    E r = root2(d), base = mul(integer(2),a);
    bool reciprocal=op(d)==REAL && scalar(d)>0 && op(b)!=VAR;
#ifdef CAS_GIII
    /* Even an exact radical can almost cancel b when the expression is
       subsequently approximated. Rationalize that root before printing. */
    if(!reciprocal && (op(d)==WIDE || op(d)==NUM) && scalar(d)>0) {
        double u=fabs(numeric(b,0,0));
        reciprocal=u>0 && fabs(u-sqrt(scalar(d)))<1e-5*u;
    }
#endif
    if(reciprocal) {
        /* Avoid loss of the smaller root from cancellation. */
        E z = numeric(b,0,0) >= 0 ? sub(neg(b),r) : sub(r,b);
        out[0] = divide(z,base);
        out[1] = divide(mul(integer(2),c),z);
    } else if(op(base) == NUM && op(b) == NUM && isint(base,2) && den(b)==1
               && num(b)%2 == 0 && !zero(b)) {
        E mid = divide(neg(b),base), offset = divide(r,base);
        out[0] = sub(mid,offset);
        out[1] = add(mid,offset);
    } else {
        out[0] = divide(sub(neg(b),r),base);
        out[1] = divide(sub(r,b),base);
    }
}

static E cube_root(E x)
{
    if(zero(x)) return integer(0);
    if(numeric(x,0,0) < 0) return neg(power(neg(x),rat(1,3)));
    return power(x,rat(1,3));
}

#ifdef CAS_GIII
static bool exact_real_tree(E e)
{
    tick();
    int k=op(e);
    if(k<ADD) return k!=REAL && k!=IMAG && k!=INF && k!=VAR;
    return exact_real_tree(left(e)) && (!right(e) || exact_real_tree(right(e)));
}

static E root_quotient(E a,E b)
{
    E t=divide(a,b);
    if(op(t)==REAL && op(a)!=REAL && op(b)!=REAL) return node(DIV,a,b);
    return t;
}
#else
#define root_quotient divide
#endif

/* Translate the monic cubic by -h. Use the real trigonometric form for
   three distinct real roots so complex branch choices never enter it. */
static bool cubic(const Poly *f, E *r)
{
    E a = f->c[3], c = root_quotient(f->c[1],a), d = root_quotient(f->c[0],a);
    E h = root_quotient(f->c[2],cas_scale(3,a)), h2 = mul(h,h);
    E p = sub(root_quotient(c,integer(3)),h2);
    E q = sub(root_quotient(sub(mul(h,c),d),integer(2)),mul(h,h2));
    E disc = add(mul(q,q),mul(p,mul(p,p)));
#ifdef CAS_GIII
    bool extended=op(disc)!=NUM || op(p)!=NUM || op(q)!=NUM;
    if(extended) {
        if(!exact_real_tree(p) || !exact_real_tree(q) || !exact_real_tree(h)) return false;
        /* A rational cube can exceed the scalar representation even
           when both p and q are exact. Keep it unevaluated in that case. */
        if(op(disc)==REAL)
            disc=node(ADD,node(POW,q,integer(2)),node(POW,p,integer(3)));
        if(!exact_real_tree(disc)) return false;
        double u=numeric(p,0,0),v=numeric(q,0,0),s=numeric(disc,0,0);
        if(!isfinite(s) || (op(disc)!=NUM && fabs(s)<=1e-12*(v*v+fabs(u*u*u))))
            return false;
    }
    if(numeric(disc,0,0)<0) {
#else
    if(op(disc) != NUM || op(q) != NUM || op(p) != NUM) return false;
    if(num(disc) < 0) {
#endif
        E rad = root2(neg(p));
        E angle = unary(ACOS,divide(q,mul(neg(p),rad)));
        for(int j = -1; j <= 1; ++j) {
            E t = add(angle,mul(integer(2*j),cas_pi()));
            E cosine = unary(COS,divide(t,integer(3)));
            r[j+1] = sub(mul(mul(integer(2),rad),cosine),h);
        }
    } else {
        E disc_root = root2(disc);
        E u,v;
#ifdef CAS_GIII
        if(extended) {
            /* Select the larger radicand, and use u*v=-p for the
               other cube root. This also handles q close to sqrt(D). */
            if(numeric(q,0,0)<0) {
                v=cube_root(sub(q,disc_root));
                u=zero(v)?integer(0):divide(neg(p),v);
            } else {
                u=cube_root(add(q,disc_root));
                v=zero(u)?integer(0):divide(neg(p),u);
            }
        } else
#endif
        {
            u=cube_root(add(q,disc_root));
            v=cube_root(sub(q,disc_root));
        }
        E z = add(u,v);
#ifdef CAS_GIII
        /* Avoid catastrophic cancellation in the real root. */
        if(extended && numeric(p,0,0)>0 &&
           fabs(numeric(z,0,0))<.01*fabs(numeric(u,0,0)))
            z=divide(mul(integer(2),q),add(p,add(mul(u,u),mul(v,v))));
#endif
        E re = sub(mul(rat(-1,2),z),h);
        E im = imaginary(mul(mul(sub(u,v),rat(1,2)),root2(integer(3))));
        r[0] = sub(z,h);
        r[1] = sub(re,im);
        r[2] = add(re,im);
    }
    return true;
}

static bool binomial(const Poly *p, E *out)
{
    int n = p->d;
    for(int j = 1; j < n; ++j) if(!zero(p->c[j])) return false;
#ifdef CAS_GIII
    E a=p->c[0],b=p->c[n];
    if((op(a)!=NUM && op(a)!=WIDE) || (op(b)!=NUM && op(b)!=WIDE)) return false;
    int phase=(num64(a)<0)==(num64(b)<0);
    E radius=power(root_quotient(unary(ABS,a),unary(ABS,b)),rat(1,n));
#else
    E k = divide(neg(p->c[0]),p->c[n]);
    if(op(k) != NUM) return false;
    int phase=num(k)<0;
    E radius = power(unary(ABS,k),rat(1,n));
#endif
    for(int j = 0; j < n; ++j) {
        E t = mul(rat(2*j+phase,n),cas_pi());
        out[j] = mul(radius,add(unary(COS,t),imaginary(unary(SIN,t))));
    }
    return true;
}

/* A quartic reduced by x = y-h often contains only even powers. For
   conjugate y^2, take their square roots using real arithmetic so the
   returned expressions remain usable by the matrix code. */
static bool biquadratic(const Poly *f, E *out)
{
    E a = f->c[4], h = divide(f->c[3],cas_scale(4,a));
    E b = divide(f->c[2],a), c = divide(f->c[1],a), d = divide(f->c[0],a);
    E h2 = mul(h,h);
    E odd = sub(c,mul(mul(integer(2),h),sub(b,cas_scale(4,h2))));
    if(!isint(odd,0) && !(zero(h) && zero(c))) return false;
    E p = sub(b,cas_scale(6,h2));
    E q = add(cas_sub_mul(d,c,h),mul(h2,sub(b,cas_scale(3,h2))));
    if(numeric(sub(mul(p,p),cas_scale(4,q)),0,0) < 0) {
        E mag = mul(rat(1,2),root2(q));
        E t = mul(rat(1,4),p);
        E x = root2(sub(mag,t)), y = imaginary(root2(add(mag,t)));
        for(int j = 0; j < 4; ++j)
            out[j] = add(sub(j&2 ? x : neg(x),h),j&1 ? y : neg(y));
    } else {
#ifdef CAS_GIII
        Poly g={2,(E[]){q,p,integer(1)}};
#else
        Poly g = {2,{q,p,integer(1)}};
#endif
        E y[2];
        quadratic(&g,y);
        for(int j = 0; j < 2; ++j) {
            E v = root2(y[j]);
            out[j*2] = sub(neg(v),h);
            out[j*2+1] = sub(v,h);
        }
    }
    return true;
}

#ifdef CAS_GIII
/* Ferrari's construction. Factor the depressed quartic
   into (z^2+s*z+u)(z^2-s*z+v) using the positive resolvent root m=s^2.
   A rational m keeps the output particularly small. With a non-real
   constant any nonzero resolvent root works. Prefer the largest modulus. */
static bool complex_cardano(const Poly *g,E *out);
static bool scalar_value(E f,CasRoot *v);
static bool quartic_inner(const Poly *f,E *out,bool nonreal)
{
    for(int i=nonreal;i<=4;i++)
        if(!exact_real_tree(f->c[i]) || !isfinite(numeric(f->c[i],0,0))) return false;
    E a=f->c[4],h=divide(f->c[3],cas_scale(4,a));
    E b=divide(f->c[2],a),c=divide(f->c[1],a),d=divide(f->c[0],a);
    E two=integer(2),four=integer(4),hh=mul(h,h);
    E p=sub(b,cas_scale(6,hh));
    E q=sub(c,mul(mul(two,h),sub(b,mul(four,hh))));
    E r=add(cas_sub_mul(d,h,c),mul(hh,sub(b,cas_scale(3,hh))));
    if(zero(q)) return false;
    Poly g={3,(E[]){neg(mul(q,q)),sub(mul(p,p),mul(four,r)),mul(two,p),integer(1)}};
    E m=0,w[3];
    if(nonreal) {
        if(!complex_cardano(&g,w)) return false;
        double best=0;
        for(int j=0;j<3;j++) {
            CasRoot z;
            if(!scalar_value(w[j],&z)) return false;
            double t=hypot(z.x,z.y);
            if(t>best) { m=w[j]; best=t; }
        }
        if(!m) return false;
    } else if(rational_factor(g.c,3,w)==1) {
        E t=divide(neg(w[0]),w[1]);
        if(numeric(t,0,0)>0) m=t;
    }
    if(!m) {
        if(!cubic(&g,w)) return false;
        double best=0;
        for(int j=0;j<3;j++) {
            double t=numeric(w[j],0,0);
            if(isfinite(t) && t>best) { m=w[j]; best=t; }
        }
    }
    if(!m || op(m)==REAL) return false;
    E s=root2(m),u=neg(cas_add_mul(m,two,p)),v=divide(mul(two,q),s);
    for(int i=0;i<2;i++) {
        E center=sub(divide(i?s:neg(s),two),h);
        E offset=divide(root2(i?sub(u,v):add(u,v)),two);
        out[2*i]=sub(center,offset);
        out[2*i+1]=add(center,offset);
    }
    return true;
}
static bool quartic(const Poly *f,E *out)
{
    return quartic_inner(f,out,false);
}
#endif

/* Compute roots outside the exact rules with simultaneous Aberth iteration.
   For high degrees start near the largest coefficient scale. Starting at
   twice that radius would spend O(n) sweeps just contracting the circle. */
#ifdef CAS_GIII
typedef CasRoot Cx;
#else
typedef struct { double x,y; } Cx;
#endif
static Cx minusz(Cx a, Cx b) { return (Cx){a.x-b.x, a.y-b.y}; }
static Cx timesz(Cx a, Cx b) { return (Cx){a.x*b.x-a.y*b.y, a.x*b.y+a.y*b.x}; }
static double norm2(Cx a) { return a.x*a.x+a.y*a.y; }
static Cx invz(Cx a) { double s = norm2(a); return (Cx){a.x/s,-a.y/s}; }

#ifdef CAS_GIII
/* A handful of powers (e.g. z^256-z-1) is much cheaper than a full
   Horner sweep with software doubles. Evaluate both f and f' directly. */
static Cx cx_power(Cx z,int k)
{
    Cx y={1,0};
    while(k) {
        tick();
        if(k&1) y=timesz(y,z);
        if(k>>=1) z=timesz(z,z);
    }
    return y;
}

/* Exact polynomial roots and matrix entries store complex values as
   ordinary scalar expressions. Keep real subexpressions on numeric()'s
   real branches (in particular negative bases with odd denominators). */
static bool scalar_value(E f,Cx *v);
static __attribute__((noinline)) bool scalar_ray(E f,Cx *v) {
    E info=right(f),pair=left(info);
    Cx z;
    if(!scalar_value(left(pair),&z)) return false;
    double a=numeric(right(pair),0,0);
    int ok=cas_ray_series(info,z,a,v);
    if(ok<0 || ok==1) return ok==1;
    return scalar_value(left(f),v) && (!ok || cas_ray_safe(info,z,a,*v));
}
static bool scalar_value(E f,Cx *v)
{
    tick();
    double x=numeric(f,0,0);
    if(isfinite(x)) { *v=(Cx){x,0}; return true; }
    int k=op(f);
    if(k>=CONJ_FN && k<=IM_FN) {
        Cx z;
        if(!scalar_value(left(f),&z)) return false;
        *v=k==CONJ_FN?(Cx){z.x,-z.y}:(Cx){k==RE_FN?z.x:z.y,0};
        return true;
    }
    if(k==PSI720) {
        Cx z;
        return scalar_value(right(f),&z) && cas_complex_psi720(numeric(left(f),0,0),z,right(f),v);
    }
    if(k==RAY_VALUE) return scalar_ray(f,v);
    if(k>=ERF_FN && k<=ZETA_FN && contains_kind(left(f),IMAG)) {
        extern bool cas_complex_special629(int,CasRoot,CasRoot *);
        Cx z;
        return scalar_value(left(f),&z) && cas_complex_special629(k,z,v);
    }
    if(k==MUL || k==FINITE_PRODUCT) {
        extern bool cas_gamma_conjugates(E,CasRoot *);
        if(cas_gamma_conjugates(f,v)) return true;
    }
    /* Never undo a rejected joint error estimate by evaluating the
       two ill-conditioned halves of a pole sum separately. */
    if(k==SUB && op(left(f))==POLE_TRACE && pole_trace_complete(f)) return false;
    if(k==IMAG) { *v=(Cx){0,1}; return true; }
    if((k>=SIN && k<=TANH) || k==LOG || k==ABS) {
        Cx z;
        /* Real-domain failures remain failures unless the argument
           itself specifies a complex continuation. */
        if(!scalar_value(left(f),&z) || (!z.y && !contains_kind(left(f),IMAG))) return false;
        return cas_wave720(k,z,v);
    }
    if((k<ADD || k>NEG) && k!=SQRT && k!=EXP) return false;
    Cx a,b;
    if(!scalar_value(left(f),&a)) return false;
    if(k==NEG) *v=(Cx){-a.x,-a.y};
    else if(k==EXP || k==SQRT) return cas_wave720(k,a,v);
    else {
        if(k==POW) {
            E e=right(f);
            if(op(e)!=NUM) {
                extern bool cas_cpow629(CasRoot,CasRoot,CasRoot *);
                return scalar_value(e,&b) && (a.y || b.y || contains_kind(f,IMAG))
                       && cas_cpow629(a,b,v);
            }
            if(den(e)!=1) {
                /* numeric() has already taken a real odd root if one
                   exists. A complex algebraic fibre uses a principal
                   root; all branches are supplied by roots of unity. */
                double r=hypot(a.x,a.y),u=scalar(e);
                if(!r && u<=0) return false;
                double mag=pow(r,u),theta=u*atan2(a.y,a.x);
                *v=(Cx){mag*cos(theta),mag*sin(theta)};
                return isfinite(v->x) && isfinite(v->y);
            }
            int n=num(e);
            if(n>=0) { *v=cx_power(a,n); return isfinite(v->x) && isfinite(v->y); }
            b=cx_power(a,-n);
            a=(Cx){1,0};
        } else if(!scalar_value(right(f),&b)) return false;
        if(k==ADD) *v=(Cx){a.x+b.x,a.y+b.y};
        else if(k==SUB) *v=minusz(a,b);
        else if(k==MUL) *v=timesz(a,b);
        else {
            double m=fabs(b.x)>fabs(b.y)?fabs(b.x):fabs(b.y);
            if(!m || !isfinite(m)) return false;
            b.x/=m; b.y/=m;
            *v=timesz((Cx){a.x/m,a.y/m},invz(b));
        }
    }
    return isfinite(v->x) && isfinite(v->y);
}

bool cas_solve_value(E f,CasRoot *v) { return scalar_value(f,v); }
extern E cas_common_roots(E *eq,int n,E x);
extern int cas_polynomial_multi(E *,E *,int,int,E **,int);
extern int cas_polynomial_pair(E *eq,E *vars,int m,E **output,int stride);

E cas_numeric_scalar(E f)
{
    /* Evaluate a bounded rational tree once, before either operand
       overflows or a shorter compensated sum rounds away the result. */
    if(op(f)>=ADD && op(f)<=NEG &&
       (op(f)==POW || op(left(f))>=ADD || op(right(f))>=ADD)) {
        /* A sum, difference or ratio must still evaluate as a whole. */
        double d=op(f)==POW?lit_ratio_power755(f,false):NAN;
        if(!isfinite(d)) d=lit_decimal754(f);
        if(isfinite(d)) return real(d);
    }
    if(op(f)==MUL && op(left(f))==REAL && op(right(f))==POW &&
       isint(left(right(f)),10) && cas_exact_den(right(right(f)))==1 &&
       num(right(right(f)))< -307) return f;
    if(contains_kind(f,GAMMA_UPPER)){
        extern E cas_tiny_tail76(E);
        E y=cas_tiny_tail76(f);
        if(y) return y;
    }
    /* A denominator much smaller than either term can round to
       zero before the compensated sum sees it. Form the exact norm. */
    if(op(f)==SUB || (op(f)==DIV && op(right(f))==SUB)) {
        extern E cas_solve_pivot724(E);
        if(op(f)==SUB) f=cas_solve_pivot724(f);
        else {
            E q=cas_solve_pivot724(right(f));
            if(q!=right(f)) f=node(DIV,left(f),q);
        }
    }
    Cx v;
    if(!scalar_value(f,&v)) return 0;
    if(!v.y) {
        extern double cas_accurate_sum(E,double);
        return real(cas_accurate_sum(f,v.x));
    }
    E y=imaginary(real(v.y));
    return v.x?add(real(v.x),y):y;
}

static Cx sparse_value(const double *a,const int *index,int count,int n,Cx z,Cx *dy)
{
    Cx y={a[0],0};
    *dy=(Cx){0,0};
    for(int i=0;i<=count;i++) {
        int j=i?index[i-1]:n;
        double c=i?a[j]:1;
        Cx t=cx_power(z,j-1);
        t.x*=c; t.y*=c;
        dy->x+=j*t.x; dy->y+=j*t.y;
        t=timesz(t,z);
        y.x+=t.x; y.y+=t.y;
    }
    return y;
}
#endif

/* Lifting a root y of F requires solving G(x)-y, which has a complex
   constant and real higher coefficients. A failed trial must leave the caller
   free to try the original polynomial instead. */
static const char *iterate(const Poly *f,E *out,Cx *raw,const Cx *constant)
{
    int n = f->d;
#ifdef CAS_GIII
    unsigned work=8000000;
    if((unsigned)n>work/(unsigned)n) return "Roots not converged";
    double imag=0;
    double *a=scratch(n*sizeof *a),radius=0;
    Cx *z=raw?raw:scratch(n*sizeof *z);
#else
    (void)constant;
    double a[MAXDEG+1], radius = 0;
    Cx z[MAXDEG];
#endif
    double lead = numeric(f->c[n],0,0);
    for(int i = 0; i < n; ++i) {
        a[i] = numeric(f->c[i],0,0)/lead;
        double magnitude=fabs(a[i]);
#ifdef CAS_GIII
        if(!i && constant) {
            a[0]=constant->x/lead;
            imag=constant->y/lead;
            magnitude=hypot(a[0],imag);
        }
#endif
        if(!isfinite(magnitude)) return "Real coeffs needed";
        double s = 2*pow(magnitude,1.0/(n-i));
        if(s > radius) radius = s;
    }
    if(radius <= 0 || !isfinite(radius)) return "Root scale";
#ifdef CAS_GIII
    if(n>SPARSE_CUTOFF) radius*=0.5;
    /* One work unit covers a Horner step and a pair interaction. Limit
       total arithmetic, rather than admitting only certain degrees. */
    int stalled=0;
    double best=INFINITY;
#endif
    for(int i = 0; i < n; ++i) {
#ifdef CAS_GIII
        if(n>SPARSE_CUTOFF) {
            if(a[i]) a[i]/=pow(radius,n-i);
        } else
#endif
        for(int j = i; j < n; ++j) a[i] /= radius;
#ifdef CAS_GIII
        if(!isfinite(a[i]) || (!a[i] && !zero(f->c[i]))) return "Root scale";
#endif
        double t = 6.283185307179586*(i+0.27)/n;
        z[i] = (Cx){cos(t),sin(t)};
    }
#ifdef CAS_GIII
    if(constant) {
        for(int i=0;i<n;i++) imag/=radius;
        if(!isfinite(imag) || (!imag && constant->y) || (!a[0] && constant->x))
            return "Root scale";
    }
    int count=0,*index=NULL;
    unsigned char *stable=NULL;
    if(n>SPARSE_CUTOFF) {
        stable=scratch(n);
        for(int j=1;j<n;j++) if(a[j]) count++;
        if(count && count<=n/16) {
            index=scratch(count*sizeof *index);
            int k=0;
            for(int j=n-1;j>0;j--) if(a[j]) index[k++]=j;
        }
    }
#endif
    for(int k = 0; ; ++k) {
        tick();
        if(k >= 72+(n>8?2*n:0)) return "Roots not converged";
        bool settled = true;
#ifdef CAS_GIII
        double worst=0;
#endif
        for(int i = 0; i < n; ++i) {
#ifdef CAS_GIII
            tick();
            if(stable && stable[i]>=2) continue;
            if(work<(unsigned)n) return "Roots not converged";
            work-=n;
#endif
            Cx y = {1,0}, dy = {0,0}, corr = {0,0};
#ifdef CAS_GIII
            if(index) y=sparse_value(a,index,count,n,z[i],&dy);
            else
#endif
            for(int j = n-1; j >= 0; --j) {
#ifdef CAS_GIII
                if(!(j&1)) tick();
#endif
                dy = timesz(dy,z[i]);
                dy.x += y.x; dy.y += y.y;
                y = timesz(y,z[i]);
                y.x += a[j];
            }
#ifdef CAS_GIII
            y.y+=imag;
#endif
            if(!norm2(y)) continue;
            for(int j = 0; j < n; ++j) if(j != i) {
#ifdef CAS_GIII
                if(!(j&1)) tick();
#endif
                Cx t = minusz(z[i],z[j]);
                if(norm2(t)) corr = minusz(corr,invz(t));
            }
            Cx deno = timesz(y,corr);
            deno.x += dy.x; deno.y += dy.y;
            if(!norm2(deno)) return "Roots not converged";
            Cx delta = timesz(y,invz(deno));
            z[i] = minusz(z[i],delta);
            if(!isfinite(norm2(z[i]))) return "Root scale";
            if(norm2(delta) > 1e-25 * norm2(z[i])) settled = false;
#ifdef CAS_GIII
            if(stable) stable[i]=norm2(delta)<=1e-25*norm2(z[i])?stable[i]+1:0;
            if(norm2(delta)>worst) worst=norm2(delta);
#endif
        }
        if(settled) break;
#ifdef CAS_GIII
        if(n>SPARSE_CUTOFF) {
            if(worst<best*0.95) { best=worst; stalled=0; }
            else if(++stalled>=16) return "Roots not converged";
        }
#endif
    }
    for(int i = 0; i < n; ++i) {
#ifdef CAS_GIII
        /* Test the scaled backward error, even if a step rounded to zero. */
        Cx value={1,0};
        double norm=1,mod=sqrt(norm2(z[i]));
        if(index) {
            Cx derivative;
            value=sparse_value(a,index,count,n,z[i],&derivative);
            norm=pow(mod,n)+fabs(a[0]);
            for(int t=0;t<count;t++) norm+=fabs(a[index[t]])*pow(mod,index[t]);
        } else for(int j=n-1;j>=0;j--) {
            if(!(j&1)) tick();
            value=timesz(value,z[i]); value.x+=a[j];
            norm=norm*mod+fabs(a[j]);
        }
        value.y+=imag;
        norm+=fabs(imag);
        if(!isfinite(norm) || norm==0 ||
           fabs(value.x)+fabs(value.y)>1e-10*norm) return "Roots not converged";
#endif
        double re = radius*z[i].x, im = radius*z[i].y;
        if(raw) {
            raw[i]=(Cx){re,fabs(im)<=1e-13*fabs(re)?0:im};
            continue;
        }
        if(fabs(im) <= 1e-12*fabs(re)) out[i] = real(re);
        else if(fabs(re) <= 1e-12*fabs(im)) out[i] = imaginary(real(im));
        else out[i] = add(real(re),imaginary(real(im)));
    }
    return NULL;
}
static const char *approximate(const Poly *f,E *out,Cx *raw)
{
#ifdef CAS_GIII
    int saved=scratch_mark();
#endif
    const char *error=iterate(f,out,raw,NULL);
#ifdef CAS_GIII
    scratch_release(saved);
#endif
    return error;
}

#ifdef CAS_GIII
/* Root sums use the unrounded complex roots and need no CAS output
   nodes. Remove the possible simple root at zero before scaling. */
static const char *raw_zeros(E *coeff,int n,CasRoot *roots)
{
    while(n && zero(coeff[0])) { *roots++=(Cx){0,0}; n--; coeff++; }
    return n?approximate(&(Poly){n,coeff},NULL,roots):NULL;
}
bool cas_try_zeros71(E *coeff,int n,CasRoot *roots)
{
    return raw_zeros(coeff,n,roots)==NULL;
}
void cas_polynomial_zeros(E *coeff,int n,CasRoot *roots)
{
    const char *error=raw_zeros(coeff,n,roots);
    if(error) fail(error);
}

/* A geometric sum 1+Y+...+Y^d, Y=+/-x^k, has exactly the directions
   Y^(d+1)=1 other than Y=1. Avoid numerical iteration or an unnecessary
   factorization into cyclotomic factors. */
static bool geometric_roots(const Poly *p,E *out)
{
    int n=p->d,k=1;
    while(k<n && zero(p->c[k])) k++;
    if(k==n || n%k || op(p->c[0])!=NUM) return false;
    E a=p->c[0],b=p->c[k];
    bool alt=b!=a;
    if(alt && b!=neg(a)) return false;
    for(int j=1;j<=n;j++)
        if(j%k?!zero(p->c[j]):p->c[j]!=((j/k)&1?b:a)) return false;
    int d=n/k+1,m=n+k,count=0;
    for(int j=0;j<m;j++) {
        int h=2*j+(alt && (d&1));
        if(h%(2*d)==(alt?d:0)) continue;
        E t=mul(rat(h,m),cas_pi());
        out[count++]=add(unary(COS,t),imaginary(unary(SIN,t)));
    }
    return count==n;
}

/* Split the real and imaginary parts of the radical formulas below
   without evaluating either part. Their denominators are all real. */
static bool components(E f,E *re,E *im)
{
    int k=op(f);
    if(k==IMAG) { *re=integer(0); *im=integer(1); return true; }
    if(isfinite(numeric(f,0,0))) {
        *re=f; *im=integer(0); return exact_real_tree(f);
    }
    if(k==NEG) {
        if(!components(left(f),re,im)) return false;
        *re=neg(*re); *im=neg(*im); return true;
    }
    E a,b,c,d;
    if(k<ADD || k>DIV || !components(left(f),&a,&b) ||
       !components(right(f),&c,&d)) return false;
    if(k==MUL) { *re=sub(mul(a,c),mul(b,d)); *im=add(mul(a,d),mul(b,c)); }
    else if(k==DIV) {
        if(!zero(d)) return false;
        *re=divide(a,c); *im=divide(b,c);
    } else { *re=binary(k,a,c); *im=binary(k,b,d); }
    return true;
}

/* Solve F(x^k) with 2 <= deg F <= 4. All k arguments must be used for
   each root, including negative real odd roots and conjugate pairs. */
static __attribute__((noinline)) bool composed_roots(const Poly *p,E *out)
{
    int k=p->d;
    for(int j=1;j<p->d && k>1;j++) if(!zero(p->c[j])) k=(int)gcd64(k,j);
    int n=p->d/k;
    if(k<2 || n<2 || n>4) return false;
    E coeff[5],r[4],pi=cas_pi();
    for(int i=0;i<=n;i++) {
        coeff[i]=p->c[i*k];
        if(!exact_real_tree(coeff[i])) return false;
    }
    Poly f={n,coeff};
    if(n==2) quadratic(&f,r);
    else if(n==3) { if(!cubic(&f,r)) return false; }
    else if(!biquadratic(&f,r) && !quartic(&f,r)) return false;
    for(int i=0;i<n;i++) {
        E a,b,t,radius;
        if(!components(r[i],&a,&b)) return false;
        if(k==2) {
            E s=root2(r[i]);
            *out++=neg(s); *out++=s;
            continue;
        }
        if(zero(b)) {
            bool negative=numeric(a,0,0)<0;
            t=negative?pi:integer(0);
            radius=power(negative?neg(a):a,rat(1,k));
        } else {
            /* For a quadratic conjugate pair its product is c/a. */
            E norm=n==2?divide(coeff[0],coeff[2]):add(mul(a,a),mul(b,b));
            E mod=unary(SQRT,norm);
            t=unary(ACOS,divide(a,mod));
            if(numeric(b,0,0)<0) t=neg(t);
            radius=power(norm,rat(1,2*k));
        }
        if(!exact_real_tree(radius) || !isfinite(numeric(t,0,0))) return false;
        for(int j=0;j<k;j++) {
            E theta=divide(cas_add_mul(t,integer(2*j),pi),integer(k));
            *out++=mul(radius,add(unary(COS,theta),imaginary(unary(SIN,theta))));
        }
    }
    return true;
}

/* On an even degree, recognize P(x)=x^m Q(x+b/x). Determine
   |b| from the endpoints, then prove the sign and every coefficient
   relation a[m-j]=b^j a[m+j]. In even m the endpoints alone do not
   distinguish b from -b. The ordinary reciprocal case also works
   for identical exact non-rational coefficients. */
static E exact_magnitude(E,int);
E cas_reciprocal730(const E *p,int m,E *c)
{
    const E *a=p+m;
    E b=integer(1);
    int j=1;
    while(j<=m && a[-j]==a[j]) j++;
    if(j<=m) {
        if(!exact_number(a[-m]) || !exact_number(a[m]) ||
           zero(a[-m]) || zero(a[m])) return 0;
        E r=divide(a[-m],a[m]);
        if(!exact_number(r) || !(b=exact_magnitude(r,m))) return 0;
        for(int sign=1;;sign=-1) {
            E u=integer(1);
            for(j=1;j<=m;j++) {
                u=mul(u,b);
                if(!exact_number(u) || !exact_number(a[j]) ||
                   !exact_number(a[-j]) || mul(u,a[j])!=a[-j]) break;
            }
            if(j>m) break;
            if(sign<0) return 0;
            b=neg(b);
        }
    }
    /* When both signs are possible, prefer the one that eliminates
       the next even power. This keeps binomial reductions sparse. */
    if(m>4 && !(m&1)) {
        for(j=1;j<m && zero(a[j]);j+=2) {}
        if(j>m && a[m-2]==neg(mul(cas_scale(m,b),a[m]))) b=neg(b);
    }
    /* Eliminate descending powers of t. In t^j=(x+b/x)^j the
       coefficient of x^(j-2k) is binom(j,k)*b^k. The lower half of
       the Laurent polynomial is forced by the proved symmetry. */
    for(j=0;j<=m;j++) c[j]=a[j];
    for(j=m;j>1;j--) if(!zero(c[j])) {
        E u=integer(1);
        for(int k=1;k<=j/2;k++) {
            u=mul(mul(u,b),rat(j-k+1,k));
            if(!exact_number(u)) return 0;
            c[j-2*k]=cas_sub_mul(c[j-2*k],u,c[j]);
        }
    }
    return b;
}

static bool stable_lift(const Poly *,E *,const Cx *,const Cx *);
static bool projective_roots(const Poly *,E *);
static void sort_roots(E *,int);
static bool reciprocal_inner(const Poly *p,E *out)
{
    int m=p->d/2;
    E c[ROOT_DEG/2+1],y[ROOT_DEG/2],two=integer(2);
    E b=cas_reciprocal730(p->c,m,c);
    if(!b) return false;
    for(int i=0;i<=m;i++) if(!exact_real_tree(c[i])) return false;
    Poly f={m,c};
    if(m==3) { if(!cubic(&f,y)) return false; }
    else if(m==4) { if(!biquadratic(&f,y) && !quartic(&f,y)) return false; }
    else if(!binomial(&f,y) && !geometric_roots(&f,y) &&
            !composed_roots(&f,y) && !cas_dickson_roots71(c,m,y) &&
            !projective_roots(&f,y) &&
            ((m&1) || !reciprocal_inner(&f,y))) return false;
    for(int i=0;i<m;i++) {
        E z=y[i],v=root2(sub(mul(z,z),cas_scale(4,b)));
        out[2*i]=divide(sub(z,v),two);
        out[2*i+1]=divide(add(z,v),two);
    }
    if(m<=4 && isint(b,1)) return true;
    /* The central coefficient can be an exact real expression. Only
       the conditioning check needs its scalar value. */
    Poly check=*p;
    for(int j=0;j<=p->d;j++) if(!exact_number(p->c[j])) {
        if(check.c==p->c) {
            check.c=scratch_try((p->d+1)*sizeof(E));
            if(!check.c) return false;
            memcpy(check.c,p->c,(p->d+1)*sizeof(E));
        }
        double a=numeric(p->c[j],0,0);
        if(!isfinite(a)) return false;
        check.c[j]=real(a);
    }
    return stable_lift(&check,out,NULL,NULL);
}

static bool reciprocal_roots(const Poly *p,E *out)
{
    if((p->d&1) || p->d<6 || p->d>ROOT_DEG) return false;
    CasCheckpoint cp=cas_checkpoint();
    bool ok=reciprocal_inner(p,out);
    scratch_release(cp.mem);
    if(!ok) rewind_pool(cp.pool);
    return ok;
}

/* A branch-safe Cardano step for a non-real constant in a monic cubic.
   For z^3+3pz-2q=0, choose a nonzero cube root of either q+/-sqrt(D).
   Never choose the two cube roots independently: rotate u by all three
   roots of unity and put v=-p/u.  Their product is then always -p. */
static bool complex_cardano(const Poly *g,E *out)
{
    E h=divide(g->c[2],integer(3)),h2=mul(h,h);
    E p=sub(divide(g->c[1],integer(3)),h2);
    E q=sub(divide(sub(mul(h,g->c[1]),g->c[0]),integer(2)),mul(h,h2));
    E d=root2(add(mul(q,q),mul(p,mul(p,p))));
    E a=add(q,d),b=sub(q,d);
    Cx u,v;
    if(!scalar_value(a,&u) || !scalar_value(b,&v)) return false;
    if(!norm2(u) && !norm2(v)) return false;
    E r=power(norm2(u)>=norm2(v)?a:b,rat(1,3));
    E w=imaginary(mul(rat(1,2),root2(integer(3))));
    for(int j=0;j<3;j++) {
        E t=j?mul(r,add(rat(-1,2),j==1?w:neg(w))):r;
        out[j]=sub(sub(t,divide(p,t)),h);
    }
    return true;
}

/* Synthetic division of a large expanded integer polynomial would
   otherwise intern a node for every intermediate coefficient.  Keep
   only the outer coefficients if each update stays an exact integer.
   Return -1 to retry with the rational arithmetic below. */
static int integer_composition(const Poly *p,Poly *f,const Poly *g)
{
    int n=p->d,s=g->d;
    for(int k=1;k<s;k++) if(op(g->c[k])!=NUM) return -1;
    int64_t *a=scratch_try((n+1)*sizeof(*a));
    if(!a) return -1;
    for(int i=0;i<=n;i++) {
        E c=p->c[i];
        if(op(c)!=WIDE && (cas_exact_den(c)!=1)) return -1;
        a[i]=num64(c);
    }
    for(int i=0;i<f->d;i++,a+=s,n-=s) {
        f->c[i]=integer64(a[0]);
        for(int j=n;j>=s;j--) {
            tick();
            if(!a[j]) continue;
            for(int k=1;k<s;k++) {
                int d=den(g->c[k]),u=num(g->c[k]),r=j-s+k;
                int64_t q=a[j],t;
                if(d>1) {
                    if(q%d) return -1;
                    q/=d;
                }
                if(__builtin_mul_overflow(q,(int64_t)u,&t) ||
                   __builtin_sub_overflow(a[r],t,&a[r]) || a[r]==INT64_MIN) return -1;
            }
        }
        for(int j=1;j<s;j++) if(a[j]) return 0;
    }
    f->c[f->d]=integer64(a[0]);
    return 1;
}

/* Normalize P=F(G) with G monic and G(0)=0.  Given deg G=s and
   deg F=m, the top s coefficients of P/P_n must agree with G^m.
   Logarithmic differentiation of the reversed series gives a triangular
   recurrence.  Recover F by repeated monic division, requiring *constant*
   remainders throughout.  No numerical decision enters the identity. */
static bool decompose_poly(const Poly *p,Poly *f,Poly *g)
{
    int n=p->d,m=f->d,s=g->d;
    E *a=scratch((n+1)*sizeof(E));
    memcpy(a,p->c,(n+1)*sizeof(E));
    g->c[s]=integer(1);
    for(int i=1;i<s;i++) {
        E z=integer(0);
        for(int j=1;j<=i;j++) {
            E r=mul(integer((m+1)*j-m*i),a[n-j]);
            z=cas_add_mul(z,r,g->c[s-i+j]);
        }
        z=divide(z,mul(integer(m*i),a[n]));
        if(!exact_number(z)) return false;
        g->c[s-i]=z;
    }
    if(n>=12) {
        int saved=scratch_mark();
        int result=integer_composition(p,f,g);
        scratch_release(saved);
        if(result>=0) return result;
    }
    for(int i=0;i<m;i++) {
        f->c[i]=a[0];
        for(int j=n;j>=s;j--) for(int k=1;k<s;k++) {
            int r=j-s+k;
            a[r]=cas_sub_mul(a[r],a[j],g->c[k]);
            if(!exact_number(a[r])) return false;
        }
        for(int j=1;j<s;j++) if(!zero(a[j])) return false;
        a+=s;
        n-=s;
    }
    f->c[m]=a[0];
    return true;
}

static bool lifted_roots(const Poly *p,E *out,int s)
{
    int m=p->d/s;
    Poly g={s,scratch((s+1)*sizeof(E))},f={m,scratch((m+1)*sizeof(E))};
    if(!decompose_poly(p,&f,&g)) return false;
    E *y=scratch(m*sizeof(E));
    if(m==2) quadratic(&f,y);
    else if(m==3) { if(!cubic(&f,y)) return false; }
    else if(m==4) { if(!biquadratic(&f,y) && !quartic(&f,y)) return false; }
    else if(!binomial(&f,y) && !geometric_roots(&f,y) && !projective_roots(&f,y)) {
        Poly q;
        E h=center_poly(&f,&q);
        if(!h || !binomial(&q,y)) return false;
        for(int i=0;i<m;i++) y[i]=add(y[i],h);
    }
    for(int i=0;i<m;i++,out+=s) {
        g.c[0]=neg(y[i]);
        if(s==2) quadratic(&g,out);
        else if(s==3) {
            if(!cubic(&g,out) && !complex_cardano(&g,out)) return false;
        } else {
            bool nonreal=!isfinite(numeric(y[i],0,0));
            if((nonreal && m>2) || !quartic_inner(&g,out,nonreal)) return false;
        }
    }
    return true;
}

/* Radical formulas can be ill-conditioned.  Check each evaluation
   against the original coefficient scale before replacing iteration. */
static bool stable_lift(const Poly *p,E *r,const Cx *raw,const Cx *constant)
{
    /* Reconstruct the full product as well. A small residual alone
       would not distinguish a missing root from a duplicated one. */
    Cx *c=scratch_try((p->d+1)*sizeof(Cx));
    if(!c) return false;
    c[0].x=scalar(p->c[p->d]);
    double scale=fabs(c[0].x);
    for(int j=0;j<p->d;j++) {
        Cx z;
        if(raw) z=raw[j];
        else if(!scalar_value(r[j],&z)) return false;
        double a=scalar(p->c[p->d]),bound=fabs(a),t=hypot(z.x,z.y);
        Cx v={a,0};
        for(int k=p->d-1;k>=0;k--) {
            a=scalar(p->c[k]);
            v=timesz(v,z);
            v.x+=a;
            bound=t*bound+fabs(a);
        }
        if(constant) {
            v.x+=constant->x;
            v.y+=constant->y;
            bound+=hypot(constant->x,constant->y);
        }
        if(!isfinite(bound) || !(hypot(v.x,v.y)<=1e-10*bound)) return false;
        for(int k=j+1;k>0;k--) c[k]=minusz(c[k-1],timesz(c[k],z));
        c[0]=minusz((Cx){0,0},timesz(c[0],z));
        double mag=fabs(scalar(p->c[j]));
        if(mag>scale) scale=mag;
    }
    if(constant) {
        c[0]=minusz(c[0],*constant);
        double mag=hypot(constant->x,constant->y);
        if(mag>scale) scale=mag;
    }
    for(int j=0;j<p->d;j++)
        if(!(hypot(c[j].x-scalar(p->c[j]),c[j].y)<=1e-8*scale)) return false;
    return true;
}

/* An expanded binary form can hide a fractional linear change of
   variable. For s_j = [x^(n-j)]P / binom(n,j), the two-power family

     P = A(x+h+r)^n + B(x+h-r)^n

   is characterized by s_(j+2)=2h s_(j+1)+(r^2-h^2)s_j. Recover this
   order-two recurrence from four moments and prove it through the
   constant term. The second attempt includes A+B=0: the missing
   leading coefficient then represents the unique root at infinity. */
typedef struct {
    E h,r,phi,radius;
    int n,degree,phase,count;
    bool vertical,flip;
} Projective;

static bool two_powers(const E *p,int degree,int n,Projective *v)
{
    E s[4],h=0,t=0,det=0;
    int64_t bin=1;
    for(int j=0;j<=n;j++) {
        tick();
        E a=j||n==degree?p[n-j]:integer(0);
        if(!exact_number(a)) return false;
        if(j) {
            int u=n-j+1,g=gcd64(u,j);
            bin=(bin/(j/g))*(u/g);
        }
        a=divide(a,integer64(bin));
        if(op(a)!=NUM) return false;
        if(j<4) s[j]=a;
        if(j==3) {
            det=sub(mul(s[0],s[2]),mul(s[1],s[1]));
            if(!cas_exact_num(det)) return false;
            h=divide(sub(mul(s[0],s[3]),mul(s[1],s[2])),cas_scale(2,det));
            t=divide(sub(mul(s[2],s[2]),mul(s[1],s[3])),det);
            if(op(h)!=NUM || op(t)!=NUM ||
               cas_add_mul(cas_scale(2,mul(h,s[1])),t,s[0])!=s[2] ||
               cas_add_mul(cas_scale(2,mul(h,s[2])),t,s[1])!=s[3]) return false;
        } else if(j>3) {
            if(cas_add_mul(cas_scale(2,mul(h,s[3])),t,s[2])!=a) return false;
            s[2]=s[3]; s[3]=a;
        }
    }
    E d=add(t,mul(h,h)),b=sub(s[1],mul(h,s[0]));
    if(!cas_exact_num(d) || op(b)!=NUM) return false;
    E r=root2(num(d)<0?neg(d):d);
    *v=(Projective){.h=h,.r=r,.n=n,.degree=degree};
    /* w=(x+h+r)/(x+h-r) satisfies w^n=(b-s_0 r)/(b+s_0 r).
       With conjugate bases all solutions are real and cotangent is
       strictly decreasing on (0,pi). For a real base and w^n=+/-1
       the same construction describes a vertical line. */
    if(num(d)<0 || zero(s[0]) || zero(b)) {
        v->vertical=num(d)>0;
        v->count=v->vertical?degree%2:degree;
        v->phi=zero(s[0])?integer(0):unary(ATAN,divide(b,mul(s[0],r)));
        return exact_real_tree(v->phi);
    }
    /* Exchange the two bases so |w|<1. Both possible real values
       then lie on the same side of the pole in the inverse map. */
    v->flip=(num(b)<0)!=(num(s[0])<0);
    v->phase=num(det)>0;
    v->count=n&1?1:v->phase?0:2;
    E u=unary(ABS,b),z=mul(unary(ABS,s[0]),r);
    E q=divide(v->phase?sub(z,u):sub(u,z),add(u,z));
    if(!exact_real_tree(q)) return false;
    double mag=numeric(q,0,0);
    if(!(mag>0 && mag<1)) return false;
    v->radius=power(q,rat(1,n));
    if(v->flip) v->r=neg(r);
    return exact_real_tree(v->radius) && numeric(v->radius,0,0)<1;
}

static bool projective(const E *p,int n,Projective *v)
{
    if(n<5 || n>63 || !exact_number(p[n]) || zero(p[n]) || scratch_available()<3100) return false;
    if(zero(p[n-1]) && zero(p[n-2]) && zero(p[n-3])) return false;
    int saved=mark();
    if(two_powers(p,n,n,v)) return true;
    rewind_pool(saved);
    return two_powers(p,n,n+1,v);
}

static E inverse_projective(const Projective *v,int index)
{
    int n=v->n;
    if(v->phi) {
        int k=n-1-index;
        int m=n-(v->degree==n)-2*k;
        E theta;
        if(zero(v->phi)) theta=mul(rat(m,2*n),cas_pi());
        else {
            E quarter=divide(cas_pi(),integer(4));
            if(v->phi==quarter || v->phi==neg(quarter))
                theta=mul(rat(2*m+(v->phi==quarter?-1:1),4*n),cas_pi());
            else theta=divide(sub(mul(rat(m,2),cas_pi()),v->phi),integer(n));
        }
        E x=mul(v->r,unary(TAN,theta));
        return sub(v->vertical?imaginary(x):x,v->h);
    }
    E t=mul(rat(2*index+v->phase,n),cas_pi());
    E w=mul(v->radius,add(unary(COS,t),imaginary(unary(SIN,t))));
    return binary(v->flip?ADD:SUB,sub(v->r,v->h),
                  divide(cas_scale(v->flip?-2:2,v->r),sub(integer(1),w)));
}

E cas_projective_rank732(const E *p,int degree,int count,int i)
{
    CasCheckpoint cp=cas_checkpoint();
    Projective v;
    E y=0;
    if(projective(p,degree,&v) && count==v.count && i>=0 && i<count) {
        if(v.vertical) y=neg(v.h);
        else {
            if(!v.phi) {
                /* The real inverse is decreasing for r>0 and
                   increasing for r<0, including a negative odd root. */
                i=count==1?(v.phase?(v.n-1)/2:0):
                   (i==v.flip?0:v.n/2);
            }
            y=inverse_projective(&v,i);
        }
    }
    scratch_release(cp.mem);
    return retain_expr(cp.pool,y);
}

/* For P(x^k) lift every nonzero projective solution along the
   complete orbit of k-th roots of unity. A zero has multiplicity k. */
static bool projective_inner(const Poly *p,E *out)
{
    int n=p->d;
    if(!exact_number(p->c[n]) || zero(p->c[n])) return false;
    Projective v;
    if(projective(p->c,n,&v)) {
        for(int j=0;j<n;j++) out[j]=inverse_projective(&v,j);
        return true;
    }
    int k=n;
    for(int j=1;j<n && k>1;j++) if(!zero(p->c[j])) k=gcd64(k,j);
    if(k<=1 || n/k<5) return false;
    int d=n/k;
    E *c=scratch_try((d+1)*sizeof(E));
    if(!c) return false;
    for(int j=0;j<=d;j++) c[j]=p->c[k*j];
    if(!projective(c,d,&v)) return false;
    for(int j=0;j<d;j++) {
        E z=inverse_projective(&v,j);
        if(k==2) {
            E r=root2(z);
            *out++=neg(r);
            *out++=r;
            continue;
        }
        bool negative=numeric(z,0,0)<0;
        E radius=power(negative?neg(z):z,rat(1,k));
        for(int i=0;i<k;i++) {
            E a=mul(rat(2*i+negative,k),cas_pi());
            *out++=mul(radius,add(unary(COS,a),imaginary(unary(SIN,a))));
        }
    }
    return true;
}

static bool projective_roots(const Poly *p,E *out)
{
    if(p->d<5 || p->d>63 || scratch_available()<3100) return false;
    CasCheckpoint cp=cas_checkpoint();
    bool ok=projective_inner(p,out);
    for(int j=0;ok && j<p->d;j++) ok=!contains_kind(out[j],REAL);
    ok=ok && stable_lift(p,out,NULL,NULL);
    scratch_release(cp.mem);
    if(ok) cas_retain_many(cp.pool,out,p->d);
    else rewind_pool(cp.pool);
    return ok;
}

/* Generic isolation may run out of exact integer headroom even when
   the conjugate chart gives an ordered n-tuple. Build and validate
   every branch before exposing any of them through a real index. */
int cas_projective_real732(E *p,int degree,E *out)
{
    Poly f={degree,p};
    if(!projective_roots(&f,out)) return -1;
    int m=0;
    for(int j=0;j<degree;j++) if(!contains_kind(out[j],IMAG)) {
        if(!isfinite(numeric(out[j],0,0))) return -1;
        if(m && zero(out[j]) && zero(out[m-1])) continue;
        out[m++]=out[j];
    }
    sort_roots(out,m);
    return m;
}

/* For an exact decomposition P=F(G), lifting the roots numerically
   should take place in the two lower degrees, not in the expanded P.
   The inner solves differ only in their complex constant terms. This
   also avoids printing tens of thousands of characters of repeated
   subexpressions for a quartic over a cubic or quartic radical. */
static bool numeric_fibres(const Poly *p,Cx *z,int s)
{
    int m=p->d/s;
    Poly g={s,scratch((s+1)*sizeof(E))},f={m,scratch((m+1)*sizeof(E))};
    if(!decompose_poly(p,&f,&g)) return false;
    Cx *y=scratch(m*sizeof(Cx));
    /* G(0)=0 can leave all outer roots near one large offset. Move
       the origin exactly before the iteration, then undo the shift. */
    Poly t;
    E h=center_poly(&f,&t);
    if(h && zero(t.c[0])) h=0;
    int saved=scratch_mark();
    if(iterate(h?&t:&f,NULL,y,NULL)) return false;
    if(h) for(int i=0;i<m;i++) y[i].x+=scalar(h);
    if(!stable_lift(&f,NULL,y,NULL)) return false;
    g.c[0]=integer(0);
    for(int j=0;j<m;j++) {
        scratch_release(saved);
        Cx c={-y[j].x,-y[j].y};
        Cx *r=z+j*s;
        if(iterate(&g,NULL,r,&c) || !stable_lift(&g,NULL,r,&c)) return false;
    }
    scratch_release(saved);
    return stable_lift(p,NULL,z,NULL);
}

/* Rejected attempts leave neither partial lists nor coefficient nodes.
   Every numerical answer is checked against P, not just its factors. */
static __attribute__((noinline)) bool numeric_composition(const Poly *p,E *out)
{
    int n=p->d;
    if(n<6 || n>64) return false;
    for(int i=0;i<=n;i++) if(!exact_number(p->c[i])) return false;
    CasCheckpoint check_pool=cas_checkpoint();
    int pool=check_pool.pool,saved=check_pool.mem;
    Cx *z=scratch_try(n*sizeof(Cx));
    if(!z) return false;
    int mem=scratch_mark();
    bool ok=false;
    for(int s=2;!ok && s<=16 && 2*s<=n;s++) if(n%s==0 && n/s<=12) {
        ok=numeric_fibres(p,z,s);
        cas_rewind(mem,pool);
    }
    if(ok) for(int j=0;j<n;j++) {
        /* REAL terms tell the display that these roots are approximate. */
        E a=real(z[j].x);
        if(z[j].y) a=add(a,imaginary(real(z[j].y)));
        out[j]=a;
    }
    scratch_release(saved);
    return ok;
}

static __attribute__((noinline)) bool nested_roots(const Poly *p,E *out)
{
    int n=p->d;
    if(n>32) return false;
    for(int i=0;i<=n;i++) if(!exact_number(p->c[i])) return false;
    CasCheckpoint check_pool=cas_checkpoint();
    int pool=check_pool.pool,saved=check_pool.mem;
    Poly q;
    E h=center_poly(p,&q);
    bool ok=h && !zero(q.c[0]) && (binomial(&q,out) ||
        geometric_roots(&q,out) || composed_roots(&q,out) || reciprocal_roots(&q,out));
    if(ok) for(int i=0;i<n;i++) out[i]=add(out[i],h);
    for(int s=2;!ok && s<=4;s++) if(n%s==0 && n/s<=8) {
        cas_rewind(saved,pool);
        ok=lifted_roots(p,out,s);
    }
    ok=ok && stable_lift(p,out,NULL,NULL);
    scratch_release(saved);
    if(ok) return true;
    rewind_pool(pool);
    return false;
}
#endif
static const char *finish_roots(const Poly *p, E *out)
{
    if(p->d == 1) out[0] = divide(neg(p->c[0]),p->c[1]);
    else if(p->d == 2) quadratic(p,out);
    else if(p->d == 3 && cubic(p,out)) return NULL;
    else if(p->d >= 4 && binomial(p,out)) return NULL;
    else if(p->d == 4 && biquadratic(p,out)) return NULL;
#ifdef CAS_GIII
    else if(p->d == 4 && quartic(p,out)) return NULL;
    else if(p->d>4 && composed_roots(p,out)) return NULL;
    else if(reciprocal_roots(p,out)) return NULL;
    else if(p->d>4 && nested_roots(p,out)) return NULL;
    else if(p->d>4 && cas_dickson_roots71(p->c,p->d,out)) return NULL;
    else if(p->d>4 && projective_roots(p,out)) return NULL;
    else if(numeric_composition(p,out)) return NULL;
#endif
    else return approximate(p,out,NULL);
    return NULL;
}

static void sort_roots(E *out,int degree)
{
    /* Stable real order, complex or unevaluated roots after the real ones. */
    for(int i = 1; i < degree; ++i) {
        E e = out[i];
        double v = numeric(e,0,0);
        if(!isfinite(v)) continue;
        int j = i;
        while(j && !(numeric(out[j-1],0,0) <= v)) {
            out[j] = out[j-1];
            --j;
        }
        out[j] = e;
    }
}

int poly_roots(const E *coef, int degree, E *out)
{
#ifdef CAS_GIII
    if(degree<1) return 0;
    if((size_t)degree>scratch_available()/sizeof(E)) return fail("Workspace limit");
    int start=scratch_mark();
    Poly p={degree,scratch((degree+1)*sizeof(E))};
#else
    if(degree < 1 || degree > MAXDEG) return 0;
    Poly p = {.d=degree};
#endif
    for(int i = 0; i <= degree; ++i) p.c[i] = coef[i];
    trim(&p);
    degree = p.d;
    int n = 0;
#ifdef CAS_GIII
    if(p.d>4 && projective_roots(&p,out)) {
        sort_roots(out,degree);
        scratch_release(start);
        return degree;
    }
    while(p.d && zero(p.c[0])) { out[n++]=integer(0); p.c++; p.d--; }
#else
    while(p.d && zero(p.c[0])) {
        out[n++] = integer(0);
        --p.d;
        for(int i = 0; i <= p.d; ++i) p.c[i] = p.c[i+1];
    }
#endif
#ifdef CAS_GIII
    /* No need to split roots of unity into high-degree cyclotomic factors
       only to lose their exact trigonometric form in numerical iteration. */
    if((p.d>8 && binomial(&p,out+n)) || (p.d>4 && geometric_roots(&p,out+n))) {
        sort_roots(out,degree);
        scratch_release(start);
        return degree;
    }
    int saved=scratch_mark();
    IntPoly *a=integers(p.d),*b=integers(p.d),*q=integers(p.d);
#else
    IntPoly aa,bb,qq,*a=&aa,*b=&bb,*q=&qq;
#endif
    const char *error=NULL;
#ifdef CAS_GIII
    bool split_attempt=false;
#endif
    if(p.d && integer_poly(&p,a)) {
        while(a->d > 2 && proper_factor(a,b,q,NULL)) {
            Poly part;
#ifdef CAS_GIII
            part.c=p.c;
            split_attempt=true;
#endif
            to_poly(b,&part);
            error=finish_roots(&part,out+n);
            if(error) break;
            n += b->d;
            copy_intpoly(a,q);
#ifdef CAS_GIII
            /* Reuse exactly the same root handles for every copy,
               even when the factor required numerical iteration. */
            while(a->d>=b->d && divides(a,b,q)) {
                memcpy(out+n,out+n-b->d,b->d*sizeof(E));
                n+=b->d;
                copy_intpoly(a,q);
            }
#endif
        }
        to_poly(a,&p);
    }
#ifdef CAS_GIII
    else if(p.d>1) {
        if(parameter_polynomial(&p,0,out+n)) p.d=0;
        else {
            int pool=mark();
            Poly t;
            E h=center_poly(&p,&t);
            if(h && integer_poly(&t,a)) {
                int m=poly_roots(t.c,t.d,out+n);
                for(int j=0;j<m;j++) out[n+j]=add(out[n+j],h);
                p.d=0;
            } else rewind_pool(pool);
        }
    }
    scratch_release(saved);
#endif
#ifdef CAS_GIII
    /* A rational factor can cross several fibres of a composition and
       leave a high-degree remainder. Prefer small exact factors first,
       but try the original polynomial before approximating that tail. */
    if(!error && n && p.d>4 && degree>=8 && degree<=ROOT_DEG && !zero(coef[0])) {
        Poly whole={degree,scratch((degree+1)*sizeof(E))};
        memcpy(whole.c,coef,(degree+1)*sizeof(E));
        E *v=scratch(degree*sizeof(E));
        if((degree<=16 && nested_roots(&whole,v)) || reciprocal_roots(&whole,v)) {
            memcpy(out,v,degree*sizeof(E));
            p.d=0;
        }
    }
#endif
    if(!error && p.d) error=finish_roots(&p,out+n);
#ifdef CAS_GIII
    /* A rational split can cut across G's fibres. Recover the whole
       decomposition on a failed factor, leaving successful exact
       factorizations and multiplicities unchanged. */
    if(error && split_attempt && degree<=64 && !zero(coef[0])) {
        Poly whole={degree,scratch((degree+1)*sizeof(E))};
        memcpy(whole.c,coef,(degree+1)*sizeof(E));
        if(numeric_composition(&whole,out)) error=NULL;
    }
#endif
    if(error) fail(error);
    sort_roots(out,degree);
#ifdef CAS_GIII
    scratch_release(start);
#endif
    return degree;
}

#ifdef CAS_GIII
/* Preserve explicit products and multiplicities. Expanding (x-9)^32
   would destroy its rational coefficients long before finding one root. */
typedef struct { E f; int times; } Term;
static int term_count(E f)
{
    if(op(f)==MUL) {
        int a=term_count(left(f)),b=term_count(right(f));
        if((size_t)(a+b)>scratch_available()/sizeof(Term)) fail("Workspace limit");
        return a+b;
    }
    if(op(f)==POW && cas_exact_den(right(f))==1 && num(right(f))>0)
        return term_count(left(f));
    return 1;
}
static int terms(E f,E x,Term *parts,E *constant)
{
    int n=1;
    parts[0]=(Term){f,1};
    *constant=integer(1);
    for(int i=0;i<n;) {
        E a=parts[i].f;
        int k=parts[i].times;
        if(!depends(a,x)) {
            *constant=mul(*constant,cas_pow_int(a,k));
            parts[i]=parts[--n]; continue;
        }
        if(op(a)==MUL) {
            parts[i].f=left(a);
            parts[n++]=(Term){right(a),k};
        } else if(op(a)==POW && cas_exact_den(right(a))==1 && num(right(a))>0) {
            if(num(right(a))>INT_MAX/k) fail("Exponent overflow");
            parts[i]=(Term){left(a),k*num(right(a))};
        } else i++;
    }
    return n;
}
static E *root_buffer(E f,E x)
{
    int n=degree_bound(f,x);
    if(n>(CAS_OUTPUT-2)/2) fail("Output limit");
    return scratch((n?n:1)*sizeof(E));
}
#endif

static int find_roots(E f, E x, E *out)
{
    Poly p;
#ifdef CAS_GIII
    int saved=scratch_mark();
    if(op(f)==MUL || op(f)==POW) {
        int size=0;
        int bound=degree_bound(f,x);
        Term *parts=scratch(term_count(f)*sizeof *parts);
        E c;
        int n=terms(f,x,parts,&c);
        if(zero(c)) return fail("All values");
        for(int j=0;j<n;j++) {
            int part=scratch_mark();
            extract(parts[j].f,x,&p,0);
            if(!p.d && zero(p.c[0])) return fail("All values");
            if(!p.d) { scratch_release(part); continue; }
            if(parts[j].times>(bound-size)/p.d) return fail("Workspace limit");
            int got=poly_roots(p.c,p.d,out+size);
            for(int k=1;k<parts[j].times;k++)
                memcpy(out+size+k*got,out+size,got*sizeof(E));
            size+=got*parts[j].times;
            scratch_release(part);
        }
        scratch_release(saved);
        if(!size) return fail("No solution");
        sort_roots(out,size);
        return size;
    }
#endif
    extract(f,x,&p,0);
#ifdef CAS_GIII
    if(!p.d && contains_kind(p.c[0],VAR)) return fail("Need parameters");
#endif
    if(!p.d) return fail(zero(p.c[0]) ? "All values" : "No solution");
    int n=poly_roots(p.c,p.d,out);
#ifdef CAS_GIII
    scratch_release(saved);
#endif
    return n;
}

static E equation(E expr)
{
    if(op(expr) == EQ) return sub(left(expr),right(expr));
    if(op(expr) >= LT && op(expr) <= NE) return fail("Need equality");
    if(op(expr) == LIST) return fail("Expected scalar");
    return expr;
}

#ifdef CAS_GIII
/* High powers stay sparse. Use A*t^zeros*(t^n-c), t=x-shift, where n=0
   represents a pure monomial. No coefficient array sized to the exponent
   is needed for gcd, root enumeration or a repeated linear factor. */
typedef struct { E base,shift,lead,c; int n,zeros; } Sparse;
typedef struct { E base,shift,lead; int d; } Mono;

static E strip_scale(E f,E *scale)
{
    E a=integer(1);
    while(op(f)==NEG || (op(f)==MUL && exact_number(left(f))) ||
          (op(f)==DIV && exact_number(right(f)))) {
        if(op(f)==NEG) { a=neg(a); f=left(f); }
        else if(op(f)==MUL) { a=mul(a,left(f)); f=right(f); }
        else { a=divide(a,right(f)); f=left(f); }
    }
    *scale=a;
    return f;
}

static bool monomial(E f,E x,Mono *m)
{
    E a;
    f=strip_scale(f,&a);
    if(exact_number(f)) {
        *m=(Mono){x,integer(0),mul(a,f),0};
        return exact_number(m->lead);
    }
    int d=1;
    if(op(f)==POW) {
        E e=right(f);
        if(cas_exact_den(e)!=1 || num(e)<1) return false;
        d=num(e); f=left(f);
    }
    E shift=integer(0);
    if(f!=x) {
        if((op(f)==ADD || op(f)==SUB) && left(f)==x && !depends(right(f),x))
            shift=op(f)==SUB?right(f):neg(right(f));
        else if(op(f)==ADD && right(f)==x && !depends(left(f),x))
            shift=neg(left(f));
        else return false;
    }
    *m=(Mono){f,shift,a,d};
    return exact_number(a) && !zero(a);
}

static bool sparse_form(E f,E x,Sparse *out)
{
    Mono a,b;
    E scale;
    f=strip_scale(f,&scale);
    if((op(f)==ADD || op(f)==SUB) && monomial(left(f),x,&a)
       && monomial(right(f),x,&b)) {
        if(op(f)==SUB) b.lead=neg(b.lead);
        if(a.d<b.d) { Mono swap=a; a=b; b=swap; }
        if(a.d==b.d || (b.d && a.base!=b.base)) return false;
        E c=divide(neg(b.lead),a.lead);
        if(!exact_number(c) || zero(c)) return false;
        *out=(Sparse){a.base,a.shift,a.lead,c,a.d-b.d,b.d};
    } else {
        if(!monomial(f,x,&a)) return false;
        *out=(Sparse){a.base,a.shift,a.lead,integer(0),0,a.d};
    }
    if(!isint(scale,1)) out->lead=mul(scale,out->lead);
    return exact_number(out->lead);
}

/* Return an exact positive integer nth root, or zero. For n>=63 the only
   positive nth power representable by a signed 64-bit coefficient is 1. */
static int64_t exact_nth(int64_t v,int n)
{
    if(n==1 || v==1) return v;
    if(n>62) return 0;
    int64_t l=2,h=INT64_C(1)<<((62+n)/n);
    if(v<h) h=v;
    while(l<=h) {
        int64_t t=(l+h)/2,value=1;
        bool overflow=false;
        for(int i=0;i<n && value<=v;i++)
            if(__builtin_mul_overflow(value,t,&value)) { overflow=true; break; }
        if(!overflow && value==v) return t;
        if(overflow || value>v) h=t-1;
        else l=t+1;
    }
    return 0;
}
static E exact_magnitude(E a,int n)
{
    int64_t t=num64(a);
    int64_t p=exact_nth(t<0?-t:t,n),q=op(a)==WIDE?1:exact_nth(den(a),n);
    return p && q?rational64(p,q):0;
}

/* A quadratic in a monic inner polynomial can have a wide constant
   even when each of its factors fits the ordinary integer algorithm.
   Compute the split of A*G^2+B*G+C in the coefficient domain. */
static E wide_composition(const Poly *p,E x)
{
    int n=p->d,s=n/2;
    if(!s || s>16 || (n&1)) return 0;
    for(int i=0;i<=n;i++) if(!exact_number(p->c[i])) return 0;
    Poly g={s,scratch((s+1)*sizeof(E))},f={2,scratch(3*sizeof(E))};
    if(!decompose_poly(p,&f,&g)) return 0;
    E a=f.c[2],b=f.c[1],c=f.c[0],r;
    E z=add(a,c);
    if(z==b) r=integer(-1);
    else if(z==neg(b)) r=integer(1);
    else {
        E b0=divide(b,integer(2)),a0=a,d;
        if(exact_number(b0) && (op(b0)==WIDE || den(b0)==1))
            d=sub(mul(b0,b0),mul(a,c));
        else {
            b0=b;
            a0=mul(integer(2),a);
            d=sub(mul(b,b),mul(integer(4),mul(a,c)));
        }
        if(!exact_number(d) || num64(d)<0) return 0;
        E w=zero(d)?integer(0):exact_magnitude(d,2);
        if(!w) return 0;
        r=divide(sub(w,b0),a0);
    }
    if(!exact_number(r)) return 0;
    E q=cas_add_mul(b,a,r);
    if(!exact_number(q) || mul(neg(r),q)!=c) return 0;
    /* (G-r)(A*G+q).  Check all scaled coefficients before returning
       either factor and only recurse on a strictly lower degree. */
    IntPoly *v=integers(s);
    E product=integer(1);
    for(int i=0;i<2;i++) {
        g.c[0]=i?q:neg(r);
        if(i) for(int j=1;j<=s;j++) {
            g.c[j]=mul(a,g.c[j]);
            if(!exact_number(g.c[j])) return 0;
        }
        E t=integer_poly(&g,v)?factor_poly(&g,x):wide_binomial(&g,x);
        product=mul(product,t?t:poly_expr(&g,x));
    }
    return product;
}

/* Both constructions below are identities of polynomials, including
   at parameter values where roots merge. Coefficients containing a
   denominator depending on a parameter are deliberately not packed. */
static bool variables(E f,unsigned *set)
{
    tick();
    int k=op(f);
    if(k==NUM || k==WIDE) return true;
    if(k==VAR) {
        int j=letter(f)-'a';
        if(j<0 || j>=26) return false;
        *set|=1u<<j;
        return true;
    }
    if(k<ADD || k>NEG || !variables(left(f),set)) return false;
    E b=right(f);
    if(k==NEG) return true;
    if(k==DIV) return exact_number(b) && !zero(b);
    if(k==POW) return cas_exact_den(b)==1 && num(b)>0;
    return variables(b,set);
}

/* P(x)=sum q_i x^(s*i) Y^(d-i). Work with the much smaller Q(z).
   This avoids a quadratic degree expansion for x^n-a^n, for example.
   No division by Y is needed, even for lifting the roots when s=1. */
static E homogeneous(const Poly *p,Poly *q,int *stride)
{
    int n=p->d,step=0,weight=0;
    if(!exact_number(p->c[n])) return 0;
    E y=0;
    for(int i=0;i<n;i++) if(!zero(p->c[i])) {
        E scale,f=strip_scale(p->c[i],&scale);
        int e=1;
        if(op(f)==POW) { e=num(right(f)); f=left(f); }
        if(exact_number(f) || !exact_number(scale)) return 0;
        if(!i) {
            y=f;
            int g=gcd64(e,n);
            step=n/g;
            weight=e/g;
        }
        if(!step || f!=y || i%step || (int64_t)e*step!=(int64_t)(n-i)*weight)
            return 0;
        q->c[i/step]=scale;
    }
    if(!step || (step==n && op(y)!=VAR)) return 0;
    *stride=step;
    q->d=n/step;
    q->c[q->d]=p->c[n];
    return cas_pow_int(y,weight);
}

/* Encode the parameters in the low digits of the exponent. The first
   one doubles as the temporary variable and is never substituted. */
static bool encode(const Poly *p,unsigned vars,Poly *q,Packing *pack)
{
    int width=1;
    for(int i=0;i<26;i++) if((vars>>i)&1) {
        int d=0;
        E t=var('a'+i);
        for(int j=0;j<=p->d;j++) {
            int h=polynomial_order(p->c[j],t);
            if(h<0) return false;
            if(h>d) d=h;
        }
        if(d<1 || d>=200/(p->d*width) || pack->count>=8) return false;
        pack->name[pack->count]=t;
        pack->radix[pack->count++]=d+1;
        width*=d+1;
    }
    if(!pack->count) return false;
    pack->stride=width;
    q->d=width*(p->d+1)-1;
    q->c=scratch_try((q->d+1)*sizeof(E));
    if(!q->c) return false;
    E t=pack->name[0],z=integer(0);
    for(int i=0;i<=p->d;i++) {
        int space=scratch_mark();
        E term=p->c[i];
        for(int j=1,m=pack->radix[0];j<pack->count;m*=pack->radix[j++])
            term=subst(term,pack->name[j],cas_pow_int(t,m));
        QFrac row;
        if(!qf_read(term,t,&row) || row.q.d || row.p.d>=width) return false;
        for(int j=0;j<width;j++) q->c[i*width+j]=j<=row.p.d?row.p.c[j]:z;
        scratch_release(space);
    }
    trim(q);
    return q->d/width==p->d;
}

/* A small change of origin in x avoids accidental powers of t and
   shared univariate factors. It preserves every parameter degree. */
static bool translate(IntPoly *a,int w,int shift)
{
    if(shift) for(int i=w;i<=a->d;i+=w) for(int j=a->d-w;j>=i-w;j--) {
        int64_t t=a->c[j]+(int64_t)shift*a->c[j+w];
        if(t>INT_MAX || t< -INT_MAX) return false;
        a->c[j]=t;
    }
    return true;
}
static void unpack(const IntPoly *a,const Packing *pack,Poly *f)
{
    int w=pack->stride;
    f->d=a->d/w;
    for(int i=0;i<=f->d;i++) {
        E c=integer(0);
        int sign=0;
        for(int j=w-1;j>=0;j--) {
            int k=i*w+j;
            if(k>a->d || !a->c[k]) continue;
            if(!sign) sign=a->c[k]<0?-1:1;
            int v=sign*a->c[k];
            E t=integer(v<0?-v:v);
            for(int l=0,d=j;l<pack->count && d;l++) {
                int r=pack->radix[l];
                if(d%r) t=mul(t,power(pack->name[l],integer(d%r)));
                d/=r;
            }
            c=v<0?sub(c,t):add(c,t);
        }
        f->c[i]=sign<0?neg(c):c;
    }
}

/* For x^n=C take the real odd root first, followed by square roots.
   A single such root and every n-th root of unity give the complete
   multiset, including all n zeros when C specializes to zero. */
static bool parameter_roots(const Poly *f,E *out)
{
    int n=f->d;
    if(n<1 || !exact_number(f->c[n])) return false;
    if(n<=2) { finish_roots(f,out); return true; }
    bool numeric=true,bin=true;
    for(int i=0;i<n;i++) {
        if(!exact_number(f->c[i])) numeric=false;
        if(i && !zero(f->c[i])) bin=false;
    }
    if(numeric) return poly_roots(f->c,n,out)==n;
    if(!bin) {
        /* Parameter-dependent quadratics in x^k.  Both fibres remain
           necessary even when the discriminant specializes to zero. */
        if(n&1 || n<6) return false;
        int k=n/2;
        for(int i=1;i<n;i++) if(i!=k && !zero(f->c[i])) return false;
        E y[2];
        quadratic(&(Poly){2,(E[]){f->c[0],f->c[k],f->c[n]}},y);
        return cas_power_fibre(y[0],k,out) && cas_power_fibre(y[1],k,out+k);
    }
    E c=divide(neg(f->c[0]),f->c[n]);
    int r=n;
    while(!(r&1)) r/=2;
    E z=power(c,rat(1,r));
    while(r<n) { z=root2(z); r*=2; }
    for(int j=0;j<n;j++) {
        E t=mul(rat(2*j,n),cas_pi());
        out[j]=mul(z,add(unary(COS,t),imaginary(unary(SIN,t))));
    }
    return true;
}

bool cas_power_fibre(E value,int n,E *out)
{
    Poly p={n,scratch((n+1)*sizeof(E))};
    p.c[0]=neg(value);
    for(int i=1;i<n;i++) p.c[i]=integer(0);
    p.c[n]=integer(1);
    return parameter_roots(&p,out);
}

static E lift_parameters(const Poly *p,E x,E *out,unsigned vars)
{
    int n=p->d,s=0;
    E z=integer(0),one=integer(1);
    Poly coeff={0,scratch((n+1)*sizeof(E))};
    for(int i=0;i<=n;i++) coeff.c[i]=z;
    E y=homogeneous(p,&coeff,&s);
    Packing layout={0},*pack=y?NULL:&layout;
    if(y) {
        if(out && s==1) {
            if(!(n>4 && binomial(&coeff,out)) && poly_roots(coeff.c,n,out)!=n) return 0;
            for(int i=0;i<n;i++) out[i]=mul(y,out[i]);
            return one;
        }
        if(out && s>1 && parameter_roots(p,out)) return one;
        if(!out && coeff.d>=2) {
            int d=coeff.d;
            while(d>1 && zero(coeff.c[d-1])) d--;
            if(d==1 && (coeff.c[0]==coeff.c[coeff.d] || coeff.c[0]==neg(coeff.c[coeff.d])))
                return mul(coeff.c[coeff.d],power_factors(coeff.d,cas_pow_int(x,s),y,
                    coeff.c[0]==coeff.c[coeff.d]));
        }
    } else if(!encode(p,vars,&coeff,pack)) return 0;
    IntPoly *a=integers(coeff.d),*b=integers(coeff.d),*q=integers(coeff.d);
    if(!integer_poly(&coeff,a)) return 0;
    E denominator,product=content(coeff.c[coeff.d],a->c[a->d],&denominator);
    if(pack && !a->c[0]) {
        static const int8_t test[]={1,-1,2,-2,3,-3};
        for(size_t i=0;i<sizeof test;i++) {
            int64_t v=0;
            for(int j=p->d;j>=0;j--) {
                v=v*test[i]+a->c[j*pack->stride];
                if(v>INT_MAX || v< -INT_MAX) { v=0; break; }
            }
            if(v) { pack->shift=test[i]; break; }
        }
        if(!translate(a,pack->stride,pack->shift)) return 0;
    }
    Poly f={0,scratch((n+1)*sizeof(E))};
    int count=0;
    while(a->d) {
        bool found=proper_factor(a,b,q,pack);
        /* An accidental common factor in the image can mask a split.
           Try another translation before keeping this block intact. */
        if(!found && pack && a->d<=112 && a->d>=2*pack->stride) {
            int mem=scratch_mark();
            IntPoly *t=integers(a->d);
            int retry=pack->shift<2?2:3;
            copy_intpoly(t,a);
            if(translate(t,pack->stride,retry-pack->shift) &&
               proper_factor(t,b,q,pack)) {
                found=true;
                pack->shift=retry;
            }
            scratch_release(mem);
        }
        int multiplicity=1;
        if(!found) copy_intpoly(b,a);
        else {
            copy_intpoly(a,q);
            while(a->d>=b->d && divides(a,b,q) && compatible(b,q,pack)) {
                multiplicity++;
                copy_intpoly(a,q);
            }
        }
        if(y) {
            f.d=b->d*s;
            for(int i=0;i<=f.d;i++) f.c[i]=z;
            for(int i=0;i<=b->d;i++) if(b->c[i])
                f.c[i*s]=mul(integer(b->c[i]),power(y,integer(b->d-i)));
        } else {
            if(!translate(b,pack->stride,-pack->shift)) return 0;
            unpack(b,pack,&f);
        }
        if(out) {
            if(f.d>(n-count)/multiplicity || !parameter_roots(&f,out+count)) return 0;
            for(int j=1;j<multiplicity;j++)
                memcpy(out+count+j*f.d,out+count,f.d*sizeof(E));
            count+=multiplicity*f.d;
        } else product=mul(product,power(poly_expr(&f,x),integer(multiplicity)));
        if(!found) break;
    }
    if(out) return count==n?one:0;
    return denominator?node(DIV,product,denominator):product;
}

static E parameter_polynomial(const Poly *p,E x,E *out)
{
    unsigned vars=0;
    if(out && !exact_number(p->c[p->d])) return 0;
    for(int i=0;i<=p->d;i++) if(!variables(p->c[i],&vars)) return 0;
    if(!vars) return 0;
    int mem=scratch_mark(),saved=mark(),d=0;
    while(d<p->d && zero(p->c[d])) d++;
    Poly q={p->d-d,p->c+d};
    E r=q.d?lift_parameters(&q,x,out,vars):q.c[0];
    if(r && d && !out) r=mul(cas_pow_int(x,d),r);
    scratch_release(mem);
    if(!r) rewind_pool(saved);
    return r;
}


/* Directly take roots of the primitive endpoints. Forming their ratio
   first would round denominators greater than INT_MAX to a real. */
static E wide_binomial(const Poly *p,E x)
{
    E u=p->c[p->d],v=p->c[0];
    if((op(u)!=WIDE && op(v)!=WIDE) || !exact_number(u) || !exact_number(v) ||
       (op(u)==NUM && den(u)!=1) || (op(v)==NUM && den(v)!=1) || zero(v)) return 0;
    for(int i=1;i<p->d;i++) if(!zero(p->c[i])) return 0;
    int64_t a=num64(u),b=num64(v),g=gcd64(a,b);
    if(a<0) g=-g;
    a/=g; b/=g;
    bool plus=b>0;
    if(b<0) b=-b;
    for(int k=62;k>=2;k--) if(p->d%k==0 && (!plus || (k&1))) {
        int64_t l=exact_nth(a,k),r=exact_nth(b,k);
        if(!l || !r) continue;
        E t=mul(integer64(l),power(x,integer(p->d/k)));
        return mul(integer64(g),power_factors(k,t,integer64(r),plus));
    }
    return 0;
}

static E monic_sparse(const Sparse *a)
{
    E prefix=power(a->base,integer(a->zeros));
    if(!a->n) return prefix;
    return mul(prefix,sub(power(a->base,integer(a->n)),a->c));
}

static E sparse_gcd(const Sparse *a,const Sparse *b)
{
    if(!a->n && !a->zeros) return zero(a->lead)?monic_sparse(b):integer(1);
    if(!b->n && !b->zeros) return zero(b->lead)?monic_sparse(a):integer(1);
    if(a->base!=b->base) {
        /* For (x-h)^m a shared root must be h. Any nonzero root of a
           shifted binomial is simple. Avoid forming (h-shift)^n. */
        if(a->n && b->n) return 0;
        const Sparse *p=a->n?b:a,*q=a->n?a:b;
        E delta=sub(p->shift,q->shift);
        if(zero(delta))
            return power(p->base,integer(p->zeros<q->zeros?p->zeros:q->zeros));
        if(!q->n) return integer(1);
        if(!exact_number(delta)) return 0;
        E mag=exact_magnitude(q->c,q->n);
        bool negative=num64(delta)<0 && (q->n&1);
        return mag && mag==unary(ABS,delta) && negative==(num64(q->c)<0)
            ?p->base:integer(1);
    }
    int m=a->zeros<b->zeros?a->zeros:b->zeros;
    E prefix=cas_pow_int(a->base,m);
    if(!a->n || !b->n) return prefix;
    int g=(int)gcd64(a->n,b->n),p=a->n/g,q=b->n/g;
    /* gcd(p,q)=1, so a common nonzero root z forces z^g to be rational
       by Bezout's identity. Its magnitude and sign are both forced. */
    E u=exact_magnitude(a->c,p),v=exact_magnitude(b->c,q);
    if(!u || u!=v) return prefix;
    bool neg_a=num64(a->c)<0,neg_b=num64(b->c)<0;
    if((neg_a && !(p&1)) || (neg_b && !(q&1)) ||
       ((p&1) && (q&1) && neg_a!=neg_b)) return prefix;
    E common=binary(neg_a || neg_b?ADD:SUB,cas_pow_int(a->base,g),u);
    return mul(prefix,common);
}

static E sparse_factor(const Sparse *a)
{
    E lead=mul(a->lead,power(a->base,integer(a->zeros)));
    if(!a->n) return lead;
    if(a->n<=SPARSE_CUTOFF && op(a->c)==NUM) {
        Poly p={a->n,scratch((a->n+1)*sizeof(E))};
        p.c[0]=neg(a->c);
        for(int j=1;j<a->n;j++) p.c[j]=integer(0);
        p.c[a->n]=integer(1);
        return mul(lead,factor_poly(&p,a->base));
    }
    bool plus=num64(a->c)<0;
    if(isint(a->c,1) || isint(a->c,-1))
        return mul(lead,power_factors(a->n,a->base,integer(1),plus));
    /* Extract differences of perfect powers before considering an
       unexpanded binomial irreducible. Keep the original scale. */
    for(int k=op(a->c)==WIDE?62:30;k>=2;k--) if(a->n%k==0 && (!plus || k%2)) {
        E mag=exact_magnitude(a->c,k);
        if(!mag) continue;
        E x=power(a->base,integer(a->n/k));
        if(cas_exact_den(mag)>1) {
            x=mul(integer(den(mag)),x);
            lead=divide(lead,integer(den(a->c)));
            mag=integer(num(mag));
        }
        return mul(lead,power_factors(k,x,mag,plus));
    }
    if(!(a->n%4) && isint(a->c,-4)) {
        E t=power(a->base,integer(a->n/4)),twice=mul(integer(2),t);
        E v=add(power(t,integer(2)),integer(2));
        return mul(lead,mul(sub(v,twice),add(v,twice)));
    }
    return mul(a->lead,monic_sparse(a));
}

static void check_root_count(int n,int repeats)
{
    /* A printed list of k single-digit entries already needs 2*k+2 bytes. */
    if(n && repeats>(CAS_OUTPUT-2)/2/n) fail("Output limit");
}
static E repeat_root(E root,int count,E tail)
{
    for(int i=0;i<count;i++) tail=cons(root,tail);
    return tail;
}
static E sparse_roots(const Sparse *a,int repeats,E result)
{
    int n=a->n;
    check_root_count(n+a->zeros,repeats);
    if(!n) return repeat_root(a->shift,a->zeros*repeats,result);
    E radius=exact_magnitude(a->c,n);
    if(!radius) radius=power(unary(ABS,a->c),rat(1,n));
    int phase=num64(a->c)<0;
    E pi=cas_pi();
    /* Build directly in reverse order, excluding the one or two real
       directions. This avoids a quadratic sort and a large root vector. */
    for(int j=n-1;j>=0;j--) {
        int angle=2*j+phase;
        if(angle%n==0) continue;
        E t=mul(rat(angle,n),pi);
        E z=mul(radius,add(unary(COS,t),imaginary(unary(SIN,t))));
        result=repeat_root(add(a->shift,z),repeats,result);
    }
    if(!phase) result=repeat_root(add(a->shift,radius),repeats,result);
    result=repeat_root(a->shift,a->zeros*repeats,result);
    if((n&1)==phase) result=repeat_root(sub(a->shift,radius),repeats,result);
    return result;
}

static bool keep_sparse(const Sparse *s,E x)
{
    /* Expanding (x-h)^n-c before finding its roots can lose c entirely
       even when the user supplied only small exact integers. */
    return s->n+s->zeros>SPARSE_CUTOFF ||
           (s->n>=3 && s->base!=x && !zero(s->shift));
}

/* Preserve a parameter-dependent right hand side and the affine map
   before expansion.  A constant nonzero leading coefficient guarantees
   every specialization has precisely n roots with multiplicity. */
static E affine_fibre(E f,E x)
{
    int k=op(f);
    if(k!=ADD && k!=SUB) return 0;
    E a=left(f),b=right(f),c;
    if(!depends(a,x)) { E t=a; a=b; b=t; }
    a=strip_scale(a,&c);
    if(op(a)!=POW || left(a)==x || !exact_number(c) || zero(c) || depends(b,x))
        return 0;
    E e=right(a);
    if(cas_exact_den(e)!=1 || num(e)<3 || num(e)>SPARSE_CUTOFF ||
       polynomial_order(left(a),x)!=1) return 0;
    Poly t;
    extract(left(a),x,&t,0);
    if(t.d!=1 || !exact_number(t.c[1]) || zero(t.c[1])) return 0;
    int n=num(e);
    E *r=scratch(n*sizeof(E)),y=root_quotient(k==ADD?neg(b):b,c);
    if(!cas_power_fibre(y,n,r)) return 0;
    for(int i=0;i<n;i++) r[i]=root_quotient(sub(r[i],t.c[0]),t.c[1]);
    sort_roots(r,n);
    return list(r,n);
}

/* Keep small systems on the established preview and sorting paths.
   For large products, carry one descriptor per independent coordinate.
   Compression is lossless, including centre roots and variable order. */
static E solution_axis(int n,E c,E shift,int z) {
    E a[]={integer(n),c,shift,integer(z)};
    return list(a,z?4:zero(shift)?2:3);
}
static E sparse_axis(const Sparse *s,bool single,int64_t *count) {
    if(!exact_number(s->shift) || zero(s->lead)) return 0;
    int z=s->zeros;
    if(!single && z) z=1;
    *count=(int64_t)s->n+z;
    if(!s->n) return z?solution_axis(z,integer(0),s->shift,0):0;
    return solution_axis(s->n,s->c,s->shift,z);
}
/* A scaled affine base must cover every occurrence of the variable.
   Keeping the scale outside the nth root avoids forming a^n. */
static E scaled_axis(E f,E x,bool single,int64_t *count) {
    E a=f,scale;
    a=strip_scale(a,&scale);
    if(op(a)==ADD || op(a)==SUB) {
        E b=right(a);
        a=left(a);
        if(!depends(a,x) || (op(b)==POW && depends(b,x))) a=b;
        a=strip_scale(a,&scale);
    }
    if(op(a)!=POW || cas_exact_den(right(a))!=1) return 0;
    E base=left(a),t=var('~');
    if(base==x || depends(f,t) || polynomial_order(base,x)!=1) return 0;
    E g=subst(f,base,t);
    Sparse s;
    if(depends(g,x) || !sparse_form(g,t,&s) || zero(s.lead)) return 0;
    Poly p;
    extract(base,x,&p,0);
    if(p.d!=1 || !exact_number(p.c[1]) || zero(p.c[1]) || !exact_number(p.c[0])) return 0;
    E h=divide(sub(s.shift,p.c[0]),p.c[1]);
    if(!exact_number(h)) return 0;
    s.shift=h;
    if(num64(p.c[1])<0 && (s.n&1)) s.c=neg(s.c);
    if(!s.n || isint(p.c[1],1) || isint(p.c[1],-1))
        return sparse_axis(&s,single,count);
    int z=single?s.zeros:(s.zeros!=0);
    *count=(int64_t)s.n+z;
    E data[]={integer(s.n),s.c,h,integer(z),unary(ABS,p.c[1])};
    return list(data,5);
}
E cas_solution_radius(E c,int n) {
    E v=exact_magnitude(c,n);
    return v?v:power(unary(ABS,c),rat(1,n));
}
static E compact_scalar(const Sparse *s) {
    if((int64_t)s->n+s->zeros<=1024) return 0;
    int64_t count;
    E axis=sparse_axis(s,true,&count);
    return axis?cas_solution_table(integer64(count),axis):0;
}

static E large_polynomial(E f,E x,bool factor)
{
    Sparse s;
    if(sparse_form(f,x,&s) && keep_sparse(&s,x)) {
        if(factor) return sparse_factor(&s);
        E compact=compact_scalar(&s);
        return compact?compact:sparse_roots(&s,1,0);
    }
    if(!factor && polynomial_order(f,x)>SPARSE_CUTOFF) {
        CasCheckpoint saved=cas_checkpoint();
        int64_t n=0;
        E axis=scaled_axis(f,x,true,&n);
        if(axis && n>SPARSE_CUTOFF) return cas_solution_table(integer64(n),axis);
        cas_rewind(saved.mem,saved.pool);
    }
    if(!factor && (op(f)==ADD || op(f)==SUB)) {
        CasCheckpoint check_pool=cas_checkpoint();
        int pool=check_pool.pool,saved=check_pool.mem;
        E y=affine_fibre(f,x);
        scratch_release(saved);
        if(!y) rewind_pool(pool);
        return y;
    }
    E scale=integer(1);
    if(op(f)==NEG || op(f)==DIV) f=strip_scale(f,&scale);
    if(factor && op(f)!=POW && op(f)!=MUL && !isint(scale,1) &&
       exact_number(scale) && contains_kind(f,WIDE)) {
        /* A wide integer divided by the outer scale may not fit NUM. */
        Poly body;
        extract(f,x,&body,0);
        return mul(scale,factor_poly(&body,x));
    }
    if(op(f)!=POW && op(f)!=MUL) return 0;
    int saved=scratch_mark();
    Term *part=scratch(term_count(f)*sizeof *part);
    E coefficient;
    int count=terms(f,x,part,&coefficient);
    if(!isint(scale,1)) coefficient=mul(scale,coefficient);
    Poly p;
    int total=0;
    if(!factor) {
        if(zero(coefficient)) fail("All values");
        /* Preserve the established sorted small-root path. Check the
           final list size before multiplying any large multiplicities. */
        bool shifted=false;
        for(int j=0;j<count;j++) {
            int d;
            if(sparse_form(part[j].f,x,&s)) {
                d=s.n+s.zeros;
                if(keep_sparse(&s,x)) shifted=true;
            }
            else {
                int space=scratch_mark();
                extract(part[j].f,x,&p,0);
                if(!p.d && zero(p.c[0])) fail("All values");
                d=p.d;
                scratch_release(space);
            }
            check_root_count(d,part[j].times);
            total+=d*part[j].times;
            check_root_count(total,1);
        }
        if(!shifted && total<=SPARSE_CUTOFF) { scratch_release(saved); return 0; }
    }
    /* Factored products never need expansion or a degree-sized array.
       Build root lists backwards and release each factor's scratch space. */
    E answer=factor?coefficient:0;
    for(int i=0;i<count;i++) {
        Term t=part[factor?i:count-1-i];
        int space=scratch_mark();
        bool sparse=sparse_form(t.f,x,&s) && keep_sparse(&s,x);
        if(!sparse) extract(t.f,x,&p,0);
        if(factor) {
            E a=sparse?sparse_factor(&s):factor_poly(&p,x);
            answer=mul(answer,power(a,integer(t.times)));
        } else if(sparse) answer=sparse_roots(&s,t.times,answer);
        else if(p.d) {
            E *r=scratch(p.d*sizeof *r);
            int nr=poly_roots(p.c,p.d,r);
            for(int j=nr-1;j>=0;j--) answer=repeat_root(r[j],t.times,answer);
        }
        scratch_release(space);
    }
    if(!factor && total<=SPARSE_CUTOFF) {
        E *roots=scratch(total*sizeof(E));
        int n=0;
        for(E a=answer;a;a=right(a)) roots[n++]=left(a);
        sort_roots(roots,n);
        answer=list(roots,n);
    }
    scratch_release(saved);
    return answer;
}
#endif

#ifndef CAS_GIII
/* For two polynomial equations, eliminate an unknown when one coefficient
   is a nonzero constant. Return a list of distinct solution pairs. */
static E two_equations(const E *eq, const E *v)
{
    for(int i = 0; i <= 1; ++i) for(int j = 0; j <= 1; ++j) {
        Poly p;
        extract(eq[i],v[j],&p,0);
        if(p.d != 1 || depends(p.c[1],v[1-j])) continue;
        E answer = divide(neg(p.c[0]),p.c[1]);
        E f = subst(eq[1-i],v[j],answer);
        E roots[MAXDEG], pairs[MAXDEG];
        int n = find_roots(f,v[1-j],roots), count = 0;
        for(int k = 0; k < n; ++k) {
            bool repeated = false;
            for(int l = 0; l < k; ++l)
                if(same(roots[k],roots[l])) repeated = true;
            if(repeated) continue;
            E pair[2];
            pair[1-j] = roots[k];
            pair[j] = subst(answer,v[1-j],roots[k]);
            pairs[count++] = list(pair,2);
        }
        return list(pairs,count);
    }
    return fail("Need eliminable pair");
}
#else
static int distinct(E *roots,int count)
{
    int n=0;
    for(int i=0;i<count;i++) {
        int k=0;
        while(k<n && roots[k]!=roots[i]) k++;
        if(k==n) roots[n++]=roots[i];
    }
    return n;
}

/* A product P(x) H(y)=0 contributes two complete sets of fibres.
   Substitution into a resultant alone cannot reliably detect that
   H(sqrt(a)) vanishes, and may introduce divisions by a symbolic zero.
   Certify the product by comparing every coefficient over the parameter
   ring. Constant nonzero leading coefficients of the second equation
   prevent a free fibre at any specialization. */
static bool exact_input(E f)
{
    int k=op(f);
    if(k==REAL) return false;
    if(k<ADD) return true;
    if(k==NEG || k==SQRT) return exact_input(left(f));
    return k<=POW && exact_input(left(f)) && exact_input(right(f));
}

static int split_axes(E f,E g,E *vars,E **output,int stride)
{
    if(!exact_input(f) || !exact_input(g)) return 0;
    Poly a[2],b[2],p;
    for(int i=0;i<2;i++) {
        int d=polynomial_order(f,vars[i]),e=polynomial_order(g,vars[i]);
        if(d<1 || d>2 || e<1 || e>2) return 0;
        extract(g,vars[i],&b[i],0);
        if(!b[i].d || !exact_number(b[i].c[b[i].d])) return 0;
    }
    extract(f,vars[0],&p,0);
    if(!p.d) return 0;
    extract(p.c[p.d],vars[1],a+1,0);
    int h=a[1].d;
    if(!h || !exact_number(a[1].c[h])) return 0;
    a[0].d=p.d;
    a[0].c=scratch((p.d+1)*sizeof(E));
    for(int i=0;i<=p.d;i++) {
        Poly u;
        extract(p.c[i],vars[1],&u,0);
        if(u.d>h) return 0;
        E c=a[0].c[i]=u.d<h?integer(0):divide(u.c[h],a[1].c[h]);
        for(int j=0;j<=h;j++)
            if(!same(mul(c,a[1].c[j]),j>u.d?integer(0):u.c[j])) return 0;
    }
    E *rows=*output=scratch(8*stride*sizeof(E));
    int count=0;
    for(int j=0;j<2;j++) {
        Poly m=a[j],q=b[1-j],r[3];
        E xs[2];
        int nx=distinct(xs,poly_roots(m.c,m.d,xs));
        /* Reduce each coefficient modulo the known equation before
           substituting its roots, e.g. y^2-a becomes identically zero. */
        for(int k=0;k<=q.d;k++) {
            Poly *u=r+k;
            extract(q.c[k],vars[j],u,0);
            while(u->d>=m.d) {
                E t=divide(u->c[u->d],m.c[m.d]);
                for(int i=0;i<m.d;i++) {
                    int l=u->d-m.d+i;
                    u->c[l]=cas_sub_mul(u->c[l],t,m.c[i]);
                }
                u->d--;
            }
        }
        for(int i=0;i<nx;i++) {
            E c[3],ys[2];
            for(int k=0;k<=q.d;k++)
                c[k]=r[k].d?cas_add_mul(r[k].c[0],r[k].c[1],xs[i]):r[k].c[0];
            int ny=distinct(ys,poly_roots(c,q.d,ys));
            for(int k=0;k<ny;k++) {
                int l=0;
                while(l<count && (rows[l*stride+j]!=xs[i] ||
                                  rows[l*stride+1-j]!=ys[k])) l++;
                if(l<count) continue;
                rows[count*stride+j]=xs[i];
                rows[count*stride+1-j]=ys[k];
                count++;
            }
        }
    }
    return count;
}

/* Two equations of degree <=2 in x, with coefficients in y. Eliminate x
   via the resultant. Recover the lower degree equation at each y to avoid
   dividing by a vanishing leading coefficient. */
static int paired(E *eq,E *v,E **output,int stride)
{
    Poly *p=scratch(2*sizeof *p),*q=p+1;
    int j;
    for(j=0;j<2;j++) {
        extract(eq[0],v[j],p,0); extract(eq[1],v[j],q,0);
        if(p->d<=2 && q->d<=2) break;
    }
    if(j==2) return fail("Need eliminable pair");
    CasCheckpoint check_save=cas_checkpoint();
    int save=check_save.pool,space=check_save.mem;
    for(int k=0;k<2;k++) {
        int n=split_axes(eq[k],eq[1-k],v,output,stride);
        if(n) return n;
        cas_rewind(space,save);
    }
    if(p->d>q->d) { Poly *tmp=p; p=q; q=tmp; }
    E z=integer(0),x=v[j],y=v[1-j];
    for(int k=p->d+1;k<=2;k++) p->c[k]=z;
    for(int k=q->d+1;k<=2;k++) q->c[k]=z;
    E a=p->c[2],b=p->c[1],c=p->c[0],d=q->c[2],e=q->c[1],f=q->c[0];
    E r;
    if(!p->d) r=c;
    else if(q->d==1) r=sub(mul(b,f),mul(c,e));
    else if(p->d==1) r=add(mul(c,sub(mul(d,c),mul(e,b))),mul(f,mul(b,b)));
    else {
        E u=sub(mul(a,f),mul(c,d)),w=sub(mul(a,e),mul(b,d));
        r=sub(mul(u,u),mul(w,sub(mul(b,f),mul(c,e))));
    }
    E *roots=root_buffer(r,y);
    int nr=distinct(roots,find_roots(r,y,roots)),count=0;
    E *rows=*output=scratch(2*nr*stride*sizeof(E));
    for(int t=0;t<nr;t++) {
        E value=roots[t],xs[2];
        Poly h={2,(E[3]){0}},l={2,(E[3]){0}};
        for(int k=0;k<=2;k++) {
            h.c[k]=subst(p->c[k],y,value);
            l.c[k]=subst(q->c[k],y,value);
        }
        trim(&h); trim(&l);
        if(!h.d && p->d && !zero(h.c[0])) continue;
        if(!l.d && !zero(l.c[0])) continue;
        if(!h.d && !l.d) return fail("Free solution branch");
        if(h.d==2 && l.d==2) {
            E w=sub(mul(h.c[2],l.c[1]),mul(l.c[2],h.c[1]));
            E u=sub(mul(h.c[2],l.c[0]),mul(l.c[2],h.c[0]));
            if(!zero(w)) { h.d=1; h.c[1]=w; h.c[0]=u; }
            else if(!zero(u) && isfinite(numeric(u,0,0)) &&
                    fabs(numeric(u,0,0))>1e-10) continue;
        }
        const Poly *chosen=!h.d || (l.d && l.d<h.d)?&l:&h;
        int nx=distinct(xs,poly_roots(chosen->c,chosen->d,xs));
        for(int k=0;k<nx;k++) {
            /* Reject extraneous finite candidates of the resultant. */
            bool accepted=true;
            for(int hidx=0;hidx<2;hidx++) {
                int before=mark();
                E test=subst(subst(eq[hidx],y,value),x,xs[k]);
                Cx residual;
                if(scalar_value(test,&residual) &&
                   hypot(residual.x,residual.y)>1e-7) accepted=false;
                rewind_pool(before);
            }
            if(!accepted) return fail("System unresolved");
            rows[count*stride+j]=xs[k]; rows[count*stride+1-j]=value;
            count++;
        }
    }
    if(!count) return fail("No solution");
    return count;
}

/* Independent univariate equations form a Cartesian product. */
static int independent_system(E *eq,E *v,int n,E **output,int stride)
{
    int count=1;
    E **values=scratch(n*sizeof *values);
    int *counts=scratch(n*sizeof *counts);
    for(int j=0;j<n;j++) {
        int i=0;
        while(i<n && !depends(eq[i],v[j])) i++;
        if(i==n) return n==2?0:fail("Underdetermined");
        for(int k=0;k<n;k++) if(k!=j && depends(eq[i],v[k])) return 0;
        E *roots=values[j]=root_buffer(eq[i],v[j]);
        int nr=counts[j]=distinct(roots,find_roots(eq[i],v[j],roots));
        if(!nr) return fail("No solution");
        if(count>(CAS_OUTPUT-2)/(2*stride+2)/nr) return fail("Output limit");
        count*=nr;
    }
    E *rows=*output=scratch(count*stride*sizeof(E));
    count=1;
    for(int j=0;j<n;j++) {
        int nr=counts[j];
        E *roots=values[j];
        for(int t=count-1;t>=0;t--) for(int l=nr-1;l>=0;l--) {
            E *dst=rows+(t*nr+l)*stride;
            if(dst!=rows+t*stride) memcpy(dst,rows+t*stride,j*sizeof(E));
            dst[j]=roots[l];
        }
        count*=nr;
    }
    return count;
}

/* Treat a whole column x_j^d as one coordinate. Do not accept a
   second exponent, a cross term, or a parameter as a rational entry. */
static bool power_row(E f,E a,E *row,E *v,int *d,int n,int depth)
{
    tick();
    if(depth>24 || op(a)!=NUM) return false;
    int k=op(f),j=n;
    E u=left(f),b=right(f);
    if(k==NEG) return power_row(u,neg(a),row,v,d,n,depth+1);
    if(k==ADD || k==SUB)
        return power_row(u,a,row,v,d,n,depth+1) &&
               power_row(b,k==ADD?a:neg(a),row,v,d,n,depth+1);
    if(k==MUL && op(u)==NUM)
        return power_row(b,mul(a,u),row,v,d,n,depth+1);
    if((k==MUL || k==DIV) && op(b)==NUM)
        return power_row(u,binary(k,a,b),row,v,d,n,depth+1);
    if(k==NUM) a=neg(mul(a,f));
    else {
        int p=1;
        if(k==POW && cas_exact_den(b)==1 && num(b)>0) {
            f=u; p=num(b);
        }
        while(j && v[j-1]!=f) j--;
        if(!j) return false;
        j--;
        if(d[j] && d[j]!=p) return false;
        d[j]=p;
    }
    row[j]=add(row[j],a);
    return op(row[j])==NUM;
}

/* Avoid allocating dense coefficient vectors while probing a large
   system. A separable polynomial needs only its centre and powers.
   A coupled full-rank system in powers can first be solved over Q.
   An unverified rank or free coordinate leaves the ordinary solver
   in control. */
static E compact_product(E *eq,E *v,int m,int n) {
    if(n<2 || n>26 || m<n) return 0;
    int64_t count=1;
    E axes[26]={0};
    bool separate=m==n,large=false,overflow=false;
    for(int i=0;i<m;i++) {
        tick();
        int col=-1;
        for(int j=0;j<n;j++) if(depends(eq[i],v[j])) {
            if(polynomial_order(eq[i],v[j])>SPARSE_CUTOFF) large=true;
            if(col>=0) separate=false;
            col=j;
        }
        if(!separate) continue;
        Sparse s;
        int64_t size;
        if(col<0 || axes[col]) { separate=false; continue; }
        if(sparse_form(eq[i],v[col],&s)) axes[col]=sparse_axis(&s,false,&size);
        else if(large || n>2) axes[col]=scaled_axis(eq[i],v[col],false,&size);
        if(!axes[col]) { separate=false; continue; }
        if(count>INT64_MAX/size) overflow=true;
        else count*=size;
    }
    if(separate && overflow) return fail("Solution count");
    if(!separate) {
        if((size_t)m*(n+1)>scratch_available()/4) return 0;
        int powers[26]={0};
        E *mat=scratch((size_t)m*(n+1)*sizeof(E));
        for(int i=0;i<m;i++) {
            E *row=mat+i*(n+1);
            for(int j=0;j<=n;j++) row[j]=integer(0);
            if(!power_row(eq[i],integer(1),row,v,powers,n,0)) return 0;
        }
        count=1;
        for(int j=0;j<n && count<=1024;j++) count*=powers[j];
        if(count<=1024 && !large) return 0;
        int rank=mat_rref(mat,m,n+1);
        for(int i=0;i<m*(n+1);i++) if(op(mat[i])!=NUM) return 0;
        if(rank>n) return fail("No solution");
        if(rank!=n) return 0;
        count=1;
        for(int j=0;j<n;j++) {
            E *row=mat+j*(n+1);
            for(int k=0;k<n;k++) if(!isint(row[k],j==k)) return 0;
            E val=row[n];
            int p=zero(val)?1:powers[j];
            if(p<1) return 0;
            if(count>INT64_MAX/p) return fail("Solution count");
            axes[j]=solution_axis(p,val,integer(0),0);
            count*=p;
        }
    }
    if(count<=1024 && !large) return 0;
    E table=cas_solution_table(integer64(count),list(axes,n));
    if(count>128) return table;
    /* A high power can collapse to a single zero. Return the usual
       list for a small resulting product without expanding the input. */
    E answer=0;
    while(count) answer=cons(cas_solution_pick(table,count--),answer);
    return answer;
}

/* For larger systems avoid substituting nested expressions into every
   equation. Factor the augmented system once, then take all fibres
   independently. A free coordinate t represents its entire power t^d.
   Reject approximate row reduction before using a rank decision. */
static E power_system(E *eq,E *v,int m,int n,E *mat)
{
    int *d=scratch(n*sizeof *d);
    for(int i=0;i<m;i++) {
        E *row=mat+i*(n+1);
        for(int j=0;j<=n;j++) row[j]=integer(0);
        if(!power_row(eq[i],integer(1),row,v,d,n,0)) return 0;
    }
    int r=mat_rref(mat,m,n+1);
    for(int j=0;j<m*(n+1);j++) if(op(mat[j])!=NUM) return 0;
    if(r && isint(mat[(r-1)*(n+1)+n],1)) {
        int j=0;
        while(j<n && zero(mat[(r-1)*(n+1)+j])) j++;
        if(j==n) return fail("No solution");
    }
    E **roots=scratch(n*sizeof *roots),*tuple=scratch(n*sizeof *tuple);
    int count=1,i=0;
    for(int j=0;j<n;j++) {
        E *row=mat+i*(n+1);
        int p=1;
        E t=v[j];
        if(i<r && !zero(row[j])) {
            p=d[j];
            t=row[n];
            for(int k=j+1;k<n;k++) if(!zero(row[k]))
                t=cas_sub_mul(t,row[k],power(v[k],integer(d[k])));
            i++;
        }
        if(zero(t)) p=1;
        if(p<1 || p>ROOT_DEG) return 0;
        if(count>(CAS_OUTPUT-2)/(2*n+2)/p) return fail("Output limit");
        count*=p;
        d[j]=p;
        roots[j]=scratch(p*sizeof(E));
        if(p==1) roots[j][0]=t;
        else if(p==2) {
            roots[j][1]=root2(t);
            roots[j][0]=neg(roots[j][1]);
        } else {
            int mem=scratch_mark();
            if(!cas_power_fibre(t,p,roots[j])) return 0;
            scratch_release(mem);
        }
    }
    E answer=0;
    while(count) {
        int h=--count;
        for(int j=0;j<n;j++) {
            tuple[j]=roots[j][h%d[j]];
            h/=d[j];
        }
        answer=cons(list(tuple,n),answer);
    }
    return answer;
}

/* A cheap total-degree upper bound on rational quadrics. Larger
   expressions should take the normal substitution route. */
static int small_degree(E f,const E *v)
{
    tick();
    int k=op(f);
    if(k==NUM) return 0;
    if(f==v[0] || f==v[1] || f==v[2]) return 1;
    if(k==NEG || (k==DIV && op(right(f))==NUM)) return small_degree(left(f),v);
    if(k==POW && isint(right(f),2)) return small_degree(left(f),v)<=1?2:3;
    if(k!=ADD && k!=SUB && k!=MUL) return 3;
    int a=small_degree(left(f),v);
    if(a>2) return 3;
    int b=small_degree(right(f),v);
    return k==MUL?a+b:a>b?a:b;
}

/* Eliminate explicit variables without recursive stack growth. Keep the
   equations for back substitution, restoring original variable order. */
static E nonlinear(E *eq,E *v,int m,int n)
{
    if(n==1) return cas_common_roots(eq,m,v[0]);
    if(m<n) return fail("Need square nonlinear");
    int extra=m-n;
    E *rows=NULL,*rhs=scratch(n*sizeof *rhs);
    E *ordered=scratch(n*sizeof *ordered);
    int *order=scratch(n*sizeof *order);
    for(int i=0;i<n;i++) order[i]=i;
    int leftn=n,count=0;
    while(leftn>1) {
        int active=leftn+extra;
        if(extra && leftn==2) {
            count=cas_polynomial_pair(eq,v,active,&rows,n);
            if(!count) return fail("Need square nonlinear");
            break;
        }
        int selected=-1;
        /* Avoid translating a high-degree equation if the same linear
           relation can instead recover the auxiliary variable at the end. */
        for(int pass=0;pass<2 && selected<0;pass++)
        for(int i=0;i<active && selected<0;i++) for(int j=0;j<leftn;j++) {
            if(!depends(eq[i],v[j])) continue;
            if(leftn==2 && polynomial_order(eq[i],v[j])>SPARSE_CUTOFF) continue;
            Poly p;
            int mem=scratch_mark();
            extract(eq[i],v[j],&p,0);
            E c=p.c[0],lead=p.d?p.c[1]:0;
            scratch_release(mem);
            if(p.d!=1) continue;
            bool valid=true;
            for(int k=0;k<leftn;k++) if(depends(lead,v[k])) valid=false;
            if(valid && !pass) for(int k=0;k<active;k++)
                if(k!=i && polynomial_order(eq[k],v[j])>SPARSE_CUTOFF) valid=false;
            if(!valid) continue;
            /* Substituting z = q(x,y) in a second quadric with z^2
               raises its degree to four. Try projecting all three
               first, and retain the original fallback on failure. */
            if(leftn==3 && !extra && small_degree(eq[i],v)==2 &&
               small_degree(eq[(i+1)%3],v)==2 && small_degree(eq[(i+2)%3],v)==2 &&
               (degree_bound(eq[(i+1)%3],v[j])==2 || degree_bound(eq[(i+2)%3],v[j])==2)) {
                count=cas_polynomial_multi(eq,v,active,leftn,&rows,n);
                if(count) { selected=j; break; }
            }
            selected=j;
            E answer=divide(neg(c),lead);
            int h=leftn-1;
            rhs[h]=answer;
            eq[i]=eq[active-1];
            for(int k=0;k<active-1;k++) eq[k]=subst(eq[k],v[j],answer);
            E tmp=v[h]; v[h]=v[j]; v[j]=tmp;
            int idx=order[h]; order[h]=order[j]; order[j]=idx;
            break;
        }
        if(count) break;
        if(selected<0) {
            if(!extra) count=independent_system(eq,v,leftn,&rows,n);
            if(!count && leftn>2) count=cas_polynomial_multi(eq,v,active,leftn,&rows,n);
            if(!count && extra) return fail("Need square nonlinear");
            if(!count && leftn==2) count=cas_polynomial_pair(eq,v,2,&rows,n);
            if(!count && leftn==2) count=paired(eq,v,&rows,n);
            if(!count) return fail("Nonlinear system");
            break;
        }
        leftn--;
    }
    if(leftn==1) {
        E *roots=root_buffer(eq[0],v[0]);
        count=distinct(roots,find_roots(eq[0],v[0],roots));
        rows=scratch(count*n*sizeof(E));
        for(int t=0;t<count;t++) rows[t*n]=roots[t];
    }
    E *solutions=scratch(count*sizeof(E));
    for(int t=0;t<count;t++) {
        E *row=rows+t*n;
        for(int j=leftn;j<n;j++) {
            E a=rhs[j];
            for(int k=0;k<j;k++) if(depends(a,v[k])) a=subst(a,v[k],row[k]);
            row[j]=a;
        }
        for(int j=0;j<n;j++) ordered[order[j]]=row[j];
        solutions[t]=list(ordered,n);
    }
    return list(solutions,count);
}
#endif

#ifdef CAS_GIII
extern E cas_param_linear(E *,E *,int,int);
extern E cas_param_quadratic(E *,E);
extern E cas_param_scale(E,E);

/* Use the same rank and consistency rules for a scalar equation,
   a one-row system, and a singular row reached after substitution. */
static E solve_line(E f,E x) {
    if(zero(f)) return cons(x,0);
    int d=polynomial_order(f,x);
    if(d<0 || !contains_kind(f,VAR)) return 0;
    if(d>=2) {
        E scaled=cas_param_scale(f,x);
        if(scaled || d>2) return scaled;
    }
    Poly p;
    extract(f,x,&p,0);
    if(p.d==2) return contains_kind(p.c[2],VAR)?cas_param_quadratic(p.c,x):0;
    E row[]={p.d?p.c[1]:integer(0),neg(p.c[0])};
    if(zero(row[0]) && zero(row[1])) return cons(x,0);
    if(op(row[0])==NUM && !zero(row[0])) return 0;
    return cas_param_linear(row,&x,1,1);
}
#endif

static E system_solve(E equations, E variables)
{
    int m = length(equations), n = length(variables);
#ifdef CAS_GIII
    if(m<1 || n<1) return fail("System size");
    E *v=scratch(n*sizeof *v),*eq=scratch(m*sizeof *eq);
#else
    if(m < 1 || m > MAXEQ || n < 1 || n > MAXVAR) return fail("System size 1..6");
    E v[MAXVAR], eq[MAXEQ], mat[MAXEQ*(MAXVAR+1)];
#endif
    for(int j = 0; j < n; ++j) {
        v[j] = nth(variables,j);
        if(op(v[j]) != VAR) return fail("Need variables");
        for(int k = 0; k < j; ++k)
            if(same(v[k],v[j])) return fail("Repeated variable");
    }
#ifdef CAS_GIII
    for(int i=0;i<m;i++,equations=right(equations)) eq[i]=equation(left(equations));
#else
    for(int i = 0; i < m; ++i) eq[i] = equation(nth(equations,i));
#endif
    if(m == 1 && n == 1) {
#ifdef CAS_GIII
        E single=solve_line(eq[0],v[0]);
        if(single) return single;
        E large=large_polynomial(eq[0],v[0],false);
        if(large) return large;
        E *roots=root_buffer(eq[0],v[0]);
#else
        E roots[MAXDEG];
#endif
        int count = find_roots(eq[0],v[0],roots);
        return list(roots,count);
    }
#ifdef CAS_GIII
    extern E cas_triangle724(E *,E *,int,int);
    E triangle=cas_triangle724(eq,v,m,n);
    if(triangle) return triangle;
    int mem=scratch_mark();
    int saved=mark();
    E table=compact_product(eq,v,m,n);
    scratch_release(mem);
    if(table) return retain_expr(saved,table);
    rewind_pool(saved);
    /* A high power may occur solely in the right-hand side of a
       triangular system. Solve the small projection before evaluating it. */
    if(m==2 && n==2) for(int i=0;i<2;i++) for(int j=0;j<2;j++)
        if(polynomial_order(eq[i],v[j])>SPARSE_CUTOFF &&
           polynomial_order(eq[i],v[1-j])==1 && !depends(eq[1-i],v[1-j]) &&
           polynomial_order(eq[1-i],v[j])>0) return nonlinear(eq,v,m,n);
    E *mat=scratch((size_t)m*(n+1)*sizeof *mat);
#endif
    for(int i = 0; i < m; ++i) {
        E t = eq[i], *row = mat+i*(n+1);
        for(int j = 0; j < n; ++j) {
            Poly p;
#ifdef CAS_GIII
            int start=scratch_mark();
#endif
            extract(t,v[j],&p,0);
            row[j] = p.d ? p.c[1] : integer(0);
            bool linear = p.d <= 1;
            for(int k = j+1; k < n; ++k)
                if(depends(row[j],v[k])) linear = false;
            if(!linear) {
#ifdef CAS_GIII
                /* Keep the ordering of the small-system solvers. */
                if(n>4) {
                    int save=mark();
                    E answer=power_system(eq,v,m,n,mat);
                    if(answer) return answer;
                    rewind_pool(save);
                }
                scratch_release(mem);
                extern E cas_families(E *,E *,int,int);
                E family=cas_families(eq,v,m,n);
                return family?family:nonlinear(eq,v,m,n);
#else
                if(m == 2 && n == 2) return two_equations(eq,v);
                return fail("Nonlinear system");
#endif
            }
            t = p.c[0];
#ifdef CAS_GIII
            scratch_release(start);
#endif
        }
        row[n] = neg(t);
#ifdef CAS_GIII
        extern E cas_solve_pivot724(E);
        for(int j=0;j<=n;j++) if(op(row[j])==SUB) row[j]=cas_solve_pivot724(row[j]);
#endif
    }
#ifdef CAS_GIII
    bool params=false;
    for(int j=0;j<m*(n+1) && !params;j++) params=contains_kind(mat[j],VAR);
    if(params) {
        E result=cas_param_linear(mat,v,m,n);
        if(result) return result;
    }
#endif
    int rank = mat_rref(mat,m,n+1);
    /* Leave free variables as themselves, so a consistent singular system
       yields an explicit parametric solution in the original order. */
    for(int i = 0; i < rank; ++i) {
        E *row = mat+i*(n+1);
        int pivot = 0;
        while(pivot < n && zero(row[pivot])) ++pivot;
#ifdef CAS_GIII
        if(pivot==n && params) return fail("Need parameters");
#endif
        if(pivot == n) return fail("No solution");
        E value = row[n];
        for(int j = pivot+1; j < n; ++j)
            if(!zero(row[j])) value = cas_sub_mul(value,row[j],v[j]);
        v[pivot] = value;
    }
    return list(v,n);
}

#ifdef CAS_GIII
/* Only select a univariate coefficient field when every nonconstant
   leaf is the same indeterminate. Arbitrary functions and products of
   parameters belong to the formal and multivariate paths below. */
static bool factor_axis(E f,E *axis)
{
    tick();
    int k=op(f);
    if(k==NUM) return true;
    if(k==VAR) {
        if(*axis && f!=*axis) return false;
        *axis=f;
        return true;
    }
    if(k<ADD || k>NEG) return false;
    E a=left(f),b=right(f);
    /* Keep wide coefficients, opaque powers and large repeated blocks
       on the formal path rather than forcing a dense expansion. */
    if(k==POW && (cas_exact_den(b)!=1 || num(b)>4096 || num(b)<-4096 ||
                 (op(a)!=VAR && (num(b)>8 || num(b)<-8 || contains_kind(a,MUL))))) return false;
    return factor_axis(a,axis) && (!b || a==b || factor_axis(b,axis));
}

extern E cas_factor_fraction620(E,E);
extern E cas_factor_multi620(E,E);
extern E cas_factor_expr620(E,E);

/* Numerator and denominator may use unrelated generators. Keep both
   original factors even when a common zero would cancel algebraically. */
static E factor_side(E f,E x)
{
    E u=0;
    if(factor_axis(f,&u) && u && polynomial_order(f,u)>0) {
        E a[]={f,u};
        return algebra("factor",a,2);
    }
    /* A homogeneous binary form normally defers to the selected
       polynomial axis. Here this side may no longer share the axis
       of the opposite side, so allow the complete multivariate pass. */
    if((op(f)==ADD || op(f)==SUB) && depends(f,x)) {
        for(char c='a';c<='z';c++)
            if(!depends(f,var(c))) { x=var(c); break; }
    }
    E y=cas_factor_multi620(f,x);
    if(!y) y=cas_factor_expr620(f,x);
    return y?y:f;
}
#endif

static E algebra_impl(const char *name, E *a, int n)
{
    bool gcd = !strcmp(name,"pgcd");
    bool factor = !strcmp(name,"factor");
    bool solve = !strcmp(name,"solve");
    if(!factor && !gcd && !solve && strcmp(name,"roots")) return 0;
    if(solve && n == 2 && op(a[0]) == LIST) return system_solve(a[0],a[1]);
    int args = gcd ? 2 : 1;
    if(n < args || n > args+1) return fail("Wrong arguments");
    E x = n == args ? var('x') : a[args];
    if(op(x) != VAR) return fail("Need free variable");
    E f = equation(a[0]);
#ifdef CAS_GIII
    if(factor) {
        if(n==1) {
            E t=0;
            bool single=factor_axis(f,&t);
            if(!single && op(f)==DIV && contains_kind(right(f),VAR)) {
                E p=factor_side(left(f),x),q=factor_side(right(f),x);
                if(isint(q,0)) return fail("Divide by zero");
                if(p!=left(f) || q!=right(f)) return node(DIV,p,q);
            }
            if(single && t && t!=x) {
                if(polynomial_order(f,t)>=0) x=t;
                else {
                    E y=cas_factor_fraction620(f,t);
                    if(y) return y;
                }
            }
        }
        E factored=cas_factor_fraction620(f,x);
        if(!factored) factored=cas_factor_multi620(f,x);
        if(!factored) factored=cas_factor_expr620(f,x);
        if(factored) return factored;
    }
    if(solve) {
        E single=solve_line(f,x);
        if(single) return single;
    }
    if(gcd) {
        Sparse first,second;
        E other=equation(a[1]);
        if(sparse_form(f,x,&first) && sparse_form(other,x,&second) &&
           (first.n+first.zeros>SPARSE_CUTOFF || second.n+second.zeros>SPARSE_CUTOFF)) {
            E result=sparse_gcd(&first,&second);
            if(result) return result;
        }
    } else {
        E result=large_polynomial(f,x,factor);
        if(result) return result;
    }
#endif
    if(gcd || factor) {
        Poly p,q;
        extract(f,x,&p,0);
        if(factor) return factor_poly(&p,x);
        extract(equation(a[1]),x,&q,0);
        return poly_gcd(&p,&q,x);
    }
#ifdef CAS_GIII
    E *r=root_buffer(f,x);
#else
    E r[MAXDEG];
#endif
    int count = find_roots(f,x,r);
    return list(r,count);
}

E algebra(const char *name,E *a,int n)
{
#ifdef CAS_GIII
    int saved=scratch_mark();
    E answer=algebra_impl(name,a,n);
    scratch_release(saved);
    return answer;
#else
    return algebra_impl(name,a,n);
#endif
}

#ifdef CAS_GIII
/* A real binomial contributes at most two nonzero directions. A
   monomial factor contributes the centre once, irrespective of its
   multiplicity. Do not allocate an array for all complex roots. */
int cas_sparse_real625(E f,E x,E *out)
{
    Sparse s;
    if(!sparse_form(f,x,&s)) {
        Sparse t;
        E a;
        f=strip_scale(f,&a);
        if(!exact_number(a) || zero(a) || op(f)!=MUL ||
           !sparse_form(left(f),x,&s) || !sparse_form(right(f),x,&t) ||
           s.base!=t.base || (s.n && t.n) || zero(t.lead)) return -1;
        if(!s.n) { Sparse h=s; s=t; t=h; }
        if(t.zeros) s.zeros=1;
    }
    if(!exact_number(s.shift) || zero(s.lead)) return -1;
    int count=0;
    if(s.n) {
        bool negative=num64(s.c)<0;
        if(!negative || (s.n&1)) {
            E mag=exact_magnitude(s.c,s.n);
            if(!mag) mag=power(unary(ABS,s.c),rat(1,s.n));
            if((s.n&1)==negative) out[count++]=sub(s.shift,mag);
            if(s.zeros) out[count++]=s.shift;
            if(!negative) out[count++]=add(s.shift,mag);
            for(int i=0;i<count;i++) if(op(out[i])==REAL) return -1;
            return count;
        }
    }
    if(s.zeros) out[count++]=s.shift;
    return count;
}
#endif
