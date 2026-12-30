/* Matrix arithmetic on immutable scalar handles. Only the public entry points
   see expression lists. No global scratch area or separate numeric allocator. */
#include "integrate.h"
#include <complex.h>
#ifdef CAS_GIII
#include "qfield.h"
#include "advanced/literal733.h"
#endif

typedef struct {
    int rows, cols;
    E **a;
} Mat;

/* One LIFO allocation contains the row table and the actual cells. A view
   onto a caller's augmented array needs only a row table. */
static Mat storage(int rows,int cols,E *cells)
{
    size_t stride=sizeof(E *)+(cells?0:cols*sizeof(E));
    if(rows<=0 || cols<=0 || (size_t)rows>SIZE_MAX/stride) fail("Matrix size");
    E **a=scratch(rows*stride);
    if(!cells) cells=(E *)(a+rows);
    for(int i=0;i<rows;i++) a[i]=cells+(size_t)i*cols;
    return (Mat){rows,cols,a};
}

static void copy_into(Mat *m,const Mat *a)
{
    for(int i=0;i<a->rows;i++)
        memcpy(m->a[i],a->a[i],a->cols*sizeof(E));
}

#ifdef CAS_GIII
/* Conditions belong to the selector, not to the two scalar values.
   A guarded arm may itself be an expression that never became numeric. */
static bool matrix_scalar(E f)
{
    int k=op(f);
    if(k<ADD) return k!=INF;
    tick();
    if(k==PIECE)
        return matrix_scalar(left(right(f))) && matrix_scalar(right(right(f)));
    if(!cas_scalar_input(f)) return false;
    if(k<=FACT || (k>=ERF_FN && k<=ZETA_FN) || k==STEP)
        return matrix_scalar(left(f)) && (!right(f) || matrix_scalar(right(f)));
    /* Root and sum nodes have private list-valued metadata. */
    return true;
}

/* Apply the same exact zero test as a scalar denominator. Do not invoke
   the expansion machinery on ordinary rational or polynomial entries. */
static bool wave_entry_zero(E f)
{
    if(op(f)<ADD || op(f)>NEG) return false;
    return (contains_kind(f,SIN) || contains_kind(f,COS) ||
            contains_kind(f,EXP) || contains_kind(f,TAN) ||
            contains_kind(f,SINH) || contains_kind(f,COSH)) && wave_zero(f);
}
#endif

#ifdef CAS_GIII
static bool param_zero(E f,bool required);
#endif

static void unpack(Mat *m,E p)
{
    if(op(p)!=LIST || op(left(p))!=LIST) fail("Need [[a,b],[c,d]]");
    int rows=length(p), cols=length(left(p));
#ifndef CAS_GIII
    if(rows>6 || cols>6) fail("Matrix max 6x6");
#endif
    *m=storage(rows,cols,NULL);
    for(int i=0; i<m->rows; i++, p=right(p)) {
        E row = left(p);
        if(op(row) != LIST || length(row) != m->cols) fail("Uneven matrix");
        for(int j=0; j<m->cols; j++, row=right(row)) {
            E e = left(row);
#ifdef CAS_GIII
            if(!matrix_scalar(e)) fail("Need scalar entries");
            if(wave_entry_zero(e) || param_zero(e,false)) e=integer(0);
#else
            if(op(e)==LIST || op(e)==INF || (op(e)>=EQ && op(e)<=NE))
                fail("Need scalar entries");
#endif
            m->a[i][j] = e;
        }
    }
}

static E pack(const Mat *m)
{
    E p = 0;
    for(int i=m->rows-1; i>=0; i--)
        p = cons(list(m->a[i],m->cols),p);
    return p;
}

static void init(Mat *m,int n,int diagonal)
{
    const E z = integer(0), d = integer(diagonal);
    *m=storage(n,n,NULL);
    for(int i=0; i<n; i++)
        for(int j=0; j<n; j++) m->a[i][j] = (i==j) ? d : z;
}

static void square(const Mat *a)
{
    if(a->rows != a->cols) fail("Need square matrix");
}

/* Evaluate complex arithmetic for pivot tests and the numerical eigenvectors
   of large radical roots. Ordinary row operations retain the expressions. */
static double complex complex_value(E x, int depth)
{
    if(depth > 12) return NAN;
    int k = op(x);
    if(k == IMAG) return I;
    if(k == NEG) return -complex_value(left(x),depth+1);
    if(k == SQRT) {
        double complex z=complex_value(left(x),depth+1);
        double u=creal(z),v=cimag(z);
        double r=sqrt(u*u+v*v);
        return sqrt((r+u)/2)+(v<0 ? -I : I)*sqrt((r-u)/2);
    }
    if(k < ADD || k > POW) return numeric(x,0,0);
    double complex a = complex_value(left(x),depth+1);
    if(k == POW) {
        E b = right(x);
        if(cas_exact_den(b)!=1 || num(b)<-8 || num(b)>8)
            return numeric(x,0,0);
        int n = num(b);
        double complex z = 1;
        for(int i=0; i<(n<0 ? -n : n); i++) z *= a;
        return n<0 ? 1/z : z;
    }
    double complex b = complex_value(right(x),depth+1);
    if(k == ADD) return a+b;
    if(k == SUB) return a-b;
    if(k == MUL) return a*b;
    return a/b;
}

static double magnitude(E x)
{
    if(op(x)==NUM) return fabs((double)num(x)/den(x));
    double v = numeric(x,0,0);
    if(isfinite(v)) return fabs(v);
    double complex z = complex_value(x,0);
    return fabs(creal(z)) + fabs(cimag(z));
}

static bool zero(E x,double eps)
{
    if(op(x)==NUM) return num(x)==0;
    if(!(magnitude(x)<=eps)) return false;
#ifdef CAS_GIII
    /* exp(-1000), for example, underflows before a zero comparison. */
    if(!eps && cas_strict_sign(x)) return false;
    if(!eps && op(x)==SUB && op(left(x))==EXP && op(right(x))==EXP) {
        /* Equal rounded exponentials, including two underflows, do
           not imply equal exponents. The real exponential is injective. */
        E a=left(left(x)),b=left(right(x));
        if(op(a)==NUM && op(b)==NUM) return a==b;
        if(!contains_kind(x,VAR)) fail("Pivot unresolved");
    }
#endif
    return true;
}

#ifdef CAS_GIII
/* A symbolic pivot can have several free parameters. To certify zero,
   bound each variable's degree after clearing denominators, then pack
   its powers into QF_DIM mixed-radix exponents without collisions.
   Keep room for every letter and the two named constants. */
enum { PARAMS=28 };
typedef struct {
    E x[PARAMS],image[PARAMS];
    int n,budget;
    bool limited;
} Variables;
typedef struct { uint8_t p[PARAMS],q[PARAMS]; } Degree;

static bool degree_bound(Variables *v,E f,Degree *a,int depth)
{
    if(--v->budget<0 || depth>20) { v->limited=true; return false; }
    int k=op(f);
    if(k==NUM) return true;
    if(k==VAR || k==PI || k==EULER) {
        int i=0;
        while(i<v->n && v->x[i]!=f) i++;
        if(i==PARAMS) return false;
        if(i==v->n) v->x[v->n++]=f;
        a->p[i]=1;
        return true;
    }
    if(k<ADD || k>NEG || !degree_bound(v,left(f),a,depth+1)) return false;
    if(k==NEG) return true;
    Degree b={0};
    int n=0;
    if(k==POW) {
        E e=right(f);
        if(cas_exact_den(e)!=1) return false;
        if(num(e)<-32 || num(e)>32) { v->limited=true; return false; }
        n=num(e);
    } else if(!degree_bound(v,right(f),&b,depth+1)) return false;
    for(int i=0;i<v->n;i++) {
        int p=a->p[i],q=a->q[i],r=b.p[i],s=b.q[i];
        int u=p+r,w=q+s;
        if(k==ADD || k==SUB) u=p+s>q+r?p+s:q+r;
        if(k==DIV) { u=p+s; w=q+r; }
        if(k==POW) { u=n<0?-n*q:n*p; w=n<0?-n*p:n*q; }
        if(u>63 || w>63) { v->limited=true; return false; }
        a->p[i]=u; a->q[i]=w;
    }
    return true;
}

static E encode(const Variables *v,E f)
{
    if(op(f)==NUM) return f;
    if(op(f)<ADD) {
        int j=0;
        while(v->x[j]!=f) j++;
        return v->image[j];
    }
    return node(op(f),encode(v,left(f)),right(f)?encode(v,right(f)):0);
}

/* If sparse expansion cannot fit, one exact nonzero evaluation
   certifies a formal rational function is not identically zero.
   Zero, a denominator vanishing in the field, or an unsupported atom
   never certifies anything. The field is small to keep SH products cheap. */
static int field_power(int prime,int a,unsigned n)
{
    int y=1;
    while(n) {
        if(n&1) y=y*a%prime;
        n>>=1;
        a=a*a%prime;
    }
    return y;
}

static int field_value(E f,int seed,int prime,int depth)
{
    if(depth>32) return -1;
    tick();
    int k=op(f);
    if(k==VAR) return (letter(f)-'a'+2)*seed%prime;
    if(k==NUM) {
        int d=den(f)%prime;
        if(!d) return -1;
        return (num(f)%prime+prime)*field_power(prime,d,prime-2)%prime;
    }
    if(k<ADD || k>NEG) return -1;
    int a=field_value(left(f),seed,prime,depth+1);
    if(a<0) return -1;
    if(k==NEG) return (prime-a)%prime;
    if(k==POW) {
        E e=right(f);
        if(cas_exact_den(e)!=1) return -1;
        int n=num(e);
        if(!a && n<=0) return -1;
        return n<0?field_power(prime,field_power(prime,a,prime-2),0u-(unsigned)n):field_power(prime,a,n);
    }
    int b=field_value(right(f),seed,prime,depth+1);
    if(b<0) return -1;
    if(k==ADD) return (a+b)%prime;
    if(k==SUB) return (a+prime-b)%prime;
    if(k==MUL) return a*b%prime;
    return b?a*field_power(prime,b,prime-2)%prime:-1;
}

static void unresolved_pivot(E f)
{
    if(field_value(f,1,257,0)>0 || field_value(f,7,251,0)>0) return;
    fail("Pivot unresolved");
}

static bool param_zero(E f,bool required)
{
    /* A skipped proof must never turn a dependent row into a pivot.
       Allocate to actual depth. If it cannot fit, propagate the error. */
    if(op(f)<ADD || op(f)>NEG) return false;
    E original=f;
    Variables v={.budget=512};
    Degree d={0};
    if(!degree_bound(&v,f,&d,0) || !v.n) {
        if(required && v.limited && contains_kind(f,VAR)) unresolved_pivot(original);
        return false;
    }
    for(int i=0;i<v.n;i++) if(d.p[i]<d.q[i]) d.p[i]=d.q[i];
    int saved=mark();
    int n=v.n;
    if(n>QF_DIM) {
        int radix[QF_DIM];
        n=QF_DIM;
        for(int i=0;i<n;i++) {
            v.image[i]=v.x[i];
            radix[i]=d.p[i]+1;
        }
        for(int j=n;j<v.n;j++) {
            int k=0;
            for(int i=1;i<n;i++) if(radix[i]<radix[k]) k=i;
            if(radix[k]*(d.p[j]+1)>64) {
                if(required) unresolved_pivot(original);
                rewind_pool(saved);
                return false;
            }
            v.image[j]=node(POW,v.x[k],integer(radix[k]));
            radix[k]*=d.p[j]+1;
        }
        f=encode(&v,f);
    }
    int status=qf_multivariate(f,v.x,n);
    rewind_pool(saved);
    if(!status && required) unresolved_pivot(original);
    return status==1;
}
#endif

/* Cancel subtraction noise relative to the two operands, never relative to
   an arbitrary absolute scale. Keep all exact rational differences. */
static E difference(E x,E y)
{
    E e=sub(x,y);
#ifdef CAS_GIII
    if(param_zero(e,false) || wave_entry_zero(e)) return integer(0);
#endif
    if(op(e)==REAL && op(x)<=REAL && op(y)<=REAL &&
        fabs(scalar(e))<=8e-15*(fabs(scalar(x))+fabs(scalar(y))))
        return integer(0);
    return e;
}

/* Most products in the characteristic recurrence have integer entries.
   Accumulate those before interning to avoid storing O(n^3) throwaway nodes. */
static E dot(const Mat *x,int i,const Mat *y,int j)
{
    int64_t sum=0;
    int k=0;
    for(;k<x->cols;k++) {
        E a=x->a[i][k], b=y->a[k][j];
        if(isint(a,0) || isint(b,0)) continue;
        if(op(a)!=NUM || den(a)!=1 || op(b)!=NUM || den(b)!=1) break;
        int64_t term=(int64_t)num(a)*num(b), next;
        if(__builtin_add_overflow(sum,term,&next) || next==INT64_MIN) break;
        sum=next;
    }
    E s=rational64(sum,1);
    for(;k<x->cols;k++) {
        E a=x->a[i][k], b=y->a[k][j];
        if(!isint(a,0) && !isint(b,0)) s=cas_add_mul(s,a,b);
    }
    return s;
}

/* Output and inputs must be distinct. Recurrent products rotate two buffers. */
static void product(Mat *out,const Mat *x,const Mat *y)
{
    E z=integer(0);
    for(int i=0;i<x->rows;i++) {
        tick();
        int k=0;
        while(k<x->cols && x->a[i][k]==z) k++;
        for(int j=0;j<y->cols;j++) out->a[i][j]=k==x->cols?z:dot(x,i,y,j);
    }
}

static void exchange(Mat *a,Mat *b) { Mat t=*a; *a=*b; *b=t; }

static void swap_rows(Mat *m,int a,int b)
{
    for(int i=0; i<m->cols; i++) {
        E t=m->a[a][i]; m->a[a][i]=m->a[b][i]; m->a[b][i]=t;
    }
}

#ifdef CAS_GIII
/* A dense elimination can generate a new immutable CAS node for every
   operation. Use one reusable scalar table and intern only final entries.
   Row denominators are cleared first. Bareiss updates divide exactly by
   the previous pivot, also for non-pivot rows whose multiplier is zero. */
static bool times(int64_t x,int64_t y,int64_t *z)
{
    return !__builtin_mul_overflow(x,y,z) && *z!=INT64_MIN;
}

static int64_t gcd64(int64_t a,int64_t b)
{
    while(b) { int64_t t=a%b; a=b; b=t; }
    return a;
}

/* A Bareiss update is (a*b-c*d)/previous. Even when every minor
   fits in a single word, the two products may need twice as many
   bits. Keep that temporary on the stack; SH has no __int128. */
typedef struct { uint64_t hi,lo; } DoubleWord;

static void negate_words(DoubleWord *p)
{
    p->lo=0-p->lo;
    p->hi=~p->hi+!p->lo;
}

static DoubleWord multiply_words(int64_t a,int64_t b)
{
    uint64_t x=a<0?-a:a,y=b<0?-b:b;
    uint64_t h=x>>32,k=y>>32,l=(uint32_t)x,r=(uint32_t)y;
    /* h,k < 2^31, so the sum of cross products cannot overflow. */
    uint64_t bottom=l*r,middle=h*r+k*l+(bottom>>32);
    DoubleWord v={h*k+(middle>>32),(middle<<32)|(uint32_t)bottom};
    if((a<0)!=(b<0)) negate_words(&v);
    return v;
}

static __attribute__((noinline)) bool wide_minor(int64_t a,int64_t b,
                               int64_t c,int64_t d,int64_t prev,int64_t *out)
{
    DoubleWord p=multiply_words(a,b),q=multiply_words(c,d);
    p.hi-=q.hi+(p.lo<q.lo);
    p.lo-=q.lo;
    bool negative=p.hi>>63;
    if(negative) negate_words(&p);
    uint64_t divisor=prev<0?-prev:prev;
    if(p.hi>=divisor) return false;
    /* Unsigned long division. The partial remainder is always <2^63. */
    if(divisor!=1) for(int i=0;i<64;i++) {
        p.hi=(p.hi<<1)|(p.lo>>63);
        p.lo<<=1;
        if(p.hi>=divisor) { p.hi-=divisor; p.lo++; }
    }
    if(p.hi || p.lo>INT64_MAX) return false;
    *out=negative!=(prev<0)?-(int64_t)p.lo:(int64_t)p.lo;
    return true;
}

/* A wide denominator can be represented exactly as a quotient even
   though it cannot be packed into a single rational payload. */
static E matrix_ratio(int64_t n,int64_t d)
{
    if(n>=-INT32_MAX && n<=INT32_MAX && d>=-INT32_MAX && d<=INT32_MAX)
        return rational64(n,d);
    if(d<0) { d=-d; n=-n; }
    int64_t g=gcd64(n<0?-n:n,d);
    n/=g; d/=g;
    if(d==1) return integer64(n);
    if(n>=-INT32_MAX && n<=INT32_MAX && d<=INT32_MAX) return rational64(n,d);
    return node(DIV,integer64(n),integer64(d));
}

static int exact_rows(Mat *m, bool full, Mat *side, E *det, int *pivots,
                      int cols, int64_t x[][cols], int64_t *scale)
{
    int h=m->rows,w=m->cols,rank=0,sign=1;
    int64_t previous=1,denom=1;
    for(int i=0;i<h;i++) {
        int64_t s=1;
        for(int j=0;j<w;j++) {
            int d=op(m->a[i][j])==WIDE?1:den(m->a[i][j]);
            if(d!=1 && !times(s/gcd64(s,d),d,&s)) return -1;
        }
        scale[i]=s;
        if(det && !times(denom,s,&denom)) return -1;
        for(int j=0;j<w;j++) {
            E e=m->a[i][j];
            if(!times(num64(e),op(e)==WIDE?s:s/den(e),&x[i][j])) return -1;
        }
        if(side) x[i][w+i]=s;
    }
    for(int j=0;j<w && rank<h;j++) {
        tick();
        int r=rank,p=-1;
        for(int i=r;i<h;i++) if(x[i][j]) {
            if(p<0 || fabs((double)x[i][j]/scale[i])>fabs((double)x[p][j]/scale[p])) p=i;
            if(full || det) break;
        }
        if(p<0) {
            if(side || det) break;
            continue;
        }
        if(p!=r) {
            sign=-sign;
            int64_t s=scale[r]; scale[r]=scale[p]; scale[p]=s;
            for(int k=0;k<cols;k++) {
                int64_t temp=x[p][k]; x[p][k]=x[r][k]; x[r][k]=temp;
            }
        }
        if(pivots) pivots[r]=j;
        if(!full && !det && !times(scale[r],previous,&scale[r])) return -1;
        int64_t d=x[r][j];
        for(int i=full?0:r+1;i<h;i++) {
            int64_t q=x[i][j];
            if(i==r || (!q && d==previous)) continue;
            tick();
            for(int k=full&&!side?0:j+1;k<cols;k++) {
                if(k==j || (!x[i][k] && !(q && x[r][k]))) continue;
                int64_t a,b;
                if(times(d,x[i][k],&a) && times(q,x[r][k],&b) &&
                   !__builtin_sub_overflow(a,b,&a) && a!=INT64_MIN)
                    x[i][k]=previous==1?a:a/previous;
                else if(!wide_minor(d,x[i][k],q,x[r][k],previous,&x[i][k])) return -1;
            }
            x[i][j]=0;
        }
        rank++;
        previous=d;
    }
    if(det) *det=rank==h?matrix_ratio(previous*sign,denom):integer(0);
    else if(!side || rank==h) {
        Mat *out=side?side:m;
        for(int i=0;i<h;i++) for(int j=0;j<out->cols;j++) {
            int64_t v=x[i][side?w+j:j];
            out->a[i][j]=pivots?rational64(v,full?previous:scale[i]):
                matrix_ratio(v,full?previous:scale[i]);
        }
    }
    return rank;
}

/* Ratios of pivots can underflow even when the eliminated entry is of
   ordinary size. Keep the binary exponent separate until the last step. */
static double muldiv(double x,double y,double z)
{
    int a,b,c;
    double u=frexp(x,&a),v=frexp(y,&b),w=frexp(z,&c);
    return ldexp(u*v/w,a+b-c);
}

static void eliminate(double *x,const double *pivot,int j,int cols)
{
    if(!x[j]) return;
    tick();
    double q=x[j]/pivot[j];
    for(int k=j+1;k<cols;k++) {
        double a=x[k],b=fabs(q)<1e-300 || !isfinite(q)?
            muldiv(x[j],pivot[k],pivot[j]):q*pivot[k],v=a-b;
        if(!isfinite(v)) fail("Not finite");
        /* Early pivots have accumulated fewer rounding errors. */
        double eps=j<16?(j+2)*0x1p-52:8e-15;
        x[k]=fabs(v)<=eps*fabs(a)+eps*fabs(b)?0:v;
    }
    x[j]=0;
}

static double scaled_product(double d,double pivot,int *exponent)
{
    int k;
    d*=frexp(pivot,&k);
    *exponent+=k;
    d=frexp(d,&k);
    *exponent+=k;
    return d;
}

/* All factors are nonzero. A flushed product is not a rank defect. */
static E restore_det(double d,int exponent)
{
    double v=ldexp(d,exponent);
    if(!v) return fail("Determinant underflow");
    return real(v);
}

/* Overflow in the exact pass leaves all handles intact. Restart from the
   original matrix in the same workspace and use partial pivoting. */
static int float_rows(Mat *m,bool full,Mat *side,E *det,int *pivots,int *shift,
                      int cols,double x[][cols])
{
    int h=m->rows,w=m->cols,rank=0,exponent=0;
    double d=1;
    /* Equilibrate inverse rows by powers of two. D*A=B implies
       A^-1=B^-1*D: apply the saved exponents to output columns, not
       to the augmented identity where they could overflow. */
    bool balance=true;
    for(int i=0;i<h;i++) {
        for(int j=0;j<cols;j++)
            x[i][j]=j<w?scalar(m->a[i][j]):(double)(i==j-w);
        if(!side) continue;
        int low=2048,high=-2048;
        for(int j=0;j<w;j++) if(x[i][j]) {
            int e;
            frexp(x[i][j],&e);
            if(e<low) low=e;
            if(e>high) high=e;
        }
        if(high-low>900) balance=false;
        shift[i]=low<=high?-high:0;
    }
    if(side && balance) for(int i=0;i<h;i++)
        for(int j=0;j<w;j++) x[i][j]=ldexp(x[i][j],shift[i]);
    for(int j=0;j<w && rank<h;j++) {
        int r=rank,p=r;
        tick();
        for(int i=r+1;i<h;i++) if(fabs(x[i][j])>fabs(x[p][j])) p=i;
        if(!x[p][j]) continue;
        if(p!=r) {
            d=-d;
            for(int k=0;k<cols;k++) {
                double tmp=x[r][k]; x[r][k]=x[p][k]; x[p][k]=tmp;
            }
        }
        pivots[r]=j;
        if(det) d=scaled_product(d,x[r][j],&exponent);
        for(int i=r+1;i<h;i++) eliminate(x[i],x[r],j,cols);
        rank++;
    }
    /* Leave all pivots unnormalised until the backward pass. Premature
       scaling can underflow a dependent row or overflow a later pivot. */
    if(full && (!side || rank==h)) for(int r=rank-1;r>=0;r--) {
        int j=pivots[r];
        for(int i=0;i<r;i++) eliminate(x[i],x[r],j,cols);
        for(int k=j+1;k<cols;k++) x[r][k]/=x[r][j];
        x[r][j]=1;
    }
    if(det) *det=rank==h?restore_det(d,exponent):integer(0);
    else if(!side || rank==h) {
        Mat *out=side?side:m;
        for(int i=0;i<h;i++) for(int j=0;j<out->cols;j++) {
            double v=x[i][side?w+j:j];
            if(side && balance) v=ldexp(v,shift[j]);
            out->a[i][j]=v==0?integer(0):real(v);
        }
    }
    return rank;
}

/* For an integral 2x2 whose determinant exceeds signed 64 bits, the
   cofactors are input entries. Keep the determinant as exact syntax
   in radix 2^32 rather than rounding the original rows to doubles. */
static E large_det(const Mat *m)
{
    for(int i=0;i<2;i++) for(int j=0;j<2;j++) {
        E e=m->a[i][j];
        if(op(e)!=WIDE && (cas_exact_den(e)!=1)) return 0;
    }
    DoubleWord p=multiply_words(num64(m->a[0][0]),num64(m->a[1][1]));
    DoubleWord q=multiply_words(num64(m->a[0][1]),num64(m->a[1][0]));
    p.hi-=q.hi+(p.lo<q.lo);
    p.lo-=q.lo;
    bool negative=p.hi>>63;
    if(negative) negate_words(&p);
    if(!p.hi && p.lo<=INT64_MAX) return 0;
    E d=integer64(p.hi),base=integer64(INT64_C(4294967296));
    for(int i=1;i>=0;i--) {
        E v=integer64((uint32_t)(p.lo>>(32*i)));
        d=isint(d,0)?v:node(ADD,node(MUL,d,base),v);
    }
    return negative?neg(d):d;
}

static int compact_reduce(Mat *m,bool full,Mat *side,E *det,int *pivots)
{
    bool exact=true,wide=false,single=true;
    int last=-1;
    for(int i=0;i<m->rows;i++) for(int j=0;j<m->cols;j++) {
        E e=m->a[i][j];
        if(op(e)==REAL) exact=false;
        else if(op(e)==WIDE) wide=true;
        else if(op(e)!=NUM) return -1;
        if(!isint(e,0)) {
            if(last==i) single=false;
            last=i;
        }
    }
    /* With at most one nonzero per row, no difference of products is
       needed. Even a tiny dense subblock otherwise needs the exact pass. */
    if(exact && !wide && !det && m->cols>=4 && single) return -1;
    int cols=m->cols+(side?side->cols:0);
    size_t bytes=(size_t)m->rows*(cols+1)*sizeof(int64_t);
    if(bytes>scratch_available()) return -1;
    int64_t *raw=scratch_try(bytes);
    if(!raw) return -1;
    if(exact) {
        int r=exact_rows(m,full,side,det,pivots,cols,(int64_t (*)[cols])raw,raw+(size_t)m->rows*cols);
        if(r>=0) return r;
        if(m->rows==2 && m->cols==2) {
            E d=large_det(m);
            if(d) {
                if(pivots) { pivots[0]=0; pivots[1]=1; }
                if(det) *det=d;
                else if(side) {
                    for(int i=0;i<2;i++) for(int j=0;j<2;j++) {
                        E a=m->a[1-j][1-i];
                        side->a[i][j]=isint(a,0)?a:node(DIV,i==j?a:neg(a),d);
                    }
                } else if(full) {
                    for(int i=0;i<2;i++) for(int j=0;j<2;j++) m->a[i][j]=integer(i==j);
                } else {
                    if(isint(m->a[0][0],0)) { swap_rows(m,0,1); d=neg(d); }
                    m->a[1][0]=integer(0);
                    m->a[1][1]=node(DIV,d,m->a[0][0]);
                }
                return 2;
            }
        }
    }
    int *aux=(int *)(raw+(size_t)m->rows*cols);
    return float_rows(m,full,side,det,pivots?pivots:aux,aux+m->rows,cols,(double (*)[cols])raw);
}
#endif

/* One elimination routine covers REF, RREF, determinant, inverse and kernels.
   eps is nonzero only for approximate rank decisions. */
static int reduce(Mat *m,bool full,Mat *side,E *det,int *pivots,double eps)
{
#ifdef CAS_GIII
    if(!eps) {
        int mark=scratch_mark();
        int rank=compact_reduce(m,full,side,det,pivots);
        scratch_release(mark);
        if(rank>=0) return rank;
    }
#endif
    int r=0;
    E z=integer(0), one=integer(1);
    for(int j=0; j<m->cols && r<m->rows; j++) {
        tick();
        int pivot=-1;
        double best=-1;
        for(int i=r; i<m->rows; i++) {
            E x=m->a[i][j];
            if(op(x)==NUM && !num(x)) continue;
            double w=magnitude(x);
            if(op(x)!=NUM && w<=eps && zero(x,eps)) { m->a[i][j]=z; continue; }
            if(pivot<0 || w>best) {
                pivot=i;
                if(isfinite(w)) best=w;
            }
        }
        if(pivot<0) continue;
#ifdef CAS_GIII
        /* A failed rational expansion can leave a formal zero in
           the column. Never divide a row by that expression. */
        if(!eps && param_zero(m->a[pivot][j],true)) {
            m->a[pivot][j]=z;
            j--;
            continue;
        }
#endif
        if(pivot!=r) {
            swap_rows(m,r,pivot);
            if(side) swap_rows(side,r,pivot);
            if(det) *det=neg(*det);
        }
        E d=m->a[r][j];
        if(pivots) pivots[r]=j;
        if(det) *det=mul(*det,d);
        if(full) {
            for(int k=j+1; k<m->cols; k++)
                m->a[r][k]=divide(m->a[r][k],d);
            if(side) for(int k=0; k<side->cols; k++)
                side->a[r][k]=divide(side->a[r][k],d);
            m->a[r][j]=one;
        }
        for(int i=full ? 0 : r+1; i<m->rows; i++) {
            if(i==r || isint(m->a[i][j],0)) continue;
            E q=full ? m->a[i][j] : divide(m->a[i][j],d);
            m->a[i][j]=z;
            for(int k=j+1; k<m->cols; k++)
                m->a[i][k]=difference(m->a[i][k],mul(q,m->a[r][k]));
            if(side) for(int k=0; k<side->cols; k++)
                side->a[i][k]=difference(side->a[i][k],mul(q,side->a[r][k]));
        }
        r++;
    }
    return r;
}

int mat_rref(E *a,int rows,int cols)
{
#ifndef CAS_GIII
    if(rows>6 || cols>7) return fail("Linear system size");
#endif
    if(rows<1 || cols<1) return fail("Linear system size");
    int saved=scratch_mark();
    Mat m=storage(rows,cols,a);
#ifdef CAS_GIII
    /* A small exact algebraic pivot can be far below one ulp of
       either term. Use the norm in the radical field before the
       generic solver sees a rounded difference. */
    extern bool cas_mq_rref79(E *,int,int);
    if((size_t)rows*cols*32+3072<scratch_available()) {
        bool coupled=false,radical=false;
        for(int i=0;i<rows;i++) {
            int n=0;
            for(int j=0;j<cols;j++) {
                E v=a[i*cols+j];
                if(op(v)>=ADD && (contains_kind(v,SQRT) || contains_kind(v,IMAG))) radical=true;
                if(j+1<cols && !isint(v,0)) n++;
            }
            if(n>1) coupled=true;
        }
        if(coupled && radical && cas_mq_rref79(a,rows,cols)) {
            scratch_release(saved);
            int n=rows*cols;
            while(n && isint(a[n-1],0)) n--;
            return (n+cols-1)/cols;
        }
    }
#endif
    int rank=reduce(&m,true,NULL,NULL,NULL,0);
    scratch_release(saved);
    return rank;
}

static E minor2(E a,E b,E c,E d)
{
    return difference(mul(a,d),mul(b,c));
}

#ifdef CAS_GIII
/* Exact elimination over Q(t), or Q[t]/(t^2-s) for one irrational
   square root or i. Generic symbolic pivots are nonzero elements of
   the field. No numerical substitution is used to decide the rank. */
static bool square_int(int n)
{
    int r=(int)sqrt(n);
    return r*r==n;
}

static bool generator(E f,E *t,int depth)
{
    int k=op(f);
    if(k==NUM || f==*t) return true;
    if(depth>16) return false;
    if(k>=ADD && k<=NEG)
        return generator(left(f),t,depth+1) &&
               (k==NEG || generator(right(f),t,depth+1));
    if(*t) return false;
    if(k==SQRT) {
        E a=left(f);
        if(cas_exact_num(a)<=0 || (square_int(num(a)) && square_int(den(a)))) return false;
    } else if(k!=VAR && k!=IMAG) return false;
    *t=f;
    return true;
}

/* A reduced rational function still needs reduction by the minimal
   polynomial of t in the quadratic case. Conjugate the denominator
   to keep the canonical coordinates in the basis 1,t. */
static bool specialize(QFrac *f,E s)
{
    if(!s) return true;
    QPoly m={.d=2,.c={neg(s),integer(0),integer(1)}};
    if(!qp_divrem(&f->p,&m,NULL) || !qp_divrem(&f->q,&m,NULL)) return false;
    if(f->q.d) {
        QPoly q=f->q;
        q.c[1]=neg(q.c[1]);
        if(!qp_mul(&f->p,&f->p,&q) || !qp_mul(&f->q,&f->q,&q) ||
           !qp_divrem(&f->p,&m,NULL) || !qp_divrem(&f->q,&m,NULL)) return false;
    }
    return qf_reduce(f);
}

static bool field_op(QFrac *z,int k,const QFrac *x,const QFrac *y,E s)
{
    return qf_op(z,k,x,y) && specialize(z,s);
}

static void set_entry(QFrac *a,int value)
{
    qp_set(&a->p,integer(value));
    qp_set(&a->q,integer(1));
}

static bool field_eliminate(Mat *m,bool full,bool inv,E *det,E t)
{
    int h=m->rows,w=m->cols,cols=inv?2*w:w;
    size_t cells=(size_t)h*cols;
    if(cells>scratch_available()/sizeof(QFrac)) return false;
    QFrac *v=scratch_try((cells+3)*sizeof(QFrac));
    if(!v) return false;
    QFrac (*a)[cols]=(QFrac (*)[cols])v;
    QFrac *d=v+cells,*pivot=d+1,*tmp=d+2;
    E s=op(t)==IMAG?integer(-1):op(t)==SQRT?left(t):0;
    for(int i=0;i<h;i++) {
        tick();
        for(int j=0;j<w;j++)
            if(!qf_read(m->a[i][j],t,&a[i][j]) || !specialize(&a[i][j],s)) return false;
        if(inv) for(int j=0;j<w;j++) set_entry(&a[i][j+w],i==j);
    }
    int r=0,sign=1;
    set_entry(d,1);
    for(int j=0;j<w && r<h;j++) {
        int p=-1,best=INT32_MAX;
        for(int i=r;i<h;i++) if(!qp_zero(&a[i][j].p)) {
            int cost=a[i][j].p.d+a[i][j].q.d;
            if(cost<best) { p=i; best=cost; }
            if(!cost) break;
        }
        if(p<0) {
            if(det || inv) break;
            continue;
        }
        if(p!=r) {
            sign=-sign;
            for(int k=0;k<cols;k++) {
                *tmp=a[r][k]; a[r][k]=a[p][k]; a[p][k]=*tmp;
            }
        }
        *pivot=a[r][j];
        if(det && !field_op(d,MUL,d,pivot,s)) return false;
        if(full) {
            for(int k=j+1;k<cols;k++) if(!qp_zero(&a[r][k].p))
                if(!field_op(&a[r][k],DIV,&a[r][k],pivot,s)) return false;
            set_entry(&a[r][j],1);
        }
        for(int i=full?0:r+1;i<h;i++) if(i!=r && !qp_zero(&a[i][j].p)) {
            tick();
            QFrac *q=&a[i][j];
            if(!full && !field_op(q,DIV,q,pivot,s)) return false;
            for(int k=j+1;k<cols;k++) if(!qp_zero(&a[r][k].p))
                if(!field_op(tmp,MUL,q,&a[r][k],s) ||
                   !field_op(&a[i][k],SUB,&a[i][k],tmp,s)) return false;
            set_entry(q,0);
        }
        r++;
    }
    /* Commit only after all coefficients passed the exactness checks. */
    if(det) {
        if(sign<0 && !qp_scale(&d->p,integer(-1))) return false;
        *det=r<h?integer(0):qf_expr(d,t);
    } else {
        if(inv && r<h) fail("Singular matrix");
        for(int i=0;i<h;i++) for(int j=0;j<w;j++)
            m->a[i][j]=qf_expr(&a[i][inv?w+j:j],t);
    }
    return true;
}

/* Rational square classes. Bit i selects one independent square root;
   the basis elements also cover dependent roots, e.g. sqrt(6) when
   sqrt(2), sqrt(3) are already present. Include i as sqrt(-1). */
enum { MQ_DIM=16 };
typedef struct { E c[MQ_DIM]; } MQ;
typedef struct { E square[MQ_DIM],basis[MQ_DIM]; int n; } MQField;

/* A null handle denotes a missing coefficient. A rounded coefficient
   must never decide whether a pivot or a discriminant vanishes. */
static E mq_op(int k,E u,E v)
{
    E a=lit_combine733(k,u,v);
    if(!a) return fail("Precision loss");
    return isint(a,0)?0:a;
}
static bool mq_empty(const MQ *a)
{
    for(int i=0;i<MQ_DIM;i++) if(a->c[i]) return false;
    return true;
}
static void mq_sum(MQ *a,const MQ *b,bool minus)
{
    for(int i=0;i<MQ_DIM;i++) if(b->c[i]) {
        E v=b->c[i];
        a->c[i]=a->c[i]?mq_op(minus?SUB:ADD,a->c[i],v):minus?mq_op(SUB,integer(0),v):v;
    }
}
static void mq_mul(const MQField *f,MQ *a,const MQ *b)
{
    MQ c={0};
    for(int i=0;i<f->n;i++) if(a->c[i])
        for(int j=0;j<f->n;j++) if(b->c[j]) {
            E h=mq_op(MUL,a->c[i],b->c[j]);
            if(i&j) h=mq_op(MUL,h,f->square[i&j]);
            E v=c.c[i^j];
            c.c[i^j]=v?mq_op(ADD,v,h):h;
        }
    *a=c;
}
/* Rationalize successively by the conjugate fixing the lower field.
   The norm lies in the lower field and is nonzero for a nonzero input. */
static void mq_inverse(const MQField *f,MQ *a)
{
    int first=0;
    while(first<f->n && !a->c[first]) first++;
    if(first==f->n) fail("Divide by zero");
    int k=first+1;
    while(k<f->n && !a->c[k]) k++;
    if(k==f->n) {
        a->c[first]=mq_op(DIV,integer(1),mq_op(MUL,a->c[first],f->square[first]));
        return;
    }
    MQ b={{integer(1)}};
    for(int bit=f->n/2;bit;bit/=2) {
        MQ conjugate=*a;
        bool needed=false;
        for(int i=bit;i<2*bit;i++) if(a->c[i]) {
            conjugate.c[i]=mq_op(SUB,integer(0),a->c[i]); needed=true;
        }
        if(!needed) continue;
        mq_mul(f,&b,&conjugate);
        mq_mul(f,a,&conjugate);
    }
    if(!a->c[0]) fail("Divide by zero");
    for(int j=0;j<f->n;j++) if(b.c[j]) b.c[j]=mq_op(DIV,b.c[j],a->c[0]);
    *a=b;
}
static bool mq_read(MQField *f,E e,MQ *r,int depth)
{
    if(depth>20) return false;
    tick();
    int k=op(e);
    *r=(MQ){0};
    /* The first entry can be a rational written as a division of
       large literals. Initialize the base field before any inverse. */
    if(!f->n) { f->basis[0]=f->square[0]=integer(1); f->n=1; }
    if(k==NUM || k==WIDE) { r->c[0]=isint(e,0)?0:e; return true; }
    E u=left(e),v=right(e);
    if(k==IMAG || (k==SQRT && cas_exact_num(u)>0)) {
        E s=k==IMAG?integer(-1):u;
        for(int i=0;i<f->n;i++) {
            E q=divide(s,f->square[i]);
            if(op(q)!=NUM) return fail("Precision loss");
            if(num(q)>0 && square_int(num(q)) && square_int(den(q))) {
                r->c[i]=rat((int)sqrt(num(q)),(int)sqrt(den(q)));
                return true;
            }
        }
        /* Never demote an exhausted algebraic field to independent
           symbols. That would accept a vanishing pivot as invertible. */
        if(f->n==MQ_DIM) return fail("Radical basis limit");
        for(int i=0;i<f->n;i++) {
            if(op(f->square[i+f->n]=mul(s,f->square[i]))!=NUM) return fail("Precision loss");
            f->basis[i+f->n]=mul(f->basis[i],e);
        }
        r->c[f->n]=integer(1);
        f->n*=2;
        return true;
    }
    if(k<ADD || k>NEG || !mq_read(f,u,r,depth+1)) return false;
    MQ w;
    if(k==NEG) { w=*r; *r=(MQ){0}; mq_sum(r,&w,true); }
    else if(k==POW) {
        if(cas_exact_den(v)!=1 || num(v)<-64 || num(v)>64) return false;
        int n=num(v);
        w=*r;
        if(n<0) { mq_inverse(f,&w); n=-n; }
        *r=(MQ){{integer(1)}};
        while(n) {
            if(n&1) mq_mul(f,r,&w);
            if((n/=2)) mq_mul(f,&w,&w);
        }
    } else {
        if(!mq_read(f,v,&w,depth+1)) return false;
        if(k==ADD || k==SUB) mq_sum(r,&w,k==SUB);
        else {
            if(k==DIV) mq_inverse(f,&w);
            mq_mul(f,r,&w);
        }
    }
    return true;
}
static E mq_expr(const MQField *f,const MQ *a)
{
    E r=integer(0);
    /* Avoid a double sign in large negative coefficients and combine
       a common wide denominator without expanding the radical. */
    if(f->n==2 && op(a->c[0])==DIV && op(a->c[1])==DIV &&
       right(a->c[0])==right(a->c[1])) {
        E p=left(a->c[0]),q=left(a->c[1]);
        if(op(q)==NEG || ((op(q)==NUM || op(q)==WIDE) && num64(q)<0))
            r=cas_sub_mul(p,neg(q),f->basis[1]);
        else r=cas_add_mul(p,q,f->basis[1]);
        return node(DIV,r,right(a->c[0]));
    }
    for(int i=0;i<f->n;i++) if(a->c[i]) {
        E u=a->c[i];
        if(op(u)==DIV && (op(left(u))==NEG || ((op(left(u))==NUM || op(left(u))==WIDE) && num64(left(u))<0)))
            r=cas_sub_mul(r,node(DIV,neg(left(u)),right(u)),f->basis[i]);
        else r=cas_add_mul(r,u,f->basis[i]);
    }
    return r;
}
static E mq_clean(E a,E *test)
{
    if(test) *test=a;
    if(op(a)<ADD || op(a)>NEG ||
       (!contains_kind(a,SQRT) && !contains_kind(a,IMAG))) return a;
    int saved=mark();
    MQField f={0}; MQ r;
    if(mq_read(&f,a,&r,0) && f.n) {
        E v=retain_expr(saved,mq_expr(&f,&r));
        if(test) *test=integer(!mq_empty(&r));
        return v;
    }
    rewind_pool(saved);
    return a;
}
/* Each augmented cell is 32 bytes. Commit only after the whole input
   has been recognized. Prefer rational pivots to avoid large norms. */
static __attribute__((noinline)) bool mq_rows(Mat *m,bool full,bool inv,E *det,bool rational)
{
    int h=m->rows,w=m->cols,cols=inv?2*w:w;
    MQ (*a)[cols]=scratch((size_t)h*cols*sizeof(MQ));
    MQField f={0};
    E one=integer(1);
    for(int i=0;i<h;i++) {
        for(int j=0;j<w;j++) if(!mq_read(&f,m->a[i][j],&a[i][j],0)) return false;
        if(inv) a[i][w+i].c[0]=one;
    }
    if(f.n==1 && !rational) return false;
    MQ d={{one}};
    int r=0;
    for(int j=0;j<w && r<h;j++) {
        int p=-1,best=INT32_MAX;
        for(int i=r;i<h;i++) if(!mq_empty(&a[i][j])) {
            int cost=0;
            for(int k=1;k<f.n;k++) if(a[i][j].c[k]) cost++;
            if(cost<best) { best=cost; p=i; }
            if(!best) break;
        }
        if(p<0) continue;
        if(p!=r) {
            for(int k=j;k<cols;k++) {
                MQ t=a[p][k]; a[p][k]=a[r][k]; a[r][k]=t;
            }
            if(det) { MQ t=d; d=(MQ){0}; mq_sum(&d,&t,true); }
        }
        MQ pivot=a[r][j];
        if(det) mq_mul(&f,&d,&pivot);
        if(!full) {
            int k=r+1;
            while(k<h && mq_empty(&a[k][j])) k++;
            if(k==h) { r++; continue; }
        }
        mq_inverse(&f,&pivot);
        if(full) {
            for(int k=j+1;k<cols;k++) mq_mul(&f,&a[r][k],&pivot);
            a[r][j]=(MQ){{one}};
        }
        for(int i=full?0:r+1;i<h;i++) if(i!=r && !mq_empty(&a[i][j])) {
            MQ q=a[i][j];
            if(!full) mq_mul(&f,&q,&pivot);
            for(int k=j+1;k<cols;k++) {
                MQ t=q;
                mq_mul(&f,&t,&a[r][k]);
                mq_sum(&a[i][k],&t,true);
            }
            a[i][j]=(MQ){0};
        }
        r++;
    }
    if(det) *det=r<h?integer(0):mq_expr(&f,&d);
    else {
        if(inv && r<h) fail("Singular matrix");
        for(int i=0;i<h;i++) for(int j=0;j<w;j++)
            m->a[i][j]=mq_expr(&f,&a[i][inv?w+j:j]);
    }
    return true;
}

/* Strict complex-system path. A failed field conversion must never
   decide a pivot by approximation, even for a real projection. */
bool cas_mq_rref79(E *cells,int rows,int cols)
{
    CasCheckpoint cp=cas_checkpoint();
    Mat m=storage(rows,cols,cells);
    bool ok=mq_rows(&m,true,false,NULL,true);
    scratch_release(cp.mem);
    if(ok) cas_retain_many(cp.pool,cells,rows*cols);
    else rewind_pool(cp.pool);
    return ok;
}

E cas_mq_value79(E value,E *imag)
{
    if(imag) *imag=integer(0);
    if(op(value)==NUM || op(value)==WIDE) return value;
    int saved=mark();
    MQField f={0};
    f.n=1;
    f.square[0]=f.basis[0]=integer(1);
    MQ a;
    if(mq_read(&f,value,&a,0)) {
        if(!imag) return retain_expr(saved,mq_expr(&f,&a));
        if(f.n<=2 && (f.n==1 || isint(f.square[1],-1))) {
            E pair[]={a.c[0]?a.c[0]:integer(0),a.c[1]?a.c[1]:integer(0)};
            cas_retain_many(saved,pair,2);
            *imag=pair[1];
            return pair[0];
        }
    }
    rewind_pool(saved);
    return 0;
}

static bool field_rows(Mat *m,bool full,bool inv,E *det)
{
    E t=0;
    for(int i=0;i<m->rows;i++) for(int j=0;j<m->cols;j++)
        if(!generator(m->a[i][j],&t,0)) {
            if(op(t)!=IMAG && op(t)!=SQRT) {
                if(op(m->a[i][j])!=WIDE && !contains_kind(m->a[i][j],WIDE)) return false;
                bool radical=false;
                for(int a=0;a<m->rows && !radical;a++) for(int b=0;b<m->cols;b++)
                    if(contains_kind(m->a[a][b],SQRT) || contains_kind(m->a[a][b],IMAG)) { radical=true; break; }
                if(!radical) return false;
            }
            CasCheckpoint check_saved=cas_checkpoint();
            int saved=check_saved.pool,work=check_saved.mem;
            bool ok=mq_rows(m,full,inv,det,false);
            scratch_release(work);
            if(!ok) rewind_pool(saved);
            return ok;
        }
    if(!t) return false;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,work=check_saved.mem;
    bool ok=field_eliminate(m,full,inv,det,t);
    scratch_release(work);
    if(!ok && (op(t)==SQRT || op(t)==IMAG)) {
        rewind_pool(saved);
        ok=mq_rows(m,full,inv,det,false);
        scratch_release(work);
    }
    if(!ok) rewind_pool(saved);
    return ok;
}

static bool scalar_zero(E v);
/* A triangular determinant requires neither a second numeric matrix
   nor pivots. Pair products to keep symbolic diagonal factors shallow. */
E cas_diagonal_det736(E *d,int n)
{
    bool fp=false,numeric=true;
    for(int i=0;i<n;i++) {
        E v=d[i];
        if(scalar_zero(v)) return integer(0);
        if(op(v)==REAL) fp=true;
        else if(op(v)!=NUM && op(v)!=WIDE) numeric=false;
    }
    if(fp && numeric) {
        int exponent=0;
        double value=1;
        for(int i=0;i<n;i++) value=scaled_product(value,scalar(d[i]),&exponent);
        return restore_det(value,exponent);
    }
    /* The caller discards this workspace after consuming the determinant. */
    while(n>1) {
        int h=0;
        for(int j=0;j<n;j+=2) {
            E v=d[j];
            if(j+1<n) v=mul(v,d[j+1]);
            d[h]=v;
            h++;
        }
        n=h;
    }
    return d[0];
}

static E triangular_det(Mat *m)
{
    int n=m->rows;
    bool upper=true,lower=true;
    for(int i=1;i<n && (upper || lower);i++) {
        tick();
        for(int j=0;j<i;j++) {
            if(upper && !scalar_zero(m->a[i][j])) upper=false;
            if(lower && !scalar_zero(m->a[j][i])) lower=false;
        }
    }
    if(!upper && !lower) return 0;
    E *d=m->a[0];
    for(int i=1;i<n;i++) d[i]=m->a[i][i];
    return cas_diagonal_det736(d,n);
}
#endif

static E determinant(Mat *m)
{
    E **p=m->a;
    if(m->rows==1) return p[0][0];
#ifdef CAS_GIII
    if(m->rows>3) {
        E d=triangular_det(m);
        if(d) return d;
    }
    E exact;
    if(field_rows(m,false,false,&exact)) return exact;
    if(m->rows<=3) {
        E value=integer(1);
        int saved=scratch_mark();
        int rank=compact_reduce(m,false,NULL,&value,NULL);
        scratch_release(saved);
        if(rank>=0) return value;
    }
#endif
    if(m->rows==2) return minor2(p[0][0],p[0][1],p[1][0],p[1][1]);
    if(m->rows==3) {
        E d=integer(0);
        for(int i=0; i<3; i++) {
            int j=(i+1)%3,k=(i+2)%3;
            d=add(d,mul(p[0][i],minor2(p[1][j],p[1][k],p[2][j],p[2][k])));
        }
#ifdef CAS_GIII
        if(param_zero(d,false)) return integer(0);
#endif
        return d;
    }
    E d=integer(1);
    return reduce(m,false,NULL,&d,NULL,0)==m->rows ? d : integer(0);
}

static void invert(Mat *a)
{
    square(a);
#ifdef CAS_GIII
    if(field_rows(a,true,true,NULL)) return;
    /* A diagonal inverse can share the unpacked table with the input,
       even if there is no room left for a full augmented matrix. */
    if(a->rows>=2) {
        bool diagonal=true;
        for(int i=0;i<a->rows && diagonal;i++) for(int j=0;j<a->cols;j++)
            if(i!=j && !scalar_zero(a->a[i][j])) { diagonal=false; break; }
        if(diagonal) {
            for(int i=0;i<a->rows;i++) {
                if(scalar_zero(a->a[i][i]) || param_zero(a->a[i][i],true)) fail("Singular matrix");
                E e=a->a[i][i];
                a->a[i][i]=op(e)==WIDE?matrix_ratio(1,num64(e)):divide(integer(1),e);
            }
            return;
        }
    }
#endif
    Mat b;
    init(&b,a->rows,1);
    bool adjugate=a->rows==2;
#ifdef CAS_GIII
    if(adjugate) {
        adjugate=false;
        for(int i=0;i<2;i++) for(int j=0;j<2;j++) {
            int k=op(a->a[i][j]);
            if(k!=NUM && k!=WIDE && k!=REAL) adjugate=true;
        }
    }
#endif
    if(adjugate) {
        E d=determinant(a);
#ifdef CAS_GIII
        if(param_zero(d,true)) fail("Singular matrix");
#endif
        if(zero(d,0)) fail("Singular matrix");
        b.a[0][0]=divide(a->a[1][1],d);
        b.a[1][1]=divide(a->a[0][0],d);
        b.a[0][1]=divide(neg(a->a[0][1]),d);
        b.a[1][0]=divide(neg(a->a[1][0]),d);
    } else if(reduce(a,true,&b,NULL,NULL,0)!=a->rows) fail("Singular matrix");
    *a=b;
}

/* Only public matrix arithmetic reduces Gaussian rational entries.
   A literal matrix/list, symbolic arithmetic and internal recurrences
   (eigenvectors, characteristic polynomials) retain their own forms. */
#ifdef CAS_GIII
extern E cas_exact_cx629(E);
static E arithmetic_entry(int kind,E a,E b,bool exact)
{
    int base=mark();
    E v=kind==NEG?neg(a):binary(kind,a,b);
    return exact?retain_expr(base,cas_exact_cx629(v)):v;
}
static void arithmetic_product(Mat *out,const Mat *a,const Mat *b,bool exact)
{
    if(!exact) { product(out,a,b); return; }
    for(int i=0;i<a->rows;i++) {
        tick();
        for(int j=0;j<b->cols;j++) {
            /* Collapse the running sum, not just the final entry.
               This keeps a long inner product below the scalar depth
               limit and bounds temporary storage to one output cell. */
            int base=mark();
            E sum=integer(0);
            for(int k=0;k<a->cols;k++) {
                E x=a->a[i][k],y=b->a[k][j];
                if(isint(x,0) || isint(y,0)) continue;
                sum=retain_expr(base,cas_exact_cx629(cas_add_mul(sum,x,y)));
            }
            out->a[i][j]=sum;
        }
    }
}
#else
#define arithmetic_product(out,a,b,exact) product(out,a,b)
#define arithmetic_entry(kind,a,b,exact) ((kind)==NEG?neg(a):binary(kind,a,b))
#endif

static E matrix_op(int kind,E x,E y)
{
    Mat a,b;
#ifdef CAS_GIII
    bool exact=(contains_kind(x,IMAG) || contains_kind(y,IMAG)) &&
               !contains_kind(x,VAR) && !contains_kind(y,VAR);
#endif
    if(op(x)==LIST && op(y)==LIST) {
        unpack(&a,x); unpack(&b,y);
        if(kind==MUL) {
            if(a.cols!=b.rows) return fail("Matrix size mismatch");
            Mat c=storage(a.rows,b.cols,NULL);
            arithmetic_product(&c,&a,&b,exact);
            return pack(&c);
        } else {
            if(kind!=ADD && kind!=SUB) return fail("Matrix operation");
            if(a.rows!=b.rows || a.cols!=b.cols) return fail("Matrix size mismatch");
            for(int i=0;i<a.rows;i++) for(int j=0;j<a.cols;j++)
                a.a[i][j]=arithmetic_entry(kind,a.a[i][j],b.a[i][j],exact);
        }
        return pack(&a);
    }
    if(op(x)!=LIST && kind==MUL) { E t=x; x=y; y=t; }
    unpack(&a,x);
    if(kind==POW) {
        square(&a);
        if(cas_exact_den(y)!=1) return fail("Matrix power integer");
        int d=num(y);
        if(d<0) invert(&a);
        unsigned n=d<0 ? 0u-(unsigned)d : (unsigned)d;
        if(n==1) {
#ifdef CAS_GIII
            if(exact) for(int i=0;i<a.rows;i++) for(int j=0;j<a.cols;j++)
                a.a[i][j]=cas_exact_cx629(a.a[i][j]);
#endif
            return pack(&a);
        }
        init(&b,a.rows,1);
        if(!n) return pack(&b);
        Mat temp=storage(a.rows,a.rows,NULL);
        while(n) {
            if(n&1u) { arithmetic_product(&temp,&b,&a,exact); exchange(&temp,&b); }
            n>>=1;
            if(n) { arithmetic_product(&temp,&a,&a,exact); exchange(&temp,&a); }
        }
        return pack(&b);
    }
    if(kind!=MUL && kind!=DIV && kind!=NEG) return fail("Matrix operation");
#ifdef CAS_GIII
    if(kind!=NEG && !matrix_scalar(y)) return fail("Need scalar entries");
#endif
    for(int i=0;i<a.rows;i++) for(int j=0;j<a.cols;j++)
        a.a[i][j]=arithmetic_entry(kind,a.a[i][j],y,exact);
    return pack(&a);
}

E mat_binary(int kind,E x,E y)
{
    int saved=scratch_mark();
    E result=matrix_op(kind,x,y);
    scratch_release(saved);
    return result;
}

#ifdef CAS_GIII
/* Real symmetric eigenpairs stay real even at repeated roots. Use a
   cyclic Jacobi sweep when coefficients no longer fit the exact polynomial
   solver. Orthogonal rotations accumulate the eigenvectors without dividing
   by distances between eigenvalues. Scale each rotation locally: a large
   independent diagonal entry must not suppress a small coupled block. */
static __attribute__((noinline)) E jacobi(const Mat *a,bool pair)
{
    int n=a->rows;
    double scale=0,small=INFINITY;
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
        double x=fabs(scalar(a->a[i][j]));
        if(x>scale) scale=x;
        if(x && x<small) small=x;
    }
    size_t bytes=(size_t)n*n*sizeof(double);
    double (*v)[n]=pair?scratch(bytes):NULL;
    double *values=scratch(n*sizeof *values);
    int *order=scratch(n*sizeof *order);
    int saved=scratch_mark();
    double (*m)[n]=scratch(bytes);
    for(int i=0;i<n;i++) {
        if(v) v[i][i]=1;
        for(int j=0;j<n;j++) m[i][j]=scalar(a->a[i][j]);
    }
    for(int sweep=0;;sweep++) {
        bool changed=false;
        for(int p=0;p<n-1;p++) {
            tick();
            for(int q=p+1;q<n;q++) {
                double b=m[p][q];
                if(!b || (sweep>=2 && fabs(b)<=2e-15*fabs(m[p][p]) &&
                          fabs(b)<=2e-15*fabs(m[q][q]))) continue;
                changed=true;
                double d=.5*m[q][q]-.5*m[p][p];
                double h=hypot(d,b);
                double t=(b/h)/(d/h+(d<0?-1:1));
                double c=1/sqrt(1+t*t),s=t*c;
                m[p][p]-=t*b;
                m[q][q]+=t*b;
                m[p][q]=m[q][p]=0;
                for(int k=0;k<n;k++) {
                    if(k!=p && k!=q) {
                        double x=m[k][p],y=m[k][q];
                        m[k][p]=m[p][k]=c*x-s*y;
                        m[k][q]=m[q][k]=s*x+c*y;
                    }
                    if(v) {
                        double x=v[k][p],y=v[k][q];
                        v[k][p]=c*x-s*y;
                        v[k][q]=s*x+c*y;
                    }
                }
            }
        }
        if(!changed) break;
        if(sweep>=31) return fail("Eigenvalue residual");
    }
    for(int i=0;i<n;i++) {
        values[i]=m[i][i];
        int j=i;
        while(j && values[order[j-1]]>values[i]) { order[j]=order[j-1]; j--; }
        order[j]=i;
    }
    scratch_release(saved);
    E *row=scratch(n*sizeof *row),p=0,j=0,z=integer(0);
    for(int i=n-1;i>=0;i--) {
        for(int k=0;k<n;k++) row[k]=z;
        row[i]=real(values[order[i]]);
        j=cons(list(row,n),j);
        if(!pair) continue;
        for(int k=0;k<n;k++) {
            double u=v[i][order[k]];
            row[k]=!u || (small>1e-12*scale && fabs(u)<1e-14)?z:real(u);
        }
        p=cons(list(row,n),p);
    }
    if(!pair) return j;
    E result[]={p,j};
    return list(result,2);
}
static bool exact_tree(E v);
static bool has_parameters(const Mat *a);
static E primary_chains(const Mat *a,const E *coefs,bool pair,bool diag);
static E cyclic_chains(const Mat *a,const E *c,bool pair,bool diag,E *roots,int *kept);
#endif

/* Shared Faddeev-LeVerrier recurrence. The symmetric eigensolver
   can decline large exact intermediates and switch to rotations. */
static bool leverrier(const Mat *a,E *coef,bool symmetric,int before)
{
    int n=a->rows;
#ifndef CAS_GIII
    (void)symmetric; (void)before;
#endif
    coef[n]=integer(1);
    int work=scratch_mark();
    Mat b=storage(n,n,NULL),t=storage(n,n,NULL);
    copy_into(&b,a);
    for(int k=1;k<=n;k++) {
        E tr=integer(0);
        for(int i=0;i<n;i++) tr=add(tr,b.a[i][i]);
        coef[n-k]=divide(neg(tr),integer(k));
#ifdef CAS_GIII
        /* Keep closed forms through degree four. For larger problems,
           stop accumulating discarded scalar nodes once they outnumber
           both rotating tables plus a single node page. */
        if(symmetric && (op(coef[n-k])!=NUM || (n>4 && mark()-before>2*n*n+128))) {
            scratch_release(work);
            return false;
        }
#endif
        if(k<n) {
            for(int i=0;i<n;i++) b.a[i][i]=add(b.a[i][i],coef[n-k]);
            product(&t,a,&b);
            exchange(&b,&t);
        }
    }
    scratch_release(work);
    return true;
}

/* Faddeev-LeVerrier recurrence. Triangular matrices already expose every
   eigenvalue, including multiplicities, without constructing a polynomial. */
static E eigenvalues(const Mat *a,E *roots,bool pair,bool diag,bool *triangular)
{
    bool upper=true,lower=true;
    int n=a->rows;
    for(int i=0;i<n;i++) {
        roots[i]=a->a[i][i];
        for(int j=0;j<i;j++) {
            if(!zero(a->a[i][j],0)) upper=false;
            if(!zero(a->a[j][i],0)) lower=false;
        }
    }
    *triangular=upper || lower;
    if(*triangular) return 0;
#ifdef CAS_GIII
    if(n>=3) {
        CasCheckpoint check_checkpoint=cas_checkpoint();
        int checkpoint=check_checkpoint.pool,save=check_checkpoint.mem;
        E result=primary_chains(a,NULL,pair,diag);
        if(result) return result;
        cas_rewind(save,checkpoint);
    }
    bool symmetric=n>=3,exact=true;
    for(int i=0;i<n && symmetric;i++) for(int j=0;j<=i;j++) {
        E e=a->a[i][j];
        if(e!=a->a[j][i] || (op(e)!=NUM && op(e)!=WIDE && op(e)!=REAL)) {
            symmetric=false;
            break;
        }
        if(op(e)!=NUM) exact=false;
    }
    if(symmetric && (!exact || n>64)) return jacobi(a,pair);
    int before=mark();
#else
    (void)pair;
    (void)diag;
#endif
    int saved=scratch_mark();
    E *coef=scratch((n+1)*sizeof(E));
#ifdef CAS_GIII
    if(!leverrier(a,coef,symmetric,before)) {
        cas_rewind(saved,before);
        return jacobi(a,pair);
    }
    int work=scratch_mark();
#else
    leverrier(a,coef,false,0);
#endif
#ifdef CAS_GIII
    if(n>=3) {
        int checkpoint=mark();
        E result=primary_chains(a,coef,pair,diag);
        scratch_release(work);
        if(result) return result;
        rewind_pool(checkpoint);
        int kept=0;
        result=cyclic_chains(a,coef,pair,diag,roots,&kept);
        scratch_release(work);
        if(result) return result;
        /* Once repeated roots have numerical labels, never solve the
           unsplit characteristic polynomial as if they were simple. */
        if(kept<0) return fail("Unresolved eigenspace");
        if(kept) {
            /* The full root vector is already available on fallback. */
            rewind_pool(kept);
            scratch_release(saved);
            return 0;
        }
        rewind_pool(checkpoint);
    }
#endif
    if(poly_roots(coef,n,roots)!=n) fail("Eigenvalues unresolved");
    scratch_release(saved);
    return 0;
}

/* Rational primary kernels must never use a rounded pivot or an
   approximate zero when a large exact elimination reaches its limit. */
static E checked(E x,bool strict)
{
#ifdef CAS_GIII
    if(strict && op(x)!=NUM && op(x)!=WIDE) fail("Unresolved eigenspace");
#else
    (void)strict;
#endif
    return x;
}

#ifdef CAS_GIII
/* Clear row denominators once. Removing the common divisor of each
   modified row keeps exact kernels available when intermediate minors
   no longer fit the rational scalar representation. */
static int integer_kernel(Mat *m,int *pivots,int n,int64_t x[][n])
{
    for(int i=0;i<n;i++) {
        int64_t d=1;
        for(int j=0;j<n;j++) if(op(m->a[i][j])==NUM) {
            int q=den(m->a[i][j]);
            if(!times(d/gcd64(d,q),q,&d)) return -1;
        }
        for(int j=0;j<n;j++) {
            E e=m->a[i][j];
            if(!times(num64(e),op(e)==NUM?d/den(e):d,&x[i][j])) return -1;
        }
    }
    int r=0;
    for(int j=0;j<n;j++) {
        tick();
        int k=r;
        while(k<n && !x[k][j]) k++;
        if(k==n) continue;
        if(k!=r) for(int t=0;t<n;t++) {
            int64_t v=x[k][t]; x[k][t]=x[r][t]; x[r][t]=v;
        }
        if(pivots) pivots[r]=j;
        for(int i=0;i<n;i++) if(i!=r && x[i][j]) {
            tick();
            int64_t g=gcd64(x[r][j],x[i][j]),a=x[r][j]/g,b=x[i][j]/g;
            g=0;
            for(int t=0;t<n;t++) {
                int64_t u,v;
                if(!times(a,x[i][t],&u) || !times(b,x[r][t],&v) ||
                   __builtin_sub_overflow(u,v,&u) || u==INT64_MIN) return -1;
                x[i][t]=u;
                if(u && g!=1) g=gcd64(g,u);
            }
            if(g && g!=1) for(int t=0;t<n;t++) x[i][t]/=g;
        }
        r++;
    }
    if(!pivots) return r; /* Rank certificate only. Leave m untouched. */
    for(int i=0;i<r;i++) for(int j=0;j<n;j++)
        m->a[i][j]=checked(rational64(x[i][j],x[i][pivots[i]]),true);
    return r;
}
#endif

static int kernel(Mat *m,int *pivots,bool strict)
{
    if(!strict) return reduce(m,true,NULL,NULL,pivots,0);
    int r=0,n=m->rows;
#ifdef CAS_GIII
    if(n<=0) return 0;
    int nonzero=0;
    for(int i=0;i<n;i++) for(int j=0;j<n;j++)
        if(!isint(checked(m->a[i][j],true),0)) nonzero++;
    if(nonzero>2*n) {
        int mark=scratch_mark();
        int64_t (*x)[n]=scratch_try((size_t)n*n*sizeof(int64_t));
        if(x) {
            int k=integer_kernel(m,pivots,n,x);
            scratch_release(mark);
            if(k>=0) return k;
        }
    }
#endif
    E z=integer(0),one=integer(1);
    for(int j=0;j<n;j++) {
        tick();
        int k=r;
        while(k<n && m->a[k][j]==z) k++;
        if(k==n) continue;
        swap_rows(m,r,k);
        E d=checked(m->a[r][j],true);
        pivots[r]=j;
        m->a[r][j]=one;
        for(int t=j+1;t<n;t++)
            m->a[r][t]=checked(divide(m->a[r][t],d),true);
        for(int i=0;i<n;i++) if(i!=r && m->a[i][j]!=z) {
            E q=checked(m->a[i][j],true);
            m->a[i][j]=z;
            for(int t=j+1;t<n;t++) if(m->a[r][t]!=z)
                m->a[i][t]=checked(cas_sub_mul(m->a[i][t],q,m->a[r][t]),true);
        }
        r++;
    }
    return r;
}

/* Subtract earlier chain heads and test the remaining vector for independence.
   Each used row in basis is indexed by its pivot column. */
static bool independent(Mat *basis,E *v,bool strict)
{
    int n=basis->cols;
    for(int j=0;j<n;j++) {
        if(zero(checked(v[j],strict),0)) continue;
        if(isint(basis->a[j][j],0)) {
            basis->a[j][j]=integer(1);
            for(int i=j+1;i<n;i++) basis->a[j][i]=checked(divide(v[i],v[j]),strict);
            return true;
        }
        for(int i=j+1;i<n;i++) v[i]=checked(cas_sub_mul(v[i],v[j],basis->a[j][i]),strict);
    }
    return false;
}

static double weight(double complex a)
{
    return fabs(creal(a))+fabs(cimag(a));
}

/* An exact cubic root may fit the screen while a quotient of nested
   cofactors does not. For such simple roots keep lambda in D, but compute
   its eigenvector numerically via complete pivoting. The largest residual
   pivot must be negligible relative to A-lambda I before using this vector. */
static __attribute__((noinline)) bool numerical_column(
    const Mat *a,E root,Mat *p,int col)
{
    int n=a->rows;
    double complex lambda=complex_value(root,0);
    double scale=0;
    if(!isfinite(weight(lambda))) return false;
    int *index=scratch(n*sizeof(int));
    double complex (*m)[n]=scratch((size_t)n*n*sizeof(double complex));
    double complex *v=scratch(n*sizeof(double complex));
    for(int i=0;i<n;i++) {
        index[i]=i;
        for(int j=0;j<n;j++) {
            m[i][j]=complex_value(a->a[i][j],0);
            if(i==j) m[i][j]-=lambda;
            if(!isfinite(weight(m[i][j]))) return false;
        }
    }
    for(int k=0;k<n;k++) {
        tick();
        int row=k,column=k;
        double best=0;
        for(int i=k;i<n;i++) for(int j=k;j<n;j++) {
            double w=weight(m[i][j]);
            if(w>best) { best=w; row=i; column=j; }
        }
        if(!k) scale=best;
        if(k==n-1) {
            if(best>scale*1e-8) fail("Eigenvalue residual");
            break;
        }
        if(best<=scale*1e-14) fail("Unresolved eigenspace");
        int c=index[column]; index[column]=index[k]; index[k]=c;
        for(int j=0;j<n;j++) {
            double complex t=m[row][j]; m[row][j]=m[k][j]; m[k][j]=t;
        }
        for(int i=0;i<n;i++) {
            double complex t=m[i][column]; m[i][column]=m[i][k]; m[i][k]=t;
        }
        for(int i=k+1;i<n;i++) {
            double complex q=m[i][k]/m[k][k];
            for(int j=k+1;j<n;j++) m[i][j]-=q*m[k][j];
        }
    }
    v[n-1]=1;
    for(int i=n-2;i>=0;i--) {
        double complex s=0;
        for(int j=i+1;j<n;j++) s-=m[i][j]*v[j];
        v[i]=s/m[i][i];
    }
    for(int i=0;i<n;i++) {
        double re=creal(v[i]),im=cimag(v[i]);
        E z=fabs(re)<1e-14 ? integer(0) : real(re);
        if(fabs(im)>=1e-14) z=add(z,mul(real(im),node(IMAG,0,0)));
        p->a[index[i]][col]=z;
    }
    return true;
}

/* For N=A-lambda I, nullity(N^k)-nullity(N^(k-1)) counts the blocks
   of size at least k. Keep N and only two rotating work matrices. When
   vectors are requested, revisit only powers that start a new block size. */
static __attribute__((noinline)) void chains(const Mat *a,E lambda,int mult,
    int start,Mat *p,Mat *j,bool diag,bool strict)
{
    int n=a->rows,used=start;
    Mat base=*a,power={0},reduced={0};
    /* N is read-only while we reduce its successive powers. */
    if(diag || mult==1 || !isint(lambda,0)) {
        base=storage(n,n,NULL);
        copy_into(&base,a);
        for(int i=0;i<n;i++) base.a[i][i]=sub(base.a[i][i],lambda);
    }
    int *pivots=scratch(n*sizeof *pivots);
    int *blocks=scratch((mult+2)*sizeof *blocks);
    int largest=0,rank=0,previous=0;
    if(diag || mult==1) reduced=base;
    else {
        reduced=storage(n,n,NULL);
        power=base;
    }
    for(int k=1;k<=mult;k++) {
        if(!diag && mult>1) copy_into(&reduced,&power);
        rank=kernel(&reduced,pivots,strict);
        int nullity=n-rank;
        blocks[k]=nullity-previous;
#ifdef CAS_GIII
        /* A rounded eigenvalue may make A-lambda I nonsingular even
           for a semisimple repeated root. This is not a rank proof. */
        if(diag && nullity<mult && !strict &&
           (!nullity || !exact_tree(lambda) || has_parameters(a)))
            fail("Unresolved eigenspace");
#endif
        if(diag && nullity<mult) fail("Not diagonalizable");
        if(nullity>mult || blocks[k]<=0 || (k>1 && blocks[k]>blocks[k-1]))
            fail("Unresolved eigenspace");
        if(nullity==mult) { largest=k; break; }
        if(k==1) power=storage(n,n,NULL);
        if(k==1) product(&power,&base,&base);
        else {
            product(&reduced,&power,&base);
            exchange(&power,&reduced);
        }
        previous=nullity;
    }
    if(!largest) fail("Unresolved eigenspace");

    Mat basis={0};
    E *head=NULL;
    if(p && largest>1) {
        init(&basis,n,0);
        head=scratch(n*sizeof(E));
    }
    for(int k=largest;k>0;k--) {
        int needed=blocks[k]-blocks[k+1];
        if(!needed) continue;
        if(p && k<largest) {
            copy_into(&reduced,&base);
            for(int d=1;d<k;d++) {
                product(&power,&reduced,&base);
                exchange(&reduced,&power);
            }
            rank=kernel(&reduced,pivots,strict);
        }
        int r=0;
        for(int f=0;f<n && needed;f++) {
            if(p) {
                if(r<rank && pivots[r]==f) { r++; continue; }
                int end=used+k-1;
                for(int i=0;i<n;i++) p->a[i][end]=integer(i==f);
                for(int i=0;i<rank;i++) p->a[pivots[i]][end]=neg(reduced.a[i][f]);
                for(int col=end;col>used;col--)
                    for(int i=0;i<n;i++) p->a[i][col-1]=checked(dot(&base,i,p,col),strict);
                if(head) {
                    for(int i=0;i<n;i++) head[i]=p->a[i][used];
                    if(!independent(&basis,head,strict)) continue;
                }
            }
            for(int i=1;i<k;i++) j->a[used+i-1][used+i]=integer(1);
            used+=k;
            needed--;
        }
        if(needed) fail("Unresolved eigenspace");
    }
    if(used!=start+mult) fail("Unresolved eigenspace");
}

#ifdef CAS_GIII
extern int rational_factor(const E *coef,int degree,E *out);
typedef struct { E h,s; int width; } Primary;

/* One primary component for x-h or (x-h)^2-s. Distinct quadratic
   factors need not share a splitting field. */
static bool add_factor(Primary *p,int *count,E h,E s,int width)
{
    if(op(h)!=NUM || op(s)!=NUM) return false;
    int i=0;
    while(i<*count && (p[i].h!=h || p[i].s!=s)) i++;
    if(i==*count) { p[i]=(Primary){h,s,width}; (*count)++; }
    else p[i].width+=width;
    return true;
}

static bool add_quadratic(Primary *p,int *count,E h,E s)
{
    if(op(s)!=NUM || op(h)!=NUM) return false;
    if(num(s)>=0) {
        E t=unary(SQRT,s),z=integer(0);
        if(op(t)==NUM) return add_factor(p,count,sub(h,t),z,1) &&
            add_factor(p,count,add(h,t),z,1);
    }
    return add_factor(p,count,h,s,2);
}

/* Real block triangular form exposes its linear and quadratic factors
   without forming a high-degree characteristic polynomial. Both
   orientations are allowed; the off-block couplings remain in A. */
static bool block_factors(const Mat *a,Primary *p,int *count)
{
    int n=a->rows;
    bool upper=true,lower=true;
    for(int i=1;i<n;i++) for(int j=0;j<i;j++) {
        if(i>j+1 || (j && !isint(a->a[j][j-1],0)))
            if(!isint(a->a[i][j],0)) upper=false;
        if(i>j+1 || (j && !isint(a->a[j-1][j],0)))
            if(!isint(a->a[j][i],0)) lower=false;
        if(!upper && !lower) return false;
    }
    for(int i=0;i<n;i++) {
        E d=a->a[i][i];
        if(i+1==n || isint(upper?a->a[i+1][i]:a->a[i][i+1],0)) {
            if(!add_factor(p,count,d,integer(0),1)) return false;
        } else {
            E h=divide(add(d,a->a[i+1][i+1]),integer(2));
            E t=sub(d,h);
            E s=add(mul(t,t),mul(a->a[i][i+1],a->a[i+1][i]));
            if(!add_quadratic(p,count,h,s)) return false;
            i++;
        }
    }
    return true;
}

static bool pure_quadratic(const E *c,int n,Primary *p,int *count)
{
    if(n%2) return false;
    E h=divide(neg(c[n-1]),integer(n));
    E s=sub(mul(integer(n-1),mul(h,h)),divide(c[n-2],integer(n/2)));
    if(op(s)!=NUM || !num(s) || op(h)!=NUM) return false;
    E b=sub(mul(h,h),s);
    /* Match coefficients in (x^2-2hx+b) p' = n (x-h) p. */
    for(int k=n-2;k>0;k--) {
        E t=add(mul(mul(integer(n-2*k),h),c[k]),mul(cas_scale(k+1,b),c[k+1]));
        E r=cas_scale(n-k+1,c[k-1]);
        if(op(t)==REAL || op(r)==REAL || !isint(sub(t,r),0)) return false;
    }
    if(num(s)>0 && op(unary(SQRT,s))==NUM) return false;
    return add_factor(p,count,h,s,n);
}

/* Divide monic factors out in place. The high slots hold the quotient
   after synthetic division. Never infer a multiplicity from a tolerance. */
static bool polynomial_factors(const E *c,int n,Primary *p,int *count)
{
    for(int i=0;i<n;i++) if(op(c[i])!=NUM && op(c[i])!=WIDE) return false;
    if(pure_quadratic(c,n,p,count)) return true;
    E *v=scratch((n+1)*sizeof(E));
    memcpy(v,c,(n+1)*sizeof(E));
    while(n) {
        E b[3];
        int d=rational_factor(v,n,b);
        if(!d) return false;
        for(int j=0;j<d;j++) if(op(b[j]=divide(b[j],b[d]))!=NUM) return false;
        for(int i=n;i>=d;i--) for(int j=0;j<d;j++) {
            E *r=v+i-d+j;
            if(op(*r=sub(*r,mul(v[i],b[j])))!=NUM) return false;
        }
        if(!isint(v[0],0) || (d==2 && !isint(v[1],0))) return false;
        if(d==1) {
            if(!add_factor(p,count,neg(b[0]),integer(0),1)) return false;
        } else {
            E h=mul(rat(-1,2),b[1]);
            if(!add_quadratic(p,count,h,sub(mul(h,h),b[0]))) return false;
        }
        n-=d; v+=d;
    }
    return true;
}

/* On the primary space of (x-h)^2-s, G=(A-hI)^2-sI has twice
   each Jordan chain length. Outside this space G is invertible. */
static __attribute__((noinline)) void conjugate_chains(const Mat *a,const Primary *d,
    int first,Mat *p,Mat *out,bool diag)
{
    int n=a->rows,width=d->width;
    E z=integer(0),h=d->h,s=d->s;
    E t=num(s)<0?mul(unary(SQRT,neg(s)),node(IMAG,0,0)):unary(SQRT,s);
    E lo=sub(h,t),hi=add(h,t);
    Mat j={width,width,scratch(width*sizeof(E *))},v={0};
    for(int i=0;i<width;i++) j.a[i]=out->a[first+i]+first;
    if(p) v=storage(n,width,NULL);
    Mat q=*a;
    if(!isint(h,0)) {
        q=storage(n,n,NULL);
        copy_into(&q,a);
        for(int i=0;i<n;i++) q.a[i][i]=checked(sub(q.a[i][i],h),true);
    }
    int save=scratch_mark();
    Mat g=storage(n,n,NULL);
    product(&g,&q,&q);
    for(int i=0;i<n;i++) g.a[i][i]=sub(g.a[i][i],s);
    chains(&g,z,width,0,p?&v:NULL,&j,diag,true);
    scratch_release(save);

    Mat basis={0},w={0};
    E *head=NULL;
    if(p) {
        w=storage(n,4,NULL);
        if(width>2) {
            init(&basis,n,0);
            head=scratch(n*sizeof *head);
        }
    }
    int col=0;
    for(int f=0;f<width;) {
        int start=f++;
        while(f<width && j.a[f-1][f]!=z) f++;
        int k=f-start;
        if(head) {
            /* Each real chain head and its image under Q span one
               conjugate pair. Discard redundant chains at the same level. */
            for(int i=0;i<n;i++) head[i]=v.a[i][start];
            if(!independent(&basis,head,true)) continue;
            for(int i=0;i<n;i++) head[i]=checked(dot(&q,i,&v,start),true);
            if(!independent(&basis,head,true)) fail("Unresolved eigenspace");
        } else {
            if(f+k>width) fail("Unresolved eigenspace");
            f+=k;
        }
        if(col+2*k>width) fail("Unresolved eigenspace");
        for(int i=0;i<k;i++) {
            j.a[col+i][col+i]=lo;
            j.a[col+k+i][col+k+i]=hi;
        }
        /* For a top v in ker G^k, (Q+tI)^k v belongs to ker (Q-tI)^k.
           Apply Q-tI successively to descend. Store u+t*w as two rational
           columns throughout, inserting t=sqrt(s) only at the output. */
        if(p) {
            for(int i=0;i<n;i++) { w.a[i][0]=v.a[i][f-1]; w.a[i][1]=z; }
            for(int step=1;step<2*k;step++) {
                int r=(step&1)*2,l=2-r;
                tick();
                for(int i=0;i<n;i++) {
                    E u=w.a[i][l],y=w.a[i][l+1];
                    E x=dot(&q,i,&w,l);
                    E m=dot(&q,i,&w,l+1);
                    w.a[i][r]=checked(step<=k?cas_add_mul(x,s,y):cas_sub_mul(x,s,y),true);
                    w.a[i][r+1]=checked(step<=k?add(m,u):sub(m,u),true);
                    if(step>=k) {
                        int c0=first+col+2*k-1-step;
                        E dy=mul(t,w.a[i][r+1]);
                        /* Keep the two exact factors separate if combining
                           rational multipliers of the radical would round. */
                        if(op(dy)==MUL && op(left(dy))==REAL)
                            dy=node(MUL,w.a[i][r+1],t);
                        p->a[i][c0]=sub(w.a[i][r],dy);
                        p->a[i][c0+k]=add(w.a[i][r],dy);
                    }
                }
            }
        }
        col+=2*k;
    }
    if(col!=width) fail("Unresolved eigenspace");
}

static __attribute__((noinline)) E primary_chains(const Mat *a,const E *c,bool pair,bool diag)
{
    int n=a->rows,count=0;
    for(int i=0;i<n;i++) for(int k=0;k<n;k++)
        if(op(a->a[i][k])!=NUM && op(a->a[i][k])!=WIDE) return 0;
    Primary *p=scratch(n*sizeof *p);
    int temp=scratch_mark();
    if(!(c?polynomial_factors(c,n,p,&count):block_factors(a,p,&count))) return 0;
    scratch_release(temp);
    bool quadratic=false;
    for(int i=0;i<count;i++) if(!isint(p[i].s,0)) quadratic=true;
    if(!quadratic) return 0;
    Mat j,v={0};
    init(&j,n,0);
    if(pair) init(&v,n,0);
    int first=0;
    for(int i=0;i<count;i++) {
        int save=scratch_mark();
        if(!isint(p[i].s,0)) conjugate_chains(a,p+i,first,pair?&v:NULL,&j,diag);
        else {
            for(int k=0;k<p[i].width;k++) j.a[first+k][first+k]=p[i].h;
            if(pair || p[i].width>1)
                chains(a,p[i].h,p[i].width,first,pair?&v:NULL,&j,diag,true);
        }
        scratch_release(save);
        first+=p[i].width;
    }
    if(!pair) return pack(&j);
    E result[]={pack(&v),pack(&j)};
    return list(result,2);
}

/* Reject a numerical fallback anywhere in an allegedly exact result,
   including a rounded coefficient inside a radical. */
static bool exact_tree(E v)
{
    tick();
    while(op(v)==LIST) {
        if(!exact_tree(left(v))) return false;
        v=right(v);
    }
    int k=op(v);
    if(k<ADD) return k!=REAL && k!=INF;
    return exact_tree(left(v)) && (!right(v) || exact_tree(right(v)));
}

/* A full augmented minor certifies the same rank when 64-bit
   elimination overflows. The remaining columns of m are all zero.
   Reuse the integer workspace for n short rows of scalar handles. */
static bool full_span(Mat *m,int cols,void *work)
{
    int n=m->rows,rank=integer_kernel(m,NULL,n,work);
    if(rank>=0 || cols<2) return rank==cols;
    extern int curve_linear(const E *,int,int,E *);
    E *a=work,y[ROOT_DEG];
    for(int i=0;i<n;i++) memcpy(a+i*cols,m->a[i],cols*sizeof(E));
    int saved=mark();
    bool full=curve_linear(a,n,cols-1,y)==2;
    rewind_pool(saved);
    return full;
}

/* If e is cyclic, the columns b_j determined by
      b_(n-1)=e, b_(j-1)=A b_j + c_j e
   form a basis. Certify the terminal identity A b_0 = -c_0 e and full
   rational rank before using it. A failed choice is not an obstruction. */
static bool cyclic_basis(const Mat *a,const E *c,Mat *b)
{
    int n=a->rows,save=scratch_mark();
    int64_t (*work)[n]=scratch_try((size_t)n*n*sizeof(int64_t));
    if(!work) return false;
    for(int f=0;f<=n;f++) {
        int saved=mark();
        for(int i=0;i<n;i++) b->a[i][n-1]=integer(f==n?i+1:f==i);
        for(int k=n-1;k>=0;k--) {
            tick();
            for(int i=0;i<n;i++) {
                E v=add(dot(a,i,b,k),mul(c[k],b->a[i][n-1]));
                if(op(v)!=NUM || (!k && !isint(v,0))) return false;
                if(k) b->a[i][k-1]=v;
            }
        }
        if(full_span(b,n,work)) {
            scratch_release(save);
            return true;
        }
        rewind_pool(saved);
    }
    return false;
}

/* Numerical values may label the roots of a square-free factor, never
   determine the multiplicity or the lengths of its chains. For each z,
   min |z-r| <= d |f(z)/f'(z)| by the logarithmic derivative. Require
   d separate disks and include a conservative Horner error allowance
   for at most ROOT_DEG steps. A cluster is left unresolved. */
static bool separated(const QPoly *f,const E *roots,const Mat *prior,int first)
{
    int d=f->d;
    for(int i=0;i<d;i++) {
        double complex z=complex_value(roots[i],0),p=1,v=0;
        double r=hypot(creal(z),cimag(z)),u=1,w=0;
        double radius=1e-7*(1+r);
        for(int j=d-1;j>=0;j--) {
            double a=scalar(f->c[j]);
            v=v*z+p; p=p*z+a;
            w=w*r+u; u=u*r+fabs(a);
        }
        double slope=fmax(fabs(creal(v)),fabs(cimag(v)))-1e-12*w;
        if(!isfinite(u+w+weight(p)+weight(v)) ||
           !(d*(weight(p)+1e-12*u)<radius*slope)) return false;
        for(int j=0;j<d;j++) if(i!=j && weight(z-complex_value(roots[j],0))<=3*radius)
            return false;
        for(int j=0;j<first;j++)
            if(!(weight(z-complex_value(prior->a[j][j],0))>3*radius)) return false;
    }
    return true;
}

/* The rational Krylov certificate already proves invertibility before
   specialization. Reject a numerically unusable P as well. Check every
   returned column against A p_j = lambda p_j + link p_(j-1), then test
   rank after independent column scaling. */
static __attribute__((noinline)) bool usable(const Mat *a,const Mat *p,const Mat *j)
{
    int n=a->rows,mem=scratch_mark();
    double complex (*b)[n]=scratch((size_t)n*n*sizeof(double complex));
    for(int k=n-1;k>=0;k--) {
        tick();
        double complex z=complex_value(j->a[k][k],0);
        double norm=0;
        for(int i=0;i<n;i++) {
            b[i][k]=complex_value(p->a[i][k],0);
            norm=fmax(norm,weight(b[i][k]));
        }
        if(!(norm>0 && isfinite(norm))) return false;
        for(int i=0;i<n;i++) {
            double complex t=z*b[i][k];
            double size=weight(t);
            if(k && isint(j->a[k-1][k],1)) {
                double complex last=complex_value(p->a[i][k-1],0);
                t+=last;
                size+=weight(last);
            }
            for(int l=0;l<n;l++) {
                double complex e=scalar(a->a[i][l])*b[l][k];
                size+=weight(e);
                t-=e;
            }
            if(!isfinite(size) || !(weight(t)<=1e-9*size)) return false;
        }
        for(int i=0;i<n;i++) b[i][k]/=norm;
    }
    for(int k=0;k<n;k++) {
        tick();
        int pivot=k;
        for(int i=k+1;i<n;i++) if(weight(b[i][k])>weight(b[pivot][k])) pivot=i;
        if(!(weight(b[pivot][k])>1e-7)) return false;
        for(int i=k;i<n;i++) {
            double complex t=b[k][i]; b[k][i]=b[pivot][i]; b[pivot][i]=t;
        }
        for(int i=k+1;i<n;i++) {
            double complex q=b[i][k]/b[k][k];
            for(int l=k+1;l<n;l++) b[i][l]-=q*b[k][l];
        }
    }
    scratch_release(mem);
    return true;
}

static E column_value(const QPoly *q,E root)
{
    if(!q->d) return q->c[0];
    if(exact_tree(root)) {
        E y=qp_expr(q,root);
        return exact_tree(y)?y:0;
    }
    double complex z=complex_value(root,0),v=scalar(q->c[q->d]);
    for(int k=q->d-1;k>=0;k--) v=v*z+scalar(q->c[k]);
    if(!isfinite(weight(v))) return 0;
    E r=creal(v)?real(creal(v)):integer(0);
    return cimag(v)?add(r,mul(real(cimag(v)),node(IMAG,0,0))):r;
}

/* B(t)=sum b_j t^j satisfies (tI-A) B(t)=p(t)e. For every root r
   of multiplicity m, orders 0..m-1 of B(r+h) in h give one chain.
   Compute each order in Q[t] modulo the appropriate square-free factor
   before substituting the radical, avoiding divisions by eigenvalues. */
static bool cyclic_columns(Mat *p,const Mat *b,int first,const QPoly *factor,
    const E *roots,int mult)
{
    int n=b->cols;
    for(int j=0;j<mult;j++) for(int row=0;row<b->rows;row++) {
        tick();
        QPoly q={.d=n-1-j};
        int64_t choose=1;
        for(int k=j;k<n;k++) {
            E v=mul(integer64(choose),b->a[row][k]);
            if(op(v)!=NUM) return false;
            q.c[k-j]=v;
            choose=choose*(k+1)/(k+1-j);
        }
        while(q.d && isint(q.c[q.d],0)) q.d--;
        if(q.d>=factor->d && !qp_divrem(&q,factor,NULL)) return false;
        for(int k=0;k<factor->d;k++) {
            E y=column_value(&q,roots[k]);
            if(!y) return false;
            p->a[row][first+k*mult+j]=y;
        }
    }
    return true;
}

/* Noncyclic primary summands. For a square-free factor f of degree d,
   G=f(A) has at zero the same block lengths as A at the roots of f.
   A length-k chain top e for G is killed by f(A)^k. Its rational
   Krylov span has dimension at most d*k, with equality exactly when
   it contributes a length-k block at EVERY root. Accept only these
   full spans and certify their direct sum by integer elimination.
   This also works for reducible f when the chain lengths agree. */
static __attribute__((noinline)) bool primary_spans(const Mat *a,const QPoly *f,
    int mult,int first,const E *roots,Mat *p,Mat *j,bool diag)
{
    int n=a->rows,d=f->d,width=d*mult;
    if(!isint(f->c[d],1)) return false;
    if(d==1) {
        for(int i=first;i<first+width;i++) j->a[i][i]=roots[0];
        chains(a,roots[0],mult,first,p,j,diag,true);
        return true;
    }
    Mat g,t,v;
    init(&g,n,1);
    t=storage(n,n,NULL);
    for(int k=d-1;k>=0;k--) {
        product(&t,a,&g);
        for(int i=0;i<n;i++) t.a[i][i]=add(t.a[i][i],f->c[k]);
        for(int i=0;i<n;i++) for(int l=0;l<n;l++)
            if(op(t.a[i][l])!=NUM) return false;
        exchange(&g,&t);
    }
    init(&v,n,0);
    E z=integer(0),one=integer(1);
    for(int i=0;i<n;i++) for(int l=0;l<n;l++) t.a[i][l]=z;
    int space=scratch_mark();
    chains(&g,z,width,0,&v,&t,diag,true);
    scratch_release(space);
    /* Reuse G for the rank certificate. The candidate submatrix B
       is a column view; unfilled columns remain identically zero. */
    for(int i=0;i<n;i++) for(int l=0;l<n;l++) g.a[i][l]=z;
    int64_t (*work)[n]=scratch_try((size_t)n*n*sizeof(int64_t));
    if(!work) return false;
    Mat b={n,0,scratch(n*sizeof(E *))};
    int used=0;
    while(used<width) {
        int k=1;
        while(used+k<width && t.a[used+k-1][used+k]==one) k++;
        int end=used+k;
        while(end<width) {
            int size=1;
            while(end+size<width && t.a[end+size-1][end+size]==one) size++;
            if(size!=k) break;
            end+=size;
        }
        int span=d*k;
        if((end-used)%span) return false;
        QPoly q=*f;
        for(int i=1;i<k;i++) if(!qp_mul(&q,&q,f)) return false;
        b.cols=span;
        int begin=used;
        /* Try individual chain tops, then combinations in case several
           distinct irreducible components share this multiplicity. */
        int number=(end-begin)/k;
        for(int col=0;col<=2*number && used<end;col++) {
            int save=mark();
            for(int i=0;i<n;i++) {
                b.a[i]=g.a[i]+used;
                E e=z;
                if(col<number) e=v.a[i][begin+(col+1)*k-1];
                else for(int l=0;l<number;l++) {
                    E t0=v.a[i][begin+(l+1)*k-1];
                    e=add(e,l==col-number-1?mul(integer(2),t0):t0);
                }
                if(op(e)!=NUM) return false;
                b.a[i][span-1]=e;
            }
            /* (tI-A) B(t) = f(t)^k e, including the constant term. */
            for(int l=span-1;l>=0;l--) for(int i=0;i<n;i++) {
                E x=add(dot(a,i,&b,l),mul(q.c[l],b.a[i][span-1]));
                if(op(x)!=NUM || (!l && !isint(x,0))) return false;
                if(l) b.a[i][l-1]=x;
            }
            if(!full_span(&g,used+span,work)) { rewind_pool(save); continue; }
            if(p && !cyclic_columns(p,&b,first+used,f,roots,k)) return false;
            for(int l=0;l<span;l++) {
                int u=first+used+l;
                j->a[u][u]=roots[l/k];
                if(l%k) j->a[u-1][u]=one;
            }
            used+=span;
        }
        if(used!=end) return false;
    }
    return true;
}

/* Equal algebraic multiplicities need not mean equal Jordan partitions.
   Peel coprime factors (including factors in x^k) before counting spans.
   The candidate is used only after exact polynomial division. */
static bool split_primary(QPoly *f,QPoly *part)
{
    for(int k=1;k<=f->d/2;k++) {
        if(f->d%k) continue;
        int i=0;
        while(i<f->d && (!(i%k) || isint(f->c[i],0))) i++;
        if(i<f->d) continue;
        E c[ROOT_DEG+1],b[3];
        for(int j=0;j<=f->d/k;j++) c[j]=f->c[j*k];
        int d=rational_factor(c,f->d/k,b);
        if(!d || d*k>=f->d) continue;
        part->d=d*k;
        for(int j=0;j<=part->d;j++) {
            E u=j%k?integer(0):divide(b[j/k],b[d]);
            if(op(u)!=NUM) return false;
            part->c[j]=u;
        }
        return qp_div(f,f,part);
    }
    return false;
}
static bool all_spans(const Mat *a,QPoly *f,int m,int first,E *roots,
                      Mat *p,Mat *j,bool diag,bool *approx)
{
    QPoly part;
    for(;;) {
        int space=scratch_mark();
        extern bool cas_primary_split(QPoly *,QPoly *);
        bool more=split_primary(f,&part) || (*approx && cas_primary_split(f,&part));
        QPoly *h=more?&part:f;
        if(poly_roots(h->c,h->d,roots)!=h->d) return false;
        bool numeric=false;
        for(int i=0;i<h->d;i++) {
            if(!exact_tree(roots[i])) numeric=true;
            for(int k=0;k<i;k++) if(roots[k]==roots[i]) return false;
        }
        if(numeric) *approx=true;
        if(*approx && !separated(h,roots,j,first)) return false;
        if(!primary_spans(a,h,m,first,roots,p,j,diag)) return false;
        first+=h->d*m;
        scratch_release(space);
        if(!more) return true;
    }
}

/* Square-free decomposition separates multiplicities without comparing
   algebraic numbers numerically. Invertibility of the confluent Vandermonde
   matrix then proves independence of the assembled Jordan chains. */
static __attribute__((noinline)) E cyclic_chains(
    const Mat *a,const E *c,bool pair,bool diag,E *roots,int *kept)
{
    int n=a->rows;
    if(n>ROOT_DEG) return 0;
    for(int i=0;i<n;i++) {
        if(op(c[i])!=NUM) return 0;
        for(int j=0;j<n;j++) if(op(a->a[i][j])!=NUM) return 0;
    }
    QPoly *w=scratch(4*sizeof *w),*g=w+1,*y=g+1,*f=y+1;
    w->d=n;
    memcpy(w->c,c,(n+1)*sizeof(E));
    if(squarefree_mod(w->c,n)) qp_set(g,integer(1));
    else if(!qp_deriv(y,w) || !qp_gcd(g,w,y) || !qp_div(w,w,g)) return 0;
    Mat b={0},j={0},p={0};
    bool radical=false,cyclic=false,approx=false;
    int first=0;
    for(int m=1;w->d;m++) {
        tick();
        if(m>n || !qp_gcd(y,w,g) || !qp_div(f,w,y) || !qp_div(g,g,y)) return 0;
        *w=*y;
        if(!f->d) continue;
        if(first+f->d*m>n || poly_roots(f->c,f->d,roots)!=f->d) return 0;
        if(f->d==n) *kept=mark();
        bool numeric=false;
        for(int k=0;k<f->d;k++) {
            if(!exact_tree(roots[k])) {
                numeric=true;
                if(f->d!=n) *kept=-1;
            }
            if(op(roots[k])!=NUM) radical=true;
            for(int h=0;h<k;h++) if(roots[k]==roots[h]) return 0;
        }
        if(numeric && f->d==n) return 0; /* Existing simple-root path. */
        if(numeric) approx=true;
        if(!first) {
            if(!w->d && !radical) return 0;
            CasCheckpoint check_save=cas_checkpoint();
            int save=check_save.pool,space=check_save.mem;
            b=storage(n,n,NULL);
            cyclic=cyclic_basis(a,c,&b);
            if(!cyclic) {
                cas_rewind(space,save);
                if(f->d==n) return 0;
            }
            init(&j,n,0);
            if(pair) init(&p,n,0);
        }
        if(!cyclic) {
            int space=scratch_mark();
            int width=f->d*m;
            if(!all_spans(a,f,m,first,roots,pair?&p:NULL,&j,diag,&approx)) return 0;
            scratch_release(space);
            first+=width;
            continue;
        }
        if(diag && m>1) return fail("Not diagonalizable");
        if(approx && !separated(f,roots,&j,first)) return 0;
        if(pair && !cyclic_columns(&p,&b,first,f,roots,m)) return 0;
        for(int k=0;k<f->d;k++) for(int l=0;l<m;l++,first++) {
            j.a[first][first]=roots[k];
            if(l) j.a[first-1][first]=integer(1);
        }
    }
    if(first!=n || !radical) return 0;
    if(!pair) return pack(&j);
    if(approx && !usable(a,&p,&j)) return fail("Unresolved eigenspace");
    E result[]={pack(&p),pack(&j)};
    return list(result,2);
}

static bool scalar_zero(E v)
{
    return isint(v,0) || (op(v)==REAL && !scalar(v));
}

static E entry(double x)
{
    return !x || fabs(x)==1?integer((int)x):real(x);
}

/* A floating 2x2 block need never form either tr(A)^2 or det(A).
   With h=(a-d)/2 the half-gap obeys r^2=h^2+bc. For real distinct
   roots compute the shifts away from a and d as bc/(h+sign(h)*r);
   neither eigenvector then requires subtracting nearly equal roots. */
static __attribute__((noinline)) E floating_pair(const Mat *m,bool pair,bool diag)
{
    E **x=m->a;
    bool fp=false;
    for(int i=0;i<2;i++) for(int k=0;k<2;k++) {
        int t=op(x[i][k]);
        if(t==REAL || t==WIDE) fp=true;
        else if(t!=NUM) return 0;
    }
    if(!fp) return 0;
    double a=scalar(x[0][0]),b=scalar(x[0][1]),c=scalar(x[1][0]),d=scalar(x[1][1]);
    if(!b || !c) return 0;
    double h=.5*a-.5*d,mid=.5*a+.5*d,u=fabs(h);
    double p=fabs(b)==fabs(c)?fabs(b):sqrt(fabs(b))*sqrt(fabs(c)),r;
    bool imag=false;
    if((b<0)==(c<0)) r=hypot(h,p);
    else if(!u || u<p*.5) {
        imag=true;
        r=p*sqrt(1-(u/p)*(u/p));
    } else {
        double e=u+muldiv(b,c,u);
        imag=e<0;
        r=u*sqrt(fabs(e/u));
    }
    Mat j,v;
    init(&j,2,0);
    init(&v,2,0);
    if(imag) {
        E i=node(IMAG,0,0),im=mul(entry(r),i);
        j.a[0][0]=sub(entry(mid),im);
        j.a[1][1]=add(entry(mid),im);
        double w=fabs(b)>p?fabs(b):p;
        E y=entry(-h/w),z=mul(entry(r/w),i);
        v.a[0][0]=v.a[0][1]=entry(b/w);
        v.a[1][0]=sub(y,z);
        v.a[1][1]=add(y,z);
    } else if(r) {
        double q=h+(h<0?-r:r),k=1;
        if(!isfinite(q)) { q=.5*h+(h<0?-.5*r:.5*r); k=.5; }
        double shift=muldiv(k*b,c,q);
        int l=h>=0;
        j.a[l][l]=entry(a+shift);
        j.a[1-l][1-l]=entry(d-shift);
        double y=fabs(q)>fabs(k*c)?fabs(q):fabs(k*c);
        double z=fabs(q)>fabs(k*b)?fabs(q):fabs(k*b);
        v.a[0][l]=entry(q/y);
        v.a[1][l]=entry(k*c/y);
        v.a[0][1-l]=entry(-k*b/z);
        v.a[1][1-l]=entry(q/z);
    } else {
        if(diag) return fail("Not diagonalizable");
        j.a[0][0]=j.a[1][1]=entry(mid);
        j.a[0][1]=integer(1);
        int l=fabs(b)>fabs(c);
        v.a[0][0]=entry(l?b:h);
        v.a[1][0]=entry(l?-h:c);
        v.a[l][1]=integer(1);
    }
    if(!pair) return pack(&j);
    E result[]={pack(&v),pack(&j)};
    return list(result,2);
}

/* Each block has the form (d-b)I + b 11^T. The constant vector has
   eigenvalue d+(m-1)b. The other columns are orthogonal Helmert contrasts:
   k ones followed by -k, with eigenvalue d-b. Avoid computing repeated
   roots of a large characteristic polynomial. Emit one row at a time. */
static E uniform_blocks(const Mat *a,bool pair)
{
    int n=a->rows;
    if(n<2) return 0;
    E d=a->a[0][0],b=a->a[0][1];
    double sign=numeric(b,0,0);
    if(!isfinite(sign) || !sign || !isfinite(numeric(d,0,0))) return 0;
    int m=2;
    while(m<n && a->a[0][m]==b) m++;
    if(n%m) return 0;
    E z=integer(0),one=integer(1);
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
        E want=i==j?d:i/m==j/m?b:z;
        E e=a->a[i][j];
        if(e!=want && !(want==z && scalar_zero(e))) return 0;
    }
    int blocks=n/m;
    int constant=sign>0?n-blocks:0;
    int contrast=constant?0:blocks;
    E difference=sub(d,b),mean=add(d,cas_scale(m-1,b));
    E *row=scratch(n*sizeof *row),p=0,j=0;
    for(int i=n-1;i>=0;i--) {
        tick();
        for(int k=0;k<n;k++) row[k]=z;
        row[i]=(i>=constant && i<constant+blocks)?mean:difference;
        j=cons(list(row,n),j);
        if(!pair) continue;
        row[i]=z;
        int block=i/m,offset=i%m,start=contrast+block*(m-1);
        row[constant+block]=n==2?b:one;
        /* Preserve the existing two-row eigenvector scales and signs. */
        if(n==2) row[start]=offset?neg(b):b;
        else if(m==2) row[start]=integer(offset?1:-1);
        else {
            if(offset) row[start+offset-1]=integer(-offset);
            for(int k=offset;k<m-1;k++) row[start+k]=one;
        }
        p=cons(list(row,n),p);
    }
    if(!pair) return j;
    E result[]={p,j};
    return list(result,2);
}

/* A real symmetric two-group matrix can have a different constant diagonal
   and a different within-group coupling in each group. The Helmert vectors
   in each group are already eigenvectors. Restrict the remaining problem to
   the two group means, regardless of how the coordinates are permuted. */
static E two_groups(const Mat *a,bool pair)
{
    int n=a->rows;
    if(n<3) return 0;
    E d[]={a->a[0][0],0},b[]={0,0},cross=0;
    int count[]={0,0};
    for(int i=0;i<n;i++) {
        E e=a->a[i][i];
        int g=e!=d[0];
        if(g && !d[1]) d[1]=e;
        if(e!=d[g]) return 0;
        count[g]++;
    }
    if(!count[1]) return 0;
    for(int i=1;i<n;i++) {
        int g=a->a[i][i]!=d[0];
        for(int j=0;j<i;j++) {
            E *slot=a->a[j][j]==d[g]?&b[g]:&cross;
            if(!*slot) *slot=a->a[i][j];
            if(a->a[i][j]!=*slot || a->a[j][i]!=*slot) return 0;
        }
    }
    double coupling=numeric(cross,0,0);
    if(!isfinite(coupling) || !coupling) return 0;
    E z=integer(0),one=integer(1),two=integer(2);
    E val[4],avg[2],c[2];
    for(int g=0;g<2;g++) {
        if(!b[g]) b[g]=z;
        if(op(d[g])==REAL || op(b[g])==REAL || op(cross)==REAL ||
            !isfinite(numeric(d[g],0,0)) || !isfinite(numeric(b[g],0,0))) return 0;
        val[g]=sub(d[g],b[g]);
        avg[g]=cas_add_mul(d[g],integer(count[g]-1),b[g]);
        c[g]=mul(integer(count[1-g]),cross);
    }
    E trace=add(avg[0],avg[1]),diff=sub(avg[0],avg[1]);
    E delta=unary(SQRT,add(mul(diff,diff),mul(integer(4),mul(c[0],c[1]))));
    val[2]=divide(sub(trace,delta),two);
    val[3]=divide(add(trace,delta),two);

    int width[]={count[0]-1,count[1]-1,1,1},start[4]={0};
    double key[4];
    for(int k=0;k<4;k++) {
        key[k]=numeric(val[k],0,0);
        if(!isfinite(key[k])) return 0;
    }
    for(int k=0;k<4;k++) for(int l=0;l<4;l++)
        if(key[l]<key[k] || (key[l]==key[k] && l<k)) start[k]+=width[l];
    E *row=scratch(n*sizeof *row),p=0,j=0;
    E x=mul(two,c[0]),y[]={sub(neg(diff),delta),sub(delta,diff)};
    for(int i=n-1;i>=0;i--) {
        tick();
        for(int k=0;k<n;k++) row[k]=z;
        for(int k=0;k<4;k++) if(i>=start[k] && i<start[k]+width[k]) row[i]=val[k];
        j=cons(list(row,n),j);
        if(!pair) continue;
        row[i]=z;
        int g=a->a[i][i]!=d[0],offset=--count[g],s=start[g];
        if(offset) row[s+offset-1]=integer(-offset);
        for(int k=offset;k<width[g];k++) row[s+k]=one;
        row[start[2]]=g?y[0]:x;
        row[start[3]]=g?y[1]:x;
        p=cons(list(row,n),p);
    }
    if(!pair) return j;
    E result[]={p,j};
    return list(result,2);
}

/* If N=A-dI is strictly triangular with no gaps on its first adjacent
   diagonal, the far corner of N^(n-1) is the product of those entries.
   Thus there is exactly one Jordan chain. Start at the last (first for
   lower triangular) unit vector. The input table becomes N and then J. */
static E triangular_chain(Mat *a,bool diag,bool pair)
{
    int n=a->rows;
    E d=a->a[0][0],z=integer(0),one=integer(1);
    bool upper=scalar_zero(a->a[1][0]);
    for(int i=1;i<n;i++) {
        E e=upper?a->a[i-1][i]:a->a[i][i-1];
        if(a->a[i][i]!=d || (op(e)!=NUM && op(e)!=WIDE && op(e)!=REAL) ||
           !scalar(e)) return 0;
        for(int j=0;j<i;j++) if(!scalar_zero(upper?a->a[i][j]:a->a[j][i])) return 0;
    }
    if(diag) return fail("Not diagonalizable");
    E p=0;
    if(pair) {
        Mat vectors;
        init(&vectors,n,0);
        for(int i=0;i<n;i++) a->a[i][i]=z;
        vectors.a[upper?n-1:0][n-1]=one;
        for(int col=n-1;col>0;col--) {
            tick();
            for(int i=0;i<n;i++) vectors.a[i][col-1]=dot(a,i,&vectors,col);
        }
        if(zero(vectors.a[upper?0:n-1][0],0)) return fail("Unresolved eigenspace");
        p=pack(&vectors);
    }
    for(int i=0;i<n;i++) for(int k=0;k<n;k++)
        a->a[i][k]=i==k?d:k==i+1?one:z;
    E j=pack(a);
    if(!pair) return j;
    E result[]={p,j};
    return list(result,2);
}
static E canonical(Mat *a,E *diag,bool pair);

/* Extract a rational multiplier of a common expression. Anything else
   is a candidate scalar translation and must agree on every diagonal.
   This is structural algebra, never a test at sampled parameter values. */
static E affine_entry(E e,E scale,E *shift)
{
    tick();
    int k=op(e);
    if(e==scale || (op(e)==NUM && isint(scale,1))) {
        *shift=integer(0);
        return e==scale?integer(1):e;
    }
    E l=left(e),r=right(e),a,b;
    if(k==ADD || k==SUB) {
        E u=affine_entry(l,scale,&a),v=affine_entry(r,scale,&b);
        *shift=binary(k,a,b);
        return binary(k,u,v);
    }
    if(k==NEG) {
        E t=affine_entry(l,scale,&a);
        *shift=neg(a);
        return neg(t);
    }
    if(k==MUL && op(l)==NUM) {
        E t=affine_entry(r,scale,&a);
        *shift=mul(l,a);
        return mul(l,t);
    }
    if(k==DIV && op(r)==NUM) {
        E t=affine_entry(l,scale,&a);
        *shift=divide(a,r);
        return divide(t,r);
    }
    *shift=e;
    return integer(0);
}

/* Do not infer a repeated eigenvalue or a vanished chain from a
   floating comparison (even an exact symbolic exponential may underflow). */
static E on_zero(E e,E yes,E no)
{
    if(scalar_zero(e) || yes==no) return yes;
    int k=op(e);
    if(k==REAL) return no;
    /* Test an indicator or a zero-preserving scale only once. */
    if(k==PIECE) {
        E a=left(right(e)),b=right(right(e));
        if(isint(a,0) && isint(b,1))
            return node(PIECE,left(e),node(PAIR,yes,no));
        if(isint(a,1) && isint(b,0))
            return node(PIECE,left(e),node(PAIR,no,yes));
    }
    if(k==NUM || k==WIDE || k==PI || k==EULER || k==IMAG || k==EXP ||
       (k==SQRT && op(left(e))==NUM)) return no;
    return node(PIECE,node(EQ,e,integer(0)),node(PAIR,yes,no));
}

/* For diagonalization keep the exceptional locus outside the matrices.
   This lets nested invariant subspaces combine their conditions without
   putting a fictitious pole in an eigenvector. A null pointer requests J. */
static void defect(E *bad,E link)
{
    if(!bad || isint(link,0) || *bad==link) return;
    if(isint(link,1)) fail("Not diagonalizable");
    *bad=isint(*bad,0)?link:on_zero(link,*bad,integer(1));
}
static bool large_power(int64_t base,int n)
{
    if(base>INT32_MAX) return true;
    int64_t p=1;
    for(int i=0;i<n;i++) if((p*=base)>INT32_MAX) return true;
    return false;
}

/* A=hI+sB over Q. Removing scalar content before the characteristic
   recurrence avoids powering large common denominators or translations.
   Otherwise a repeated root may split into several rounded simple ones.
   Use diagonal differences so the common translation need not be a
   multiple of the scale. Every operation through B is exact. */
static __attribute__((noinline)) bool rational_content(const Mat *a,Mat *b,E *h,E *scale)
{
    int n=a->rows;
    E d=a->a[0][0];
    int64_t g=0,l=1,sum=0;
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
        E e=a->a[i][j];
        if(i==j && op(e=sub(e,d))!=NUM) return false;
        if(isint(e,0)) continue;
        int64_t v=num(e),w=den(e);
        g=gcd64(g,v<0?-v:v);
        l=l/gcd64(l,w)*w;
        if(l>INT32_MAX) return false;
    }
    if(!g) return false;
    E s=rat(g,l);
    for(int i=0;i<n;i++) {
        E e=divide(sub(a->a[i][i],d),s);
        if(cas_exact_den(e)!=1) return false;
        sum+=num(e);
    }
    E center=cas_add_mul(d,s,integer((sum+(sum<0?-n/2:n/2))/n));
    if(op(center)!=NUM) return false;
    /* Reserve one extra multiplication for the intermediate traces
       when a factor can exceed the degree-four radical formulas. */
    int64_t size=l/gcd64(l,den(center))*den(center);
    int64_t c=num(center);
    if(c<0) c=-c;
    if(g>size) size=g;
    if(c>size) size=c;
    if(!large_power(size,n+(n>=5))) return false;
    *b=storage(n,n,NULL);
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
        E e=a->a[i][j];
        if(i==j && op(e=sub(e,center))!=NUM) return false;
        if(op(e=divide(e,s))!=NUM || den(e)!=1) return false;
        b->a[i][j]=e;
    }
    *scale=s;
    *h=center;
    return true;
}

/* For A=hI+sB, reduce to the rational matrix B. If BP=PJ then
   A(PD)=(PD)(hI+s D^-1 J D), where each chain has column scales
   s^(k-1),...,s,1. At s=0 every vector is an eigenvector: keep P
   invertible, and remove the superdiagonal links instead. */
static __attribute__((noinline)) E affine_chains(const Mat *a,E *diag,bool pair)
{
    int n=a->rows;
    E scale=0,h=0,z=integer(0),one=integer(1);
    bool formal=false;
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
        E e=a->a[i][j];
        if(op(e)!=NUM) {
            if(!exact_tree(e)) return 0;
            formal=true;
        }
        if(i!=j && !scale && !isint(e,0)) scale=e;
    }
    if(!scale) return 0;
    Mat b;
    if(!formal) {
        if(n<3 || !rational_content(a,&b,&h,&scale)) return 0;
    } else {
        for(;;) {
            int k=op(scale);
            if(k==NEG || (k==DIV && op(right(scale))==NUM)) scale=left(scale);
            else if(k==MUL && op(left(scale))==NUM) scale=right(scale);
            else break;
        }
        if(op(scale)==NUM) scale=one;
        b=storage(n,n,NULL);
        for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
            E rest,t=affine_entry(a->a[i][j],scale,&rest);
            if(op(t)!=NUM) return 0;
            if(i==j && !h) h=rest;
            if(rest!=(i==j?h:z)) return 0;
            b.a[i][j]=t;
        }
        if((h==z && scale==one) || !exact_tree(h)) return 0;
    }
    /* A symbolic extraction can be followed by rational extraction.
       Integer B then has unit content and zero centering correction. */
    bool conditional=diag && !isint(on_zero(scale,z,one),1);
    E out=canonical(&b,conditional?NULL:diag,pair);
    bool approx=!exact_tree(out);
    if(approx && (formal || n>ROOT_DEG)) return 0;
    Mat p={0},j;
    if(pair) {
        unpack(&p,left(out));
        out=left(right(out));
    }
    unpack(&j,out);
    if(approx) {
        /* A normalized repeated spectrum may have numerical labels.
           Keep the rational translation and chain scale factored. */
        bool repeated=false;
        for(int i=0;i<n;i++) for(int k=0;k<i;k++)
            if(j.a[i][i]==j.a[k][k]) repeated=true;
        if(!repeated) return 0;
    }
    if(conditional) for(int i=1;i<n;i++) if(isint(j.a[i-1][i],1)) {
        /* The rational matrix is defective. At scale=0 the whole
           family still becomes hI and admits the identity basis. */
        init(&j,n,0);
        init(&p,n,1);
        for(int k=0;k<n;k++) j.a[k][k]=h;
        defect(diag,on_zero(scale,z,one));
        E result[]={pack(&p),pack(&j)};
        return list(result,2);
    }
    int depth=0;
    for(int k=n-1;k>=0;k--) {
        tick();
        E lambda=j.a[k][k];
        E mapped=cas_add_mul(h,scale,lambda);
        if(!formal && !exact_tree(mapped))
            mapped=node(ADD,h,node(MUL,scale,lambda));
        j.a[k][k]=mapped;
        if(k+1<n && isint(j.a[k][k+1],1)) {
            j.a[k][k+1]=on_zero(scale,z,one);
            if(pair) {
                ++depth;
                /* Keep a long chain exact without evaluating huge powers. */
                E factor=!formal && (large_power(num(scale),depth) ||
                                     large_power(den(scale),depth))?
                    node(POW,scale,integer(depth)):on_zero(scale,one,cas_pow_int(scale,depth));
                for(int i=0;i<n;i++) {
                    E e=p.a[i][k],v=mul(factor,e);
                    p.a[i][k]=formal || exact_tree(v)?v:node(MUL,factor,e);
                }
            }
        } else depth=0;
    }
    if(!pair) return pack(&j);
    if(approx && !usable(a,&p,&j)) return fail("Unresolved eigenspace");
    E result[]={pack(&p),pack(&j)};
    return list(result,2);
}

/* A homogeneous tridiagonal matrix has eigenvectors
     (r/b)^j sin((j+1) theta),  theta=k pi/(n+1),  r^2=bc.
   If b=c, take r=b: the same sine basis also works at b=c=0.
   Otherwise each one-sided zero gives one full nilpotent chain. */
static __attribute__((noinline)) E tridiagonal(const Mat *a,E *diag,bool pair)
{
    int n=a->rows;
    if(n<3) return 0;
    E d=a->a[0][0],b=a->a[0][1],c=a->a[1][0],one=integer(1),z=integer(0);
    if(b==z || c==z || !exact_tree(d) || !exact_tree(b) || !exact_tree(c)) return 0;
    if(n<5 && (b==c || (op(d)==NUM && op(b)==NUM && op(c)==NUM))) return 0;
    for(int i=0;i<n;i++) for(int j=0;j<n;j++)
        if(a->a[i][j]!=(i==j?d:j==i+1?b:i==j+1?c:z)) return 0;
    E r=b==c?b:unary(SQRT,mul(b,c));
    if(!exact_tree(r)) return 0;
    E g=b==c?one:divide(r,b),t=mul(integer(2),r),pi=cas_pi();
    if(!exact_tree(g)) return 0;
    E edge=b==c?z:on_zero(b,on_zero(c,z,one),on_zero(c,one,z));
    E both=diag && edge!=z?on_zero(b,c,one):one;
    defect(diag,edge);
    E *row=scratch(n*sizeof(E)),p=0,j=0;
    for(int i=n-1;i>=0;i--) {
        tick();
        for(int k=0;k<n;k++) row[k]=z;
        E theta=mul(rat(i+1,n+1),pi);
        row[i]=cas_add_mul(d,t,unary(COS,theta));
        if(i+1<n && !diag) row[i+1]=edge;
        j=cons(list(row,n),j);
        if(!pair) continue;
        E scale=cas_pow_int(g,i);
        for(int k=0;k<n;k++) {
            /* Fold phases into [0,pi/2] to share the n/2 sine values. */
            int deno=n+1,phase=((i+1)*(k+1))%(2*deno);
            bool minus=phase>=deno;
            if(minus) phase-=deno;
            if(phase>deno/2) phase=deno-phase;
            E phi=mul(rat(phase,deno),pi);
            E v=mul(scale,unary(SIN,phi));
            if(minus) v=neg(v);
            if(diag) v=on_zero(both,integer(i==k),v);
            else if(edge!=z) {
                E upper=k==i?cas_pow_int(b,n-1-k):z;
                E lower=k+i==n-1?cas_pow_int(c,i):z;
                v=on_zero(b,on_zero(c,integer(i==k),lower),on_zero(c,upper,v));
            }
            row[k]=v;
        }
        p=cons(list(row,n),p);
    }
    if(!pair) return j;
    E result[]={p,j};
    return list(result,2);
}

/* Choose a nonzero off-diagonal coordinate at specialization time.
   With h=tr(A)/2, q=(a-d)/2 and t^2=q^2+bc, the two vectors
   (b,-q+-t) work for b!=0. If b=0 use (q+-t,c) instead. At t=0
   the second vector must be replaced by a generalized eigenvector.
   If b=c=0 take the identity, even when the two eigenvalues coincide. */
static E coordinate(E b,E c,E upper,E lower,E identity)
{
    return on_zero(b,on_zero(c,identity,lower),upper);
}
/* A triangular pair needs no radicals or divisions. Preserve the
   diagonal order, and choose a short polynomial basis for each gap. */
static E triangular_pair(E x,E y,E b,bool upper,E *diag,bool pair)
{
    E z=integer(0),o=integer(1),gap=mq_clean(sub(y,x),NULL);
    E link=on_zero(gap,on_zero(b,z,o),z);
    defect(diag,link);
    Mat j,p;
    init(&j,2,0);
    j.a[0][0]=x; j.a[1][1]=y;
    if(!diag) j.a[0][1]=link;
    if(!pair) return pack(&j);
    init(&p,2,1);
    if(upper) {
        if(!diag) p.a[0][0]=on_zero(gap,on_zero(b,o,b),o);
        p.a[0][1]=on_zero(gap,z,b);
        p.a[1][1]=on_zero(gap,o,gap);
    } else {
        p.a[0][0]=on_zero(gap,diag?o:on_zero(b,o,z),neg(gap));
        p.a[1][0]=diag?on_zero(gap,z,b):b;
        if(!diag) {
            p.a[0][1]=link;
            p.a[1][1]=on_zero(link,o,z);
        }
    }
    E result[]={pack(&p),pack(&j)};
    return list(result,2);
}
static E symbolic_pair(const Mat *a,E *diag,bool pair)
{
    E **x=a->a;
    /* A decimal coefficient must not send a parameterized matrix to
       the fixed-spectrum fallback. Its roots can still coalesce. */
    bool formal=false,parameters=has_parameters(a);
    for(int u=0;u<2;u++) for(int v=0;v<2;v++) {
        if(parameters?contains_kind(x[u][v],INF):!exact_tree(x[u][v])) return 0;
        if(op(x[u][v])!=NUM) formal=true;
    }
    if(!formal) return 0;
    E b=x[0][1],c=x[1][0],two=integer(2),z=integer(0),one=integer(1);
    E h=divide(add(x[0][0],x[1][1]),two);
    E q=divide(sub(x[0][0],x[1][1]),two);
    E ub,uc,us;
    b=mq_clean(b,&ub); c=mq_clean(c,&uc);
    if((b==z)!=(c==z))
        return triangular_pair(x[0][0],x[1][1],b==z?c:b,b!=z,diag,pair);
    h=mq_clean(h,NULL); q=mq_clean(q,NULL);
    E s=mq_clean(add(mul(q,q),mul(b,c)),&us),t=b==z || c==z?q:unary(SQRT,s);
    if(!parameters && !exact_tree(t)) return 0;
    E active=on_zero(ub,on_zero(uc,z,one),one),link=on_zero(us,active,z);
    defect(diag,link);
    Mat j,v;
    init(&j,2,0);
    j.a[0][0]=on_zero(active,x[0][0],sub(h,t));
    j.a[1][1]=on_zero(active,x[1][1],add(h,t));
    if(!diag) j.a[0][1]=link;
    if(!pair) return pack(&j);
    init(&v,2,0);
    v.a[0][0]=coordinate(ub,uc,b,sub(q,t),one);
    v.a[1][0]=coordinate(ub,uc,sub(neg(t),q),c,z);
    E u=coordinate(ub,uc,b,add(q,t),z);
    E w=coordinate(ub,uc,sub(t,q),c,one);
    if(diag) {
        /* Keep the normalization of the non-degenerate two-root basis.
           At a scalar matrix there is no gap to divide by. */
        E den=link==z || t==z?one:on_zero(active,one,t);
        v.a[0][1]=divide(u,den);
        v.a[1][1]=divide(w,den);
    } else {
        v.a[0][1]=on_zero(us,coordinate(ub,uc,z,one,z),u);
        v.a[1][1]=on_zero(us,coordinate(ub,uc,one,z,one),w);
    }
    E result[]={pack(&v),pack(&j)};
    return list(result,2);
}
/* With three equal diagonal entries, a triangular nilpotent part
   has rank two exactly when both adjacent entries are nonzero.
   Otherwise choose a nonzero column for the two-chain, and complete
   the basis inside the kernel. Reverse coordinates for lower triangles. */
static void nil_three(E *p,E b,E c,E d)
{
    E one=integer(1),z=integer(0);
    p[0]=on_zero(b,on_zero(d,on_zero(c,one,c),c),on_zero(d,b,mul(b,d)));
    p[3]=on_zero(b,d,z);
    p[1]=on_zero(b,z,on_zero(d,z,c));
    p[4]=on_zero(b,on_zero(d,on_zero(c,one,z),z),on_zero(d,one,d));
    p[7]=on_zero(b,on_zero(d,on_zero(c,z,one),one),z);
    p[2]=on_zero(b,on_zero(d,z,one),z);
    p[5]=on_zero(b,on_zero(d,on_zero(c,z,one),z),on_zero(d,neg(c),z));
    p[8]=on_zero(b,on_zero(d,on_zero(c,one,z),z),on_zero(d,b,one));
    p[6]=z;
}
static E symbolic_three(const Mat *a,E *diag,bool pair)
{
    E **x=a->a,z=integer(0),one=integer(1),h=x[0][0];
    if(x[1][1]!=h || x[2][2]!=h) return 0;
    int i=(x[1][0]!=z || x[2][0]!=z || x[2][1]!=z)?2:0,k=2-i;
    if(x[k][i]!=z || x[k][1]!=z || x[1][i]!=z) return 0;
    E b=x[i][1],d=x[1][k],c=x[i][k];
    if((!diag && b==d && c==z) ||
       (op(b)==NUM && op(c)==NUM && op(d)==NUM) ||
       !exact_tree(b) || !exact_tree(c) || !exact_tree(d)) return 0;
    E active=on_zero(b,on_zero(d,on_zero(c,z,one),one),one);
    Mat j,p;
    init(&j,3,0);
    for(int l=0;l<3;l++) j.a[l][l]=h;
    if(!diag) {
        j.a[0][1]=active;
        j.a[1][2]=on_zero(b,z,on_zero(d,z,one));
    }
    if(!pair) return pack(&j);
    if(diag) {
        defect(diag,active);
        init(&p,3,1);
    } else {
        init(&p,3,0);
        E v[9];
        nil_three(v,b,c,d);
        memcpy(p.a[i],v,3*sizeof(E));
        memcpy(p.a[1],v+3,3*sizeof(E));
        memcpy(p.a[k],v+6,3*sizeof(E));
    }
    E result[]={pack(&p),pack(&j)};
    return list(result,2);
}

/* For T=[a b c; 0 d f; 0 0 g], a=g!=d does not automatically
   imply a two-chain.  Eliminating the middle coordinate gives the
   effective coupling b*f+(a-d)*c. Its vanishing restores a second
   eigenvector. Use polynomial columns on all five equality partitions. */
static __attribute__((noinline)) E merged_three(const Mat *a,const int *u,
                                               E *diag,bool pair)
{
    E z=integer(0),o=integer(1);
    int i=u[0],j=u[1],k=u[2];
    E x=a->a[i][i],y=a->a[j][j],w=a->a[k][k];
    E b=a->a[i][j],c=a->a[i][k],f=a->a[j][k];
    E r=sub(y,x),s=sub(w,y),t=sub(w,x),l=mul(b,f),v=cas_sub_mul(l,c,r);
    E B=on_zero(b,o,b),F=on_zero(f,o,f),V=on_zero(v,o,v);
    E active=on_zero(b,on_zero(f,on_zero(c,z,o),o),o);
    E link=on_zero(r,on_zero(s,active,on_zero(b,z,o)),
                   on_zero(t,on_zero(v,z,o),z));
    E last=on_zero(s,on_zero(r,on_zero(b,z,on_zero(f,z,o)),on_zero(f,z,o)),z);
    Mat m,p;
    init(&m,3,0);
    m.a[0][0]=x;
    m.a[1][1]=on_zero(t,w,y);
    m.a[2][2]=on_zero(t,y,w);
    if(!diag) { m.a[0][1]=link; m.a[1][2]=last; }
    if(!pair) return pack(&m);
    init(&p,3,0);
    /* At all equal eigenvalues use the nonzero columns of N and N^2.
       For a single two-chain, complete it inside the kernel of N. */
    E nil[9];
    nil_three(nil,b,c,f);
    E three=add(mul(c,s),l),middle=mul(t,f),end=mul(t,s);
    E ab[9]={B,z,three,z,o,middle,z,z,end};
    E ac[9]={V,z,b,z,f,r,z,neg(r),z};
    E bc[9]={o,mul(b,F),c,z,mul(r,F),f,z,z,r};
    E unique[9]={o,b,three,z,r,middle,z,z,end};
    for(int h=0;h<9;h++) {
        p.a[u[h/3]][h%3]=on_zero(r,on_zero(s,nil[h],ab[h]),
                                on_zero(t,ac[h],on_zero(s,bc[h],unique[h])));
    }
    if(diag) {
        defect(diag,link);
        defect(diag,last);
        p.a[i][0]=o;
    }
    E result[]={pack(&p),pack(&m)};
    return list(result,2);
}

/* A weighted bidiagonal chain with a single diagonal value can break
   at any set of zero links. Never multiply an eigenvector by zero. */
static E one_value_path(const Mat *a,const int *u,E *diag,bool pair)
{
    int n=a->rows;
    Mat j,p={0};
    init(&j,n,0);
    if(pair) init(&p,n,0);
    E o=integer(1),z=integer(0),scale=o;
    for(int i=n-1;i>=0;i--) {
        j.a[i][i]=a->a[u[i]][u[i]];
        if(i+1<n) {
            E b=a->a[u[i]][u[i+1]];
            if(diag) defect(diag,on_zero(b,z,o));
            else {
                j.a[i][i+1]=on_zero(b,z,o);
                if(pair) scale=mul(on_zero(b,o,b),scale);
            }
        }
        if(pair) p.a[u[i]][i]=scale;
    }
    if(!pair) return pack(&j);
    E result[]={pack(&p),pack(&j)};
    return list(result,2);
}

typedef struct {
    int n,d,e,size;
    E *value,*rep,*edge,*test,*jet;
    int *kind,*cut;
    bool pair;
} Path;

/* In a connected segment of an upper bidiagonal T, put
   v_i(t)=prod_{k>=i} b_k * prod_{k<i}(t-d_k). Then
   (T-tI)v(t)=-det(tI-T)e_last. At a root r of multiplicity m,
   the first m coefficients of v(r+h) are a Jordan chain.
   The combined columns are invertible by Hermite interpolation:
   these polynomials have all degrees with nonzero leading terms.
   Store diag(J) plus either its first superdiagonal or all but row zero of P. */
static void path_leaf(Path *p,int first,int end,E *out)
{
    int n=p->n;
    E z=integer(0),o=integer(1),*v=p->jet;
    for(int i=0;i<p->size;i++) out[i]=z;
    int col=first;
    for(int i=first;i<end;i++) {
        E t=p->rep[p->kind[i]];
        int mult=0;
        for(int l=first;l<end;l++) if(p->rep[p->kind[l]]==t) {
            if(l<i) break;
            /* Use the actual occurrence in the polynomial. Other labels
               need not be rewritten just because two more roots agree.
               Below row l the product already has too many zero factors. */
            E x=out[col]=p->value[p->kind[l]];
            if(mult && !p->pair) out[n+col-1]=o;
            for(int j=0;j<=mult;j++) v[j]=j?z:o;
            if(p->pair) for(int k=first;k<=l;k++) {
                if(k) out[k*n+col]=v[mult];
                if(k==l) break;
                E d=sub(x,p->value[p->kind[k]]);
                for(int j=mult;j>0;j--) v[j]=cas_add_mul(v[j-1],d,v[j]);
                v[0]=mul(d,v[0]);
            }
            mult++;
            col++;
        }
    }
}
static void path_cases(Path *p,int i,int first,int end,int labels,E *out)
{
    tick();
    while(i<p->d && !(labels&(1<<i))) i++;
    if(i==p->d) { path_leaf(p,first,end,out); return; }
    p->rep[i]=p->value[i];
    path_cases(p,i+1,first,end,labels,out);
    int saved=scratch_mark();
    E *alt=NULL;
    for(int k=0;k<i;k++) {
        if(!(labels&(1<<k)) || p->rep[k]!=p->value[k]) continue;
        E test=sub(p->value[i],p->value[k]);
        if(isint(on_zero(test,integer(0),integer(1)),1)) continue;
        p->rep[i]=p->value[k];
        if(!alt) alt=scratch(p->size*sizeof(E));
        path_cases(p,i+1,first,end,labels,alt);
        for(int j=0;j<p->size;j++) out[j]=on_zero(test,alt[j],out[j]);
    }
    scratch_release(saved);
}

/* For each column, the closest zero edge on either side determines
   its entire component. Build each possible interval only once, using
   only labels inside it. Later starts and earlier ends take priority. */
static void path_segments(Path *p,E *out)
{
    int n=p->n;
    if(!p->e) {
        path_cases(p,0,0,n,(1<<p->d)-1,out);
        return;
    }
    E *segment=scratch(p->size*sizeof(E));
    E *suffix=scratch(p->size*sizeof(E));
    for(int first=0;first<n;first++) {
        if(first && !p->cut[first-1]) continue;
        for(int end=n;end>first;end--) {
            if(end<n && !p->cut[end-1]) continue;
            int valid=0;
            for(int i=first;i<end;i++) valid|=1<<p->kind[i];
            path_cases(p,0,first,end,valid,segment);
            for(int i=first;i<end;i++) for(int k=0;k<(p->pair?n:2);k++) {
                int idx=k*n+i;
                suffix[idx]=end==n?segment[idx]:on_zero(p->edge[end-1],segment[idx],suffix[idx]);
            }
        }
        for(int i=first;i<n;i++) for(int k=0;k<(p->pair?n:2);k++) {
            int idx=k*n+i;
            out[idx]=first?on_zero(p->edge[first-1],suffix[idx],out[idx]):suffix[idx];
        }
    }
}

/* For diagonalization, forward products suffice even with many labels.
   An upper bidiagonal segment is cyclic, so a repeated diagonal value
   within the same segment is precisely the obstruction.  A zero link
   between equal entries instead forces the corresponding vector
   coordinate to zero. Never form 0/0 for that valid specialization. */
static E path_diagonal(const Mat *a,const int *u,E *diag)
{
    int n=a->rows;
    Mat d,p;
    init(&d,n,0);
    init(&p,n,0);
    E z=integer(0),o=integer(1),valid=o;
    for(int j=0;j<n;j++) {
        E t=d.a[j][j]=a->a[u[j]][u[j]];
        E y=o,active=o,ok=o;
        p.a[u[j]][j]=o;
        for(int i=j-1;i>=0;i--) {
            E w=a->a[u[i]][u[i+1]],gap=sub(t,a->a[u[i]][u[i]]);
            active=on_zero(w,z,active);
            ok=mul(ok,on_zero(gap,on_zero(active,o,z),o));
            y=divide(mul(w,y),on_zero(gap,o,gap));
            p.a[u[i]][j]=y;
        }
        valid=mul(valid,ok);
    }
    defect(diag,on_zero(valid,o,z));
    E result[]={pack(&p),pack(&d)};
    return list(result,2);
}

static __attribute__((noinline)) E symbolic_path(const Mat *a,const int *u,E *diag,bool pair)
{
    int n=a->rows;
    E x=a->a[u[0]][u[0]],o=integer(1),z=integer(0);
    bool common=true;
    for(int i=0;i<n;i++) {
        if(a->a[u[i]][u[i]]!=x) common=false;
    }
    if(common) return one_value_path(a,u,diag,pair);
    if(diag && n<=24) return path_diagonal(a,u,diag);
    if(n>16) return 0;
    Path p={.n=n,.pair=pair,.size=pair?n*n:2*n};
    p.value=scratch(5*n*sizeof(E));
    p.rep=p.value+n; p.edge=p.rep+n; p.test=p.edge+n;
    p.jet=p.test+n;
    p.kind=scratch(2*n*sizeof(int)); p.cut=p.kind+n;
    for(int i=0;i<n;i++) {
        E d=a->a[u[i]][u[i]];
        int l=0;
        while(l<p.d && p.value[l]!=d) l++;
        if(l==p.d) p.value[p.d++]=d;
        p.kind[i]=l;
        if(i+1==n) continue;
        E b=p.edge[i]=a->a[u[i]][u[i+1]];
        if(isint(on_zero(b,z,o),1)) continue;
        l=0;
        while(l<p.e && p.test[l]!=b) l++;
        if(l==p.e) p.test[p.e++]=b;
        p.cut[i]=1<<l;
    }
    /* Resolve a central label and the two endpoints before their
       neighbours. A collision across distant positions moves many
       columns together. Testing these cases near the root lets the
       unaltered suffixes share their smaller decision subtrees. */
    if(p.d>=5) {
        int mid=p.d/2;
        for(int i=0;i<p.d;i++) {
            int pos=i==mid?0:!i?1:p.d-i+1-(i<mid);
            p.rep[pos]=p.value[i];
            p.jet[i]=pos;
        }
        for(int i=0;i<n;i++) p.kind[i]=p.jet[p.kind[i]];
        memcpy(p.value,p.rep,p.d*sizeof(E));
    }
    /* Decide all constant labels first. A single free label can
       equal only one of them, regardless of its position in A. */
    for(int i=0,k=0;i<p.d;i++) if(op(p.value[i])==NUM || op(p.value[i])==WIDE) {
        E v=p.value[k]; p.value[k]=p.value[i]; p.value[i]=v;
        for(int j=0;j<n;j++) {
            if(p.kind[j]==k) p.kind[j]=i;
            else if(p.kind[j]==i) p.kind[j]=k;
        }
        k++;
    }
    /* Up to five positions need at most 5+4*2+3*5+2*15+52 = 110
       interval partitions, each at most 25 handles. For longer paths
       retain the conservative bound by label partitions and cuts. */
    static const int bell[]={1,1,2,5,15,52,203};
    int limit=(4096/p.size)>>p.e;
    if(n>5 && (p.d>6 || bell[p.d]>limit)) {
        /* Constant labels cannot coalesce with one another. This
           tighter bound admits paths with only a few free entries. */
        int branches=1;
        for(int i=0;i<p.d;i++) {
            int choices=1;
            for(int j=0;j<i;j++) {
                E t=sub(p.value[i],p.value[j]);
                if(!isint(on_zero(t,z,o),1)) choices++;
            }
            branches*=choices;
            if(branches>limit) return 0;
        }
    }
    E *v=scratch(p.size*sizeof(E));
    path_segments(&p,v);
    Mat j,b={0};
    init(&j,n,0);
    if(pair) init(&b,n,0);
    /* Apply the row scaling only once. Replacing zero factors by one
       keeps it invertible and preserves every active edge ratio. */
    /* Adjacent equal labels form a Jordan link precisely when no cut
       separates their columns. The first coordinate of v is constant
       on its component; all its positive-order derivatives vanish.
       Thus neither row needs its own tree of collision conditions.
       In row zero a cut before column j also zeros the prefix product. */
    if(pair) {
        p.jet[0]=o;
        for(int i=1;i<n;i++) p.jet[i]=mul(p.jet[i-1],p.edge[i-1]);
    }
    E scale=o;
    for(int i=n-1;i>=0;i--) {
        j.a[i][i]=v[i];
        if(i+1<n) {
            if(pair) {
                E gap=sub(v[i+1],v[i]);
                j.a[i][i+1]=on_zero(p.edge[i],z,on_zero(gap,o,z));
                b.a[u[0]][i+1]=on_zero(gap,z,mul(p.jet[i+1],scale));
                scale=mul(on_zero(p.edge[i],o,p.edge[i]),scale);
            } else j.a[i][i+1]=v[n+i];
        }
        if(i && pair) for(int k=0;k<n;k++) b.a[u[i]][k]=mul(scale,v[i*n+k]);
    }
    if(!pair) return pack(&j);
    b.a[u[0]][0]=scale;
    E result[]={pack(&b),pack(&j)};
    return list(result,2);
}

static bool formal_entry(E x)
{
    tick();
    if(op(x)<ADD) return op(x)==VAR;
    return formal_entry(left(x)) || (right(x) && formal_entry(right(x)));
}

/* Solve T P = P D on an invariant flag.  Earlier pivot vectors are
   already eigenvectors. Subtracting their multiples lets us set each
   free coordinate to zero when eigenvalues coincide. The corresponding
   right-hand side must then vanish; a violation is a Jordan obstruction.
   Keep the conditions for the entire basis, not per-entry zero divisors. */
static E flag_basis(const Mat *a,const int *u,E *diag,bool pair)
{
    int n=a->rows;
    E z=integer(0),o=integer(1);
    Mat p,d;
    /* With one free label and distinct fixed labels, at most one
       off-diagonal coupling survives on any specialization. */
    if(!diag) {
        int unknown=0;
        for(int i=0;i<n;i++) {
            E x=a->a[u[i]][u[i]];
            if(op(x)!=NUM && op(x)!=WIDE) {
                if(++unknown>1) return 0;
            } else for(int k=0;k<i;k++)
                if(scalar_zero(sub(x,a->a[u[k]][u[k]]))) return 0;
        }
    }
    init(&p,n,0); init(&d,n,0);
    for(int j=0;j<n;j++) {
        tick();
        E t=d.a[j][j]=a->a[u[j]][u[j]];
        p.a[u[j]][j]=o;
        for(int i=j-1;i>=0;i--) {
            E *r=a->a[u[i]],s=z;
            for(int k=i+1;k<=j;k++) if(r[u[k]]!=z && p.a[u[k]][j]!=z)
                s=add(s,mul(r[u[k]],p.a[u[k]][j]));
            if(!diag) for(int k=i+1;k<j;k++)
                if(d.a[k][j]!=z) s=cas_sub_mul(s,p.a[u[i]][k],d.a[k][j]);
            if(s==z) continue;
            E gap=sub(t,r[u[i]]);
            if(diag) defect(diag,on_zero(gap,on_zero(s,z,o),z));
            else d.a[i][j]=on_zero(gap,s,z);
            if(!scalar_zero(gap)) p.a[u[i]][j]=on_zero(gap,z,divide(s,gap));
        }
    }
    /* Move the generalized vector next to the corresponding eigenvector.
       The exceptional sets are disjoint, so store the normalized links
       separately until all original couplings have been examined. */
    if(!diag) {
        Mat block;
        init(&block,n,0);
        for(int i=0;i<n;i++) block.a[i][i]=d.a[i][i];
        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) {
            E v=d.a[i][j];
            if(v==z) continue;
            int l=i+1;
            block.a[i][l]=on_zero(v,block.a[i][l],o);
            E t=block.a[l][l];
            block.a[l][l]=on_zero(v,t,d.a[j][j]);
            block.a[j][j]=on_zero(v,block.a[j][j],d.a[l][l]);
        }
        if(!pair) return pack(&block);
        E *raw=scratch(n*sizeof(E));
        for(int k=0;k<n;k++) {
            E *r=p.a[k];
            memcpy(raw,r,n*sizeof(E));
            for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) {
                E v=d.a[i][j];
                if(v==z) continue;
                r[i]=on_zero(v,r[i],mul(v,raw[i]));
                if(j!=i+1) {
                    r[i+1]=on_zero(v,r[i+1],raw[j]);
                    r[j]=on_zero(v,r[j],raw[i+1]);
                }
            }
        }
        d=block;
    }
    E result[]={pack(&p),pack(&d)};
    return list(result,2);
}

/* A single active row or column is a rank-one square-zero perturbation
   of hI. A nonzero spoke chooses the unique two-chain and a full basis
   of the kernel. No division, including at a change of pivot or rank. */
static E star_chain(const Mat *a,const int *u,bool pair)
{
    int n=a->rows,last=n-1;
    E h=a->a[0][0],z=integer(0),o=integer(1);
    bool row=true,col=true;
    for(int i=0;i<n;i++) {
        if(a->a[u[i]][u[i]]!=h) return 0;
        for(int j=i+1;j<n;j++) if(a->a[u[i]][u[j]]!=z) {
            if(i) row=false;
            if(j!=last) col=false;
        }
    }
    if(!row && !col) return 0;
    int c=u[row?0:last];
    Mat p={0},d;
    init(&d,n,0);
    for(int i=0;i<n;i++) d.a[i][i]=h;
    if(pair) init(&p,n,1);
    for(int j=last-1;j>=0;j--) {
        int leaf=u[j+row];
        E w=row?a->a[c][leaf]:a->a[leaf][c];
        if(w==z) continue;
        tick();
        d.a[0][1]=on_zero(w,d.a[0][1],o);
        if(!pair) continue;
        for(int i=0;i<n;i++) {
            E f=row?(i==c?w:z):(i==c?z:a->a[i][c]);
            p.a[i][0]=on_zero(w,p.a[i][0],f);
            p.a[i][1]=on_zero(w,p.a[i][1],integer(i==(row?leaf:c)));
            for(int k=1;k<last;k++) {
                int l=u[(k==j?0:k)+row];
                /* Replace the pivot leaf in the list by leaf zero. */
                E v=i==l?(row?w:o):i==leaf && row?neg(a->a[c][l]):z;
                p.a[i][k+1]=on_zero(w,p.a[i][k+1],v);
            }
        }
    }
    if(!pair) return pack(&d);
    E result[]={pack(&p),pack(&d)};
    return list(result,2);
}

/* Arrange a directed acyclic pattern in upper-triangular order without
   altering the original matrix. Retain row indices for the returned P. */
static E symbolic_triangle(const Mat *a,E *diag,bool pair)
{
    int n=a->rows;
    if(n<3) return 0;
    int *u=scratch(n*sizeof(int)),*incoming=scratch(n*sizeof(int));
    bool formal=false;
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
        E x=a->a[i][j];
        if(op(x)!=NUM && op(x)!=WIDE) {
            if(contains_kind(x,INF)) return 0;
            if(!formal) formal=formal_entry(x);
        }
        if(i!=j && !isint(x,0)) incoming[j]++;
    }
    if(!formal) return 0;
    for(int k=0;k<n;k++) {
        int i=0;
        while(i<n && incoming[i]) i++;
        if(i==n) return 0;
        incoming[i]=-1;
        u[k]=i;
        for(int j=0;j<n;j++) if(i!=j && !isint(a->a[i][j],0)) incoming[j]--;
    }
    if(n==3) return merged_three(a,u,diag,pair);
    for(int i=0;i<n;i++) for(int j=i+2;j<n;j++)
        if(!isint(a->a[u[i]][u[j]],0)) {
            E star=diag?0:star_chain(a,u,pair);
            return star?star:flag_basis(a,u,diag,pair);
        }
    return symbolic_path(a,u,diag,pair);
}

/* Weakly connected components give a permutation to block diagonal
   form. Separate symbolic components before computing a characteristic
   polynomial. A connected subproblem cannot split recursively. */
static __attribute__((noinline)) E isolated_blocks(Mat *a,E *diag,bool pair)
{
    int n=a->rows;
    bool asymmetric=false,formal=false,one_sided=false;
    int *order=scratch(n*sizeof(int)),*end=scratch(n*sizeof(int));
    bool *seen=scratch(n*sizeof(bool));
    int total=0,largest=0;
    for(int i=0;i<n;i++) if(!seen[i]) {
        int start=total;
        order[total++]=i;
        seen[i]=true;
        for(int q=start;q<total;q++) {
            int r=order[q];
            for(int k=0;k<n;k++) {
                E u=a->a[r][k],v=a->a[k][r];
                if(op(u)!=NUM && op(u)!=REAL && op(u)!=WIDE) formal=true;
                if(scalar_zero(u) && scalar_zero(v)) continue;
                if(u!=v) asymmetric=true;
                if(scalar_zero(u)!=scalar_zero(v)) one_sided=true;
                if(!seen[k]) {
                    seen[k]=true;
                    order[total++]=k;
                }
            }
        }
        if(total-start>largest) largest=total-start;
        end[start]=total;
    }
    if(largest==n || (!formal && (!asymmetric || one_sided || largest>2))) return 0;
    Mat j,p={0};
    init(&j,n,0);
    if(pair) init(&p,n,0);
    for(int col=0;col<n;col=end[col]) {
        int d=end[col]-col,*r=order+col;
        if(d==1) {
            j.a[col][col]=a->a[r[0]][r[0]];
            if(pair) p.a[r[0]][col]=integer(1);
            continue;
        }
        int saved=scratch_mark();
        Mat sub=storage(d,d,NULL),block;
        for(int u=0;u<d;u++) for(int v=0;v<d;v++) sub.a[u][v]=a->a[r[u]][r[v]];
        E result=canonical(&sub,diag,pair);
        if(pair) {
            unpack(&block,left(result));
            for(int u=0;u<d;u++) for(int v=0;v<d;v++)
                p.a[r[u]][col+v]=block.a[u][v];
            result=left(right(result));
        }
        unpack(&block,result);
        for(int u=0;u<d;u++) for(int v=0;v<d;v++)
            j.a[col+u][col+v]=block.a[u][v];
        scratch_release(saved);
    }
    if(!pair) return pack(&j);
    E result[]={pack(&p),pack(&j)};
    return list(result,2);
}

static bool has_parameters(const Mat *a)
{
    for(int i=0;i<a->rows;i++) for(int j=0;j<a->cols;j++)
        if(op(a->a[i][j])>=VAR && formal_entry(a->a[i][j])) return true;
    return false;
}

/* Forward elimination stays polynomial until all surviving pivots are
   known. In the zero arm we try another row, then another column. This
   matters after copying a result, where re-running ref() is impossible. */
typedef struct {
    int h,w,pivot[6],budget;
    bool full;
    E x;
    QFrac *q;
    /* In spectral mode each leaf has its own free columns. Branch
       on the entire basis before different pivot patterns are merged. */
    E label,basis,roots;
} Strata;

static bool strata_cells(E f,int *room)
{
    if(--*room<0 || op(f)==REAL) return false;
    return op(f)<ADD || (strata_cells(left(f),room) &&
        (!right(f) || strata_cells(right(f),room)));
}

static E strata_reduce(Strata *s,E f)
{
    if(s->x && op(f)>=ADD && qf_read(f,s->x,s->q))
        return qf_expr(s->q,s->x);
    return f;
}

static bool row_strata(Strata *s,E *a,int r,int j,int depth)
{
    int h=s->h,w=s->w,n=h*w;
    /* This path works on at most 36 entries. Reserving the entire
       small-workspace budget disabled every conditional pivot before
       the first split. The branch copies use checked allocations. */
    if(depth>12 || --s->budget<0 || scratch_available()<6144) return false;
    tick();
    for(;r<h && j<w;j++) {
        if(!s->full && r+1==h) return true;
        int p=-1,best=INT32_MAX;
        for(int i=r;i<h;i++) {
            E v=a[i*w+j];
            if(isint(v,0)) continue;
            int weight=256;
            if(!strata_cells(v,&weight)) return false;
            int cost=op(v)==NUM?0:257-weight;
            if(s->x) {
                int degree=polynomial_order(v,s->x);
                if(degree<0 || degree>ROOT_DEG) return false;
                cost+=degree*256;
            }
            if(cost<best) { p=i; best=cost; }
        }
        if(p<0) continue;
        E *row=a+r*w;
        for(int k=j;k<w;k++) {
            E tmp=row[k];
            row[k]=a[p*w+k];
            a[p*w+k]=tmp;
        }
        E lead=row[j],v=lead,value=integer(0);
        int mem=scratch_mark();
        E *other=NULL,zero_basis=0,zero_roots=0;
        bool split=op(lead)!=NUM;
        for(int i=0;i<r;i++) if(a[i*w+s->pivot[i]]==lead) split=false;
        if(split) {
            /* A linear condition fixes the parameter exactly. Substituting
               it throughout also discards impossible nested branches. */
            QPoly *mod=NULL;
            if(s->x && qf_read(lead,s->x,s->q)) {
                if(s->q->p.d==1) {
                    v=s->x;
                    value=divide(neg(s->q->p.c[0]),s->q->p.c[1]);
                    if(op(value)!=NUM) return false;
                } else if(s->q->p.d>1) {
                    /* All roots of this pivot annihilate its multiples.
                       Reduce entries modulo the pivot without factoring. */
                    mod=scratch_try(sizeof(QPoly));
                    if(!mod) return false;
                    *mod=s->q->p;
                }
            } else if((op(lead)==ADD || op(lead)==SUB) &&
                      op(left(lead))==VAR && !depends(right(lead),left(lead))) {
                v=left(lead);
                value=op(lead)==ADD?neg(right(lead)):right(lead);
            }
            other=scratch_try(n*sizeof(E));
            if(!other) return false;
            for(int k=0;k<n;k++) {
                E u=a[k];
                if(op(v)==VAR && depends(u,v)) {
                    u=subst(u,v,value);
                    if(param_zero(u,false)) u=integer(0);
                } else if(mod && op(u)>=ADD && qf_read(u,s->x,s->q) &&
                          !s->q->q.d && isint(s->q->q.c[0],1) &&
                          s->q->p.d>=mod->d && qp_divrem(&s->q->p,mod,NULL))
                    u=qp_expr(&s->q->p,s->x);
                other[k]=a[k]==lead?integer(0):u;
            }
            other[r*w+j]=integer(0);
            for(int i=0;i<r;i++)
                if(isint(other[i*w+s->pivot[i]],0)) split=false;
            if(split && !row_strata(s,other,r,j,depth+1)) return false;
            zero_basis=s->basis; zero_roots=s->roots;
        }
        for(int i=r+1;i<h;i++) {
            E *b=a+i*w,f=b[j];
            if(isint(f,0)) continue;
            b[j]=integer(0);
            for(int k=j+1;k<w;k++) {
                b[k]=strata_reduce(s,difference(mul(lead,b[k]),mul(f,row[k])));
            }
        }
        s->pivot[r]=j;
        if(!row_strata(s,a,r+1,j+1,depth+1)) return false;
        if(split && s->label) {
            s->basis=on_zero(lead,zero_basis,s->basis);
            s->roots=on_zero(lead,zero_roots,s->roots);
        } else if(split) for(int i=0;i<n;i++) {
            if(!s->full && op(v)==VAR && !contains_kind(a[i],PIECE) &&
                subst(a[i],v,value)==other[i]) continue;
            a[i]=on_zero(lead,other[i],a[i]);
        }
        scratch_release(mem);
        return true;
    }
    if(s->full) for(int i=r-1;i>=0;i--) {
        E *row=a+i*w;
        int p=s->pivot[i];
        for(int k=p+1;k<w;k++) row[k]=strata_reduce(s,divide(row[k],row[p]));
        row[p]=integer(1);
        for(int t=0;t<i;t++) {
            E *b=a+t*w;
            for(int k=p+1;k<w;k++) b[k]=strata_reduce(s,difference(b[k],mul(b[p],row[k])));
            b[p]=integer(0);
        }
    }
    if(s->label) {
        /* Pivot rows express the dependent coordinates as a linear
           combination of free coordinates. Use one unit vector per free
           coordinate. A full rank leaf has no nonzero eigenvector. */
        E v[6],basis=0,roots=0;
        for(int i=w-1,k=r;i>=0;i--) {
            if(k && s->pivot[k-1]==i) { k--; continue; }
            for(int u=0;u<w;u++) v[u]=integer(i==u);
            for(int u=0;u<r;u++) v[s->pivot[u]]=neg(a[u*w+i]);
            basis=cons(list(v,w),basis);
            roots=cons(s->label,roots);
        }
        s->basis=basis?basis:node(NO_SOLUTION,0,0);
        s->roots=roots?roots:s->basis;
    }
    return true;
}

static bool stratified_rows(Mat *m,bool full,E label,E *basis,E *roots)
{
    int h=m->rows,w=m->cols;
    if(h>6 || w>6 || !has_parameters(m)) return false;
    Variables v={.budget=96};
    for(int i=0;i<h;i++) for(int j=0;j<w;j++) {
        Degree d={0};
        if(!degree_bound(&v,m->a[i][j],&d,0) || v.n>(label?10:6)) return false;
        for(int k=0;k<v.n;k++)
            if(op(v.x[k])!=VAR || d.q[k] || d.p[k]>6) return false;
    }
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Strata s={.h=h,.w=w,.budget=40,.full=full,.x=v.n==1?v.x[0]:0,.label=label};
    E *a=scratch_try(h*w*sizeof(E));
    s.q=scratch_try(sizeof(QFrac));
    bool ok=a && s.q;
    if(ok) {
        for(int i=0;i<h;i++) memcpy(a+i*w,m->a[i],w*sizeof(E));
        ok=row_strata(&s,a,0,0,0);
        int room=1100;
        if(label) {
            if(ok) ok=strata_cells(s.basis,&room) && strata_cells(s.roots,&room);
        } else for(int i=0;ok && i<h*w;i++) ok=strata_cells(a[i],&room);
    }
    if(ok && label) { *basis=s.basis; *roots=s.roots; }
    else if(ok) for(int i=0;i<h;i++) memcpy(m->a[i],a+i*w,w*sizeof(E));
    else rewind_pool(saved);
    scratch_release(mem);
    return ok;
}

/* A zero pivot may disappear after assigning a parameter. In a matrix
   with at most one entry per row, each active column contributes just one
   pivot. Track its destination symbolically; never divide by a candidate
   before knowing it survives. Denser polynomial arrays are
   handled separately by stratified_rows. */
static bool conditional_rows(Mat *m,bool full)
{
    int h=m->rows,w=m->cols;
    if(!has_parameters(m)) return false;
    E z=integer(0),one=integer(1);
    if(full && h==2 && w==2) {
        /* A known nonzero first pivot leaves one possible rank change.
           If the minor vanishes, retain the normalized nonzero row. */
        for(int i=0;i<2;i++) {
            E *r=m->a[i],*s=m->a[1-i];
            if(op(r[0])!=NUM || !num(r[0])) continue;
            E d;
            if(!field_rows(m,false,false,&d))
                d=minor2(r[0],r[1],s[0],s[1]);
            if(!formal_entry(d)) break;
            E b=divide(r[1],r[0]);
            m->a[0][0]=one;
            m->a[0][1]=on_zero(d,b,z);
            m->a[1][0]=z;
            m->a[1][1]=on_zero(d,z,one);
            return true;
        }
    }
    /* Two equations with a fixed first pivot. After eliminating that
       column, the first nonzero component of the residual row is its
       pivot. Build each column from right to left to avoid overwriting
       any candidate before the other branches have read it. */
    if(full && h==2 && w>2 && w<=6) for(int i=0;i<2;i++) {
        E *r=m->a[i],*s=m->a[1-i];
        if(op(r[0])!=NUM || !num(r[0])) continue;
        for(int k=0;k<2;k++) for(int j=0;j<w;j++)
            if(op(m->a[k][j])!=NUM && op(m->a[k][j])!=VAR) return false;
        for(int j=1;j<w;j++) {
            r[j]=divide(r[j],r[0]);
            s[j]=cas_sub_mul(s[j],s[0],r[j]);
        }
        for(int j=w-1;j>=1;j--) {
            E u=r[j],v=z;
            for(int k=w-1;k>=1;k--) {
                if(scalar_zero(s[k])) continue;
                E t=j<k?z:j==k?one:divide(s[j],s[k]);
                u=on_zero(s[k],u,cas_sub_mul(r[j],r[k],t));
                v=on_zero(s[k],v,t);
            }
            r[j]=u; s[j]=v;
        }
        r[0]=one; s[0]=z;
        m->a[0]=r; m->a[1]=s;
        return true;
    }
    /* Lone rows and 2x2 arrays of scalar letters have short enough
       branches to expose every rank, even when both first-column
       candidates can vanish. Longer rational functions use field_rows. */
    if(full && h<=2 && w==2) {
        E a=m->a[0][0],b=m->a[0][1];
        E c=h==2?m->a[1][0]:z,d=h==2?m->a[1][1]:z;
        if((op(a)==NUM || op(a)==VAR) && (op(b)==NUM || op(b)==VAR) &&
           (op(c)==NUM || op(c)==VAR) && (op(d)==NUM || op(d)==VAR) &&
           ((a!=z && b!=z) || (c!=z && d!=z))) {
            E minor=minor2(a,b,c,d);
            E second=on_zero(b,on_zero(d,z,one),one);
            if(c!=z) second=on_zero(c,second,divide(d,c));
            if(a!=z) second=on_zero(a,second,divide(b,a));
            m->a[0][0]=on_zero(a,on_zero(c,z,one),one);
            m->a[0][1]=on_zero(minor,second,z);
            if(h==2) {
                m->a[1][0]=z;
                m->a[1][1]=on_zero(minor,z,one);
            }
            return true;
        }
    }
    int unknown=0;
    for(int i=0;i<h;i++) {
        bool any=false;
        for(int j=0;j<w;j++) {
            E p=m->a[i][j];
            if(scalar_zero(p)) continue;
            if(any) return false;
            any=true;
            if(formal_entry(p)) unknown++;
        }
    }
    /* The rank expression appears in each candidate cell. Keep this
       branch bounded, as the printed matrix cannot share subtrees. */
    if(unknown>8) return false;
    E rank=z,first=z;
    int lo=0,hi=0;
    for(int j=0;j<w;j++) {
        E p=z;
        for(int i=h-1;i>=0;i--) {
            E u=m->a[i][j];
            if(!scalar_zero(u)) p=p==z?u:on_zero(u,p,u);
            m->a[i][j]=z;
        }
        if(p==z) continue;
        E active=op(p)==REAL?one:on_zero(p,z,one);
        E value=full?active:p;
        if(hi==lo) m->a[lo][j]=value;
        else if(hi==lo+1) {
            m->a[lo][j]=on_zero(first,value,z);
            m->a[hi][j]=on_zero(first,z,value);
        } else for(int i=lo;i<=hi;i++)
            m->a[i][j]=on_zero(sub(rank,integer(i)),value,z);
        rank=add(rank,active);
        if(active==one) lo++;
        else if(hi==lo) first=p;
        hi++;
    }
    return true;
}

/* A transposition preserving A singles out the eigenvector e_i-e_j.
   Such swaps form equivalence classes. The direct complement to all
   contrasts is the space of vectors constant on each class. Repeated
   roots shared by these spaces therefore create no Jordan links. */
static bool twins(const Mat *a,int i,int j)
{
    E **p=a->a;
    if(p[i][i]!=p[j][j] || p[i][j]!=p[j][i]) return false;
    for(int k=0;k<a->rows;k++) if(k!=i && k!=j &&
       (p[i][k]!=p[j][k] || p[k][i]!=p[k][j])) return false;
    return true;
}

static E structured(Mat *a,E *diag,bool pair);
static __attribute__((noinline)) E symbolic_groups(const Mat *a,E *diag,bool pair)
{
    typedef struct { int rep,count,start; E b; } Group;
    int n=a->rows,m=0;
    E z=integer(0),one=integer(1);
    Group *group=scratch(n*sizeof *group);
    int *index=scratch(n*sizeof *index);
    for(int i=0;i<n;i++) {
        tick();
        int g=0;
        while(g<m && !twins(a,i,group[g].rep)) g++;
        if(g==m) group[m++]=(Group){i,0,0,z};
        else group[g].b=a->a[i][group[g].rep];
        index[i]=g;
        group[g].count++;
    }
    if(m==n) return 0;
    int split=n-m;
    E *contrast=scratch(split*sizeof *contrast);
    Mat q=storage(m,m,NULL);
    int start=0;
    for(int g=0;g<m;g++) {
        Group *r=group+g;
        E *src=a->a[r->rep],d=src[r->rep],val=sub(d,r->b);
        if(!exact_tree(val)) return 0;
        r->start=start;
        for(int k=1;k<r->count;k++) contrast[start++]=val;
        for(int h=0;h<m;h++) {
            E t=h==g?cas_add_mul(d,integer(r->count-1),r->b):
                mul(integer(group[h].count),src[group[h].rep]);
            if(!exact_tree(t)) return 0;
            q.a[g][h]=t;
        }
    }
    E small=m<=2?canonical(&q,diag,pair):structured(&q,diag,pair);
    if(!small || !exact_tree(small)) return 0;
    E *row=scratch(n*sizeof *row),p=0,j=0;
    E basis=pair?left(small):0,block=pair?left(right(small)):small;
    /* Each representative is the first row of its group. Descending
       indices let count double as the next contrast column. */
    for(int i=n-1;i>=0;i--) {
        tick();
        for(int k=0;k<n;k++) row[k]=z;
        if(i<split) row[i]=contrast[i];
        else {
            E r=nth(block,i-split);
            for(int k=split;k<n;k++,r=right(r)) row[k]=left(r);
        }
        j=cons(list(row,n),j);
        if(!pair) continue;
        row[i]=z;
        int g=index[i];
        Group *c=group+g;
        if(i==c->rep) {
            int end=(g+1<m?group[g+1].start:split);
            for(int k=c->start;k<end;k++) row[k]=one;
        } else row[c->start+c->count-2]=integer(-1);
        c->count--;
        E r=nth(basis,g);
        for(int k=split;k<n;k++,r=right(r)) row[k]=left(r);
        p=cons(list(row,n),p);
    }
    if(!pair) return j;
    E result[]={p,j};
    return list(result,2);
}

/* If A commutes with an involution, its even and odd subspaces are
   invariant at every specialization. Try reversal, exchanging equal
   halves and swapping neighbours. No symmetry of A itself is needed.
   For odd order the fixed coordinate occurs only in the even block. */
static __attribute__((noinline)) E reflected(const Mat *a,E *diag,bool pair)
{
    int n=a->rows,h=n/2,m=n-h;
    int *u=scratch(2*m*sizeof *u),*v=u+m;
    for(int mode=0;;mode++) {
        if(mode==3) return 0;
        for(int i=0;i<m;i++) {
            u[i]=mode==2?2*i:i;
            v[i]=mode==0?n-1-i:mode==1?i+m:2*i+1;
            if(i==h) v[i]=u[i];
        }
        bool ok=true;
        E **p=a->a;
        for(int i=0;i<m && ok;i++) for(int k=0;k<m;k++)
            if(p[u[i]][u[k]]!=p[v[i]][v[k]] || p[u[i]][v[k]]!=p[v[i]][u[k]]) {
                ok=false;
                break;
            }
        if(ok) break;
    }
    Mat j,p={0};
    init(&j,n,0);
    if(pair) init(&p,n,0);
    for(int odd=0;odd<2;odd++) {
        int work=scratch_mark(),d=odd?h:m,start=odd?m:0;
        Mat q=storage(d,d,NULL);
        for(int i=0;i<d;i++) for(int k=0;k<d;k++) {
            E x=a->a[u[i]][u[k]],y=a->a[u[i]][v[k]];
            E t=k==h?x:odd?sub(x,y):add(x,y);
            if(!exact_tree(t)) return 0;
            q.a[i][k]=t;
        }
        E small=d<=2?canonical(&q,diag,pair):structured(&q,diag,pair);
        if(!small || !exact_tree(small)) return 0;
        E r=pair?left(small):0,s=pair?left(right(small)):small;
        for(int i=0;i<d;i++,s=right(s)) {
            E row=left(s);
            for(int k=start;k<start+d;k++,row=right(row)) j.a[start+i][k]=left(row);
            if(!pair) continue;
            row=left(r);
            r=right(r);
            for(int k=start;k<start+d;k++,row=right(row)) {
                E t=p.a[u[i]][k]=left(row);
                p.a[v[i]][k]=odd?neg(t):t;
            }
        }
        scratch_release(work);
    }
    if(!pair) return pack(&j);
    E result[]={pack(&p),pack(&j)};
    return list(result,2);
}

/* Arrowhead [h u; v dI]. Two distinct nonzero rational spokes give
   uE=1 and v_j!=0, E=e_k/u_k. Off s=uv=0, split ker(u) from
   span(v,center). On s=0 retain v in ker(u), replacing its j-th
   contrast. Then v,center,E give a single triangular three-chain
   with diagonal d,h,d and both couplings one. */
static __attribute__((noinline)) E arrowhead(const Mat *a,E *diag,bool pair)
{
    int n=a->rows,r=-1,k=-1,j=-1;
    E **m=a->a,z=integer(0),o=integer(1),s=z;
    for(int i=0;i<n;i++) {
        int edges=0;
        for(int l=0;l<n;l++) if(i!=l && (m[i][l]!=z || m[l][i]!=z)) edges++;
        if(edges>1) {
            if(r>=0) return 0;
            r=i;
        }
    }
    if(r<0) return 0;
    E h=m[r][r],d=m[r==0][r==0],*u=m[r];
    for(int i=0;i<n;i++) if(i!=r) {
        for(int l=0;l<n;l++) if(l!=r && m[i][l]!=(i==l?d:z)) return 0;
        s=cas_add_mul(s,u[i],m[i][r]);
        if(op(u[i])!=NUM || u[i]==z) continue;
        for(int l=0;l<n;l++) if(l!=i && l!=r && op(m[l][r])==NUM && m[l][r]!=z) {
            k=i; j=l; break;
        }
    }
    if(k<0 || !exact_tree(s) || !exact_tree(d) || !exact_tree(h)) return 0;
    if(diag) defect(diag,on_zero(s,o,z));
    Mat q=storage(2,2,NULL);
    q.a[0][0]=d; q.a[0][1]=o; q.a[1][0]=s; q.a[1][1]=h;
    E result=canonical(&q,diag,pair);
    E b=pair?left(result):0,t=pair?left(right(result)):result;
    E delta=sub(h,d);
    Mat p={0},block;
    init(&block,n,0);
    int l=n-3;
    for(int i=0;i<=l;i++) block.a[i][i]=d;
    block.a[l+1][l+1]=on_zero(s,d,left(left(t)));
    block.a[l+2][l+2]=on_zero(s,h,nth(nth(t,1),1));
    if(!diag) {
        block.a[l][l+1]=on_zero(s,o,z);
        block.a[l+1][l+2]=on_zero(s,on_zero(delta,o,z),nth(left(t),1));
    }
    if(!exact_tree(t)) return 0;
    if(!pair) return pack(&block);
    init(&p,n,0);
    int col=0;
    for(int i=0;i<n;i++) if(i!=r && i!=k) {
        int c=i==j?l:col++;
        p.a[i][c]=o;
        p.a[k][c]=neg(divide(u[i],u[k]));
    }
    for(int i=0;i<n;i++) {
        E *row=p.a[i],v=i==r?z:m[i][r],e=i==k?divide(o,u[k]):z,center=integer(i==r);
        row[l]=diag?divide(row[l],s):on_zero(s,v,row[l]);
        E w=cas_sub_mul(center,delta,e),y=on_zero(delta,e,cas_add_mul(v,delta,center));
        for(int c=0;c<2;c++) {
            E x=i==r?nth(nth(b,1),c):mul(v,nth(left(b),c));
            row[l+c+1]=diag?x:on_zero(s,c?y:w,x);
        }
    }
    E out[]={pack(&p),pack(&block)};
    return exact_tree(out[0])?list(out,2):0;
}

/* Exact coefficient of the variable u (zero means constant) in an
   affine pencil over Q. Reject variable products and every promotion
   beyond the rational coefficient table. */
static E pencil_entry(E e,E u,uint32_t *vars)
{
    tick();
    int k=op(e);
    E a=left(e),b=right(e),r;
    if(k==NUM) return u?integer(0):e;
    if(k==VAR) {
        unsigned i=(unsigned)(letter(e)-'a');
        if(i>=26) return 0;
        *vars|=1u<<i;
        return integer(e==u);
    }
    if(k==NEG) { r=pencil_entry(a,u,vars); return r?neg(r):0; }
    if(k==ADD || k==SUB) {
        a=pencil_entry(a,u,vars);
        b=pencil_entry(b,u,vars);
    } else if(k==MUL && op(a)==NUM) b=pencil_entry(b,u,vars);
    else if((k==MUL || k==DIV) && op(b)==NUM && !isint(b,0))
        a=pencil_entry(a,u,vars);
    else return 0;
    if(!a || !b) return 0;
    r=binary(k,a,b);
    return op(r)==NUM?r:0;
}
static bool pencil_coefficient(const Mat *a,Mat *out,E x,uint32_t *vars)
{
    for(int i=0;i<a->rows;i++) for(int j=0;j<a->rows;j++)
        if(!(out->a[i][j]=pencil_entry(a->a[i][j],x,vars))) return false;
    return true;
}

/* A constant rational similarity can hide entire parameter eigenspaces.
   For A=C+sum x_i P_i, the columns of the P_i (and I-sum P_i) give
   a candidate basis. No projector assumption is needed: certify the
   inverse and the joint diagonal action of each coefficient over Q.
   The constant term may act within an eigenspace, retaining Jordan
   chains even when independent labels later specialize to one value. */
static __attribute__((noinline)) E symbolic_basis(const Mat *a,E *diag,bool pair)
{
    int n=a->rows;
    if((size_t)n*(sizeof(E *)+n*sizeof(E))>scratch_available()/6) return 0;
    uint32_t vars=0;
    Mat b,v=storage(n,n,NULL);
    init(&b,n,0);
    int work=scratch_mark();
    Mat c=storage(n,n,NULL),basis,w;
    if(!pencil_coefficient(a,&c,0,&vars) || !vars) return 0;
    init(&basis,n,0); init(&w,n,1);
    E *col=scratch(n*sizeof *col);
    int used=0;
    for(int h=0;h<=26 && used<n;h++) {
        if(h<26 && !(vars&(1u<<h))) continue;
        if(h==26) copy_into(&c,&w);
        else if(!pencil_coefficient(a,&c,var('a'+h),&vars)) return 0;
        for(int j=0;j<n && used<n;j++) {
            for(int i=0;i<n;i++) {
                col[i]=c.a[i][j];
                if(h<26) {
                    E e=w.a[i][j]=sub(w.a[i][j],col[i]);
                    if(op(e)!=NUM) return 0;
                }
            }
            if(independent(&basis,col,true)) {
                for(int i=0;i<n;i++) v.a[i][used]=c.a[i][j];
                used++;
            }
        }
    }
    if(used!=n) return 0;
    copy_into(&basis,&v);
    invert(&basis);
    for(int i=0;i<n;i++) for(int j=0;j<n;j++)
        if(op(basis.a[i][j])!=NUM || !isint(dot(&basis,i,&v,j),i==j)) return 0;
    bool diagonal=true;
    for(int h=0;h<=26;h++) {
        if(h<26 && !(vars&(1u<<h))) continue;
        E x=h==26?0:var('a'+h);
        if(!pencil_coefficient(a,&c,x,&vars)) return 0;
        product(&w,&c,&v);
        if(!x) for(int i=0;i<n;i++) col[i]=b.a[i][i];
        for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
            E t=dot(&basis,i,&w,j);
            if(op(t)!=NUM) return 0;
            if(isint(t,0)) continue;
            if(i!=j) {
                if(x || col[i]!=col[j]) return 0;
                diagonal=false;
            }
            b.a[i][j]=add(b.a[i][j],x?mul(t,x):t);
        }
    }
    scratch_release(work);
    E j;
    if(diagonal) j=pack(&b);
    else {
        E result=isolated_blocks(&b,diag,pair);
        if(!result || !exact_tree(result)) return 0;
        if(!pair) return result;
        Mat p;
        unpack(&p,left(result));
        w=storage(n,n,NULL);
        product(&w,&v,&p);
        v=w;
        j=left(right(result));
    }
    if(!pair) return j;
    E result[]={pack(&v),j};
    return exact_tree(result[0])?list(result,2):0;
}

/* Decline an unsupported quotient before computing its characteristic
   polynomial, leaving the full original problem for the usual fallback. */
static E structured(Mat *a,E *diag,bool pair)
{
    int n=a->rows;
    bool diagonal=true;
    for(int i=0;i<n && diagonal;i++) for(int c=0;c<n;c++)
        if(i!=c && !scalar_zero(a->a[i][c])) { diagonal=false; break; }
    if(diagonal) {
        E d=pack(a);
        if(!pair) return d;
        Mat id;
        init(&id,n,1);
        E result[]={pack(&id),d};
        return list(result,2);
    }
    E initial=diag?*diag:0;
    E direct=n==2?floating_pair(a,pair,diag!=NULL):0;
    if(!direct) direct=uniform_blocks(a,pair);
    if(!direct) direct=two_groups(a,pair);
    if(!direct) direct=triangular_chain(a,diag!=NULL,pair);
    if(!direct) direct=tridiagonal(a,diag,pair);
    if(!direct && n==3) direct=symbolic_three(a,diag,pair);
    if(!direct && n==2 && (scalar_zero(a->a[0][1]) || scalar_zero(a->a[1][0])))
        direct=symbolic_pair(a,diag,pair);
    if(!direct) {
        CasCheckpoint check_before=cas_checkpoint();
        int before=check_before.pool,saved=check_before.mem;
        direct=affine_chains(a,diag,pair);
        scratch_release(saved);
        if(!direct) { if(diag) *diag=initial; rewind_pool(before); }
    }
    if(!direct && n==2) direct=symbolic_pair(a,diag,pair);
    if(!direct && n>2) {
        int saved=scratch_mark();
        direct=isolated_blocks(a,diag,pair);
        scratch_release(saved);
    }
    if(!direct && n>=3) {
        CasCheckpoint check_before=cas_checkpoint();
        int before=check_before.pool,saved=check_before.mem;
        direct=symbolic_triangle(a,diag,pair);
        scratch_release(saved);
        if(!direct) { if(diag) *diag=initial; rewind_pool(before); }
    }
    if(!direct && n>=3 && has_parameters(a)) {
        CasCheckpoint check_before=cas_checkpoint();
        int before=check_before.pool,saved=check_before.mem;
        direct=symbolic_groups(a,diag,pair);
        scratch_release(saved);
        if(!direct) { if(diag) *diag=initial; rewind_pool(before); }
        if(!direct && n>=4) {
            direct=reflected(a,diag,pair);
            scratch_release(saved);
            if(!direct) { if(diag) *diag=initial; rewind_pool(before); }
        }
        if(!direct) {
            direct=arrowhead(a,diag,pair);
            scratch_release(saved);
            if(!direct) { if(diag) *diag=initial; rewind_pool(before); }
        }
        if(!direct) {
            direct=symbolic_basis(a,diag,pair);
            scratch_release(saved);
            if(!direct) { if(diag) *diag=initial; rewind_pool(before); }
        }
    }
    return direct;
}
#endif

static E canonical(Mat *a,E *diag,bool pair)
{
    int n=a->rows;
#ifdef CAS_GIII
    E direct=structured(a,diag,pair);
    if(direct) return direct;
#endif
    E *roots=scratch(n*sizeof(E));
    bool triangular=false;
    E solved=eigenvalues(a,roots,pair,diag!=NULL,&triangular);
    if(solved) return solved;
    Mat p={0},j;
    init(&j,n,0);
    if(pair) init(&p,n,0);
    for(int k=0;k<n;) {
        E lambda=roots[k];
        int m=1;
        for(int t=k+1;t<n;t++) {
            if(same(roots[t],lambda) ||
               ((op(roots[t])!=NUM || op(lambda)!=NUM) && zero(sub(roots[t],lambda),0))) {
                roots[t]=roots[k+m];
                roots[k+m++]=lambda;
            }
        }
        for(int t=0;t<m;t++) j.a[k+t][k+t]=lambda;
        if(n==2 && m==1 && pair) {
            /* Avoid division by radicals in 2x2 eigenvectors. */
            if(!zero(a->a[0][1],0)) {
                p.a[0][k]=a->a[0][1];
                p.a[1][k]=sub(lambda,a->a[0][0]);
            } else if(!zero(a->a[1][0],0)) {
                p.a[0][k]=sub(lambda,a->a[1][1]);
                p.a[1][k]=a->a[1][0];
            } else p.a[k][k]=integer(1);
        } else if(pair || m>1) {
            int work=scratch_mark();
            bool approximate=op(lambda)!=NUM;
#ifdef CAS_GIII
            if(triangular) approximate=false;
#endif
            bool solved=m==1 && n>=3 && approximate && numerical_column(a,lambda,&p,k);
            scratch_release(work);
            if(!solved) {
                chains(a,lambda,m,k,pair?&p:NULL,&j,diag!=NULL,false);
                scratch_release(work);
            }
        }
        k+=m;
    }
    if(!pair) return pack(&j);
    E result[]={pack(&p),pack(&j)};
    return list(result,2);
}

#ifdef CAS_GIII
/* det(tI-A). The coefficient path uses no divisions by a symbolic
   pivot, so specialization does not change the polynomial. */
static E characteristic(const Mat *m,E t)
{
    int n=m->rows;
    if(op(t)!=VAR) return fail("Need variable name");
    E *c=scratch((n+1)*sizeof *c);
    bool upper=true,lower=true;
    for(int i=0;i<n;i++) for(int j=0;j<i;j++) {
        if(!scalar_zero(m->a[i][j])) upper=false;
        if(!scalar_zero(m->a[j][i])) lower=false;
    }
    if(n==2) {
        c[2]=integer(1);
        c[1]=neg(add(m->a[0][0],m->a[1][1]));
        c[0]=minor2(m->a[0][0],m->a[0][1],m->a[1][0],m->a[1][1]);
    } else if(upper || lower) {
        c[0]=integer(1);
        for(int i=0;i<n;i++) {
            tick();
            E d=m->a[i][i];
            c[i+1]=c[i];
            for(int j=i;j>=0;j--)
                c[j]=sub(j?c[j-1]:integer(0),mul(d,c[j]));
        }
    } else leverrier(m,c,false,0);
    E result=cas_pow_int(t,n);
    for(int i=n-1;i>=0;i--) {
        E v=c[i];
        if(scalar_zero(v)) continue;
        bool minus=op(v)==NEG || (cas_exact_num(v)<0);
        if(minus) v=neg(v);
        if(i) v=mul(v,cas_pow_int(t,i));
        result=minus?sub(result,v):add(result,v);
    }
    return result;
}

static bool rational_entry(E a) { return op(a)==NUM || op(a)==WIDE; }

/* Use the true nullspace for a supplied exact rational eigenvalue.
   This does not require finding any of the other roots. */
static E eigenspace(Mat *a,E value)
{
    int n=a->rows;
    if(!rational_entry(value)) return 0;
    for(int i=0;i<n;i++) for(int j=0;j<n;j++)
        if(!rational_entry(a->a[i][j])) return 0;
    for(int i=0;i<n;i++) a->a[i][i]=sub(a->a[i][i],value);
    int *pivots=scratch(n*sizeof *pivots);
    int rank=kernel(a,pivots,true);
    if(rank==n) return fail("Not an eigenvalue");
    E *v=scratch(n*sizeof *v),result=0;
    for(int j=n-1,k=rank;j>=0;j--) {
        if(k && pivots[k-1]==j) { k--; continue; }
        for(int i=0;i<n;i++) v[i]=integer(i==j);
        for(int i=0;i<rank;i++) v[pivots[i]]=neg(a->a[i][j]);
        result=cons(list(v,n),result);
    }
    return result;
}

/* Produce an indicator for equality, with a symbolic collision
   branch if a later substitution can change the answer. */
static E root_equal(E a,E b)
{
    if(a==b) return integer(1);
    if(rational_entry(a) && rational_entry(b)) return integer(0);
    E d=mq_clean(sub(a,b),NULL);
    if(scalar_zero(d) || param_zero(d,false)) return integer(1);
    if(contains_kind(d,VAR)) return on_zero(d,integer(1),integer(0));
    if(rational_entry(d) || op(d)==REAL || cas_strict_sign(d)) return integer(0);
    return integer(magnitude(d)==0);
}

/* Rounded input may identify an approximate root. Prefer exact
   matches, and never collect the union of two nearby eigenspaces. */
static E closest_root(const E *roots,int n,E target)
{
    if(contains_kind(target,VAR)) return target;
    E closest=target;
    double best=1e-11;
    bool tied=false;
    for(int i=0;i<n;i++) {
        E a=roots[i];
        if(contains_kind(a,VAR)) continue;
        if(isint(root_equal(a,target),1)) return target;
        if(exact_tree(a) && exact_tree(target)) continue;
        double scale=fmax(magnitude(a),magnitude(target));
        if(!isfinite(scale) || !scale) continue;
        double d=magnitude(sub(a,target))/scale;
        if(d<best) { best=d; closest=a; tied=false; }
        else if(d==best && closest!=target && a!=closest) tied=true;
    }
    if(tied) return fail("Ambiguous eigenvalue");
    return closest;
}

/* Each arm of a parameter-dependent list has its own length.
   NO_SOLUTION denotes the empty eigenspace before the first vector. */
static E prepend(E head,E tail)
{
    tick();
    if(op(tail)==PIECE) {
        E t=right(tail);
        return piece(left(tail),prepend(head,left(t)),prepend(head,right(t)));
    }
    return cons(head,op(tail)==NO_SOLUTION?0:tail);
}

/* The supplied eigenvalue needs no spectral decomposition. For eigen()
   the same reduction is complete if A-label*I can be permuted to a
   strictly triangular matrix. Test acyclicity by removing sinks. */
static E symbolic_space(const Mat *a,E target)
{
    int n=a->rows;
    if(n>6 || !has_parameters(a)) return 0;
    E label=target?target:a->a[0][0];
    if(!target) {
        unsigned live=(1u<<n)-1;
        for(int i=1;i<n;i++) if(a->a[i][i]!=label) return 0;
        while(live) {
            unsigned next=live;
            for(int i=0;i<n;i++) if(live&(1u<<i)) {
                int j=0;
                while(j<n && (j==i || !(live&(1u<<j)) || isint(a->a[i][j],0))) j++;
                if(j==n) next&=~(1u<<i);
            }
            if(next==live) return 0;
            live=next;
        }
    }
    CasCheckpoint cp=cas_checkpoint();
    Mat shifted=storage(n,n,NULL);
    copy_into(&shifted,a);
    for(int i=0;i<n;i++) shifted.a[i][i]=sub(shifted.a[i][i],label);
    E basis,roots;
    bool ok=stratified_rows(&shifted,true,label,&basis,&roots);
    scratch_release(cp.mem);
    if(!ok) { rewind_pool(cp.pool); return 0; }
    if(op(basis)==NO_SOLUTION) return fail("Not an eigenvalue");
    return retain_expr(cp.pool,target?basis:list((E[]){roots,basis},2));
}

/* In AP=PJ a column of P is an eigenvector exactly when it
   starts a Jordan chain. Keep one column per chain, in P order.
   Walk the packed rows instead of unpacking two more n*n arrays. */
static E spectrum(Mat *m,bool values,E target)
{
    if(target) {
        if(!matrix_scalar(target)) return fail("Need eigenvalue");
        E basis=eigenspace(m,target);
        if(basis) return basis;
    }
    if(!values) {
        E answer=symbolic_space(m,target);
        if(answer) return answer;
    }
    int n=m->rows;
    E result=canonical(m,NULL,!values);
    E j=values?result:left(right(result));
    E *roots=scratch(n*sizeof *roots),*keep=scratch(n*sizeof *keep);
    E *vectors=values?NULL:scratch(n*sizeof *vectors);
    E link=integer(0);
    for(int i=0;i<n;i++,j=right(j)) {
        tick();
        E row=left(j);
        roots[i]=nth(row,i);
        keep[i]=values?integer(1):on_zero(link,integer(1),integer(0));
        link=i+1<n?nth(row,i+1):integer(0);
    }
    if(target) target=closest_root(roots,n,target);
    if(!values) {
        E *cols=scratch(n*sizeof *cols),*v=scratch(n*sizeof *v);
        E p=left(result);
        for(int i=0;i<n;i++,p=right(p)) cols[i]=left(p);
        for(int i=0;i<n;i++) {
            if(target && !isint(keep[i],0))
                keep[i]=on_zero(root_equal(roots[i],target),integer(0),keep[i]);
            for(int r=0;r<n;r++) { v[r]=left(cols[r]); cols[r]=right(cols[r]); }
            if(!isint(keep[i],0)) vectors[i]=list(v,n);
        }
    } else {
        for(int i=1;i<n;i++) for(int k=0;k<i && !isint(keep[i],0);k++) {
            tick();
            keep[i]=on_zero(root_equal(roots[i],roots[k]),keep[i],integer(0));
        }
    }
    E empty=node(NO_SOLUTION,0,0),out[]={empty,empty};
    for(int i=n-1;i>=0;i--) if(!isint(keep[i],0)) {
        if(!target) out[0]=on_zero(keep[i],out[0],prepend(roots[i],out[0]));
        if(!values) out[1]=on_zero(keep[i],out[1],prepend(vectors[i],out[1]));
    }
    if(target && out[1]==empty) return fail("Not an eigenvalue");
    return values?out[0]:target?out[1]:list(out,2);
}
/* Rebuild only the requested output, interning the same tails as
   ordinary matrix packing. Echelon operations move zero rows last. */
static E diagonal_list(E *d,int n,bool echelon)
{
    E out=0,z=integer(0),row=0;
    if(echelon) for(int i=0;i<n;i++) if(d[i]==z) {
        if(!row) for(int j=0;j<n;j++) row=cons(z,row);
        out=cons(row,out);
    }
    for(int i=n-1;i>=0;i--) {
        E v=d?d[i]:integer(1);
        if(echelon && v==z) continue;
        tick();
        row=0;
        for(int j=n-1;j>=0;j--) row=cons(i==j?v:z,row);
        out=cons(row,out);
    }
    return out;
}

/* Visit existing row lists without copying a sparse square into
   dense workspace. If a zero or pivot needs algebra, defer to the
   general routines, preserving parameter-dependent branches. */
static E list_rows736(E input,bool det,bool inv,bool ref,bool rref,bool pair)
{
    if(op(input)!=LIST || op(left(input))!=LIST) return 0;
    int n=length(input);
    if(n<6 || length(left(input))!=n) return 0;
    E *d=scratch_try(n*sizeof *d);
    if(!d) return 0;
    bool upper=true,lower=true;
    E p=input;
    for(int i=0;i<n;i++,p=right(p)) {
        tick();
        E row=left(p);
        int j=0;
        for(;row;row=right(row),j++) {
            if(op(row)!=LIST || j>=n) return 0;
            E v=left(row);
            if(i==j) {
                if(!matrix_scalar(v) || wave_entry_zero(v) || param_zero(v,false)) return 0;
                if((inv || ref || rref) && op(v)!=NUM) return 0;
                d[i]=v;
            } else if(!isint(v,0)) {
                if(!det || !matrix_scalar(v)) return 0;
                if(j<i) upper=false; else lower=false;
                if(!upper && !lower) return 0;
            }
        }
        if(j!=n) return 0;
    }
    if(det) return cas_diagonal_det736(d,n);
    if(!inv && !ref && !rref) {
        if(!pair) return input;
        E items[]={diagonal_list(NULL,n,false),input};
        return list(items,2);
    }
    bool changed=false;
    for(int i=0;i<n;i++) {
        E old=d[i];
        if(isint(old,0)) {
            if(inv) return fail("Singular matrix");
            changed=true;
        } else if(inv) d[i]=divide(integer(1),old);
        else if(rref) d[i]=integer(1);
        if(d[i]!=old) changed=true;
    }
    return changed?diagonal_list(d,n,!inv):input;
}

#endif

E matrix(const char *name,E *a,int n)
{
    bool diag=!strcmp(name,"diag"), jordan=!strcmp(name,"jordan");
    bool ref=!strcmp(name,"ref"), rref=!strcmp(name,"rref");
    bool det=!strcmp(name,"det"), inv=!strcmp(name,"inv");
#ifdef CAS_GIII
    bool combined=!strcmp(name,"eigen"),values=!strcmp(name,"eigvals");
    bool vectors=!strcmp(name,"eigvecs"),poly=!strcmp(name,"charpoly");
    if(combined || values || vectors || poly) {
        if(n!=(vectors || poly?2:1)) return fail("Matrix arguments");
        int mem=scratch_mark();
        Mat m;
        unpack(&m,a[0]);
        square(&m);
        E out=poly?characteristic(&m,a[1]):spectrum(&m,values,vectors?a[1]:0);
        scratch_release(mem);
        return out;
    }
#endif
    if(!(diag || jordan || ref || rref || det || inv)) return 0;
    if(n!=1 && !(jordan && n==2 && isint(a[1],1))) return fail("Matrix arguments");
    int saved=scratch_mark();
#ifdef CAS_GIII
    E simple=list_rows736(a[0],det,inv,ref,rref,diag || n==2);
    scratch_release(saved);
    if(simple) return simple;
#endif
    Mat m;
    unpack(&m,a[0]);
    E result;
    if(ref || rref) {
#ifdef CAS_GIII
        if(!conditional_rows(&m,rref) && !stratified_rows(&m,rref,0,NULL,NULL) &&
           !field_rows(&m,rref,false,NULL))
#endif
            reduce(&m,rref,NULL,NULL,NULL,0);
        result=pack(&m);
    } else {
        square(&m);
        if(det) result=determinant(&m);
        else if(diag || jordan) {
            E bad=integer(0);
            result=canonical(&m,diag?&bad:NULL,diag || n==2);
#ifdef CAS_GIII
            if(diag && !isint(bad,0)) result=on_zero(bad,result,node(NO_DIAG,0,0));
#endif
        }
        else { invert(&m); result=pack(&m); }
    }
    scratch_release(saved);
    return result;
}
