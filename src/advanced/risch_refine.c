/* Optional high precision check of a residual after exact elimination.
   A Q44 enclosure or monotonicity usually suffices. Use this slower
   calculation only for an otherwise undecidable nonempty row. */
#include "phase_bound.h"

typedef uint32_t U;
typedef uint64_t D;
enum { N=9 }; /* 32 integer and 256 fractional bits, two's complement */
typedef struct { U a[N]; } Fixed;
typedef struct { Fixed re,im; } Pair;

static void increase(Fixed *x,const Fixed *y) {
    D t=0;
    for(int i=0;i<N;i++) {
        t+=(D)x->a[i]+y->a[i];
        x->a[i]=t; t>>=32;
    }
}
static bool negative(const Fixed *x) { return x->a[N-1]>>31; }
static void change(Fixed *x) {
    D t=1;
    for(int i=0;i<N;i++) {
        t+=~x->a[i];
        x->a[i]=t; t>>=32;
    }
}
static void quotient(Fixed *x,U b) {
    bool neg=negative(x);
    if(neg) change(x);
    D t=0;
    for(int i=N-1;i>=0;i--) {
        t=(t<<32)+x->a[i];
        x->a[i]=t/b; t%=b;
    }
    if(neg) change(x);
}
static void product(Fixed *out,const Fixed *u,const Fixed *v) {
    Fixed a=*u,b=*v;
    bool m=negative(&a),n=negative(&b);
    if(m) change(&a);
    if(n) change(&b);
    U c[2*N]={0};
    for(int i=0;i<N;i++) if(a.a[i]) {
        D t=0;
        for(int j=0;j<N;j++) {
            t+=(D)a.a[i]*b.a[j]+c[i+j];
            c[i+j]=t; t>>=32;
        }
        c[i+N]=t;
    }
    memcpy(out->a,c+N-1,sizeof out->a);
    if(m!=n) change(out);
}
/* One multiply or integer division rounds toward zero, error < u=2^-256.
   For 1<=a/b<=2, evaluate 2 atanh((a-b)/(a+b)).
   The tail after t^167 is < 2/(169*3^169*(1-1/9)) < u.
   For |t|<=1/3, each Horner step has magnitude <2 and contracts
   previous errors by at least a factor 8. The total error is <32u. */
static void logarithm(Fixed *x,U a,U b) {
    Fixed v={{[N-1]=a-b}},p;
    quotient(&v,a+b);
    product(&p,&v,&v);
    memset(x,0,sizeof *x);
    for(int j=167;j>0;j-=2) {
        Fixed t={{[N-1]=2}};
        quotient(&t,j);
        product(x,x,&p);
        increase(x,&t);
    }
    product(x,x,&v);
}
static void log_ratio(Fixed *x,E e,U k) {
    U a=num(e),b=den(e);
    bool neg=a<b;
    if(neg) { U t=a; a=b; b=t; }
    int j=0;
    while(a>2*b) { b*=2; j++; }
    logarithm(x,a,b);
    if(j) {
        Fixed two;
        logarithm(&two,2,1);
        while(j--) increase(x,&two);
    }
    quotient(x,k);
    if(neg) change(x);
}
/* Signed rational divided by 2^32, hence magnitude at most 1/2. */
static void scaled(Fixed *x,E e) {
    int n=num(e);
    memset(x,0,sizeof *x);
    x->a[N-2]=n<0?0-(U)n:(U)n;
    quotient(x,den(e));
    if(n<0) change(x);
}
static void cmultiply(Pair *z,const Pair *a,const Pair *b) {
    Fixed re,im,t;
    product(&re,&a->re,&b->re);
    product(&t,&a->im,&b->im);
    change(&t); increase(&re,&t);
    product(&im,&a->im,&b->re);
    product(&t,&a->re,&b->im);
    increase(&im,&t);
    z->re=re; z->im=im;
}
/* For signed 32-bit rational data and a positive rational ratio,
   w=(gain+i*(angle+log(ratio)/k))/2^34 has modulus <1/4. Scaling
   the log (error <2048u before scaling) leaves total input error <5u.
   The degree 44 Taylor tail is <u. Each Horner step adds <16u
   (intermediate magnitude <2, four products and two divisions).
   Thus error before squaring is <32u. Since Re(w)<=0, after each
   square the complex error e is <=(2+e)*e+3u. After 34 squarings
   e < 2^41 u, all products stay bounded by 4. No argument reduction
   or floating point is required, even for angles near 2^31. */
static void amplitude(Pair *z,const PhaseShift *p) {
    Pair w;
    scaled(&w.re,p->gain);
    scaled(&w.im,p->angle);
    if(num(p->ratio)!=den(p->ratio)) {
        Fixed v;
        log_ratio(&v,p->ratio,p->scale);
        for(int j=0;j<N-1;j++) v.a[j]=v.a[j+1];
        v.a[N-1]=negative(&v)?UINT32_MAX:0;
        increase(&w.im,&v);
    }
    quotient(&w.re,4); quotient(&w.im,4);
    memset(z,0,sizeof *z);
    z->re.a[N-1]=1;
    for(int j=44;j>0;j--) {
        cmultiply(z,z,&w);
        quotient(&z->re,j); quotient(&z->im,j);
        z->re.a[N-1]++;
    }
    for(int j=0;j<34;j++) cmultiply(z,z,z);
}
/* Caller has verified numeric shifts, gain<=0, ratio>0 and scale>0.
   At most 128 terms, each coefficient divided by 2^32. The error
   in the normalized sum is below 2^49 u. Test against 2^64 u
   and decline to infer any equality for smaller values. */
bool phase_refine(const E *row,int n,const PhaseShift *p) {
    if(n>64) return false;
    Fixed sum={{0}};
    for(int k=0;k<n;k++) {
        Pair z;
        bool ready=false;
        for(int j=0;j<2;j++) {
            E c=row[2*k+j];
            if(!c || !num(c)) continue;
            if(!ready) { tick(); amplitude(&z,p+k); ready=true; }
            Fixed t;
            scaled(&t,c);
            product(&t,&t,j?&z.im:&z.re);
            increase(&sum,&t);
        }
    }
    if(negative(&sum)) change(&sum);
    for(int i=2;i<N;i++) if(sum.a[i]) return true;
    return false;
}

