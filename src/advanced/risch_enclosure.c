/* Rigorous nonzero tests for constant translates of a common Risch
   coefficient equation. No libm values, rounded equality tests or
   transcendence assumptions on unrelated logarithms. */
#include "phase_bound.h"
#include "integrate.h"

enum { HALF_BITS=22 };
#define HALF (INT64_C(1)<<HALF_BITS)
#define UNIT (HALF*HALF)
typedef int64_t I;
typedef struct { I lo,hi; } Band;

static I floor_div(I a,I n) { return a/n-(a%n<0); }
static Band scale_down(Band a,int n) {
    return (Band){floor_div(a.lo,n),-floor_div(-a.hi,n)};
}
static Band plus(Band a,Band b) { return (Band){a.lo+b.lo,a.hi+b.hi}; }
static Band opposite(Band a) { return (Band){-a.hi,-a.lo}; }
static Band times_int(Band a,int k) { return (Band){k*a.lo,k*a.hi}; }
static Band unit(void) { return (Band){UNIT,UNIT}; }
static Band widen(Band a) { return (Band){a.lo-1,a.hi+1}; }

/* Inputs up to 33 bits (after reducing a rational log argument).
   Bring down 22 bits at a time. For num/den the integral part is
   bounded by the caller, and all remainders fit in 55 bits. */
static Band scaled(I a,I b,int bits) {
    bool minus=a<0;
    if(minus) a=-a;
    I t=a/b,r=a%b;
    while(bits>0) {
        int k=bits>HALF_BITS?HALF_BITS:bits;
        r<<=k;
        t=(t<<k)+r/b;
        r%=b; bits-=k;
    }
    Band v={t,t+(r!=0)};
    return minus?opposite(v):v;
}
static Band fraction(I a,I b) { return scaled(a,b,44); }
/* Enclose a*b/2^44 in integer units. For |a|,|b|<=4*UNIT
   the largest temporary is under 2^50. Use the two halves of
   each magnitude. Discarding the bottom half of the low product
   before the last shift doesn't affect the lower integer bound. */
static I product(I a,I b) {
    bool minus=(a<0)!=(b<0);
    if(a<0) a=-a;
    if(b<0) b=-b;
    I x=a>>HALF_BITS,y=b>>HALF_BITS;
    a&=HALF-1; b&=HALF-1;
    I r=x*y+((x*b+y*a+((a*b)>>HALF_BITS))>>HALF_BITS);
    return minus?-r:r;
}
static Band times(Band a,Band b) {
    I t[]={product(a.lo,b.lo),product(a.lo,b.hi),
           product(a.hi,b.lo),product(a.hi,b.hi)};
    I l=t[0],h=t[0];
    for(int j=1;j<4;j++) {
        if(l>t[j]) l=t[j];
        if(h<t[j]) h=t[j];
    }
    return (Band){l-1,h+1};
}
static Band clamp(Band a) {
    if(a.lo< -UNIT) a.lo=-UNIT;
    if(a.hi>UNIT) a.hi=UNIT;
    return a;
}
/* 1<=a/b<=2. With t=(a-b)/(a+b)<=1/3 the tail of
   2*(t+t^3/3+...+t^27/27) is at most 2/(29*3^29*(1-1/9))
   < 2^-44. All arithmetic including input conversion is outward. */
static Band small_log(I a,I b) {
    if(a==b) return (Band){0,0};
    Band t=fraction(a-b,a+b),w=times(t,t),v=t;
    Band r=t;
    for(int j=3;j<=27;j+=2) {
        v=times(v,w);
        r=plus(r,scale_down(v,j));
    }
    return widen(times_int(r,2));
}
static Band log_ratio(E q) {
    I a=num(q),b=den(q);
    bool minus=a<b;
    if(minus) { I t=a; a=b; b=t; }
    int e=0;
    while(a>2*b) { b+=b; e++; }
    Band r=small_log(a,b);
    if(e) r=plus(r,times_int(small_log(2,1),e));
    return minus?opposite(r):r;
}
/* The reference gain is maximal. For -1/2<=x<=0 the exponential
   Taylor remainder beyond degree 15 is <=(1/2)^16/16! < 2^-44.
   For x<=-32 use e^-32 < 2^-44. */
static Band gain(E e) {
    I n=num(e),d=den(e);
    if(!n) return unit();
    if(n<=-32*d) return (Band){0,1};
    int k=0;
    while(-2*n>d) { d+=d; k++; }
    Band x=fraction(n,d),r=unit();
    for(int i=15;i>0;i--) r=plus(unit(),scale_down(times(r,x),i));
    r=clamp(widen(r));
    for(;k;k--) r=clamp(times(r,r));
    return r;
}
/* Reduce integral turns one bit at a time so a 31-bit multiplier
   never needs a 75-bit product. The enclosing integers for 2*pi
   are verified independently by the alternating Machin series.
   Subtract the same turn on both sides even at an uncertain cut. */
static Band turn(Band a) {
    const I k=INT64_C(110534964875444);
    return a.lo>=k?plus(a,(Band){-k-1,-k}):a;
}
static Band reduced(I n,I d) {
    bool minus=n<0;
    if(minus) n=-n;
    I m=n/d;
    Band a={0,0};
    for(int k=31;k>=0;k--) {
        a=times_int(a,2);
        if((m>>k)&1) a=plus(a,unit());
        /* 2*a plus the next bit can exceed two whole turns. */
        a=turn(turn(a));
    }
    a=turn(plus(a,fraction(n%d,d)));
    return minus?opposite(a):a;
}
/* On [-1/2,1/2]
   the next terms in sin and cos after degrees 17,16 are less than
   one unit. Clamp the doubled angle using the exact range [-1,1]. */
static bool factor(const PhaseShift *p,Band *out) {
    if(op(p->gain)!=NUM || num(p->gain)>0 || op(p->angle)!=NUM ||
       cas_exact_num(p->ratio)<=0 || p->scale<=0) return false;
    I n=num(p->angle),d=den(p->angle);
    Band x=plus(reduced(n,d),scale_down(log_ratio(p->ratio),p->scale));
    int k=0;
    while(x.lo< -UNIT/2 || x.hi>UNIT/2) { x=scale_down(x,2); k++; }
    Band w=opposite(times(x,x)),c=unit(),s=unit();
    for(int j=16;j>0;j-=2) {
        c=plus(unit(),scale_down(times(w,c),j*(j-1)));
        s=plus(unit(),scale_down(times(w,s),j*(j+1)));
    }
    c=clamp(widen(c));
    s=clamp(widen(times(s,x)));
    while(k--) {
        Band t=plus(times(c,c),opposite(times(s,s)));
        s=clamp(times_int(times(s,c),2));
        c=clamp(t);
    }
    Band g=gain(p->gain);
    out[0]=times(g,c);
    out[1]=times(g,s);
    return true;
}

static bool nonzero(const E *row,int n,const Band *v) {
    /* Normalize a row by a common power of two. In particular
       large integers and near-zero rationals cannot overflow. */
    int shift=0;
    for(int j=0;j<n;j++) if(row[j]) {
        I t=num(row[j]);
        if(t<0) t=-t;
        while(t>((I)den(row[j])<<shift)) shift++;
    }
    Band r={0,0};
    for(int j=0;j<n;j++) if(row[j] && num(row[j])) {
        Band q=scaled(num(row[j]),den(row[j]),44-shift);
        r=plus(r,times(q,v[j]));
    }
    return r.lo>0 || r.hi<0;
}
/* Compare nonnegative fractions without a 128-bit cross product.
   Equal integer parts can be dropped before taking reciprocals.
   A reciprocal reverses the answer. */
static int ratio_order(uint64_t a,uint64_t b,uint64_t c,uint64_t d) {
    int sign=1;
    for(;;) {
        uint64_t u=a/b,v=c/d;
        if(u!=v) return u>v?sign:-sign;
        uint64_t r=a%b,s=c%d;
        if(!r || !s) return r?sign:s?-sign:0;
        a=b; b=r; c=d; d=s; sign=-sign;
    }
}
/* A shift represents a + log(r)/k. Compare two of these, or compare
   one with the negative of the other. Clearing k gives n/d+log(p/q).
   For p>q, convexity of 1/x gives a strict midpoint lower bound,
        2(p-q)/(p+q) < log(p/q) < (p-q)/q.
   Each angle is in [-1/2,1/2], all denominators fit in 31 bits and
   log arguments are positive NUMs. Thus |n|<=d and p+q<2^63. */
enum { UNCERTAIN=2 };
static int angle_order(const PhaseShift *a,const PhaseShift *b,bool sum) {
    int k=a->scale;
    if(isint(a->ratio,1)) k=b->scale;
    else if(k!=b->scale && !isint(b->ratio,1)) return UNCERTAIN;
    I n=(I)num(a->angle)*den(b->angle);
    I t=(I)num(b->angle)*den(a->angle);
    n+=sum?t:-t;
    I p=(I)num(a->ratio)*(sum?num(b->ratio):den(b->ratio));
    I q=(I)den(a->ratio)*(sum?den(b->ratio):num(b->ratio));
    if(p==q) return (n>0)-(n<0);
    int sign=1;
    if(p<q) { t=p; p=q; q=t; n=-n; sign=-1; }
    if(n>=0) return sign;
    uint64_t u=-n,d=(I)den(a->angle)*den(b->angle);
    if(u>UINT64_MAX/(unsigned)k) return UNCERTAIN;
    u*=k;
    if(ratio_order(u,d,2*(p-q),p+q)<=0) return sign;
    if(ratio_order(u,d,p-q,q)>=0) return -sign;
    return UNCERTAIN;
}
/* On (-3/2,3/2) sine is increasing and cosine decreases with
   absolute angle. The sign of |a|^2-|b|^2 is the product of the
   signs of a-b and a+b. An overlap is never treated as equality. */
static int trig_order(const PhaseShift *a,const PhaseShift *b,bool sine) {
    int h=angle_order(a,b,false);
    if(!sine && h) {
        int j=angle_order(a,b,true);
        if(!j) h=0;
        else if(h==UNCERTAIN || j==UNCERTAIN) h=UNCERTAIN;
        else h=-h*j;
    }
    return h;
}

typedef struct { const PhaseShift *phase; E weight; } Entry;

static bool ordered(const E *row,int n,const PhaseShift *shift) {
    int parity=-1,count=0;
    Entry *a=scratch_try((n+1)*sizeof *a);
    if(!a) return false;
    E total=integer(0);
    for(int j=0;j<2*n;j++) if(row[j] && num(row[j])) {
        const PhaseShift *t=shift+j/2;
        if(parity<0) parity=j%2;
        /* |a|<=1/2 and |log(r)|<=log(2)<1, with one common gain. */
        if(j%2!=parity || (count && t->gain!=a[0].phase->gain) ||
           2*(I)num(t->angle)>den(t->angle) || 2*(I)num(t->angle)<-den(t->angle) ||
           2*(I)num(t->ratio)<den(t->ratio) || num(t->ratio)>2*(I)den(t->ratio))
            return false;
        total=add(total,row[j]);
        if(op(total)!=NUM) return false;
        a[count++]=(Entry){t,row[j]};
    }
    if(!count) return false;
    /* Insert a zero sine so its weights sum to zero. Cosines are
       positive throughout the permitted interval. */
    PhaseShift zero={integer(0),integer(0),integer(1),1};
    if(parity && num(total)) {
        E c=neg(total);
        if(op(c)!=NUM) return false;
        a[count++]=(Entry){&zero,c};
    }
    for(int i=1;i<count;i++) {
        tick();
        Entry t=a[i];
        int j=i;
        while(j) {
            int h=trig_order(t.phase,a[j-1].phase,parity);
            if(h==UNCERTAIN) return false;
            if(h>=0) break;
            a[j]=a[j-1];
            j--;
        }
        a[j]=t;
    }
    /* Summation by parts: sum c_i F_i = S_0 F_0 +
       sum_{i>0} S_i (F_i-F_{i-1}), S_i=sum_{h>=i} c_h.
       A sign is certified only if at least one term is strictly
       nonzero and none of the others opposes it. */
    E s=integer(0);
    int sign=0;
    for(int i=count-1;i>=0;i--) {
        s=add(s,a[i].weight);
        if(op(s)!=NUM) return false;
        if(!num(s)) continue;
        if(i) {
            int h=trig_order(a[i].phase,a[i-1].phase,parity);
            if(h==0) continue;
            if(h!=1) return false;
        } else if(parity) return false;
        int d=num(s)>0?1:-1;
        if(sign && sign!=d) return false;
        sign=d;
    }
    return sign!=0;
}

/* Reduce all right hand sides together using exact row operations.
   A vanishing left side with a constant outside the interval of zero
   proves inconsistency over C, regardless of any undiscovered relation
   among the constants. Failure to prove it never implies equality. */
bool phase_obstruction(E *a,int rows,int cols,int count,const PhaseShift *shift) {
    int tail=2*count,stride=cols+tail,r=0;
    for(int i=0;i<rows*stride;i++) if(a[i] && op(a[i])!=NUM) return false;
    for(int j=0;j<cols && r<rows;j++) {
        tick();
        int p=r;
        while(p<rows && (!a[p*stride+j] || !num(a[p*stride+j]))) p++;
        if(p==rows) continue;
        E *u=a+r*stride,*v=a+p*stride;
        if(p!=r) for(int k=j;k<stride;k++) { E t=v[k]; v[k]=u[k]; u[k]=t; }
        for(int i=r+1;i<rows;i++) {
            E *w=a+i*stride;
            if(!w[j] || !num(w[j])) continue;
            E b=divide(w[j],u[j]);
            if(op(b)!=NUM) return false;
            w[j]=0;
            for(int k=j+1;k<stride;k++) if(u[k] && num(u[k])) {
                E t=mul(b,u[k]);
                if(op(t)!=NUM) return false;
                w[k]=w[k]?sub(w[k],t):neg(t);
                if(op(w[k])!=NUM) return false;
            }
        }
        r++;
    }
    if(r==rows) return false;
    Band *v=scratch_try(tail*sizeof *v);
    if(!v) return false;
    for(int j=0;j<count;j++) if(!factor(shift+j,v+2*j)) return false;
    for(int i=r;i<rows;i++) if(nonzero(a+i*stride+cols,tail,v)) return true;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    for(;r<rows;r++) {
        bool proved=ordered(a+r*stride+cols,count,shift);
        cas_rewind(mem,saved);
        if(proved || phase_refine(a+r*stride+cols,count,shift)) return true;
    }
    return false;
}
/* A common real translation rescales every column by the same
   positive number. If subtracting the largest rational would need
   an oversized denominator, subtract its ceiling instead. The
   resulting gains are still nonpositive and within one of optimal. */
bool phase_normalize(PhaseShift *s,int n) {
    if(!n) return false;
    E top=s[0].gain;
    for(int i=0;i<n;i++) {
        E a=s[i].gain;
        if(op(a)!=NUM) return false;
        if((int64_t)num(a)*den(top)>(int64_t)num(top)*den(a)) top=a;
    }
    if(den(top)>1) {
        int save=mark();
        for(int i=0;i<n;i++) {
            E a=sub(s[i].gain,top);
            bool exact=op(a)==NUM;
            rewind_pool(save);
            if(!exact) {
                int p=num(top),q=den(top);
                top=integer(p/q+(p%q>0));
                break;
            }
        }
    }
    if(!isint(top,0)) for(int i=0;i<n;i++) {
        s[i].gain=sub(s[i].gain,top);
        if(op(s[i].gain)!=NUM) return false;
    }
    return true;
}

