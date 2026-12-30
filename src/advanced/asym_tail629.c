/* Real large-argument expansions. After the limiting constant and
   the leading tail amplitude, keep inverse powers through u^(-order),
   where u is the original function argument. Phases and exponentials
   stay exact; in particular erfc-like differences retain their tail. */
#include "qfield.h"
#define Z integer(0)
#define O integer(1)
static E sq(E u) { return cas_pow_int(u,2); }
static bool zero(E v) { return isint(v,0); }
typedef struct { E x; int side,order; } Ray;
typedef struct { E fixed,amp,exponent; } Tail;

/* Certify the sign at infinity. A zero return includes bounded
   arguments and directions for which no real branch is known. */
static int direction(E u,Ray r) {
    tick();
    if(u==r.x) return r.side;
    int k=op(u);
    E a=left(u),b=right(u);
    if(k==NEG) return -direction(a,r);
    if(k==ABS) return direction(a,r)!=0;
    if(k==SQRT || k==LOG || k==EXP) return direction(a,r)>0;
    if(k==POW && cas_exact_num(b)>0) {
        int s=direction(a,r);
        if(s>=0 || !(den(b)&1)) return s>0;
        return num(b)&1?-1:1;
    }
    if(k<ADD || k>DIV) return 0;
    if(!depends(b,r.x) && cas_strict_sign(b)) {
        int d=direction(a,r);
        return k==MUL || k==DIV?d*cas_strict_sign(b):d;
    }
    if(!depends(a,r.x) && k!=DIV && cas_strict_sign(a)) {
        int d=direction(b,r);
        return k==MUL?d*cas_strict_sign(a):k==ADD?d:-d;
    }
    QFrac q;
    if(!qf_read(u,r.x,&q) || q.p.d<=q.q.d) return 0;
    int s=cas_strict_sign(q.p.c[q.p.d])*cas_strict_sign(q.q.c[q.q.d]);
    return (q.p.d-q.q.d)&1?r.side*s:s;
}

/* The derivative of the original function determines each ratio
   c_j/c_(j-1) by cancellation of successive inverse powers. */
enum { GAUSS,IMGAUSS,EI,SINE_A,SINE_B,FRES_A,FRES_B };
static int ratio(int mode,int j) {
    switch(mode) {
    case GAUSS:return 1-2*j;
    case IMGAUSS:return 2*j-1;
    case EI:return j;
    case SINE_A:return -2*j*(2*j-1);
    case SINE_B:return -2*j*(2*j+1);
    case FRES_A:return -(4*j-3)*(4*j-1);
    default:return -(4*j-1)*(4*j+1);
    }
}
/* Split a long Horner form into balanced blocks when the coefficient
   product outgrows a signed integer. No factorial becomes a double. */
static E block(int mode,E v,int lo,int hi) {
    tick();
    if(hi-lo<=9) {
        E y=O;
        for(int i=hi;i>lo;i--) {
            int c=ratio(mode,i);
            E term=divide(cas_scale(c<0?-c:c,y),v);
            y=c<0?sub(O,term):add(O,term);
        }
        return y;
    }
    int mid=(lo+hi)/2;
    E a=block(mode,v,lo,mid),b=block(mode,v,mid+1,hi);
    int64_t m=1;
    int start=lo;
    for(int i=lo+1;i<=mid+1;i++) {
        int64_t next;
        int c=ratio(mode,i);
        if(__builtin_mul_overflow(m,(int64_t)c,&next)) {
            b=mul(divide(integer64(m),cas_pow_int(v,i-1-start)),b);
            start=i-1; m=c;
        } else m=next;
    }
    E w=divide(integer64(m<0?-m:m),cas_pow_int(v,mid+1-start));
    return m<0?cas_sub_mul(a,w,b):cas_add_mul(a,w,b);
}
static E series(int mode,E v,int n) {
    if(n<=0) return O;
    if(n>20) return block(mode,v,0,n);
    int64_t c=1;
    E y=O;
    for(int j=1;j<=n;j++) {
        if(__builtin_mul_overflow(c,(int64_t)ratio(mode,j),&c))
            return block(mode,v,0,n);
        E term=divide(integer64(c<0?-c:c),cas_pow_int(v,j));
        y=c<0?sub(y,term):add(y,term);
    }
    return y;
}
static void oscillatory(Tail *t,int k,E u,int side,int order) {
    bool fresnel=k==FRESNEL_C || k==FRESNEL_S;
    int stride=fresnel?2:1;
    E pi=cas_pi(),v=fresnel?mul(pi,sq(u)):u;
    E phase=fresnel?mul(rat(1,2),v):v;
    E sn=unary(SIN,phase),cs=unary(COS,phase);
    E a=series(fresnel?FRES_A:SINE_A,sq(v),order/(2*stride));
    E b=order<stride?Z:divide(series(fresnel?FRES_B:SINE_B,sq(v),
                                   (order-stride)/(2*stride)),v);
    bool sine=k==SINT || k==FRESNEL_S;
    E c=sine?neg(add(mul(cs,a),mul(sn,b))):sub(mul(sn,a),mul(cs,b));
    t->fixed=fresnel?rat(side,2):sine?mul(rat(side,2),pi):Z;
    t->amp=divide(c,fresnel?mul(pi,u):u);
}

extern E cas_even_bern629(int);
static E log_correction(E u,int order) {
    E y=Z;
    for(int j=1;j<=order;j+=2) {
        E b=cas_even_bern629(j+1),c;
        if(b) {
            E z=rat(num(b)<0?-num(b):num(b),den(b)*j*(j+1));
            c=divide(integer(num(z)),mul(integer(den(z)),cas_pow_int(u,j)));
        } else {
            /* Beyond the compact Bernoulli table, Euler's identity
               gives |B_(j+1)|/(j(j+1)) =
                  2 (j-1)! zeta(j+1) / (2 pi)^(j+1).
               Keep the factorial symbolic, including on a 32-bit SH. */
            E factor=node(FACT,integer(j-1),0),zeta=unary(ZETA_FN,integer(j+1));
            E d=cas_pow_int(cas_scale(2,cas_pi()),j+1);
            c=divide(mul(factor,cas_scale(2,zeta)),mul(d,cas_pow_int(u,j)));
        }
        y=(j&2)?sub(y,c):add(y,c);
    }
    return y;
}
/* n c_n = sum_{odd j<=n} B_(j+1) c_(n-j)/(j+1), c_0=1.
   Above n=9 the reduced denominators exceed int64. Instead retain
   the exact exponential of the truncated log correction. */
static E correction(E u,int order) {
    static const struct { int64_t p,q; } c[]={
        {1,12},{1,288},{-139,51840},{-571,2488320},{163879,209018880},
        {5246819,75246796800LL},{-534703531,902961561600LL},
        {-4483131259LL,86684309913600LL},{432261921612371LL,514904800886784000LL}
    };
    if(order>9) return unary(EXP,log_correction(u,order));
    E y=O;
    for(int j=1;j<=order;j++) {
        int64_t p=c[j-1].p,q=c[j-1].q;
        E term=divide(integer64(p<0?-p:p),mul(integer64(q),cas_pow_int(u,j)));
        y=p<0?sub(y,term):add(y,term);
    }
    return y;
}
static bool special(Tail *t,E f,Ray r) {
    bool log=op(f)==LOG;
    if(log) f=left(f);
    int k=op(f);
    bool stirling=k==GAMMA_FN || k==FACT;
    if(!stirling && (log || k<ERF_FN || k>FRESNEL_S)) return false;
    E u=left(f);
    int side=direction(u,r),n=r.order;
    if(!side) return false;
    t->fixed=t->exponent=Z;
    if(stirling) {
        if(side<0) return false;
        if(k==GAMMA_FN && op(u)==ADD && isint(right(u),1)) {
            u=left(u); k=FACT;
        }
        E two_pi=cas_scale(2,cas_pi()),p=add(u,rat(k==FACT?1:-1,2));
        if(log) {
            t->fixed=add(sub(mul(p,unary(LOG,u)),u),mul(rat(1,2),unary(LOG,two_pi)));
            t->amp=log_correction(u,n);
        } else {
            t->amp=mul(mul(unary(SQRT,two_pi),power(u,p)),correction(u,n));
            t->exponent=neg(u);
        }
    } else if(k==ERF_FN || k==ERFI_FN) {
        bool erf=k==ERF_FN;
        E h=sq(u);
        t->fixed=erf?integer(side):Z;
        t->exponent=erf?neg(h):h;
        E y=series(erf?GAUSS:IMGAUSS,cas_scale(2,h),n/2);
        t->amp=divide(erf?neg(y):y,mul(u,unary(SQRT,cas_pi())));
    } else if(k==EINT) {
        t->amp=divide(series(EI,u,n),u);
        t->exponent=u;
    } else oscillatory(t,k,u,side,n);
    return true;
}
static bool ordinary(E u,Ray r) {
    if(!depends(u,r.x)) return zero(u) || cas_strict_sign(u)!=0;
    if(op(u)==EXP || op(u)==NEG) return ordinary(left(u),r);
    if(op(u)==POW && direction(left(u),r)>0 && ordinary(right(u),r)) return true;
    if(op(u)==SQRT || op(u)==LOG) return direction(left(u),r)>0;
    if(op(u)==MUL || op(u)==DIV) return ordinary(left(u),r) && ordinary(right(u),r);
    QFrac q;
    return qf_read(u,r.x,&q);
}
static E strip(E f,E b) {
    if(f==b) return O;
    if(op(f)!=MUL) return 0;
    E a=strip(left(f),b);
    if(a) return mul(a,right(f));
    a=strip(right(f),b);
    return a?mul(left(f),a):0;
}
static E scale_amp(E a,E b,bool divisor) {
    if(op(a)==NEG) return neg(scale_amp(left(a),b,divisor));
    if(divisor) {
        E c=strip(a,b);
        return c?c:divide(a,b);
    }
    if(op(a)==DIV) {
        E c=strip(right(a),b);
        if(c) return divide(left(a),c);
    }
    return mul(a,b);
}
static void scale(Tail *t,E b,bool divisor) {
    if(op(b)==MUL || op(b)==DIV) {
        scale(t,left(b),divisor);
        scale(t,right(b),divisor!=(op(b)==DIV));
        return;
    }
    t->fixed=divisor?divide(t->fixed,b):mul(t->fixed,b);
    if(op(b)==EXP)
        t->exponent=divisor?sub(t->exponent,left(b)):add(t->exponent,left(b));
    else t->amp=scale_amp(t->amp,b,divisor);
}
/* Only one asymptotic remainder per expression. In particular do
   not silently lose the leading term of two cancelling remainders. */
static E combine(int k,E a,E b) {
    E v=binary(k,a,b);
    E turns=cas_pi_turns(v);
    return turns && op(turns)==NUM?mul(turns,cas_pi()):v;
}
static bool read_tail(Tail *t,E f,Ray r) {
    tick();
    int k=op(f);
    if(k==NEG) {
        if(!read_tail(t,left(f),r)) return false;
        t->fixed=neg(t->fixed); t->amp=neg(t->amp);
        return true;
    }
    if(k<ADD || k>DIV) return special(t,f,r);
    E a=left(f),b=right(f);
    if(read_tail(t,a,r) && ordinary(b,r)) {
        if(k==ADD || k==SUB) t->fixed=combine(k,t->fixed,b);
        else scale(t,b,k==DIV);
        return true;
    }
    if(k==DIV || !read_tail(t,b,r) || !ordinary(a,r)) return false;
    if(k==MUL) scale(t,a,false);
    else {
        t->fixed=combine(k,a,t->fixed);
        if(k==SUB) t->amp=neg(t->amp);
    }
    return true;
}
static E finish(E a,E b) {
    if(zero(a)) return b;
    if(op(b)==NEG) {
        E c=left(b);
        if(op(c)==DIV && op(a)==DIV && right(c)==right(a))
            return neg(divide(finish(neg(left(a)),left(c)),right(a)));
        return sub(a,c);
    }
    if(op(b)==ADD || op(b)==SUB)
        return binary(op(b),finish(a,left(b)),right(b));
    if(op(b)==DIV && op(a)==DIV && right(a)==right(b))
        return divide(finish(left(a),left(b)),right(a));
    return add(a,b);
}
E cas_asym_tail629(E f,E x,E point,int order) {
    int side=op(point)==INF?1:op(point)==NEG && op(left(point))==INF?-1:0;
    if(!side || order<0 || order>128 || op(x)!=VAR || !depends(f,x) ||
       contains_kind(f,IMAG) || contains_kind(f,INF) || contains_kind(f,REAL)) return 0;
    CasCheckpoint mark=cas_checkpoint();
    Tail t;
    E y=0;
    /* An exact subtraction may cancel the first displayed power.
       Recover the next term rather than report a false exact zero. */
    for(int n=order;n<=128 && n<=order+4;n++) {
        if(!read_tail(&t,f,(Ray){x,side,n})) break;
        E term=t.amp;
        if(!zero(t.exponent)) term=mul(unary(EXP,t.exponent),term);
        y=finish(t.fixed,term);
        if(zero(y)) { y=0; continue; }
        if(contains_kind(y,REAL)) y=0;
        break;
    }
    scratch_release(mark.mem);
    return retain_expr(mark.pool,y);
}
