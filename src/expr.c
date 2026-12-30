#include "integrate.h"
#ifdef CAS_GIII
#include "advanced/literal733.h"
#endif

static bool number(E e) {
#ifdef CAS_GIII
    if(op(e)==WIDE) return true;
#endif
    return op(e)==NUM || op(e)==REAL;
}
#ifdef CAS_GIII
/* Preserve 1/n! symbolically in Taylor coefficients while evaluating
   integer operations on factorials exactly as long as they fit. */
static E integer_factorial(E e) {
    if(op(e)!=FACT || cas_exact_den(left(e))!=1) return e;
    int n=num(left(e));
    if(n<0 || n>20) return e;
    int64_t value=1;
    for(int i=2;i<=n;i++) value*=i;
    return integer64(value);
}
static void fold_factorials(E *a,E *b) {
    if((op(*a)==FACT && (number(*b) || op(*b)==FACT)) ||
       (op(*b)==FACT && number(*a))) {
        E x=integer_factorial(*a),y=integer_factorial(*b);
        if(number(x) && number(y)) { *a=x; *b=y; }
    }
}
#endif
static bool zero(E e) { return isint(e,0) || (op(e)==REAL && scalar(e)==0); }
static double apply(int k,double a,double b) {
#ifdef CAS_GIII
    if(k==PSI720){
        CasRoot v;
        return cas_complex_psi720(a,(CasRoot){b,0},0,&v)?v.x:NAN;
    }
    if(k==GAMMA_STAR){
        extern double cas_gamma_star76(double,double);
        return cas_gamma_star76(a,b);
    }
    if(k==GAMMA_UPPER){
        extern double cas_gamma_tail74(double,double);
        return cas_gamma_tail74(a,b);
    }
    if(k==STEP) return a<0?0:a>0?1:0.5;
    if(k==MIN_FN || k==MAX_FN)
        return isnan(a) || isnan(b)?NAN:((k==MIN_FN)==(a<b)?a:b);
    if(k>=ERF_FN && k<=EULERG) return special_value(k,a);
#endif
    switch(k) {
    case ADD:return a+b; case SUB:return a-b; case MUL:return a*b;
    case DIV:return b==0?NAN:a/b;
    case POW:return pow(a,b); case NEG:return -a;
    case LT:return a<b; case LE:return a<=b; case GT:return a>b;
    case GE:return a>=b; case EQ:return a==b; case NE:return a!=b;
    case SIN:return sin(a); case COS:return cos(a); case TAN:return tan(a);
    case ASIN:return asin(a); case ACOS:return acos(a); case ATAN:return atan(a);
    case SINH:return sinh(a); case COSH:return cosh(a); case TANH:return tanh(a);
    case EXP:return exp(a); case LOG:return log(a); case SQRT:return sqrt(a);
    case ABS:return fabs(a);
    case FACT: {
        if(a<0 || a>170 || a!=floor(a)) return NAN;
        double v=1;
        while(a>1) v*=a--;
        return v;
    }
    default:return NAN;
    }
}
#ifdef CAS_GIII
double apply_real(int k,double a,double b) { return apply(k,a,b); }
#endif
#ifdef CAS_GIII
/* Bind indices on the stack. Nested counts share one budget, and
   evaluation of a term needs no copy or substitution of the body. */
typedef struct Binding Binding;
struct Binding { const Binding *outer; E x; double value; };
static double eval_bound(E f,const Binding *env,int *quota);
double cas_numeric_constant(E f) {
    return (numeric)(f,0,0);
}
double (numeric)(E f,E x,double v) {
    Binding env={NULL,x,v};
    int quota=16384;
    return eval_bound(f,&env,&quota);
}
/* A surface has two local coordinates, outside any nested sum indices. */
double numeric_pair(E f,E x,double u,E y,double v) {
    Binding a={NULL,x,u},b={&a,y,v};
    int quota=16384;
    return eval_bound(f,&b,&quota);
}
#define EVAL(y) eval_bound((y),env,quota)
/* Accept short dyadic centres only when scaling by a power of two
   recovers an integer exactly. No decimal approximation is snapped. */
static E dyadic742(E f) {
    if(op(f)!=REAL) return f;
    double r=scalar(f)*65536;
    return fabs(r)<INT32_MAX && r==(int)r?rat((int)r,65536):f;
}
static __attribute__((noinline)) double power_gap741(E l,E y,double scale,const Binding *env,int *quota) {
    /* Keep the signed residual before independently rounding a
       literal power and its centre. Do not expand a bound subtree. */
    bool rev=op(y)==POW;
    E p=rev?y:l,c=rev?l:y;
    if(op(c)!=NUM && op(c)!=REAL && op(c)!=WIDE && op(c)!=BIGLIT && op(c)!=DIV) return NAN;
    for(const Binding *s=env;s;s=s->outer)
        if(s->x && op(s->x)!=VAR) return NAN;
    double gap=lit_gap740(l,y,false);
    if(isfinite(gap)) return gap;
    if(op(p)==POW && cas_exact_den(right(p))==1) {
        E z=left(p),center=0;
        int save=mark(),n=num(right(p));
        c=dyadic742(c);
        if(op(z)==ADD || op(z)==SUB) center=dyadic742(left(z));
        if(op(z)==DIV) {
            double t=EVAL(z);
            if(t>.5 && t<INT32_MAX) center=integer((int)(t+.5));
        }
        double h=NAN;
        if(center && op(center)==NUM && num(center)!=0) {
            E r=lit_power733(center,n);
            /* Rounding proposes an integer only. Its power
               must match the subtrahend exactly. */
            if(r && !lit_order739(r,c)) {
                h=(op(z)==DIV?lit_gap740(z,center,false):EVAL(right(z)))/scalar(center);
                if(op(z)==SUB) h=-h;
            }
        }
        rewind_pool(save);
        if(fabs(h)<.01) return scale*expm1(n*log1p(h));
    }
    return NAN;
}

/* Sum the binomial tail starting at the first omitted term.
   Keep a-b*i exact even if the exponent is near an integer.
   All subsequent ratios are bounded by the larger of the first
   ratio and |t|, so the finite iteration bound is conservative. */
double binomial743(E q,int n,double t) {
    double a=num(q),b=den(q),c=1;
    if(fabs((a-b*n)*t)>.5*b*(n+1)) return NAN;
    for(int i=0;i<n;i++) c*=(a-b*i)/(b*(i+1));
    double term=c,s=c;
    for(int i=n;i<n+72;i++) {
        term*=t*(a-b*i)/(b*(i+1));
        s+=term;
        if(fabs(term)<=1e-18*fabs(s)) break;
    }
    return s;
}

static __attribute__((noinline)) double analytic_gap742(E f,const Binding *env,int *quota) {
    for(const Binding *s=env;s;s=s->outer)
        if(s->x && op(s->x)!=VAR) return NAN;
    extern int cas_match742(E,E*,E*);
    extern double cas_tail77(int,double);
    int m=mark();
    E u,q=0;
    E d=op(f)==DIV?right(f):0;
    int code=cas_match742(d?left(f):f,&u,&q);
    double y=NAN;
    if(code) {
        double t=EVAL(u);
        int k=code<0?-code:code;
        int n=q?k:k%16;
        bool flip=op(u)==NEG && d && left(d)!=u;
        if(fabs(t)<.125 && (!d || (t && ((op(d)==POW && left(d)==u && isint(right(d),n)) ||
                    (q && d==cas_pow_int(flip?left(u):u,n)))))) {
            y=q?binomial743(q,n,t):cas_tail77(k,t);
            if(!d) for(int i=n;i>0;i--) y*=t;
            if((code<0)!=(flip && (n&1)))y=-y;
        }
    }
    rewind_pool(m);
    return y;
}

static __attribute__((noinline)) double at_gap742(E f,E x,double t) {
    Binding env={NULL,x,t};
    int quota=16384;
    return analytic_gap742(f,&env,&quota);
}

double cas_gap743(E f) { return at_gap742(f,0,0); }

/* For a single power, subtract before converting the integers so that
   an offset of one at INT64_MAX survives. A negative base affects only
   the parity. Retain the existing 1/8 neighborhood of near_one() and
   stay clear of the normal binary64 range limits. */
double lit_ratio_power755(E f,bool minus) {
    E e=right(f);
    Rate q;
    if(cas_exact_den(e)!=1) return NAN;
    int n=num(e);
    if(!n || !lit_read733(left(f),&q) || q.d<=1 || !q.n || q.n==INT64_MIN)
        return NAN;
    int64_t magnitude=q.n<0?-q.n:q.n;
    double d=(double)(magnitude-q.d)/q.d;
    if(fabs(d)>=.125) return NAN;
    double h=log1p(d)*n;
    if(fabs(h)>690) return NAN;
    if(q.n<0 && n%2) return -exp(h)-minus;
    return minus?expm1(h):exp(h);
}

/* Evaluate each child once, including for nested log(1+...). A positive
   response near 1 is rounded only after any exponent or -1 is applied. */
static double near_one(E f,const Binding *env,int *quota,bool minus) {
    E z=left(f),e=right(f);
    int k=op(z);
    if(!env->x && !env->outer && op(f)==POW && (k==NUM || k==DIV)) {
        double y=lit_ratio_power755(f,minus);
        if(isfinite(y)) return y;
    }
    double a,d=NAN;
    /* Quadrature may bind an entire subtree (such as 1-x) to an
       accurate endpoint distance. Never recompute it from x. */
    bool mapped=false;
    for(const Binding *s=env;s;s=s->outer) {
        if(f==s->x) return s->value-minus;
        if(z==s->x) mapped=true;
    }
    if(!mapped && op(f)==POW && cas_exact_den(e)==1 && !(num(e)%2) &&
       (k==ADD || k==SUB) && isint(left(z),-1)) {
        d=EVAL(right(z));
        if(k==ADD) d=-d;
        a=1+d;
    } else if(!mapped && (k==ADD || k==SUB) && (isint(left(z),1) || (k==ADD && isint(right(z),1)))) {
        d=EVAL(isint(left(z),1)?right(z):left(z));
        if(k==SUB) d=-d;
        a=1+d;
    } else {
        a=EVAL(z);
        if(!mapped && k==NUM) d=((double)num(z)-den(z))/den(z);
        if(!mapped && k==DIV) {
            if(fabs(a-1)<.125) d=lit_gap740(z,integer(1),false);
            /* A wide negative ratio can round to -1 before an integer
               power. Recover the magnitude offset as -(z+1). */
            if(!env->x && !env->outer && fabs(a+1)<.125 && op(f)==POW && cas_exact_den(e)==1)
                d=-lit_gap740(z,integer(-1),false);
        }
    }
    /* Close to zero the subtraction itself has a stable rule
       (1-exp, 1-cos, 1-sqrt, ...). Do not round it away before
       an outer power or logarithm gets the small difference. */
    if(fabs(1+d)<.125 && (k==SUB || k==ADD)) a=EVAL(z);
    if(isnan(a)) return NAN;
    if(op(f)==LOG) return fabs(d)<.125?log1p(d):log(a);
    double b=e?EVAL(e):.5;
    if(isnan(b)) return NAN;
    if(fabs(d)<.125 && isfinite(b)) {
        double h=log1p(d)*b;
        if(a<0 && num(e)%2) return -exp(h)-minus;
        return minus?expm1(h):exp(h);
    }
    if(minus && a>0 && fabs(b)<.125) return expm1(b*log(a));
    if(a<0 && op(e)==NUM && den(e)%2 && den(e)>1)
        return (num(e)%2?-pow(-a,b):pow(-a,b))-minus;
    return (e?pow(a,b):sqrt(a))-minus;
}
/* Preserve the same comparison when exp(1) or atan(1) has already
   been simplified to a named constant or an exact quarter turn. */
static int difference_kind(E f) {
    if(op(f)==EULER) return EXP;
    if(op(f)==DIV && op(left(f))==PI && isint(right(f),4)) return ATAN;
    return op(f);
}
/* This criterion only chooses an evaluation method. A nearby ratio is
   never replaced by 1. Long polynomial sums use block doubling. */
static bool direct_ratio(double q) { return q!=1.0 && fabs(q-1)<0.125; }
/* M[k] = sum(i^k*q^(sign*i), i=0..m-1). Double the block by
   translating its moments by m, and append one item for an odd bit.
   Re-evaluate q^m instead of squaring rounded powers. Positive and
   negative indices are separate so every translation is nonnegative. */
static double shifted(const double *m,int k,double a) {
    double y=m[k],factor=1;
    for(int j=k;j>0;j--) {
        factor*=a*j/(k+1-j);
        y+=factor*m[j-1];
    }
    return y;
}
static double moment_block(const double *c,double *mom,int d,
                           double a,double b,int sign,double logq) {
    for(int k=0;k<=d;k++) mom[k]=0;
    uint64_t n=(uint64_t)(b-a)+1,bit=1;
    while(bit<=n/2) bit*=2;
    double m=0;
    for(;bit;bit/=2) {
        tick();
        double w=exp(logq*(sign*m));
        for(int k=d;k>=0;k--) mom[k]+=w*shifted(mom,k,m);
        m*=2;
        if(n&bit) {
            w=exp(logq*(sign*m));
            for(int k=0;k<=d;k++) { mom[k]+=w; w*=m; }
            m++;
        }
    }
    double total=0;
    for(int k=0;k<=d;k++)
        total+=((k&1)?sign:1)*c[k]*shifted(mom,k,a);
    return total*exp(logq*(sign*a));
}
static __attribute__((noinline)) double large_moment(E body,E j,double a,double b,
                                        double logq,const Binding *env,int *quota) {
    int d=polynomial_order(body,j);
    if(d<0 || d>12) return NAN;
    int cost=d+1;
    for(double n=b-a+1;n>=1;n*=.5) cost+=d+1;
    if(cost>*quota) return NAN;
    *quota-=cost;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E *coeff=cas_dense_poly(body,j,&d);
    double *c=scratch(2*(d+1)*sizeof(double)),*m=c+d+1;
    for(int k=0;k<=d;k++) c[k]=EVAL(coeff[k]);
    double y=0;
    if(a<0) y=moment_block(c,m,d,b<0?-b:1,-a,-1,logq);
    if(b>=0) y+=moment_block(c,m,d,a>0?a:0,b,1,logq);
    cas_rewind(mem,saved);
    return y;
}
static __attribute__((noinline)) double sum_value(E f,const Binding *env,int *quota) {
    E args=right(f),body=left(f);
    double q=1;
    if(op(f)==SUM_MOMENT) {
        E pair=left(args);
        q=EVAL(right(pair));
        if(!direct_ratio(q)) return EVAL(body);
        body=left(pair);
        args=right(args);
    }
    E bounds=right(args);
    double a=EVAL(left(bounds)),b=EVAL(right(bounds));
    if(op(f)==FINITE_SUM && op(right(bounds))==INF) {
        E top=left(body),bottom=right(body),j=left(args);
        if(op(bottom)==MUL || bottom==j) {
            extern E cas_log_order76(E,E);
            extern double cas_log_tail76(E,double,double,bool,int *);
            if(op(body)==DIV && bottom==j && op(top)==POW &&
               isint(left(top),-1) && right(top)==j)
                return cas_log_tail76(0,0,a,true,quota);
            E p=cas_log_order76(body,j);
            if(p) return cas_log_tail76(p,EVAL(p),a,!isint(top,1),quota);
        }
        if(contains_kind(bottom,LOG)) {
            extern bool cas_log_args77(E,E,E *,int *);
            extern double cas_log_value77(const E *,const int *,double,double,double,double,bool,int *);
            E p[3]; int shift[3];
            if(cas_log_args77(body,j,p,shift))
                return cas_log_value77(p,shift,EVAL(p[0]),EVAL(p[1]),EVAL(p[2]),a,!isint(top,1),quota);
        }
        if(op(body)==DIV && op(bottom)==POW && op(left(bottom))==ADD &&
           (isint(top,1) || (op(top)==POW && isint(left(top),-1) && right(top)==j))) {
            E v=left(bottom),p=right(bottom);
            E h=left(v)==j?right(v):right(v)==j?left(v):0;
            if(op(h)==NUM && !depends(p,j)) {
                bool alt=!isint(top,1);
                double t=cas_shift_zeta722(p,EVAL(p),a+scalar(h),1,alt,quota);
                return alt && fmod(a,2)?-t:t;
            }
        }
        if(op(body)!=DIV || op(top)!=POW || right(top)!=j ||
           op(bottom)!=POW || left(bottom)!=j) return NAN;
        extern double cas_tail_value73(E,double,double,double,int *);
        return cas_tail_value73(left(top),EVAL(left(top)),EVAL(right(bottom)),a,quota);
    }
    if(!isfinite(a) || !isfinite(b) || fabs(a)>=0x1p53 || fabs(b)>=0x1p53 ||
       floor(a)!=a || floor(b)!=b) return NAN;
    if(b<a) return op(f)==FINITE_PRODUCT?1:0;
    if(op(f)==SUM_MOMENT && b-a>=*quota) {
        double l=log(q);
        E ratio=right(left(right(f)));
        /* Preserve a small exact rational increment before multiplying
           by a possibly billion-sized exponent. */
        if(op(ratio)==NUM)
            l+=(((double)num(ratio)-den(ratio))/den(ratio)-(q-1))/q;
        return large_moment(body,left(args),a,b,l,env,quota);
    }
    if(b-a>=*quota) return fail(op(f)==FINITE_PRODUCT?"Product work limit":"Sum work limit");
    *quota-=(int)(b-a)+1;
    if(op(f)==FINITE_SUM && !env->outer && b>=15) {
        int saved=mark();
        double y;
        bool ok=cas_sec_value(f,env->x,env->value,&y);
        rewind_pool(saved);
        if(ok) return y;
    }
    if(op(f)==FINITE_SUM && b>=13 && !a) {
        int mark0=mark();
        E v=cas_odd_arg(body,left(args),left(bounds),right(bounds));
        rewind_pool(mark0);
        if(v) {
            double r=EVAL(v);
            if(r<=1) return cas_odd_value(r,(int)b);
        }
    }
    Binding index={env,left(args),a};
    if(op(f)==FINITE_PRODUCT) {
        /* Normalize the mantissa at every step. Intermediate factors may
           overflow or underflow long before their product leaves range. */
        double m=1;
        int e=0;
        for(;index.value<=b;index.value++) {
            int p,q;
            double t=eval_bound(body,&index,quota);
            if(!isfinite(t)) return NAN;
            m=frexp(m*frexp(t,&p),&q);
            e+=p+q;
        }
        double y=ldexp(m,e);
        return !y && m?NAN:y;
    }
    double total=0,error=0;
    for(;index.value<=b;index.value++) {
        tick();
        double term=eval_bound(body,&index,quota);
        if(q!=1) term*=pow(q,index.value);
        term-=error;
        if(!isfinite(term)) return NAN;
        double next=total+term;
        error=(next-total)-term;
        total=next;
    }
    return total;
}
static __attribute__((noinline)) double eval_ray(E f,const Binding *env,int *quota) {
    E info=right(f),pair=left(info);
    CasRoot z={EVAL(left(pair)),0},v;
    double a=EVAL(right(pair));
    int j=num(right(right(info)));
    if(j==-6 || j==-7) {
        extern double cas_sinc623(double,double,double,bool);
        double h=EVAL(left(right(info)));
        return cas_sinc623(z.x,a,h,j==-7);
    }
    int ok=cas_ray_series(info,z,a,&v);
    return ok?ok==1?v.x:NAN:EVAL(left(f));
}
static E indexed(E f,const Binding *env,int *quota) {
    tick();
    if(op(f)!=SUBSCRIPT) return f;
    double i=EVAL(right(f));
    if(!(i>=1 && i<=9007199254740991.) || floor(i)!=i) return 0;
    E source=indexed(left(f),env,quota);
    if(op(source)==SOLUTION_TABLE) return cas_solution_pick(source,(int64_t)i);
    if(op(source)!=LIST || i>UINT16_MAX) return 0;
    return indexed(nth(source,(int)i-1),env,quota);
}
static double eval_bound(E f,const Binding *env,int *quota) {
    tick();
    if(!f) return NAN;
    for(const Binding *s=env;s;s=s->outer) if(f==s->x) return s->value;
#else
#define EVAL(y) numeric((y),x,v)
double numeric(E f,E x,double v) {
    tick();
    if(!f) return NAN;
    if(f==x) return v;
#endif
#ifdef CAS_GIII
    if(((op(f)==ADD || op(f)==SUB) && op(right(f))==MUL &&
        (op(right(right(f)))==FINITE_SUM || (op(right(right(f)))==MUL &&
        op(right(right(right(f))))==FINITE_SUM))) ||
       (op(f)==FINITE_SUM && op(left(f))==MUL && op(right(left(f)))==POW)) {
        int n;
        bool hyperbolic;
        E t=cas_sinc_argument712(f,&n,&hyperbolic);
        if(t) return cas_sinc_value712(EVAL(t),n,hyperbolic);
    }
#endif
    switch(op(f)) {
#ifdef CAS_GIII
    case SUBSCRIPT: {
        /* A lazy subscript can construct a root during a numeric
           sample. Discard the temporary row before the next sample. */
        int saved=mark();
        E entry=indexed(f,env,quota);
        double r=entry?EVAL(entry):NAN;
        if(mark()!=saved) rewind_pool(saved);
        return r;
    }
    case RE_FN: case CONJ_FN: return EVAL(left(f));
    case IM_FN: return isfinite(EVAL(left(f)))?0:NAN;
    case REM77: {
        extern double cas_tail77(int,double);
        return cas_tail77(num(right(f)),EVAL(left(f)));
    }
    case SOLUTION_TABLE:return NAN;
    case ALG_ROOT:return scalar(right(right(right(f))));
    case WIDE:case BIGLIT:return scalar(f);
#endif
    case NUM: case REAL:return scalar(f);
    case PI:return 3.14159265358979323846;
    case EULER:return 2.71828182845904523536;
#ifdef CAS_GIII
    case NO_DIAG: case DIVERGES: case NO_REAL: case NO_SOLUTION:return NAN;
    case EULERG:return special_value(EULERG,0);
    case ZETA_FN:
        if(op(left(f))==NUM) {
            extern double cas_zeta_ratio76(E);
            return cas_zeta_ratio76(left(f));
        }
        break;
#endif
    case INF:return INFINITY;
#ifdef CAS_GIII
    case LOG:
    case POW: {
        E u=left(f);
        if(op(u)==ADD || op(u)==SUB || op(u)==DIV || cas_exact_den(u)>1)
            return near_one(f,env,quota,false);
        break;
    }
    case MUL:
        /* Keep the scale in the same row as a tiny rational difference.
           Rounding either factor alone can underflow or overflow. */
        if(!env->x && !env->outer && (op(left(f))==BIGLIT || op(right(f))==BIGLIT)) {
            double d=lit_decimal754(f);
            if(isfinite(d)) return d;
        }
        if(op(right(f))==GAMMA_STAR || op(left(f))==GAMMA_STAR){
            E u=left(f),v=right(f);
            if(op(u)==GAMMA_STAR){ E t=v;v=u;u=t; }
            extern double cas_gamma_scaled76(double,double,double);
            return cas_gamma_scaled76(EVAL(left(v)),EVAL(right(v)),EVAL(u));
        }
        if(op(left(f))==EXP && op(right(f))==EXP)
            return exp(EVAL(left(left(f)))+EVAL(left(right(f))));
        break;
    case DIV: {
        if(op(right(f))==POW && (op(left(f))==ADD || op(left(f))==SUB)){
            double r=analytic_gap742(f,env,quota);
            if(isfinite(r)) return r;
        }
        E j; int sign;
        if(env->outer && cas_central_ratio(f,&j,&sign))
            return cas_central_value(EVAL(j),sign);
        break;
    }
    case ADD:
    case SUB:
        /* A difference of exact endpoints can lose its digits inside
           either high power, even when the final terms differ greatly. */
        if(!env->x && !env->outer && (op(left(f))>=ADD || op(right(f))>=ADD)) {
            double d=lit_decimal754(f);
            if(isfinite(d)) return d;
        }
        /* Protect quadrature near removable zeros. Evaluating the
           two terms independently destroys their leading digits. */
        if(op(f)==ADD && op(left(f))==SIN && op(right(f))==NUM){
            E t=left(left(f)),w=right(f);
            if(op(t)==NUM && den(t)==den(w) && num(t)==-(int64_t)num(w)){
                extern double cas_tail77(int,double);
                double v=scalar(t);
                if(fabs(v)<.5) return v*v*v*cas_tail77(16*SIN+3,v);
            }
        }
        if(op(f)==SUB || isint(left(f),-1)) {
            E a=left(f),b=right(f);
            if(op(f)==ADD){ a=b; b=integer(1); }
#ifdef CAS_GIII
            if(op(a)==ZETA_FN && op(b)==ZETA_FN){
                double p=EVAL(left(a)),q=EVAL(left(b));
                /* Drop the common first term. At p,q >= 12 the
                   omitted tail after 80 contributes less than
                   2e-18 relative to the first term for a unit gap. */
                if(p>=12 && q>=12 && isfinite(p) && isfinite(q)){
                    double v=0,t=fmin(p,q),d=fabs(p-q);
                    for(int i=2;i<=80;i++){
                        tick();
                        double w=pow(i,-t)*(-expm1(-d*log(i)));
                        v+=w;
                        if(w*i<=1e-16*v) break;
                    }
                    return p<q?v:-v;
                }
            }
            if((op(a)==SIN && left(a)==b) || (op(a)==EXP && !isint(b,1)) ||
               (op(b)==EULERG && op(a)==SUB && (op(left(a))==EINT || op(left(a))==CINT))){
                extern double cas_diff77(E,E,double);
                E u=op(a)==SUB?left(left(a)):left(a);
                double value=cas_diff77(a,b,EVAL(u));
                if(isfinite(value)) return value;
            }
            if(op(a)==MUL && op(b)==MUL) {
                extern bool cas_product_parts622(E,E,E*,E*,int64_t*,bool*);
                E base,weight;
                int64_t coefficient;
                bool square;
                if(cas_product_parts622(a,b,&base,&weight,&coefficient,&square)) {
                    double t=EVAL(base),d=(double)coefficient*(square?t*t:t);
                    return weight?d*EVAL(weight):d;
                }
            }
#endif
            if(isint(a,1) || isint(b,1)) {
                E g=isint(a,1)?b:a;
                if(op(g)==POW || op(g)==SQRT) {
                    double r=near_one(g,env,quota,true);
                    return g==b?-r:r;
                }
                if(op(g)==EXP) {
                    double t=EVAL(left(g));
                    return g==b?-expm1(t):expm1(t);
                }
                if(op(g)==COS) {
                    double t=EVAL(left(g));
                    if(fabs(t)<.5) {
                        double v=sin(.5*t);
                        return (g==b?2:-2)*v*v;
                    }
                    return g==b?1-cos(t):cos(t)-1;
                }
            }
        }
        if(isint(left(f),1) && op(right(f))==ERF_FN) {
            /* Laplace continued fraction for erfc. The separate
               evaluations of 1 and erf(10) round to the same double. */
            double t=EVAL(left(right(f)));
            if(op(f)==ADD) t=-t;
            if(t<2) return 1-erf(t);
            double v=0;
            for(int i=64;i>0;i--) v=(0.5*i)/(t+v);
            return 0.5641895835477563*exp(-t*t)/(t+v);
        }
        if(op(f)==SUB && op(left(f))==POLE_TRACE && pole_trace_complete(f))
            return pole_trace_value(right(left(f)),EVAL(left(left(f))),-1,0);
        break;
    case POLE_TRACE: {
        E p=right(f);
        double t=EVAL(left(f)),j=0,h=0;
        if(length(p)==5) { j=EVAL(nth(p,3)); h=EVAL(nth(p,4)); }
        return pole_trace_value(p,t,j,h);
    }
    case RAY_VALUE:return eval_ray(f,env,quota);
    case SUM_MOMENT:
    case FINITE_PRODUCT:case FINITE_SUM:return sum_value(f,env,quota);
    case ROOTSUM:return env->outer?NAN:cas_root_sum_value(f,env->x,env->value);
#else
    case ROOTSUM:return NAN;
#endif
    case VAR:case IMAG:case LIST:case PAIR:return NAN;
    }
    E y=right(f);
#ifdef CAS_GIII
    if(op(f)>=EQ && op(f)<=NE) {
        int cmp=lit_order739(left(f),y);
        if(cmp!=2) return apply(op(f),cmp,0);
    }
#endif
    double a=EVAL(left(f));
    if(isnan(a)) return NAN;
    if(op(f)==PIECE) return EVAL(a?left(y):right(y));
#ifdef CAS_GIII
    if(!a && op(f)==MUL && op(left(f))==STEP && contains_kind(y,EXP) &&
       !cas_has_signal(y)) return 0;
#endif
    double b=y?EVAL(y):0;
    if(isnan(b)) return NAN;
#ifdef CAS_GIII
    if(op(f)==PSI720) {
        CasRoot v;
        return cas_complex_psi720(a,(CasRoot){b,0},y,&v)?v.x:NAN;
    }
    if(op(f)==DIV && (!isfinite(a) || !isfinite(b))) {
        double v=cas_digit_quotient712(f,a,b);
        if(isfinite(v)) return v;
    }
    if((op(f)==ADD || op(f)==SUB) && fabs(a)<1.25 && fabs(b)<1.25 &&
       fabs(op(f)==ADD?a+b:a-b)<.125*fabs(b)) {
        double d=analytic_gap742(f,env,quota);
        if(isfinite(d)) return d;
    }
    if(op(f)==ADD && (op(left(f))==POW || op(y)==POW || op(left(f))==DIV || op(y)==DIV) &&
       isfinite(a) && isfinite(b) && fabs(a+b)<.001*fabs(b)) {
        bool rev=op(y)==POW || op(y)==DIV;
        E c=rev?left(f):y;
        if(op(c)==NUM || op(c)==REAL || op(c)==WIDE || op(c)==BIGLIT){
            int m=mark();
            double d=power_gap741(rev?y:left(f),neg(c),rev?-a:-b,env,quota);
            rewind_pool(m);
            if(isfinite(d)) return d;
        }
    }
    if(op(f)==SUB && a>0 && b>0 && (op(left(f))==SQRT || op(y)==SQRT)) {
        E u=left(f),v=y;
        bool reverse=op(u)!=SQRT || (op(v)==SQRT && !isfinite(b));
        if(reverse) { E s=v; v=u; u=s; }
        double r=reverse?a:b;
        bool huge=!isfinite(a+b) && r>1e154 && isfinite(r);
        if(huge || fabs(a-b)<.001*a) {
            double d=lit_gap740(left(u),op(v)==SQRT?left(v):v,op(v)!=SQRT);
            if(reverse) d=-d;
            if(isfinite(d)) {
                if(!huge) return d/(a+b);
                /* The radicand can overflow even though its root is
                   finite. Only use 2*r if the exact residual proves
                   the relative change smaller than rounding error. */
                if(fabs(d/r)<1e-16*r) return .5*(d/r);
            }
        }
    }
    if(op(f)==SUB && isfinite(a) && isfinite(b) &&
       (fabs(a-b)<.001 || fabs(a-b)<.001*fabs(b))) {
        E l=left(f);
        if(op(l)==POW || op(y)==POW || op(l)==DIV || op(y)==DIV) {
            double d=power_gap741(l,y,op(y)==POW?-a:b,env,quota);
            if(isfinite(d)) return d;
        }
        int k=difference_kind(l);
        if((k==LOG || k==EXP || k==ATAN ||
            (k==POW && op(right(l))==NUM && right(l)==right(y))) &&
           k==difference_kind(y)) {
            E t=k==op(l)?left(l):integer(1),u=k==op(y)?left(y):integer(1);
            double d=lit_gap740(t,u,false);
            if(isfinite(d)) {
                if(k==LOG) return log1p(d/EVAL(u));
                if(k==ATAN) {
                    double x=EVAL(t),z=EVAL(u);
                    if(fabs(x)>1 && fabs(z)>1) return atan((d/x/z)/(1+1/x/z));
                    return atan2(d,1+x*z);
                }
                if(k==POW) {
                    double z=EVAL(u);
                    d=z>0 && fabs(d)<.125*z?scalar(right(y))*log1p(d/z):NAN;
                }
                if(fabs(d)<.5) return b*expm1(d);
            }
        }
    }
    /* Check the exact exponents before subtracting independently rounded
       powers. Keep domain failures and overflows from either operand. */
    if(op(f)==SUB && a!=b && isfinite(a) && isfinite(b) &&
       (op(y)==POW || op(y)==EXP) && op(left(f))==op(y) &&
       risch_const_zero68(f)) return 0;
#endif
    if(op(f)==POW && a<0 && op(y)==NUM && den(y)%2 && den(y)>1)
        return num(y)%2?-pow(-a,b):pow(-a,b);
    return apply(op(f),a,b);
}
#undef EVAL
bool depends(E f,E x) {
    tick();
#ifdef CAS_GIII
    while(op(f)==LIST) {
        if(f==x || depends(left(f),x)) return true;
        f=right(f);
    }
    if(op(f)==ALG_ROOT) return f==x;
    if(op(f)==SUM_MOMENT || op(f)==RAY_VALUE) return f==x || depends(left(f),x);
    if(op(f)==FINITE_SUM || op(f)==FINITE_PRODUCT) {
        E b=right(f);
        return f==x || depends(right(b),x) || (left(b)!=x && depends(left(f),x));
    }
#endif
    return f && (f==x || (op(f)>=ADD &&
        (depends(left(f),x) || depends(right(f),x))));
}
E piece(E c,E yes,E no) {
#ifdef CAS_GIII
    double d=cas_condition_value(c);
#else
    double d=numeric(c,0,0);
#endif
    if(isfinite(d)) return d ? yes : no;
    if(yes==no) return yes;
    return node(PIECE,c,node(PAIR,yes,no));
}
enum { GUARDED=1, IN_SUM=2 };
static E substitute(E f,E x,E v,unsigned flags) {
    tick();
    if(f==x) return v;
    int k=op(f);
    if(k<ADD) return f;
#ifdef CAS_GIII
    if(k==NO_DIAG || k==DIVERGES || k==NO_REAL || k==NO_SOLUTION) return (flags&GUARDED)?f:cas_branch_error(k);
    if(k==EULERG || k==ALG_ROOT || k==SOLUTION_TABLE) return f;
    if(k==SUB && op(left(f))==ZETA_FN && op(right(f))==ZETA_FN){
        E p=substitute(left(left(f)),x,v,flags),q=substitute(left(right(f)),x,v,flags);
        if(number(p) && number(q) && scalar(p)>=12 && scalar(q)>=12)
            return p==q?integer(0):node(SUB,node(ZETA_FN,p,0),node(ZETA_FN,q,0));
        if(!flags) return sub(unary(ZETA_FN,p),unary(ZETA_FN,q));
    }
    /* Re-evaluating the high limb times 10^16 rounds the coefficient
       before adding its low limb, even when x does not occur in it. */
    if(((k==MUL && op(right(f))==WIDE) ||
        (k==ADD && op(left(f))==MUL && op(right(left(f)))==WIDE)) &&
       cas_long_integer712(f)) return f;
    if(!(flags&GUARDED) && op(v)==REAL && (k==ADD || k==SUB) &&
       op(right(f))==MUL && op(right(right(f)))==FINITE_SUM &&
       op(x)==VAR && depends(f,x)) {
        /* Do not split a paired moment into two rounded wave values
           when replacing a decimal point, even on copied expressions. */
        int n;
        bool hyperbolic;
        E q=cas_sinc_argument712(f,&n,&hyperbolic);
        if(q && depends(q,x)) {
            E t=subst(q,x,v);
            if(number(t) && scalar(t)!=0) {
                double z=cas_sinc_value712(scalar(t),n,hyperbolic);
                if(isfinite(z)) return real(z);
            }
        }
    }
    if(k==SUM_MOMENT) {
        if(!depends(f,x) && (op(left(f))!=FINITE_SUM || (flags&GUARDED))) return f;
        /* Substitute both P and q within the index's scope. Temporary
           use of the sum binder also handles alpha-renaming safely. */
        E source=right(f),raw=node(FINITE_SUM,left(source),right(source));
        E data=cas_sum_subst(raw,x,v,flags&GUARDED);
        if(isint(data,0)) return data;
        E ratio=right(left(data));
        if(number(ratio) && direct_ratio(scalar(ratio))) {
            E meta=node(PAIR,left(data),right(data));
            if(!(flags&GUARDED)) {
                /* Retain an exact short rational result when the
                   geometric formula fits without rounding. */
                if(op(ratio)==NUM && den(ratio)<=1000 && op(left(f))==PIECE) {
                    int saved=mark();
                    E exact=substitute(left(f),x,v,flags);
                    if(op(exact)==NUM || op(exact)==WIDE) return exact;
                    rewind_pool(saved);
                }
                double value=numeric(node(SUM_MOMENT,left(f),meta),0,0);
                if(isfinite(value)) return real(value);
            }
            /* Pending parameters or an inactive branch. Keep the
               binder for later substitution; never fall back to the
               ill-conditioned difference of the two geometric tails. */
            E args=right(data),j=left(args);
            E body=mul(left(left(data)),power(ratio,j));
            return node(SUM_MOMENT,node(FINITE_SUM,body,args),meta);
        }
        E y=substitute(left(f),x,v,flags);
        if(op(y)!=PIECE || left(y)!=node(EQ,right(left(data)),integer(1))) return y;
        return node(SUM_MOMENT,y,node(PAIR,left(data),right(data)));
    }
    if(k==SUBSCRIPT) {
        E index=substitute(right(f),x,v,flags),base=left(f);
        /* When the row becomes known, substitute only into that row.
           An excluded element may contain a pole at the new value. */
        if(op(base)==LIST) {
            E row=cas_pick(base,index,flags&GUARDED);
            if(op(row)!=SUBSCRIPT || left(row)!=base) return substitute(row,x,v,flags);
        }
        E data=substitute(base,x,v,flags|(op(base)==LIST?GUARDED:0));
        return cas_pick(data,index,flags&GUARDED);
    }
    if(k==FINITE_SUM || k==FINITE_PRODUCT) {
        if(k==FINITE_SUM && !(flags&GUARDED) && number(v)) {
            E y=cas_sec_subst(f,x,v);
            if(y) return y;
        }
        return cas_sum_subst(f,x,v,flags&GUARDED);
    }
    if(k==LIST) {
        int n=length(f),mem=scratch_mark();
        E *items=scratch(n*sizeof(E));
        for(int i=0;i<n;i++,f=right(f)) items[i]=substitute(left(f),x,v,flags);
        E result=list(items,n);
        scratch_release(mem);
        return result;
    }
#endif
#ifdef CAS_GIII
    if(k==RAY_VALUE && op(v)==REAL && !(flags&GUARDED) &&
       num(right(right(right(f))))<=-6) {
        /* A very large exp(-h*s) may overflow before its Ei factor
           is applied. Evaluate the scaled kernel in one operation. */
        double z=numeric(f,x,scalar(v));
        if(isfinite(z)) return real(z);
    }
    /* Delay substitution through a verified analytic remainder. At
       x=0 keep the original divisor and its domain error. */
    if(!flags && op(v)==REAL && op(x)==VAR && fabs(scalar(v))<.125 &&
       (k==ADD || k==SUB || (k==DIV && op(right(f))==POW &&
         (op(left(f))==ADD || op(left(f))==SUB))) && depends(f,x)) {
        double r=at_gap742(f,x,scalar(v));
        if(isfinite(r)) return real(r);
    }
    /* Substitution of a small floating-point value can eliminate the
       offset before log, a power or a difference sees the argument. */
    if(!flags && op(v)==REAL && fabs(scalar(v))<.125 && op(x)==VAR &&
       (k==LOG || k==POW || k==SUB)) {
        E g=k==SUB?(isint(left(f),1)?right(f):isint(right(f),1)?left(f):0):left(f);
        int t=op(g);
        if((k==SUB?(t==EXP || t==COS || t==SQRT || t==POW):(t==ADD || t==SUB)) &&
           depends(f,x)) {
            double u=numeric(f,x,scalar(v));
            if(isfinite(u)) return real(u);
        }
    }
    /* A shifted eta factor can have any small exponent after
       specialization. Keep 1-2^h accurate before multiplying by zeta. */
    if(k==SUB && isint(left(f),1) && op(v)==REAL &&
       op(right(f))==POW && isint(left(right(f)),2)) {
        E exponent=substitute(right(right(f)),x,v,flags);
        if(op(exponent)==REAL && fabs(scalar(exponent))<.25)
            return real(-expm1(.69314718055994530942*scalar(exponent)));
        if(!flags) return sub(left(f),power(integer(2),exponent));
    }
    if(k==SUB && number(v) && op(left(f))==MUL && op(right(f))==MUL) {
        extern E cas_product_delta622(E,E,E);
        E y=cas_product_delta622(left(f),right(f),x);
        if(y) return substitute(y,x,v,flags);
    }
#endif
#ifdef CAS_GIII
    int checkpoint=mark();
#endif
    E a=substitute(left(f),x,v,flags), b=right(f);
#ifdef CAS_GIII
    if(k==DIRAC || k==STEP) {
        if(k==DIRAC && (flags&GUARDED) && isint(a,0)) return node(k,a,b);
        return cas_signal(k,a,b);
    }
    /* A causal exponential need not be evaluated on the inactive
       ray, where its continuation may overflow. Keep impulses live. */
    if(k==MUL && op(left(f))==STEP && isint(a,0) && contains_kind(b,EXP) &&
       !cas_has_signal(b)) return a;
    if(k==RAY_VALUE) {
        E info=substitute(b,x,v,flags);
        E y=node(RAY_VALUE,a,info);
        if(number(a) && !(flags&GUARDED)) {
            double d=numeric(y,0,0);
            if(isfinite(d)) return d==scalar(a)?a:real(d);
        }
        return y;
    }
    if(k==POLE_TRACE) return node(k,a,substitute(b,x,v,flags));
    if(k==ROOTSUM && op(right(b))==LIST && depends(right(b),x)) {
        E pq=substitute(b,x,v,flags);
        if(!(flags&GUARDED)) cas_check_specialization(right(pq));
        return node(k,a,pq);
    }
#endif
    if(k==PIECE) {
#ifdef CAS_GIII
        double t=cas_condition_value(a);
#else
        double t=numeric(a,0,0);
#endif
        if(isfinite(t)) return substitute(t?left(b):right(b),x,v,flags);
        /* Until the condition is known, a denominator may vanish only
           on an inactive branch. Defer that division until selection. */
        return piece(a,substitute(left(b),x,v,flags|GUARDED),substitute(right(b),x,v,flags|GUARDED));
    }
#ifdef CAS_GIII
    if(k==FACT && (flags&IN_SUM)) return cas_sum_factorial(a);
    if(!b && (flags&GUARDED) && cas_hold_op(k,a,0)) return node(k,a,0);
#endif
    if(!b && k!=LIST) return unary(k,a);
    E r=substitute(b,x,v,flags);
#ifdef CAS_GIII
    if((flags&GUARDED) && cas_hold_op(k,a,r)) return node(k,a,r);
    if((flags&IN_SUM) && cas_sum_scale(k,a,r,(1u<<26)-1)) return node(k,a,r);
#endif
    if((flags&GUARDED) && ((k==DIV && zero(r)) ||
       (k==POW && zero(a) && number(r) && scalar(r)<0))) return node(k,a,r);
#ifdef CAS_GIII
    /* All inputs precede checkpoint. Keep only the reduced arithmetic
       subtree before walking the next sibling. */
    E result=binary(k,a,r);
    return k<=POW && mark()-checkpoint>24?retain_expr(checkpoint,result):result;
#else
    return binary(k,a,r);
#endif
}
E subst(E f,E x,E v) {
    return substitute(f,x,v,false);
}
#ifdef CAS_GIII
E cas_sum_replace(E f,E x,E v,bool guarded) {
    return substitute(f,x,v,IN_SUM|(guarded?GUARDED:0));
}
E cas_guarded_subst(E f,E x,E v) {
    return substitute(f,x,v,true);
}
#endif

static E calc(int k,E a,E b) {
    if(op(a)==REAL || op(b)==REAL)
        return real(apply(k,scalar(a),scalar(b)));
#ifdef CAS_GIII
    if(op(a)==WIDE || op(b)==WIDE) {
        int64_t x=num64(a),y=num64(b),v=0;
        bool integral=(op(a)==WIDE || den(a)==1) && (op(b)==WIDE || den(b)==1);
        if(integral) {
            if(k==ADD && !__builtin_add_overflow(x,y,&v)) return integer64(v);
            if(k==SUB && !__builtin_sub_overflow(x,y,&v)) return integer64(v);
            if(k==MUL && !__builtin_mul_overflow(x,y,&v)) return integer64(v);
            if(k==DIV) return rational64(x,y);
        }
        if(!integral && (k==MUL || (k==DIV && op(a)==WIDE))) {
            E frac=op(a)==WIDE?b:a;
            int64_t u=op(a)==WIDE?x:y;
            int64_t r=k==DIV?den(frac):num(frac),s=k==DIV?num(frac):den(frac);
            if(s<0) { s=-s; r=-r; }
            if(!r) return integer(0);
            int64_t g=s,h=u%s;
            if(h<0) h=-h;
            while(h) { int64_t t=g%h; g=h; h=t; }
            if(!__builtin_mul_overflow(u/g,r,&v) && v!=INT64_MIN) return rational64(v,s/g);
        }
        return real(apply(k,scalar(a),scalar(b)));
    }
#endif
    int64_t p=num(a),q=den(a),r=num(b),s=den(b);
    if(k==ADD) return rational64(p*s+q*r,q*s);
    if(k==SUB) return rational64(p*s-q*r,q*s);
    if(k==MUL) return rational64(p*r,q*s);
    return rational64(p*s,q*r);
}
E neg(E a) {
#ifdef CAS_GIII
    if(op(a)==WIDE) return integer64(-num64(a));
    if(op(a)==MUL && op(right(a))==WIDE && cas_long_integer712(a)) return node(NEG,a,0);
#endif
    if(op(a)==NUM) return rational64(-(int64_t)num(a),den(a));
    if(op(a)==REAL) return real(-scalar(a));
    if(op(a)==NEG) return left(a);
    if(op(a)==LIST) return mat_binary(MUL,integer(-1),a);
    if(op(a)==MUL && number(left(a))) return mul(neg(left(a)),right(a));
    return node(NEG,a,0);
}
#ifdef CAS_GIII
static bool large_integer(E a) {
    return op(a)==BIGLIT || op(a)==WIDE || ((op(a)==MUL || op(a)==ADD) && cas_long_integer712(a));
}
static bool wide_fraction(E a) {
    if(op(a)!=DIV) return false;
    E b=right(a),n=left(a);
    return (integral(n) || large_integer(n)) &&
           ((integral(b) && num64(b)>0) || (!integral(b) && large_integer(b)));
}
/* The derivative and coefficient collector bypass binary(). Preserve
   the same exact result as an explicit arithmetic operation. */
static E coefficient(int k,E a,E b) {
    if(number(a) && number(b)) {
        E y=calc(k,a,b);
        if(op(y)!=REAL || op(a)==REAL || op(b)==REAL) return y;
        E q=lit_combine733(k,a,b);
        return q?q:y;
    }
    E q=lit_combine733(k,a,b);
    return q?q:node(k,a,b);
}
#else
#define coefficient calc
#endif
static E split(E a,E *base) {
    if(op(a)==MUL && number(left(a))) { *base=right(a); return left(a); }
#ifdef CAS_GIII
    if(op(a)==MUL && wide_fraction(left(a))) { *base=right(a);return left(a); }
    if(op(a)==DIV && !number(left(a))) {
        E d=right(a);
        if(large_integer(d)) { *base=left(a);return node(DIV,integer(1),d); }
        if(cas_exact_den(d)==1 && num(d)>0 &&
           (op(left(a))==VAR || op(left(a))==POW)) {
            *base=left(a);return rat(1,num(d));
        }
    }
#endif
    if(op(a)==NEG) { *base=left(a); return integer(-1); }
    *base=a;
    return integer(1);
}
/* Shared expression constructors. Keep the original arithmetic order. */
E cas_scale(int n,E a) { return mul(integer(n),a); }
E cas_pow_int(E a,int n) { return power(a,integer(n)); }
E cas_add_mul(E a,E b,E c) { return add(a,mul(b,c)); }
E cas_sub_mul(E a,E b,E c) { return sub(a,mul(b,c)); }
E cas_log_abs(E a) { return unary(LOG,unary(ABS,a)); }
E cas_pi(void) { return node(PI,0,0); }
E add(E a,E b) {
    tick();
#ifdef CAS_GIII
    fold_factorials(&a,&b);
#endif
    if(op(a)==LIST || op(b)==LIST) return mat_binary(ADD,a,b);
    if(number(a)&&number(b)) return calc(ADD,a,b);
#ifdef CAS_GIII
    if(op(a)==BIGLIT || op(b)==BIGLIT) {
        E v=lit_combine733(ADD,a,b);
        if(v) return v;
    }
#endif
    if(zero(a)) return b;
    if(zero(b)) return a;
    if(op(b)==NEG) return sub(a,left(b));
    if(op(a)==NEG) return sub(b,left(a));
    if(number(b) && scalar(b)<0) return sub(a,neg(b));
    E x,y,p=split(a,&x),q=split(b,&y);
    if(x==y) return mul(coefficient(ADD,p,q),x);
    if(number(q) && scalar(q)<0) return sub(a,neg(b));
    if(number(b) && (op(a)==ADD || op(a)==SUB) && number(right(a)))
        return add(left(a),coefficient(op(a),b,right(a)));
    return node(ADD,a,b);
}
E sub(E a,E b) {
    tick();
#ifdef CAS_GIII
    fold_factorials(&a,&b);
#endif
    if(op(a)==LIST || op(b)==LIST) return mat_binary(SUB,a,b);
    if(number(a)&&number(b)) return calc(SUB,a,b);
#ifdef CAS_GIII
    if(op(a)==BIGLIT || op(b)==BIGLIT) {
        E v=lit_combine733(SUB,a,b);
        if(v) return v;
    }
#endif
    if(a==b) return integer(0);
    if(op(a)==ADD && left(a)==b) return right(a);
    if(op(a)==ADD && right(a)==b) return left(a);
    if(op(a)==SUB && left(a)==b) return neg(right(a));
    if(zero(b)) return a;
    if(zero(a)) return neg(b);
    if(op(b)==NEG) return add(a,left(b));
    if(number(b)&&scalar(b)<0) return add(a,neg(b));
    E x,y,p=split(a,&x),q=split(b,&y);
    if(x==y) return mul(coefficient(SUB,p,q),x);
    if(number(q) && scalar(q)<0) return add(a,neg(b));
    if(number(b) && (op(a)==ADD||op(a)==SUB) && number(right(a)))
        return add(left(a),coefficient(op(a),neg(b),right(a)));
    return node(SUB,a,b);
}
E mul(E a,E b) {
    tick();
#ifdef CAS_GIII
    fold_factorials(&a,&b);
#endif
    if(op(a)==LIST || op(b)==LIST) return mat_binary(MUL,a,b);
#ifdef CAS_GIII
    if(op(a)==DIRAC || op(b)==DIRAC) {
        E d=op(a)==DIRAC?a:b,u=op(a)==DIRAC?b:a;
        /* u delta^(n)(u) = -n delta^(n-1)(u). */
        if(u==left(d)) {
            E n=right(d);
            return isint(n,0)?n:mul(neg(n),node(DIRAC,u,sub(n,integer(1))));
        }
        if(op(u)==STEP && (left(u)==left(d) || left(u)==neg(left(d))))
            return fail("Delta weight");
    }
#endif
    if(number(a)&&number(b)) return calc(MUL,a,b);
#ifdef CAS_GIII
    if(op(a)==BIGLIT || op(b)==BIGLIT) {
        E v=lit_combine733(MUL,a,b);
        if(v) return v;
    }
#endif
#ifdef CAS_GIII
    if((op(a)==DIV && number(b)) || (op(b)==DIV && number(a))) {
        E c=lit_combine733(MUL,a,b);
        if(c) return c;
    }
#endif
    if(zero(a)||zero(b)) return integer(0);
    if(isint(a,1)) return b;
    if(isint(b,1)) return a;
    if(isint(a,-1)) return neg(b);
    if(isint(b,-1)) return neg(a);
    if(op(a)==NEG) return neg(mul(left(a),b));
    if(op(b)==NEG) return neg(mul(a,left(b)));
#ifdef CAS_GIII
    /* A multiple of 10^16 can be an integer written using several
       nodes. Never reassociate its internal limbs as scalar factors. */
    if((op(a)==MUL && op(right(a))==WIDE && cas_long_integer712(a)) ||
       (op(b)==MUL && op(right(b))==WIDE && cas_long_integer712(b))) {
        E t=lit_combine733(MUL,a,b);
        if(t) return t;
        return number(b)?node(MUL,b,a):node(MUL,a,b);
    }
#endif
    if(number(b)) return mul(b,a);
#ifdef CAS_GIII
    if(op(b)==MUL && (number(a) || op(a)==DIV) && wide_fraction(left(b))) {
        E c=lit_combine733(MUL,a,left(b));
        if(c) return mul(c,right(b));
    }
#endif
    if(op(b)==MUL && number(left(b))) {
#ifdef CAS_GIII
        if(op(a)==DIV) {
            E v=lit_combine733(MUL,a,left(b));
            if(v) return mul(v,right(b));
        }
#endif
        if(number(a)) return mul(coefficient(MUL,a,left(b)),right(b));
        return mul(left(b),mul(a,right(b)));
    }
    if(op(a)==MUL && number(left(a))) return mul(left(a),mul(right(a),b));
    if(a==b) return power(a,integer(2));
    if(op(a)==DIV && right(a)==b) return left(a);
    if(op(b)==DIV && right(b)==a) return left(b);
    if(op(a)==POW && left(a)==b) return power(b,add(right(a),integer(1)));
    if(op(b)==POW && left(b)==a) return power(a,add(right(b),integer(1)));
    if(op(a)==POW && op(b)==POW && left(a)==left(b))
        return power(left(a),add(right(a),right(b)));
    if(op(a)==SQRT && op(b)==SQRT && number(left(a)) && number(left(b)))
        return unary(SQRT,mul(left(a),left(b)));
    return node(MUL,a,b);
}
E divide(E a,E b) {
    tick();
#ifdef CAS_GIII
    if(op(a)==FACT && op(b)==FACT && op(left(a))==NUM && op(left(b))==NUM) {
        int n=num(left(a)),m=num(left(b));
        int lo=n<m?n:m,hi=n<m?m:n;
        int64_t product=1;
        if(hi-lo<=20) {
            for(int64_t i=(int64_t)lo+1;i<=hi;i++) {
                if(product>INT64_MAX/i) { product=0; break; }
                product*=i;
            }
            if(product) {
                E v=integer64(product);
                if(n>=m) return v;
                return product<=INT32_MAX?rat(1,(int)product):node(DIV,integer(1),v);
            }
        }
    }
#endif
    if(zero(b)) return fail("Divide by zero");
    if(op(a)==LIST || op(b)==LIST) return mat_binary(DIV,a,b);
    if(number(a)&&number(b)) return calc(DIV,a,b);
#ifdef CAS_GIII
    if(op(a)==BIGLIT || op(b)==BIGLIT) {
        E v=lit_combine733(DIV,a,b);
        if(v) return v;
    }
#endif
    if(zero(a) || isint(b,1)) return a;
    if(a==b) return integer(1);
#ifdef CAS_GIII
    /* Cancel common nonzero radical factors in half-integer Gamma
       ratios. Do not drop a parameter that could vanish. */
    if(op(b)==MUL && cas_exact_num(left(b)) && op(right(b))==SQRT &&
       (right(b)==a || (op(a)==MUL && right(a)==right(b) && op(left(a))==NUM)) &&
       cas_strict_sign(left(right(b)))>0)
        return divide(a==right(b)?integer(1):left(a),left(b));
    if(op(b)==PI && op(a)==DIV && left(a)==b && op(right(a))==NUM && cas_degrees())
        return divide(integer(1),right(a));
#endif
#ifdef CAS_GIII
    if(op(a)==MUL && (number(left(a)) || wide_fraction(left(a))) &&
       (op(b)==WIDE || (!number(b) && large_integer(b)))) {
        E v=lit_combine733(DIV,left(a),b);
        if(v) return mul(v,right(a));
    }
#endif
    if(op(a)==NEG) return neg(divide(left(a),b));
    if(op(b)==NEG) return neg(divide(a,left(b)));
    if(number(b)) {
        if(scalar(b)<0) return neg(divide(a,neg(b)));
        if(op(a)==MUL && number(left(a))) return mul(coefficient(DIV,left(a),b),right(a));
        if(op(a)==DIV && number(right(a))) return divide(left(a),mul(right(a),b));
        if(cas_exact_den(b)>1) return mul(rat(den(b),num(b)),a);
    }
    if(op(a)==MUL) {
        if(left(a)==b) return right(a);
        if(right(a)==b) return left(a);
    }
    if(op(a)==POW && left(a)==b) return power(b,sub(right(a),integer(1)));
    if(op(b)==POW && cas_exact_den(right(b))==1 && num(right(b))>1) {
        if(left(b)==a) return divide(integer(1),power(a,integer(num(right(b))-1)));
        if(op(a)==MUL && right(a)==left(b))
            return divide(left(a),power(left(b),integer(num(right(b))-1)));
    }
    if(op(b)==DIV) return divide(mul(a,right(b)),left(b));
    if(op(b)==SQRT && number(left(b))) return divide(mul(a,b),left(b));
    return node(DIV,a,b);
}
/* Return -1 for a non-power. Test with bounded integers to avoid
   deciding exact algebraic identities from rounded floating roots. */
static int perfect_odd_root(int n,int d) {
    if(n<=1) return n;
    if(d>30) return -1;
    int l=2,r=n<1291?n:1291;
    while(l<=r) {
        int m=(l+r)/2;
        int64_t p=1;
        for(int i=0;i<d && p<=n;i++) p*=m;
        if(p==n) return m;
        if(p>n) r=m-1;
        else l=m+1;
    }
    return -1;
}
E power(E a,E b) {
    tick();
#ifdef CAS_GIII
    if(op(b)==LIST) return fail("Need scalar");
#endif
    if(op(a)==LIST) return mat_binary(POW,a,b);
    if(isint(b,1)) return a;
    if(isint(a,1)) return integer(1);
    if(zero(b)) return integer(1);
    if(zero(a) && number(b) && scalar(b)>0) return integer(0);
    if(zero(a) && number(b) && scalar(b)<0) return fail("Divide by zero");
    if(op(b)==NUM && den(b)==1) {
        int n=num(b);
        if(op(a)==EXP) return unary(EXP,mul(b,left(a)));
        if(op(a)==IMAG) {
            int j=(n%4+4)%4;
            return j==0?integer(1):j==1?a:j==2?integer(-1):neg(a);
        }
        if(op(a)==NEG) {
            E r=power(left(a),b);
            return n%2?neg(r):r;
        }
        if(op(a)==SQRT && n%2==0) return power(left(a),integer(n/2));
        if(op(a)==POW && op(right(a))==NUM) return power(left(a),mul(right(a),b));
#ifdef CAS_GIII
        if(op(a)==DIV && !contains_kind(a,VAR)) {
            E q=lit_power733(a,n);
            if(q) return q;
        }
        /* An exact power outside the integer range can still cancel or
           identify a zero of a product. Do not silently round it. */
        if(n>0 && n<=62 && (op(a)==WIDE || (op(a)==NUM && den(a)==1))) {
            int64_t base=num64(a),v=1;
            while(n) {
                if((n&1) && __builtin_mul_overflow(v,base,&v)) return node(POW,a,b);
                if((n>>=1) && __builtin_mul_overflow(base,base,&base)) return node(POW,a,b);
            }
            return v==INT64_MIN?node(POW,a,b):integer64(v);
        }
        if((op(a)==NUM || op(a)==WIDE) && n>=-30 && n<=62) {
#else
        if(op(a)==NUM && n>=-30 && n<=30) {
#endif
#ifdef CAS_GIII
            E original=a;
#endif
            if(n<0) { a=divide(integer(1),a); n=-n; }
            E p=integer(1);
            while(n) {
                if(n&1) p=calc(MUL,p,a);
                if(n>>=1) a=calc(MUL,a,a);
#ifdef CAS_GIII
                if(op(p)==REAL || op(a)==REAL) return node(POW,original,b);
#endif
            }
            return p;
        }
    }
    if(op(b)==NUM && num(b)==1 && den(b)==2) return unary(SQRT,a);
#ifdef CAS_GIII
    if(op(a)!=NUM && op(b)==NUM && den(b)>2) {
        E r=lit_root734(a,den(b));
        if(r) return power(r,integer(num(b)));
    }
#endif
    if(op(a)==NUM && op(b)==NUM && den(b)>1 && den(b)%2 && num(a)!=INT32_MIN) {
        int n=num(a),d=den(b);
        int p=perfect_odd_root(n<0?-n:n,d),q=perfect_odd_root(den(a),d);
        if(p>=0 && q>0) return power(rat(n<0?-p:p,q),integer(num(b)));
    }
    if(op(a)==REAL && scalar(a)<0 && op(b)==NUM && den(b)%2 && den(b)>1) {
        double v=pow(-scalar(a),scalar(b));
        return real(num(b)%2?-v:v);
    }
    if(number(a)&&number(b) && (op(a)==REAL || op(b)==REAL))
        return real(apply(POW,scalar(a),scalar(b)));
    if(op(a)==EULER) return unary(EXP,b);
    return node(POW,a,b);
}
static E radical(E x) {
    if(num(x)<0) return mul(node(IMAG,0,0),unary(SQRT,neg(x)));
    int n=num(x),d=den(x),p=1,q=1;
    if(!n) return x;
    for(int i=2;i<=n/i || i<=d/i;i+=(i==2?1:2)) {
        if(!(i&511) || (i&511)==1) tick();
        while(n%(i*i)==0) { n/=i*i; p*=i; }
        while(d%(i*i)==0) { d/=i*i; q*=i; }
    }
    if(n==1 && d==1) return rat(p,q);
    E r=node(SQRT,rat(n,d),0);
    return p==1&&q==1 ? r : mul(rat(p,q),r);
}
/* Exact values at common rational multiples of pi, in twelfths. */
static E pi_ratio(E a) {
    if(op(a)==PI) return integer(1);
    if(op(a)==NEG) { E t=pi_ratio(left(a)); return t?neg(t):0; }
    if(op(a)==MUL && op(left(a))==NUM) {
        E t=pi_ratio(right(a)); return t?mul(t,left(a)):0;
    }
    if(op(a)==DIV && op(right(a))==NUM) {
        E t=pi_ratio(left(a)); return t?divide(t,right(a)):0;
    }
    return 0;
}
static E sine12(int j) {
    j=(j%24+24)%24;
    if(j>12) return neg(sine12(j-12));
    if(j>6) j=12-j;
    if(j==0 || j==6) return integer(j==6);
    if(j==2) return rat(1,2);
    if(j==3 || j==4) return mul(rat(1,2),unary(SQRT,integer(j-1)));
    E a=unary(SQRT,integer(6)),b=unary(SQRT,integer(2));
    return divide(j==1?sub(a,b):add(a,b),integer(4));
}
#ifdef CAS_GIII
/* Keep infinities distinct from overflowing approximations.  Test direct
   values before finite-field identities such as a/a and a-a can fire.
   Symbolic limits still analyse the whole expression and its rates. */
static int inf_sign(E a) {
    return op(a)==INF?1:op(a)==NEG && op(left(a))==INF?-1:0;
}
static E signed_inf(int s) {
    E p=node(INF,0,0);
    return s>0?p:neg(p);
}
/* Keep inverse values exact through substitution in either
   angle mode. The internal value is always in radians. */
E cas_inverse_angle727(int k,E a) {
    int n=0;
    if(op(a)==NUM) {
        if(k!=ATAN && den(a)==2 && (num(a)==1 || num(a)==-1))
            n=2*num(a);
    } else {
        bool negated=op(a)==NEG;
        if(negated) a=left(a);
        E scale=integer(1);
        if(op(a)==DIV && op(right(a))==NUM && !isint(right(a),0)) {
            scale=divide(scale,right(a)); a=left(a);
        } else if(op(a)==MUL && op(left(a))==NUM) {
            scale=left(a); a=right(a);
        }
        if(op(a)!=SQRT || op(scale)!=NUM) return 0;
        if(num(scale)==-1) negated=!negated;
        else if(num(scale)!=1) return 0;
        if(k==ATAN && isint(left(a),3))
            n=den(scale)==1?4:den(scale)==3?2:0;
        if(k!=ATAN && den(scale)==2)
            n=isint(left(a),2)?3:isint(left(a),3)?4:0;
        if(negated) n=-n;
    }
    if(!n) return 0;
    if(k==ACOS) n=6-n;
    if(n && !(12%n)) {
        E v=divide(cas_pi(),integer(12/(n<0?-n:n)));
        return n<0?neg(v):v;
    }
    return mul(rat(n,12),cas_pi());
}
static E inf_function(int k,int sign) {
    switch(k) {
    case NEG:return signed_inf(-sign);
    case COSH:case ABS:return signed_inf(1);
    case SINH:case ERFI_FN:return signed_inf(sign);
    case EXP:case EINT:return sign>0?signed_inf(1):integer(0);
    case LOG:case SQRT:case GAMMA_FN:
        if(sign>0) return signed_inf(1);
        break;
    case FRESNEL_C:case FRESNEL_S:return rat(sign,2);
    case ATAN:case SINT:return divide(cas_pi(),integer(2*sign));
    case ERF_FN:case TANH:return integer(sign);
    case CINT:return integer(0);
    case ZETA_FN:if(sign>0) return integer(1); break;
    }
    return fail("Infinity domain");
}
static bool large_pair(E e,int64_t *p,int64_t *q);
static int finite_sign(E a) {
    int64_t p,q;
    if(large_pair(a,&p,&q)) return (p>0)-(p<0);
    if(number(a)) return (scalar(a)>0)-(scalar(a)<0);
    if(op(a)==EULERG || (op(a)==FACT && op(left(a))==NUM)) return 1;
    int s=cas_strict_sign(a);
    if(!s) fail("Need real sign");
    return s;
}
/* A displayed pair of integers may exceed the NUM numerator range.
   Read its reduced parity from integers, including ratios close to 1. */
static bool large_pair(E e,int64_t *p,int64_t *q) {
    bool negative=op(e)==NEG;
    if(negative) e=left(e);
    if(op(e)!=DIV) return false;
    E a=left(e),b=right(e);
    if((op(a)!=WIDE && cas_exact_den(a)!=1) ||
       (op(b)!=WIDE && cas_exact_den(b)!=1) || !num64(b)) return false;
    int64_t u=num64(a),v=num64(b);
    if(v<0) { u=-u;v=-v; }
    int64_t g=v,h=(u<0?-u:u)%v;
    while(h) { int64_t t=g%h;g=h;h=t; }
    *p=(negative?-u:u)/g; *q=v/g;
    return true;
}
static E inf_binary(int k,E a,E b,int u,int v) {
    if(k>=EQ && k<=NE) {
        int64_t p,q;
        if(!u && !number(a) && !large_pair(a,&p,&q) && !cas_strict_sign(a)) return node(k,a,b);
        if(!v && !number(b) && !large_pair(b,&p,&q) && !cas_strict_sign(b)) return node(k,a,b);
        return integer(apply(k,u,v));
    }
    int s=u?u:finite_sign(a),t=v?v:finite_sign(b);
    if(k==ADD || k==SUB) {
        if(k==SUB) v=-v;
        if(u+v) return signed_inf(u+v);
    } else if(k==MUL) {
        if(s && t) return signed_inf(s*t);
    } else if(k==DIV) {
        if(!t) return fail("Divide by zero");
        if(!u) return integer(0);
        if(!v) return signed_inf(s*t);
    } else if(k==POW) {
        if(v) {
            if(s<0) return fail("Infinity domain");
            if(!s && v<0) return fail("Divide by zero");
            /* Compare the positive base with one, exactly. */
            int64_t p,q;
            int cmp=u?1:large_pair(a,&p,&q)?(p>q)-(p<q):op(a)==EXP?finite_sign(left(a)):
                finite_sign(sub(op(a)==SQRT?left(a):a,integer(1)));
            if(cmp) return cmp*v>0?signed_inf(1):integer(0);
        } else if(t) {
            int sign=1;
            if(u<0) {
                int64_t p,q;
                if(large_pair(b,&p,&q)) {
                    if(!(q%2)) return fail("Infinity domain");
                    if(p%2) sign=-1;
                } else if(op(b)==REAL) {
                    double y=scalar(b);
                    if(fabs(y)>=0x1p53 || floor(y)!=y) return fail("Infinity domain");
                    if((int64_t)y%2) sign=-1;
                } else {
                    if(op(b)!=WIDE && (op(b)!=NUM || !(den(b)%2)))
                        return fail("Infinity domain");
                    if(num64(b)%2) sign=-1;
                }
            }
            return t<0?integer(0):signed_inf(sign);
        }
    }
    return fail("Indeterminate");
}
#endif
E unary(int k,E a) {
    tick();
#ifdef CAS_GIII
    if(op(a)==SOLUTION_TABLE) return fail("Select a solution");
    if(k!=NEG && op(a)==LIST) return fail("Need scalar");
    if(k!=NEG && cas_has_signal(a) && contains_kind(a,DIRAC))
        return fail("Delta nonlinear");
    int sign=inf_sign(a);
    if(sign) return inf_function(k,sign);
    if(k>=ERF_FN && k<=ZETA_FN) return special_apply(k,a);
    if(k>=CONJ_FN && k<=IM_FN) return cas_part79(k,a);
#endif
    if(k==NEG) return neg(a);
    if(k==FACT && number(a)) {
        double v=scalar(a);
#ifdef CAS_GIII
        if(v<0 || v!=floor(v)) return fail("Need nonnegative integer");
        /* From 100 onwards each factor adds at least two decimal digits. */
        if(v>CAS_OUTPUT/2+99) return fail("Output limit");
#else
        if(v<0||v>170||v!=floor(v)) return fail("Factorial: 0..170");
#endif
        if(v<=12) return integer((int)apply(FACT,v,0));
    }
    if(k==SQRT && op(a)==NUM) return radical(a);
#ifdef CAS_GIII
    if(k==SQRT) {
        E y=lit_root734(a,2);
        if(y) return y;
    }
#endif
    if(k==ABS && number(a)) return scalar(a)<0?neg(a):a;
#ifdef CAS_GIII
    if(k==ABS && large_integer(a)) return a;
#endif
#ifdef CAS_GIII
    /* Real-axis identities |exp z|=exp z, sqrt(z^2)=|z| and
       log(exp z)=z all lose the branch for complex z. */
    if((((k==ABS || k==LOG) && op(a)==EXP) ||
        (k==SQRT && op(a)==POW && isint(right(a),2))) && contains_kind(a,IMAG))
        return node(k,a,0);
#endif
    if(k==ABS && (op(a)==PI || op(a)==EULER || op(a)==ABS || op(a)==EXP)) return a;
    if(k==ABS && op(a)==NEG) return unary(ABS,left(a));
    if(k==SQRT && op(a)==POW && isint(right(a),2)) return unary(ABS,left(a));
    if(k==LOG && (op(a)==EULER || op(a)==EXP))
        return op(a)==EULER?integer(1):left(a);
    if(k==LOG && isint(a,1)) return integer(0);
    if(k==EXP && op(a)==LOG) return left(a);
    if(k==EXP && isint(a,1)) return node(EULER,0,0);
    if(k>=ASIN && k<=ATAN && (isint(a,1)||isint(a,-1))) {
        E p=cas_pi();
        if(k==ACOS) return num(a)>0?integer(0):p;
        return divide(p,integer(num(a)*(k==ATAN?4:2)));
    }
    if(zero(a)) {
        if(k==COS || k==COSH || k==EXP) return integer(1);
        if(k==SIN || k==TAN || k==ASIN || k==ATAN || k==SINH || k==TANH)
            return integer(0);
        if(k==ACOS) return divide(cas_pi(),integer(2));
    }
#ifdef CAS_GIII
    if(k>=ASIN && k<=ATAN) {
        E r=cas_inverse_angle727(k,a);
        if(r) return r;
    }
#endif
    if(k>=SIN && k<=TAN) {
        E t=pi_ratio(a);
        if(t && op(t)==NUM && 12%den(t)==0) {
            int j=(num(t)%24)*(12/den(t));
            if(k==SIN) return sine12(j);
            if(k==COS) return sine12(j+6);
            j=(j%12+12)%12;
#ifdef CAS_GIII
            if((j==3 || j==9) && cas_degrees()) return integer(j==3?1:-1);
#endif
            if(j==2||j==4||j==8||j==10) {
                E r=unary(SQRT,integer(3));
                if(j==2||j==10) r=divide(r,integer(3));
                return j>6?neg(r):r;
            }
            return divide(sine12(j),sine12(j+6));
        }
        if(op(a)==NEG) {
            E z=unary(k,left(a));
            return k==COS?z:neg(z);
        }
    }
    if(op(a)==REAL && k!=FACT) return real(apply(k,scalar(a),0));
    return node(k,a,0);
}
#ifdef CAS_GIII
/* Compare the values, but return an original operand, including its
   exact radical or fraction. A free letter or an undecidable near tie
   stays an operation that substitution can evaluate later. */
static E extremum(int k,E a,E b) {
    if(!cas_scalar_input(a) || !cas_scalar_input(b)) return fail("Need scalar");
    if((cas_has_signal(a) && contains_kind(a,DIRAC)) ||
       (cas_has_signal(b) && contains_kind(b,DIRAC))) return fail("Delta nonlinear");
    int sa=inf_sign(a),sb=inf_sign(b);
    if(!sa && !sb && (op(a)!=NUM || op(b)!=NUM)) {
        int cmp=lit_order739(a,b);
        if(cmp!=2) return !cmp || (k==MIN_FN)==(cmp<0)?a:b;
    }
    bool x=contains_kind(a,VAR),y=contains_kind(b,VAR);
    double u=x?0:numeric(a,0,0),v=y?0:numeric(b,0,0);
    if((!sa && !isfinite(u)) || (!sb && !isfinite(v)) ||
       (x && contains_kind(a,IMAG)) || (y && contains_kind(b,IMAG)))
        return fail("Need real scalar");
    if(a==b) return a;
    int cmp;
    if(sa || sb) {
        cmp=sa-sb;
        /* Absorbing infinity cannot erase a hole in a variable term. */
        E r=(k==MIN_FN)==(cmp<0)?a:b;
        if(inf_sign(r) && ((x && op(a)!=VAR) || (y && op(b)!=VAR))) return node(k,a,b);
        return r;
    }
    if(x || y) return node(k,a,b);
    if((op(a)==NUM || op(a)==WIDE) && (op(b)==NUM || op(b)==WIDE) &&
       (op(a)==WIDE || op(b)==WIDE)) {
        /* Every WIDE lies outside the range of any NUM numerator. */
        cmp=num64(a)<num64(b)?-1:1;
    } else {
        extern int risch_cut_compare(E,E);
        cmp=risch_cut_compare(a,b);
        if(cmp==2) {
            if(!number(a) || !number(b)) {
                if(fabs(u-v)<=1e-13*fmax(fabs(u),fabs(v))) return node(k,a,b);
            } else if(u==v && (op(a)==WIDE || op(b)==WIDE)) {
                if(u>=0x1p63) return op(a)==WIDE?(k==MIN_FN?a:b):(k==MIN_FN?b:a);
                int64_t i=op(a)==WIDE?num64(a):(int64_t)u;
                int64_t j=op(b)==WIDE?num64(b):(int64_t)v;
                return (k==MIN_FN)==(i<j)?a:b;
            }
            cmp=(u>v)-(u<v);
        }
    }
    return !cmp || (k==MIN_FN)==(cmp<0)?a:b;
}
#endif
E binary(int k,E a,E b) {
#ifdef CAS_GIII
    if(k==PSI720) return cas_psi720(a,b);
    if(k==SUBSCRIPT) return cas_pick(a,b,false);
    if(op(a)==SOLUTION_TABLE || op(b)==SOLUTION_TABLE) return fail("Select a solution");
    if(k==GAMMA_STAR){
        if(contains_kind(a,INF) || contains_kind(b,INF) || contains_kind(a,IMAG) ||
           contains_kind(b,IMAG) || numeric(a,0,0)<=0) return fail("Need positive order");
        if(zero(b) && numeric(a,0,0)>0)
            return divide(integer(1),unary(GAMMA_FN,add(a,integer(1))));
        if(isint(a,1) && !contains_kind(b,VAR) && numeric(b,0,0)!=0)
            return divide(sub(integer(1),unary(EXP,neg(b))),b);
        if(a==rat(1,2) && !contains_kind(b,VAR)){
            double t=numeric(b,0,0);
            if(t>0 || t<0){
                E u=unary(SQRT,t>0?b:neg(b));
                return divide(unary(t>0?ERF_FN:ERFI_FN,u),u);
            }
        }
        return node(k,a,b);
    }
    if(k==GAMMA_UPPER){
        if(op(b)==INF) return integer(0);
        if(contains_kind(a,INF) || contains_kind(a,IMAG) || contains_kind(b,IMAG) ||
           numeric(b,0,0)<0) return fail("Need real interval");
        if(zero(b)) {
            double s=numeric(a,0,0);
            if(s<=0) return node(INF,0,0);
            if(s>0) return unary(GAMMA_FN,a);
        }
        if(isint(a,1) && numeric(b,0,0)>=0) return unary(EXP,neg(b));
        return node(k,a,b);
    }
    if(k==MIN_FN || k==MAX_FN) return extremum(k,a,b);
    if(k>=EQ && k<=NE && (op(a)==LIST || op(b)==LIST)) return fail("Need scalar");
    int u=inf_sign(a),v=inf_sign(b);
    if(u || v) return inf_binary(k,a,b,u,v);
#endif
#ifdef CAS_GIII
    if(k>=MUL && k<=POW && (cas_has_signal(a) || cas_has_signal(b)))
        cas_signal_check(k,a,b);
#endif
#ifdef CAS_GIII
    if(k==POW && cas_exact_den(b)==1 && (cas_exact_den(a)>1 ||
       large_integer(a))) {
        E r=power(a,b);
        if(op(r)!=POW) return r;
        E v=lit_power733(a,num(b));
        return v?v:r;
    }
    /* Numeric leaves in an input, a copied answer or an at() call
       may already occupy two integer slots. Cross-cancel before
       allowing the generic symbolic rules to split such a quotient. */
    if(k>=ADD && k<=DIV) {
        if(op(a)==NUM && op(b)==NUM) {
            tick();
            E c=calc(k,a,b);
            if(op(c)!=REAL) return c;
        }
        if(op(a)==DIV || op(b)==DIV || op(a)==WIDE || op(b)==WIDE ||
           op(a)==BIGLIT || op(b)==BIGLIT ||
           op(a)==NEG || op(b)==NEG || op(a)==MUL || op(b)==MUL ||
           op(a)==ADD || op(b)==ADD || (op(a)==NUM && op(b)==NUM)) {
            E v=lit_combine733(k,a,b);
            if(v) return v;
        }
    }
#endif
    switch(k) {
    case ADD:return add(a,b);
    case SUB:return sub(a,b);
    case MUL:return mul(a,b);
    case DIV:return divide(a,b);
    case POW:return power(a,b);
    default:return node(k,a,b);
    }
}
