/* S<->D is a read-only operation on the last committed expression.
   The ordinary approx() command continues to require numeric values. */
#include "integrate.h"
#ifdef CAS_GIII

/* Only reverse an actual typed decimal. The rounded text of a numerical
   root, integral or approx(...) is not evidence for any exact fraction. */
static E decimal_literal(const char *s) {
    int n=0,d=1,sign=1;
    if(*s=='-') { sign=-1; s++; }
    bool fraction=false;
    for(;*s;s++) {
        if(*s=='.' && !fraction) { fraction=true; continue; }
        if(*s<'0' || *s>'9' || n>(INT32_MAX-(*s-'0'))/10) return 0;
        n=10*n+(*s-'0');
        if(fraction) {
            if(d>INT32_MAX/10) return 0;
            d*=10;
        }
    }
    return d>1?rat(sign*n,d):0;
}
/* Use the leading base-10 limbs for display only. Scaling here keeps
   a huge quotient from appearing as a tiny reciprocal times hundreds
   of digits. The exact numerator and denominator remain in Ans. */
static double leading(E f,int *power) {
    bool negative=op(f)==NEG;
    if(negative) f=left(f);
    if(op(f)==WIDE || cas_exact_den(f)==1) return (negative?-1.:1.)*(double)num64(f);
    E limbs[28];
    int n=cas_chunks712(f,limbs);
    if(!n) return NAN;
    double x=(double)cas_chunk_value(f,limbs,--n);
    if(n) x+=(double)cas_chunk_value(f,limbs,n-1)*1e-16;
    *power=16*n;
    return negative?-x:x;
}
static E scientific_ratio(E f) {
    int a=0,b=0;
    double x=leading(left(f),&a),y=leading(right(f),&b);
    if(!isfinite(x) || !isfinite(y) || !x || !y) return 0;
    double v=x/y;
    int d=a-b;
    while(fabs(v)>=10) { v/=10; d++; }
    while(fabs(v)<1) { v*=10; d--; }
    if(d<308 && d>-308) return 0;
    return node(MUL,real(v),node(POW,integer(10),integer(d)));
}
static E decimal_form(E f) {
    tick();
    int k=op(f);
    if(k==LIST) {
        int n=length(f),mem=scratch_mark();
        E *v=scratch(n*sizeof *v);
        for(int i=0;i<n;i++,f=right(f)) v[i]=decimal_form(left(f));
        E rows=list(v,n);
        scratch_release(mem);
        return rows;
    }
    if(k==SOLUTION_TABLE || k==REAL || k==VAR || k==IMAG || k==INF || k==DIRAC || k==STEP ||
       (k==NUM && den(f)==1)) return f;
    E value=cas_has_signal(f)?0:cas_numeric_scalar(f);
    if(value) return value;
    if(k==DIV) {
        E large=scientific_ratio(f);
        if(large) return large;
    }
    if(k==ROOTSUM) {
        extern E cas_decimal_trace71(E);
        return cas_decimal_trace71(f);
    }
    E a=left(f),b=right(f);
    /* Keep symbolic exponents, conditions, distribution supports,
       bound variables and algebraic descriptors exact. Don't split
       a principal-part sum that failed its joint error estimate. */
    if(k==SUB && op(a)==POLE_TRACE) return f;
    if(k==FINITE_SUM) {
        /* Convert constants in the summand only. The index and both
           endpoints still denote the same integer sequence. */
        E y=decimal_form(a);
        return y==a?f:node(k,y,b);
    }
    if(k==PIECE) return node(k,a,node(PAIR,decimal_form(left(b)),decimal_form(right(b))));
    if(k==NEG || (k>=SIN && k<=ABS) || (k>=ERF_FN && k<=ZETA_FN))
        return node(k,decimal_form(a),0);
    if(k==MIN_FN || k==MAX_FN) return node(k,decimal_form(a),decimal_form(b));
    if(k<ADD || k>POW) return f;
    a=decimal_form(a);
    if(k!=POW) b=decimal_form(b);
    /* In x/3, show the coefficient 0.3333333333 instead of leaving
       two untouched integers around a fraction bar. */
    if(k==DIV && (op(b)==NUM || op(b)==REAL) && scalar(b)!=0) {
        double c=1/scalar(b);
        if(isfinite(c) && c) {
            if(op(a)==MUL && (op(left(a))==REAL || op(left(a))==NUM)) {
                c=scalar(left(a))/scalar(b);
                a=right(a);
            }
            if(isfinite(c) && c) return node(MUL,real(c),a);
        }
        return f;
    }
    return node(k,a,b);
}

E cas_other_form(E f,const char *input) {
    if(op(f)==REAL) return decimal_literal(input);
    return decimal_form(f);
}
#endif
