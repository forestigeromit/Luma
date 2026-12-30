/* Real one-sided limits. The local variable x always tends to 0 from
   above. First try a Laurent expansion, then compare asymptotic scales
   for non-meromorphic terms. No sampling or evaluation at infinity. */
#include "qfield.h"
#include "literal733.h"
#include <stdlib.h>

E cas_limit_lead(E f,E x,E *order,bool need_coefficient);

/* c exp(g) x^p L^l (ln L)^m, L = -ln x. If present, g diverges with
   sign dir. A bounded oscillatory factor gives an upper bound only. */
/* SEPARATED means the factor is also bounded away from zero and
   has the sign of c. Its actual limiting value is still unknown. */
enum { ENVELOPE=1, SEPARATED=2 };
typedef struct { E c,p,l,m,g; int8_t dir,rank; uint8_t bounded; } Scale;
static Scale lead(E f,E x,bool strict);
static Scale multiply(Scale a,Scale b,bool divide_by_b,E x);
static Scale fixed_power(Scale u,E b);
static E zero(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool empty(E a) { return isint(a,0) || (op(a)==REAL && !scalar(a)); }
static E unresolved(void) { return fail("Limit unresolved"); }
static E domain(void) { return fail("Limit domain"); }
/* The sign of a residual power decides between zero and infinity.
   Never let an exact rational exponent silently become a double.
   Carry larger reduced fractions as literal integer quotients. */
/* Compare two reduced exact literals without cross-products. */
int cas_limit_fraction710(E a,E b) {
    Rate x,y;
    if(!lit_read733(a,&x) || !lit_read733(b,&y)) return 0;
    int64_t u=lit_gcd733(x.n,x.d),v=lit_gcd733(y.n,y.d);
    return x.n/u==y.n/v && x.d/u==y.d/v?1:-1;
}
static E normalized(E y);
/* Equal symbolic exponents can acquire different parenthesization
   when scales multiply. Cancel identical atoms before deciding the
   sign of a residual power. Only exact reductions justify equality. */
static E symbolic_rate(int k,E a,E b) {
    E c=binary(k,a,b);
    if(k==MUL || (op(c)!=ADD && op(c)!=SUB)) return c;
    int kept=mark();
    E v=normalized(c);
    if(op(v)==NUM) return retain_expr(kept,v);
    rewind_pool(kept);
    if(risch_const_zero68(c)) return zero();
    double u=numeric(a,0,0),w=numeric(b,0,0);
    if(isfinite(u) && isfinite(w) && fabs(k==ADD?u+w:u-w)<=1e-13*fmax(fabs(u),fabs(w)))
        return unresolved();
    return c;
}
static E rate(int k,E a,E b) {
    if(op(a)!=DIV && op(b)!=DIV) {
        E c=symbolic_rate(k,a,b);
        if(op(c)!=REAL) return c;
        if(op(a)==REAL || op(b)==REAL) {
            if(k!=MUL && fabs(scalar(c))<=1e-13*fmax(fabs(scalar(a)),fabs(scalar(b))))
                return unresolved();
            return c;
        }
    }
    Rate u,v;
    if(!lit_read733(a,&u) || !lit_read733(b,&v)) return symbolic_rate(k,a,b);
    E result=lit_eval733(k,u,v);
    return result?result:unresolved();
}
/* For fixed real a and z -> +infinity,
     Gamma(z+a)/Gamma(z) = z^a (1 + a(a-1)/(2z) + O(z^-2)).
   Prove a balanced product at each slope separately, so no Stirling
   powers, exponentials or constant multipliers are silently omitted. */
typedef struct Shift {
    E slope,order,offset,weight;
    struct Shift *next;
} Shift;
static __attribute__((noinline)) E linear(E f,E x,E *b) {
    if(f==x) { *b=zero(); return one(); }
    QFrac t;
    if(polynomial_order(f,x)!=1 || !qf_read(f,x,&t) || t.q.d || t.p.d!=1 ||
       op(t.p.c[0])!=NUM || op(t.p.c[1])!=NUM) return 0;
    *b=t.p.c[0];
    return t.p.c[1];
}
/* A fixed polynomial shift is real and finite for every real
   specialization. No such guarantee holds for a variable divisor. */
static bool fixed_shift(E f,E x) {
    tick();
    int k=op(f);
    if(k==NUM || (k==VAR && f!=x)) return true;
    E a=left(f),b=right(f);
    if(k==NEG || (k==DIV && cas_exact_num(b)) ||
       (k==POW && cas_exact_den(b)==1 && num(b)>0 && num(b)<=16))
        return fixed_shift(a,x);
    return k>=ADD && k<=MUL && fixed_shift(a,x) && fixed_shift(b,x);
}
/* Remove fixed addends even if the parser has rewritten -X+a as
   a-X or the user has entered the shift as several summands. */
static E shifted_linear(E f,E x,E *offset) {
    tick();
    E a=left(f),b=right(f);
    int k=op(f);
    if(k!=ADD && k!=SUB) return linear(f,x,offset);
    bool prefix=fixed_shift(a,x);
    if(!prefix && !fixed_shift(b,x)) return 0;
    E h,d=shifted_linear(prefix?b:a,x,&h);
    if(!d) return 0;
    *offset=prefix?binary(k,a,h):binary(k,h,b);
    if(contains_kind(*offset,REAL)) return 0;
    return prefix && k==SUB?neg(d):d;
}
extern E cas_limcoeff629(E,bool);
static E compact_shift(E f) {
    if(!contains_kind(f,VAR)) return f;
    E v=cas_limcoeff629(f,false);
    return v?v:f;
}
static bool shifts(Shift **list,E f,E x,E m,bool logs,int side) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E u=view_f.x,v=view_f.y;
    if(k==NEG && logs) return shifts(list,u,x,rate(SUB,zero(),m),true,side);
    bool monomial=(k==MUL && op(u)==NUM && v==x) || (k==DIV && u==x && op(v)==NUM);
    if((logs && (k==ADD || k==SUB)) || (!logs && !monomial && (k==MUL || k==DIV)))
        return shifts(list,u,x,m,logs,side) &&
               shifts(list,v,x,(k==DIV || k==SUB)?rate(SUB,zero(),m):m,logs,side);
    if(logs) {
        if(k==LOG) return shifts(list,u,x,m,false,side);
        if(k==MUL && fixed_shift(v,x)) { E w=u; u=v; v=w; }
        if(k==MUL && fixed_shift(u,x)) m=rate(MUL,m,u);
        else if(k==DIV && op(v)==NUM) { m=rate(MUL,m,rat(den(v),num(v))); v=u; }
        else return false;
        return shifts(list,v,x,m,true,side);
    }
    if(k==SQRT || (k==POW && fixed_shift(v,x))) {
        m=rate(MUL,m,k==SQRT?rat(1,2):v);
        return shifts(list,u,x,m,false,side);
    }
    if(isint(f,1)) return true;
    E b,d=linear(k==GAMMA_FN?u:f,x,&b);
    if(!d && k==GAMMA_FN) d=shifted_linear(u,x,&b);
    if(!d || (side>0?num(d)<=0:num(d)>=0) || (k!=GAMMA_FN && !empty(b)))
        return false;
    Shift *s=scratch_try(sizeof *s);
    if(!s) return false;
    *s=(Shift){d,k==GAMMA_FN?rate(MUL,m,b):m,b,k==GAMMA_FN?m:zero(),*list};
    *list=s;
    return true;
}
static bool opposite(E a,E b) {
    Rate l,r;
    return lit_read733(a,&l) && lit_read733(b,&r) && l.d==r.d && l.n==-r.n;
}
static bool balanced(Shift *s) {
    for(Shift *p=s;p;p=p->next) {
        E d=p->slope,n=zero(),h=zero();
        if(!p->order) continue;
        /* Cancel opposite factors before accumulating the remainder.
           Several coprime denominators need never be multiplied. */
        for(Shift *u=p;u;u=u->next) if(u->slope==d && !empty(u->order)) {
            for(Shift *v=u->next;v;v=v->next) {
                tick();
                if(v->slope==d && opposite(u->order,v->order)) {
                    u->order=v->order=zero();
                    break;
                }
            }
        }
        for(Shift *u=p;u;u=u->next) if(u->slope==d) {
            n=rate(ADD,n,u->weight);
            h=rate(ADD,h,u->order);
            u->order=0;
        }
        if(!empty(compact_shift(n)) || !empty(compact_shift(h))) return false;
    }
    return true;
}
static E fraction(int64_t n,int64_t d) {
    if(d==1) return integer64(n);
    if(d<=INT32_MAX && n>=-INT32_MAX && n<=INT32_MAX) return rat((int)n,(int)d);
    return node(DIV,integer64(n),integer64(d));
}
static __attribute__((noinline)) E pack(Rate *v,int count) {
    bool negated=false;
    for(int i=0;i<count;i++) {
        if(!v[i].n) return zero();
        if(v[i].n<0) { negated=!negated; v[i].n=-v[i].n; }
        for(int j=0;j<count;j++) {
            int64_t g=lit_gcd733(v[i].n,v[j].d);
            v[i].n/=g; v[j].d/=g;
        }
    }
    int64_t n=negated?-1:1,d=1;
    E result=0;
    for(int i=0;i<=count;i++) {
        int64_t p,q;
        if(i==count || __builtin_mul_overflow(n,v[i].n,&p) || p==INT64_MIN ||
           __builtin_mul_overflow(d,v[i].d,&q)) {
            E t=fraction(n,d);
            result=result?node(MUL,result,t):t;
            if(i==count) break;
            p=v[i].n; q=v[i].d;
        }
        n=p; d=q;
    }
    return result;
}
/* Cross-reduce the factors of (a-b)(a+b-1)*m*outside/(2*d).
   If the product itself exceeds 63 bits, keep it factored. */
static __attribute__((noinline)) E shift_term(Shift *u,E b,E outside) {
    E a=u->offset;
    Rate v[6];
    if(!lit_read733(rate(SUB,a,b),v) ||
       !lit_read733(rate(ADD,rate(SUB,a,one()),b),v+1) ||
       !lit_read733(u->weight,v+2) || !lit_read733(outside,v+3)) return 0;
    v[4]=(Rate){den(u->slope),num(u->slope)};
    if(v[4].d<0) { v[4].n=-v[4].n; v[4].d=-v[4].d; }
    v[5]=(Rate){1,2};
    return pack(v,6);
}
static E log_coefficient(Shift *,int);
static E shift_product(E f,E x,E factor,int side,bool logs) {
    Shift *list=NULL;
    if(!shifts(&list,f,x,one(),logs,side)) return 0;
    if(!list || !balanced(list)) return 0;
    for(Shift *s=list;s;s=s->next) if(contains_kind(s->offset,VAR) || contains_kind(s->weight,VAR))
        return compact_shift(mul(factor,log_coefficient(list,1)));
    E sum=zero();
    for(Shift *s=list;s;s=s->next) if(!empty(s->weight)) {
        E b=zero();
        for(Shift *t=s->next;t;t=t->next) if(t->slope==s->slope && opposite(s->weight,t->weight)) {
            b=t->offset; t->weight=zero(); break;
        }
        E term=shift_term(s,b,factor);
        if(!term) return 0;
        if(empty(term)) continue;
        if(empty(sum)) sum=term;
        else if(op(sum)==NUM && op(term)==NUM && op(add(sum,term))==NUM)
            sum=add(sum,term);
        else sum=node(ADD,sum,term);
    }
    return sum;
}
static bool has_gamma(E f) {
    tick();
    int k=op(f);
    if(k==GAMMA_FN) return true;
    if((k<ADD || k>NEG) && k!=LOG && k!=SQRT) return false;
    return has_gamma(left(f)) || (right(f) && has_gamma(right(f)));
}
/* Balanced Gamma products have a pure series in 1/x. Keep exact
   coefficients until the first uncancelled term, including when
   that coefficient would no longer fit an ordinary NUM node. */
enum { SHIFT_TERMS=8 };
static E shift_monomial(E f,E x,int *degree) {
    tick();
    *degree=0;
    if(integral(f) || op(f)==NUM) return f;
    if(f==x) { *degree=1; return one(); }
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E u=view_f.x,v=view_f.y;
    if(k==POW && cas_exact_den(v)==1 &&
       num(v)>=-SHIFT_TERMS && num(v)<=SHIFT_TERMS) {
        E b,d=linear(u,x,&b);
        if(!d || !empty(b)) return 0;
        *degree=num(v);
        if(num(v)<0) d=rat(den(d),num(d));
        E t=one();
        for(int i=0;i<(num(v)<0?-num(v):num(v));i++) t=rate(MUL,t,d);
        return t;
    }
    if(k!=NEG && k!=MUL && k!=DIV) return 0;
    E a=shift_monomial(u,x,degree);
    if(!a) return 0;
    if(k==NEG) return rate(SUB,zero(),a);
    int j;
    E b=shift_monomial(v,x,&j);
    if(!b) return 0;
    if(k==DIV) {
        Rate q;
        if(!lit_read733(b,&q) || !q.n) return 0;
        b=q.n<0?fraction(-q.d,-q.n):fraction(q.d,q.n); j=-j;
    }
    *degree+=j;
    return rate(MUL,a,b);
}
static E divergent_power(bool negative,int side,int n) {
    if(side<0 && n%2) negative=!negative;
    E infinity=node(INF,0,0);
    return negative?neg(infinity):infinity;
}
/* For the complementary shifts a,1-a the 1/x terms cancel.
   -B3(a)/3 = -a(a-1)(2a-1)/6. Keep the cubic factored if needed. */
static __attribute__((noinline)) E single_ratio(Shift *s,E scale,int n,int side) {
    Shift *u=NULL,*v=NULL;
    for(;s;s=s->next) if(!empty(s->weight)) {
        if(!u) u=s;
        else if(!v) v=s;
        else return 0;
    }
    if(!v) return 0;
    if(u->offset==v->offset) return zero();
    Rate q[8];
    if(!lit_read733(u->weight,q) || !lit_read733(scale,q+1) ||
       !lit_read733(u->offset,q+2) || !lit_read733(v->offset,q+3) ||
       !lit_read733(rate(SUB,u->offset,v->offset),q+4)) return 0;
    Rate gap;
    if(!lit_read733(rate(ADD,rate(SUB,u->offset,one()),v->offset),&gap)) return 0;
    bool negative=(q[0].n<0)^(q[1].n<0)^(q[4].n<0);
    if(gap.n) {
        negative^=(gap.n<0)^(num(u->slope)<0);
        return divergent_power(negative,side,n-1);
    }
    if(!q[2].n || !q[3].n) return zero();
    if(n>2) return divergent_power(negative^(q[2].n<0)^(q[3].n<0),side,n-2);
    q[5]=q[6]=(Rate){den(u->slope),num(u->slope)<0?-num(u->slope):num(u->slope)};
    q[7]=(Rate){1,6};
    return pack(q,8);
}
/* In log Gamma(z+a)-log Gamma(z)-a log z the j-th coefficient
   is (-1)^(j+1) (B_(j+1)(a)-B_(j+1)(0))/(j(j+1)).
   bn[i] holds the signed denominator of B_i through B_8. */
static E log_coefficient(Shift *p,int j) {
    static const int8_t bn[]={1,-2,6,0,-30,0,42,0,-30};
    E sum=zero();
    for(;p;p=p->next) if(!empty(p->weight) && !empty(p->offset)) {
        tick();
        E c=one(),r=rat(den(p->slope),num(p->slope));
        int bin=1;
        for(int i=1;i<=j;i++) {
            c=rate(MUL,c,p->offset);
            bin=bin*(j+2-i)/i;
            if(bn[i]) c=rate(ADD,c,rat(bin,bn[i]));
        }
        c=rate(MUL,rate(MUL,c,p->offset),p->weight);
        for(int i=0;i<j;i++) c=rate(MUL,c,r);
        sum=rate(ADD,sum,c);
    }
    return rate(MUL,sum,rat(j%2?1:-1,j*(j+1)));
}
static __attribute__((noinline)) E higher_shift(E f,E x,E scale,int side,int n) {
    E extra[SHIFT_TERMS+1],c[SHIFT_TERMS+1],l[SHIFT_TERMS+1];
    for(int j=0;j<=n;j++) extra[j]=zero();
    while(op(f)==ADD || op(f)==SUB) {
        int order;
        E right_term=right(f),t=shift_monomial(right_term,x,&order);
        if(!t && op(right_term)==DIV && fixed_shift(left(right_term),x)) {
            E d=shift_monomial(right(right_term),x,&order);
            if(d && cas_exact_num(d)) {
                t=divide(left(right_term),d);
                order=-order;
            }
        }
        if(!t || order>0) break;
        if(order>=-n) extra[-order]=rate(op(f),extra[-order],t);
        f=left(f);
    }
    bool logs=op(f)==LOG || op(f)==ADD || op(f)==SUB;
    Shift *list=NULL;
    if(!shifts(&list,f,x,one(),logs,side) || !list || !balanced(list)) return 0;
    Rate leading;
    if(!lit_read733(rate(ADD,extra[0],logs?zero():one()),&leading)) return 0;
    if(leading.n) return divergent_power((leading.n<0)^(num(scale)<0),side,n);
    int i=1;
    while(i<=n && empty(extra[i])) i++;
    if(i>n) {
        E exact=single_ratio(list,scale,n,side);
        if(exact) return exact;
    }
    c[0]=one();
    for(int j=1;j<=n;j++) {
        l[j]=compact_shift(log_coefficient(list,j));
        c[j]=l[j];
        /* Exponentiate by the identity G'=G (log G)'. */
        if(!logs) for(int k=1;k<j;k++) {
            E v=rate(MUL,l[k],c[j-k]);
            c[j]=rate(ADD,c[j],rate(MUL,v,rat(k,j)));
        }
        E diff=compact_shift(rate(ADD,c[j],extra[j]));
        if(j==n) return compact_shift(rate(MUL,diff,scale));
        Rate r;
        if(!lit_read733(diff,&r)) return 0;
        if(r.n) return divergent_power((r.n<0)^(num(scale)<0),side,n-j);
    }
    return 0;
}

/* Only the leading monomial of a polynomial multiplier matters:
   all preceding coefficients must cancel for a finite limit. */
static __attribute__((noinline)) E high_multiplier(E f,E x,E scale,int n) {
    QFrac t;
    if(!qf_read(f,x,&t) || t.q.d || t.p.d!=n) return 0;
    E c=mul(scale,t.p.c[n]);
    return op(c)==NUM?c:0;
}
static E first_shift(E f,E x,int side) {
    E scale=one(),b;
    while(op(f)==NEG || (op(f)==MUL && op(left(f))==NUM) ||
          (op(f)==DIV && op(right(f))==NUM)) {
        int k=op(f);
        scale=k==NEG?neg(scale):binary(k,scale,k==MUL?left(f):right(f));
        if(op(scale)!=NUM) return 0;
        f=k==MUL?right(f):left(f);
    }
    if(op(f)!=MUL || !has_gamma(f)) return 0;
    E u=left(f),v=right(f);
    int n=polynomial_order(u,x);
    if(n<0) {
        n=polynomial_order(v,x);
        E t=u; u=v; v=t;
    }
    if(n>=2 && n<=SHIFT_TERMS) {
        E c=high_multiplier(u,x,scale,n);
        return c?higher_shift(v,x,c,side,n):0;
    }
    E d=linear(u,x,&b);
    if(!d) { d=linear(v,x,&b); v=u; }
    if(!d || op(scale=mul(scale,d))!=NUM) return 0;
    if(op(v)==SUB && isint(right(v),1)) return shift_product(left(v),x,scale,side,false);
    if(op(v)==SUB && isint(left(v),1)) return shift_product(right(v),x,neg(scale),side,false);
    /* A difference of two products needs a certificate for each.
       Merely showing that their quotient tends to 1 is insufficient. */
    if(op(v)==SUB) {
        E a=shift_product(left(v),x,scale,side,false);
        if(a) {
            E c=shift_product(right(v),x,scale,side,false);
            if(c) {
                if(a==c) return zero();
                if(op(a)==NUM && op(c)==NUM && op(sub(a,c))==NUM) return sub(a,c);
                return node(SUB,a,c);
            }
        }
    }
    return shift_product(v,x,scale,side,true);
}

static int sign_of(E a) {
    if(op(a)==NEG) return -sign_of(left(a));
    if(op(a)==EXP || op(a)==PI || op(a)==EULER) return 1;
    double v=numeric(a,0,0);
    if(!isfinite(v) || (!v && !empty(a))) return unresolved();
    return (v>0)-(v<0);
}
static Scale constant(E c) {
    E z=zero();
    return (Scale){c,z,z,z,0,0,0,false};
}
static int sign(Scale s) {
    if(s.bounded==ENVELOPE) return unresolved();
    return sign_of(s.c);
}
/* -1 shrinks, 0 tends to a nonzero constant, +1 grows unbounded. */
static int growth(Scale s) {
    if(empty(s.c)) return -1;
    if(s.rank==3) return s.dir;
    if(!empty(s.p)) return -sign_of(s.p);
    if(s.rank==2) return s.dir;
    if(!empty(s.l)) return sign_of(s.l);
    if(s.rank==1) return s.dir;
    return sign_of(s.m);
}
static E value(Scale s) {
    int d=growth(s);
    if(d<0) return zero();
    if(s.bounded==ENVELOPE || (!d && s.bounded)) return unresolved();
    if(!d) return s.c;
    E inf=node(INF,0,0);
    return sign(s)<0?neg(inf):inf;
}
/* Recognize exp(k ln(y)) before comparing exponential and polynomial
   growth. A slowly growing exponent need not dominate powers of x. */
static E log_multiple(E f,E x,E *power) {
    if(op(f)==LOG) { *power=one(); return left(f); }
    if(op(f)==NEG && op(left(f))==LOG) {
        *power=integer(-1); return left(left(f));
    }
    E a=left(f),b=right(f);
    if(op(f)==MUL && op(b)==LOG && !depends(a,x)) {
        *power=a; return left(b);
    }
    if((op(f)==MUL || op(f)==DIV) && op(a)==LOG && !depends(b,x)) {
        *power=op(f)==MUL?b:divide(one(),b); return left(a);
    }
    return 0;
}
static E offset(E f,E x,E *delta) {
    if(op(f)==ADD || op(f)==SUB) {
        if(!depends(right(f),x)) {
            *delta=op(f)==ADD?right(f):neg(right(f));
            return left(f);
        }
        if(op(f)==ADD && !depends(left(f),x)) {
            *delta=left(f); return right(f);
        }
    }
    *delta=zero();
    return f;
}
static Scale exponential(E f,E x) {
    if(op(f)==MUL) {
        E a=left(f),b=right(f);
        if(op(a)==LOG || op(a)==ADD || op(a)==SUB) { E t=a; a=b; b=t; }
        if(op(b)==LOG && op(left(b))==DIV && op(right(left(b)))==EULER)
            b=sub(unary(LOG,left(left(b))),one());
        if((op(b)==ADD || op(b)==SUB) && op(left(b))==LOG &&
           !depends(right(b),x))
            f=binary(op(b),mul(a,left(b)),mul(a,right(b)));
    }
    E p,base=log_multiple(f,x,&p);
    if(base) {
        Scale u=lead(base,x,true);
        if(sign(u)<=0) domain();
        return fixed_power(u,p);
    }
    /* Separate the power-law part of exp((g(x)+c)*ln(u(x))). */
    if(op(f)==MUL && (op(left(f))==LOG || op(right(f))==LOG)) {
        E h=op(left(f))==LOG?left(f):right(f);
        E other=op(left(f))==LOG?right(f):left(f),shift;
        E g=offset(other,x,&shift);
        if(g!=other) return multiply(exponential(mul(g,h),x),
                                     exponential(mul(shift,h),x),false,x);
    }
    E c;
    if((op(f)==ADD || op(f)==SUB) &&
       (log_multiple(left(f),x,&p) || log_multiple(right(f),x,&p) ||
        log_multiple(offset(left(f),x,&c),x,&p) ||
        log_multiple(offset(right(f),x,&c),x,&p)))
        return multiply(exponential(left(f),x),exponential(right(f),x),op(f)==SUB,x);
    Scale a=lead(f,x,false);
    if(!growth(a) && a.bounded) {
        Scale s=constant(one()); s.bounded=SEPARATED; return s;
    }
    if(growth(a)<=0) return constant(unary(EXP,value(a)));
    Scale r=constant(one());
    r.g=f; r.dir=sign(a); r.rank=3;
    if(a.rank<2 && empty(a.p)) {
        int cmp=sign_of(rate(SUB,a.l,one()));
        if(!cmp) cmp=sign_of(a.m);
        if(!cmp && op(f)==MUL && (op(left(f))==LOG || op(right(f))==LOG)) {
            /* h -> c only justifies y^h ~ y^c when (h-c) ln y -> 0. */
            E l=op(left(f))==LOG?left(f):right(f);
            E h=left(f)==l?right(f):left(f);
            Scale v=lead(h,x,true);
            if(!v.bounded && !growth(v) && growth(lead(mul(sub(h,v.c),l),x,true))<0)
                return fixed_power(lead(left(l),x,true),v.c);
        }
        if(!cmp) unresolved();
        if(cmp<0) {
            r.rank=2;
            if(empty(a.l) && !a.rank) {
                int s=sign_of(rate(SUB,a.m,one()));
                if(!s) unresolved();
                if(s<0) r.rank=1;
            }
        }
    }
    return r;
}
static Scale multiply(Scale a,Scale b,bool divide_by_b,E x) {
    if(divide_by_b && (b.bounded==ENVELOPE || empty(b.c))) unresolved();
    if(empty(a.c) || empty(b.c)) return constant(zero());
    int plus=divide_by_b?SUB:ADD;
    a.c=binary(divide_by_b?DIV:MUL,a.c,b.c);
    a.p=rate(plus,a.p,b.p);
    a.l=rate(plus,a.l,b.l);
    a.m=rate(plus,a.m,b.m);
    if(b.bounded && a.bounded!=ENVELOPE) a.bounded=b.bounded;
    if(b.g && a.g) {
        E g=normalized(binary(plus,a.g,b.g));
        if(plus==ADD && op(a.g)==SUB && right(a.g)==b.g) g=left(a.g);
        if(plus==ADD && op(b.g)==SUB && right(b.g)==a.g) g=left(b.g);
        Scale e=exponential(g,x);
        a.c=mul(a.c,e.c);
        a.p=rate(ADD,a.p,e.p); a.l=rate(ADD,a.l,e.l); a.m=rate(ADD,a.m,e.m);
        a.g=e.g; a.dir=e.dir; a.rank=e.rank;
        if(e.bounded && a.bounded!=ENVELOPE) a.bounded=e.bounded;
    } else if(b.g) {
        a.g=divide_by_b?neg(b.g):b.g;
        a.dir=divide_by_b?-b.dir:b.dir;
        a.rank=b.rank;
    }
    return a;
}
static Scale combine(Scale a,Scale b,E x,bool strict) {
    if(empty(a.c)) return b;
    if(empty(b.c)) return a;
    Scale u=a,v=b;
    u.bounded=v.bounded=false;
    u.c=v.c=one();
    Scale ratio=multiply(u,v,true,x);
    int c=growth(ratio);
    if(c) return c>0?a:b;
    if(a.bounded || b.bounded || ratio.bounded) { b.bounded=ENVELOPE; return b; }
    E left_term=mul(a.c,ratio.c),z=add(left_term,b.c);
    if(strict || growth(b)>0) {
        if(empty(z)) unresolved();
        /* Unsimplified identities involving pi and radicals can round
           to a tiny nonzero number. Never use such a cancellation to
           certify a leading order. This veto does not prove equality. */
        if(op(z)!=NUM && op(z)!=WIDE && op(z)!=REAL) {
            double y=numeric(left_term,0,0),t=numeric(b.c,0,0);
            if(isfinite(y) && isfinite(t) && fabs(y+t)<=1e-13*fmax(fabs(y),fabs(t)))
                unresolved();
        }
    }
    b.c=z;
    return b;
}
static Scale logarithm(E f,Scale a,E x,bool strict) {
    if(sign(a)<=0) domain();
    if(a.rank==3) return lead(a.g,x,true);
    if(!empty(a.p)) {
        Scale r=constant(neg(a.p)); r.l=one(); return r;
    }
    if(a.rank==2) return lead(a.g,x,true);
    if(!empty(a.l)) {
        Scale r=constant(a.l); r.m=one(); return r;
    }
    if(a.rank==1) return lead(a.g,x,true);
    if(!empty(a.m)) unresolved();
    if(a.bounded) { a.bounded=ENVELOPE; return a; }
    if(strict && isint(a.c,1)) return lead(sub(f,one()),x,true);
    /* A composite coefficient indistinguishable from one cannot
       justify a nonzero logarithmic leading term. */
    if(strict && op(a.c)!=NUM && fabs(numeric(a.c,0,0)-1)<1e-13) unresolved();
    return constant(unary(LOG,a.c));
}
static Scale fixed_power(Scale u,E b) {
    bool integral=op(b)==WIDE || (op(b)==NUM && den(b)==1);
    bool negative=!integral && sign(u)<0;
    if(negative && (op(b)!=NUM || den(b)%2==0)) domain();
    if(u.bounded==ENVELOPE && sign_of(b)<0) unresolved();
    if(empty(u.c) && sign_of(b)<0) domain();
    u.c=power(negative?neg(u.c):u.c,b);
    if(negative && num(b)%2) u.c=neg(u.c);
    u.p=rate(MUL,u.p,b); u.l=rate(MUL,u.l,b); u.m=rate(MUL,u.m,b);
    if(u.g) { u.g=mul(u.g,b); u.dir*=sign_of(b); }
    return u;
}
/* Use leading equivalents only in regions where the real branch is
   defined. The large-argument cosine integral has an oscillatory bound. */
static Scale special_limit(int k,E f,Scale a,E x,bool strict) {
    int d=growth(a);
    E pi=cas_pi();
    if(d>0) {
        int s=sign(a);
        if(k==FRESNEL_C || k==FRESNEL_S) return constant(rat(s,2));
        if(k==ERF_FN) return constant(integer(s));
        if(k==SINT) return constant(divide(pi,integer(2*s)));
        if(k==CINT) {
            Scale r=multiply(constant(one()),a,true,x);
            r.bounded=true;
            return r;
        }
        if(k==EINT || k==ERFI_FN) {
            Scale r=exponential(k==EINT?f:power(f,integer(2)),x);
            if(k==ERFI_FN) r.c=divide(r.c,unary(SQRT,pi));
            return multiply(r,a,true,x);
        }
        if(s<0) unresolved();
        E delta;
        E base=offset(f,x,&delta);
        Scale r=exponential(sub(mul(base,unary(LOG,base)),base),x);
        r.c=mul(r.c,unary(SQRT,mul(integer(2),pi)));
        return multiply(r,fixed_power(a,rate(SUB,delta,rat(1,2))),false,x);
    }
    if(d<0) {
        if(k==SINT || k==FRESNEL_C) return a;
        if(k==FRESNEL_S) {
            a=fixed_power(a,integer(3));
            a.c=mul(a.c,divide(pi,integer(6)));
            return a;
        }
        if(k==ERF_FN || k==ERFI_FN) {
            a.c=mul(a.c,divide(integer(2),unary(SQRT,pi)));
            return a;
        }
        if(k==EINT || k==CINT) {
            a.c=unary(ABS,a.c);
            return logarithm(unary(ABS,f),a,x,strict);
        }
    }
    E arg=value(a);
    if(k==GAMMA_FN && (op(arg)==WIDE || (cas_exact_den(arg)==1)) &&
       num64(arg)<=0) {
        E coef=divide(integer(num64(arg)%2?-1:1),unary(FACT,neg(arg)));
        Scale delta=d<0?a:lead(sub(f,arg),x,true);
        return multiply(constant(coef),delta,true,x);
    }
    E c=unary(k,arg);
    if(strict && empty(c)) unresolved();
    return constant(c);
}
static Scale transcendental(int k,E f,Scale a,E x,bool strict) {
    int d=growth(a);
    if(k>=ERF_FN && k<=GAMMA_FN) return special_limit(k,f,a,x,strict);
    if(k==LOG) return logarithm(f,a,x,strict);
    if(k==ABS) { a.c=unary(ABS,a.c); return a; }
    if(k==SQRT) return fixed_power(a,rat(1,2));
    if(a.bounded && d>=0 && (k==SIN || k==COS || k==ATAN || k==TANH)) {
        Scale r=constant(one()); r.bounded=ENVELOPE; return r;
    }
    if(d>0) {
        if(k==SIN || k==COS) {
            Scale r=constant(one()); r.bounded=true; return r;
        }
        if(k==ASIN || k==ACOS) domain();
        if(k==ATAN) return constant(divide(cas_pi(),integer(2*sign(a))));
        if(k==TANH) return constant(integer(sign(a)));
        if(k==SINH || k==COSH) {
            int s=sign(a);
            Scale r=exponential(s>0?f:neg(f),x);
            r.c=mul(r.c,rat(k==SINH?s:1,2));
            return r;
        }
        unresolved();
    }
    if(d<0 && (k==SIN || k==TAN || k==ASIN || k==ATAN ||
               k==SINH || k==TANH)) return a;
    E c=value(a);
    if(k==ASIN || k==ACOS) {
        double v=numeric(c,0,0);
        if(fabs(v)>1) domain();
        if(fabs(v)==1) {
            E gap=v>0?sub(one(),f):add(one(),f);
            if(contains_kind(gap,LOG) && !contains_kind(gap,REAL)) gap=normalized(gap);
            Scale h=lead(gap,x,true);
            if(sign(h)<0) domain();
            if(k==ACOS && v>0) {
                h.c=mul(integer(2),h.c);
                return fixed_power(h,rat(1,2));
            }
        }
    }
    if(k==TAN && empty(unary(COS,c))) unresolved();
    if(k<SIN || k>TANH) unresolved();
    E r=unary(k,c);
    if(strict && empty(r)) unresolved();
    return constant(r);
}

/* When the leading constants cancel, recover the first correction.
   The sign of c determines which real inverse-trig endpoint applies. */
static Scale correction(E f,E c,E x) {
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==GAMMA_FN) {
        E at=value(lead(a,x,true));
        if(cas_exact_den(at)==1 && num(at)>0) {
            E psi=neg(node(EULERG,0,0));
            for(int i=1;i<num(at);i++) { tick(); psi=add(psi,rat(1,i)); }
            Scale r=lead(sub(a,at),x,true);
            r.c=mul(r.c,mul(c,psi));
            return r;
        }
    }
    if(k==ERF_FN && (isint(c,1) || isint(c,-1))) {
        Scale v=lead(a,x,true);
        if(growth(v)>0) {
            Scale r=exponential(neg(power(a,integer(2))),x);
            r.c=neg(divide(r.c,unary(SQRT,cas_pi())));
            return multiply(r,v,true,x);
        }
    }
    if(k==EXP || (k==POW && depends(b,x))) {
        E h=k==EXP?a:mul(b,unary(LOG,a));
        E point=isint(c,1)?zero():unary(LOG,c);
        Scale r=lead(sub(h,point),x,true);
        if(growth(r)>=0) unresolved();
        r.c=mul(c,r.c);
        return r;
    }
    if(k==ATAN) {
        Scale r=lead(a,x,true);
        if(growth(r)>0) return multiply(constant(integer(-1)),r,true,x);
    }
    if(k==ASIN || k==ACOS) {
        double v=numeric(c,0,0);
        if(k==ASIN && fabs(v)==numeric(divide(cas_pi(),integer(2)),0,0)) {
            int s=v>0?1:-1;
            Scale r=lead(sub(one(),s>0?a:neg(a)),x,true);
            r.c=mul(integer(2),r.c);
            r=fixed_power(r,rat(1,2)); r.c=cas_scale(-s,r.c);
            return r;
        }
        if(k==ACOS && op(c)==PI) {
            Scale r=lead(add(one(),a),x,true);
            r.c=mul(integer(2),r.c);
            r=fixed_power(r,rat(1,2)); r.c=neg(r.c);
            return r;
        }
    }
    if(k==TANH && (isint(c,1) || isint(c,-1))) {
        E factor=cas_scale(-2,c);
        Scale r=exponential(mul(factor,a),x);
        r.c=mul(r.c,factor);
        return r;
    }
    /* f -> c already proved. Without a usable next term, f-c is
       still bounded. This suffices against a decaying factor, never
       to divide by the difference or to assert a sign. */
    Scale r=constant(one());
    r.bounded=ENVELOPE;
    return r;
}
static E log_arg(E f,E x) {
    E p=one();
    if(op(f)==MUL && cas_exact_den(left(f))==1) {
        p=left(f); f=right(f);
    }
    if(op(f)!=LOG) return 0;
    if(sign(lead(left(f),x,true))<=0) domain();
    return power(left(f),p);
}
/* Expose the same local argument in x^x and exp(x ln x), and in
   products of equal integer powers. This is used only after both
   original terms have passed the real-domain checks in lead(). */
static E power_form(E f,E x)
{
    tick();
    int k=op(f);
    if(k<ADD) return f;
    E a=power_form(left(f),x),b=right(f)?power_form(right(f),x):0;
    if(k==POW && depends(b,x)) {
        E h=unary(LOG,a);
        E z=op(b)==DIV && isint(left(b),1)?divide(h,right(b)):mul(b,h);
        return unary(EXP,z);
    }
    if((k==MUL || k==DIV) && op(a)==POW && op(b)==POW &&
       right(a)==right(b) && cas_exact_den(right(a))==1)
        return power(binary(k,left(a),left(b)),right(a));
    return a==left(f) && b==right(f)?f:node(k,a,b);
}

/* A converging inner expression need not be meromorphic in x.
   If every occurrence of x passes through the same u(x), expand in
   t=|u| or 1/|u| instead. Only the leading term is pulled back, so
   no unproved replacement of u by an equivalent occurs inside a sum. */
static __attribute__((noinline)) bool inner_scale(E f,E x,Scale *out)
{
    f=power_form(f,x);
    if(op(f)==SUB && left(f)==right(f)) {
        *out=constant(zero()); return true;
    }
    E t=var(':'),u=f;
    while(u!=x && op(u)>=ADD) {
        tick();
        E a=left(u);
        u=depends(a,x)?a:right(u);
        int k=op(u);
        if(k!=MUL && k!=DIV && k!=POW && k!=LOG && k!=EXP) continue;
        int m=mark();
        E h=subst(f,u,t);
        if(h!=f && !depends(h,x) && depends(h,t)) {
            Scale v=lead(u,x,true);
            int d=growth(v);
            if(d && !v.bounded && !empty(v.c)) {
                int s=sign(v);
                E z=d<0?t:divide(one(),t);
                E r=subst(h,t,s<0?neg(z):z),p;
                E c=cas_limit_lead(r,t,&p,true);
                if(c) {
                    if(empty(p)) { *out=constant(c); return true; }
                    v.c=unary(ABS,v.c);
                    *out=fixed_power(v,d<0?p:neg(p));
                    out->c=mul(c,out->c);
                    return true;
                }
            }
        }
        rewind_pool(m);
    }
    return false;
}

/* A strict rational gap between a constant and a known pulse amplitude
   proves a fixed sign and a positive lower bound on the magnitude. */
static E wave_bound(E f)
{
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==SIN || k==COS) return one();
    if(k==ABS || k==NEG) return wave_bound(a);
    if(k==POW && cas_exact_den(b)==1 && num(b)>0) {
        E c=wave_bound(a);
        return c && isint(c,1)?c:0;
    }
    if(k==MUL && (op(a)==NUM || op(b)==NUM)) {
        if(op(b)==NUM) { E t=a; a=b; b=t; }
        E c=wave_bound(b);
        return c?mul(unary(ABS,a),c):0;
    }
    return 0;
}

/* Lift a complete monomial coordinate before expanding a composite
   function. The local x is positive, as are L=-ln(x) and M=ln(L).
   Carry F(t)*x^p*L^q*M^r through products. At each sum or nonlinear
   map, all unconsumed powers must be integer multiples of one common
   vector, oriented so its monomial t tends to zero from the right.
   This is an exact change of variable, never a substitution of leading
   equivalents inside a cancellation. */
typedef struct { int p,q,r; E f; } Powers;
typedef struct { Powers axis; E x,t; } LogPath;
static E gather(LogPath *w,Powers a) {
    if(!a.f || (!a.p && !a.q && !a.r)) return a.f;
    int n=lit_gcd733(lit_gcd733(a.p,abs(a.q)),abs(a.r));
    if(a.p<0 || (!a.p && (a.q>0 || (!a.q && a.r>0)))) n=-n;
    Powers *v=&w->axis;
    if(!v->f) *v=(Powers){a.p/n,a.q/n,a.r/n,one()};
    else if(v->p!=a.p/n || v->q!=a.q/n || v->r!=a.r/n) return 0;
    E y=power(w->t,integer(n));
    return isint(a.f,1)?y:node(MUL,a.f,y);
}
static bool short_rate(Powers u) {
    return abs(u.p)<=256 && abs(u.q)<=256 && abs(u.r)<=256;
}
static bool chart_op(int k) {
    return (k>=ADD && k<=NEG) || (k>=SIN && k<=ABS) ||
           (k>=ERF_FN && k<=GAMMA_FN) || k==PSI720;
}
static Powers split_axis(LogPath *w,E f,int depth) {
    tick();
    if(!depth) return (Powers){0};
    if(f==w->x) return (Powers){1,0,0,one()};
    if(!depends(f,w->x)) return (Powers){.f=f};
    int k=op(f);
    if(!chart_op(k)) return (Powers){0};
    E a=left(f),b=right(f);
    Powers u=split_axis(w,a,depth-1);
    if(!u.f) return u;
    if(k==LOG && isint(u.f,1) && !u.r) {
        if(!u.q && u.p) return (Powers){0,1,0,integer(-u.p)};
        if(!u.p && u.q) return (Powers){0,0,1,integer(u.q)};
    }
    if(k==NEG || k==ABS) {
        u.f=k==NEG?neg(u.f):isint(u.f,1) || isint(u.f,-1)?one():node(ABS,u.f,0);
        return u;
    }
    if(k==POW && cas_exact_den(b)==1 && num(b) && num(b)>=-64 && num(b)<=64) {
        int m=num(b);
        u.p*=m; u.q*=m; u.r*=m;
        if(!short_rate(u)) return (Powers){0};
        if(op(u.f)==NUM && num(u.f)) u.f=power(u.f,b);
        else u.f=node(POW,u.f,b);
        return u;
    }
    Powers v=b?split_axis(w,b,depth-1):(Powers){0};
    if(b && !v.f) return v;
    if(k==MUL || k==DIV) {
        int s=k==MUL?1:-1;
        u.p+=s*v.p; u.q+=s*v.q; u.r+=s*v.r;
        if(!short_rate(u)) return (Powers){0};
        if(op(u.f)==NUM && op(v.f)==NUM && (k==MUL || num(v.f)))
            u.f=binary(k,u.f,v.f);
        else if(k==MUL && isint(u.f,1)) u.f=v.f;
        else if(!isint(v.f,1)) u.f=node(k,u.f,v.f);
        return u;
    }
    a=gather(w,u);
    b=gather(w,v);
    if(!a || (right(f) && !b)) return (Powers){0};
    return (Powers){.f=node(k,a,b)};
}
static __attribute__((noinline)) bool log_path(E f,E x,bool strict,Scale *out) {
    if(!contains_kind(f,LOG)) return false;
    LogPath w={.x=x,.t=var(':')};
    if(w.t==x || depends(f,w.t)) return false;
    E z=gather(&w,split_axis(&w,f,25));
    if(!z || (!w.axis.q && !w.axis.r) || depends(z,x) || contains_kind(z,REAL)) return false;
    E p,c=cas_limit_lead(z,w.t,&p,strict);
    if(!c) return false;
    *out=constant(c);
    out->p=rate(MUL,integer(w.axis.p),p);
    out->l=rate(MUL,integer(w.axis.q),p);
    out->m=rate(MUL,integer(w.axis.r),p);
    return true;
}

/* When two inverse angles tend to the same endpoint, the ordinary
   derivatives can blow up. The exact half-angle formula for asin(A)
   minus asin(B) has numerator A-B and denominator
   sqrt((1+A)(1-B))+sqrt((1-A)(1+B)). Keep the difference intact until
   its first nonzero scale is known. For atan use the same-sign branch
   of atan((A-B)/(1+AB)) at infinity. */
static __attribute__((noinline)) bool angle_gap(E a,E b,E x,Scale *out) {
    int k=op(a);
    E u=left(a),v=left(b);
    Scale l=lead(u,x,true),r=lead(v,x,true);
    if(l.bounded || r.bounded) return false;
    Scale divisor;
    int dl=growth(l),dr=growth(r);
    E c0=dl<0 && dr<0?zero():!dl && !dr && l.c==r.c?l.c:0;
    if(k==ATAN && dl>0 && dr>0) {
        if(sign(l)!=sign(r)) return false;
        divisor=multiply(l,r,false,x);
    } else if(!c0 || op(c0)!=NUM) return false;
    else if(k==ATAN || (num(c0)>-den(c0) && num(c0)<den(c0))) {
        /* At a regular point the derivative is finite and nonzero. */
        E c=mul(c0,c0);
        divisor=constant(k==ATAN?add(one(),c):unary(SQRT,sub(one(),c)));
        if(k==ACOS) divisor.c=neg(divisor.c);
    } else {
        if(!isint(l.c,1) && !isint(l.c,-1)) return false;
        Scale h=lead(normalized(sub(one(),isint(l.c,1)?u:neg(u))),x,true);
        Scale t=lead(normalized(sub(one(),isint(l.c,1)?v:neg(v))),x,true);
        if(h.bounded || t.bounded || sign(h)<0 || sign(t)<0) return false;
        divisor=combine(fixed_power(h,rat(1,2)),fixed_power(t,rat(1,2)),x,true);
        divisor.c=divide(divisor.c,unary(SQRT,integer(2)));
        if(k==ACOS) divisor.c=neg(divisor.c);
    }
    E d=normalized(sub(u,v));
    if(contains_kind(d,REAL) || empty(divisor.c)) return false;
    Scale gap=lead(d,x,true);
    *out=multiply(gap,divisor,true,x);
    return true;
}
static Scale lead(E f,E x,bool strict) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(!depends(f,x)) {
        if(k==LOG && numeric(a,0,0)<=0) domain();
        if(k==INF || k==LIST || k==IMAG) unresolved();
        return constant(f);
    }
    E order;
    E c=cas_limit_lead(f,x,&order,strict);
    if(c) {
        Scale s=constant(c);
        s.p=order;
        return s;
    }
    if(k==ADD || k==SUB) {
        int saved=mark();
        Scale w;
        if(log_path(f,x,strict,&w)) return w;
        rewind_pool(saved);
    }
    if(k==POW && depends(b,x)) {
        if(empty(a)) {
            if(sign(lead(b,x,true))<=0) domain();
            return constant(zero());
        }
        Scale base=lead(a,x,true);
        if(sign(base)<=0) domain();
        return exponential(mul(b,unary(LOG,a)),x);
    }
    if(k==EXP) return exponential(a,x);
    if(k==DIV && op(a)==GAMMA_FN && op(b)==GAMMA_FN) {
        E u,v;
        E la=offset(left(a),x,&u),lb=offset(left(b),x,&v);
        E shift=la==lb?rate(SUB,u,v):sub(left(a),left(b));
        if(!depends(shift,x)) {
            Scale den=lead(left(b),x,true);
            if(growth(den)>0 && sign(den)>0) return fixed_power(den,shift);
        }
    }
    if(k==SUB) {
        E l=log_arg(a,x),r=l?log_arg(b,x):0;
        if(r) return lead(unary(LOG,divide(l,r)),x,strict);
    }
    Scale u=lead(a,x,true);
    if(k==NEG) { u.c=neg(u.c); return u; }
    if(k==POW) return fixed_power(u,b);
    if(k==MUL || k==DIV) {
        Scale v=lead(b,x,true);
        /* An unproved leading coefficient in a denominator can vanish
           on specialization. The conditional solver runs first. */
        if(k==DIV && depends(b,x) && contains_kind(v.c,VAR) &&
           !cas_strict_sign(v.c)) unresolved();
        return multiply(u,v,k==DIV,x);
    }
    if(k==ADD || k==SUB) {
        Scale v=lead(b,x,true);
        if(k==SUB && op(a)==op(b) && op(a)>=ASIN && op(a)<=ATAN &&
           contains_kind(f,LOG) && !contains_kind(f,REAL)) {
            Scale w;
            if(angle_gap(a,b,x,&w)) return w;
        }
        /* sin and cos are 1-Lipschitz. An upper bound for a small
           phase drift therefore bounds the difference, even when
           the phases themselves have no limit. */
        if(k==SUB && u.bounded && v.bounded && op(a)==op(b) &&
           (op(a)==SIN || op(a)==COS)) {
            E h=left(a),t=left(b);
            if((op(h)==ADD && right(h)==t) ||
               ((op(h)==ADD || op(h)==SUB) && left(h)==t)) {
                Scale gap=lead(sub(h,t),x,true);
                if(growth(gap)<0) { gap.bounded=ENVELOPE; return gap; }
            }
        }
        if((!depends(a,x) && v.bounded) || (!depends(b,x) && u.bounded)) {
            E shift=v.bounded?a:k==ADD?b:neg(b),r=wave_bound(v.bounded?b:a);
            E t=op(shift)==NEG?left(shift):shift;
            E gap=!r?0:op(t)==SQRT ? sub(left(t),mul(r,r)):sub(unary(ABS,shift),r);
            if(gap && cas_exact_num(gap)>0) {
                Scale s=constant(shift); s.bounded=SEPARATED; return s;
            }
        }
        if(!u.bounded && !v.bounded && growth(u)==growth(v) &&
           (strict || growth(u)>0) && empty(binary(k,u.c,v.c))) {
            Scale w;
            if(inner_scale(f,x,&w)) return w;
        }
        /* If A/B=1+o(1), then (A^p-B^p)/B^p ~ p(A-B)/B.
           The same argument works with an upper bound for A-B. */
        if(k==SUB && op(a)==POW && op(b)==POW && right(a)==right(b) &&
           (op(right(a))==NUM || op(right(a))==PI || op(right(a))==EULER ||
            (op(right(a))==SQRT && op(left(right(a)))==NUM && num(left(right(a)))>0)) &&
           !u.bounded && !v.bounded && growth(u)==growth(v)) {
            Scale base=lead(left(b),x,true);
            Scale gap=lead(sub(left(a),left(b)),x,true);
            Scale r=multiply(gap,base,true,x);
            if(growth(r)<0) {
                r.c=mul(right(a),r.c);
                return multiply(v,r,false,x);
            }
        }
        /* On the positive real branch A^p-B^q=B^q*(exp(h)-1).
           Form the gap h before estimating either of its terms. */
        if(k==SUB && op(a)==POW && op(b)==POW && !u.bounded && !v.bounded &&
           (depends(right(a),x) || depends(right(b),x))) {
            E h=0;
            if(left(a)==left(b) && !empty(left(a)))
                h=mul(sub(right(a),right(b)),unary(LOG,left(a)));
            else if(right(a)==right(b))
                h=mul(right(a),unary(LOG,divide(left(a),left(b))));
            if(h) {
                Scale w=lead(h,x,true);
                if(growth(w)<0) return multiply(v,w,false,x);
            }
        }
        if(k==SUB && op(a)==EXP && op(b)==EXP && !u.bounded && !v.bounded) {
            E h=normalized(sub(left(a),left(b)));
            Scale w=lead(h,x,true);
            if(growth(w)<0) return multiply(v,w,false,x);
        }
        if(k==SUB && op(a)==SQRT && op(b)!=SQRT &&
           !u.bounded && !v.bounded && growth(u)==growth(v) &&
           numeric(v.c,0,0)>0) {
            E delta=sub(left(a),power(b,integer(2)));
            return multiply(lead(delta,x,true),combine(u,v,x,true),true,x);
        }
        if(strict && !growth(u) && !growth(v) && !u.bounded && !v.bounded &&
           empty(binary(k,u.c,v.c))) {
            if(!depends(b,x)) return correction(a,u.c,x);
            if(!depends(a,x)) {
                Scale w=correction(b,v.c,x);
                if(k==SUB) w.c=neg(w.c);
                return w;
            }
        }
        if(k==SUB && op(a)==SQRT && op(b)==SQRT &&
           growth(u)==growth(v) && !u.bounded && !v.bounded) {
            E num=sub(left(a),left(b));
            return multiply(lead(num,x,true),combine(u,v,x,true),true,x);
        }
        if(k==SUB) v.c=neg(v.c);
        return combine(u,v,x,strict);
    }
    return transcendental(k,a,u,x,strict);
}

bool limit_growth613(E f,E x) {
    Scale t=lead(f,x,false);
    return !t.bounded && growth(t)>0;
}

/* Select a branch in a punctured neighborhood, not at the point itself. */
extern int limit_wave_sign69(E,E,int,bool *);
extern bool limit_compare613(int,int);
static E branches(E f,E x,bool root) {
    tick();
    if(op(f)<ADD) return f;
    E a=left(f),b=right(f);
    if(op(f)==SUM_MOMENT || op(f)==RAY_VALUE) return branches(a,x,root);
    /* Only collapse an exact real radical identity, never a small
       floating residual, a variable factor or a restricted domain. */
    if((op(f)==SUB || op(f)==ADD) && !contains_kind(f,VAR) &&
       contains_kind(f,SQRT) && risch_const_zero68(f)) return zero();
    if(op(f)==ABS && op(a)==PIECE) {
        E c=left(a),y=left(right(a)),n=right(right(a));
        if(op(c)>=EQ && op(c)<=NE && op(y)==NUM && op(n)==NUM && y==neg(n)) {
            bool real=false;
            limit_wave_sign69(sub(left(c),right(c)),x,0,&real);
            if(real) return unary(ABS,y);
        }
    }
    if(op(f)==PIECE) {
        int k=op(a);
        if(k<EQ || k>NE) return fail("Need comparison");
        E gap=branches(sub(left(a),right(a)),x,false);
        bool distinct=root && left(b)!=right(b) && op(left(b))==NUM && op(right(b))==NUM;
        int s=limit_wave_sign69(gap,x,distinct?k:0,NULL);
        if(s>1) s=sign(lead(gap,x,true));
        return branches(limit_compare613(k,s)?left(b):right(b),x,root);
    }
    E p=branches(a,x,false),q=b?branches(b,x,false):0;
    if(op(f)==DIV && empty(q)) return fail("Divide by zero");
    /* Expose the regular analytic part even when the constant
       or another counterterm occurs between Ei/Ci and its log. */
    if(op(f)==SUB && (op(p)==ADD || op(p)==SUB) && op(q)==LOG &&
       (op(left(p))==EINT || op(left(p))==CINT) &&
       (left(left(p))==left(q) ||
        (op(left(q))==ABS && left(left(q))==left(left(p)))))
        return node(op(p),node(SUB,left(p),q),right(p));
    if(op(f)==LOG && !depends(p,x) && numeric(p,0,0)<=0) domain();
    if((op(f)==ASIN || op(f)==ACOS) && (op(p)==NUM || op(p)==WIDE || op(p)==REAL)
       && fabs(scalar(p))>1) domain();
    /* Hyperbolic difference formulas expose the small difference and
       keep the exponential scales of the two large arguments coupled.
       Leave logarithmic arguments to exponential(), which extracts
       power-law rates before adding exponential scales. */
    if(op(f)==SUB && op(p)==op(q) && op(p)>=SINH && op(p)<=TANH &&
       !contains_kind(p,LOG) && !contains_kind(q,LOG)) {
        E u=left(p),v=left(q),d=sub(u,v);
        if(op(p)==TANH)
            return divide(unary(SINH,d),mul(unary(COSH,u),unary(COSH,v)));
        E two=integer(2),h=divide(add(u,v),two);
        return mul(mul(two,unary(op(p)==SINH?COSH:SINH,h)),unary(SINH,divide(d,two)));
    }
    if((op(f)==ADD || op(f)==SUB) && left(p)==left(q) &&
       ((op(p)==COSH && op(q)==SINH) || (op(p)==SINH && op(q)==COSH))) {
        E h=unary(EXP,op(f)==ADD?left(p):neg(left(p)));
        return op(f)==SUB && op(p)==SINH?neg(h):h;
    }
    if(op(f)==SUB && op(p)==LOG && (op(left(p))==ADD || op(left(p))==SUB)) {
        E u=left(left(p)),v=right(left(p));
        if(op(left(p))==ADD && op(v)==EXP && left(v)==q) { E t=u; u=v; v=t; }
        if(op(u)==EXP && left(u)==q) {
            E tail=binary(op(left(p)),one(),divide(v,u));
            return unary(LOG,tail);
        }
    }
    if(op(f)==ADD && op(p)==POW && op(q)==POW &&
       isint(right(p),2) && isint(right(q),2)) {
        E u=left(p),v=left(q);
        if(((op(u)==SIN && op(v)==COS) || (op(u)==COS && op(v)==SIN)) &&
           left(u)==left(v)) return one();
    }
    /* Keep ln Gamma differences intact: their logarithmic corrections
       can survive even when the ratio itself tends to one. */
    if(op(f)==SUB && op(p)==LOG && op(q)==LOG &&
       depends(left(p),x) && depends(left(q),x) &&
       !(op(left(p))==GAMMA_FN && op(left(q))==GAMMA_FN)) {
        Scale u=lead(left(p),x,true),v=lead(left(q),x,true);
        if(!u.bounded && !v.bounded && growth(u) && growth(v)) {
            if(sign(u)<=0 || sign(v)<=0) domain();
            return unary(LOG,divide(left(p),left(q)));
        }
    }
    if(op(f)==ADD && op(p)==LOG && op(q)==LOG &&
       ((contains_kind(f,EXP) && (op(left(p))==LOG || op(left(q))==LOG)) ||
        op(left(p))==ACOS || op(left(q))==ACOS)) {
        Scale u=lead(left(p),x,true),v=lead(left(q),x,true);
        if(!u.bounded && !v.bounded && growth(u)*growth(v)<0) {
            if(sign(u)<=0 || sign(v)<=0) domain();
            return unary(LOG,mul(left(p),left(q)));
        }
    }
    if(a==p && b==q) return f;
    if((op(f)==MUL || op(f)==DIV || op(f)==POW) &&
       (empty(p) || empty(q))) return node(op(f),p,q);
    return q?binary(op(f),p,q):unary(op(f),p);
}
/* Compare finite symbolic limits exactly. Opposite local coordinates
   often leave opposite signs inside a quotient, or different groupings
   of the same constants. Combine only rational multiples of identical
   atoms; a failed normalization never proves equality. */
typedef struct Term { E atom,c; struct Term *next; } Term;
static bool accumulate(Term **terms,E y,E c) {
    tick();
    if(op(c)!=NUM) return false;
    CasView view_y=cas_view(y);
    int k=view_y.kind;
    E a=view_y.x,b=view_y.y;
    if(k==NEG) return accumulate(terms,a,neg(c));
    if(k==ADD || k==SUB)
        return accumulate(terms,a,c) && accumulate(terms,b,k==ADD?c:neg(c));
    if(k==MUL && op(a)==NUM) return accumulate(terms,b,mul(c,a));
    if(k==DIV && op(b)==NUM) return accumulate(terms,a,divide(c,b));
    if(k==DIV && op(a)==NUM) { c=mul(c,a); y=divide(one(),b); }
    if(k==DIV && op(a)==MUL && op(left(a))==NUM) {
        c=mul(c,left(a)); y=divide(right(a),b);
    }
    if(k==NUM) { c=mul(c,y); y=one(); }
    if(op(c)!=NUM) return false;
    for(Term *t=*terms;t;t=t->next) if(t->atom==y)
        return op(t->c=add(t->c,c))==NUM;
    Term *t=scratch_try(sizeof *t);
    if(!t) return false;
    *t=(Term){y,c,*terms}; *terms=t;
    return true;
}
static E normalized(E y) {
    int mem=scratch_mark();
    Term *terms=NULL;
    if(accumulate(&terms,y,one())) {
        y=zero();
        for(Term *t=terms;t;t=t->next) if(!empty(t->c))
            y=cas_add_mul(y,t->c,t->atom);
    }
    scratch_release(mem);
    return y;
}

E cas_limit_terms710(E y) { return normalized(y); }

/* If x occurs only inside exp(k*x), use t=exp(-side*x) -> 0+.
   Rational multiples give powers of t on the positive real branch.
   Leave mixed algebraic/exponential dependence to the scale solver. */
static E exp_coordinate(E f,E x,E t,int side) {
    int k=op(f);
    if(k<ADD) return f;
    tick();
    E a=left(f),b=right(f);
    if(k==EXP) {
        int m=a==x?1:op(a)==NEG && left(a)==x?-1:0;
        if(op(a)==MUL && right(a)==x && cas_exact_den(left(a))==1)
            m=num(left(a));
        if(m) return power(t,integer(-side*m));
        E h,d=linear(a,x,&h);
        if(d && isint(h,0)) return power(t,side<0?d:neg(d));
    }
    E u=exp_coordinate(a,x,t,side),v=b?exp_coordinate(b,x,t,side):0;
    return u==a && v==b?f:node(k,u,v);
}

/* w -> +/- infinity must be proved before replacing exp(w) by a
   positive power coordinate. A nested pole may have a removable zero
   several orders deep in its denominator. */
static int pole_sign(E f,E x,int depth) {
    if(!depth) return 0;
    if(op(f)==EXP) return pole_sign(left(f),x,depth-1)>0;
    if(contains_kind(f,LOG)) {
        LogPath w={.x=x,.t=var('~')};
        Powers a=split_axis(&w,f,16);
        if(op(a.f)==NUM && num(a.f) &&
           (a.p<0 || (!a.p && (a.q>0 || (!a.q && a.r>0)))))
            return num(a.f)<0?-1:1;
    }
    E p,c=cas_limit_lead(f,x,&p,false);
    return c && op(p)==NUM && num(p)<0 && op(c)==NUM && num(c)?num(c)<0?-1:1:0;
}
static E coordinate_arg(E f,E *scale) {
    tick();
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==NEG) { *scale=neg(*scale); return coordinate_arg(a,scale); }
    if(k==MUL && op(b)==NUM) { E t=a; a=b; b=t; }
    if(k==MUL && op(a)==NUM) {
        *scale=mul(*scale,a); return coordinate_arg(b,scale);
    }
    if(k==DIV && cas_exact_num(b)) {
        *scale=divide(*scale,b); return coordinate_arg(a,scale);
    }
    if(k==DIV && op(a)==NUM) {
        *scale=mul(*scale,a);
        return node(DIV,one(),b);
    }
    return f;
}
static E phase(E f,E x,E *scale) {
    tick();
    if(!depends(f,x)) return 0;
    int k=op(f);
    if(k==EXP) return coordinate_arg(left(f),scale);
    if(!chart_op(k)) return 0;
    E u=phase(left(f),x,scale);
    return u || !right(f)?u:phase(right(f),x,scale);
}
/* T=exp(U/scale) decreases to zero. Non-exponential occurrences
   of U must be replaced by scale*ln(T) in the very same expression.
   A residual x invalidates this chart. */
static E exp_pull(E f,E x,E u,E t,E scale) {
    tick();
    if(f==u) return mul(scale,unary(LOG,t));
    if(!depends(f,x)) return f;
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==EXP) {
        E c=one();
        if(coordinate_arg(a,&c)==u && op(c)==NUM && num(c))
            return power(t,mul(scale,c));
    }
    if(k==DIV && op(a)==NUM && op(u)==DIV && b==right(u) && isint(left(u),1))
        return mul(mul(a,scale),unary(LOG,t));
    if(!chart_op(k)) return 0;
    E h=exp_pull(a,x,u,t,scale);
    if(!h) return 0;
    E v=b?exp_pull(b,x,u,t,scale):0;
    return b && !v?0:node(k,h,v);
}
/* Apply the same exact change of variable to both the special function
   and its balancing terms. Pole expansions have a private logarithm
   symbol, so keep this coordinate distinct from that symbol. */
static __attribute__((noinline)) E special_path(E f,E x) {
    /* The parser can fold exp(u)^n to exp(n*u). Use the denominator's
       phase so that every power of exp(u) keeps its integer order. */
    E a=op(f)==DIV && op(right(f))==EXP?left(right(f)):0;
    E n=op(a)==MUL?left(a):0;
    bool denom=cas_exact_den(n)==1 && num(n)>=10 && num(n)<=64 && !cas_degrees();
    if(!denom && (!(contains_kind(f,LOG) || contains_kind(f,EXP)) ||
       !(contains_kind(f,PSI720) ||
       contains_kind(f,GAMMA_FN) || contains_kind(f,ERF_FN) ||
       contains_kind(f,ERFI_FN) || contains_kind(f,EINT)))) return 0;
    LogPath w={.x=x,.t=var('~')};
    if(w.t==x || depends(f,w.t)) return 0;
    int saved=mark();
    E y=0;
    extern E cas_limit_local718(E,E);
    if(contains_kind(f,LOG)) {
        E z=gather(&w,split_axis(&w,f,25));
        if(z && (w.axis.q || w.axis.r) && !depends(z,x) && !contains_kind(z,REAL))
            y=cas_limit_local718(z,w.t);
    }
    if(!y && contains_kind(f,EXP)) {
        rewind_pool(saved);
        E c=one(),u=phase(denom?right(f):f,x,&c);
        int s=u?pole_sign(u,x,4):0;
        if(s && op(c)==NUM && num(c)) {
            E d=denom?one():divide(one(),num(c)<0?neg(c):c);
            c=s>0?neg(d):d;
        } else s=0;
        E z=s?exp_pull(f,x,u,w.t,c):0;
        if(z && !depends(z,x) && !contains_kind(z,REAL)) {
            z=subst(z,w.t,x);
            y=cas_limit_local718(z,x);
            if(!y) y=value(lead(z,x,false));
        }
    }
    return retain_expr(saved,y);
}
/* A normalized difference of three or more polygamma terms
   can exhaust a dense series before the first nonzero coefficient.
   Look only along the outside product and quotient, and scan the
   numerator for psi only if it has a chain of additions. */
static bool shifted_sum(E f) {
    int k=op(f);
    while(k==MUL || k==DIV) k=op(f=left(f));
    if(k!=ADD && k!=SUB) return false;
    int a=op(left(f)),b=op(right(f));
    return (a==ADD || a==SUB || b==ADD || b==SUB) && contains_kind(f,PSI720);
}
static E local_limit(E g,E x) {
    extern E limit_osc66(E,E);
    extern E limit_tail621(E,E);
    if(shifted_sum(g)) {
        extern E cas_log_jet710(E,E,E,int);
        CasCheckpoint c=cas_checkpoint();
        E y=cas_log_jet710(g,x,zero(),1);
        scratch_release(c.mem);
        if(y) return retain_expr(c.pool,y);
        rewind_pool(c.pool);
    }
    E p=limit_tail621(g,x);
    if(p) return p;
    extern E cas_limit_local718(E,E);
    E r=cas_limit_local718(g,x);
    if(!r && (contains_kind(g,EXP) || contains_kind(g,POW) || contains_kind(g,LOG) ||
              contains_kind(g,GAMMA_FN) || contains_kind(g,PSI720) || contains_kind(g,EINT) ||
              contains_kind(g,SINT) || contains_kind(g,CINT) ||
              contains_kind(g,FRESNEL_C) || contains_kind(g,FRESNEL_S))) {
        extern E cas_log_jet710(E,E,E,int);
        CasCheckpoint c=cas_checkpoint();
        r=cas_log_jet710(g,x,zero(),1);
        scratch_release(c.mem);
        r=retain_expr(c.pool,r);
    }
    if(!r) r=special_path(g,x);
    if(!r) r=limit_osc66(g,x);
    extern E limit_exp72(E,E);
    if(!r) r=limit_exp72(g,x);
    return r?r:value(lead(g,x,false));
}
/* Select a piece before translating its value. Rebuilding a constant
   arm at x=at+h can round a literal quotient such as 1/10^16 to a
   floating number, then lose it in 1 + 1/10^16. */
static E directed_case(E f,E x,E at,int side,bool infinite,int depth) {
    while(!infinite && op(f)==PIECE && depth++<12) {
        E cond=left(f),arms=right(f);
        if(op(cond)<EQ || op(cond)>NE) break;
        if(!depends(cond,x)) {
            E y=directed_case(left(arms),x,at,side,false,depth);
            E n=directed_case(right(arms),x,at,side,false,depth);
            return piece(cond,y,n);
        }
        E local=add(at,side>0?x:neg(x));
        E gap=branches(sub(subst(left(cond),x,local),subst(right(cond),x,local)),x,false);
        bool distinct=left(arms)!=right(arms) && op(left(arms))==NUM && op(right(arms))==NUM;
        int s=limit_wave_sign69(gap,x,distinct?op(cond):0,NULL);
        if(s>1) s=sign(lead(gap,x,true));
        f=limit_compare613(op(cond),s)?left(arms):right(arms);
        if(!depends(f,x) && !contains_kind(f,PIECE)) {
            if(!contains_kind(f,WIDE)) f=subst(f,x,local);
            return local_limit(branches(f,x,true),x);
        }
    }
    if(infinite) {
        int saved=mark();
        E t=var('~'),g=exp_coordinate(f,x,t,side);
        /* Once x is absent it can safely name the new coordinate.
           The mixed-scale solver reserves non-letter symbols for
           internal substitutions and would reject t as a parameter. */
        if(g!=f && !depends(g,x)) return local_limit(branches(subst(g,t,x),x,true),x);
        rewind_pool(saved);
    }
    E h=side>0?x:neg(x);
    E local=infinite?divide(one(),h):add(at,h);
    E g=subst(f,x,local);
    extern E limit_hyper621(E,E);
    E r=limit_hyper621(g,x);
    if(r) return r;
    /* Folding ln A - ln B into ln(A/B) can hide a common logarithmic
       coordinate in a Gamma quotient. Try it while still explicit. */
    if(contains_kind(g,GAMMA_FN) && contains_kind(g,LOG)) {
        extern E cas_log_jet710(E,E,E,int);
        CasCheckpoint c=cas_checkpoint();
        r=cas_log_jet710(g,x,zero(),1);
        scratch_release(c.mem);
        if(r) return retain_expr(c.pool,r);
        rewind_pool(c.pool);
    }
    g=branches(g,x,true);
    return local_limit(g,x);
}
static E directed(E f,E x,E at,int side,bool infinite) {
    return directed_case(f,x,at,side,infinite,0);
}
E advanced_limit(E f,E x,E point,int side) {
    if(!cas_scalar_input(point) || contains_kind(point,IMAG)) return fail("Need real point");
    if(!depends(f,x)) {
        if((contains_kind(f,ASIN) || contains_kind(f,ACOS)) && !contains_kind(f,PIECE))
            branches(f,x,true);
        return f;
    }
    if(op(point)==INF || (op(point)==NEG && op(left(point))==INF)) {
        extern E cas_limit_tail(E,E,int);
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        E r=first_shift(f,x,op(point)==INF?1:-1);
        if(!r) {
            cas_rewind(mem,saved);
            r=cas_limit_tail(f,x,op(point)==INF?1:-1);
        }
        scratch_release(mem);
        if(r) return retain_expr(saved,r);
        rewind_pool(saved);
    }
    if(op(point)==INF) return directed(f,x,point,1,true);
    if(op(point)==NEG && op(left(point))==INF)
        return directed(f,x,point,-1,true);
    if(side) return directed(f,x,point,side,false);
    E l=directed(f,x,point,-1,false),r=directed(f,x,point,1,false);
    extern E cas_limit_join710(E,E);
    return cas_limit_join710(l,r);
}
