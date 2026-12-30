/* Join two directed limits. Equality needs an exact argument. A close
   decimal evaluation alone is never a reason to return either value. */
#include "qfield.h"
#include <float.h>
extern bool cas_limit_equal710(E,E);
extern bool cas_limit_identity710(E,E);
extern E cas_limit_terms710(E);
extern int cas_limit_fraction710(E,E);
static E offset(E sum,E base) {
    if(op(sum)!=ADD && op(sum)!=SUB) return 0;
    if(left(sum)==base) return right(sum);
    return op(sum)==ADD && right(sum)==base?left(sum):0;
}
#define Z integer(0)
static bool infinite(E f) {
    return op(f)==INF || (op(f)==NEG && op(left(f))==INF);
}

static bool equivalent(E a,E b) {
    if(a==b) return true;
    if(op(a)==DIVERGES || op(b)==DIVERGES || infinite(a) || infinite(b)) return false;
    if(contains_kind(a,REAL) || contains_kind(b,REAL)) return false;
    if((op(a)==NUM || op(a)==WIDE) && (op(b)==NUM || op(b)==WIDE)) return false;
    E d=sub(a,b);
    if(isint(d,0)) return true;
    if(isint(cas_limit_terms710(d),0)) return true;
    E l=cas_limit_terms710(a),r=cas_limit_terms710(b);
    if(l==r && !contains_kind(l,REAL)) return true;
    return cas_limit_identity710(a,b) || cas_limit_equal710(a,b);
}
bool cas_limit_same710(E a,E b) {
    if(a==b) return true;
    CasCheckpoint c=cas_checkpoint();
    bool ok=equivalent(a,b);
    cas_rewind(c.mem,c.pool);
    return ok;
}
static E none(void) { return node(DIVERGES,0,0); }

static E agreement(E a,E b) {
    if(a==b) return a;
    if(op(a)==DIVERGES || op(b)==DIVERGES || infinite(a) || infinite(b)) return none();
    int cmp=cas_limit_fraction710(a,b);
    if(cmp) return cmp>0?b:none();
    E gap=offset(a,b);
    if(!gap) gap=offset(b,a);
    if(gap && !contains_kind(gap,VAR) && !contains_kind(gap,REAL) &&
       (cas_limit_fraction710(gap,Z)<0 || cas_strict_sign(gap))) return none();
    if(cas_limit_same710(a,b)) {
        if(contains_kind(a,WIDE) || contains_kind(b,WIDE)) return b;
        if(isint(sub(a,b),0)) return b;
        E r=cas_limit_terms710(b);
        return contains_kind(r,REAL)?b:r;
    }
    if((op(a)==NUM || op(a)==WIDE) && (op(b)==NUM || op(b)==WIDE)) return none();

    bool parameter=contains_kind(a,VAR) || contains_kind(b,VAR);
    if(parameter) {
        /* A jump proportional to a parameter disappears at its zero.
           Use the original operands when a quotient has a restricted
           domain. Substitution into the returned value checks it again. */
        if(op(b)==ABS && left(b)==a) { E t=a;a=b;b=t; }
        if(op(a)==ABS && left(a)==b)
            return piece(node(GE,b,Z),b,none());
        if(op(a)==ABS && neg(left(a))==b)
            return piece(node(GE,b,Z),b,none());
        if(op(a)==NEG && left(a)==b) a=Z;
        else if(op(b)==NEG && left(b)==a) b=Z;
        else if(op(a)==MUL && op(b)==MUL && right(a)==right(b) &&
           op(left(a))==NUM && op(left(b))==NUM && left(a)!=left(b)) {
            a=right(a); b=Z;
        }
        if(isint(a,0)) { E t=a;a=b;b=t; }
        if(isint(b,0)) {
            while(op(a)==NEG || op(a)==ABS || (op(a)==POW &&
                  cas_exact_den(right(a))==1 && num(right(a))>0)) a=left(a);
            if(op(a)==MUL && op(left(a))==NUM && !isint(left(a),0)) a=right(a);
        }
        E d=sub(a,b);
        if(!contains_kind(d,VAR) && cas_strict_sign(d)) return none();
        return piece(node(EQ,a,b),isint(b,0)?b:a,none());
    }
    double l=numeric(a,0,0),r=numeric(b,0,0);
    if(isfinite(l) && isfinite(r) &&
       fabs(l-r)>128*DBL_EPSILON*fmax(fabs(l),fabs(r))) return none();
    /* Near cancellation may be a true jump of 10^-40, or the
       same constant spelled two ways. Check the exact residual. */
    E d=cas_limit_terms710(sub(a,b));
    if(!contains_kind(d,REAL) && cas_strict_sign(d)) return none();
    if(op(a)==REAL && op(b)==REAL && scalar(a)!=scalar(b)) return none();
    return 0;
}

/* Align conditions before comparing leaves. Opposite predicates on
   identical operands select opposite arms, even for nested results. */
static int relation(E a,E b) {
    if(a==b) return 1;
    int k=op(a),j=op(b);
    if(k<EQ || k>NE || j<EQ || j>NE) return 0;
    if(left(a)==right(b) && right(a)==left(b)) {
        if(j>=LT && j<=GE) j=j<GT?j+2:j-2;
    } else if(left(a)!=left(b) || right(a)!=right(b)) return 0;
    if(k==j) return 1;
    return k+j==EQ+NE?-1:0;
}
static E merge(E a,E b,int *budget) {
    tick();
    if(a==b) return a;
    if(--*budget<0) return 0;
    if(op(a)!=PIECE && op(b)!=PIECE) return agreement(a,b);
    if(op(a)!=PIECE) { E t=a;a=b;b=t; }
    int pair=op(b)==PIECE?relation(left(a),left(b)):0;
    E arms=right(a),other=right(b);
    E y=merge(left(arms),pair>0?left(other):pair<0?right(other):b,budget);
    if(!y) return 0;
    E n=merge(right(arms),pair>0?right(other):pair<0?left(other):b,budget);
    if(!n) return 0;
    return piece(left(a),y,n);
}
E cas_limit_join710(E a,E b) {
    int budget=64;
    E c=merge(a,b,&budget);
    if(!c) return fail("Limit unresolved");
    return op(c)==DIVERGES?fail("Unequal limits"):c;
}
