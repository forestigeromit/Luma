/* A convergent series is often printed as a closed formula guarded by
   piece(..., formula, diverges). Before substitutions can cancel equal
   factors, test the guard on the requested punctured ray. The value of
   an isolated endpoint says nothing about the ray approaching it. */
#include "qfield.h"

extern bool limit_compare613(int,int);
enum { UNKNOWN=2 };

/* The sign of P(at+h) is the sign of its first nonzero coefficient,
   times the sign of h for every root removed by synthetic division. */
static int poly_sign(QPoly *p,E at,int side,bool tail)
{
    int d=p->d,s=1;
    if(tail){
        E c=p->c[d];
        if(isint(c,0)) return 0;
        return (num(c)<0?-1:1)*(d%2?side:1);
    }
    for(;d>=0;d--,s*=side){
        E c=p->c[d];
        for(int j=d-1;j>=0;j--){
            E a=p->c[j];
            p->c[j]=c;
            c=cas_add_mul(a,c,at);
            if(op(c)!=NUM) return UNKNOWN;
        }
        if(num(c)) return num(c)<0?-s:s;
    }
    return 0;
}

/* An exact endpoint displacement may be far below one ulp of
   the radius. Compare the displacement directly before taking |at|. */
static int gap(E at,E b)
{
    if(op(at)==NEG) return -gap(left(at),neg(b));
    if(op(at)==ADD || op(at)==SUB){
        E a=left(at),v=right(at);
        if(a==b) return (op(at)==SUB?-1:1)*cas_strict_sign(v);
        if(op(at)==ADD && v==b) return cas_strict_sign(a);
    }
    return cas_strict_sign(sub(at,b));
}

static int compare(E condition,E x,E at,int side,bool tail)
{
    E a=left(condition),b=right(condition);
    /* Strictly increasing positive bases near the Abel endpoint.
       Compare exp(h) with 1 via h, without forming 1+tiny.
       Cases at q=-1 must also be excluded on the outer ray. */
    E z=op(a)==ABS?left(a):a;
    if(op(b)==NUM && op(z)==EXP){
        if(num(b)<=0) return 1;
        if(isint(b,1)){a=left(z);b=integer(0);}
    } else if(op(b)==NUM && op(at)==NUM && num(at)>0 &&
              left(z)==x && (op(z)==SQRT || (op(z)==POW && cas_exact_num(right(z))>0))){
        if(num(b)<=0) return 1;
        if(isint(b,1)) a=x;
    }
    if(op(b)==NUM && (a==x || (op(a)==ABS && left(a)==x))){
        if(tail) return a==x?side:1;
        E v=a==x?at:unary(ABS,at);
        if(op(v)==REAL){
            double t=scalar(v),r=scalar(b);
            if(t<r || t>r) return t<r?-1:1;
            if(den(b)!=1) return UNKNOWN;
        } else {
            if(op(v)==NUM){
                int64_t l=(int64_t)num(v)*den(b),r=(int64_t)num(b)*den(v);
                if(l!=r) return l<r?-1:1;
            } else {
                int s=gap(at,b);
                if(a==x) return s?s:UNKNOWN;
                if(s>0 || num(b)<0) return 1;
                int t=gap(at,neg(b));
                if(t<0) return 1;
                return s<0 && t>0?-1:UNKNOWN;
            }
        }
        if(a==x) return side;
        return isint(b,0)?1:scalar(at)<0?-side:side;
    }
    if(!tail && op(at)!=NUM) return UNKNOWN;
    if(op(a)==ABS && op(b)==NUM){
        if(num(b)<0) return 1;
        a=node(POW,left(a),integer(2));
        b=node(POW,b,integer(2));
    }
    QFrac *q=scratch_try(sizeof *q);
    if(!q || !qf_read(node(SUB,a,b),x,q)) return UNKNOWN;
    int p=poly_sign(&q->p,at,side,tail),r=poly_sign(&q->q,at,side,tail);
    return p==UNKNOWN || r==UNKNOWN || !r?UNKNOWN:p*r;
}

/* The divergence of an oscillating exponent by itself says
   nothing about the full limit. Only admit regular trig phases. */
static bool regular744(E f,E x,E at)
{
    int k=op(f);
    if(k<ADD) return true;
    if(k>=SIN && k<=TAN) return op(at)==NUM && polynomial_order(left(f),x)>=0;
    return regular744(left(f),x,at) && regular744(right(f),x,at);
}

/* A zero handle means undetermined. A returned numeric zero
   certifies approach from above, including exponentially flat
   orders. A negative result invalidates the leading power only. */
E cas_log_order744(E p,E x,E at,int side)
{
    extern E advanced_limit(E,E,E,int);
    if(op(p)==NEG && op(left(p))==EXP) return integer(-1);
    if(!regular744(p,x,at)){
        if(!contains_kind(at,INF)) return 0;
        p=subst(p,x,divide(integer(op(at)==INF?1:-1),x));
        at=integer(0); side=1;
        if(!regular744(p,x,at)) return 0;
    }
    E z=advanced_limit(divide(integer(1),p),x,at,side);
    if(op(z)==INF) return integer(0);
    if(isint(z,0)) z=advanced_limit(p,x,at,side);
    else if(op(z)==NUM && num(z)>0) return divide(integer(1),z);
    return (op(z)==NEG && op(left(z))==INF) || cas_strict_sign(z)<0?integer(-1):0;
}

/* Guard and evaluation must agree on the same punctured ray.
   A zero-weight guard may put the held sum in the false arm. */
E cas_sum_arm745(E f,E x,E at,int side,bool tail)
{
    E a=left(f),b=right(f);
    if(op(a)<EQ || op(a)>NE || !depends(a,x)) return 0;
    if(tail) side=op(at)==INF?1:-1;
    CasCheckpoint c=cas_checkpoint();
    int d=compare(a,x,at,side,tail);
    if(d==UNKNOWN && isint(right(a),0) && !contains_kind(left(a),FINITE_SUM) &&
       contains_kind(b,FINITE_SUM)){
        cas_rewind(c.mem,c.pool);
        E p=left(a);
        if(isint(at,0) && contains_kind(p,ABS))
            p=subst(p,unary(ABS,x),side<0?neg(x):x);
        if(isint(p,0)) d=0;
        else if(contains_kind(p,SIN) || contains_kind(p,COS)){
            extern int limit_wave_sign69(E,E,int,bool *);
            E h=side<0?neg(x):x;
            int s=limit_wave_sign69(subst(p,x,tail?divide(integer(1),h):add(at,h)),x,0,NULL);
            if(s<=1) d=s;
        }
        if(d==UNKNOWN){
            E y=cas_log_order744(p,x,at,side);
            if(y) d=num(y)<0?-1:1;
        }
    }
    cas_rewind(c.mem,c.pool);
    return d==UNKNOWN?0:limit_compare613(op(a),d)?left(b):right(b);
}

static bool outside(E f,E x,E at,int side,bool tail)
{
    tick();
    int k=op(f);
    if(k==DIVERGES) return true;
    if(k<ADD || k==FINITE_SUM || k==FINITE_PRODUCT || k==ROOTSUM) return false;
    E a=left(f),b=right(f);
    if(k==PIECE){
        E y=cas_sum_arm745(f,x,at,side,tail);
        return y && outside(y,x,at,side,tail);
    }
    return outside(a,x,at,side,tail) || (b && b!=a && outside(b,x,at,side,tail));
}

void cas_limit_domain710(E f,E x,E at,int side)
{
    bool tail=op(at)==INF || (op(at)==NEG && op(left(at))==INF);
    if(tail) side=op(at)==INF?1:-1;
    if((side<=0 && outside(f,x,at,-1,tail)) ||
       (side>=0 && outside(f,x,at,1,tail))) fail("Limit domain");
}
