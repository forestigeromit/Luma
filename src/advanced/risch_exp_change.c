/* Pull back through t=exp(q*x), q nonzero rational. The inverse
   x=ln(t)/q is elementary on the whole positive half-axis. A
   primitive in either direction gives one in the other, including
   for negative conclusions. No expansion of upper trig functions. */
#include "integrate.h"
#include "qfield.h"
extern E risch_base_tangent(E,E,E,E,bool *);

static E slope(E f,E x) {
    if(f==x) return integer(1);
    if(op(f)==NEG) { E u=slope(left(f),x);return u?neg(u):0; }
    if(op(f)==MUL && op(left(f))==NUM && right(f)==x) return left(f);
    if(op(f)==MUL && op(right(f))==NUM && left(f)==x) return right(f);
    if(op(f)==DIV && left(f)==x && op(right(f))==NUM && !isint(right(f),0))
        return divide(integer(1),right(f));
    return 0;
}
static int exponent(E a,E x) {
    if(op(a)==DIV && isint(left(a),1) && right(a)==x) return -1;
    E b=right(a);
    return op(a)==POW && left(a)==x && cas_exact_den(b)==1 &&
           num(b)>=-31 && num(b)<=31 ? num(b):0;
}
static E find_exp(E f,E x,int level,E *monomial) {
    tick();
    int k=op(f);
    if(k<ADD || k>ABS) return 0;
    if(k==EXP && level) {
        E a=slope(left(f),x);
        if(a && op(a)==NUM && num(a)) return a;
        if(!*monomial && exponent(left(f),x)) *monomial=left(f);
    }
    E v=find_exp(left(f),x,level+(k==EXP),monomial);
    return v || !right(f)?v:find_exp(right(f),x,level+(k==EXP),monomial);
}
typedef struct { E x,q,inverse; } Direction;

static E rewrite(E f,const Direction *r);
static E split(E f,const Direction *r,E *where) {
    tick();
    int k=op(f);
    E a=slope(f,r->x);
    if(a) {
        E n=divide(a,r->q);
        if(cas_exact_den(n)!=1) return 0;
        *where=add(*where,n);
        return integer(0);
    }
    if(k==ADD || k==SUB) {
        E n=integer(0),u=split(left(f),r,where);
        E v=split(right(f),r,&n);
        if(!u || !v) return 0;
        *where=binary(k,*where,n);
        if(isint(v,0)) return u;
        if(isint(u,0)) return k==ADD?v:node(NEG,v,0);
        return node(k,u,v);
    }
    return rewrite(f,r);
}
static E rewrite(E f,const Direction *r) {
    tick();
    if(f==r->x) return r->inverse;
    int k=op(f);
    if(k<ADD) return f;
    if(k==EXP) {
        E n=integer(0),g=split(left(f),r,&n);
        if(!g || op(n)!=NUM) return 0;
        E h=power(r->x,n);
        if(isint(g,0)) return h;
        E u=node(EXP,g,0);
        return isint(n,0)?u:node(MUL,h,u);
    }
    if(k>ABS) return 0;
    E a=rewrite(left(f),r),b=right(f);
    if(b) b=rewrite(b,r);
    return a && (b || !right(f))?node(k,a,b):0;
}

static E translate(E f,E x,E lo,E hi,E q,bool *proved) {
    Direction r={x,q,divide(node(LOG,x,0),q)};
    E g=rewrite(f,&r);
    if(!g) return 0;
    if(num(q)<0) { E t=lo;lo=hi;hi=t; }
    E arg=mul(q,x);
    g=node(DIV,g,arg);
    int mem=scratch_mark();
    E y=risch_base_tangent(g,x,integer(lo?1:0),hi?integer(1):0,proved);
    scratch_release(mem);
    return y?cas_guarded_subst(y,x,node(EXP,arg,0)):0;
}

/* The auxiliary descent via z=x^n calls the simplifying substitution
   helper. Use it only on meromorphic real inputs with no branch cuts.
   Zeros of nonzero denominators can only omit isolated points. */
static bool regular(E f,E x) {
    tick();
    int k=op(f);
    if(k<ADD) return f==x || k==NUM || k==PI;
    if(k==POW && (cas_exact_den(right(f))!=1)) return false;
    if(k>NEG && !(k>=SIN && k<=TAN) && !(k>=SINH && k<=EXP)) return false;
    return regular(left(f),x) && (!right(f) || regular(right(f),x));
}
E risch_exp_change(E f,E x,E lo,E hi,bool *proved) {
    if((lo && !isint(lo,0)) || (hi && !isint(hi,0))) return 0;
    E u=0,q=find_exp(f,x,0,&u);
    if(q) return translate(f,x,lo,hi,q,proved);
    if(!u || !regular(f,x)) return 0;
    int n=exponent(u,x),weight=0;
    E t=var('~'),a;
    E g=cas_pull_factor(f,x,u,t,&a,&weight);
    if(!g || isint(a,0) || weight%n) return 0;
    if(weight) g=mul(g,power(t,integer(weight/n)));
    if(n%2==0) { lo=integer(0);hi=0; }
    E y=translate(g,t,lo,hi,integer(1),proved);
    return y?mul(a,cas_guarded_subst(y,t,u)):0;
}
