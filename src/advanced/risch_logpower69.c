/* Exact and logarithmic differentials with non-rational exponents.
   On each open real branch, g^(a+k) = g^a g^k for integral k.
   Treat all remaining powers, exponentials and constants as free
   generators. A rational identity in these generators suffices, even
   if some of the generators turn out to be dependent. */
#include "qfield.h"

enum { FACTORS=9 };
typedef struct { E v[QF_DIM]; int n,budget; } Field;
typedef struct { E v[FACTORS]; int n; } Factors;
static E one(void) { return integer(1); }
static bool whole(E e) { return cas_exact_den(e)==1; }

/* Avoid speculative differentiation of unsupported operations,
   non-exact numbers or unbounded input trees. */
static bool safe(E e,int *budget,int depth) {
    if(!depth || --*budget<0) return false;
    int k=op(e);
    if(k<ADD) return k==NUM || k==VAR || k==PI || k==EULER;
    if(k>ABS || (k>=EQ && k<=NE)) return false;
    return safe(left(e),budget,depth-1) &&
        (!right(e) || safe(right(e),budget,depth-1));
}
/* Classify only proved irrational constants. Positive codes have
   zero algebraic trace: 1 denotes a sum, d>=2 a pure radical of
   degree d up to a rational scalar. Negative codes distinguish a
   general algebraic irrational (-1) and a transcendental (-2).
   For a rational power u^(m/d), a prime of valuation one in u
   forces degree d by taking norms. Check only small primes. */
static bool simple_val(int n) {
    for(int i=2;i<=31;i++) if(n%i==0) return n/i%i!=0;
    return false;
}
static bool square(int n) {
    unsigned p=(unsigned)(sqrt(n)+0.5);
    return p*p==(unsigned)n;
}
/* Baker, Linear forms in the logarithms of algebraic numbers (III),
   Mathematika 14 (1967). A nonzero algebraic linear combination of
   logarithms of nonzero algebraic numbers is transcendental. Use real
   logs of certified positive algebraics and pi=-i*Log(-1), with the
   value i*pi of that complex logarithm. Admit no products of logs or
   assumptions about e and pi. The sign check is on the entire linear
   form, including any cancelling terms, before rational translation. */
static bool algebraic76(E f) {
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==NUM) return true;
    if(k==NEG) return algebraic76(a);
    if(k==SQRT || (k==POW && op(b)==NUM))
        return algebraic76(a) && cas_strict_sign(a)>0;
    return k>=ADD && k<=DIV && algebraic76(a) && algebraic76(b) &&
           (k!=DIV || cas_strict_sign(b));
}
static bool log_form76(E f) {
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==PI) return true;
    if(k==LOG) return algebraic76(a) && cas_strict_sign(a)>0;
    if(k==NEG) return log_form76(a);
    if(k==ADD || k==SUB) return log_form76(a) && log_form76(b);
    if(k==MUL) return (log_form76(a) && algebraic76(b)) ||
                      (algebraic76(a) && log_form76(b));
    return k==DIV && log_form76(a) && algebraic76(b) && cas_strict_sign(b);
}
static int irr(E f) {
    tick();
    CasView v=cas_view(f);
    int k=v.kind;
    E a=v.x,b=v.y;
    if(k==PI || k==EULER) return -2;
    if(k==LOG && cas_exact_num(a)>0 && !isint(a,1)) return -2;
    if(k==SQRT && cas_exact_num(a)>0)
        return square(num(a)) && square(den(a))?0:2;
    if(k==POW && cas_exact_den(b)>1 && cas_exact_num(a)>0 &&
       (simple_val(num(a)) || simple_val(den(a)))) return den(b);
    if(k==NEG) return irr(a);
    if((k==ADD || k==SUB) && log_form76(f) && cas_strict_sign(f)) return -2;
    if(k<ADD || k>DIV) return 0;
    if(op(a)==NUM || op(b)==NUM) {
        if(op(a)!=NUM) { E t=a; a=b; b=t; }
        int m=irr(b);
        if(!num(a)) return 0;
        /* A rational translation or the reciprocal of a sum can
           have nonzero trace, even though still irrational. */
        return (m>0 && k<MUL) || (m==1 && k==DIV)?-1:m;
    }
    int m=irr(a);
    if(!m) return 0;
    int n=irr(b);
    if(!n) return 0;
    /* An algebraic irrational paired with a transcendental
       preserves transcendence. Two transcendentals need not. */
    if((m==-2)!=(n==-2)) return -2;
    if(m>0 && n>0 && (k==ADD || k==SUB) && cas_strict_sign(f)) return 1;
    return 0;
}
bool risch_irrational69(E f) {
    return irr(f)!=0;
}
static E offset(E *a) {
    int k=op(*a);
    if(k==NUM) { E b=*a; *a=0; return b; }
    if((k==ADD || k==SUB) && op(right(*a))==NUM) {
        E b=right(*a); *a=left(*a);
        return k==ADD?b:neg(b);
    }
    return integer(0);
}
static E formal(Field *v,E f) {
    tick();
    if(--v->budget<0) return 0;
    int k=op(f);
    if(k==NUM) return f;
    E a=left(f),b=right(f);
    if(k==EXP && op(a)==MUL && whole(left(a)) && num(left(a))>1 && num(left(a))<=32) {
        E h=formal(v,node(EXP,right(a),0));
        return h?node(POW,h,left(a)):0;
    }
    if(k==POW && cas_exact_den(b)>1 && num(b)!=1 && num(b)<=32 && num(b)>=-32) {
        E h=formal(v,power(a,rat(1,den(b))));
        return h?node(POW,h,integer(num(b))):0;
    }
    if(k>=ADD && k<=NEG && (k!=POW || whole(b))) {
        E h=formal(v,a);
        if(!h) return 0;
        E r=b && k!=POW?formal(v,b):b;
        return b && !r?0:node(k,h,r);
    }
    for(int i=0;i<v->n;i++) {
        E p=v->v[i];
        if(p==f) return f;
        if(k!=POW || op(p)!=POW || a!=left(p)) continue;
        E u=b,w=right(p),m=offset(&u),n=offset(&w);
        if(u!=w) continue;
        E d=sub(m,n);
        if(!whole(d) || num(d)<-32 || num(d)>32) continue;
        if(!num(d)) return p;
        E h=formal(v,a);
        return h?node(MUL,p,node(POW,h,d)):0;
    }
    if(v->n==QF_DIM) return 0;
    v->v[v->n++]=f;
    return f;
}
static bool match(E a,E b) {
    if(contains_kind(a,REAL) || contains_kind(b,REAL)) return false;
    /* Strip syntactically common factors without dividing by their
       values. Only the remaining equality is needed. */
    while(op(a)==MUL && op(b)==MUL) {
        if(left(a)==left(b)) { a=right(a); b=right(b); }
        else if(left(a)==right(b)) { a=right(a); b=left(b); }
        else if(right(a)==right(b)) { a=left(a); b=left(b); }
        else if(right(a)==left(b)) { a=left(a); b=right(b); }
        else break;
    }
    if(a==b) return true;
    int save=mark();
    Field v={.budget=300};
    E f=formal(&v,node(SUB,a,b));
    bool ok=f && scratch_available()>4096 && qf_multivariate(f,v.v,v.n)==1;
    rewind_pool(save);
    return ok;
}
static void collect(Factors *t,E f,bool inv) {
    if(t->n>=FACTORS) return;
    int k=op(f);
    if(k==MUL || k==DIV) {
        collect(t,left(f),inv);
        collect(t,right(f),inv^(k==DIV));
    } else if(k==NEG) {
        collect(t,integer(-1),false);
        collect(t,left(f),inv);
    } else if(!isint(f,1)) t->v[t->n++]=inv?divide(one(),f):f;
}
static E rest(const Factors *t,int skip) {
    E a=one();
    for(int i=0;i<t->n;i++) if(i!=skip) a=mul(a,t->v[i]);
    return a;
}
static E derivative(E a,E x) {
    /* Differentiate negative powers without squaring their denominator. */
    if(op(a)==DIV && isint(left(a),1) && op(right(a))==POW &&
       whole(right(right(a))) && num(right(right(a)))>0 && num(right(right(a)))<=30)
        return diff(node(POW,left(right(a)),neg(right(right(a)))),x);
    return diff(a,x);
}
/* Given one summand U A' and another A U', the undifferentiated
   factors suggest A and U. Both companion derivatives are required. */
static E product(E f,E x) {
    Factors r={0},s={0};
    collect(&r,left(f),false);
    collect(&s,right(f),false);
    if(r.n>=FACTORS || s.n>=FACTORS) return 0;
    for(int i=0;i<r.n;i++) {
        E a=r.v[i];
        if(!depends(a,x)) continue;
        int mem=mark();
        E da=derivative(a,x),u=rest(&r,i);
        for(int j=0;j<s.n;j++) {
            E b=s.v[j];
            if(!depends(b,x)) continue;
            int t=mark();
            E v=rest(&s,j);
            if(op(f)==SUB) v=neg(v);
            if(match(v,da) && match(u,derivative(b,x))) return mul(a,b);
            if(match(v,neg(da)) && match(u,neg(derivative(b,x)))) return neg(mul(a,b));
            rewind_pool(t);
        }
        rewind_pool(mem);
    }
    return 0;
}
/* In an exponential sum with a common power base, multiply the
   differential by g/g' first. This preserves the original power
   nodes and can eliminate g from the identity test. */
static E weighted(E f,E x,E *base) {
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(!depends(f,x)) return integer(0);
    if(k==POW && !depends(b,x)) {
        if(*base && *base!=a) return 0;
        *base=a;
        return mul(b,f);
    }
    if(k==NEG || k==ADD || k==SUB || k==MUL || k==DIV) {
        if(k==DIV && depends(b,x)) return 0;
        E h=weighted(a,x,base);
        if(!h || k==NEG) return h?neg(h):0;
        if(k==DIV) return divide(h,b);
        E r=weighted(b,x,base);
        return !r?0:k==MUL?add(mul(a,r),mul(b,h)):binary(k,h,r);
    }
    return 0;
}
/* Clear exactly one visible pole h^n. For a trial numerator w the
   lower-field equation is h*w' - (n-1)h'*w = h^n f. This includes
   the product of a hyperexponential with a rational function. */
static E pole(const Factors *t,int pos,E x,E h,E dh,int n,E r) {
    E l=integer(n-1),m=mul(l,dh);
    for(int j=0;j<t->n;j++) {
        E z=t->v[j];
        if(j==pos || (op(z)!=ADD && op(z)!=SUB)) continue;
        Factors p={0};
        collect(&p,right(z),false);
        if(p.n>=FACTORS) continue;
        E a=one();
        for(int i=0;i<t->n;i++) if(i!=pos && i!=j) a=mul(a,t->v[i]);
        for(int i=-1;i<p.n;i++) {
            E u=i<0?x:p.v[i];
            if(!depends(u,x) || op(u)==DIV) continue;
            int before=mark();
            E w=mul(a,u);
            E f=sub(mul(h,diff(w,x)),mul(m,w));
            if(match(r,f)) return divide(w,power(h,l));
            if(match(r,neg(f))) return neg(divide(w,power(h,l)));
            rewind_pool(before);
        }
    }
    return 0;
}
static E pull(E f,E x) {
    Factors t={0};
    collect(&t,f,false);
    if(t.n>=FACTORS) return 0;
    for(int i=0;i<t.n;i++) {
        E z=t.v[i];
        if(op(z)!=DIV || !isint(left(z),1)) continue;
        E h=right(z);
        int n=1;
        if(op(h)==POW && whole(right(h))) {
            n=num(right(h));
            if(n<1 || n>32) continue;
            h=left(h);
        }
        if((op(h)!=ADD && op(h)!=SUB) || !depends(h,x)) continue;
        int mem=mark();
        E u=rest(&t,i),v=diff(h,x),g=0,b=weighted(h,x,&g);
        E a=0;
        if(b && g) {
            for(int j=0;j<t.n;j++)
                if(i!=j && op(t.v[j])==DIV && isint(left(t.v[j]),1) && right(t.v[j])==g) {
                    Factors q=t; q.v[j]=one();
                    a=rest(&q,i);
                    break;
                }
            b=mul(b,diff(g,x));
        }
        /* A scalar outside the differentiated sum is another candidate
           residue. Its value still has to satisfy the full identity. */
        E scale=one();
        for(int j=0;j<t.n;j++)
            if(!depends(t.v[j],x)) scale=mul(scale,t.v[j]);
        E trial[3]={one(),integer(1-n),scale};
        for(int j=0;j<6;j++) {
            if((j/2==1 && n<=2) || (j/2==2 && (isint(scale,1) || isint(scale,-1)))) continue;
            E c=trial[j/2];
            if(j&1) c=neg(c);
            if(match(u,mul(c,v)) || (a && match(a,mul(c,b)))) {
                if(n==1) return mul(c,cas_log_abs(h));
                return divide(divide(c,integer(1-n)),cas_pow_int(h,n-1));
            }
        }
        if(n>1) {
            E y=pole(&t,i,x,h,v,n,u);
            if(y) return y;
        }
        rewind_pool(mem);
    }
    return 0;
}

/* Set z=log x, and let K be the fraction field of the Laurent
   monomials exp(b*z) on a Z-basis of the exponent group. Trace zero
   excludes 1 from the Q-span, so exp(z) is a new exponential and
   integration of exp(z)/P requires (D+1)y=1/P in K. Each irreducible
   non-unit in the reduced denominator H of y acquires one more
   multiplicity on differentiation (D acts diagonally with distinct
   weights). Hence P=H*rad(H) up to a unit. The top and bottom
   monomials of y survive D+1 for any generic ordering: their weights
   cannot be -1. Comparing widths forces width(numer(y))+width(rad H)
   to be zero. This excludes every non-monomial P, including repeated
   factors. Positive summands ensure unequal powers cannot cancel. */
static bool spectrum(E f,E x,E *first,bool *distinct) {
    CasView v=cas_view(f);
    if(v.kind==ADD) return spectrum(v.x,x,first,distinct) && spectrum(v.y,x,first,distinct);
    if(v.kind!=POW || v.x!=x) return false;
    E a=*first,b=v.y;
    int d=irr(b);
    if(d<=0) return false;
    if(op(b)==DIV && op(right(b))==NUM) b=mul(divide(one(),right(b)),left(b));
    if(!a) *first=b;
    else if(!*distinct) {
        extern int risch_cut_compare(E,E);
        int h=irr(a),c=risch_cut_compare(a,b);
        if((h>1 && d>1 && d!=h) || c==1 || c==-1 ||
           (op(a)==POW && op(b)==POW && right(a)==right(b) && left(a)!=left(b)) ||
           (cas_strict_sign(a)*cas_strict_sign(b)<0)) *distinct=true;
    }
    return true;
}
/* Polynomial with at least one zero. For a pure irrational power with
   no other factor require at least two distinct zeros. */
static bool roots(E g,E x,int need) {
    QFrac p;
    if(qf_read(g,x,&p))
        return !p.q.d && p.p.d>=need && (need==1 || squarefree_mod(p.p.c,p.p.d));
    CasView v=cas_view(g);
    if(need==1 && v.kind==MUL && v.y==x && irr(v.x)) return true;
    if((v.kind!=ADD && v.kind!=SUB) || depends(v.y,x) ||
       !(cas_strict_sign(v.y) || irr(v.y))) return false;
    return (need==1 && v.x==x) ||
        (op(v.x)==POW && left(v.x)==x && whole(right(v.x)) && num(right(v.x))>=need);
}

/* For T=g^a the residue of 1/(1+T) at T=-1 is -g/(a*g'),
   nonconstant for nonconstant polynomial g. T/(1+T) has the
   opposite residue. The extra x in x*(1+x^a) changes that residue
   to a constant; then substitute T, or x^(1-a) for x+x^a. */
static E binomial(E n,E d,E x,bool *proved) {
    E h=op(d)==MUL && left(d)==x?right(d):d;
    if(op(h)!=ADD) return 0;
    E t=right(h),u=left(h);
    if(t==x || isint(t,1)) { E swap=t; t=u; u=swap; }
    CasView p=cas_view(t);
    if(p.kind==POW && irr(p.y)) {
        E a=p.y,g=p.x;
        if(isint(u,1) && (isint(n,1) || t==n)) {
            if(h==d) *proved=roots(g,x,1);
            else if(g==x) {
                E y=divide(unary(LOG,h),a);
                return n==t?y:sub(unary(LOG,x),y);
            }
        } else if(h==d && u==x && g==x && isint(n,1)) {
            E b=sub(one(),a);
            return divide(unary(LOG,add(one(),power(x,b))),b);
        }
    }
    if(!*proved && h==d && isint(n,1)) {
        bool distinct=false;
        E first=0;
        *proved=spectrum(h,x,&first,&distinct) && distinct;
    }
    return 0;
}

/* For T=g^a*exp(p), g nonconstant polynomial, a proved irrational,
   elementary integration of r*T requires y'+(a*g'/g+p')*y=r in C(x).
   A simple pole of r away from g's zeros is impossible. When r=1, y
   must be polynomial and vanish at every zero of g; its degree at
   infinity must be 1-deg(p). For a logarithmic or inverse tangent
   multiplier and g=x, integrate by parts to test x*r' instead. */
static bool obstruction(E f,E x) {
    CasView v=cas_view(f);
    E denominator=v.kind==DIV && op(v.x)==MUL?v.y:0;
    if(denominator) v=cas_view(v.x);
    bool div=v.kind==DIV;
    E t=v.kind==POW?f:v.x,r=v.y;
    CasView factor=cas_view(t);
    if(factor.kind!=POW || !irr(factor.y)) {
        if(v.kind!=MUL) return false;
        factor=cas_view(r);
        if(factor.kind!=POW || !irr(factor.y)) return false;
        r=t;
    }
    E g=factor.x;
    if(v.kind==POW) return roots(g,x,2);
    if(denominator) r=node(DIV,r,denominator);
    CasView w=cas_view(r);
    if(!div && (w.kind==EXP || (w.kind==POW && cas_exact_num(w.x)>0 && !isint(w.x,1))))
        return roots(w.kind==EXP?w.x:w.y,x,1) && roots(g,x,1);
    if(g==x && (div || w.kind==LOG)) {
        CasView d=cas_view(div?r:w.x);
        if((d.kind==ADD || d.kind==SUB) && d.x==x && !depends(d.y,x) &&
           (cas_strict_sign(d.y) || irr(d.y))) return true;
    }
    if(div) r=node(DIV,one(),r);
    else if(g==x && (w.kind==LOG || w.kind==ATAN)) r=mul(x,diff(r,x));
    QFrac u,p;
    QPoly h;
    if(!qf_read(r,x,&u) || !u.q.d) return false;
    /* For r=c/q, g=x, q(0)!=0, a pole of multiplicity m in q
       contributes at most m-1 to the denominator of y. Its numerator
       then has degree at most 1-deg(rad q), yet must vanish at 0. */
    if(g==x && !u.p.d && !isint(u.q.c[0],0)) return true;
    return squarefree_mod(u.q.c,u.q.d) && qf_read(g,x,&p) && !p.q.d && p.p.d &&
           qp_gcd(&h,&u.q,&p.p) && h.d<u.q.d;
}

E risch_logpower69(E f,E x,bool *proved) {
    int k=op(f);
    if(k!=ADD && k!=SUB && k!=NEG && k!=DIV && k!=MUL && k!=POW) return 0;
    int budget=160,save=mark();
    if(!safe(f,&budget,24) || scratch_available()<6000) return 0;
    E y=(k==ADD || k==SUB)?product(f,x):k==POW?0:pull(f,x);
    if(!y && k==DIV) y=binomial(left(f),right(f),x,proved);
    if(!y && !*proved && (k==MUL || k==DIV || k==POW)) *proved=obstruction(f,x);
    return retain_expr(save,y);
}


/* Solve G=A H'+B H with H polynomial in x and the parameters. Two
   substitutions for the non-polynomial generators eliminate H' from
   the formal identity. They merely suggest a candidate: the full
   identity must hold before any primitive can be returned. Thus no
   independence, nonvanishing or numerical assumptions are needed. */
static E image77(const Field *v,E f,E x,int trial) {
    if(!f || op(f)==NUM) return f;
    for(int i=0;i<v->n;i++) if(v->v[i]==f) {
        if(f==x || !depends(f,x)) return f;
        return integer(trial?i+2:1);
    }
    int k=op(f);
    E a=image77(v,left(f),x,trial);
    return node(k,a,k==NEG?0:image77(v,right(f),x,trial));
}
static E determinant77(E a,E b,E c,E d) {
    return node(SUB,node(MUL,a,d),node(MUL,b,c));
}
/* A visible denominator D^n also permits H=J/D^(n-1). The
   denominator is already excluded in the original differential. */
static E denominator77(E f,E x) {
    if(op(f)==DIV) {
        E d=right(f);
        if(op(d)==POW && whole(right(d)) && num(right(d))>=2 &&
           num(right(d))<=8 && polynomial_order(left(d),x)>0)
            return cas_pow_int(left(d),num(right(d))-1);
    }
    if(op(f)==NEG || op(f)==DIV) return denominator77(left(f),x);
    if(op(f)!=MUL) return 0;
    E d=denominator77(left(f),x);
    return d?d:denominator77(right(f),x);
}
static E multiplier77(E a,E b,E g,E x) {
    Field w={.budget=320};
    E u=formal(&w,a),v=formal(&w,b),r=formal(&w,g);
    if(!u || !v || !r) return 0;
    E s=image77(&w,u,x,0),t=image77(&w,u,x,1);
    E den=determinant77(image77(&w,v,x,0),image77(&w,v,x,1),s,t);
    E num=determinant77(image77(&w,r,x,0),image77(&w,r,x,1),s,t);
    E h=qf_param_div626(num,den,w.v,w.n);
    if(!h) {
        E d=denominator77(g,x);
        if(d) h=qf_param_div626(node(MUL,num,d),den,w.v,w.n);
        if(h) h=divide(h,d);
    }
    if(!h || isint(h,0) || scratch_available()<5000) return 0;
    E check=add(mul(a,diff(h,x)),mul(b,h));
    return match(g,check)?h:0;
}
E risch_projection77(E f,E x) {
    if((op(f)!=MUL && op(f)!=DIV && op(f)!=NEG) || scratch_available()<6600) return 0;
    int budget=190;
    if(!safe(f,&budget,28) || contains_kind(f,ABS)) return 0;
    Factors r={0};
    collect(&r,f,false);
    if(r.n>=FACTORS || r.n<2) return 0;
    for(int i=0;i<r.n;i++) {
        int saved=mark();
        E z=r.v[i],p=one();
        if(op(z)==DIV && isint(left(z),1)) { z=right(z);p=integer(-1); }
        int k=op(z);
        if(k!=SQRT && k!=POW && k!=EXP) continue;
        E a=left(z);
        if(!depends(a,x) || polynomial_order(a,x)>=0) continue;
        E g=rest(&r,i);
        if(k==EXP) {
            E h=multiplier77(one(),mul(p,diff(a,x)),g,x);
            if(h) return retain_expr(saved,mul(h,r.v[i]));
        } else if(k==SQRT || (!depends(right(z),x) &&
                  (op(right(z))==NUM || op(right(z))==VAR))) {
            E q=add(one(),mul(p,k==SQRT?rat(1,2):right(z)));
            if(!isint(q,0)) {
                E h=multiplier77(a,mul(q,diff(a,x)),g,x);
                if(h) return retain_expr(saved,mul(h,power(a,q)));
            }
        }
        rewind_pool(saved);
    }
    return 0;
}
