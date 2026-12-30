/* Contract addition identities in an exact, bounded sum. We only
   remove complete pairs. Unmatched waves remain in their original
   fields. All equalities hold locally where the input is defined. */
#include "qfield.h"

enum { NTERMS=16 };
typedef struct { E t[NTERMS]; bool minus[NTERMS]; int n; } Sum;
static bool collect(Sum *s,E f,bool minus) {
    int k=op(f);
    if(k==NEG) return collect(s,left(f),!minus);
    if(k==ADD || k==SUB) return collect(s,left(f),minus) &&
        collect(s,right(f),minus!=(k==SUB));
    if(s->n==NTERMS) return false;
    s->minus[s->n]=minus;
    s->t[s->n++]=f;
    return true;
}
static bool product(E a,E *u,E *v) {
    if(op(a)==MUL) { *u=left(a); *v=right(a); return true; }
    if(op(a)==POW && isint(right(a),2)) { *u=*v=left(a); return true; }
    return false;
}
/* On every real branch of log(g), g>0. Thus all real logarithms here
   agree with log |g|, including ones with explicit absolute values.
   Only replace a group if its product is provably constant in Q(x).
   Never discard the branch-dependent constant in an atan sum. */
static E logbase(E f,int *m) {
    *m=1;
    if(op(f)==MUL && cas_exact_den(left(f))==1) {
        *m=num(left(f));
        f=right(f);
    }
    if(op(f)!=LOG || *m>12 || *m< -12) return 0;
    E a=left(f);
    return op(a)==ABS?left(a):a;
}
static __attribute__((noinline)) E log_constant(Sum *s,E x) {
    int n=0,m=0;
    for(int i=0;i<s->n;i++) if(logbase(s->t[i],&m)) n++;
    if(n<2) return 0;
    QFrac u,v;
    qp_set(&u.p,integer(1));
    u.q=u.p;
    E rest=integer(0);
    for(int i=0;i<s->n;i++) {
        E f=s->t[i],a=logbase(f,&m);
        if(!a) {
            rest=binary(s->minus[i]?SUB:ADD,rest,f);
            continue;
        }
        if(!qf_read(a,x,&v) || qp_zero(&v.p)) return 0;
        int k=s->minus[i]!=(m<0)?DIV:MUL;
        for(int j=m<0?-m:m;j>0;j--) if(!qf_op(&u,k,&u,&v)) return 0;
    }
    if(u.p.d || u.q.d) return 0;
    E c=qf_expr(&u,x);
    return op(c)==NUM?add(rest,cas_log_abs(c)):0;
}
static E contract(E f,E x);
static E phase(int k,E a,E b) {
    E r=binary(k,a,b);
    return op(r)==ADD || op(r)==SUB?contract(r,0):r;
}
/* Contract matching double angles without expanding unrelated waves.
   C(2u) = 2 C(u)^2 - 1 = 1 +/- 2 S(u)^2, circular or hyperbolic. */
static E double_angle(E a,E b,bool subtr) {
    E c=integer(1);
    if(op(a)==MUL && op(left(a))==NUM) { c=left(a); a=right(a); }
    int k=op(a);
    if((k!=COS && k!=COSH) || op(b)!=MUL || op(left(b))!=NUM) return 0;
    E p=right(b);
    if(op(p)!=POW || !isint(right(p),2)) return 0;
    E w=left(p);
    bool sine=op(w)==(k==COS?SIN:SINH);
    if((!sine && op(w)!=k) || left(a)!=mul(integer(2),left(w))) return 0;
    E coeff=mul(integer(2),c);
    if(subtr==(sine && k==COS)) coeff=neg(coeff);
    return left(b)==coeff?(sine?c:neg(c)):0;
}
static E combine(E a,E b,bool subtr) {
    int c=op(a),d=op(b);
    if(a==b && subtr) return integer(0);
    if(c==COSH && d==SINH && left(a)==left(b))
        return unary(EXP,subtr?neg(left(a)):left(a));
    if(isint(a,1) && !subtr && d==POW && isint(right(b),2) && op(left(b))==TAN)
        return divide(a,power(unary(COS,left(left(b))),integer(2)));
    E y=double_angle(a,b,subtr);
    if(y) return y;
    E u,v,p,q;
    if(!product(a,&u,&v) || !product(b,&p,&q)) return 0;
    int h=op(u);
    if(h!=COS && h!=SIN && h!=COSH && h!=SINH) return 0;
    int co=h==COS || h==SIN?COS:COSH,si=co==COS?SIN:SINH;
    if(op(u)==co && op(v)==si) { E t=u; u=v; v=t; }
    if(op(p)==co && op(q)==si) { E t=p; p=q; q=t; }
    if(op(u)==si && op(v)==co && op(p)==si && op(q)==co &&
       left(u)==left(q) && left(v)==left(p))
        return unary(si,phase(subtr?SUB:ADD,left(u),left(v)));
    if(op(u)==co && op(v)==co && op(p)==si && op(q)==si &&
       ((left(u)==left(p) && left(v)==left(q)) ||
        (left(u)==left(q) && left(v)==left(p))))
        return unary(co,phase(subtr!=(co==COS)?SUB:ADD,left(u),left(v)));
    return 0;
}
static __attribute__((noinline)) E contract(E f,E x) {
    Sum s={0};
    if(!collect(&s,f,false)) return f;
    bool changed=false;
    for(int i=0;i<s.n;i++) for(int j=0;j<s.n;j++) {
        if(i==j) continue;
        E g=combine(s.t[i],s.t[j],s.minus[i]!=s.minus[j]);
        if(!g) continue;
        s.t[i]=g;
        for(int k=j+1;k<s.n;k++) {
            s.t[k-1]=s.t[k]; s.minus[k-1]=s.minus[k];
        }
        --s.n; changed=true; i=-1;
        break;
    }
    if(x) {
        E v=log_constant(&s,x);
        if(v) return v;
    }
    if(!changed) return f;
    E y=integer(0);
    for(int i=0;i<s.n;i++) y=binary(s.minus[i]?SUB:ADD,y,s.t[i]);
    return y;
}
static __attribute__((noinline)) bool rational(E f,E x,bool moving) {
    QFrac q;
    return qf_read(f,x,&q) && (moving?(q.p.d || q.q.d):!qp_zero(&q.p));
}
/* tan(u +/- v) (1 -/+ tan(u) tan(v)). For cancellation across a
   quotient require all three angles to be nonconstant in Q(x). Thus
   poles of the tangents and zeros of tan(u) +/- tan(v) are isolated. */
static E tangent_product(E a,E b,E x) {
    if(op(b)==TAN) { E t=a; a=b; b=t; }
    if(op(a)==TAN && (op(b)==SUB || op(b)==ADD) && isint(left(b),1)) {
        E p,q;
        int k=op(b)==SUB?ADD:SUB;
        if(product(right(b),&p,&q) && op(p)==TAN && op(q)==TAN) {
            if(x && (!rational(left(a),x,true) || !rational(left(p),x,true) ||
                     !rational(left(q),x,true))) return 0;
            if(left(a)==phase(k,left(p),left(q))) return binary(k,p,q);
            if(left(a)==phase(k,left(q),left(p))) return binary(k,q,p);
        }
    }
    return 0;
}
static E times(E a,E b) {
    if(isint(a,2) && op(b)==MUL) {
        E u=left(b),v=right(b);
        if(op(u)==COS || op(u)==COSH) { E t=u; u=v; v=t; }
        if(((op(u)==SIN && op(v)==COS) || (op(u)==SINH && op(v)==COSH)) &&
           left(u)==left(v)) return unary(op(u),mul(a,left(u)));
    }
    /* Local identities on the original domain, including its
       excluded poles. Contract only exact matching arguments. */
    if(op(a)==TAN && op(b)==COS && left(a)==left(b))
        return unary(SIN,left(a));
    if(op(a)==TAN && op(b)==ADD && isint(left(b),1) && op(right(b))==COS &&
       left(right(b))==mul(integer(2),left(a)))
        return unary(SIN,left(right(b)));
    if(op(a)==EXP && op(b)==EXP) return unary(EXP,phase(ADD,left(a),left(b)));
    if(op(a)==EXP && op(left(a))==NEG && op(left(left(a)))==LOG &&
       left(left(left(a)))==b) return integer(1);
    return tangent_product(a,b,0);
}
static E as_tan(E f) {
    if(op(f)==DIV && op(left(f))==SIN && op(right(f))==COS &&
       left(left(f))==left(right(f))) return unary(TAN,left(left(f)));
    return f;
}
static E reduce(E f,E x) {
    int k=op(f);
    if(k<ADD || k>ABS || (k>=EQ && k<=NE)) return f;
    tick();
    E a=reduce(left(f),x),b=right(f)?reduce(right(f),x):0;
    if(k==ADD || k==SUB || k==MUL) { a=as_tan(a); b=as_tan(b); }
    if(k==MUL) {
        E v=times(a,b);
        if(!v) v=times(b,a);
        if(v) return v;
    }
    if(k==POW && op(a)==EXP && op(b)==NUM) return unary(EXP,mul(b,left(a)));
    if(k==DIV && (op(a)==ADD || op(a)==SUB) && op(b)==(op(a)==ADD?SUB:ADD) &&
       isint(left(b),1) && op(left(a))==TAN && op(right(a))==TAN &&
       (right(b)==mul(left(a),right(a)) || right(b)==mul(right(a),left(a))))
        return unary(TAN,phase(op(a),left(left(a)),left(right(a))));
    if((k==DIV && isint(b,0)) || (k==POW && isint(a,0) && cas_exact_num(b)<0))
        return f;
    if(a!=left(f) || b!=right(f)) f=b?binary(k,a,b):unary(k,a);
    return op(f)==ADD || op(f)==SUB?contract(f,x):f;
}
/* Contract (r*A)*B / D only when the product A*B is literally D.
   Work locally on the original domain. A nonzero rational r under
   log|r| introduces no sign restriction, even on a specified half-line.
   Never drop the domain test of a signed log by doing this for log(r). */
static E cancel_tangent(E p,E q,E d,E x) {
    if(op(p)!=MUL) return 0;
    if(tangent_product(left(p),q,x)==d) return right(p);
    if(tangent_product(right(p),q,x)==d) return left(p);
    return 0;
}
static __attribute__((noinline)) E absolute_phase(E f,E x) {
    E l=left(f);
    if(op(l)!=LOG || op(left(l))!=ABS) return f;
    E z=left(left(l)),a=left(z),b=right(z);
    if(op(z)!=DIV || op(a)!=MUL || isint(b,0)) return f;
    E r=cancel_tangent(left(a),right(a),b,x);
    if(!r) r=cancel_tangent(right(a),left(a),b,x);
    if(!r || !rational(r,x,false)) return f;
    return unary(op(f),cas_log_abs(r));
}
E risch_angles(E f,E x) {
    int saved=mark();
    if(op(f)==SIN || op(f)==COS) f=absolute_phase(f,x);
    return retain_expr(saved,reduce(f,x));
}

/* A cancelled wave could have hidden an undefined logarithm or a
   zero denominator. Admit a single log|F| and only rational angles
   on the ORIGINAL tree. The extra divisors 1 +/- tan(u)tan(v)
   are cos(u -/+ v)/(cos u cos v). Their zeros are isolated: u -/+ v
   is rational and cannot be a constant odd multiple of pi/2. */
static bool regular(E f,E x,E l) {
    tick();
    int k=op(f);
    if(k==NUM || f==x) return true;
    E a=left(f),b=right(f);
    if(k==SIN || k==COS || k==TAN) return rational(a,x,true);
    if(k==LOG) return f==l && op(a)==ABS && regular(left(a),x,0);
    if(k==NEG || (k==POW && cas_exact_den(b)==1 && num(b)>0))
        return regular(a,x,l);
    if(k==DIV) {
        if(rational(b,x,false)) return regular(a,x,l);
        E p,q;
        if((op(b)!=ADD && op(b)!=SUB) || !isint(left(b),1) ||
           !product(right(b),&p,&q) || op(p)!=TAN || op(q)!=TAN) return false;
    }
    return k>=ADD && k<=DIV && regular(a,x,l) && regular(b,x,l);
}
extern E risch_primitive_term(E,E);
extern E risch_log_harmonic(E,E,bool *);
E risch_angle_harmonic(E original,E f,E x) {
    if((op(f)!=SIN && op(f)!=COS) || op(original)!=op(f)) return 0;
    int saved=mark();
    E p=left(original),l=risch_primitive_term(p,x);
    bool safe=op(l)==LOG && regular(p,x,l);
    rewind_pool(saved);
    bool ignored=false;
    return safe?risch_log_harmonic(f,x,&ignored):0;
}

/* Positive factors need no branch choices. Keep the rest of the product
   under ONE logarithm: log((-x)*(-y)) need not admit two real logs.
   The real-domain pass also needs the residual sign, without the sum
   of exponents. Never apply this identity to complex phases. */
static E exp_factor(E f,E *sum,bool inverse) {
    tick();
    int k=op(f);
    if(k==EXP && !depends(left(f),node(IMAG,0,0))) {
        if(sum) *sum=binary(inverse?SUB:ADD,*sum,left(f));
        return integer(1);
    }
    if(k!=NEG && k!=ABS && k!=MUL && k!=DIV) return f;
    E a=exp_factor(left(f),sum,inverse);
    E b=right(f)?exp_factor(right(f),sum,inverse!=(k==DIV)):0;
    if(a==left(f) && b==right(f)) return f;
    if(k==DIV && isint(b,0)) return node(k,a,b);
    return b?binary(k,a,b):unary(k,a);
}
E risch_log_sign_argument(E f) {
    return exp_factor(f,NULL,false);
}
E risch_log_factors(E f) {
    tick();
    int k=op(f);
    if(k<ADD || k>ABS || (k>=EQ && k<=NE)) return f;
    E a=risch_log_factors(left(f)),b=right(f)?risch_log_factors(right(f)):0;
    if(k==LOG && !depends(a,node(IMAG,0,0))) {
        E sum=integer(0),r=exp_factor(a,&sum,false);
        bool abs=op(r)==ABS;
        E v=abs?left(r):r,scale=integer(1);
        bool minus=op(v)==NEG;
        if(minus) v=left(v);
        if(op(v)==DIV && isint(left(v),1)) {
            v=right(v);
            scale=neg(scale);
        }
        if(minus) v=neg(v);
        if(op(v)==POW && op(right(v))==NUM && num(right(v))) {
            scale=mul(scale,right(v));
            v=left(v);
            abs=true;
        }
        if(r!=a || !isint(scale,1)) {
            /* On this branch a signed logarithm already in the phase
               supplies the sign for an absolute-value argument. */
            E h=cas_log_abs(v);
            if(abs) {
                if(depends(sum,node(LOG,v,0))) h=unary(LOG,v);
                else if(depends(sum,node(LOG,neg(v),0))) h=unary(LOG,neg(v));
            } else if(!depends(sum,h)) h=unary(LOG,v);
            return cas_add_mul(sum,scale,h);
        }
    }
    if(a==left(f) && b==right(f)) return f;
    if((k==DIV && isint(b,0)) || (k==POW && isint(a,0) && cas_exact_num(b)<0))
        return f;
    return b?binary(k,a,b):unary(k,a);
}
