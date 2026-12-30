/* A W(T)^n, W=tan,cot,tanh,coth,sec,csc,sech or csch. Both A
   and T are finite real exponential sums over the same certified
   algebraic function field K, and T has a nonconstant exponent.

   Over C, exponentials of a basis of the phase lattice modulo
   constants are algebraically independent over K. Differentiating
   a shortest relation would give dlog R=dP for P nonconstant
   algebraic, impossible at a pole of P. In the exact Q-model even
   different rational translates stay linearly independent over K:
   clear their denominators and use transcendence of exp(1/N) and
   geometric integrality. Thus exact coefficient comparisons do not
   require the construction of a lattice basis.

   Choose a monomial order with deg T>0. Then deg DT=deg T because
   the leading exponential term cannot differentiate to zero. Hence
   Z=exp(i T) (or exp(T)) is transcendental over this lower field:
   dlog of any rational function has nonpositive degree. At a normal
   pole w=1/W=0 the Laurent residue is the coefficient of w^(n-1)
   in L'(w) exp(L(w)*delta)(A/DT), where delta=D/DT and L is the
   local inverse phase, L(0)=0. After nonzero complex rescaling L
   is atanh or asin. The lowest derivative in the residue is order
   0 for n odd, 1 for n even (all corresponding coefficients in
   L' and L L' are nonzero). Since delta strictly decreases degree,
   an operator polynomial in delta with nonzero constant term is
   injective. Constancy of the residue therefore forces
         A = c DT + b T DT,  b=0 for n odd.
   Conversely the ordinary one-variable recurrences suffice. */
#include "angle_field.h"
#include "dfield.h"
#include "wave.h"

static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool zero(E a) { return isint(a,0); }
static bool active(E f) {
    tick();
    int k=op(f);
    if(k==EXP || k==SINH || k==COSH) return true;
    return k>=ADD && k<=NEG && (active(left(f)) || (right(f) && active(right(f))));
}

typedef struct { E arg; int kind; uint32_t n; bool inverse; } Pole;
static E peel(E f,Pole *p,bool inv) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==MUL || k==DIV || k==NEG) {
        E l=peel(a,p,inv),r=b?peel(b,p,inv!=(k==DIV)):0;
        return !l || (b && !r)?0:l==a && r==b?f:node(k,l,r);
    }
    int n=1;
    if(k==POW && cas_exact_den(b)==1) {
        n=num(b);
        if(op(a)==DIV && isint(left(a),1)) { inv=!inv; a=right(a); }
        k=op(a); a=left(a);
    }
    if((k<SIN || k>TAN) && (k<SINH || k>TANH)) return f;
    if(!active(a)) return f;
    inv=inv!=(n<0);
    if(p->arg || !n || (!inv && k!=TAN && k!=TANH)) return 0;
    *p=(Pole){a,k,n<0?0u-(uint32_t)n:(uint32_t)n,inv};
    return one();
}

/* Read every algebraic leaf before expansion can cancel it. Divisors
   must be nonzero monomials, not sums hidden by a specialization. */
static bool inspect(Tower *c,Field *k,E f,bool unit) {
    tick();
    CasView view_f=cas_view(f);
    int opn=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k && opn==ADD && !unit && !k->algebraic && k->lower)
        return inspect(c,k,a,false) && inspect(c,k,b,false);
    if(opn==EXP || opn==SINH || opn==COSH) {
        /* A lower sinh/cosh could expand to an exponential already
           represented by one of the new coefficient variables. */
        if(opn!=EXP && (unit || (k && !k->algebraic && k->lower && k->lower->exp)))
            return false;
        if(k && !k->algebraic && k->lower && !k->lower->exp && !rad_discover(c,a)) return false;
        f=a; unit=false;
    } else if(active(f)) {
        if(opn==POW)
            return cas_exact_den(b)==1 && inspect(c,k,a,unit || num(b)<=0);
        if(opn==NEG) return inspect(c,k,a,unit);
        if(opn!=DIV && opn!=MUL && (unit || (opn!=ADD && opn!=SUB))) return false;
        return inspect(c,k,a,unit) && inspect(c,k,b,unit || opn==DIV);
    }
    if(!k) return rad_discover(c,f);
    E v=field_value(k,f);
    return !k->bad && (!unit || !zero(v));
}
static bool put(Field *k,Series *s,E v,E a) {
    if(k->bad) return false;
    if(zero(a)) return true;
    for(int i=0;i<s->n;i++) if(zero(field_calc(k,SUB,v,s->t[i].v))) {
        s->t[i].a=field_calc(k,ADD,s->t[i].a,a);
        if(zero(s->t[i].a)) s->t[i]=s->t[--s->n];
        return !k->bad;
    }
    if(s->n==MODES || k->bad) return false;
    s->t[s->n++]=(Mode){.v=v,.a=a};
    return true;
}
static bool expand(Field *k,Series *s,E f) {
    /* Repeated products may have many equal powers. Merge their
       coefficients incrementally so reductions precede the next
       common denominator or Laurent expansion. */
    if(op(f)==ADD) {
        tick();
        return expand(k,s,left(f)) && expand(k,s,right(f));
    }
    if(!active(f)) return put(k,s,z(),field_value(k,f));
    int mem=scratch_mark();
    Series *r=curve_expand(f);
    if(!r) return false;
    for(int i=0;i<r->n;i++) {
        Mode a=r->t[i];
        if(!zero(a.u) || !zero(a.b) ||
           !put(k,s,field_value(k,a.v),field_value(k,a.a))) return false;
    }
    scratch_release(mem);
    return true;
}
static bool product(Field *k,Series *r,const Series *s,const Series *t,bool minus) {
    for(int i=0;i<s->n;i++) for(int j=0;j<t->n;j++) {
        Mode a=s->t[i],b=t->t[j];
        E w=field_calc(k,MUL,a.a,b.a);
        if(!put(k,r,field_calc(k,ADD,a.v,b.v),minus?neg(w):w)) return false;
    }
    return true;
}
static E at(const QPoly *p,E t) {
    E v=p->c[p->d];
    for(int i=p->d-1;i>=0;i--) {
        v=add(mul(v,t),p->c[i]);
        if(op(v)!=NUM) return 0;
    }
    return v;
}
/* Apply a linear functional to a single character, retaining every
   rational translate as a separate constant exponential. This is
   NOT evaluation on a radical branch. We apply the same linear map
   sum r_j(x) B_j -> sum r_j(t) (t+2)^j to numerator and denominator
   in the monomial basis. A nonzero denominator fixes the sole
   possible constant. Always verify it against the entire series. */
static E project(const Tower *c,Field *k,E a,E t) {
    if(op(a)==NUM) return a;
    CasCheckpoint check_base=cas_checkpoint();
    int base=check_base.pool,mem=check_base.mem;
    if(!k->algebraic && k->lower) a=angle_specialize(k,a,t);
    QPoly *v=rad_vector(c->n+1);
    if(!v || !rad_read(c,a,false,v,v+c->n)) return 0;
    E d=at(v+c->n,t),u=add(t,integer(2)),y=z();
    if(!d || zero(d)) return 0;
    for(int j=c->n-1;j>=0;j--) {
        E r=at(v+j,t);
        if(!r || op(y=add(mul(y,u),r))!=NUM) return 0;
    }
    y=divide(y,d);
    scratch_release(mem);
    return retain_expr(base,op(y)==NUM?y:0);
}
static bool column(const Tower *c,Field *k,Series *out,Series *a,E key,E t) {
    out->n=0;
    for(int i=0;i<a->n;i++) {
        E v=field_calc(k,SUB,a->t[i].v,key);
        if(k->bad) return false;
        if(op(v)!=NUM) continue;
        E coeff=project(c,k,a->t[i].a,t);
        if(!coeff || !put(k,out,v,coeff)) return false;
    }
    return true;
}
static E constant(const Series *s) {
    E y=z();
    for(int i=0;i<s->n;i++) y=cas_add_mul(y,s->t[i].a,unary(EXP,s->t[i].v));
    return y;
}
static E candidate(const Tower *c,Field *k,Series *num,Series *den,
                   Series *a,Series *b,Series *ignore) {
    for(int i=0;i<b->n;i++) {
        E key=b->t[i].v;
        if(ignore) {
            int j=0;
            while(j<ignore->n && op(field_calc(k,SUB,key,ignore->t[j].v))!=NUM) j++;
            if(k->bad) return 0;
            if(j<ignore->n) continue;
        }
        CasCheckpoint check_base=cas_checkpoint();
        int base=check_base.pool,mem=check_base.mem;
        for(int j=0;j<7;j++) {
            cas_rewind(mem,base);
            E t=j==6?rat(1,2):integer(j%2?(j+1)/2:-j/2);
            if(!column(c,k,den,b,key,t) || !den->n ||
               !column(c,k,num,a,key,t)) continue;
            if(num->n<=1 && den->n==1) {
                if(num->n) {
                    E v=field_calc(k,SUB,num->t[0].v,den->t[0].v);
                    E r=field_calc(k,DIV,num->t[0].a,den->t[0].a);
                    if(k->bad) return 0;
                    num->t[0]=(Mode){.a=r,.v=v};
                }
                den->t[0]=(Mode){.a=one(),.v=z()};
            }
            return divide(constant(num),constant(den));
        }
        return 0;
    }
    return 0;
}

static bool derive(Field *k,Series *out,const Series *p,bool minus) {
    for(int i=0;i<p->n;i++) {
        Mode m=p->t[i];
        E y=field_calc(k,MUL,m.a,field_diff(k,m.v));
        y=field_calc(k,ADD,y,field_diff(k,m.a));
        if(!put(k,out,m.v,minus?neg(y):y)) return false;
    }
    return true;
}

/* Look for D(Y t), where t=tan(T) or tanh(T). Keep all three
   coefficients, including the constant term. A partial match
   cannot establish either integrability or an obstruction. */
typedef struct { E t,a[3]; } Chain;
static E angle(E f) {
    tick();
    int k=op(f);
    if(k==TAN || k==TANH) return active(left(f))?f:0;
    if(k<ADD || k>NEG) return 0;
    E a=angle(left(f));
    return a || !right(f)?a:angle(right(f));
}
static bool collect(Chain *q,E f,E weight) {
    tick();
    int k=op(f),d;
    E a=left(f),b=right(f);
    if(f==q->t) d=1;
    else if(k==POW && a==q->t && isint(b,2)) d=2;
    else if(!depends(f,q->t)) {
        d=0;
        weight=node(MUL,weight,f);
    } else if(k==NEG) return collect(q,a,neg(weight));
    else if(k==ADD || k==SUB)
        return collect(q,a,weight) && collect(q,b,k==SUB?neg(weight):weight);
    else if(k==MUL || k==DIV) {
        if(k==MUL && depends(b,q->t)) { E v=a; a=b; b=v; }
        return !depends(b,q->t) && collect(q,a,node(k,weight,b));
    } else return false;
    q->a[d]=q->a[d]?node(ADD,q->a[d],weight):weight;
    return true;
}
/* Only a polynomial regular remainder is handled here. */
static __attribute__((noinline)) E polynomial_part(E f,E x) {
    QFrac q;
    if(!qf_read(f,x,&q) || q.q.d) return 0;
    E y=z();
    for(int i=q.p.d;i>=0;i--) {
        E r=divide(q.p.c[i],mul(q.q.c[0],integer(i+1)));
        if(op(r)!=NUM) return 0;
        y=mul(x,add(y,r));
    }
    return y;
}

static bool quotient(Field *k,Series *p,Series *y,Series *a,const Series *h) {
    /* Divide by the sole character of DT, or try a single-character
       quotient and verify it against all of DT. */
    Mode v=h->t[0];
    for(int i=0;i<a->n;i++) {
        Mode u=a->t[i];
        E r=field_calc(k,DIV,u.a,v.a);
        if(!put(k,y,field_calc(k,SUB,u.v,v.v),r)) return 0;
        if(h->n>1) {
            *p=*a;
            if(!product(k,p,y,h,true)) return 0;
            if(!p->n) break;
            y->n=0;
        }
    }
    return !k->bad;
}

/* Let t=tan(T) or tanh(T), Dt=H(1+s*t^2), with H=DT, s=+1 or -1.
   Put A=s*C2 and Y=A/H. Subtracting D(Y*t) leaves
                 (C0-A) + R*t,       R=C1-DY.
   When T has a moving character, t is transcendental by the degree
   argument above. At the normal prime w=1/t, Dw=-H*(w^2+s), the first
   term is regular. The remaining simple pole has residue -s R/H.
   By Liouville this MUST be constant. This test does not depend on
   C0-A. Conversely, a constant R/H integrates the tangent term by one
   logarithm, but we still need a primitive of the regular term. */
static E primitive(const Pole *,E,E,E);
static E chain_rule(const Tower *c,Field *k,const Chain *q,E body,E rate,bool *proved) {
    Series *p=scratch_try(5*sizeof *p);
    if(!p) return 0;
    Series *h=p+1,*a=h+1,*b=a+1,*y=b+1;
    if(!expand(k,p,body) || !derive(k,h,p,false) ||
       !put(k,h,z(),field_value(k,rate)) || !h->n ||
       !expand(k,a,q->a[2]) || !expand(k,b,q->a[1])) return 0;
    bool moving=false;
    for(int i=0;i<p->n;i++) moving|=op(p->t[i].v)!=NUM;
    if(op(q->t)==TANH)
        for(int i=0;i<a->n;i++) a->t[i].a=neg(a->t[i].a);
    if(!quotient(k,p,y,a,h)) return 0;
    bool quotient=y->n || !a->n;
    E answer=mul(constant(y),q->t);
    Series *denom=h;
    if(quotient) {
        if(!derive(k,b,y,true)) return 0;
    } else {
        /* No sparse quotient found. Test the same ratio without
           division: R/H = (C1 H^2 - DA H + A DH)/H^3. */
        if(!moving) return 0;
        denom=scratch_try(sizeof *denom);
        p->n=0;
        if(!denom || !product(k,p,h,h,false) || !product(k,denom,p,h,false) ||
           !product(k,y,b,p,false)) return 0;
        b->n=p->n=0;
        if(!derive(k,b,a,false) || !product(k,y,b,h,true) ||
           !derive(k,p,h,false) || !product(k,y,p,a,false)) return 0;
        *b=*y;
    }
    if(b->n) {
        Series *num=scratch_try(sizeof *num);
        if(!num) return 0;
        E r=candidate(c,k,num,y,b,denom,NULL);
        p->n=0;
        if(!r || !product(k,p,b,y,false) || !product(k,p,denom,num,true) || k->bad)
            return 0;
        if(p->n) { *proved=moving; return 0; }
        Pole t={left(q->t),op(q->t),1,false};
        answer=add(answer,primitive(&t,body,z(),r));
    }
    if(!quotient) return 0;
    p->n=0;
    if(!expand(k,p,q->a[0])) return 0;
    for(int i=0;i<a->n;i++)
        if(!put(k,p,a->t[i].v,neg(a->t[i].a))) return 0;
    if(!p->n) return answer;
    /* A regular remainder is not evidence against integrability. */
    for(int i=0;i<p->n;i++) {
        if(op(p->t[i].v)!=NUM) return 0;
        E u=polynomial_part(p->t[i].a,k->x);
        if(!u) return 0;
        answer=cas_add_mul(answer,u,unary(EXP,p->t[i].v));
    }
    return answer;
}

static bool fit(const Tower *c,Field *k,E u,E weight,E rate,Pole *pole,
                E *slope,E *intercept,bool *proved) {
    bool even=pole->n%2==0;
    Series *p=scratch_try(8*sizeof *p);
    if(!p) return false;
    Series *a=p+1,*h=p+2,*v=p+3,*num=p+4,*den=p+5,*r=p+6,*w=p+7;
    if(!expand(k,p,u) || !expand(k,a,weight)) return false;
    bool moving=false;
    for(int i=0;i<p->n;i++) moving|=op(p->t[i].v)!=NUM;
    if(!moving) {
        /* All nonconstant characters cancelled. The Laurent degree
           proof no longer applies. Retain only positive certificates
           by a verified chain rule, or a vanishing tangent. */
        if(u!=pole->arg) return false;
        pole->arg=constant(p);
        if(zero(pole->arg) && !pole->inverse) {
            *slope=*intercept=z();
            return true;
        }
    }
    if(!derive(k,h,p,false) || !h->n) return false;
    rate=field_value(k,rate);
    if(k->bad || !put(k,h,z(),rate)) return false;
    *slope=z();
    if(moving && even && zero(rate)) {
        /* The leading character of T*DT is absent from DT. First
           determine b from such a character, then c from DT. */
        if(!product(k,v,p,h,false)) return false;
        *slope=candidate(c,k,num,den,a,v,h);
        if(!*slope || !product(k,r,a,den,false) || !product(k,r,v,num,true) ||
           !product(k,w,h,den,false)) return false;
        a=r; h=w;
    }
    *intercept=candidate(c,k,num,den,a,h,NULL);
    p->n=0;
    if(!*intercept || !product(k,p,a,den,false) || !product(k,p,h,num,true) || k->bad)
        return false;
    if(p->n) { *proved=moving; return false; }
    return true;
}

static E primitive(const Pole *p,E body,E b,E c) {
    E u=p->arg,q=add(mul(b,body),c),two=integer(2);
    int k=p->kind;
    bool hyper=k>=SINH,inv=p->inverse;
    E t=unary(hyper?TANH:TAN,u);
    if(k==TAN || k==TANH) {
        E l=hyper || inv?neg(u):u;
        if(hyper || inv) q=neg(q);
        if(inv) t=divide(one(),t);
        int f=hyper?(inv?SINH:COSH):(inv?SIN:COS);
        E g=unary(f,u);
        E log=neg(unary(LOG,f==COSH?g:unary(ABS,g)));
        if(p->n==1) return mul(q,log);
        if(p->n==2) {
            E a=sub(mul(q,t),mul(b,log));
            E d=sub(mul(q,l),divide(mul(b,power(l,two)),two));
            return hyper?add(a,d):sub(a,d);
        }
        return risch_compact_power(u,t,l,log,q,b,hyper?-1:1,p->n);
    }
    if(p->n>=3) return risch_compact_sec(u,k,q,b,p->n);
    E f=unary(k,u);
    if(p->n==1) {
        if(k==COSH) return mul(q,unary(ATAN,unary(SINH,u)));
        E a=k==COS?divide(add(one(),unary(SIN,u)),f):
            unary(hyper?TANH:TAN,divide(u,two));
        return mul(q,cas_log_abs(a));
    }
    if(k==SIN || k==SINH) t=divide(integer(-1),t);
    else if(hyper) t=neg(t);
    E y=add(mul(q,t),mul(b,unary(LOG,k==COSH?f:unary(ABS,f))));
    return k==COSH?neg(y):y;
}

/* A rational linear combination L of real rational logarithms may
   be added to T. The previous proof only needs D(T+L), whose leading
   character is unchanged. If DL is nonzero the affine slope must
   vanish: a nonzero slope would put a primitive of DL in the lower
   Laurent field. Such a primitive has no nonmonomial denominator
   (its derivative would have a worse pole), so its constant Laurent
   coefficient Y in K satisfies dY=dL. But dL has at most simple
   poles, forcing Y constant. If DL=0 the affine span is unchanged.
   Always retain the original phase in the trigonometric functions. */
typedef struct { E x,rate,args[5]; int n; } Drift;
static __attribute__((noinline)) bool logarithm(Drift *d,E a,E scale) {
    QFrac q;
    E u=op(a)==ABS?left(a):a;
    if(!qf_read(u,d->x,&q) || qp_zero(&q.p)) return false;
    if(u==a) {
        if(d->n==5) return false;
        d->args[d->n++]=a;
    }
    E f=qf_expr(&q,d->x);
    d->rate=add(d->rate,mul(scale,divide(diff(f,d->x),f)));
    return true;
}
static E drift(Drift *d,E f,E scale) {
    tick();
    if(op(scale)!=NUM) return 0;
    int k=op(f);
    E a=left(f),b=right(f),l=a,r=b;
    if(k==LOG) return logarithm(d,a,scale)?z():0;
    if(k==NEG || k==ADD || k==SUB) {
        l=drift(d,a,k==NEG?neg(scale):scale);
        if(b) r=drift(d,b,k==SUB?neg(scale):scale);
    } else if((k==MUL || k==DIV) && op(b)==NUM && !zero(b))
        l=drift(d,a,binary(k,scale,b));
    else if(k==MUL && op(a)==NUM) r=drift(d,b,mul(scale,a));
    else return f;
    if(!l || (b && !r)) return 0;
    if(l==a && r==b) return f;
    if((k==NEG && zero(l)) || (k==MUL && (zero(l) || zero(r)))) return z();
    if(k==ADD && zero(l)) return r;
    if((k==ADD || k==SUB) && zero(r)) return l;
    return node(k,l,r);
}

static E single(E f,E x,E lo,E hi,bool *proved,AngleField *extra) {
    Pole p={0};
    E a=peel(f,&p,false);
    Chain q={0};
    if(!a || !p.arg) {
        if(op(f)!=ADD && op(f)!=SUB) return 0;
        q.t=angle(f);
        if(!q.t || !collect(&q,f,one()) || (!q.a[1] && !q.a[2])) return 0;
        for(int i=0;i<3;i++) if(!q.a[i]) q.a[i]=z();
        p.arg=left(q.t);
        a=node(ADD,q.a[0],node(ADD,q.a[1],q.a[2]));
    }
    Drift d={.x=x,.rate=z()};
    E body=extra?p.arg:drift(&d,p.arg,one());
    if(!body) return 0;
    Tower *c=extra?&extra->c:scratch_try(sizeof *c);
    if(!c) return 0;
    if(!extra) { c->x=x; c->n=1; }
    Field k=extra?extra->k:(Field){.x=x};
    if(!extra && (!inspect(c,NULL,body,false) || !inspect(c,NULL,a,false))) return 0;
    if(!extra && c->depth) {
        if(!rad_build(c) || !rad_integral(c)) return 0;
        k.algebraic=true; k.radical=c;
    }
    if(!inspect(c,&k,body,false) || !inspect(c,&k,a,false) ||
       (!extra && !rad_open(c,d.args,d.n,lo,hi))) return 0;
    if(q.t) return chain_rule(c,&k,&q,body,d.rate,proved);
    E b,r;
    int mem=scratch_mark();
    if(!fit(c,&k,body,a,d.rate,&p,&b,&r,proved)) return 0;
    scratch_release(mem);
    return zero(b) && zero(r)?z():primitive(&p,body,b,r);
}

/* Several independent angles. A term stores a monomial in nonconstant
   rational functions of the upper exponentials Z_j. A reciprocal is
   a separate coordinate: if both orientations occur, the independence
   check below rejects the presentation. */
enum { AXES=6, TERMS=24 };
typedef struct { E a; uint32_t n[AXES]; } Monomial;
typedef struct {
    Pole pole[AXES];
    Series *h;
    Monomial term[TERMS];
    int n,m;
    bool exponential;
} Chart;

static bool upper(E f) {
    tick();
    int k=op(f);
    if((k>=SIN && k<=TAN) || k==TANH) return true;
    if(k==SINH || k==COSH) return active(left(f));
    return k>=ADD && k<=NEG && (upper(left(f)) || (right(f) && upper(right(f))));
}

/* Distribute only products with angular factors and retain every
   scalar leaf until the common field and real chart have been checked. */
static bool distribute(Chart *d,int i,E f,bool inv) {
    tick();
    Monomial *t=d->term+i;
    if(!upper(f)) {
        t->a=node(inv?DIV:MUL,t->a,f);
        return true;
    }
    int k=op(f),j=d->m;
    E a=left(f),b=right(f);
    if(k==NEG) {
        t->a=node(NEG,t->a,0);
        return distribute(d,i,a,inv);
    }
    if((k==ADD || k==SUB) && !inv) {
        if(j==TERMS) return false;
        d->term[d->m++]=*t;
        if(k==SUB) d->term[j].a=node(NEG,t->a,0);
        return distribute(d,i,a,false) && distribute(d,j,b,false);
    }
    if(k==MUL || k==DIV) {
        /* Inverting a quotient would move its potentially identically
           zero denominator into a numerator, losing a domain check. */
        if(inv && k==DIV) return false;
        if(!distribute(d,i,a,inv)) return false;
        int end=d->m;
        inv^=k==DIV;
        if(!distribute(d,i,b,inv)) return false;
        for(;j<end;j++) if(!distribute(d,j,b,inv)) return false;
        return true;
    }
    int64_t n=1;
    if(k==POW && (op(b)==WIDE || (cas_exact_den(b)==1))) {
        n=num64(b);
        if(n>UINT32_MAX || n<-(int64_t)UINT32_MAX) return false;
        if(op(a)==DIV && isint(left(a),1)) { inv=!inv; a=right(a); }
        k=op(a); a=left(a);
    }
    if(!n || !((k>=SIN && k<=TAN) || (k>=SINH && k<=TANH))) return false;
    inv^=n<0;
    uint32_t count=n<0?0u-(uint32_t)n:(uint32_t)n;
    for(j=0;j<d->n;j++) {
        Pole *p=d->pole+j;
        if(p->kind==k && p->inverse==inv && p->arg==a) break;
    }
    if(j==d->n) {
        if(j==AXES) return false;
        d->pole[d->n++]=(Pole){a,k,1,inv};
        d->exponential|=active(a);
    }
    if(count>UINT32_MAX-t->n[j]) return false;
    t->n[j]+=count;
    return true;
}

/* Let F=K(exp V), with all lower characters V real algebraic and
   constants extended to C. An algebraic relation between the Z_j
   implies, by differentiating a shortest relation, that an integral
   combination of i*DT_j (circular) and DT_j (hyperbolic) is Dlog R
   in F. Every nonzero character in this sum is impossible: choose a
   lattice order making its degree positive; Dlog R has degree <= 0.
   Real and imaginary coefficients separate.

   We can keep the constant character for the circular phases too.
   Conjugating and subtracting gives 2i d(U+L)=dlog(R/conj R), where
   U is algebraic and L a real rational combination of real rational
   logs. A logarithmic derivative in the algebraic base comes only
   from a Laurent monomial times an algebraic coefficient (compare
   leading terms of numerator and denominator). Here the real lower
   monomial cancels against its conjugate. Hence dU has at most simple
   poles, so is zero, and imaginary residues of 2i dL must be integers,
   hence zero too. For hyperbolic angles we conservatively discard this
   character, since exp(log x) and exp(x) may already belong to F.

   For each character apply several rational linear functionals on K.
   Full rational column rank proves independence. A missing pivot proves
   nothing. Rational translates remain separate over Q as above. */
static bool independent(const Chart *d,const Tower *c,Field *k) {
    E (*basis)[AXES]=scratch_try(AXES*sizeof *basis);
    if(!basis) return false;
    /* For a tower of real logarithms only, the constant character
       still separates circular phases. At the highest log variable
       every polynomial prime is normal. An exact derivative has no
       simple pole there. The real integer residues of Dlog R cannot
       cancel imaginary residues from i times real logarithms. Thus R
       descends to the preceding field and the primitive part is at
       most affine in this variable with real constant slope. Continue
       down to the algebraic curve. An atan can have imaginary residues
       itself, so omit this row in that case. */
    /* For iterated real exponentials, descend one generator at a
       time in 2i*DU = Dlog(R/conj(R)). At a nonzero finite prime
       DU cannot have a simple pole, so U is Laurent. A leading or
       trailing nonconstant power contradicts the degree bound for
       Dlog. The leading monomials in R and conj(R) cancel, leaving
       the same equation over the preceding stratum. */
    bool skip_constant=false;
    /* An atan used only in the coefficients does not affect this
       test. A logarithmic derivative belonging to the smaller field
       descends through an unused primitive by comparing leading
       coefficients. Include dependencies of all angle arguments. */
    for(const Field *p=k;!p->algebraic && p->lower;p=p->lower)
        if(op(p->lower->t)==ATAN)
            for(int i=0;i<d->n;i++)
                if(depends(d->pole[i].arg,p->lower->t)) skip_constant=true;
    int rank=0;
    for(int j=0;j<d->n;j++) for(int u=0;u<d->h[j].n;u++) {
        E v=d->h[j].t[u].v,a[AXES]={0};
        bool hyper=d->pole[j].kind>=SINH;
        if((hyper || skip_constant) && op(v)==NUM) continue;
        for(int l=0;l<d->n;l++) if((d->pole[l].kind>=SINH)==hyper) {
            const Series *p=d->h+l;
            for(int i=0;i<p->n;i++)
                if(zero(field_calc(k,SUB,v,p->t[i].v))) { a[l]=p->t[i].a; break; }
            if(k->bad) return false;
        }
        for(int r=0;r<7;r++) {
            E row[AXES],t=integer(r%2?(r+1)/2:-r/2);
            int l=0,mem=scratch_mark(),mark0=mark();
            for(;l<d->n;l++) {
                row[l]=a[l]?project(c,k,a[l],t):z();
                if(!row[l]) break;
            }
            scratch_release(mem);
            if(l<d->n) { rewind_pool(mark0); continue; }
            int b;
            for(b=0;b<d->n;b++) if(!zero(row[b])) {
                E *p=basis[b];
                if(!p[b]) {
                    memcpy(p,row,d->n*sizeof(E));
                    if(++rank==d->n) return true;
                    break;
                }
                E scale=field_calc(k,DIV,row[b],p[b]);
                for(int i=b+1;i<d->n;i++)
                    row[i]=field_calc(k,SUB,row[i],field_calc(k,MUL,scale,p[i]));
                if(k->bad) return false;
            }
            if(b==d->n) rewind_pool(mark0);
        }
    }
    return false;
}

static int width(const Monomial *t,int n) {
    int count=0;
    for(int i=0;i<n;i++) count+=t->n[i]!=0;
    return count;
}
static bool normal(Pole p) {
    return p.inverse || p.kind==TAN || p.kind==TANH;
}
/* At a normal pole of coordinate i, a power a gives a residue whose
   highest derivative on the other factors has order a-1 with nonzero
   coefficient. At a second normal pole j of order b>0 this term alone
   has order a+b-1. No derivative of lower order can reach it. Therefore
   a unique maximal a+b certifies a nonconstant residue even at enormous
   exponents. If a=1 throughout, independence alone suffices: any mixed
   term supplies a nonconstant monomial in the other coordinates. */
static bool obstruction(const Chart *d) {
    for(int i=0;i<d->n;i++) if(normal(d->pole[i])) {
        bool simple=true,mixed=false;
        for(int k=0;k<d->m;k++) {
            const Monomial *t=d->term+k;
            if(!t->n[i]) continue;
            if(t->n[i]>1) simple=false;
            if(width(t,d->n)>1) mixed=true;
        }
        if(simple && mixed) return true;
        for(int j=i+1;j<d->n;j++) if(normal(d->pole[j])) {
            uint64_t top=0;
            bool unique=false;
            for(int k=0;k<d->m;k++) {
                const Monomial *t=d->term+k;
                if(!t->n[i] || !t->n[j]) continue;
                uint64_t order=(uint64_t)t->n[i]+t->n[j];
                if(order>=top) { unique=order>top; top=order; }
            }
            if(unique) return true;
        }
    }
    return false;
}

/* Combine equal powers before a pole test, including coefficients
   whose cancellation needs a reduction in the algebraic field. */
static bool insert(Chart *d,const Monomial *p,E a) {
    if(zero(a)) return true;
    for(int j=0;j<d->m;j++)
        if(!memcmp(d->term[j].n,p->n,d->n*sizeof *p->n)) {
            d->term[j].a=node(ADD,d->term[j].a,a);
            return true;
        }
    if(d->m==TERMS) return false;
    d->term[d->m]=*p;
    d->term[d->m++].a=a;
    return true;
}

static bool compact(Chart *d,Field *k) {
    int n=d->m;
    d->m=0;
    for(int i=0;i<n;i++) if(!insert(d,d->term+i,d->term[i].a)) return false;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Series *p=scratch_try(sizeof *p);
    if(!p) return false;
    for(int j=d->m-1;j>=0;j--) {
        p->n=0;
        if(!expand(k,p,d->term[j].a)) return false;
        if(!p->n) d->term[j]=d->term[--d->m];
        rewind_pool(saved);
    }
    scratch_release(mem);
    return true;
}

/* Multivariate Hermite step. With Dt_i=H_i*(a_i+b_i*t_i^2),
   eliminate the leading power r+1 by subtracting D(Y*t^n),
   n_i=r and Y=coefficient/(r*b_i*H_i). The powers of the other
   axes can increase; every term from this derivative must be kept.
   A sparse quotient is verified before any cancellation is used. */
static E eliminate(Chart *d,Field *k,int index,int axis) {
    Monomial t=d->term[index];
    for(int i=0;i<d->n;i++) if(t.n[i] && (t.n[i]>32 ||
       (d->pole[i].kind!=TAN && d->pole[i].kind!=TANH))) return 0;
    int r=--t.n[axis];
    Pole q=d->pole[axis];
    int mem=scratch_mark();
    Series *p=scratch_try(3*sizeof *p);
    if(!p) return 0;
    Series *y=p+1,*a=y+1;
    E divisor=integer(q.inverse || q.kind==TANH?-r:r);
    if(!expand(k,a,t.a)) return 0;
    for(int j=0;j<a->n;j++)
        a->t[j].a=field_calc(k,DIV,a->t[j].a,divisor);
    if(!quotient(k,p,y,a,d->h+axis) || !y->n) return 0;
    d->term[index]=d->term[--d->m];
    p->n=0;
    if(!derive(k,p,y,true) || !insert(d,&t,constant(p))) return 0;
    E answer=constant(y);
    for(int i=0;i<d->n;i++) if(t.n[i]) {
        int n=t.n[i];
        q=d->pole[i];
        E v=power(unary(q.kind,q.arg),integer(n));
        answer=q.inverse?divide(answer,v):mul(answer,v);
        p->n=0;
        if(!product(k,p,y,d->h+i,false)) return 0;
        E f=mul(integer(n),constant(p));
        t.n[i]=n-1;
        if(!insert(d,&t,q.inverse && q.kind==TAN?f:neg(f))) return 0;
        t.n[i]=n+1;
        if(i!=axis && !insert(d,&t,q.inverse || q.kind==TANH?f:neg(f))) return 0;
        t.n[i]=n;
    }
    scratch_release(mem);
    return answer;
}

/* A polynomial identity after the Mobius substitution can leave
   a regular summand C*H_i. Accept only an exact quotient in the
   constant Laurent subfield; no obstruction is inferred on failure. */
static E regular_rate(const Chart *d,Field *k,E rest) {
    Series *p=scratch_try(3*sizeof *p);
    if(!p) return 0;
    Series *a=p+1,*y=p+2;
    if(!expand(k,a,rest)) return 0;
    if(!a->n) return z();
    for(int i=0;i<d->n;i++) {
        int saved=mark();
        Field work=*k;
        y->n=0;
        if(quotient(&work,p,y,a,d->h+i) && y->n) {
            int j=0;
            for(;j<y->n;j++)
                if(op(y->t[j].v)!=NUM || op(y->t[j].a)!=NUM) break;
            if(j==y->n) return mul(constant(y),d->pole[i].arg);
        }
        rewind_pool(saved);
    }
    /* The regular part may be a sum of rates from distinct phases.
       Remove a constant multiple at a time, verifying the residual
       in the same field. Lack of a pivot gives no negative result. */
    E sum=z();
    for(int i=0;i<d->n && a->n;i++) {
        const Series *h=d->h+i;
        if(!h->n) continue;
        Mode v=h->t[0];
        for(int j=0;j<a->n;j++) {
            if(!zero(field_calc(k,SUB,a->t[j].v,v.v))) continue;
            E r=field_calc(k,DIV,a->t[j].a,v.a);
            if(k->bad) return 0;
            if(op(r)!=NUM) break;
            sum=cas_add_mul(sum,r,d->pole[i].arg);
            for(int l=0;l<h->n;l++)
                if(!put(k,a,h->t[l].v,neg(field_calc(k,MUL,r,h->t[l].a)))) return 0;
            break;
        }
    }
    return !k->bad && !a->n?sum:0;
}

static E reduce_chart(Chart *d,const Tower *c,Field *k,const E *body,const E *rate,bool *proved) {
    E answer=z();
    for(int step=0;;step++) {
        if(!compact(d,k)) return 0;
        if(obstruction(d)) { *proved=true; return 0; }
        int index=-1,axis=-1;
        /* Remove mixed powers of the first remaining coordinate.
           Once no mixed term contains it, later steps cannot add it. */
        for(int i=0;i<d->n && index<0;i++)
            for(int j=0;j<d->m;j++) {
                Monomial *t=d->term+j;
                if(t->n[i]>1 && width(t,d->n)>1 &&
                   (index<0 || d->term[index].n[i]<t->n[i])) {
                    index=j; axis=i;
                }
            }
        if(index<0) {
            for(int j=0;j<d->m;j++) if(width(d->term+j,d->n)>1) return 0;
            for(int i=0;i<d->n && index<0;i++) {
                int count=0,top=-1;
                for(int j=0;j<d->m;j++) if(d->term[j].n[i]) {
                    count++;
                    if(top<0 || d->term[j].n[i]>d->term[top].n[i]) top=j;
                }
                if(count>1) { index=top; axis=i; }
            }
        }
        if(index<0) break;
        if(step>=TERMS) return 0;
        E v=eliminate(d,k,index,axis);
        if(!v) return 0;
        answer=add(answer,v);
    }
    /* At most one term remains per axis. Their normal poles are
       disjoint. An obstruction on one axis suffices even if a lower
       regular summand has no known primitive. */
    E rest=0;
    bool complete=true;
    for(int j=0;j<d->m;j++) {
        Monomial *t=d->term+j;
        int i=0;
        while(i<d->n && !t->n[i]) i++;
        if(i==d->n) { rest=t->a; continue; }
        Pole q=d->pole[i];
        q.n=t->n[i];
        if(!normal(q) || q.n>INT32_MAX) { complete=false; continue; }
        E b,r;
        int mem=scratch_mark();
        bool ok=fit(c,k,body[i],t->a,rate[i],&q,&b,&r,proved);
        scratch_release(mem);
        if(*proved || k->bad) return 0;
        if(!ok) { complete=false; continue; }
        answer=add(answer,primitive(&q,body[i],b,r));
    }
    if(!complete) return 0;
    if(!rest) return answer;
    E v=polynomial_part(rest,k->x);
    if(!v) v=regular_rate(d,k,rest);
    return v?add(answer,v):0;
}

/* A nonconstant algebraic hyperbolic argument V need not give an
   independent upper variable: e.g. exp(x) can already be in the base.
   Adjoin exp(2V)=M to the lower lattice instead. For a simple normal
   pole with moving, single-character rate H, the residue is a nonzero
   Laurent polynomial A/H times ((M-1)/(M+1))^n or its reciprocal.
   It cannot be constant since M-1 and M+1 are coprime nonunits.
   Only test a single product; other terms might remove this zero. */
static bool lower_hyperbolic(const Chart *d,const E *body,const AngleField *extra) {
    if(d->n!=2 || d->m!=1) return false;
    const Monomial *t=d->term;
    for(int i=0;i<2;i++) {
        int j=1-i;
        if(t->n[i]==1 && normal(d->pole[i]) && d->h[i].n==1 &&
           op(d->h[i].t[0].v)!=NUM && t->n[j] && d->pole[j].kind==TANH &&
           body[j]==d->pole[j].arg && !active(body[j])) {
            if(!extra) return true;
            /* A generator of the highest coefficient stratum is
               a nonconstant Laurent character there. Hence exp(2V)
               is a monomial, never a scalar, in the enlarged lattice.
               An earlier generator might already have exp(2V) in
               the coefficient field; do not use this argument then. */
            const Field *p=extra->k.lower;
            for(int m=0;m<extra->high;m++,p=p->lower)
                if(body[j]==p->t) return true;
        }
    }
    return false;
}

/* A positive identity test for dependent angles. Expand after clearing
   the product of the actual sine/cosine denominators. Every angle
   has nonzero derivative and a common open real chart was certified,
   so this product is not identically zero there. No independence of
   the resulting characters is assumed: we only use exact equality
   of whole phases, never equality modulo an additive constant. */
enum { ATOMS=16 };
typedef struct { E key[ATOMS],a[ATOMS]; int n; } Linear;
static bool linear(Linear *s,E f,E a) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E u=view_f.x,v=view_f.y;
    if(op(a)!=NUM) return false;
    if(k==NEG) return linear(s,u,neg(a));
    if(k==ADD || k==SUB)
        return linear(s,u,a) && linear(s,v,k==SUB?neg(a):a);
    if((k==MUL || k==DIV) && op(v)==NUM && !zero(v))
        return linear(s,u,binary(k,a,v));
    if(k==MUL && op(u)==NUM) return linear(s,v,mul(a,u));
    if(k==NUM) { a=mul(a,f); f=one(); }
    int i=0;
    while(i<s->n && s->key[i]<f) i++;
    if(i<s->n && s->key[i]==f) a=add(a,s->a[i]);
    else {
        if(s->n==ATOMS) return false;
        for(int j=s->n++;j>i;j--) {
            s->key[j]=s->key[j-1];
            s->a[j]=s->a[j-1];
        }
        s->key[i]=f;
    }
    s->a[i]=a;
    return op(a)==NUM;
}

static E phase(E f,E *scale) {
    Linear s={0};
    if(!linear(&s,f,one())) return 0;
    E v=z();
    for(int i=0;i<s.n;i++) {
        E u=s.key[i],a=s.a[i];
        if(zero(a)) continue;
        /* Only real exponents: exp(m log g) = g^m on the chart.
           Removing abs also requires an even exponent. */
        if(scale && op(u)==LOG && den(a)==1 && num(a)>=-32 && num(a)<=32) {
            E b=left(u);
            if(op(b)!=ABS || !(num(a)%2)) {
                if(op(b)==ABS) b=left(b);
                *scale=mul(*scale,power(b,a));
                continue;
            }
        }
        v=cas_add_mul(v,a,u);
    }
    return v;
}

static bool fourier(Field *k,Series *s,E f) {
    int mem=scratch_mark();
    Series *r=curve_expand(f);
    if(!r && active(f)) return false;
    if(!r && upper(f)) return false;
    int n=r?r->n:1;
    for(int i=0;i<n;i++) {
        Mode a=r?r->t[i]:(Mode){z(),z(),f,z()};
        E w=one();
        a.v=phase(a.v,&w); a.u=phase(a.u,NULL);
        if(!a.v || !a.u) return false;
        a.a=field_value(k,mul(a.a,w)); a.b=field_value(k,mul(a.b,w));
        int j=0;
        while(j<s->n && (s->t[j].u!=a.u || s->t[j].v!=a.v)) j++;
        if(j<s->n) {
            a.a=field_calc(k,ADD,a.a,s->t[j].a);
            a.b=field_calc(k,ADD,a.b,s->t[j].b);
        }
        if(k->bad) return false;
        if(zero(a.a) && zero(a.b)) {
            if(j<s->n) s->t[j]=s->t[--s->n];
        } else {
            if(j==MODES) return false;
            if(j==s->n) s->n++;
            s->t[j]=a;
        }
    }
    scratch_release(mem);
    return true;
}

static E factor(E a,E b,int n) {
    return !n || isint(b,1)?a:node(MUL,a,n==1?b:node(POW,b,integer(n)));
}
static E rotated(E u,int turns) {
    E a=node(turns%2?COS:SIN,u,0);
    return turns%4<2?a:neg(a);
}
/* A literal rational displacement, not a comparison of logarithmic
   derivatives. The circular arguments have already been stripped of
   integral quarter turns. A nonzero rational cannot be a multiple of
   pi/2, nor can it move an imaginary hyperbolic pole to a zero/pole. */
static bool displaced(E a,E b) {
    E r=phase(sub(a,b),NULL);
    if(r && op(r)==NUM && !zero(r)) return true;
    r=phase(add(a,b),NULL);
    return r && op(r)==NUM && !zero(r);
}

static bool moving_rate(const Series *h) {
    for(int i=0;i<h->n;i++) if(op(h->t[i].v)!=NUM) return true;
    return false;
}

/* At a simple pole of one axis all the other shifted factors take
   finite nonzero constant values. With just one incident monomial the
   residue can be constant only if its lower coefficient A is a
   constant multiple of H=DT. Check H*DA-A*DH in the exact field. */
static bool varying(Field *k,E f,const Series *h) {
    /* One surviving nonconstant exponential in H rules out a
       constant ratio to a nonzero rational. Avoid differentiating
       the other coefficients, which may be costly nested fractions. */
    if(op(f)==NUM && !zero(f)) for(int i=0;i<h->n;i++) {
        E v=field_diff(k,h->t[i].v);
        if(k->bad) return false;
        if(!zero(v)) return true;
    }
    Series *a=scratch_try(3*sizeof *a);
    if(!a) return false;
    Series *v=a+1,*r=v+1;
    if(!expand(k,a,f) || !derive(k,v,a,false) || !product(k,r,v,h,false)) return false;
    v->n=0;
    return derive(k,v,h,false) && product(k,r,v,a,true) && !k->bad && r->n;
}

/* A translated circular sine/cosine pair with nonzero rational
   separation (modulo quarter turns) cannot cancel with real constant
   amplitudes. The remaining nonzero harmonic requires a solution
       DY + i H Y = c != 0
   in the lower field. Indeed the polynomial part at infinity in the
   upper exponential receives no positive powers from logarithmic
   derivatives. Y has to be Laurent: a nonmonomial denominator would
   give a worse pole in DY (no nonunit invariant Laurent prime, by
   comparing two characters of a putative eigenpolynomial).
   Order the lower lattice with max H>0. Then max Y=-max H<0. If
   min H<0 the lowest product term survives. Otherwise the lowest
   character exp(V) in Y must have Dlog y = -DV - i H_0. Conjugating
   and adding gives Dlog(y*conj y)=-2 DV, impossible at a pole of the
   nonconstant algebraic V. This argument needs real H_0, so is not
   used for hyperbolic Fourier modes. */
static bool circular_pair(const Chart *d,Field *k) {
    if(d->n!=2 || !moving_rate(d->h)) return false;
    for(int i=0;i<2;i++) if(d->pole[i].inverse ||
        (d->pole[i].kind!=SIN && d->pole[i].kind!=COS)) return false;
    if(!displaced(d->pole[0].arg,d->pole[1].arg)) return false;
    Series *a=scratch_try(sizeof *a);
    if(!a) return false;
    bool wave=false;
    for(int j=0;j<d->m;j++) {
        const Monomial *t=d->term+j;
        if(!t->n[0] && !t->n[1]) continue;
        if((uint64_t)t->n[0]+t->n[1]!=1) return false;
        a->n=0;
        if(!expand(k,a,t->a) || a->n!=1 || op(a->t[0].a)!=NUM ||
           op(a->t[0].v)!=NUM) return false;
        wave=true;
    }
    return wave;
}

/* Three directions U,V,W with +/-U +/-V +/-W = q, q a nonzero
   rational modulo quarter turns. Any two are independent once the
   first pair is, by the relation. At a joint normal pole of two,
   the third coordinate is a regular unit. A unique maximal sum of
   the two pole orders therefore still gives a nonconstant residue:
   when forming it at the first pole, all the highest derivatives
   must hit the second, not the regular unit. */
static bool translated_triangle(Chart *d,const Tower *c,Field *k) {
    E a=d->pole[0].arg,b=d->pole[1].arg,w=d->pole[2].arg;
    if(!displaced(add(a,b),w) && !displaced(sub(a,b),w)) return false;
    d->n=2;
    if(!independent(d,c,k)) return false;
    for(int i=0;i<3;i++) if(normal(d->pole[i]))
        for(int j=i+1;j<3;j++) if(normal(d->pole[j])) {
            uint64_t top=0;
            bool unique=false;
            for(int l=0;l<d->m;l++) {
                Monomial *t=d->term+l;
                if(!t->n[i] || !t->n[j]) continue;
                uint64_t order=(uint64_t)t->n[i]+t->n[j];
                if(order>=top) { unique=order>top; top=order; }
            }
            if(unique) return true;
        }
    return false;
}

static __attribute__((noinline)) bool shifted_pole(const Chart *chart,const Tower *c,Field *k) {
    Chart *d=scratch_try(sizeof *d);
    if(!d) return false;
    *d=*chart;
    for(int j=1;j<d->n;j++)
        if((d->pole[j].kind>=SINH)!=(d->pole[0].kind>=SINH)) return false;
    if(!compact(d,k) || k->bad) return false;
    if(circular_pair(d,k)) return true;
    for(int i=0;i<d->n;i++) if(normal(d->pole[i]) && moving_rate(d->h+i)) {
        int j=0;
        for(;j<d->n;j++) if(i!=j && !displaced(d->pole[i].arg,d->pole[j].arg)) break;
        if(j<d->n) continue;
        E weight=0;
        for(j=0;j<d->m;j++) if(d->term[j].n[i]) {
            if(weight || d->term[j].n[i]!=1) break;
            weight=d->term[j].a;
        }
        if(j==d->m && weight) {
            int mem=scratch_mark();
            if(varying(k,weight,d->h+i)) return true;
            scratch_release(mem);
            if(k->bad) return false;
        }
    }
    return d->n==3 && translated_triangle(d,c,k);
}

static E identity(const Chart *d,Field *k,const int *turn) {
    E p[AXES],q[AXES],den=one();
    int degree[AXES]={0};
    for(int i=0;i<d->n;i++) {
        Pole r=d->pole[i];
        E u=r.arg;
        int b=turn[i];
        E s=r.kind>=SINH?node(SINH,u,0):rotated(u,b);
        E c=r.kind>=SINH?node(COSH,u,0):rotated(u,b+1);
        E a=r.kind==COS || r.kind==COSH?c:s;
        E g=r.kind==TAN || r.kind==TANH?c:one();
        p[i]=r.inverse?g:a; q[i]=r.inverse?a:g;
        for(int j=0;j<d->m;j++) {
            uint32_t n=d->term[j].n[i];
            if(n>8) return 0;
            if((int)n>degree[i]) degree[i]=(int)n;
        }
        den=factor(den,q[i],degree[i]);
    }
    Series *s=scratch_try(2*sizeof *s);
    if(!s) return 0;
    for(int j=0;j<d->m;j++) {
        const Monomial *t=d->term+j;
        E a=t->a;
        for(int i=0;i<d->n;i++) {
            a=factor(a,p[i],t->n[i]);
            a=factor(a,q[i],degree[i]-t->n[i]);
        }
        if(!fourier(k,s,a)) return 0;
    }
    if(!s->n) return z();
    Series *v=s+1;
    if(!fourier(k,v,den) || s->n!=v->n) return 0;
    E ratio=0;
    for(int i=0;i<s->n;i++) {
        Mode m=s->t[i];
        int j=0;
        while(j<v->n && (v->t[j].u!=m.u || v->t[j].v!=m.v)) j++;
        if(j==v->n) return 0;
        Mode n=v->t[j];
        if(!ratio) ratio=zero(n.a)?field_calc(k,DIV,m.b,n.b):field_calc(k,DIV,m.a,n.a);
        if(!zero(field_calc(k,SUB,m.a,field_calc(k,MUL,ratio,n.a))) ||
           !zero(field_calc(k,SUB,m.b,field_calc(k,MUL,ratio,n.b))) || k->bad) return 0;
    }
    return polynomial_part(ratio,k->x);
}

/* If every term carries the full phase derivative, a rational
   displacement need not be expanded into upper exponential modes.
   For v=u+q use tan(v)-tan(u)=tan(q)(1+tan(u)tan(v))
   and tanh(v)cosh(u)=sinh(u)+sinh(q)/cosh(v), etc.
   Compute the displacement before reattaching quarter turns. */
static E turn_arg(E u,int t) {
    t%=4;
    return t?add(u,mul(rat(t,2),cas_pi())):u;
}
static E log_cos(E u,bool hyper) {
    return unary(LOG,hyper?unary(COSH,u):unary(ABS,unary(COS,u)));
}
static E pair_primitive(Pole a,Pole b,int ta,int tb) {
    bool hyp=b.kind==TANH;
    if((!hyp && b.kind!=TAN) || hyp!=(a.kind>=SINH)) return 0;
    E u=turn_arg(a.arg,ta),v=turn_arg(b.arg,tb);
    E r=phase(sub(b.arg,a.arg),NULL);
    int sign=1;
    if(!r || op(r)!=NUM) {
        r=phase(sub(neg(b.arg),a.arg),NULL);
        if(!r || op(r)!=NUM) return 0;
        sign=-1; v=neg(v);
    }
    int j=(sign*tb-ta)%4;
    E val;
    if(a.kind==b.kind) {
        E q=0;
        if(zero(r)) {
            if(!hyp && j%2) val=neg(u);
            else val=hyp?sub(u,unary(TANH,u)):sub(unary(TAN,u),u);
        } else {
            if(!hyp && j%2) q=neg(unary(TAN,r));
            else q=divide(one(),unary(hyp?TANH:TAN,r));
            E w=mul(q,sub(log_cos(u,hyp),log_cos(v,hyp)));
            val=hyp?add(u,w):sub(w,u);
        }
    } else if(hyp) {
        E sec=unary(ATAN,unary(SINH,v));
        if(a.kind==COSH) val=add(unary(COSH,u),mul(unary(SINH,r),sec));
        else val=sub(unary(SINH,u),mul(unary(COSH,r),sec));
    } else {
        E sec=cas_log_abs(divide(add(one(),unary(SIN,v)),unary(COS,v)));
        E q=turn_arg(r,j);
        if(a.kind==COS) val=sub(mul(unary(SIN,q),sec),unary(COS,u));
        else val=sub(mul(unary(COS,q),sec),unary(SIN,u));
    }
    return sign==1?val:neg(val);
}
static __attribute__((noinline)) E translated_integral(const Chart *d,Field *k,const int *turn) {
    Series *p=scratch_try(3*sizeof *p);
    if(!p) return 0;
    E sum=z();
    for(int j=0;j<d->m;j++) {
        const Monomial *t=d->term+j;
        int a=-1,b=-1;
        for(int i=0;i<d->n;i++) if(t->n[i]) {
            if(t->n[i]!=1 || d->pole[i].inverse || b>=0) return 0;
            if(a<0) a=i;
            else b=i;
        }
        if(a<0) return 0;
        E u=0;
        if(b>=0) {
            if(d->pole[b].kind!=TAN && d->pole[b].kind!=TANH) {
                int n=a; a=b; b=n;
            }
            u=pair_primitive(d->pole[a],d->pole[b],turn[a],turn[b]);
        } else {
            Pole q=d->pole[a];
            E v=turn_arg(q.arg,turn[a]);
            if(q.kind==SIN) u=neg(unary(COS,v));
            if(q.kind==COS) u=unary(SIN,v);
            if(q.kind==SINH) u=unary(COSH,v);
            if(q.kind==COSH) u=unary(SINH,v);
            if(q.kind==TAN) u=neg(log_cos(v,false));
            if(q.kind==TANH) u=log_cos(v,true);
        }
        if(!u) return 0;
        Series *y=p+1,*v=p+2;
        p->n=y->n=v->n=0;
        if(!expand(k,v,t->a)) return 0;
        if(!v->n) continue;
        if(!quotient(k,p,y,v,d->h+a) || !y->n) return 0;
        for(int i=0;i<y->n;i++)
            if(op(y->t[i].a)!=NUM || op(y->t[i].v)!=NUM) return 0;
        sum=add(sum,mul(constant(y),u));
    }
    return sum;
}


/* Some apparent upper generators already lie in the base field.
   Only fold tanh(L) when exp(2 L)=w is rational on the whole
   admitted chart. The nonconstant rate certifies w-1 is not
   identically zero, even for a reciprocal occurrence. Do this
   after validating all logarithms and before testing rank. */
static E fold_logs(const Chart *d,E f) {
    E g=f;
    for(int i=0;i<d->n;i++) {
        const Pole *p=d->pole+i;
        if(p->kind!=TANH || active(p->arg)) continue;
        E v=one(),rem=phase(mul(integer(2),p->arg),&v);
        if(!rem || !zero(rem) || zero(v) || isint(v,1)) continue;
        E a=node(DIV,sub(v,one()),add(v,one()));
        g=subst(g,node(TANH,p->arg,0),a);
    }
    return g==f?0:g;
}

/* Lift an angular denominator without cancelling it. All original
   scalar leaves still have to pass inspect(), and the final denominator
   must be a nonzero polynomial in certified independent coordinates. */
typedef struct { E q,numerator; uint32_t m; } Denominator;

static E lift(E f,Denominator *d) {
    tick();
    if(!upper(f)) return f;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==DIV && upper(b)) {
        *d=(Denominator){b,0,1};
        if(op(b)==POW && cas_exact_den(right(b))==1 && num(right(b))>0)
            *d=(Denominator){left(b),0,num(right(b))};
        /* Match successively divided products as well as a single
           composite denominator. No cancellation of either factor. */
        if(op(a)==DIV && upper(right(a))) {
            Denominator v={0};
            E u=lift(a,&v);
            if(u && v.q && v.m==d->m) {
                d->q=node(MUL,v.q,d->q);
                return u;
            }
        }
        return a;
    }
    if(k==POW && cas_exact_den(b)==1 && num(b)<0) {
        *d=(Denominator){a,0,0u-(uint32_t)num(b)};
        return one();
    }
    if(k<ADD || k>NEG || k==POW) return f;
    Denominator u={0},v={0};
    E p=lift(a,&u),q=b?lift(b,&v):0;
    if(!p || (b && !q)) return 0;
    if(!u.q && !v.q) return f;
    if(k==NEG) { *d=u; return node(NEG,p,0); }
    if(k==ADD || k==SUB) {
        if(u.q && v.q && u.q!=v.q) {
            if(u.m!=1 || v.m!=1) return 0;
            p=node(MUL,p,v.q); q=node(MUL,q,u.q);
            *d=(Denominator){node(MUL,u.q,v.q),0,1};
        } else {
            *d=u.m>v.m?u:v;
            if(d->m-u.m>6 || d->m-v.m>6) return 0;
            while(u.m++<d->m) p=node(MUL,p,d->q);
            while(v.m++<d->m) q=node(MUL,q,d->q);
        }
    } else if(u.q && v.q) {
        if(u.q==v.q && UINT32_MAX-u.m>=v.m) *d=(Denominator){u.q,0,u.m+v.m};
        else if(u.m==v.m) *d=(Denominator){node(MUL,u.q,v.q),0,u.m};
        else return 0;
    } else *d=u.q?u:v;
    if(k==MUL && isint(p,1)) return q;
    if(k==MUL && isint(q,1)) return p;
    return node(k,p,q);
}

/* Expand only small positive powers of sums that cannot be represented
   by a single chart coordinate. Direct wave powers remain sparse. */
static E angular_powers(E f) {
    tick();
    int k=op(f);
    if(k<ADD || k>NEG) return f;
    E a=left(f),b=right(f);
    if(k==POW) {
        if(cas_exact_den(b)!=1 || num(b)<2 || num(b)>5 ||
           (op(a)!=ADD && op(a)!=SUB) || !upper(a)) return f;
        E t=angular_powers(a),v=t;
        for(int i=1;i<num(b);i++) v=node(MUL,v,t);
        return v;
    }
    E l=angular_powers(a),r=b && k!=DIV?angular_powers(b):b;
    return l==a && r==b?f:node(k,l,r);
}

/* Keep the term bound on the combined support, not on the
   distributive expansion of the whole expression. Preserve every
   scalar leaf as a raw node until domain verification is complete. */
static bool scatter(Chart *p,Chart *row,E f,bool minus) {
    tick();
    int k=op(f);
    if(k==ADD || k==SUB)
        return scatter(p,row,left(f),minus) && scatter(p,row,right(f),minus!=(k==SUB));
    if(k==NEG) return scatter(p,row,left(f),!minus);
    row->m=1;
    row->term[0]=(Monomial){.a=minus?integer(-1):one()};
    int mem=scratch_mark();
    Chart *lhs=NULL;
    if(!distribute(row,0,f,false)) {
        /* Merge like powers on the left before multiplying by the
           right. This keeps products of small binomial powers sparse.
           insert() uses raw sums, preserving the scalar domain. */
        if(k!=MUL || !(lhs=scratch_try(sizeof *lhs)) ||
           !scatter(lhs,row,left(f),minus)) return false;
    }
    int n=lhs?lhs->m:1;
    for(int j=0;j<n;j++) {
        if(lhs) {
            row->term[0]=lhs->term[j]; row->m=1;
            if(!distribute(row,0,right(f),false)) return false;
        }
        p->n=row->n;
        for(int i=0;i<row->m;i++) if(!insert(p,row->term+i,row->term[i].a)) return false;
    }
    scratch_release(mem);
    return true;
}

static Chart *split_fraction(E f,Chart *p,Denominator *den) {
    E a=lift(f,den);
    if(!a || !den->q) return NULL;
    den->numerator=a;
    memset(p,0,sizeof *p);
    Chart *q=scratch_try(sizeof *q);
    if(!q) return NULL;
    int saved=mark();
    p->term[0].a=one(); p->m=1;
    if(!distribute(p,0,a,false)) {
        rewind_pool(saved);
        memset(p,0,sizeof *p);
        if(!scatter(p,q,angular_powers(a),false)) return NULL;
        p->exponential=q->exponential;
        memcpy(p->pole,q->pole,sizeof p->pole);
        memset(q,0,sizeof *q);
    }
    q->n=p->n;
    memcpy(q->pole,p->pole,sizeof p->pole);
    q->term[0].a=one(); q->m=1;
    if(!distribute(q,0,den->q,false)) return NULL;
    p->n=q->n;
    p->exponential|=q->exponential;
    memcpy(p->pole,q->pole,sizeof p->pole);
    return q;
}

static uint32_t degree(const Chart *p,int i) {
    uint32_t top=0;
    for(int j=0;j<p->m;j++) if(p->term[j].n[i]>top) top=p->term[j].n[i];
    return top;
}

/* K is the algebraic/primitive tower, before adjoining lower
   exponentials. A moving H=DU is transcendental over K. At infinity
   in t=tan(U), a degree excess of one gives a nonzero residue
   -lc(P)/(H lc(Q)^m). When both leading coefficients lie in K
   (possibly with other independent upper variables), this residue
   cannot be constant. This test does not require expanding Q^m. */
static bool base_terms(const Chart *p,int axis,uint32_t degree) {
    for(int i=0;i<p->m;i++)
        if(p->term[i].n[axis]>=degree && active(p->term[i].a)) return false;
    return true;
}

/* For a fraction in t alone, with P,Q in K[t], find a root a
   of a squarefree linear or quadratic Q not shared by P, using a
   determinant if both polynomials are linear. Exclude the
   special roots +/-i. The residue at a is P(a) divided by
   (D_K Q)(a)+(1+a^2)*Q'(a)*H. Its denominator has a nonzero
   coefficient of H over the algebraic closure of K. */
static bool proper_pole(const Chart *p,const Chart *q,Field *k) {
    if(p->n!=1 || p->pole[0].kind!=TAN || p->pole[0].inverse ||
       !moving_rate(p->h) || !base_terms(p,0,0) || !base_terms(q,0,0)) return false;
    unsigned n=degree(q,0);
    unsigned m=degree(p,0);
    if(!n || n>2 || m>1) return false;
    if(n==1 && !m) return true;
    E a[3]={z(),z(),z()};
    for(int j=0;j<q->m;j++) a[q->term[j].n[0]]=field_value(k,q->term[j].a);
    if(k->bad) return false;
    if(n==1) {
        E c[2]={z(),z()};
        for(int j=0;j<p->m;j++) c[p->term[j].n[0]]=field_value(k,p->term[j].a);
        E det=field_calc(k,SUB,field_calc(k,MUL,c[1],a[0]),field_calc(k,MUL,c[0],a[1]));
        return !k->bad && !zero(det);
    }
    if(zero(a[1]) && zero(field_calc(k,SUB,a[2],a[0]))) return false;
    E b=field_calc(k,MUL,a[1],a[1]),c=field_calc(k,MUL,a[2],a[0]);
    E d=field_calc(k,SUB,b,field_calc(k,MUL,integer(4),c));
    return !k->bad && !zero(d);
}

/* At infinity in t_i a degree excess of one gives a simple pole.
   Its residue is a nonzero scalar times lc(P)/(H_i lc(Q)^m).
   Different orders at zero or infinity in any other independent
   coordinate already preclude constancy, regardless of m. */
static bool lead_pole(const Chart *p,const Chart *q,uint32_t m) {
    for(int i=0;i<p->n;i++) if(normal(p->pole[i])) {
        uint32_t a=degree(p,i),b=degree(q,i);
        if(a!=(uint64_t)m*b+1) continue;
        if(p->pole[i].kind==TAN && moving_rate(p->h+i) &&
           base_terms(p,i,a) && base_terms(q,i,b)) return true;
        for(int j=0;j<p->n;j++) if(i!=j) {
            uint32_t min[2],max[2];
            for(int k=0;k<2;k++) {
                const Chart *d=k?q:p;
                min[k]=UINT32_MAX; max[k]=0;
                for(int r=0;r<d->m;r++) if(d->term[r].n[i]==(k?b:a)) {
                    uint32_t n=d->term[r].n[j];
                    if(n<min[k]) min[k]=n;
                    if(n>max[k]) max[k]=n;
                }
            }
            if(min[0]!=(uint64_t)m*min[1] || max[0]!=(uint64_t)m*max[1]) return true;
        }
    }
    return false;
}

/* Q=a+b t with rational constants. W=(a*t-s*b)/(a+b*t) satisfies
   DW=H(1+s W^2), determinant a^2+s b^2. The inverse substitution
   sends t/Q to (s*b+a W)/det and 1/Q to (a-b W)/det. Thus whenever
   deg_t(P)<=m the ordinary sparse Hermite reduction applies again.
   Hyperbolic shifts outside (-1,1) require the reciprocal chart. */
static E rotate_fraction(Chart *p,Chart *q,uint32_t m,Field *k,const Tower *c,
                         const E *body,const E *rate,bool *proved) {
    if(q->m!=2) return 0;
    Monomial *u=q->term,*v=u+1;
    if(width(u,q->n)) { Monomial *t=u; u=v; v=t; }
    if(width(u,q->n) || width(v,q->n)!=1) return 0;
    int i=0;
    while(!v->n[i]) i++;
    Pole *w=p->pole+i;
    if(v->n[i]!=1 || w->inverse || (w->kind!=TAN && w->kind!=TANH)) return 0;
    E a=field_value(k,u->a),b=field_value(k,v->a);
    if(k->bad || op(a)!=NUM || op(b)!=NUM || zero(a) || zero(b)) return 0;
    bool hyp=w->kind==TANH;
    E sb=hyp?neg(b):b,det=add(mul(a,a),mul(b,sb));
    if(op(det)!=NUM || zero(det)) return 0;
    /* A single numerator monomial is a unit at t=-a/b. Another
       normal pole then gives order m+n-1 in that residue. */
    if(p->m==1) for(int j=0;j<p->n;j++)
        if(j!=i && p->term[0].n[j] && normal(p->pole[j])) { *proved=true; return 0; }
    if(m>8 || degree(p,i)>m) return 0;
    E shift;
    if(hyp) {
        E r=add(a,b),s=sub(a,b);
        if(num(det)<0) { s=neg(s); w->inverse=true; }
        shift=mul(rat(1,2),unary(LOG,divide(r,s)));
    } else shift=neg(unary(ATAN,divide(b,a)));
    w->arg=add(w->arg,shift);
    q->m=0;
    for(int j=0;j<p->m;j++) {
        Monomial t=p->term[j];
        E coef[9];
        coef[0]=one();
        for(unsigned r=0;r<m;r++) {
            E l=r<t.n[i]?sb:a,h=r<t.n[i]?a:neg(b);
            coef[r+1]=z();
            for(int j=(int)r+1;j>=0;j--) {
                E u=mul(coef[j],l);
                if(j) u=cas_add_mul(u,coef[j-1],h);
                coef[j]=divide(u,det);
                if(op(coef[j])!=NUM) return 0;
            }
        }
        for(unsigned r=0;r<=m;r++) {
            t.n[i]=r;
            if(!insert(q,&t,mul(coef[r],t.a))) return 0;
        }
    }
    memcpy(q->pole,p->pole,sizeof p->pole);
    return reduce_chart(q,c,k,body,rate,proved);
}

/* Differentiate the angular polynomial before specializing any other
   coordinate. Specializing first would silently omit moving poles. */
static bool total_derivative(Chart *r,const Chart *q,Field *k) {
    int mem=scratch_mark();
    Series *a=scratch_try(2*sizeof *a);
    if(!a) return false;
    r->n=q->n;
    r->h=q->h;
    memcpy(r->pole,q->pole,sizeof r->pole);
    Series *b=a+1;
    for(int j=0;j<q->m;j++) {
        Monomial t=q->term[j];
        a->n=b->n=0;
        if(!expand(k,a,t.a) || !derive(k,b,a,false) || !insert(r,&t,constant(b))) return false;
        for(int i=0;i<q->n;i++) if(t.n[i]) {
            Pole p=q->pole[i];
            if((p.kind!=TAN && p.kind!=TANH) || t.n[i]>32) return false;
            int n=t.n[i];
            b->n=0;
            if(!product(k,b,a,q->h+i,false)) return false;
            E f=mul(integer(n),constant(b));
            t.n[i]=n-1;
            if(!insert(r,&t,p.inverse && p.kind==TAN?neg(f):f)) return false;
            t.n[i]=n+1;
            if(!insert(r,&t,p.inverse || p.kind==TANH?neg(f):f)) return false;
            t.n[i]=n;
        }
    }
    scratch_release(mem);
    return compact(r,k);
}

/* Each valid specialization must give the same constant residue.
   -1 proves incompatibility, 1 verifies this comparison exactly,
   and 0 denotes no usable comparison (including a zero denominator). */
typedef struct { Series num,den; E value; } Ratio;
static int compare_ratio(const Tower *c,Field *k,Ratio *r,E f,E g) {
    int mem=scratch_mark();
    Series *p=scratch_try(3*sizeof *p);
    if(!p) return 0;
    Series *a=p+1,*b=a+1;
    if(!expand(k,a,f) || !expand(k,b,g) || !b->n) return 0;
    if(!r->value) r->value=candidate(c,k,&r->num,&r->den,a,b,NULL);
    if(!r->value || !product(k,p,a,&r->den,false) ||
       !product(k,p,b,&r->num,true) || k->bad) return 0;
    int ok=p->n?-1:1;
    scratch_release(mem);
    return ok;
}

/* A range of exact rational evaluations suffices for a negative
   certificate, never for asserting an identity. With degree < 0
   extract one coefficient; otherwise evaluate the homogeneous form
   at the projective root (-C:B) of Q=B*t+C. */
static E at_root(const Chart *p,int axis,int sample,int deg,E x,E y) {
    E sum=z();
    for(int j=0;j<p->m;j++) {
        const Monomial *t=p->term+j;
        unsigned m=t->n[axis];
        if(deg<0 && m!=(unsigned)(-deg-1)) continue;
        E coef=one();
        for(int i=0;i<p->n;i++) if(i!=axis && t->n[i]) {
            int r=sample==0?1:sample==1?0:sample==2?-1:sample==3?2:sample==4+i?-1:1;
            if(!r) { coef=z(); break; }
            if(r==-1 && t->n[i]%2) coef=neg(coef);
            if(r==2) {
                if(t->n[i]>20) return 0;
                coef=mul(coef,integer(1<<t->n[i]));
                if(op(coef)!=NUM) return 0;
            }
        }
        if(zero(coef)) continue;
        E v=mul(coef,t->a);
        if(deg>=0) v=factor(factor(v,x,m),y,deg-(int)m);
        sum=zero(sum)?v:node(ADD,sum,v);
    }
    return sum;
}

/* A simple linear factor in one coordinate identifies a rational
   place over the others. Wherever DQ(-C/B) is nonzero, the residue
   P(-C/B)/DQ(-C/B) must be constant. Clear B to the same degree
   (at least two) on both sides; since the quadratic term of DQ is
   divisible by B, a specialization with B=0 is discarded as well.
   Failure of a single necessary comparison suffices.

   For P/Q^2 first subtract D(-P/(Q DQ)). The remaining simple
   pole has residue (DP DQ - P D^2Q)/(DQ)^3 evaluated on Q=0.
   Take both total derivatives before specialization. With A=-C
   evaluate P, DP, DQ, D^2Q homogeneously in (A,B) to degrees
   d,d+1,2,3. Restore the missing B^(3-d) in the residue; B=0
   still forces the tested denominator to vanish. */
static bool linear_pole(const Chart *p,const Chart *q,const Chart *dq,
                        const Tower *c,Field *k,bool twice) {
    Chart *dp=NULL,*ddq=NULL;
    if(twice) {
        dp=scratch_try(2*sizeof *dp);
        if(!dp) return false;
        ddq=dp+1;
        if(!total_derivative(dp,p,k) || !total_derivative(ddq,dq,k)) return false;
    }
    for(int i=0;i<p->n;i++) if(degree(q,i)==1 && degree(p,i)<=6) {
        int deg=degree(p,i),saved=mark(),mem=scratch_mark();
        if(deg<2) deg=2;
        Ratio *r=scratch_try(sizeof *r);
        if(!r) return false;
        for(int s=0;s<4+p->n;s++) {
            CasCheckpoint check_at=cas_checkpoint();
            int at=check_at.pool,m=check_at.mem;
            bool fixed=r->value!=0;
            E b=at_root(q,i,s,-2,0,0),a=at_root(q,i,s,-1,0,0);
            if(a && b && !zero(b)) {
                E f=at_root(p,i,s,deg,neg(a),b);
                E g=at_root(dq,i,s,twice?2:deg,neg(a),b);
                if(twice && f && g) {
                    E v=at_root(dp,i,s,deg+1,neg(a),b);
                    E h=at_root(ddq,i,s,3,neg(a),b);
                    if(!v || !h) return false;
                    f=sub(mul(v,g),mul(f,h));
                    g=cas_pow_int(g,3);
                    if(deg<3) f=factor(f,b,3-deg);
                    if(deg>3) g=factor(g,b,deg-3);
                }
                if(f && g && compare_ratio(c,k,r,f,g)<0) return true;
            }
            if(k->bad) return false;
            if(fixed || !r->value) rewind_pool(at);
            scratch_release(m);
        }
        rewind_pool(saved);
        scratch_release(mem);
    }
    return false;
}

static E proportional(const Chart *p,const Chart *q,const Tower *c,Field *k) {
    if(p->m!=q->m || !p->m) return 0;
    Ratio *r=scratch_try(sizeof *r);
    if(!r) return 0;
    for(int i=0;i<p->m;i++) {
        int j=0;
        while(j<q->m && memcmp(p->term[i].n,q->term[j].n,p->n*sizeof(uint32_t))) j++;
        if(j==q->m || compare_ratio(c,k,r,p->term[i].a,q->term[j].a)!=1) return 0;
    }
    return r->value;
}

static E coefficient(const Chart *p,const Monomial *term) {
    for(int i=0;i<p->m;i++)
        if(!memcmp(p->term[i].n,term->n,p->n*sizeof *term->n)) return p->term[i].a;
    return z();
}

/* Recover one Laurent coefficient by exact division, retaining a
   result only in the supported sparse representation. */
static E recover(Field *k,E a,E b,E *rate) {
    if(zero(a)) { if(rate) *rate=z(); return z(); }
    int mem=scratch_mark();
    Series *s=scratch_try(4*sizeof *s);
    if(!s) return 0;
    Series *p=s+1,*q=p+1,*y=q+1;
    if(!expand(k,p,a) || !expand(k,q,b) || !q->n ||
       !quotient(k,s,y,p,q) || (!y->n && p->n)) return 0;
    if(rate) {
        s->n=0;
        if(!derive(k,s,y,false)) return 0;
        *rate=constant(s);
    }
    E u=constant(y);
    scratch_release(mem);
    return u;
}

/* Subtracting a verified candidate derivative can leave a multiple
   of S=B*Q. If the input denominator was Q^2, cancel exactly one Q
   before testing the residue. This often avoids products of three
   large algebraic rates. Failure is not an obstruction. */
static bool smaller_pole(Chart *left,const Chart *q,const Chart *dq,
                         int axis,const Tower *c,Field *k) {
    if(left->m!=q->m) return false;
    Monomial first=q->term[0];
    if(axis>=0) first.n[axis]++;
    E dg,g=recover(k,coefficient(left,&first),first.a,&dg);
    if(!g || zero(g)) return false;
    for(int j=0;j<q->m;j++) {
        Monomial t=q->term[j];
        if(axis>=0) t.n[axis]++;
        if(!insert(left,&t,neg(mul(g,t.a)))) return false;
    }
    if(!compact(left,k) || left->m || k->bad) return false;
    Monomial v={.a=g};
    if(axis>=0) v.n[axis]=1;
    left->term[left->m++]=v;
    return linear_pole(left,q,dq,c,k,false);
}

/* Two coefficient columns, P = Y R + Z S.
   For a simple Q, R=DQ, S=Q: require DY=0 and integrate Z separately.
   For m>1 take B=t_i or 1, S=B Q, R=Q DB+(1-m) B DQ:
           D(Y B / Q^(m-1)) = (Y R+(DY) S)/Q^m.
   For B=1 the supplied column is DQ, so restore the factor 1-m
   below. An exposed coefficient of R determines a candidate Y;
   check the entire cross-multiplied identity before accepting. */
static E weighted(const Chart *p,const Chart *r,const Chart *q,Denominator den,
                  int axis,Field *k,const Chart *dq,const Tower *c,bool *proved) {
    int i;
    for(i=0;i<r->m;i++) {
        Monomial t=r->term[i];
        if(axis>=0) {
            if(!t.n[axis]) break;
            t.n[axis]--;
        }
        if(zero(coefficient(q,&t))) break;
    }
    if(i==r->m || !q->m || den.m>INT32_MAX) return 0;
    const Monomial *pivot=r->term+i;
    E dy,y=recover(k,coefficient(p,pivot),pivot->a,&dy);
    if(!y) return 0;
    E u=den.q,exponent=integer(1-(int)den.m),answer,scale;
    if(den.m==1) {
        if(!zero(dy)) return 0;
        const Monomial *t=q->term;
        E a=sub(coefficient(p,t),mul(y,coefficient(r,t))),dz;
        scale=recover(k,a,t->a,&dz);
        if(!scale) return 0;
        E v=polynomial_part(scale,k->x);
        if(!v) v=regular_rate(p,k,scale);
        if(!v) return 0;
        answer=add(mul(y,cas_log_abs(u)),v);
    } else {
        E b=divide(one(),exponent);
        scale=axis<0?mul(b,dy):dy;
        if(axis>=0) {
            Pole w=p->pole[axis];
            b=unary(w.kind,w.arg);
            if(w.inverse) b=divide(one(),b);
        }
        answer=mul(mul(y,b),power(u,exponent));
    }
    Chart *check=scratch_try(sizeof *check);
    if(!check) return 0;
    *check=*p;
    for(i=0;i<r->m;i++)
        if(!insert(check,r->term+i,neg(mul(y,r->term[i].a)))) return 0;
    for(i=0;i<q->m;i++) {
        Monomial t=q->term[i];
        if(axis>=0) t.n[axis]++;
        if(!insert(check,&t,neg(mul(scale,t.a)))) return 0;
    }
    if(!compact(check,k) || k->bad) return 0;
    if(!check->m) return answer;
    if(den.m==2 && smaller_pole(check,q,dq,axis,c,k)) *proved=true;
    return 0;
}

/* A repeated denominator can itself be a derivative even when
   individual summands have nonconstant residues. Match the complete
   polynomial Q*Dt_i-(m-1)*t_i*DQ before returning t_i/Q^(m-1). */
static E quotient_primitive(const Chart *p,const Chart *q,const Chart *dq,
                            Denominator den,const Tower *c,Field *k,bool *proved) {
    if(den.m<2 || den.m>INT32_MAX || q->m>8) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    for(int i=0;i<p->n;i++) {
        Pole t=p->pole[i];
        if(t.kind!=TAN && t.kind!=TANH) continue;
        cas_rewind(mem,saved);
        Chart *r=scratch_try(sizeof *r);
        if(!r) return 0;
        r->n=p->n;
        E h=constant(p->h+i),m=integer(1-(int)den.m);
        for(int j=0;j<q->m;j++) {
            Monomial v=q->term[j];
            E a=mul(h,v.a);
            if(!insert(r,&v,t.inverse && t.kind==TAN?neg(a):a)) return 0;
            v.n[i]+=2;
            if(!insert(r,&v,t.inverse || t.kind==TANH?neg(a):a)) return 0;
        }
        for(int j=0;j<dq->m;j++) {
            Monomial v=dq->term[j];
            v.n[i]++;
            if(!insert(r,&v,mul(m,v.a))) return 0;
        }
        Field work=*k;
        if(!compact(r,&work)) continue;
        CasCheckpoint check_base=cas_checkpoint();
        int base=check_base.pool,here=check_base.mem;
        E s=proportional(p,r,c,&work);
        if(!s) {
            cas_rewind(here,base);
            work=*k;
            E v=weighted(p,r,q,den,i,&work,dq,c,proved);
            if(v || *proved) return v;
            continue;
        }
        E w=unary(t.kind,t.arg);
        return mul(mul(s,t.inverse?divide(one(),w):w),power(den.q,m));
    }
    return 0;
}

/* For P=a Q DQ+b DQ choose a term unique to Q DQ to obtain the
   only possible a. Check every coefficient of the residual for b. */
static E log_pair(const Chart *p,const Chart *q,const Chart *dq,E base,
                  const Tower *c,Field *k) {
    if(p->m<=dq->m || !dq->m || q->m*dq->m>TERMS) return 0;
    Chart *r=scratch_try(sizeof *r);
    if(!r) return 0;
    r->n=p->n;
    for(int i=0;i<q->m;i++) for(int j=0;j<dq->m;j++) {
        Monomial t=q->term[i];
        for(int u=0;u<p->n;u++) t.n[u]+=dq->term[j].n[u];
        if(!insert(r,&t,mul(t.a,dq->term[j].a))) return 0;
    }
    if(!compact(r,k)) return 0;
    int axis=0;
    while(axis<p->n && !degree(q,axis)) axis++;
    if(axis==p->n) return 0;
    uint32_t top=degree(dq,axis);
    int j=0;
    while(j<r->m && r->term[j].n[axis]<=top) j++;
    if(j==r->m) return 0;
    Monomial t=r->term[j];
    int i=0;
    while(i<p->m && memcmp(p->term[i].n,t.n,p->n*sizeof t.n[0])) i++;
    Ratio *a=scratch_try(sizeof *a);
    if(i==p->m || !a || compare_ratio(c,k,a,p->term[i].a,t.a)!=1) return 0;
    for(i=0;i<r->m;i++) r->term[i].a=neg(mul(a->value,r->term[i].a));
    for(i=0;i<p->m;i++) if(!insert(r,p->term+i,p->term[i].a)) return 0;
    if(!compact(r,k)) return 0;
    E b=r->m?proportional(r,dq,c,k):z();
    return b?sub(mul(a->value,cas_log_abs(base)),divide(b,base)):0;
}

/* Sparse polynomial arithmetic over the lower differential field.
   Term order is lexicographic. A coefficient quotient is only a
   candidate: after subtraction re-expand the entire coefficient and
   require a strict decrease before using the next leading term. */
static int order(const Chart *p,const Monomial *a,const Monomial *b) {
    for(int i=0;i<p->n;i++) if(a->n[i]!=b->n[i]) return a->n[i]>b->n[i]?1:-1;
    return 0;
}
static const Monomial *leading(const Chart *p) {
    const Monomial *v=p->term;
    for(int i=1;i<p->m;i++) if(order(p,p->term+i,v)>0) v=p->term+i;
    return v;
}
static bool accumulate_term(Chart *p,const Monomial *a,const Chart *b,E factor) {
    E c=mul(factor,a->a);
    for(int i=0;i<b->m;i++) {
        Monomial t=b->term[i];
        for(int j=0;j<p->n;j++) {
            if(UINT32_MAX-t.n[j]<a->n[j]) return false;
            t.n[j]+=a->n[j];
        }
        if(!insert(p,&t,mul(c,t.a))) return false;
    }
    return true;
}
static bool sparse_divide(Chart *p,const Chart *q,Chart *result,Field *k) {
    if(!q->m) return false;
    const Monomial *d=leading(q);
    result->m=0;
    while(p->m) {
        tick();
        Monomial prev=*leading(p),t=prev;
        for(int i=0;i<p->n;i++) {
            if(t.n[i]<d->n[i]) return false;
            t.n[i]-=d->n[i];
        }
        t.a=recover(k,t.a,d->a,NULL);
        if(!t.a || zero(t.a) || !insert(result,&t,t.a) ||
           !accumulate_term(p,&t,q,integer(-1)) || !compact(p,k) ||
           (p->m && order(p,leading(p),&prev)>=0)) return false;
    }
    return !k->bad;
}

/* Pick an inexpensive representative modulo Q before distributing
   products. This is only a way to propose V. Do not replace anything
   inside transcendental calls or invert a zero after substitution. */
static E modulo_hint(E f,E q) {
    tick();
    if(f==q) return z();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==POW && a==q && cas_exact_den(b)==1 && num(b)>0) return z();
    if(k<ADD || k>NEG || k==POW) return f;
    E l=modulo_hint(a,q),r=b && k!=DIV?modulo_hint(b,q):b;
    if(a==l && b==r) return f;
    if(k==MUL && (zero(l) || zero(r))) return z();
    if((k==NEG || k==DIV) && zero(l)) return z();
    if((k==ADD || k==SUB) && zero(r)) return l;
    if(k==ADD && zero(l)) return r;
    return node(k,l,r);
}
static E expression(const Chart *p) {
    E v=z();
    for(int i=0;i<p->m;i++) {
        const Monomial *t=p->term+i;
        E a=t->a;
        for(int j=0;j<p->n;j++) if(t->n[j]) {
            Pole w=p->pole[j];
            E u=power(unary(w.kind,w.arg),integer64(t->n[j]));
            a=w.inverse?divide(a,u):mul(a,u);
        }
        v=add(v,a);
    }
    return v;
}

/* Reduce large algebraic sums before the next division. */
static bool normalize_coefficients(Chart *p,Field *k) {
    int mem=scratch_mark();
    Series *s=scratch_try(sizeof *s);
    if(!s) return false;
    for(int j=0;j<p->m;j++) {
        s->n=0;
        if(!expand(k,s,p->term[j].a)) return false;
        p->term[j].a=constant(s);
    }
    scratch_release(mem);
    return !k->bad;
}

/* For an integrand P/Q^m with m>=2 the numerator of D(V/Q^(m-1))
   is Q DV + (1-m) V DQ. Recover V from the congruence modulo Q,
   differentiate in the actual field (including variable coefficients),
   then subtract from the ORIGINAL P. If a regular or logarithmic part
   remains, require exact division by Q^(m-1) and an independent
   certificate for the resulting simple-denominator integral. */
static E reconstruct(const Chart *p,const Chart *q,const Chart *dq,Denominator den,
                     const Tower *c,Field *k) {
    if(den.m<2 || den.m>INT32_MAX || !dq->m) return 0;
    E hint=modulo_hint(den.numerator,den.q);
    Chart *r=scratch_try(3*sizeof *r);
    if(!r) return 0;
    Chart *y=r+1,*dy=r+2;
    *y=*p;
    r->n=p->n; r->m=1; r->term[0].a=one();
    memcpy(r->pole,p->pole,sizeof r->pole);
    if(!distribute(r,0,hint,false) || r->n!=p->n || !compact(r,k) ||
       !sparse_divide(r,dq,y,k)) return 0;
    E degree=integer(1-(int)den.m);
    for(int i=0;i<y->m;i++) y->term[i].a=divide(y->term[i].a,degree);
    if(!total_derivative(dy,y,k)) return 0;
    *r=*p;
    for(int i=0;i<dy->m;i++)
        if(!accumulate_term(r,dy->term+i,q,integer(-1))) return 0;
    for(int i=0;i<y->m;i++)
        if(!accumulate_term(r,y->term+i,dq,neg(degree))) return 0;
    if(!compact(r,k) || k->bad) return 0;
    E answer=mul(expression(y),power(den.q,degree));
    if(!r->m) return answer;
    if(den.m>16 || !normalize_coefficients(r,k)) return 0;
    for(unsigned j=1;j<den.m;j++) {
        if(!sparse_divide(r,q,y,k)) return 0;
        Chart *tmp=r; r=y; y=tmp;
    }
    CasCheckpoint check_base=cas_checkpoint();
    int base=check_base.pool,here=check_base.mem;
    Field work=*k;
    E a=proportional(r,dq,c,&work);
    if(a) return cas_add_mul(answer,a,cas_log_abs(den.q));
    cas_rewind(here,base);
    den.m=1;
    bool unused=false;
    E tail=weighted(r,dq,q,den,-1,k,dq,c,&unused);
    return tail?add(answer,tail):0;
}

static E rational_chart(Chart *p,Chart *q,Denominator den,const Tower *c,Field *k,
                        E *body,E *rate,bool *proved) {
    q->h=p->h;
    if(!compact(p,k) || !compact(q,k) || !q->m || k->bad) return 0;
    if(!p->m) return z();
    if(lead_pole(p,q,den.m) || (den.m==1 && proper_pole(p,q,k))) {
        *proved=true; return 0;
    }
    if(k->bad) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Chart *dq=scratch_try(sizeof *dq);
    Field work=*k;
    if(dq && total_derivative(dq,q,&work)) {
        E v=proportional(p,dq,c,&work);
        if(v) {
            if(den.m==1) return mul(v,cas_log_abs(den.q));
            E r=integer64(1-(int64_t)den.m);
            return mul(divide(v,r),power(den.q,r));
        }
        if(!work.bad) {
            CasCheckpoint check_base=cas_checkpoint();
            int base=check_base.pool,here=check_base.mem;
            Field test=work;
            v=weighted(p,dq,q,den,-1,&test,dq,c,proved);
            if(v || *proved) return v;
            cas_rewind(here,base);
        }
        if(den.m>1 && !work.bad) {
            CasCheckpoint check_base=cas_checkpoint();
            int base=check_base.pool,here=check_base.mem;
            v=quotient_primitive(p,q,dq,den,c,&work,proved);
            if(v || *proved) return v;
            cas_rewind(here,base);
            if(den.m==2 && (v=log_pair(p,q,dq,den.q,c,&work))) return v;
            cas_rewind(here,base);
            Field trial=*k;
            v=reconstruct(p,q,dq,den,c,&trial);
            if(v) return v;
            cas_rewind(here,base);
        }
        if(den.m<=2 && !work.bad && linear_pole(p,q,dq,c,&work,den.m==2)) {
            *proved=true; return 0;
        }
    }
    cas_rewind(mem,saved);
    return rotate_fraction(p,q,den.m,k,c,body,rate,proved);
}

static __attribute__((noinline)) E several(E f,E x,E lo,E hi,bool *proved,E *lower,AngleField *extra) {
    if(!upper(f)) return 0;
    Chart *d=scratch_try(sizeof *d);
    if(!d) return 0;
    d->term[0].a=one(); d->m=1;
    Denominator frac={0};
    Chart *q=NULL;
    if(!distribute(d,0,f,false)) {
        q=split_fraction(f,d,&frac);
        if(!q) return 0;
    }
    if(!d->exponential || d->n<(q?1:2)) return 0;
    Tower *c=extra?&extra->c:scratch_try(sizeof *c);
    if(!c) return 0;
    if(!extra) { c->x=x; c->n=1; }
    Drift logs={.x=x};
    E body[AXES],rate[AXES],pi=cas_pi();
    int turn[AXES]={0};
    bool shifted=false;
    for(int i=0;i<d->n;i++) {
        Pole *p=d->pole+i;
        if(depends(p->arg,pi)) {
            extern E risch_quarter_turn(E,E);
            E t=risch_quarter_turn(p->arg,pi);
            if(p->kind>=SINH || !t || cas_exact_den(t)!=1) return 0;
            turn[i]=4+num(t)%4;
            p->arg=subst(p->arg,pi,z());
            shifted=true;
        }
        logs.rate=z();
        body[i]=extra?d->pole[i].arg:drift(&logs,d->pole[i].arg,one());
        rate[i]=logs.rate;
        if(!body[i] || (!extra && !inspect(c,NULL,body[i],false))) return 0;
    }
    if(!extra) for(int j=0;j<d->m;j++) if(!inspect(c,NULL,d->term[j].a,false)) return 0;
    if(!extra && q) for(int j=0;j<q->m;j++) if(!inspect(c,NULL,q->term[j].a,false)) return 0;
    Field k=extra?extra->k:(Field){.x=x};
    if(!extra && c->depth) {
        if(!rad_build(c) || !rad_integral(c)) return 0;
        k.algebraic=true; k.radical=c;
    }
    if(!extra && !rad_open(c,logs.args,logs.n,lo,hi)) return 0;
    for(int j=0;j<d->m;j++) if(!inspect(c,&k,d->term[j].a,false)) return 0;
    if(q) for(int j=0;j<q->m;j++) if(!inspect(c,&k,q->term[j].a,false)) return 0;
    d->h=scratch_try(d->n*sizeof *d->h);
    if(!d->h) return 0;
    int mem=scratch_mark();
    Series *p=scratch_try(sizeof *p);
    if(!p) return 0;
    for(int i=0;i<d->n;i++) {
        p->n=0;
        if(!inspect(c,&k,body[i],false) || !expand(&k,p,body[i]) ||
           !derive(&k,d->h+i,p,false) ||
           !put(&k,d->h+i,z(),field_value(&k,rate[i])) || !d->h[i].n) return 0;
    }
    scratch_release(mem);
    if(lower && !shifted) *lower=fold_logs(d,f);
    if(!q && !shifted && d->m==1 && lower_hyperbolic(d,body,extra)) {
        if(!compact(d,&k)) return 0;
        if(!d->m) return z();
        *proved=true;
        return 0;
    }
    int saved=mark();
    bool full=!shifted && independent(d,c,&k),obstructed=false;
    if(k.bad) return 0;
    rewind_pool(saved);
    scratch_release(mem);
    if(q) return full?rational_chart(d,q,frac,c,&k,body,rate,proved):0;
    if(!full) {
        Field work=k;
        E result=identity(d,&work,turn);
        if(result) return result;
        rewind_pool(saved);
        scratch_release(mem);
        work=k;
        if(shifted_pole(d,c,&work)) { *proved=true; return 0; }
        rewind_pool(saved);
        scratch_release(mem);
        work=k;
        result=translated_integral(d,&work,turn);
        if(result || shifted) return result;
        rewind_pool(saved);
        scratch_release(mem);
    }
    /* Formal differentiation remains valid under specialization
       even if the upper variables satisfy a relation. A negative
       conclusion, in contrast, needs the independence certificate. */
    E v=reduce_chart(d,c,&k,body,rate,&obstructed);
    *proved=full && obstructed;
    return v;
}

static E basic(E f,E x,E lo,E hi,bool *proved) {
    int mem=scratch_mark(),saved=mark();
    E y=single(f,x,lo,hi,proved,NULL);
    if(y || *proved) return y;
    scratch_release(mem);
    rewind_pool(saved);
    E lower=0;
    y=several(f,x,lo,hi,proved,&lower,NULL);
    if(y || *proved || !lower) return y;
    scratch_release(mem);
    lower=retain_expr(saved,lower);
    saved=mark();
    y=single(lower,x,lo,hi,proved,NULL);
    if(y || *proved) return y;
    scratch_release(mem);
    rewind_pool(saved);
    return several(lower,x,lo,hi,proved,NULL,NULL);
}

/* Rational coefficients in a primitive tower do not invalidate the
   Laurent degree argument: adjoining a primitive cannot produce an
   exponential of a nonconstant algebraic function. In a logarithmic
   derivative with no primitive variables, compare leading coefficients
   of the numerator and denominator and descend to the algebraic field.
   The full phase, including each primitive, now belongs to the lower
   field. Fit the affine slope against that whole phase, including for
   even powers. Keep the inexpensive algebraic path first. */
static E original_chart(E f,E x,E lo,E hi,bool *proved) {
    int mem=scratch_mark(),saved=mark();
    E y=basic(f,x,lo,hi,proved);
    if(y || *proved || !upper(f)) return y;
    scratch_release(mem); rewind_pool(saved);
    AngleField *extra=angle_field(f,x,lo,hi);
    return extra?angle_extended(f,x,lo,hi,proved,extra):0;
}
E angle_extended(E f,E x,E lo,E hi,bool *proved,AngleField *extra) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E y=single(f,x,lo,hi,proved,extra);
    if(y || *proved) return y;
    cas_rewind(mem,saved);
    for(Field *p=extra->k.lower;p;p=p->algebraic?NULL:p->lower) p->bad=false;
    return several(f,x,lo,hi,proved,NULL,extra);
}

/* On the original real chart an integral arctangent displacement
       W=sum n_j atan(r_j)
   gives D+i N = product (1+sign(n_j) i r_j)^|n_j|. Its norm is a
   product of strictly positive factors. Thus the projective pair
       (D t+N, D-N t), t=tan(U)
   represents tan(U+W) even where W is an odd quarter turn. There
   is no need to choose a branch for W or to divide by D. Preserve
   every original scalar leaf until the field and domain checks. */
typedef struct { E d,n; int count,turn; } Rotation;
static E displacement(E f,E scale,Rotation *r) {
    tick();
    if(op(scale)!=NUM) return f;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==ATAN && den(scale)==1 && !upper(a)) {
        int n=num(scale);
        if(!n || n>6 || n< -6) return f;
        if(n<0) { n=-n; a=node(NEG,a,0); }
        if(r->count+n>6) return f;
        for(int i=0;i<n;i++) {
            if(!r->count++) { r->d=one(); r->n=a; }
            else {
                E d=node(SUB,r->d,node(MUL,r->n,a));
                r->n=node(ADD,r->n,node(MUL,r->d,a));
                r->d=d;
            }
        }
        return z();
    }
    if(k==PI && (den(scale)==1 || den(scale)==2)) {
        if(den(scale)==2) r->turn^=1;
        return z();
    }
    E l=a,h=b;
    if(k==ADD || k==SUB || k==NEG) {
        l=displacement(a,k==NEG?neg(scale):scale,r);
        if(b) h=displacement(b,k==SUB?neg(scale):scale,r);
    } else if((k==MUL || k==DIV) && op(b)==NUM && !zero(b))
        l=displacement(a,binary(k,scale,b),r);
    else if(k==MUL && op(a)==NUM && !zero(a))
        h=displacement(b,mul(a,scale),r);
    if(l==a && h==b) return f;
    if(k==ADD || k==SUB) {
        if(zero(h)) return l;
        if(zero(l)) return k==ADD?h:node(NEG,h,0);
    } else if(zero(l) || (k==MUL && zero(h))) return z();
    return node(k,l,h);
}
/* A divisor P/Q may be inverted only when the discarded denominator
   Q is a product of *new* rotation factors. Each is nonzero because
   the underlying tangent is transcendental in the certified chart,
   and D,N cannot vanish simultaneously. Do not lift through a nested
   input divisor, whose denominator may have been identically zero. */
static bool has_divisor(E f) {
    tick();
    int k=op(f);
    if(k<ADD || k>NEG) return false;
    E a=left(f),b=right(f);
    if(k==DIV && upper(b)) return true;
    if(k==POW && upper(a) && (cas_exact_den(b)!=1 || num(b)<=0)) return true;
    return has_divisor(a) || (b && has_divisor(b));
}
static E remove_atans(E f) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==TAN) {
        Rotation r={0};
        E u=displacement(a,one(),&r);
        if(!r.count || zero(u)) return f;
        E t=op(u)==NEG?node(NEG,node(TAN,left(u),0),0):node(TAN,u,0);
        E p=node(ADD,isint(r.d,1)?t:node(MUL,r.d,t),r.n);
        E q=node(SUB,r.d,node(MUL,r.n,t));
        return r.turn?node(DIV,node(NEG,q,0),p):node(DIV,p,q);
    }
    if(k<ADD || k>NEG) return f;
    if(k==POW) {
        if(op(a)!=TAN || cas_exact_den(b)!=1 || num(b)<1) return f;
        E u=remove_atans(a);
        return u==a?f:node(DIV,node(POW,left(u),b),node(POW,right(u),b));
    }
    E l=remove_atans(a),h=b?remove_atans(b):0;
    if(k==DIV && h!=b && !has_divisor(b)) {
        Denominator d={0};
        E p=lift(h,&d);
        if(p && d.q && upper(p) && d.m<=INT32_MAX) {
            E q=d.m==1?d.q:node(POW,d.q,integer(d.m));
            return node(DIV,isint(l,1)?q:node(MUL,l,q),p);
        }
    }
    if(k==DIV && l!=a && h==b && upper(b)) {
        Denominator d={0};
        E p=lift(l,&d);
        if(p && d.q==b && d.m<INT32_MAX)
            return node(DIV,p,node(POW,b,integer((int)d.m+1)));
    }
    return l==a && h==b?f:node(k,l,h);
}

/* A transformed quotient is only submitted to the multivariate
   chart after the original paths failed. Its denominator has to
   be nonzero in independent coordinates. The identity itself says
   nothing about the existence of an elementary primitive. */
static E rotated_chart(E f,E x,E lo,E hi,bool *proved) {
    E g=remove_atans(f);
    if(g==f) return 0;
    int mem=scratch_mark(),saved=mark();
    E y=several(g,x,lo,hi,proved,NULL,NULL);
    if(y || *proved) return y;
    scratch_release(mem); rewind_pool(saved);
    AngleField *extra=angle_field(g,x,lo,hi);
    return extra?several(g,x,lo,hi,proved,NULL,extra):0;
}

E risch_base_tangent(E f,E x,E lo,E hi,bool *proved) {
    int mem=scratch_mark(),saved=mark();
    E y=original_chart(f,x,lo,hi,proved);
    if(y || *proved || !upper(f)) return y;
    scratch_release(mem); rewind_pool(saved);
    return rotated_chart(f,x,lo,hi,proved);
}

E risch_exp_tangent(E f,E x,E lo,E hi,bool *proved) {
    extern E risch_exp_change(E,E,E,E,bool *);
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E y=risch_base_tangent(f,x,lo,hi,proved);
    if(y || *proved || !upper(f)) return y;
    cas_rewind(mem,saved);
    y=risch_exp_change(f,x,lo,hi,proved);
    if(y || *proved) return y;
    cas_rewind(mem,saved);
    return angle_iterated(f,x,lo,hi,proved);
}
