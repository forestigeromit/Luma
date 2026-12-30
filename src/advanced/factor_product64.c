/* Balanced products of monic shifted powers. Each factor contributes
      [prod(1+c/(k+h)^n) / Gamma(a+h)^n]^m
   after removing its common endpoint asymptotic. Discard that endpoint
   only when degree, leading coefficient and first-order drift balance.
   Keep numerator and denominator separate until poles are checked. */
#include "product64.h"
#include "qfield.h"
#ifdef CAS_GIII
extern int rational_factor(const E *,int,E *);
enum { FACTORS=16, MAX_POWER=128, SHIFT=24 };
typedef struct { E h,c; int n,m; } Term;
typedef struct {
    E x,lead,drift;
    int degree,len;
    unsigned required;
    Term t[FACTORS];
} Product;
static E one(void) { return integer(1); }
static E zero(void) { return integer(0); }

static bool scale(Product *p,E a,int m) {
    if(isint(a,1)) return true;
    if(op(a)!=NUM) return false;
    if(!num(a) && m<0) return fail("Divide by zero");
    E v=power(a,integer(m<0?-m:m));
    if(op(v)!=NUM) return false;
    p->lead=m<0?divide(p->lead,v):mul(p->lead,v);
    return op(p->lead)==NUM;
}

static bool append(Product *p,E h,E c,int n,int m) {
    if(p->len>=FACTORS || n>MAX_POWER || op(h)!=NUM || op(c)==REAL ||
       contains_kind(c,INF) || contains_kind(c,IMAG)) return false;
    int degree=n*m;
    p->degree+=degree;
    p->drift=cas_add_mul(p->drift,h,integer(degree));
    if(op(p->drift)!=NUM) return false;
    if(isint(c,0)) { m=degree;n=1; }
    if(m<0) p->required|=1u<<p->len;
    p->t[p->len++]=(Term){h,c,n,m};
    return true;
}

/* Expand only individual small rational leaves. A monic quadratic
   k^2+b*k+d is (k+b/2)^2+d-b^2/4, even for non-real roots. */
static bool polynomial(Product *p,QPoly *v,int m) {
    if(!scale(p,v->c[v->d],m)) return false;
    while(v->d) {
        QPoly f;
        f.d=rational_factor(v->c,v->d,f.c);
        if(!f.d || !qp_div(v,v,&f)) return false;
        E a=f.c[f.d],h=divide(f.c[f.d-1],a),c=zero();
        if(f.d==2) {
            h=divide(h,integer(2));
            c=sub(divide(f.c[0],a),mul(h,h));
            if(op(c)!=NUM) return false;
        }
        if(!append(p,h,c,f.d,m)) return false;
    }
    return true;
}
/* Symbolic constant terms do not affect the balance tests. Keep them
   separate while the other quadratic coefficients are still rational. */
static __attribute__((noinline)) bool shifted(Product *p,E f,E u,int m,bool ratio) {
    QPoly a,b;
    if(!cas_product_simple(f,p->x) || !rational_parts(f,p->x,a.c,&a.d,b.c,&b.d)
       || b.d || a.d!=2) return false;
    E h=divide(divide(a.c[1],a.c[2]),integer(2));
    E c=sub(divide(a.c[0],a.c[2]),mul(h,h)),lead=divide(a.c[2],b.c[0]);
    if(op(c)!=NUM || op(h)!=NUM || op(lead)!=NUM) return false;
    if(ratio) {
        p->required|=1u<<p->len;
        if(!append(p,h,c,2,-m)) return false;
    } else if(!scale(p,lead,m)) return false;
    return append(p,h,add(c,divide(u,lead)),2,m);
}
static __attribute__((noinline)) bool expanded(Product *p,E f,int m) {
    QPoly a,b;
    if(!cas_product_simple(f,p->x) ||
       !rational_parts(f,p->x,a.c,&a.d,b.c,&b.d) || (m<0 && b.d)) return false;
    return polynomial(p,&b,-m) && polynomial(p,&a,m);
}
static bool collect(Product *p,E f,int m) {
    tick();
    E a=left(f),b=right(f);
    switch(op(f)) {
    case NUM: return scale(p,f,m);
    case VAR: return f==p->x && append(p,zero(),zero(),1,m);
    case MUL: return collect(p,a,m) && collect(p,b,m);
    case DIV: return m>0 && collect(p,b,-m) && collect(p,a,m);
    case NEG: return scale(p,integer(-1),m) && collect(p,a,m);
    case POW:
        if(cas_exact_den(b)!=1 || !num(b) || (m<0 && num(b)<0)) return false;
        if((int64_t)m*num(b)>MAX_POWER || (int64_t)m*num(b)<-MAX_POWER) return false;
        return collect(p,a,m*num(b));
    default: break;
    }
    Bin t;
    if(cas_euler_binomial(f,p->x,&t))
        return scale(p,t.A,m) && append(p,t.h,divide(t.p,t.A),t.n,m);
    if(op(f)==ADD || op(f)==SUB) {
        if(op(f)==ADD && isint(b,1)) { b=a;a=one(); }
        if(isint(a,1) && op(b)==POW && cas_exact_den(right(b))==1) {
            E r=left(b),k=right(b);
            if(num(k)>=2 && op(r)==DIV)
                b=node(DIV,power(left(r),k),node(POW,right(r),k));
            else if(num(k)<=-2)
                b=node(DIV,one(),node(POW,r,neg(k)));
        }
        if(isint(a,1) && op(b)==DIV && !depends(left(b),p->x)) {
            E u=op(f)==SUB?neg(left(b)):left(b);
            if(cas_euler_binomial(right(b),p->x,&t)) {
                /* D in 1+u/D must be nonzero even when this whole
                   factor appears in another denominator. */
                p->required|=1u<<p->len;
                return append(p,t.h,divide(t.p,t.A),t.n,-m)
                    && append(p,t.h,divide(add(t.p,u),t.A),t.n,m);
            }
            if(contains_kind(u,VAR)) return shifted(p,right(b),u,m,true);
        }
        if(!depends(b,p->x) && contains_kind(b,VAR))
            return shifted(p,a,op(f)==SUB?neg(b):b,m,false);
        if(op(f)==ADD && !depends(a,p->x) && contains_kind(a,VAR))
            return shifted(p,b,a,m,false);
    }
    return expanded(p,f,m);
}

/* Move the lower endpoint to the first positive member of its lattice.
   A zero among skipped positive factors cannot be divided out, so keep
   the later start in that case. */
static E regular(E a,Term t,E x,E *prefix) {
    E b=add(a,t.h),top=one(),bot=one();
    if(op(b)!=NUM) return 0;
    if(isint(t.c,0) && den(b)==1 && num(b)<=0) return zero();
    if(scalar(b)<-SHIFT || scalar(b)>CAS_OUTPUT/2) return 0;
    while(num(b)<=0) {
        E v=add(power(t.n%2?b:neg(b),integer(t.n)),t.c);
        if(op(v)==REAL) return 0;
        if(isint(v,0)) return zero();
        E w=mul(top,v);
        top=op(w)==REAL?node(MUL,top,v):w;
        b=add(b,one());
    }
    while(num(b)>den(b) && scalar(b)<=SHIFT) {
        E r=sub(b,one()),v=add(power(r,integer(t.n)),t.c);
        if(isint(v,0) || op(v)!=NUM) break;
        E d=mul(bot,v);
        if(op(d)!=NUM && op(d)!=WIDE) break;
        bot=d;b=r;
    }
    *prefix=divide(top,bot);
    if(op(*prefix)==REAL) *prefix=node(DIV,top,bot);
    if(t.n==2 && b==rat(1,2) && op(t.c)==NUM) {
        /* The odd half-lattice gives Euler's cosine product. */
        E pi=cas_pi(),r=unary(SQRT,unary(ABS,t.c));
        E y=unary(num(t.c)<0?COS:COSH,mul(pi,r));
        return divide(y,pi);
    }
    E y=cas_euler_factor(b,t.c,x,t.n);
    if(isint(y,0)) return zero();
    E g=unary(GAMMA_FN,b);
    E d=power(g,integer(t.n));
    if(op(y)==DIV && left(y)==d) return divide(one(),right(y));
    return divide(y,d);
}

/* Integer powers of rational endpoint corrections may exceed the
   immediate rational representation. Do not introduce floating zeros. */
static E accumulate(E u,E v,int n) {
    E k=integer(n),w=power(v,k);
    if(op(w)==REAL) w=node(POW,v,k);
    E y=mul(u,w);
    return op(y)==REAL?node(MUL,u,w):y;
}

E cas_factor_product(E f,E x,E a) {
    Product p={.x=x,.lead=one(),.drift=zero()};
    if(!collect(&p,f,1)) return 0;
    E top=one(),bot=one(),possible=one();
    bool parameter=false;
    for(int side=0;side<2;side++) for(int i=0;i<p.len;i++) {
        Term t=p.t[i];
        if((!(p.required&(1u<<i)))!=side) continue;
        E prefix=one(),v=regular(a,t,x,&prefix);
        if(!v) return 0;
        if(isint(v,0)) return side?zero():fail("Divide by zero");
        p.t[i].h=v;
        if(contains_kind(t.c,VAR)) {
            parameter=true;
            if(side) possible=mul(possible,mul(prefix,v));
        }
        if(t.m>0) top=accumulate(top,prefix,t.m);
        else bot=accumulate(bot,prefix,-t.m);
    }
    E lead=unary(ABS,p.lead);
    if(!num(p.lead) || p.degree<0 || (!p.degree && (num(lead)<den(lead) ||
       (isint(lead,1) && num(p.drift)<0)))) return zero();
    if(p.degree || !isint(p.lead,1) || !isint(p.drift,0)) {
        /* A specialization can still produce a zero factor or a pole.
           The parameter guard replays the original product first. */
        if(!parameter) return fail("Divergent product");
        E bad=node(DIVERGES,0,0);
        return isint(possible,1)?bad:piece(node(EQ,possible,zero()),zero(),bad);
    }
    /* Endpoints differing by an integer may leave identical infinite
       tails. Cancel them after validating each denominator individually. */
    for(int i=0;i<p.len;i++) {
        E y=p.t[i].h;
        int m=p.t[i].m;
        if(!m || isint(y,1)) continue;
        for(int j=i+1;j<p.len;j++) if(p.t[j].h==y) {
            m+=p.t[j].m;p.t[j].m=0;
        }
        if(m>0) top=mul(top,cas_pow_int(y,m));
        if(m<0) bot=mul(bot,cas_pow_int(y,-m));
    }
    E result=divide(top,bot);
    return op(result)==REAL?node(DIV,top,bot):result;
}
#endif
