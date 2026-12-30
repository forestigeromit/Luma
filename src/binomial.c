/* Chebyshev's theorem for binomial differentials over Q.
   Write f dx = c u^m (a + b u^n)^p du and r = (m+1)/n.
   At least one of p, r, r+p must be integral. A failed rational
   integration or an unmatched differential proves nothing. */
#include "integrate.h"

typedef struct {
    E u,v;           /* v = a + b u^n */
    E a,b,m,n,p,c;
    bool affine;
} Form;

static E zero(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool exact(E e) { return op(e)==NUM; }
static bool whole(E e) { return exact(e) && den(e)==1; }
static bool small(E e,int bound)
{
    return whole(e) && num(e)>=-bound && num(e)<=bound;
}

/* Collect potential binomials only along multiplicative paths. No
   subexpression of a sum can by itself establish an obstruction. */
static void candidates(E f,E *list,int *count,int depth)
{
    if(depth>12 || *count==8) return;
    int k=op(f);
    if(k==MUL || k==DIV || k==NEG) {
        candidates(left(f),list,count,depth+1);
        if(k!=NEG) candidates(right(f),list,count,depth+1);
        return;
    }
    if(k==SQRT || (k==POW && exact(right(f)))) f=left(f);
    if(op(f)!=ADD && op(f)!=SUB) return;
    for(int i=0;i<*count;i++) if(list[i]==f) return;
    list[(*count)++]=f;
}

static bool binomial(E v,Form *s)
{
    E a=left(v),t=right(v),b=one();
    if(exact(a)) {
        if(op(v)==SUB) b=neg(b);
    } else if(exact(t)) {
        E tmp=a; a=op(v)==SUB ? neg(t) : t; t=tmp;
    } else return false;
    bool reciprocal=false;
    for(;;) {
        E l=left(t),r=right(t);
        if(op(t)==NEG) { t=l; b=neg(b); }
        else if(op(t)==MUL && exact(l)) {
            if(reciprocal && isint(l,0)) return false;
            b=reciprocal ? divide(b,l) : mul(b,l);
            t=r;
        } else if(op(t)==DIV && exact(r)) {
            b=reciprocal ? mul(b,r) : divide(b,r);
            t=l;
        } else if(op(t)==DIV && exact(l) && !isint(l,0)) {
            b=reciprocal ? divide(b,l) : mul(b,l);
            t=r;
            reciprocal=!reciprocal;
        } else break;
    }
    E n=one();
    if(op(t)==SQRT) { n=rat(1,2); t=left(t); }
    else if(op(t)==POW && exact(right(t))) { n=right(t); t=left(t); }
    if(reciprocal) n=neg(n);
    if(!exact(b) || !num(a) || !num(b) || !num(n)) return false;
    *s=(Form){.u=t,.v=v,.a=a,.b=b,.m=zero(),.n=n,.p=zero(),.c=one()};
    return true;
}

/* Remove powers of u and v. Keep every remaining factor, including
   divisors, to verify the multiplier of du/dx exactly. */
static bool factors(E f,Form *s,bool inverse,int depth)
{
    if(depth>14) return false;
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    E base=f,e=one();
    if(f!=s->u && f!=s->v) {
        if(k==SQRT) { base=a; e=rat(1,2); }
        if(k==POW && exact(b)) { base=a; e=b; }
    }
    if(base==s->u || base==s->v) {
        E *which=base==s->u ? &s->m : &s->p;
        *which=inverse ? sub(*which,e) : add(*which,e);
        return exact(*which);
    }
    if(k==NEG) {
        s->c=neg(s->c);
        return factors(a,s,inverse,depth+1);
    }
    if(k==MUL || k==DIV)
        return factors(a,s,inverse,depth+1) &&
               factors(b,s,inverse!=(k==DIV),depth+1);
    if(isint(f,0)) return false;
    s->c=inverse ? divide(s->c,f) : mul(s->c,f);
    return op(s->c)!=REAL;
}

static E constant(E f,E x)
{
    if(exact(f)) return f;
    E p[9],q[9];
    int m,n;
    if(!rational_parts(f,x,p,&m,q,&n) || m!=n) return 0;
    E c=divide(p[m],q[n]);
    if(!exact(c)) return 0;
    for(int j=0;j<m;j++) if(p[j]!=mul(c,q[j])) return 0;
    return c;
}

static E scalar_factor(E *term)
{
    E c=one();
    if(op(*term)==NEG) { c=neg(c); *term=left(*term); }
    if(op(*term)==MUL && exact(left(*term))) {
        c=mul(c,left(*term));
        *term=right(*term);
    }
    return c;
}

static bool differential(Form *s,E x)
{
    E u=s->u,d=one();
    if(u==x) s->affine=true;
    else {
        int k=op(u);
        bool outer=k==EXP || k==LOG || k==SIN || k==COS;
        E arg=outer ? left(u) : u;
        E p[9],q[9];
        int m,n;
        if(!rational_parts(arg,x,p,&m,q,&n) || (!m && !n)) return false;
        if(!outer && !n && m==1) {
            s->affine=true;
            d=divide(p[1],q[0]);
        } else {
            /* A differential pullback also works for nonlinear u. Reserve
               the non-elementarity certificate for an affine u only. */
            if(k==EXP) {
                s->m=sub(s->m,one());
                if(!exact(s->m)) return false;
                d=diff(arg,x);
            } else d=diff(u,x);
        }
    }
    if(isint(d,0) || op(d)==REAL) return false;
    E a=s->c,b=d;
    E scale=scalar_factor(&a),derivative=scalar_factor(&b);
    if(a==b) s->c=divide(scale,derivative);
    else s->c=constant(divide(s->c,d),x);
    return exact(s->c) && num(s->c)!=0;
}

/* Positive integer powers can be expanded directly after any of the
   substitutions. This avoids constructing a high-degree intermediate. */
static E finite_sum(E u,E c,E m,E a,E b,E n,int p)
{
    E result=zero(),v=add(m,one());
    c=mul(c,cas_pow_int(a,p));
    for(int i=0;i<=p;i++) {
        if(!exact(c) || !exact(v)) return 0;
        E term;
        if(!num(v)) term=mul(c,cas_log_abs(u));
        else {
            E coeff=divide(c,v);
            if(!exact(coeff)) return 0;
            term=mul(coeff,power(u,v));
        }
        result=add(result,term);
        if(i<p) {
            c=mul(mul(c,rat(p-i,i+1)),divide(b,a));
            v=add(v,n);
        }
    }
    return result;
}

/* For 0<k<n the remaining rational form t^(k-1)/(a+b*t^n) is proper
   and square-free: its denominator has no common root with t^(n-1).
   Use a real logarithmic root sum above the dense rational degree cap. */
static E simple_pole(E t,int k,E a,E b,int n)
{
    if(n<=8) {
        E g=divide(cas_pow_int(t,k-1),cas_add_mul(a,b,cas_pow_int(t,n)));
        E result=risch_base(g,t);
        if(result) return result;
    }
    E p=cons(one(),0),q=cons(b,0);
    for(int j=1;j<k;j++) p=cons(zero(),p);
    for(int j=1;j<n;j++) q=cons(zero(),q);
    return root_log_sum(p,cons(a,q),t);
}

/* Let J(k,j) integrate t^(k-1) V^j, V=a+b*t^n.
   D(t^k V^h)=(k+n*h)t^(k-1)V^h - a*n*h*t^(k-1)V^(h-1).
   First put k between 0 and n, then reduce j to -1. The caller passes
   the exact simplified V to avoid subtracting nearly equal powers. */
E binomial_rational(E back,E V,E c,E i,E a,E b,E n,E j)
{
    if(!exact(c) || !small(i,120) || !small(n,ROOT_DEG) || !small(j,16)) return 0;
    if(num(j)>=0)
        return finite_sum(back,c,i,a,b,n,num(j));
    if(num(n)<0) {
        i=cas_add_mul(i,n,j);
        n=neg(n);
        E tmp=a; a=b; b=tmp;
        V=cas_add_mul(a,b,power(back,n));
    }
    int k=num(i)+1,d=num(n);
    if(k< -16*d || k>17*d) return 0;
    if(k>d && k%d==0) {
        E scale=divide(c,mul(n,power(b,integer(k/d))));
        return finite_sum(V,scale,j,neg(a),one(),one(),k/d-1);
    }
    E result=zero();
    while(k<0 || k>d) {
        bool high=k>d;
        int exponent=high ? k-d : k, other=exponent+d*(num(j)+1);
        E deno=high ? mul(b,integer(other)) : mul(a,integer(exponent));
        if(!exact(deno) || !num(deno)) return 0;
        E scale=divide(c,deno);
        if(!exact(scale)) return 0;
        E term=divide(cas_pow_int(back,exponent),power(V,integer(-num(j)-1)));
        result=cas_add_mul(result,scale,term);
        E carry=high ? mul(a,integer(exponent)) : mul(b,integer(other));
        c=neg(mul(scale,carry));
        if(!exact(c)) return 0;
        if(!num(c)) return result;
        k+=high ? -d : d;
    }
    for(int h=num(j)+1;h<0;h++) {
        E scale=divide(c,mul(a,integer(d*h)));
        if(!exact(scale)) return 0;
        E term=divide(cas_pow_int(back,k),cas_pow_int(V,-h));
        result=cas_sub_mul(result,scale,term);
        c=mul(scale,integer(k+d*h));
        if(!exact(c)) return 0;
        if(!num(c)) return result;
    }
    E primitive;
    if(k==d || k==0) {
        E u=k ? V : divide(power(back,n),V);
        primitive=divide(cas_log_abs(u),mul(k ? b : a,n));
    } else {
        E t=var('7');
        primitive=subst(simple_pole(t,k,a,b,d),t,back);
    }
    return cas_add_mul(result,c,primitive);
}

static E solve(const Form *s,bool *proved)
{
    E a=s->a,b=s->b,m=s->m,n=s->n,p=s->p,c=s->c;
    /* p integral: t=u^(1/d), where d clears both exponent denominators. */
    if(whole(p)) {
        if(whole(m) && whole(n)) return 0; /* leave Q(u) to the base field */
        if(num(p)>=0 && num(p)<=16) return finite_sum(s->u,c,m,a,b,n,num(p));
        if(den(m)>ROOT_DEG || den(n)>ROOT_DEG) return 0;
        int k=den(m);
        while(k<=ROOT_DEG && k%den(n)) k+=den(m);
        if(k>ROOT_DEG) return 0;
        E d=integer(k),i=sub(mul(d,add(m,one())),one());
        return binomial_rational(power(s->u,rat(1,k)),s->v,mul(c,d),i,a,b,mul(n,d),p);
    }

    E r=divide(add(m,one()),n),sum=add(p,r);
    if(!exact(r) || !exact(sum)) return 0;
    if(!whole(r) && !whole(sum)) {
        *proved=s->affine;
        return 0;
    }
    E d=integer(den(p)),k=integer(num(p));
    if(whole(r)) {
        /* t^d=v=a+b*u^n; the new binomial is (t^d-a)^(r-1). */
        if(!small(r,16)) return 0;
        E scale=divide(c,mul(n,power(b,r)));
        if(!exact(scale)) return 0;
        if(num(r)>0)
            return finite_sum(s->v,scale,p,neg(a),one(),one(),num(r)-1);
        E i=sub(add(k,d),one());
        return binomial_rational(power(s->v,rat(1,den(p))),mul(b,power(s->u,n)),mul(d,scale),i,
                        neg(a),one(),d,sub(r,one()));
    }

    /* For half-powers an equivalent conic reduction often gives a shorter
       primitive, and avoids an artificial pole at an endpoint v=0. */
    if(den(p)==2 && den(r)==2 && num(r)>0 && num(r)<=9) {
        int saved=mark();
        E t=var('7'),v=cas_add_mul(a,b,power(t,integer(2)));
        E g=mul(power(t,integer(num(r)-1)),power(v,p));
        E y=radical_int(g,t);
        if(y) return mul(divide(mul(c,d),n),subst(y,t,power(s->u,divide(n,d))));
        rewind_pool(saved);
    }

    /* r+p integral: t=u^(n/d)/v^(1/d), so u^n=a*t^d/(1-b*t^d).
       Keeping the numerator outside the root preserves its sign when
       u<0, in particular for odd integral n/d. */
    if(!small(sum,16)) return 0;
    E back=divide(power(s->u,divide(n,d)),power(s->v,rat(1,den(p))));
    E scale=divide(mul(mul(c,d),power(a,sum)),n);
    E i=sub(mul(d,r),one());
    return binomial_rational(back,divide(a,s->v),scale,i,one(),neg(b),d,neg(add(sum,one())));
}

static bool approximate(E f)
{
    tick();
    return op(f)==REAL || (op(f)>=ADD && (approximate(left(f)) || approximate(right(f))));
}

E binomial_int(E f,E x,bool *proved)
{
    *proved=false;
    E list[8];
    int count=0;
    candidates(f,list,&count,0);
    int saved=mark();
    for(int i=0;i<count;i++) {
        Form s;
        if(binomial(list[i],&s) && factors(f,&s,false,0) && num(s.p) &&
           /* For fractional powers require an open positive-u branch. */
           (whole(s.p) || num(s.a)>0 || num(s.b)>0) && differential(&s,x)) {
            E answer=solve(&s,proved);
            if(answer && !approximate(answer)) return answer;
        }
        rewind_pool(saved);
        if(*proved) return 0;
    }
    return 0;
}
