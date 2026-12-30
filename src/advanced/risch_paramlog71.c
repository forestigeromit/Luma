/* A logarithmic Risch differential equation with a free exponent.
   Only unassigned letters in a nonconstant rational polynomial qualify
   as parameters. Never promote a composite constant to a generator. */
#include "qfield.h"

#define Z integer(0)
#define O integer(1)
enum { WIDTH=10 };
typedef struct {
    E x,u,m,a,rate,log,shift,t,rest,vars[QF_DIM];
    int n,den,budget;
    bool generic;
} Field;

static bool polynomial(Field *s,E e,bool rational)
{
    tick();
    if(--s->budget<0) return false;
    int k=op(e);
    E a=left(e),b=right(e);
    if(k==NUM) return true;
    if(k==VAR) {
        if(e==s->x && !rational) return false;
        for(int j=0;j<s->n;j++) if(e==s->vars[j]) return true;
        if(s->n==QF_DIM || letter(e)<'a' || letter(e)>'z') return false;
        s->vars[s->n++]=e;
        return true;
    }
    if(k==POW) return cas_exact_den(b)==1 && num(b)>=-WIDTH && num(b)<=WIDTH &&
                       (rational || num(b)>=0) && polynomial(s,a,rational);
    if(k==NEG) return polynomial(s,a,rational);
    if(k==DIV && !rational && !cas_exact_num(b)) return false;
    return k>=ADD && k<=DIV && polynomial(s,a,rational) && polynomial(s,b,rational);
}
static int identity(Field *s,E e)
{
    if(op(e)==NUM) return isint(e,0)?1:2;
    return scratch_available()>=5200?qf_multivariate(e,s->vars,s->n):0;
}
static E quotient(Field *s,E a,E b)
{
    if(isint(a,0) || isint(b,1)) return a;
    if(a==b) return O;
    return qf_param_div626(a,b,s->vars,s->n);
}
static bool log_node(Field *s,E f)
{
    if(--s->budget<0) return false;
    int k=op(f);
    if(k==LOG) {
        if(!depends(f,s->x) || (s->log && s->log!=f)) return false;
        s->log=f;
        return true;
    }
    if(k<ADD) return k==NUM || k==VAR;
    return k<=NEG && log_node(s,left(f)) && (!right(f) || log_node(s,right(f)));
}

/* Peel a single u^a and the pole of the translated coordinate
   t=log(P)+c. Retain the other factors in their original field. */
static bool peel(Field *s,E f,bool inv)
{
    if(--s->budget<0) return false;
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==NEG) { s->rest=neg(s->rest);return peel(s,a,inv); }
    if(k==MUL || k==DIV) return peel(s,a,inv) && peel(s,b,inv^(k==DIV));
    if(k==POW && depends(a,s->x) && !depends(b,s->x) && contains_kind(b,VAR)) {
        if(s->a || !polynomial(s,b,false) || polynomial_order(a,s->x)!=1) return false;
        s->m=diff(a,s->x);
        if(!cas_exact_num(s->m) || op(subst(a,s->x,Z))!=NUM) return false;
        s->u=a;s->a=inv?neg(b):b;
        return true;
    }
    if(depends(f,s->log)) {
        int n=1;
        if(k==POW && cas_exact_den(b)==1) { n=num(b); f=a; }
        if(n< -WIDTH || n>WIDTH) return false;
        if((inv?-n:n)<0) {
            E c=Z;
            if(f!=s->log) {
                if((op(f)!=ADD && op(f)!=SUB) || left(f)!=s->log ||
                   !polynomial(s,right(f),false)) goto keep;
                c=op(f)==ADD?right(f):neg(right(f));
            }
            if(s->den && s->shift!=c) goto keep;
            s->shift=c;
            s->den+=inv?n:-n;
            return s->den<=WIDTH;
        }
keep:
        if(k==POW) f=node(POW,a,b);
    }
    s->rest=binary(inv?DIV:MUL,s->rest,f);
    return true;
}

/* On a common open real interval let D=(u/u') d/dx, K=D log P.
   With H=u^(a+1) the equation for H*Y/u' is
            (D + a+1) Y = sum g_j t^j.
   H is an exponential monomial over C(x,t) for a free nonconstant
   exponent. A rational solution is necessary by Liouville reduction.
   t is primitive, since P'/P has a nonzero logarithmic residue. Its
   only possible finite pole in the Laurent case is t=0, of order
   at most den-1. The general rational case uses a polynomial gcd. */
typedef struct { QFrac p,u,k; QPoly sign; } Work;
static E coordinate(Field *s,Work *w)
{
    E arg=left(s->log);
    bool absolute=op(arg)==ABS;
    if(!qf_read(absolute?left(arg):arg,s->x,&w->p) || qp_zero(&w->p.p) ||
       !qf_read(s->u,s->x,&w->u) || w->u.p.d!=1 || w->u.q.d ||
       !qp_mul(&w->sign,&w->p.p,&w->p.q)) return 0;
    const QPoly *signs[]={&w->sign,&w->u.p};
    if(!absolute && qp_common_interval(signs,2)!=1) return 0;
    if(!qf_deriv(&w->k,&w->p) || !qf_op(&w->k,DIV,&w->k,&w->p) ||
       !qf_op(&w->k,MUL,&w->k,&w->u) || qp_zero(&w->k.p)) return 0;
    E k=divide(qf_expr(&w->k,s->x),s->m);
    return contains_kind(k,REAL) || contains_kind(k,WIDE)?0:k;
}

static E term(E c,E t,int n)
{
    if(isint(c,0)) return Z;
    return n<0?divide(c,cas_pow_int(t,-n)):mul(c,cas_pow_int(t,n));
}
/* For a general denominator Q(t), let S=gcd(Q,Q'), L=Q/S.
   The pole bound gives Y=C/S with polynomial C. Clear Q, then
       K L C' + (rate L - K B) C = P,  B=Q'/S-L'.
   A polynomial quotient at every leading pivot is valid even when
   rate specializes to zero. A failed division alone proves nothing. */
static E rational_log(Field *s,E k,E z,E r,bool strict)
{
    if(op(k)!=NUM || depends(r,s->x)) return 0;
    Work *w=scratch_try(sizeof *w);
    if(!w) return 0;
    if(s->den) r=divide(r,cas_pow_int(z,s->den));
    if(strict && qf_read(r,z,&w->p) && w->p.q.d) {
        /* At a pole of order m, the residue after multiplication
           by exp(rate*t/K) is a nonzero exponential times a degree
           m-1 polynomial in rate, with nonzero leading coefficient.
           The pole and coefficients are algebraic, rate is free. */
        s->generic=true;
        return 0;
    }
    if(op(r)!=DIV || !qf_read(right(r),z,&w->p) || w->p.q.d) return 0;
    QPoly *q=&w->p.p,*dq=&w->u.p,*h=&w->u.q,*l=&w->k.p,*b=&w->k.q;
    if(!q->d || q->d>WIDTH || !qp_deriv(dq,q) || !qp_gcd(h,q,dq) ||
       !qp_div(l,q,h) || !qp_div(b,dq,h) || !qp_deriv(dq,l) ||
       !qp_addmul(b,dq,0,integer(-1)) || l->d<1) return 0;
    int d=polynomial_order(left(r),z);
    if(d<0 || d>WIDTH) return 0;
    E *g=cas_dense_poly(left(r),z,&d);
    for(int i=0;i<=d;i++) if(!polynomial(s,g[i],false)) return 0;
    E a=s->rate,y=Z,lead=mul(a,l->c[l->d]);
    for(int i=d-l->d;i>=0;i--) {
        E c=quotient(s,g[i+l->d],lead);
        if(!c) return 0;
        y=add(y,term(c,add(s->log,s->shift),i));
        E v=cas_scale(i,k);
        for(int j=0;j<l->d;j++) {
            E p=sub(mul(a,l->c[j]),mul(k,qp_at(b,j)));
            g[i+j]=sub(g[i+j],mul(c,cas_add_mul(p,v,l->c[j+1])));
        }
        if(i) g[i-1]=sub(g[i-1],mul(c,mul(v,l->c[0])));
    }
    for(int i=0;i<l->d && i<=d;i++) {
        int test=identity(s,g[i]);
        if(test==2) s->generic=true;
        if(test!=1) return 0;
    }
    return divide(mul(power(s->u,a),y),mul(s->m,qp_expr(h,add(s->log,s->shift))));
}

static E zero_rate(E *g,int d,int n,E t,E k)
{
    E y=Z;
    for(int i=0;i<=d;i++) {
        int j=i-n+1;
        E v=j?term(divide(g[i],integer(j)),t,j):mul(g[i],cas_log_abs(t));
        y=add(y,v);
    }
    return divide(y,k);
}

static E solve(Field *s,E k,bool strict)
{
    E x=s->x,t=add(s->log,s->shift),z=var('~');
    if(depends(s->rest,z)) return 0;
    E r=subst(s->rest,s->log,sub(z,s->shift));
    int d=polynomial_order(r,z);
    if(d<0) return isint(s->rate,0)?0:rational_log(s,k,z,r,strict);
    if(d>WIDTH) return 0;
    E *g=cas_dense_poly(r,z,&d);
    int n=s->den;
    bool flat=true;
    for(int i=0;i<=d;i++) {
        if(!polynomial(s,g[i],true)) return 0;
        if(depends(g[i],x)) flat=false;
    }
    E a=s->rate,uo=divide(s->u,s->m),y=Z,p=Z;
    if(isint(a,0)) return flat && op(k)==NUM?divide(zero_rate(g,d,n,t,k),s->m):0;
    /* Raise the lowest power. Every pivot (j+1)*K is nonzero.
       An uncancelled simple logarithmic pole precludes a primitive. */
    for(int j=-n;j<=-1;j++) {
        E v=j+n<=d?g[j+n]:Z;
        if(!isint(p,0)) {
            E du=depends(p,x)?mul(uo,diff(p,x)):Z;
            v=sub(v,cas_add_mul(du,a,p));
        }
        if(j==-1) { p=v;break; }
        E h=cas_scale(j+1,k),c=quotient(s,v,h);
        p=c?c:divide(v,h);
        if(contains_kind(p,REAL) || contains_kind(p,WIDE)) return 0;
        y=add(y,term(p,t,j+1));
    }
    int status=identity(s,p);
    if(!status) return 0;
    if(status==2 && (strict || !flat || op(k)!=NUM)) {
        s->generic=true;
        return 0;
    }
    E residue=status==2?p:Z;
    /* For polynomial logarithms with constant coefficients the top
       coefficient of Y must be g_d/(a+1). If K is nonconstant, the
       next equation has a simple pole away from u=0. No rational
       function differentiates to that pole under D+a+1. */
    if(flat && op(k)!=NUM && d>n && identity(s,g[d])==2) {
        s->generic=true;
        return 0;
    }
    p=Z;
    bool pivot=false;
    for(int j=d-n;j>=0;j--) {
        E v=sub(g[j+n],mul(cas_scale(j+1,k),p));
        p=quotient(s,v,a);
        if(!p) {
            if(!flat || op(k)!=NUM) return 0;
            pivot=true;
            p=divide(v,a);
        }
        if(depends(p,x)) return 0;
        y=add(y,term(p,t,j));
    }
    E h=power(s->u,a);
    y=mul(h,y);
    if(!isint(residue,0)) {
        /* H exp(-rate*t/K) is locally constant even on a real
           negative branch. Only replace it on a positive linear
           chart, where P=b*u with positive rational b. */
        E arg=divide(mul(a,t),k);
        E c=mul(h,unary(EXP,neg(arg)));
        if(isint(k,1)) {
            E b=qf_proportion(left(s->log),s->u,x);
            if(cas_exact_num(b)>0)
                c=mul(power(b,neg(a)),unary(EXP,neg(mul(a,s->shift))));
        }
        y=cas_add_mul(y,divide(mul(residue,c),k),unary(EINT,arg));
        pivot=true;
    }
    if(pivot) y=piece(node(EQ,s->a,integer(-1)),zero_rate(g,d,n,t,k),y);
    return divide(y,s->m);
}

__attribute__((noinline)) E risch_paramlog71(E f,E x,bool strict,bool *generic)
{
    if((op(f)!=MUL && op(f)!=DIV && op(f)!=NEG) ||
       !contains_kind(f,LOG) || !contains_kind(f,POW)) return 0;
    CasCheckpoint cp=cas_checkpoint();
    Field s={.x=x,.rest=O,.shift=Z,.budget=450,.vars={x},.n=1};
    E y=0;
    if(log_node(&s,f) && s.log && peel(&s,f,false) && s.a && s.n>1) {
        s.rate=add(s.a,O);
        bool free=false;
        for(int i=1;i<s.n;i++)
            if(identity(&s,diff(s.a,s.vars[i]))==2) { free=true;break; }
        /* A compound exponent can cancel identically to -1. It
           requires the zero-rate integral, never a generic verdict. */
        if(!free && identity(&s,s.rate)==1) s.rate=Z;
        Work *w=(free || isint(s.rate,0))?scratch_try(sizeof *w):NULL;
        E k=w?coordinate(&s,w):0;
        scratch_release(cp.mem);
        if(k) y=solve(&s,k,strict);
        if(y && (contains_kind(y,REAL) || contains_kind(y,WIDE))) y=0;
        if(!y && strict && s.generic) *generic=true;
    }
    scratch_release(cp.mem);
    return retain_expr(cp.pool,y);
}
