/* Dilations with a parameter. A successful weight check proves the
   identity f(x,a)=s^w f(s^p x,1) for s^q=a, a!=0. There is no
   inference from a single parameter sample. Allow only meromorphic
   operations so complex s also handles negative a and even q. */
#include "integrate.h"

extern E risch_plain(E,E,bool *);
extern int risch_conditional_modes(E,E,E);
typedef struct { int x,a; } Weight;
typedef struct { E x,a; int p,q; bool singular; } Dilation;
static bool impose(Dilation *d,int x,int a)
{
    /* s^(p*x+q*a)=1 for every nonzero s. */
    if(!x || !a) return !x && !a;
    if(d->q) return (int64_t)d->p*x==-(int64_t)d->q*a;
    int i=x,j=a;
    while(j) { int r=i%j; i=j; j=r; }
    if((i<0)!=(x<0)) i=-i;
    d->p=-a/i;
    d->q=x/i;
    return true;
}
static bool weight(Dilation *d,E f,Weight *w)
{
    tick();
    *w=(Weight){0,0};
    int k=op(f);
    if(k==NUM || k==PI || k==EULER) return true;
    if(f==d->x) { w->x=-1; return true; }
    if(k==VAR) {
        if(d->a && d->a!=f) return false;
        d->a=f;
        w->a=1;
        return true;
    }
    if(!((k>=ADD && k<=NEG) || (k>=SIN && k<=TAN) || (k>=SINH && k<=EXP)))
        return false;
    if(!weight(d,left(f),w)) return false;
    if(k==NEG) return true;
    if(k>=SIN) {
        if(!impose(d,w->x,w->a)) return false;
        *w=(Weight){0,0};
        return true;
    }
    E b=right(f);
    int n=1;
    Weight z={0,0};
    if(k==POW) {
        if(cas_exact_den(b)!=1) return false;
        n=num(b);
        if(n<0 && d->a && depends(left(f),d->a)) d->singular=true;
    } else {
        if(!weight(d,b,&z)) return false;
        if(k==ADD || k==SUB) return impose(d,w->x-z.x,w->a-z.a);
        if(k==DIV) {
            if(d->a && depends(b,d->a)) d->singular=true;
            z.x=-z.x; z.a=-z.a;
        }
    }
    int64_t u=(int64_t)n*w->x+z.x,v=(int64_t)n*w->a+z.a;
    if(u>32767 || u< -32767 || v>32767 || v< -32767) return false;
    w->x=(int)u; w->a=(int)v;
    return true;
}

/* Keep s^r times a real expression, absorbing every multiple of q
   into a. This also recovers t*sin(t^2)/s without extracting sqrt(a).
   For q>1 never continue logarithms or absolute values to complex s. */
static E translate(const Dilation *d,E y,int *r)
{
    tick();
    int k=op(y);
    *r=0;
    if(y==d->x) { *r=d->p; return y; }
    if(k==NUM || k==PI || k==EULER) return y;
    if(!((k>=ADD && k<=NEG) || (k>=SIN && k<=TAN) || (k>=SINH && k<=EXP)))
        return 0;
    E a=translate(d,left(y),r),b=right(y);
    if(!a) return 0;
    if(k==NEG) return neg(a);
    if(k>=SIN) {
        if(*r%d->q) return 0;
        E arg=mul(power(d->a,integer(*r/d->q)),a);
        *r=0;
        return unary(k,arg);
    }
    if(k==POW) {
        if(cas_exact_den(b)!=1 || num(b)<-ROOT_DEG || num(b)>ROOT_DEG ||
           (int64_t)*r*num(b)>100000 || (int64_t)*r*num(b)< -100000) return 0;
        *r*=num(b);
        return power(a,b);
    }
    int v;
    b=translate(d,b,&v);
    if(!b) return 0;
    if(k==ADD || k==SUB) {
        if((v-*r)%d->q) return 0;
        b=mul(power(d->a,integer((v-*r)/d->q)),b);
    } else *r+=k==MUL?v:-v;
    if(*r>100000 || *r< -100000) return 0;
    return binary(k,a,b);
}
static E recover(const Dilation *d,Weight w,E y)
{
    E x=d->x,a=d->a;
    int p=d->p,q=d->q;
    int64_t scale=(int64_t)(w.x-1)*p;
    if(d->singular) return 0;
    if(q==1) y=subst(y,x,mul(cas_pow_int(a,p),x));
    else {
        int r;
        y=translate(d,y,&r);
        if(!y) return 0;
        scale+=r;
    }
    if(scale%q || scale/q>100000 || scale/q< -100000) return 0;
    return mul(power(a,integer((int)(scale/q)+w.a)),y);
}
static E condition(E a,int kind)
{
    /* fail() consumes a static string after unwinding the calculation. */
    static char nz[]="Non-elem if a!=0",irr[]="Non-elem if a irr";
    char *s=kind==2?irr:nz;
    s[12]=letter(a);
    return fail(s);
}
static E parameter(E f,E x)
{
    if(op(f)==VAR && f!=x) return f;
    if(op(f)<ADD || op(f)>LOG) return 0;
    tick();
    E a=parameter(left(f),x);
    return a?a:parameter(right(f),x);
}

/* Other integrators may have already divided by the frequency. Recover
   its zero branch at the public boundary only. Inspect the original
   integrand before substitution, declining singular specializations. */
static E divisor(E f,E x,E original,E omit)
{
    tick();
    int k=op(f);
    if(k<ADD || k>LOG) return 0;
    E l=left(f),r=right(f);
    E q=k==DIV?r:(k==POW && cas_exact_num(r)<0?l:0);
    while(q) {
        int t=op(q);
        if(t==NEG || (t==POW && cas_exact_num(right(q))>0) ||
           ((t==MUL || t==DIV) && op(right(q))==NUM)) q=left(q);
        else if(t==MUL && op(left(q))==NUM) q=right(q);
        else break;
    }
    if(q && q!=omit && !depends(q,x) && parameter(q,x)) {
        if(depends(original,q)) return q;
        if(op(q)==MUL) {
            E a=parameter(q,x);
            if(a!=omit) return a;
            if(op(right(q))==VAR && right(q)!=omit) return right(q);
        }
    }
    E a=divisor(l,x,original,omit);
    return a || !r?a:divisor(r,x,original,omit);
}
static E at_zero(E f,E a,E x,bool *phase)
{
    tick();
    if(f==a) return integer(0);
    if(!depends(f,a)) return f;
    int k=op(f);
    if(!((k>=ADD && k<=NEG) || (k>=SIN && k<=TAN) || (k>=SINH && k<=LOG))) return 0;
    E u=at_zero(left(f),a,x,phase);
    if(!u) return 0;
    if(k==NEG) return neg(u);
    if(k>=SIN) {
        if((k==LOG && op(u)==NUM && num(u)<=0) || (k==TAN && isint(unary(COS,u),0)))
            return 0;
        if(depends(left(f),x)) *phase=true;
        return unary(k,u);
    }
    E v=at_zero(right(f),a,x,phase);
    if(!v || (k==DIV && isint(v,0)) ||
       (k==POW && (cas_exact_den(v)!=1 || (isint(u,0) && num(v)<=0)))) return 0;
    return binary(k,u,v);
}
static E specialize_zero(E f,E x,E a)
{
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    bool phase=false;
    E flat=at_zero(f,a,x,&phase);
    if(flat && isint(flat,0)) return retain_expr(saved,flat);
    if(!flat || !phase) { rewind_pool(saved); return 0; }
    int n=polynomial_order(flat,x);
    if(n<0 || n>ROOT_DEG) {
        bool negative=false;
        E v=risch_plain(flat,x,&negative);
        scratch_release(mem);
        return retain_expr(saved,v);
    }
    E *c=cas_dense_poly(flat,x,&n),v=integer(0);
    for(int j=0;j<=n;j++) if(!isint(c[j],0)) {
        E d=integer(j+1);
        v=add(v,mul(divide(c[j],d),power(x,d)));
    }
    scratch_release(mem);
    return retain_expr(saved,v);
}
E cas_guard_primitive(E f,E x,E y)
{
    if(contains_kind(y,ATAN) && !contains_kind(y,IMAG)) {
        y=cas_angle_primitive730(f,x,y,false);
    }
    if(op(y)==PIECE || !parameter(f,x)) return y;
    E a=divisor(y,x,f,0);
    if(!a) return y;
    E b=divisor(y,x,f,a);
    E v=specialize_zero(f,x,a);
    if(b) {
        E z=specialize_zero(f,x,b);
        E eq=node(EQ,b,integer(0));
        if(z) y=piece(eq,z,y);
        if(v && depends(v,b)) {
            bool phase=false;
            E flat=at_zero(f,a,x,&phase);
            E both=flat?specialize_zero(flat,x,b):0;
            if(both) v=piece(eq,both,v);
        }
    }
    return v?piece(node(EQ,a,integer(0)),v,y):y;
}
E risch_scale(E f,E x,bool *proved,bool strict)
{
    E a=parameter(f,x);
    if(!a) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Dilation d={.x=x,.a=a};
    Weight w;
    bool same=weight(&d,f,&w) && d.q;
    bool negative=false;
    E y=0;
    int kind=0;
    if(same) {
        E g=subst(f,a,integer(1));
        E h=risch_plain(g,x,&negative);
        if(h) y=recover(&d,w,h);
        if(negative) kind=1;
    } else if(strict) kind=risch_conditional_modes(f,x,a);
    scratch_release(mem);
    y=retain_expr(saved,y);
    if(!y && (!kind || !strict)) return 0;
    if(kind==2) return condition(a,kind);
    if(!d.singular && (same || op(f)==EXP)) {
        bool phase=false;
        E flat=at_zero(f,a,x,&phase);
        negative=false;
        E v=flat?risch_plain(flat,x,&negative):0;
        scratch_release(mem);
        if(v && y) return retain_expr(saved,piece(node(EQ,a,integer(0)),v,y));
        if(negative && kind) { *proved=true; return 0; }
    }
    rewind_pool(saved);
    return kind?condition(a,kind):0;
}
