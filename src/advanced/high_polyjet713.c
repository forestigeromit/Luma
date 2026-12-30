/* At a regular rational centre, use Q y' = r Q' y for powers of
   polynomials, or y' = w Q' y with w = 1,i or the hyperbolic unit.
   Retain only the orders that a future coefficient still needs.
   All polynomial translations and all scalar row operations are exact. */
#include "integrate.h"
#include "jet_local713.h"

typedef struct {
    E base,r,weight;
    int n,kind;
    int shift,series;
    bool log_domain;
} Family;

/* Logarithms and inverse functions have a polynomial factor in their
   first derivative. Use the quotient rule before shifting a log ratio
   to keep its subsequent cancellation exact. */
static bool identify(Family *s,E f,E x,int n)
{
    E a=left(f),b=right(f),r=O,q=a,p=O;
    int kind=op(f);
    if(kind==DIV) {
        p=a; q=b;
        if(op(q)==POW) { r=neg(right(q)); q=left(q); }
        else if(op(q)==SQRT) { r=rat(-1,2); q=left(q); }
        else r=integer(-1);
        kind=POW;
    } else if(kind==MUL) {
        if(polynomial_order(a,x)<0) { E t=b; b=a; a=t; }
        p=a; q=left(b); kind=op(b);
        if(kind==POW) r=right(b);
        else if(kind==SQRT) { kind=POW;r=rat(1,2); }
        else if(kind!=EXP && kind!=SIN && kind!=COS && kind!=SINH && kind!=COSH)
            return false;
    } else if(kind==POW) r=b;
    else if(kind==SQRT) { kind=POW; r=rat(1,2); }
    else if(kind==LOG || kind==ATAN || kind==ASIN || kind==ACOS) {
        int d=polynomial_order(a,x);
        if(d<0 && kind==LOG && op(a)==DIV) {
            E l=left(a),h=right(a);
            int i=polynomial_order(l,x),j=polynomial_order(h,x);
            if(i<0 || j<0 || i>DEG || j>DEG-i || i+j<2) return false;
            q=mul(l,h); p=sub(mul(diff(l,x),h),mul(diff(h,x),l));
        } else {
            if(d<2 || d>(kind==LOG?DEG:DEG/2)) return false;
            p=diff(a,x);
            if(kind!=LOG) {
                E sq=cas_pow_int(a,2);
                q=kind==ATAN?add(O,sq):sub(O,sq);
                if(kind==ACOS) p=neg(p);
            }
        }
        r=kind==LOG || kind==ATAN?integer(-1):rat(-1,2);
        kind=POW; --n;
    } else if(kind==ERF_FN || kind==ERFI_FN) {
        int d=polynomial_order(a,x);
        if(d<2 || d>DEG/2) return false;
        p=diff(a,x); q=cas_pow_int(a,2);
        if(kind==ERF_FN) q=neg(q);
        kind=EXP; --n;
    } else if(kind!=EXP && kind!=SIN && kind!=COS && kind!=SINH && kind!=COSH)
        return false;
    if(op(r)!=NUM || num(r)<=-BASE || num(r)>=BASE || den(r)>=BASE)
        return false;
    int d=polynomial_order(q,x),e=polynomial_order(p,x);
    if(d<1 || d>DEG || e<0 || e>DEG || (d<3 && e==0 && n>=5)) return false;
    *s=(Family){q,r,p,n,kind,0,0,op(f)==LOG};
    return true;
}

/* G_i = (v q_0)^i y^(i)(p) / y(p) for r=u/v. Multipliers of G_(i-j)
   are q_j ((u+v)j-iv) (v q_0)^(j-1) (i-1)!/(i-j)!.
   Descending Horner steps never construct a factorial or binomial.
   Exponentials replace v q_0 with m and ((u+v)j-iv) with j*w. */
static bool jet(const Family *s,const Local *q,const Local *a,
                Big *cache,int width,int channels,Big *t)
{
    int n=s->n,u=num(s->r),v=den(s->r);
    bool power=s->kind==POW;
    int base=power?q->c[0]:q->m;
    set(cache,1);
    if(channels==2) set(cache+1,0);
    for(int i=1;i<=n;i++) {
        tick();
        int last=q->d<i?q->d:i;
        Big *dst=cache+(i%width)*channels;
        for(int h=0;h<channels;h++) {
            Big *z=dst+(channels==2?1-h:h);
            set(z,0);
            for(int j=last;j>=1;j--) {
                if(z->n && (!scale(z,i-j) || !scale(z,base) || !scale(z,v))) return false;
                if(!q->c[j]) continue;
                int factor=power?(u+v)*j-i*v:j;
                if(!factor) continue;
                *t=cache[((i-j)%width)*channels+h];
                if(t->n && (!scale(t,factor) || !scale(t,q->c[j]) || !plus(z,t,false)))
                    return false;
            }
            if(h && (s->kind==SIN || s->kind==COS)) z->n=-z->n;
        }
    }
    /* Multiply the last rows by the polynomial weight. This time j=0
       is included and the factorial quotient starts at n. */
    for(int h=0;h<channels;h++) {
        Big *z=t+1+h;
        set(z,0);
        for(int j=a->d<n?a->d:n;j>=0;j--) {
            if(z->n && (!scale(z,n-j) || !scale(z,base) || !scale(z,v))) return false;
            if(!a->c[j]) continue;
            *t=cache[((n-j)%width)*channels+h];
            if(!scale(t,a->c[j]) || !plus(z,t,false)) return false;
        }
    }
    return true;
}

static E coefficient(const Family *s,const Local *q,const Local *a,Big *p,Big *d)
{
    if(!p->n) return Z;
    int n=s->n,u=num(s->r),v=den(s->r),c=q->c[0],m=q->m;
    set(d,1);
    E extra=O;
    if(s->kind!=POW) {
        if(!over(p,d,m,n)) return 0;
    } else if(v==1) {
        if(!times(p,c,u-n) || !times(p,m,-u) ||
           !over(p,d,c,n-u) || !over(p,d,m,u)) return 0;
    } else {
        if(!over(p,d,c,n) || !over(p,d,v,n)) return 0;
        extra=power(rat(c,m),s->r);
        if(op(extra)==NUM) {
            if(!scale(p,num(extra)) || !over(p,d,den(extra),1)) return 0;
            extra=O;
        }
    }
    /* If Q(t) has a positive valuation l, the omitted t^(l*u)
       contributes a falling factorial when extracting a derivative.
       A Taylor coefficient instead divides the unshifted row by n!.
       The outer log and inverse functions already used one derivative. */
    if(s->series) {
        int m=s->series-s->shift;
        for(int j=2;j<=m;j++) if(!over(p,d,j,1)) return 0;
    } else {
        for(int j=1;j<=s->shift;j++) if(!scale(p,n+j)) return 0;
    }
    if(!over(p,d,a->m,1)) return 0;
    return mul(ratio(p,d),extra);
}

static E evaluate(Family *s,E x,E point)
{
    Local *q=scratch_try(2*sizeof(Local));
    if(!q) return 0;
    Local *a=q+1;
    if(!translate(q,s->base,x,point) || !translate(a,s->weight,x,point)) return 0;
    int k=s->kind;
    if(s->log_domain && q->c[0]<=0) return 0;
    if(k==POW) {
        int u=num(s->r),v=den(s->r);
        if(q->c[0]<0 && !(v%2)) return 0;
        if(v==1 && u>0 && q->d*u+a->d<s->n) return Z;
        if(!q->c[0]) {
            if(v!=1 || u<=0) return 0;
            int l=1;
            while(l<=q->d && !q->c[l]) l++;
            if(l>q->d || l*u>s->n) return Z;
            s->shift=l*u; s->n-=s->shift;
            q->d-=l;
            memmove(q->c,q->c+l,(q->d+1)*sizeof(*q->c));
        }
    }
    int width=(q->d>a->d?q->d:a->d)+1;
    int channels=k==POW || k==EXP?1:2;
    int slots=width*channels;
    Big *cache=scratch_try((slots+channels+1)*sizeof(Big));
    if(!cache || !jet(s,q,a,cache,width,channels,cache+slots)) return 0;
    Big *t=cache+slots;
    E y=Z;
    for(int h=0;h<channels;h++) {
        E v=coefficient(s,q,a,t+h+1,t);
        if(!v) return 0;
        if(k!=POW && !isint(v,0)) {
            int kind=k;
            if(h) {
                if(k==COS) v=neg(v);
                kind=k==COS?SIN:k==SIN?COS:k==COSH?SINH:COSH;
            }
            v=mul(v,unary(kind,rat(q->c[0],q->m)));
        }
        y=add(y,v);
    }
    return y;
}

E cas_polyjet713(E f,E x,int n,E p,bool series)
{
    if(n<5 || n>192 || op(p)!=NUM || op(f)<MUL || contains_kind(f,IMAG)) return 0;
    CasCheckpoint cp=cas_checkpoint();
    bool negative=op(f)==NEG;
    if(negative) f=left(f);
    Family s;
    E y=0;
    if(identify(&s,f,x,n)) {
        if(series) s.series=n;
        y=evaluate(&s,x,p);
    }
    scratch_release(cp.mem);
    if(y && (op(f)==ERF_FN || op(f)==ERFI_FN)) y=mul(y,divide(integer(2),unary(SQRT,cas_pi())));
    if(!y || contains_kind(y,REAL)) {
        rewind_pool(cp.pool);
        return 0;
    }
    return retain_expr(cp.pool,negative?neg(y):y);
}

