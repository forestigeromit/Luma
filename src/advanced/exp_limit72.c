/* Local exponential coordinates at x -> 0+. If H(x) has a rational
   pole c/x^m, write exp(H) = t^(-c) exp(H-c/x^m), t=exp(-1/x^m).
   The identity is exact, even when two such terms subsequently cancel.
   A second change of coordinate can expose a nested exponential. */
#include "qfield.h"

extern E cas_limit_lead(E,E,E *,bool);
extern E limit_osc66(E,E);
static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool zero(E a) { return isint(a,0); }
static int first(const QPoly *p) {
    int n=0;
    while(n<p->d && zero(p->c[n])) n++;
    return n;
}
static bool allowed(E f,E x) {
    tick();
    int k=op(f);
    if(k<ADD) return k==NUM || f==x || k==PI || k==EULER;
    if(k>ABS) return false;
    return allowed(left(f),x) && (!right(f) || allowed(right(f),x));
}
typedef struct { E x,t,phase; int8_t sign; int order; } Coord;
/* Split out rational multipliers while preserving the complete phase:
   even if U and V have the same principal part, exp(U-V) need not
   tend to one. Match only exact common factors, never leading terms. */
static E basis(E f,E *factor) {
    *factor=one();
    while(op(f)>=ADD) {
        int k=op(f);
        E a=left(f),b=right(f);
        if(k==NEG) { *factor=neg(*factor); f=a; }
        else if(k==MUL && (op(a)==NUM || op(b)==NUM)) {
            *factor=mul(*factor,op(a)==NUM?a:b);
            f=op(a)==NUM?b:a;
        } else if(k==DIV && cas_exact_num(b)) { *factor=divide(*factor,b); f=a; }
        else if(k==DIV && cas_exact_num(a)) {
            *factor=mul(*factor,a);
            f=node(DIV,one(),b);
            break;
        } else break;
    }
    return op(*factor)==NUM && !zero(*factor)?f:0;
}
static E multiple(E f,Coord *d,E *rest) {
    E c;
    if(basis(f,&c)!=d->phase || den(c)>64 || num(c)>128 || num(c)<-128) return 0;
    *rest=z();
    return d->sign>0?c:neg(c);
}
/* Return the coefficient and the exact remainder of a pole, or
   decline if a different order has already fixed the coordinate. */
static __attribute__((noinline)) E pole(E f,Coord *d,E *rest) {
    QFrac q;
    if(!qf_read(f,d->x,&q) || qp_zero(&q.p)) return 0;
    int i=first(&q.p),j=first(&q.q),m=j-i;
    if(m<=0 || (d->order && d->order!=m)) return 0;
    E c=divide(q.p.c[i],q.q.c[j]);
    if(op(c)!=NUM || den(c)>64 || num(c)>128 || num(c)<-128) return 0;
    /* q.q/x^m is still a polynomial. Subtract c*(q.q/x^m) without
       multiplying denominators or introducing a higher pole. */
    for(int k=j;k<=q.q.d;k++) {
        E a=sub(qp_at(&q.p,k-m),mul(c,q.q.c[k]));
        if(op(a)!=NUM) return 0;
        while(q.p.d<k-m) q.p.c[++q.p.d]=z();
        q.p.c[k-m]=a;
    }
    while(q.p.d && zero(q.p.c[q.p.d])) q.p.d--;
    if(!qf_reduce(&q)) return 0;
    d->order=m;
    *rest=qf_expr(&q,d->x);
    return c;
}
static E map(E f,Coord *d);
static E split(E f,Coord *d,E *rest) {
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    if(d->phase) {
        E c=multiple(f,d,rest);
        if(c) return c;
    }
    if(k==NEG || k==ADD || k==SUB) {
        E u,v,p=split(a,d,&u);
        if(k==NEG) { *rest=neg(u); return neg(p); }
        E q=split(b,d,&v);
        *rest=binary(k,u,v);
        return binary(k,p,q);
    }
    if(k==MUL && op(a)==NUM) {
        E c=split(b,d,rest);
        *rest=mul(a,*rest);
        return mul(a,c);
    }
    if(!d->phase && k>=ADD && k<=POW && !contains_kind(f,EXP)) {
        E c=pole(f,d,rest);
        if(c) return c;
    }
    *rest=map(f,d);
    return z();
}
static E map(E f,Coord *d) {
    int k=op(f);
    if(k<ADD) return f;
    tick();
    E a=left(f),b=right(f);
    if(k==EXP || k==SINH || k==COSH || k==TANH) {
        E r,c=split(a,d,&r);
        if(op(c)!=NUM || (d->phase && (den(c)>64 || num(c)>128 || num(c)<-128)))
            return f;
        if(!zero(c) && depends(r,d->x) && depends(r,d->t))
            return node(k,map(a,d),0);
        if(zero(c)) return a==r?f:node(k,r,0);
        E t=power(d->t,neg(c));
        E e=zero(r)?t:mul(t,node(EXP,r,0));
        if(k==EXP) return e;
        E inv=divide(one(),e);
        if(k==TANH) return divide(sub(e,inv),add(e,inv));
        return mul(rat(1,2),binary(k==SINH?SUB:ADD,e,inv));
    }
    if(k==ADD && op(b)==LOG) { E q=a; a=b; b=q; }
    if((k==ADD || k==SUB) && op(a)==LOG && (d->phase || !contains_kind(b,LOG)) &&
       (contains_kind(a,EXP) || contains_kind(a,COSH) || contains_kind(a,SINH))) {
        E r,u=op(b)==ABS?left(b):b;
        E c=d->phase?multiple(u,d,&r):pole(u,d,&r);
        if(c && zero(r)) {
            if(op(b)==ABS) c=unary(ABS,c);
            if(k==ADD) c=neg(c);
            return node(LOG,mul(map(left(a),d),power(d->t,c)),0);
        }
    }
    if(k==ADD) { a=left(f); b=right(f); }
    E l=map(a,d),r=b?map(b,d):0;
    if(l==a && r==b) return f;
    return node(k,l,r);
}
/* With x still present the expansion must be uniform. The regular
   coefficients below are rational in x or bounded waves. Nonzero
   rational functions and their inverses grow at most polynomially,
   and every positive power of t beats every such polynomial. */
static __attribute__((noinline)) int rational(E f,E x,E *lim) {
    QFrac q;
    if(!qf_read(f,x,&q)) return 0;
    if(qp_zero(&q.p)) { if(lim) *lim=z(); return 0; }
    int i=first(&q.p),j=first(&q.q);
    int s=(num(q.p.c[i])<0)==(num(q.q.c[j])<0)?1:-1;
    if(lim) *lim=i>j?z():i==j?divide(q.p.c[i],q.q.c[j]):cas_scale(s,node(INF,0,0));
    return s;
}
static bool simple_t(E f,E t) {
    return f==t || (op(f)==POW && left(f)==t && cas_exact_den(right(f))==1);
}
static bool regular(E f,Coord *d,bool outer) {
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==NUM || f==d->x || f==d->t) return true;
    if(k==NEG) return regular(a,d,outer);
    if(k>=ADD && k<=MUL) return regular(a,d,outer) && regular(b,d,outer);
    if(k==DIV || (k==POW && cas_exact_den(b)==1)) {
        if(k==POW && num(b)>0) return regular(a,d,outer);
        E v=k==DIV?b:a;
        if(!(outer && simple_t(v,d->t))) {
            if(!regular(v,d,false) || !rational(subst(v,d->t,z()),d->x,NULL)) return false;
        }
        return k==POW || regular(a,d,outer);
    }
    if(k==SIN || k==COS) {
        if(!depends(a,d->t)) return regular(a,d,false);
    } else if(k!=EXP && k!=SINH && k!=COSH && k!=TANH &&
              k!=LOG && k!=SQRT && k!=ATAN) return false;
    if(!regular(a,d,false)) return false;
    E v=subst(a,d->t,z());
    return k==LOG || k==SQRT?isint(v,1):zero(v);
}
static E classify(E f,E x) {
    E p,c=cas_limit_lead(f,x,&p,false);
    if(!c || op(p)!=NUM) return 0;
    if(num(p)>0) return z();
    if(!num(p)) {
        if(op(c)==NUM || op(c)==WIDE) return c;
        /* A varying power can leave a rational multiple of e^r. */
        E v;
        E a=basis(c,&v);
        if(op(a)==EXP && op(left(a))==NUM) return mul(v,unary(EXP,left(a)));
        return op(a)==EULER || op(a)==PI?c:0;
    }
    int s=cas_strict_sign(c);
    return s?cas_scale(s,node(INF,0,0)):0;
}
/* A signed separation by orders of growth. The elementary Laurent
   solver handles analytic zeros before reciprocation. An exponential
   of a power pole grows faster (or falls faster) than any power. */
enum { FLAT=1, SMALL=2, FIXED=3, POLE=4, FAST=5 };
static int scale(E f,E x,int depth) {
    if(!depth) return 0;
    int k=op(f);
    E a=left(f),b=right(f);
    if(k!=EXP) {
        E p,c=cas_limit_lead(f,x,&p,false);
        if(c && op(p)==NUM && op(c)==NUM && !zero(c))
            return (num(c)<0?-1:1)*(num(p)<0?POLE:num(p)>0?SMALL:FIXED);
        if(!contains_kind(f,EXP)) return 0;
    }
    int m=scale(a,x,depth-1);
    if(!m) return 0;
    if(k==EXP) return m>=POLE?FAST:m<=-POLE?FLAT:FIXED;
    if(k==NEG) return -m;
    int u=m<0?-m:m;
    if(k==ABS) return u;
    if(k<ADD || k>DIV) return 0;
    int n=scale(b,x,depth-1);
    if(!n) return 0;
    int v=n<0?-n:n;
    if(k==ADD || k==SUB) {
        if(k==SUB) n=-n;
        if(u!=v) return u>v?m:n;
        return (m<0)==(n<0)?m:0;
    }
    if(k==DIV) v=2*FIXED-v;
    int sign=(m<0)==(n<0)?1:-1;
    if(u+v==2*FIXED && u!=v) return 0;
    int t=u>v?u:v,l=u>v?v:u;
    return sign*(t==FAST || l>=FIXED?t:l);
}
bool limit_pole72(E f,E x) {
    if(!allowed(f,x)) return false;
    int saved=mark();
    int m=scale(f,x,16);
    rewind_pool(saved);
    return m>=POLE || m<=-POLE;
}

/* sin(V+h)-sin(V) = h (cos(V)+O(h)), uniformly in V, and likewise
   for cosine. Opposite extremal rays recur since V is continuous. */
static E drift(E f,E x) {
    E w=one();
    for(int j=0;j<8 && (op(f)==MUL || op(f)==DIV || op(f)==NEG);j++) {
        int k=op(f);
        E a=left(f),b=right(f);
        if(k==NEG) { f=a; continue; }
        if(k==MUL && (contains_kind(b,SIN) || contains_kind(b,COS) || contains_kind(b,TAN))) {
            E v=a; a=b; b=v;
        }
        w=node(k,w,b); f=a;
    }
    /* A nonzero rational multiplier has no zeros or poles on a
       sufficiently small punctured interval. tan(V) and ln|sin(V)|
       (also ln|cos(V)|) vanish on recurring rays but are unbounded
       next to each of their recurring singularities. */
    bool log=op(f)==LOG && op(left(f))==ABS;
    E wave=log?left(left(f)):f;
    if((log?(op(wave)==SIN || op(wave)==COS):op(wave)==TAN) &&
       rational(w,x,NULL) && limit_pole72(left(wave),x)) return fail("No limit");
    /* A negative local coordinate can turn a sine difference into
       an addition, sin(U)+sin(V)=sin(U)-sin(-V). */
    bool sum=op(f)==ADD && op(left(f))==SIN;
    if((!sum && op(f)!=SUB) || op(left(f))!=op(right(f)) ||
       (op(left(f))!=SIN && op(left(f))!=COS)) return 0;
    E u=left(left(f)),v=left(right(f));
    if(sum) v=neg(v);
    E h=sub(u,v);
    if(contains_kind(h,EXP) || contains_kind(h,SIN) || contains_kind(h,COS)) h=sub(v,u);
    if(contains_kind(h,EXP) || !limit_pole72(v,x)) return 0;
    E p,c=cas_limit_lead(h,x,&p,false);
    if(!c || cas_exact_num(p)<=0) return 0;
    c=cas_limit_lead(mul(w,h),x,&p,false);
    if(!c || op(p)!=NUM) return 0;
    if(num(p)>0) return z();
    return cas_strict_sign(c)?fail("No limit"):0;
}

static E decide(E f,E x,E phase,int dir,bool flat) {
    for(int depth=0;depth<6;depth++) {
        Coord d={x,var(x==var('~')?':':'~'),depth?0:phase,dir,0};
        int saved=mark();
        E g=map(f,&d);
        if((!d.phase && !d.order) || !depends(g,d.t)) return 0;
        g=retain_expr(saved,g);
        if(depends(g,x)) {
            if(d.phase && !flat) return 0;
            bool raising=op(g)==POW && depends(right(g),d.t);
            if(raising) g=node(MUL,right(g),node(LOG,left(g),0));
            if(!regular(g,&d,true)) return 0;
            E p,c=cas_limit_lead(g,d.t,&p,false);
            if(!c || op(p)!=NUM) return 0;
            if(num(p)>0) return raising?one():z();
            E lim=0;
            int s=rational(c,x,&lim);
            if(s) {
                E y=num(p)<0?cas_scale(s,node(INF,0,0)):lim;
                return !raising?y:op(y)==NUM?unary(EXP,y):0;
            }
            E y=!num(p)?limit_osc66(c,x):0;
            return !raising?y:y && op(y)==NUM?unary(EXP,y):0;
        }
        x=d.t; f=g;
        E y=limit_osc66(f,x);
        if(!y) y=classify(f,x);
        if(y) return y;
    }
    return 0;
}
/* For a common phase U, t=exp(-dir*U) is a valid flat coordinate
   only if dir*U grows faster than -ln x. The latter requirement keeps
   the mixed x,t expansion uniform even after division by x^n. If
   only divergence is known, the substitution still works in an
   expression containing no further occurrences of x. */
enum { SLOTS=8 };
typedef struct { E key[SLOTS]; int n,shared; } Phases;
static void collect(E f,Phases *p) {
    int k=op(f);
    if(k<ADD) return;
    tick();
    if(k==EXP || k==SINH || k==COSH || k==TANH) {
        E c,u=basis(left(f),&c);
        if(op(u)>=ADD) {
            int i=0;
            while(i<p->n && p->key[i]!=u) i++;
            if(i<p->n) p->shared|=1<<i;
            else if(i<SLOTS) p->key[p->n++]=u;
        }
    }
    collect(left(f),p);
    if(right(f)) collect(right(f),p);
}
static int direction(E u,E x,bool *flat) {
    *flat=true;
    int m=scale(u,x,16);
    if(m>=POLE || m<=-POLE) return m<0?-1:1;
    if(contains_kind(u,SIN) || contains_kind(u,COS)) {
        extern int limit_signed_pole621(E,E);
        int s=limit_signed_pole621(u,x);
        if(s) return s;
    }
    if(contains_kind(u,LOG)) {
        extern E cas_log_jet710(E,E,E,int);
        E v=cas_log_jet710(node(DIV,u,neg(node(LOG,x,0))),x,z(),1);
        if(op(v)==INF) return 1;
        if(op(v)==NEG && op(left(v))==INF) return -1;
        *flat=false;
        if(cas_exact_num(v)) return num(v)>0?1:-1;
        if(zero(v)) {
            E w=cas_log_jet710(u,x,z(),1);
            if(op(w)==INF) return 1;
            if(op(w)==NEG && op(left(w))==INF) return -1;
        }
    }
    return 0;
}
static E common_phase(E f,E x) {
    Phases p={0};
    collect(f,&p);
    for(int i=0;i<p.n;i++) if(p.shared&(1<<i)) {
        CasCheckpoint c=cas_checkpoint();
        bool flat;
        int dir=direction(p.key[i],x,&flat);
        cas_rewind(c.mem,c.pool);
        if(dir) {
            E y=decide(f,x,p.key[i],dir,flat);
            if(y) return y;
            cas_rewind(c.mem,c.pool);
        }
    }
    return 0;
}
E limit_exp72(E f,E x) {
    bool exponential=contains_kind(f,EXP) || contains_kind(f,SINH) ||
                     contains_kind(f,COSH) || contains_kind(f,TANH);
    bool wave=contains_kind(f,TAN) || contains_kind(f,SIN) || contains_kind(f,COS);
    if((!exponential && !wave) || !allowed(f,x)) return 0;
    CasCheckpoint c=cas_checkpoint();
    E y=wave?drift(f,x):0;
    if(!y && exponential) {
        y=decide(f,x,0,0,true);
        if(!y) {
            cas_rewind(c.mem,c.pool);
            y=common_phase(f,x);
        }
    }
    scratch_release(c.mem);
    return retain_expr(c.pool,y);
}
