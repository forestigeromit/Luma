/* t -> 0+. A continuous phase P with a pole takes every value
   2*pi*n + theta for all sufficiently large n of the appropriate sign.
   On these subsequences evaluate each harmonic of P at the SAME point
   of the unit circle. Distinct subsequential bounds disprove an extended
   real limit. Agreement on finitely many rays never proves convergence.
   A separate interval pass encloses the entire circle. */
#include "qfield.h"

typedef struct { int p; E lo,hi; bool tight; } Band;
typedef struct { E x,base,c,s; int arc; } Wave;
static E z(void) { return integer(0); }
static E o(void) { return integer(1); }
static Band unknown(void) { return (Band){0}; }
static Band box(int p,E l,E h,bool tight) {
    if(op(l)!=NUM || op(h)!=NUM || p< -4096 || p>4096) return unknown();
    return (Band){p,l,h,tight};
}
static Band exact(E q) { return box(0,q,q,true); }
static int cmp(E a,E b) {
    int64_t d=(int64_t)num(a)*den(b)-(int64_t)num(b)*den(a);
    return (d>0)-(d<0);
}
static bool vanish(Band a) {
    return a.lo && a.tight && !num(a.lo) && !num(a.hi);
}
static int sign(Band a) { return num(a.lo)>0?1:num(a.hi)<0?-1:0; }
static Band flip(Band a) {
    return a.lo?box(a.p,neg(a.hi),neg(a.lo),a.tight):a;
}
/* f=t^p ([lo,hi]+o(1)). tight means the interval needs no remainder,
   so a zero-width interval at zero represents an actual zero. */
static Band plus(Band a,Band b) {
    if(!a.lo || !b.lo) return unknown();
    if(vanish(a)) return b;
    if(vanish(b)) return a;
    if(a.p!=b.p) {
        Band r=a.p<b.p?a:b;
        r.tight=false;
        return r;
    }
    return box(a.p,add(a.lo,b.lo),add(a.hi,b.hi),a.tight && b.tight);
}
static Band times(Band a,Band b) {
    if(!a.lo || !b.lo) return unknown();
    if(vanish(a) || vanish(b)) return exact(z());
    E l=0,h=0;
    for(int i=0;i<4;i++) {
        E t=mul(i&1?a.lo:a.hi,i&2?b.lo:b.hi);
        if(op(t)!=NUM) return unknown();
        if(!l || cmp(t,l)<0) l=t;
        if(!h || cmp(t,h)>0) h=t;
    }
    return box(a.p+b.p,l,h,a.tight && b.tight);
}
static Band inverse(Band a) {
    if(!a.lo || !sign(a)) return unknown();
    return box(-a.p,divide(o(),a.hi),divide(o(),a.lo),a.tight);
}
static Band absolute(Band a) {
    if(!a.lo) return a;
    if(sign(a)) return sign(a)<0?flip(a):a;
    E hi=neg(a.lo);
    if(op(hi)!=NUM) return unknown();
    return box(a.p,z(),cmp(hi,a.hi)>0?hi:a.hi,a.tight);
}
static int order(const QPoly *p) {
    int i=0;
    while(i<p->d && !num(p->c[i])) i++;
    return i;
}
/* A rational function with nonzero leading term has constant sign
   in a punctured one-sided neighbourhood. */
static __attribute__((noinline)) bool divergent(E f,E x) {
    int k=op(f);
    if((k==ADD || k==SUB) && op(right(f))==PI) return divergent(left(f),x);
    bool iter=k==LOG && op(left(f))==LOG;
    E g=iter?left(left(f)):k==LOG || k==EXP || k==SQRT?left(f):f;
    QFrac q;
    if(!qf_read(g,x,&q) || qp_zero(&q.p)) {
        extern bool limit_pole72(E,E);
        return (contains_kind(f,EXP) || op(f)==DIV) && limit_pole72(f,x);
    }
    int i=order(&q.p),j=order(&q.q);
    if(k==LOG || k==EXP || k==SQRT) {
        if((num(q.p.c[i])<0)!=(num(q.q.c[j])<0)) return false;
        if(k==LOG) return iter?i<j:i!=j;
    }
    return i<j;
}
/* Refine the common frequency by rational denominators. If this
   cannot be proved, different phases are still independently bounded,
   but we may not prescribe their joint values on a subsequence. */
static __attribute__((noinline)) void refine(Wave *w,E u) {
    if(!w->base) {
        if(divergent(u,w->x)) w->base=u;
        return;
    }
    if(u==w->base) return;
    QFrac q;
    if(!qf_read(node(DIV,u,w->base),w->x,&q) || q.p.d || q.q.d) return;
    int d=den(q.p.c[0]);
    if(d>1 && d<=16) w->base=divide(w->base,integer(d));
}
static bool unbounded(Wave,E);
static void frequencies(Wave *w,E f) {
    tick();
    int k=op(f);
    if(k<ADD) return;
    E u=left(f);
    if(k>=SIN && k<=TAN && !contains_kind(u,SIN) && !contains_kind(u,COS)) {
        refine(w,u);
        if(!w->base && contains_kind(u,PI) && unbounded(*w,u)) w->base=u;
        return;
    }
    frequencies(w,u); if(right(f)) frequencies(w,right(f));
    if(k>=SIN && k<=TAN && (unbounded(*w,u) ||
       (!w->base && op(u)==DIV && divergent(u,w->x)))) w->base=u;
}
static __attribute__((noinline)) int harmonic(E u,Wave *w) {
    if(!w->base) {
        if(!divergent(u,w->x)) return 0;
        w->base=u;
    }
    if(u==w->base) return 1;
    if(op(u)==NEG && left(u)==w->base) return -1;
    QFrac q;
    if(!qf_read(node(DIV,u,w->base),w->x,&q) || q.p.d || q.q.d) return 0;
    E n=q.p.c[0];
    return den(n)==1 && num(n)>=-16 && num(n)<=16?num(n):0;
}
static __attribute__((noinline)) Band trig(Wave *w,int k,E u) {
    int h=harmonic(u,w);
    if(!h && (w->c || !divergent(u,w->x))) return unknown();
    if(!w->c) {
        if(k==TAN) return unknown();
        if(w->arc && (h==1 || h==-1)) {
            /* One of |sin|, |cos| is <= 3/4 since 2*(3/4)^2 > 1. */
            E a=w->arc==k?rat(3,4):o();
            return box(0,neg(a),a,true);
        }
        return box(0,integer(-1),o(),true);
    }
    E c=o(),s=z();
    for(int i=0;i<(h<0?-h:h);i++) {
        E a=sub(mul(c,w->c),mul(s,w->s)),b=add(mul(s,w->c),mul(c,w->s));
        if(op(a)!=NUM || op(b)!=NUM) return unknown();
        c=a; s=b;
    }
    if(h<0) s=neg(s);
    if(k==TAN && !num(c)) return unknown();
    return exact(k==SIN?s:k==COS?c:divide(s,c));
}
/* Integer powers of 5/2 < e < 3 suffice to separate many rays. */
static __attribute__((noinline)) Band exponential(Band a) {
    if(!a.lo) return a;
    if(a.p>0) return box(0,o(),o(),false);
    if(a.p<0) {
        if(sign(a)<0) return box(0,z(),z(),false);
        return unknown();
    }
    if(cmp(a.lo,integer(-4))<0 || cmp(a.hi,integer(4))>0) return unknown();
    int l=-4,h=4;
    while(cmp(integer(l+1),a.lo)<=0) l++;
    while(cmp(integer(h-1),a.hi)>=0) h--;
    return box(0,power(l<0?integer(3):rat(5,2),integer(l)),
                 power(h<0?rat(5,2):integer(3),integer(h)),a.tight);
}
/* On [-1,1], sin(y)/y lies in [1/2,1] and
   1-y^2/2 <= cos(y) <= 1-y^2/3. */
static __attribute__((noinline)) Band inner(int k,Band u) {
    if(!u.lo || u.p<0 || k==TAN) return unknown();
    if(u.p>0) return box(0,k==COS?o():z(),k==COS?o():z(),false);
    Band m=absolute(u);
    if(!m.lo || cmp(m.hi,o())>0) return unknown();
    if(k==SIN) {
        /* On a single ray the alternating series through order 7
           brackets the fifth-order coefficient in [1/125,1/120]. */
        if(u.lo==u.hi) {
            Band square=times(u,u);
            Band v=plus(exact(rat(-1,6)),times(square,box(0,rat(1,125),rat(1,120),true)));
            v=plus(u,times(times(u,square),v));
            if(v.lo) return v;
        }
        /* On this interval |sin(y)| <= sin(1) < 6/7 by the
           alternating Taylor bounds. Preserve signed subintervals. */
        Band v=times(u,box(0,rat(1,2),o(),u.tight));
        if(!v.lo) return v;
        if(cmp(v.hi,rat(6,7))>0) v.hi=rat(6,7);
        if(cmp(v.lo,rat(-6,7))<0) v.lo=rat(-6,7);
        return v;
    }
    return plus(exact(o()),times(times(m,m),box(0,rat(-1,2),rat(-1,3),u.tight)));
}
static Band enclose(Wave *w,E f,int depth);
/* First nonconstant terms, only after proving smallness uniformly or
   on the chosen ray. atan(u)-atan(v) has no pi correction when the
   arguments have the same sign. Never promote a remainder to an
   identity (a tight zero is used as a subsequence of actual zeros). */
static __attribute__((noinline)) Band difference(Wave *w,E a,E b,int depth) {
    Band t;
    if(isint(a,1) && op(b)==COS) {
        Band u=absolute(enclose(w,left(b),depth));
        if(!u.lo || u.p<=0) return unknown();
        t=times(times(u,u),exact(rat(1,2)));
    } else if(op(a)==ATAN) {
        Band u=enclose(w,left(a),depth);
        if(!u.lo || !sign(u)) return unknown();
        if(op(b)==ATAN) {
            Band v=enclose(w,left(b),depth);
            if(!v.lo || sign(u)!=sign(v)) return unknown();
            Band gap=enclose(w,sub(left(a),left(b)),depth);
            t=times(gap,inverse(plus(exact(o()),times(u,v))));
        } else if(u.p<0 && sign(u)>0 && op(b)==DIV &&
                  op(left(b))==PI && isint(right(b),2)) t=flip(inverse(u));
        else return unknown();
    } else return unknown();
    if(!t.lo || t.p<=0) return unknown();
    t.tight=false;
    return t;
}
static Band enclose(Wave *w,E f,int depth) {
    if(!depth) return unknown();
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(f==w->x) return box(1,o(),o(),true);
    if(k==NUM) return exact(f);
    if(k==PI) return box(0,integer(3),rat(22,7),true);
    if(k==SIN || k==COS || k==TAN) {
        if(w->base!=a && (contains_kind(a,SIN) || contains_kind(a,COS))) return inner(k,enclose(w,a,depth-1));
        return trig(w,k,a);
    }
    if((k<ADD || k>NEG) && k!=ABS && k!=EXP && k!=ATAN) return unknown();
    if(k==SUB && (op(a)==ATAN || (isint(a,1) && op(b)==COS))) {
        Band t=difference(w,a,b,depth-1);
        if(t.lo) return t;
    }
    /* Keep exact common exponents together even inside comparisons.
       Both arguments must first have real values on this entire ray. */
    if((k==MUL || k==DIV) && op(a)==EXP && op(b)==EXP &&
       enclose(w,left(a),depth-1).lo && enclose(w,left(b),depth-1).lo) {
        E d=binary(k==MUL?ADD:SUB,left(a),left(b));
        return exponential(enclose(w,d,depth-1));
    }
    Band u=enclose(w,a,depth-1);
    if(!u.lo) return u;
    if(k==NEG) return flip(u);
    if(k==ABS) return absolute(u);
    if(k==EXP) return exponential(u);
    if(k==ATAN) {
        if(vanish(u)) return u;
        if(u.p>0) { u.tight=false; return u; }
        if(u.p<0 && sign(u)) {
            Band t=box(0,rat(3,2),rat(11,7),false);
            return sign(u)<0?flip(t):t;
        }
        return unknown();
    }
    if(k==POW) {
        if(cas_exact_den(b)!=1 || num(b)<-32 || num(b)>32) return unknown();
        int n=num(b);
        if(!n) return sign(u)?exact(o()):unknown();
        if(n<0) { n=-n; u=inverse(u); }
        if(!(n&1)) u=absolute(u);
        Band t=exact(o());
        for(int i=0;i<n && t.lo;i++) t=times(t,u);
        return t;
    }
    Band v=enclose(w,b,depth-1);
    if(k==ADD || k==SUB) return plus(u,k==ADD?v:flip(v));
    return times(u,k==DIV?inverse(v):v);
}
static Band read_band(Wave *w,E f) { return enclose(w,f,14); }
/* Uniform control for bounded multiples of asymptotic equivalents.
   Return 2 for o(1), 1 for O(1), or zero if neither is proved. */
int limit_band746(E f,E x,E at,int side) {
    E h=side<0?neg(x):x;
    if(contains_kind(at,INF)) h=divide(integer(op(at)==INF?1:-1),x);
    else h=add(at,h);
    Wave w={.x=x};
    Band b=read_band(&w,subst(f,x,h));
    if(!b.lo || b.p<0) return 0;
    return b.p>0 || (isint(b.lo,0) && isint(b.hi,0))?2:1;
}
int limit_signed_pole621(E f,E x) {
    Wave w={.x=x};
    frequencies(&w,f);
    Band b=read_band(&w,f);
    return b.lo && b.p<0?sign(b):0;
}
/* Cancel a common exponential before taking envelopes. Only an actual
   sum of exponentials may be divided through in this way. */
static E relative(E f,E ref) {
    if(op(f)==EXP) {
        E arg=left(f),d=sub(arg,ref);
        if(((op(ref)==ADD || op(ref)==SUB) && left(ref)==arg) || (op(ref)==ADD && right(ref)==arg))
            d=neg(sub(ref,arg));
        return node(EXP,d,0);
    }
    if(op(f)==MUL && op(left(f))==NUM) {
        E v=relative(right(f),ref);
        return v?node(MUL,left(f),v):0;
    }
    if(op(f)!=ADD && op(f)!=SUB) return 0;
    E a=relative(left(f),ref),b=relative(right(f),ref);
    return a && b?node(op(f),a,b):0;
}
static bool disjoint(Band a,Band b) {
    if(a.p<0 || b.p<0) {
        if(a.p<0 && b.p<0) return sign(a)!=sign(b);
        return true;
    }
    return cmp(a.hi,b.lo)<0 || cmp(b.hi,a.lo)<0;
}
static Band limit(Band a) {
    if(!a.lo || (a.p<0 && !sign(a) && !vanish(a))) return unknown();
    if(a.p>0 || vanish(a)) return exact(z());
    return a;
}
/* Signed asymptotic classes for a punctured right neighbourhood, or
   an exact phase ray. In particular, zero is an identity rather than an
   estimate. This distinguishes a power that equals one infinitely often
   from a power tending uniformly to zero (or infinity). */
enum { SMALL=1, FIXED=2, LARGE=3, UNSURE=4 };
static int magnitude(Wave *w,E f,int dep) {
    if(!dep) return UNSURE;
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==NEG || k==ABS || k==SQRT || k==EXP || k==LOG) {
        int t=magnitude(w,a,dep-1);
        if(t==UNSURE) {
            if(k==EXP) {
                Band v=read_band(w,a);
                if(v.lo && v.p>=0) return FIXED;
            }
            return t;
        }
        if(k==NEG) return -t;
        if(k==ABS) return t<0?-t:t;
        if(k==SQRT) return t<0?UNSURE:t;
        if(k==EXP) return t==LARGE?LARGE:t==-LARGE?SMALL:FIXED;
        if(t==LARGE) return LARGE;
        if(t==SMALL) return -LARGE;
        if(t!=FIXED) return UNSURE;
        Band u=read_band(w,a);
        if(!u.lo || u.p) return UNSURE;
        if(cmp(u.lo,o())>0) return FIXED;
        if(cmp(u.hi,o())<0) return -FIXED;
        return u.tight && u.lo==o() && u.hi==o()?0:UNSURE;
    }
    if(k==MUL || k==DIV) {
        int u=magnitude(w,a,dep-1);
        if(u==UNSURE) return UNSURE;
        int v=magnitude(w,b,dep-1);
        if(v==UNSURE || (k==DIV && !v)) return UNSURE;
        if(!u || !v) return 0;
        bool negative=(u<0)!=(v<0);
        if(u<0) u=-u;
        if(v<0) v=-v;
        if(k==DIV) v=2*FIXED-v;
        if(u+v==2*FIXED && u!=v) return UNSURE;
        int r=u==FIXED?v:u;
        return negative?-r:r;
    }
    Band t=read_band(w,f);
    if(!t.lo) return UNSURE;
    if(vanish(t)) return 0;
    int s=sign(t);
    return s?s*(t.p>0?SMALL:t.p<0?LARGE:FIXED):UNSURE;
}
static const int8_t pairs[][2]={{1,0},{0,1},{-1,0},{0,-1},{3,4},{3,-4},{-3,4},{-3,-4}};
static void ray(Wave *w,int i) {
    w->c=rat(pairs[i][0],i<4?1:5); w->s=rat(pairs[i][1],i<4?1:5);
}
/* On its natural domain |u/|u|| is identically one. Likewise,
   |atan(c/u)| has a positive lower bound if u is bounded and c!=0.
   Require a nonzero ray, so the domain actually approaches the limit. */
static bool away(Wave w,E a) {
    E t=left(a);
    if(op(a)!=ABS && !(op(a)==POW && cas_exact_den(right(a))==1 &&
                        num(right(a))>0 && !(num(right(a))%2))) return false;
    bool atan=op(t)==ATAN;
    if(atan) t=left(t);
    if(op(t)!=DIV) return false;
    E u=left(t),v=right(t);
    if(atan) {
        if(op(u)!=NUM || !num(u)) return false;
    } else if(!((op(u)==ABS && left(u)==v) || (op(v)==ABS && left(v)==u))) return false;
    Band q=read_band(&w,v);
    if(!q.lo || (atan && q.p<0)) return false;
    for(int i=0;i<8;i++) {
        ray(&w,i);
        q=read_band(&w,v);
        if(q.lo && sign(q)) return true;
    }
    return false;
}
/* For h -> 0+ and w >= 0, both h+w and ln(1+h+w) are bounded
   below by a function equivalent to h. This suffices if the smaller
   product already tends to +infinity. */
static int squeeze(Wave w,E a,E b) {
    if(op(a)!=ADD && op(a)!=LOG && op(a)!=ABS && op(a)!=POW) return 0;
    int m=magnitude(&w,b,12);
    if(m!=LARGE && m!=-LARGE) return 0;
    if(away(w,a)) return m;
    bool log=op(a)==LOG;
    if(log) a=left(a);
    if(op(a)!=ADD) return 0;
    E u=left(a),h=right(a);
    if(log) {
        if(op(u)!=ADD || !isint(left(u),1)) return 0;
        u=right(u);
    }
    Band t=read_band(&w,u);
    if(!t.lo || !t.tight || num(t.lo)<0 || magnitude(&w,h,12)!=SMALL ||
       contains_kind(b,SIN) || contains_kind(b,COS) ||
       contains_kind(h,SIN) || contains_kind(h,COS)) return 0;
    extern bool limit_growth613(E,E);
    return limit_growth613(node(MUL,b,h),w.x)?m:0;
}
static E class_limit(Wave w,E f) {
    int m=magnitude(&w,f,14);
    if(m==UNSURE && op(f)==MUL) {
        int s=squeeze(w,left(f),right(f));
        if(!s) s=squeeze(w,right(f),left(f));
        if(s) m=s;
    }
    if(m>=-SMALL && m<=SMALL) return z();
    if(m==LARGE || m==-LARGE) {
        E t=node(INF,0,0);
        return m<0?neg(t):t;
    }
    int seen=UNSURE;
    for(int i=0;i<8;i++) {
        ray(&w,i);
        int a=magnitude(&w,f,14);
        if(a==UNSURE) continue;
        if(a==SMALL || a==-SMALL) a=0;
        if(seen!=UNSURE && seen!=a) return fail("No limit");
        seen=a;
    }
    return 0;
}

/* A continuous phase that is unbounded on every tail crosses every
   sufficiently distant turn of the circle, even when it repeatedly
   returns to zero. The full enclosure certifies continuity; a single
   diverging ray suffices to certify unboundedness. */
static bool unbounded(Wave w,E f) {
    Band t=read_band(&w,f);
    if(!t.lo || t.p>=0 || contains_kind(f,TAN)) return false;
    if(sign(t)) return true;
    for(int i=0;i<8;i++) {
        ray(&w,i); t=read_band(&w,f);
        if(t.lo && t.p<0 && sign(t)) return true;
    }
    return false;
}
bool limit_compare613(int k,int s) {
    return k==EQ?s==0:k==NE?s!=0:k==LT?s<0:k==LE?s<=0:k==GT?s>0:s>=0;
}
int limit_wave_sign69(E f,E x,int comparison,bool *real) {
    if(!contains_kind(f,SIN) && !contains_kind(f,COS)) return UNSURE;
    int saved=mark();
    Wave w={.x=x};
    frequencies(&w,f);
    Band b=read_band(&w,f);
    int s=!b.lo?UNSURE:vanish(b)?0:sign(b)?sign(b):UNSURE;
    if(real) *real=b.lo!=0;
    /* Two distinct constant outputs are enough only at the root of
       the limit. An outer function could erase the jump. In particular
       equality on a ray requires an exact zero, not o(1). */
    if(comparison && s==UNSURE && w.base) {
        unsigned seen=0;
        for(int i=0;i<8;i++) {
            ray(&w,i);
            Band t=read_band(&w,f);
            if(t.lo && (sign(t) || vanish(t)))
                seen|=1u<<limit_compare613(comparison,sign(t));
        }
        if(seen==3) return fail("No limit");
    }
    rewind_pool(saved);
    return s;
}
/* Restrict recursive descent through outer monotone maps. Each layer
   retains bounds and a small table of subsequential intervals. */
/* A phase c/sin(P) or c/cos(P) with c != 0 takes every
   sufficiently large positive and negative value on every turn of
   P. It need not be continuous across turns. Only select it after
   frequency analysis so that unbounded() never relies on continuity
   across its poles. The ray and enclosure passes use only recurrence. */
static E reciprocal_phase(E f,E x) {
    tick();
    int k=op(f);
    E u=left(f);
    if(k==SIN || k==COS) {
        E v=right(u);
        if(op(u)==DIV && op(left(u))==NUM && num(left(u)) &&
           (op(v)==SIN || op(v)==COS) && divergent(left(v),x)) return u;
    } else if((k>=ADD && k<=NEG) || k==ABS || k==LOG || k==SQRT) {
        E phase=reciprocal_phase(u,x);
        return phase || !right(f)?phase:reciprocal_phase(right(f),x);
    }
    return 0;
}

/* A real coefficient which round-trips through a short decimal is
   read in that decimal form for comparing an oscillating base with 1.
   No tolerance is used. Do not modify phases or nested powers. */
static E decimal_base(E f,int depth) {
    int k=op(f);
    if(k==REAL) {
        double y=scalar(f);
        for(int d=1;d<=10000;d*=10) {
            double t=y*d;
            if(!(fabs(t)<=1000000)) break;
            int n=(int)(t+(t<0?-0.5:0.5));
            if((double)n/d==y) return rat(n,d);
        }
    }
    if(!depth || k<ADD || k>MUL) return f;
    E a=decimal_base(left(f),depth-1),b=decimal_base(right(f),depth-1);
    return a==left(f) && b==right(f)?f:node(k,a,b);
}
/* Near a zero of an oscillating denominator, testing constant phases
   can miss narrow peaks. Split H = B(t)+D(t) W(P(t))^q with W either
   sine or cosine. The scalar coefficients must have a nonzero leading
   term of known sign. */
typedef struct { E b,d; int k,q; bool absolute; } Ridge;
static int wave_atom(Wave *w,E f,int *n,bool *absolute) {
    *n=1;
    *absolute=false;
    if(op(f)==ABS) { *absolute=true; f=left(f); }
    if(op(f)==POW && cas_exact_den(right(f))==1) {
        *n=num(right(f)); f=left(f);
        if(*n<=0 || *n>32) return 0;
    }
    if(op(f)==ABS) { *absolute=true; f=left(f); }
    return (op(f)==SIN || op(f)==COS) && left(f)==w->base?op(f):0;
}
static bool split_ridge(Wave *w,E f,Ridge *r,int depth) {
    if(!depth) return false;
    tick();
    int k=op(f);
    if(k<ADD || k>DIV) {
        r->b=z(); r->d=o();
        if(k==NEG) {
            if(!split_ridge(w,left(f),r,depth-1)) return false;
            r->b=node(NEG,r->b,0); r->d=node(NEG,r->d,0);
            return true;
        }
        r->k=wave_atom(w,f,&r->q,&r->absolute);
        return r->k!=0;
    }
    E a=left(f),b=right(f);
    bool reversed=!depends(a,node(SIN,w->base,0)) && !depends(a,node(COS,w->base,0));
    if(reversed && k==DIV) return false;
    if(!split_ridge(w,reversed?b:a,r,depth-1)) return false;
    if(isint(r->b,0) && (k==ADD || (reversed && k==SUB))) r->b=reversed?a:b;
    else r->b=reversed?node(k,a,r->b):node(k,r->b,b);
    if(k==MUL || k==DIV) r->d=node(k,r->d,reversed?a:b);
    else if(reversed && k==SUB) r->d=node(NEG,r->d,0);
    return true;
}
/* Small analytic coefficients can lose several orders to cancellation.
   Only use an actual nonzero leading term, never a truncated zero. */
static int jet_order(Wave *w,E f,int *p) {
    if(depends(f,w->base) || !(contains_kind(f,SIN) || contains_kind(f,COS) ||
       contains_kind(f,EXP) || contains_kind(f,LOG))) return 0;
    extern E cas_limit_lead(E,E,E *,bool);
    int saved=mark(),s=0;
    E n,c=cas_limit_lead(f,w->x,&n,false);
    if(c && op(c)==NUM && num(c) && cas_exact_den(n)==1 &&
       num(n)>=-4096 && num(n)<=4096) {
        *p=num(n); s=num(c)>0?1:-1;
    }
    rewind_pool(saved);
    return s;
}
static __attribute__((noinline)) int signed_order(Wave *w,E f,int *p) {
    Band b=read_band(w,f);
    if(b.lo && sign(b)) { *p=b.p; return sign(b); }
    QFrac q;
    if(!qf_read(f,w->x,&q)) return jet_order(w,f,p);
    if(qp_zero(&q.p)) return 0;
    int i=order(&q.p),j=order(&q.q);
    *p=i-j;
    return (num(q.p.c[i])<0)==(num(q.q.c[j])<0)?1:-1;
}
enum { CROSS=2, TOUCH=3, RAPID=4 };
static __attribute__((noinline)) bool exact_zero(E f,E x) {
    QFrac q;
    return qf_read(f,x,&q) && qp_zero(&q.p);
}
/* On the regular branch |H| is comparable to t^a+t^d V^q. If cancellation
   occurs at an extremum, use the complementary wave as V: near W=1,
   1-W^m is comparable to 1-W^2. For odd signed W only one extremum
   contributes. There the same upper bound and witnesses apply. */
static int valley(Wave *w,E f,int *a,int *d,int *q,int *k) {
    Ridge r;
    if(!split_ridge(w,f,&r,12)) return 0;
    int sd=signed_order(w,r.d,d);
    if(!sd) return 0;
    *k=r.k; *q=r.q;
    if(!(r.q&1) || r.absolute) {
        /* With exp(-Theta(t^-m)) as floor, every fixed power of t
           eventually exceeds the floor. Record its logarithmic order. */
        if(sd>0 && op(r.b)==EXP && signed_order(w,left(r.b),a)<0 && *a<0)
            return RAPID;
        if(isint(r.b,0)) { *a=*d; return sd*TOUCH; }
    }
    int sb=signed_order(w,r.b,a);
    if(!sb) return 0;
    if(sb!=sd || ((r.q&1) && !r.absolute)) {
        E b=node(sb==sd?SUB:ADD,r.b,r.d);
        int n,s=signed_order(w,b,&n);
        if(s==-sb) return CROSS;
        *k=(*k==SIN?COS:SIN); *q=2;
        if(!s) return exact_zero(b,w->x)?sb*TOUCH:0;
        *a=n;
    }
    return sb;
}
typedef struct { E h; int r,c,n[2]; bool weak,root; } Peak;
static bool peak_factors(Wave *w,E f,Peak *p,int s,int depth) {
    if(!depth) return false;
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==MUL || k==DIV)
        return peak_factors(w,a,p,s,depth-1) &&
               peak_factors(w,b,p,k==DIV?-s:s,depth-1);
    if(k==NEG || k==ABS) return peak_factors(w,a,p,s,depth-1);
    if(s<0 && !p->h && (k==SQRT || (k==POW && b==rat(1,2)))) {
        p->h=a; p->r=-s; p->root=true;
        return true;
    }
    if(k==POW && cas_exact_den(b)==1 && num(b) && num(b)>=-32 && num(b)<=32 &&
       s>=-1 && s<=1) return peak_factors(w,a,p,s*num(b),depth-1);
    if(s>0 && (k==SIN || k==COS) && a==w->base) {
        p->n[k-SIN]+=s;
        return true;
    }
    Band m=read_band(w,f);
    int order;
    if((!m.lo || !sign(m)) && jet_order(w,f,&order)) {
        p->c+=order*s;
        return true;
    }
    if(m.lo && (sign(m) || s>0)) {
        p->c+=m.p*s;
        p->weak|=!sign(m);
        return true;
    }
    if(s>=0 || p->h || (k!=ADD && k!=SUB)) return false;
    p->h=f; p->r=-s;
    return true;
}
static __attribute__((noinline)) E damped(Wave *w,E f) {
    int a,d,q,k;
    E u=left(f),v=right(f);
    int kind=op(f);
    if(kind==POW || ((kind==MUL || kind==DIV) && (op(u)==LOG || op(v)==LOG))) {
        /* A strictly positive H has log H = O(1+|log t|), even
           where H approaches zero. Keep the two exponents separate
           when dividing by another logarithm. */
        if(kind==MUL && op(u)!=LOG) { E t=u; u=v; v=t; }
        if(kind!=POW && op(u)!=LOG) return 0;
        int h=valley(w,kind==POW?u:left(u),&a,&d,&q,&k);
        if(h!=1 && h!=TOUCH && h!=RAPID) {
            if(kind!=MUL || op(v)!=LOG) return 0;
            h=valley(w,left(v),&a,&d,&q,&k);
            if(h!=1 && h!=TOUCH && h!=RAPID) return 0;
            v=u;
        }
        if((kind==DIV && op(v)==LOG) || (kind==POW && op(v)==DIV &&
           op(left(v))==NUM && num(left(v)) && op(right(v))==LOG)) {
            Band m=read_band(w,left(kind==DIV?v:right(v)));
            if(!m.lo || sign(m)<=0 || !m.p) return 0;
            if(a>d || h==TOUCH || h==RAPID) return fail("No limit");
            E l=rat(a,m.p);
            return kind==DIV?l:unary(EXP,mul(left(v),l));
        }
        Band m=read_band(w,v);
        int p;
        bool weak=false;
        if(m.lo && sign(m)) p=m.p;
        else if(!jet_order(w,v,&p)) {
            if(!m.lo || kind==DIV) return 0;
            weak=true; p=m.p;
        }
        int power=kind==DIV?-p:p;
        if(power>0) {
            if(h==TOUCH || (h==RAPID && power+a<=0))
                return weak?0:fail("No limit");
            return kind==POW?o():z();
        }
        return 0;
    }
    if(kind!=DIV && kind!=MUL) return 0;
    Peak p={0};
    if(!peak_factors(w,f,&p,1,12) || !p.h) return 0;
    int h=valley(w,p.h,&a,&d,&q,&k);
    if(!h || (p.root && h!=1 && h!=TOUCH && h!=RAPID)) return 0;
    if(p.root) { p.c*=2; p.n[0]*=2; p.n[1]*=2; }
    /* A sign change within the turn forces a zero with both waves
       nonzero. A tangency may instead cancel the numerator exactly. */
    if(h==CROSS) return !p.weak && (p.n[0] || p.n[1] || p.c>p.r*a)?fail("No limit"):0;
    if(h==TOUCH || h==-TOUCH || h==RAPID) {
        if(p.c<=p.r*d)
            return h==RAPID && !p.weak && (p.n[0] || p.n[1])?fail("No limit"):0;
        if(p.n[k-SIN]>=q*p.r) return z();
        return p.weak?0:fail("No limit");
    }
    /* For |C| |V|^n / |H|^r with C=O(t^c), the maximum magnitude
       is bounded by the two scales at a fixed phase and, when a>d,
       at |V|^q ~ t^(a-d). Compare
       both exponents without rounding. At the second scale a moving
       phase really exists by continuity between each pair of extrema.
       A nonzero lower bound there disproves convergence only if an
       independent zero sequence is also certified. */
    int far=p.c-p.r*(a<d?a:d);
    int64_t peak=(int64_t)(p.c-p.r*a)*q;
    if(a>d) peak+=(int64_t)p.n[k-SIN]*(a-d);
    if(far>0 && peak>0) return z();
    if(!p.weak && (p.n[0] || p.n[1] || far>0)) return fail("No limit");
    return 0;
}
static E decide(E f,E x,int depth) {
    if(!depth) return 0;
    if(op(f)==NEG) {
        E v=decide(left(f),x,depth-1);
        return v?neg(v):0;
    }
    if(op(f)==DIV && op(right(f))==EXP) {
        E v=relative(left(f),left(right(f)));
        if(v) f=v;
    } else if(op(f)==DIV && op(left(f))==EXP) {
        E v=relative(right(f),left(left(f)));
        if(v) f=node(DIV,o(),v);
    }
    if(op(f)==MUL && (op(left(f))==TAN || op(right(f))==TAN)) {
        E a=left(f),b=right(f);
        if(op(b)==TAN) { E t=a; a=b; b=t; }
        f=node(DIV,node(MUL,b,node(SIN,left(a),0)),node(COS,left(a),0));
    }
    Wave w={.x=x};
    frequencies(&w,f);
    int kind=op(f);
    E a=left(f);
    if(kind>=SIN && kind<=TAN && (unbounded(w,a) ||
       (op(a)==DIV && divergent(a,x)))) return fail("No limit");
    if(w.base && (contains_kind(f,SIN) || contains_kind(f,COS))) {
        E phase=reciprocal_phase(f,x);
        if(phase) w.base=phase;
    }
    if(!w.base) return 0;
    /* Strictly monotone continuous maps preserve distinct subsequential
       limits. Restrict the real branch of ln and sqrt before descent. */
    if(kind==TANH || kind==ATAN || kind==EXP || kind==LOG || kind==SQRT) {
        bool allow=true;
        if(kind==LOG || kind==SQRT) {
            Band u=read_band(&w,a);
            if(u.lo && sign(u)<0) return fail("Limit domain");
            allow=u.lo && (sign(u)>0 || (kind==SQRT && u.tight && num(u.lo)>=0));
        }
        if(allow) {
            E y=decide(a,x,depth-1);
            if(y && (kind!=LOG || !isint(y,0))) return unary(kind,y);
        }
    }
    /* A positive factor t^p bounded above and below after rescaling
       gives p*ln(t)+O(1). A bounded logarithm contributes zero. */
    if(kind==DIV && op(a)==LOG && op(right(f))==LOG) {
        Band u=read_band(&w,left(a)),v=read_band(&w,left(right(f)));
        if(u.lo && v.lo && sign(u)>0 && sign(v)>0 && v.p) return rat(u.p,v.p);
    }
    if((kind==DIV || kind==MUL) && op(a)==SQRT) {
        Band t=read_band(&w,left(a));
        if(t.lo && sign(t)<0) return fail("Limit domain");
    }
    /* A positive common exponential never changes the sign. If it
       grows without bound, opposite nonzero rays in the remaining
       sum force opposite infinite subsequential limits. */
    if((kind==SUB || kind==ADD) && op(a)==EXP) {
        E ref=left(a);
        if(op(ref)==ADD || op(ref)==SUB) {
            E h=left(ref);
            Band t=read_band(&w,h);
            if(op(ref)==ADD && (!t.lo || t.p>=0)) h=right(ref);
            t=read_band(&w,h);
            if(t.lo && t.p<0 && sign(t)>0) {
                E v=relative(f,h);
                bool pos=false,negate=false;
                Wave r=w;
                for(int i=0;v && i<8;i++) {
                    ray(&r,i);
                    Band y=read_band(&r,v);
                    if(y.lo && y.p<=0) {
                        pos|=sign(y)>0; negate|=sign(y)<0;
                    }
                }
                if(pos && negate) return fail("No limit");
            }
        }
    }
    if(kind==POW && depends(right(f),x)) {
        if(contains_kind(a,REAL)) a=decimal_base(a,10);
        Band u=read_band(&w,a);
        if(u.lo && sign(u)<0) return fail("Limit domain");
        if(u.lo && sign(u)>0 && !u.p) {
            Band b=read_band(&w,right(f));
            if(b.lo && b.p>0) return o();
        }
        E g=node(MUL,right(f),node(LOG,a,0));
        E y=class_limit(w,g);
        if(y) return unary(EXP,y);
    }
    Band all=limit(read_band(&w,f));
    if(all.lo) {
        if(all.p<0) {
            E inf=node(INF,0,0);
            return sign(all)<0?neg(inf):inf;
        }
        if(all.lo==all.hi) return all.lo;
    }
    int mark_ridge=mark();
    E narrow=damped(&w,f);
    if(narrow) return narrow;
    rewind_pool(mark_ridge);
    if(kind==DIV || kind==MUL) {
        E y=class_limit(w,f);
        if(y) return y;
    }
    if(contains_kind(f,SIN) && contains_kind(f,COS)) {
        w.arc=SIN;
        Band a=limit(read_band(&w,f));
        w.arc=COS;
        Band b=limit(read_band(&w,f));
        w.arc=0;
        if(a.lo && !a.p && !b.p && a.lo==a.hi && a.lo==b.lo && a.lo==b.hi) return a.lo;
        if(a.lo && b.lo && a.p<0 && b.p<0 && sign(a)==sign(b)) {
            E inf=node(INF,0,0);
            return sign(a)<0?neg(inf):inf;
        }
    }
    /* A zero of the denominator is not itself a value of the
       quotient. If the denominator is analytic on the punctured
       interval and nonzero somewhere, its zeros are isolated. A
       nonvanishing numerator then makes the quotient arbitrarily
       large near each repeated zero. A finite comparison ray proves
       nonexistence. Opposite signs give such zeros by continuity. */
    bool quotient=op(f)==DIV;
    Band numerator=quotient?read_band(&w,left(f)):unknown();
    Band denominator=quotient?read_band(&w,right(f)):unknown();
    /* A smaller positive term can keep the denominator away from
       zero even when a larger nonnegative term vanishes periodically. */
    if(quotient && numerator.lo && op(right(f))==ADD) {
        Band a=read_band(&w,left(right(f))),b=read_band(&w,right(right(f)));
        if(a.lo && b.lo) for(int j=0;j<2;j++) {
            if(numerator.p>a.p && b.tight &&
               ((sign(a)>0 && num(b.lo)>=0) || (sign(a)<0 && num(b.hi)<=0))) return z();
            Band t=a; a=b; b=t;
        }
    }
    bool safe=numerator.lo && sign(numerator);
    /* With a uniformly nonzero numerator continuity suffices. Even if
       |g| makes a whole interval of zeros, each finite comparison ray
       and zero ray bracket a boundary approached through nonzeros. */
    bool probe=denominator.lo && (safe || !contains_kind(right(f),ABS));
    bool pos=false,negate=false;

    Band prior[8];
    int count=0;
    bool finite=false,pole=false;
    for(int i=0;i<8;i++) {
        ray(&w,i);
        Band b=limit(read_band(&w,f));
        if(probe) {
            Band q=read_band(&w,right(f));
            if(q.lo) {
                if(vanish(q)) {
                    Band u=read_band(&w,left(f));
                    if(u.lo && sign(u)) pole=true;
                }
                if(sign(q)>0) pos=true;
                if(sign(q)<0) negate=true;
            }
        }
        if(!b.lo) continue;
        if(!b.p) finite=true;
        for(int j=0;j<count;j++) if(disjoint(b,prior[j])) return fail("No limit");
        prior[count++]=b;
    }
    if(finite && (pole || (safe && pos && negate))) return fail("No limit");
    if(count && safe && denominator.lo && denominator.tight && numerator.p<denominator.p &&
       (num(denominator.lo)>=0 || num(denominator.hi)<=0)) {
        E inf=node(INF,0,0);
        return (sign(numerator)<0)!=(num(denominator.hi)<=0)?neg(inf):inf;
    }
    return 0;
}
E limit_osc66(E f,E x) {
    if(!contains_kind(f,SIN) && !contains_kind(f,COS) && !contains_kind(f,TAN)) return 0;
    int saved=mark();
    E y=decide(f,x,10);
    if(!y && !contains_kind(f,TAN)) {
        extern E limit_modes67(E,E);
        rewind_pool(saved);
        return limit_modes67(f,x);
    }
    return retain_expr(saved,y);
}
