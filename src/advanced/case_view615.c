/* A read-only projection of a result. Keep the original formula, bound
   indices and specialization recipes in Ans. In particular, never push a
   local test out of a sum, a root descriptor or a matrix element. */
#include "integrate.h"
#ifdef CAS_GIII

/* Bits for less, equal, greater. */
static unsigned mask(E c) {
    static const unsigned char bits[]={2,1,3,4,6,5};
    int k=op(c);
    return k>=EQ && k<=NE?bits[k-EQ]:0;
}
static unsigned reverse(unsigned m) { return (m&2)|((m&1)<<2)|(m>>2); }
static E compare(E a,unsigned m,E b) {
    static const unsigned char kind[]={0,LT,EQ,LE,GT,NE,GE};
    if(!m || m==7) return integer(m==7);
    return node(kind[m],a,b);
}
/* Re-entering a simplified zero must not make a hole disappear. */
static bool total(E f) {
    tick();
    int k=op(f);
    if(k<ADD) return k!=INF;
    if(k==DIV) return op(right(f))==NUM && num(right(f)) && total(left(f));
    if(k==POW) return cas_exact_den(right(f))==1 && num(right(f))>0 && total(left(f));
    if(k==NEG || k==ABS || k==COS || k==SIN || k==EXP) return total(left(f));
    return k<=MUL && total(left(f)) && total(right(f));
}
/* A symbolic substitution may make the two sides identical. Test
   this before entering an inactive branch, without cancelling a
   condition such as log(a)==log(a) outside its own domain. */
double cas_condition_value(E c) {
    unsigned m=mask(c);
    if(m && left(c)==right(c) && !contains_kind(left(c),IMAG) && total(left(c)))
        return (m&2)!=0;
    /* A reciprocal of a large exact power can underflow to zero.
       Preserve proven signs at zero cuts in piecewise conditions. */
    if(m && (isint(left(c),0) || isint(right(c),0))){
        E a=isint(right(c),0)?left(c):right(c);
        if(op(a)>=ADD && numeric(a,0,0)==0 && contains_kind(a,POW)){
            int sign=cas_strict_sign(a);
            if(left(c)!=a) sign=-sign;
            if(sign) return (m&(sign<0?1:4))!=0;
        }
    }
    double value=numeric(c,0,0);
    if(!isfinite(value) && (m==2 || m==5) &&
       contains_kind(c,IMAG) && !contains_kind(c,VAR)) {
        extern int cas_cx_equal718(E,E);
        int equal=cas_cx_equal718(left(c),right(c));
        if(equal>=0) return (m==2)==equal;
    }
    return value;
}
static E condition(E c) {
    unsigned m=mask(c);
    if(!m) return c;
    if(left(c)==right(c) || !contains_kind(c,VAR)) {
        double v=cas_condition_value(c);
        if(isfinite(v)) return integer(v!=0);
    }
    E a=left(c),b=right(c);
    if(op(a)==NUM && op(b)!=NUM) { E t=a;a=b;b=t;m=reverse(m); }
    if(isint(b,0)) for(;;) {
        E u=left(a),n=right(a);
        int k=op(a);
        if(k==NEG) m=reverse(m);
        else if(k==MUL && op(u)==NUM && num(u)) {
            if(num(u)<0) m=reverse(m);
            u=n;
        } else if(k==ABS || (k==POW && cas_exact_den(n)==1 && num(n)>0)) {
            if(k==ABS || num(n)%2==0) m=(m&2)|((m&4)?5:0);
        } else break;
        a=u;
    }
    if((!m || m==7) && !total(a)) return c;
    return compare(a,m,b);
}
static E opposite(E c) { return compare(left(c),7^mask(c),right(c)); }

/* Which of <,=,> against the second cut are still possible? */
static unsigned possible(E c,unsigned m,E t) {
    if(left(c)!=left(t)) return 7;
    E a=right(c),b=right(t);
    if(a==b) return m;
    if(op(a)!=NUM || op(b)!=NUM) return 7;
    extern int risch_cut_compare(E,E);
    return risch_cut_compare(a,b)<0 ? (m&4?7:1) : (m&1?7:4);
}
typedef struct Fact { const struct Fact *prev; E c; bool yes; } Fact;
typedef struct { int work,branches; E pending; } View;
static unsigned range(const Fact *p) {
    return mask(p->c)^(p->yes?0:7);
}
static int known(E t,const Fact *p) {
    if(op(t)==NUM) return num(t)!=0;
    unsigned m=mask(t),r=7;
    for(;p;p=p->prev) {
        if(p->c==t) return p->yes;
        if(m && mask(p->c)) r&=possible(p->c,range(p),t);
    }
    if(m && !(m&r)) return 0;
    if(m && (m&r)==r) return 1;
    return -1;
}

/* A or B, if this is expressible by a single existing comparison. */
static E join_tests(E a,E b) {
    if(left(a)!=left(b)) return 0;
    if(right(a)==right(b)) return compare(left(a),mask(a)|mask(b),right(a));
    if(!(possible(a,mask(a),b)&~mask(b))) return b;
    if(!(possible(b,mask(b),a)&~mask(a))) return a;
    return 0;
}
static E join(E c,E a,E b) {
    if(a==b && (!mask(c) || (total(left(c)) && total(right(c))))) return a;
    if(mask(c)) {
        if(op(a)==PIECE && op(b)!=PIECE) {
            E t=a;a=b;b=t;c=opposite(c);
        }
        while(op(b)==PIECE && mask(left(b))) {
            E d=left(b),u=left(right(b)),v=right(right(b));
            if(a==v) { d=opposite(d);v=u; }
            else if(a!=u) break;
            E h=join_tests(c,d);
            if(!h) break;
            if(isint(h,1)) return a;
            c=h;b=v;
        }
    }
    return node(PIECE,c,node(PAIR,a,b));
}

static bool scalar_op(int k) {
    return (k>=ADD && k<=FACT) || (k>=ERF_FN && k<=ZETA_FN) ||
           k==MAX_FN || k==MIN_FN || k==GAMMA_UPPER || k==GAMMA_STAR || k==PSI720 || k==SUBSCRIPT;
}
static bool exceptional(E a) { return op(a)>=NO_DIAG && op(a)<=NO_SOLUTION; }

/* Only inspect an arm after its test is resolved. If another test is
   needed, restart with that fact in scope. This also synchronizes all
   occurrences of the same test in different parts of the formula. */
static E select_arm(View *s,E f,const Fact *p) {
    tick();
    if(--s->work<0) return 0;
    int k=op(f);
    if(k==VAR) {
        for(const Fact *q=p;q;q=q->prev)
            if(range(q)==2 && left(q->c)==f && op(right(q->c))==NUM) return right(q->c);
    }
    if(k==RAY_VALUE || k==SUM_MOMENT) return select_arm(s,left(f),p);
    if(k!=PIECE && !scalar_op(k)) return f;
    E a=left(f),b=right(f);
    E u=select_arm(s,a,p);
    if(!u) return 0;
    if(k==PIECE) {
        E c=condition(u);
        int yes=known(c,p);
        if(yes<0) { s->pending=c; return 0; }
        return select_arm(s,yes?left(b):right(b),p);
    }
    E v=b?select_arm(s,b,p):0;
    if(b && !v) return 0;
    if(k==ABS && op(u)==VAR) {
        int sign=known(node(LT,u,integer(0)),p);
        if(sign>=0) return sign?neg(u):u;
    }
    if(a==u && b==v) return f;
    if(exceptional(u)) return u;
    if(exceptional(v)) return v;
    /* Do not evaluate poles, factorials, infinities or special functions
       of an unselected arm. Compare guards only in their own scope. */
    if(k==NEG || k==SQRT || k==ABS || (k>=SIN && k<=LOG && isint(u,0)))
        return unary(k,u);
    if(k==POW && isint(u,0) && op(v)==NUM) {
        if(num(v)>0) return u;
        if(num(v)<0) return 0;
    }
    if(k<ADD || k>POW || cas_hold_op(k,u,v) ||
       (k==DIV && isint(v,0)) || (k==POW && !isint(v,2) && !isint(v,1)))
        return node(k,u,v);
    if(k==DIV && (u==v || isint(u,0)) && op(v)!=NUM &&
       known(node(NE,v,integer(0)),p)!=1) return 0;
    E y=binary(k,u,v);
    if(op(y)==NUM && (!total(u) || !total(v))) {
        /* x*(1/x) is safe only if the selected domain excludes zero. */
        E q=op(u)==DIV?u:v;
        if(k!=MUL || op(q)!=DIV || !total(left(q)) ||
           known(node(NE,right(q),integer(0)),p)!=1) return 0;
    }
    return y;
}

static E cases(View *s,E f,const Fact *p) {
    s->pending=0;
    E y=select_arm(s,f,p),c=s->pending;
    if(y || !c) return y;
    if(--s->branches<0 || scratch_available()<2048) return 0;
    Fact q={p,c,true};
    E a=cases(s,f,&q);
    q.yes=false;
    E b=a?cases(s,f,&q):0;
    return b?join(c,a,b):0;
}
E cas_case_view(E f) {
    if(scratch_available()<4096 || !contains_kind(f,PIECE)) return f;
    if(op(f)==LIST) {
        int n=length(f);
        if(n>64) return f;
        int mem=scratch_mark();
        E *items=scratch(n*sizeof *items),p=f;
        for(int j=0;j<n;j++,p=right(p)) items[j]=cas_case_view(left(p));
        E y=list(items,n);
        scratch_release(mem);
        return y;
    }
    View s={4096,24,0};
    int saved=mark();
    E y=cases(&s,f,NULL);
    if(!y) { rewind_pool(saved); return f; }
    return y;
}
#endif
