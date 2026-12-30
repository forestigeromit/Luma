/* Exponential strata below an angular extension. At the bottom
   t=exp(P), P in Q(x), with the DP independent over constants.
   Above this, each P is a sum of nontrivial Laurent characters of
   the preceding stratum. A logarithmic derivative in a Laurent
   field has degree <=0 in every monomial ordering. Every nonzero
   linear combination of the new DP has positive degree in some
   ordering, so no exponential relation exists (differentiate a
   shortest relation). At the bottom use the poles of dP instead.
   Real log or atan primitives over Q(x) do not change the bottom
   argument: compare leading terms down through the primitive field.
   At the last step retain the characters for the angular solver. */
#include "angle_field.h"

enum { COUNT=4, LIMIT=5 };
typedef struct {
    Field p[COUNT];
    E v[COUNT],x,coeff;
    int d[COUNT],n,top;
} Layers;
static int height(E f) {
    tick();
    int k=op(f);
    if(k<ADD) return 0;
    int a=height(left(f)),b=right(f)?height(right(f)):0;
    return (a>b?a:b)+(k==EXP);
}

/* Check homogeneity in each variable of the immediate lower
   stratum. No Laurent constant term may survive when the angular
   solver decides which characters have nonconstant exponents. */
enum { UNDEFINED=1024 };
static int degree(E f,E t) {
    tick();
    if(f==t) return 1;
    int k=op(f);
    if(k<ADD) return 0;
    if(k>NEG) return UNDEFINED;
    int a=degree(left(f),t);
    if(k==NEG || a==UNDEFINED) return a;
    E v=right(f);
    if(k==POW) {
        if(cas_exact_den(v)!=1 || num(v)>31 || num(v)<-31) return UNDEFINED;
        a*=num(v);
    } else {
        int b=degree(v,t);
        if(b==UNDEFINED) return b;
        if(k==ADD || k==SUB) return a==b?a:UNDEFINED;
        a+=k==MUL?b:-b;
    }
    return a>31 || a< -31?UNDEFINED:a;
}
/* A polynomial in the last stratum with no constant term works
   too. Check support without expanding powers or large products. */
enum { INDEPENDENT, VANISHES, OTHER, INVALID };
static int support(const Layers *s,E f,int d) {
    tick();
    int k=op(f);
    if(k<ADD) {
        for(int i=0;i<s->n;i++)
            if(s->d[i]==d && f==s->p[i].t) return VANISHES;
        return INDEPENDENT;
    }
    int a=support(s,left(f),d);
    if(k==NEG || a==INVALID) return a;
    if(k==POW) return a==INDEPENDENT || num(right(f))>0?a:INVALID;
    int b=support(s,right(f),d);
    if(b==INVALID) return INVALID;
    if(k==DIV) return b==INDEPENDENT?a:INVALID;
    if(a==b) return a;
    return k==MUL && (a==VANISHES || b==VANISHES)?VANISHES:OTHER;
}
static bool character(const Layers *s,E f,int d) {
    if(support(s,f,d)==VANISHES) return true;
    bool used=false;
    for(int i=0;i<s->n;i++) if(s->d[i]==d) {
        int n=degree(f,s->p[i].t);
        if(n==UNDEFINED) return false;
        if(n) used=true;
    }
    return used;
}

static E encode(Layers *s,E f,bool exponent);
static E exponential(Layers *s,E f,int m) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==NEG) return exponential(s,a,-m);
    if(k==MUL && cas_exact_den(a)==1 && num(a) &&
       num(a)>=-31 && num(a)<=31 && m>=-31 && m<=31)
        return exponential(s,b,m*num(a));
    if((k==ADD || k==SUB) && (height(f) || (depends(a,s->x) && depends(b,s->x)))) {
        E u=exponential(s,a,m),v=exponential(s,b,k==ADD?m:-m);
        return u && v?node(MUL,u,v):0;
    }
    int d=height(f)+1;
    E v=encode(s,f,true);
    if(!v || (d>1 && !character(s,v,d-1))) return 0;
    if(d==s->top) return node(EXP,m==1?v:node(MUL,integer(m),v),0);
    if(m>31 || m< -31) return 0;
    int i=0;
    for(;i<s->n;i++) if(s->v[i]==v) break;
    if(i==COUNT) return 0;
    if(i==s->n) {
        s->d[i]=d; s->v[i]=v;
        s->p[i].x=s->x;
        s->p[i].t=var('A'+i);
        s->p[i].exp=true;
        s->n++;
    }
    E y=s->p[i].t;
    return m==1?y:node(POW,y,integer(m));
}
static E encode(Layers *s,E f,bool exponent) {
    tick();
    int k=op(f);
    if(f==s->x || k==NUM || (!exponent && k==PI)) return f;
    if(k==EXP) return exponential(s,left(f),1);
    if(!exponent && (k==LOG || k==ATAN)) {
        if(height(f)) return 0;
        s->coeff=s->coeff?node(ADD,s->coeff,f):f;
        return f;
    }
    if(k==POW && (cas_exact_den(right(f))!=1)) return 0;
    if((k<ADD || k>NEG) && (exponent || !((k>=SIN && k<=TAN) ||
        (k>=SINH && k<=TANH)))) return 0;
    E a=encode(s,left(f),exponent),b=right(f);
    if(!a) return 0;
    if(b && !(b=encode(s,b,exponent))) return 0;
    return node(k,a,b);
}

/* Verify each stratum before adjoining it. A full-rank
   specialization over Q proves independence; otherwise decline. */
static bool attach(Layers *s,Field *k,int d) {
    int n=0;
    for(int i=0;i<s->n;i++) if(s->d[i]==d) {
        E v=field_value(k,s->v[i]);
        if(k->bad) return false;
        s->p[i].h=field_diff(k,v);
        if(k->bad || isint(s->p[i].h,0)) return false;
        n++;
    }
    if(!n) return false;
    if(n>1) {
        int mem=scratch_mark(),saved=mark(),j=0;
        QFrac *qs=scratch_try(n*sizeof *qs);
        if(!qs) return false;
        for(int i=0;i<s->n;i++) if(s->d[i]==d) {
            E h=angle_specialize(k,s->p[i].h,s->x);
            if(!qf_read(h,s->x,qs+j++)) return false;
        }
        bool ok=angle_full_rank(qs,n);
        cas_rewind(mem,saved);
        if(!ok) return false;
    }
    for(int i=0;i<s->n;i++) if(s->d[i]==d) {
        s->p[i].lower=k->lower;
        k->lower=s->p+i;
    }
    return true;
}
E angle_iterated(E f,E x,E lo,E hi,bool *proved) {
    int top=height(f);
    if(top<2 || top>LIMIT) return 0;
    Layers *s=scratch_try(sizeof *s);
    if(!s) return 0;
    s->top=top; s->x=x;
    E g=encode(s,f,false);
    if(!g || !s->n) return 0;
    AngleField *a;
    if(s->coeff) {
        a=angle_field(s->coeff,x,lo,hi);
        if(!a || a->c.depth) return 0;
    } else {
        a=scratch_try(sizeof *a);
        if(!a) return 0;
        a->c.x=a->k.x=x;
        a->c.n=1;
        if(!rad_open(&a->c,NULL,0,lo,hi)) return 0;
    }
    for(int d=1;d<top;d++) if(!attach(s,&a->k,d)) return 0;
    for(int j=0;j<s->n;j++) if(s->d[j]==top-1) a->high++;
    int mem=scratch_mark();
    E y=angle_extended(g,x,lo,hi,proved,a);
    scratch_release(mem);
    if(!y) return 0;
    for(int j=s->n-1;j>=0;j--)
        y=cas_guarded_subst(y,s->p[j].t,node(EXP,s->v[j],0));
    return y;
}
