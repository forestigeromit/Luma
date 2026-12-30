/* Collect a scalar sum without distributing products over sums.
   Monomials are sorted multisets of interned expression handles.
   Numerator and denominator powers occupy separate slots: reducing
   x^3/x^2 to x would introduce a value at the original pole. */
#include "integrate.h"

typedef struct { E base; int power; } Factor;
typedef struct {
    E original,coefficient;
    uint16_t start,count,group;
    bool subtract,merged,keep,packed;
} Term;
typedef struct {
    Factor *f;
    Term *t;
    int factors,terms;
    bool changed;
} Sum;

static bool exact(E a){return op(a)==NUM || op(a)==WIDE;}
static bool negative(E a){return op(a)==NUM?num(a)<0:num64(a)<0;}

/* A complete cancellation is stronger than collecting coefficients.
   Only discard total real expressions. Unsupported domains are kept,
   including a pole in an argument such as sin(1/x). */
static bool total(E a,int depth)
{
    if(depth>30) return false;
    tick();
    int k=op(a);
    if(k==VAR || k==NUM || k==WIDE || k==PI || k==EULER || k==IMAG || k==EULERG)
        return true;
    E l=left(a),r=right(a);
    if(k==ADD || k==SUB || k==MUL)
        return total(l,depth+1) && total(r,depth+1);
    if(k==DIV) return exact(r) && !isint(r,0) && total(l,depth+1);
    if(k==POW) return cas_exact_den(r)==1 && num(r)>0 && total(l,depth+1);
    if((k==ATAN || k==TANH) && contains_kind(l,IMAG)) return false;
    if(k==NEG || k==ABS || k==SIN || k==COS || k==ATAN || k==SINH ||
       k==COSH || k==TANH || k==EXP || k==RE_FN || k==IM_FN || k==CONJ_FN)
        return total(l,depth+1);
    return false;
}

static bool droppable(const Sum *s,const Term *t)
{
    for(int i=0;i<t->count;i++){
        const Factor *p=s->f+t->start+i;
        if(p->power<0 || !total(p->base,0)) return false;
    }
    return true;
}

static int key(E a)
{
    /* Letter order is stable even when the user has assigned other
       variables earlier. More complicated factors keep their intern order. */
    return op(a)==VAR?letter(a):256+a;
}

static bool insert(Sum *s,Term *t,E a,int e)
{
    if(!s->f) return ++s->factors<=768;
    Factor *p=s->f+t->start;
    int j=t->count;
    while(j){
        Factor prev=p[j-1];
        if((prev.power<0)==(e<0)){
            if(prev.base==a){
                /* Do not turn two real square roots into their radicand
                   or compose powers with unverified branch conditions. */
                if(op(a)==SQRT || op(a)==POW) return false;
                if(__builtin_add_overflow(prev.power,e,&p[j-1].power) ||
                   p[j-1].power==INT32_MIN) return false;
                t->merged=true;
                return true;
            }
            if(key(prev.base)<key(a)) break;
        } else if(e<0) break;
        j--;
    }
    memmove(p+j+1,p+j,(t->count-j)*sizeof *p);
    p[j]=(Factor){a,e};
    t->count++;
    s->factors++;
    return true;
}

/* Count first, then allocate just the actual input size. The left
   spine of an ordinary chain of products does not consume stack. */
static bool factors(Sum *s,Term *t,E f,int exponent,int depth)
{
    if(depth>26) return false;
    for(;;){
        tick();
        int k=op(f);
        E a=left(f),b=right(f);
        if(k==NEG){
            if(t && exponent%2) t->coefficient=neg(t->coefficient);
            f=a;
            continue;
        }
        if(k==MUL || (k==DIV && exponent>0)){
            if(t && (exponent>1 || exponent< -1)) t->packed=true;
            if(!factors(s,t,b,k==DIV?-exponent:exponent,depth+1)) return false;
            f=a;
            continue;
        }
        if(k==POW && cas_exact_den(b)==1 && num(b) && (num(b)>0 || exponent>0)){
            if(__builtin_mul_overflow(exponent,num(b),&exponent) ||
               exponent==INT32_MIN) return false;
            f=a;
            continue;
        }
        if(t && k==REAL) t->keep=true;
        if(exact(f)){
            if(!t) return true;
            if(exponent<0 && isint(f,0)) return false;
            int n=exponent<0?-exponent:exponent;
            if(n>62) return false;
            E v=n==1?f:power(f,integer(n));
            if(!exact(v)) return false;
            t->coefficient=binary(exponent<0?DIV:MUL,t->coefficient,v);
            return exact(t->coefficient);
        }
        /* A variable divisor inside another divisor must stay below
           the fraction bar. Keep that whole inner division as an atom. */
        return insert(s,t,f,exponent);
    }
}

/* Visit right branches first and fill the term array backwards,
   preserving the order of first appearance in the user's expression. */
static bool terms(Sum *s,E f,bool minus,int depth)
{
    if(depth>26) return false;
    for(;;){
        tick();
        int k=op(f);
        if(k==NEG){minus=!minus;f=left(f);continue;}
        if(k==ADD || k==SUB){
            if(!terms(s,right(f),minus!=(k==SUB),depth+1)) return false;
            f=left(f);continue;
        }
        Term *t=NULL;
        if(s->t){
            t=s->t+--s->terms;
            t->original=f;
            t->subtract=minus;
            t->coefficient=integer(minus?-1:1);
            t->start=s->factors;
        } else if(++s->terms>384) return false;
        return factors(s,t,f,1,0);
    }
}

/* A common power may be removed only if the original denominator
   still has a strictly positive power of that very base afterwards.
   Thus x/x^3 can join 1/x^2, whereas x/x must keep its pole. */
static void partial(Sum *s,Term *t)
{
    Factor *p=s->f+t->start;
    int j=0;
    while(j<t->count && p[j].power>0) j++;
    int end=j;
    if(!end || end==t->count) return;
    int kept=0;
    for(int i=0;i<end;i++){
        while(j<t->count && key(p[j].base)<key(p[i].base)) j++;
        if(j<t->count && p[j].base==p[i].base && p[j].power+p[i].power<0){
            p[j].power+=p[i].power;
            t->merged=true;
        } else p[kept++]=p[i];
    }
    if(kept<end){
        memmove(p+kept,p+end,(t->count-end)*sizeof *p);
        t->count-=end-kept;
    }
}

static bool alike(const Sum *s,const Term *a,const Term *b)
{
    if(a->count!=b->count) return false;
    for(int j=0;j<a->count;j++){
        const Factor *u=s->f+a->start+j,*v=s->f+b->start+j;
        if(u->base!=v->base || u->power!=v->power) return false;
    }
    return true;
}

static bool combine(Sum *s)
{
    for(int i=0;i<s->terms;i++) partial(s,s->t+i);
    for(int i=0;i<s->terms;i++){
        Term *t=s->t+i;
        if(t->group) continue;
        t->group=i+1;
        if(t->keep) continue;
        E value=t->coefficient;
        for(int j=i+1;j<s->terms;j++){
            tick();
            Term *u=s->t+j;
            if(u->group || u->keep || !alike(s,t,u)) continue;
            u->group=i+1;
            value=add(value,u->coefficient);
            if(!exact(value)) return false;
            t->merged=true;
        }
        if(isint(value,0) && !droppable(s,t)){
            t->keep=true;
            continue;
        }
        t->coefficient=value;
        if(t->merged) s->changed=true;
    }
    return s->changed;
}

static E times(E a,E b)
{
    if(isint(a,1)) return b;
    if(isint(b,1)) return a;
    if(isint(a,-1)) return neg(b);
    return node(MUL,a,b);
}

/* Keep an input (x*y*z)^n compact when collecting its coefficient.
   Do not distribute over additive factors at any stage. */
static E product(E start,const Factor *p,int count,bool packed)
{
    if(!count) return start;
    int common=packed && count>1?p[0].power:1;
    if(common==-1) common=1;
    for(int j=1;common!=1 && j<count;j++) if(p[j].power!=common) common=1;
    E value=common==1?start:integer(1);
    for(int j=0;j<count;j++){
        int n=common==1?(p[j].power>0?p[j].power:-p[j].power):1;
        value=times(value,n==1?p[j].base:node(POW,p[j].base,integer(n)));
    }
    if(common==1) return value;
    return times(start,node(POW,value,integer(common>0?common:-common)));
}

static E rebuild(const Sum *s)
{
    E sum=0;
    for(int i=0;i<s->terms;i++){
        const Term *t=s->t+i,*leader=s->t+t->group-1;
        E value=t->original;
        bool minus=t->subtract;
        if(!leader->keep && leader->merged){
            if(leader!=t || isint(t->coefficient,0)) continue;
            E c=t->coefficient;
            minus=negative(c);
            if(minus) c=neg(c);
            E top=c,bottom=integer(1);
            if(t->count && cas_exact_den(c)>1 &&
               (num(c)==1 || s->f[t->start+t->count-1].power<0)){
                top=integer(num(c));bottom=integer(den(c));
            }
            if(!sum && minus && t->count){top=neg(top);minus=false;}
            const Factor *p=s->f+t->start;
            int h=0;
            while(h<t->count && p[h].power>0) h++;
            top=product(top,p,h,t->packed);
            bottom=product(bottom,p+h,t->count-h,t->packed);
            value=isint(bottom,1)?top:node(DIV,top,bottom);
        }
        if((exact(value) && negative(value)) || op(value)==NEG){
            value=neg(value);minus=!minus;
        }
        /* Raw constructors here avoid a second implicit cancellation
           of a different group that still carries a domain restriction. */
        extern E cas_group_sum71(E);
        sum=sum?node(minus?SUB:ADD,cas_group_sum71(sum),value):minus?neg(value):value;
    }
    return sum?sum:integer(0);
}

E cas_simple_terms710(E f)
{
    int k=op(f);
    if(k<ADD || k>NEG || k==POW || cas_has_signal(f) || contains_kind(f,LIST) ||
       contains_kind(f,INF)) return f;
    Sum s={0};
    if(!terms(&s,f,false,0)) return f;
    int count=s.terms;
    size_t bytes=count*sizeof(Term)+s.factors*sizeof(Factor);
    if(bytes+2048>scratch_available()) return f;
    CasCheckpoint base=cas_checkpoint();
    s.f=scratch_try(bytes);
    if(!s.f) return f;
    s.t=(Term *)(s.f+s.factors);
    s.factors=0;
    E result=0;
    if(terms(&s,f,false,0)){
        s.terms=count;
        if(combine(&s)) result=rebuild(&s);
    }
    scratch_release(base.mem);
    if(result && result!=f) return retain_expr(base.pool,result);
    rewind_pool(base.pool);
    return f;
}
