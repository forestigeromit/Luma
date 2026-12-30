#include "functions67.h"
#include "integrate.h"
#include "guard62.h"
#ifdef CAS_GIII
/* A definition is one private pool root: PAIR(ordered names, body).
   The body is already evaluated in its defining environment. Each name
   is a VAR, or PAIR(written name, private name) only on a collision.
   This layout is compacted and rolled back with ordinary expressions. */
static char lower(char c) { return c>='A' && c<='Z'?c+32:c; }
static bool alpha(char c) { c=lower(c); return c>='a' && c<='z'; }
static const char *skip(const char *s) {
    while(*s==' ' || *s=='\t' || *s=='\r' || *s=='\n') s++;
    return s;
}
static uint32_t bit(char c) { return 1u<<(c-'a'); }
static E internal(E p) { return op(p)==PAIR?right(p):p; }

/* Include recipe labels and bound indices when reserving fresh letters.
   A matrix can be longer than the machine stack, so walk list tails. */
static uint32_t names_in(E f,bool free_only) {
    uint32_t mask=0;
    while(op(f)>=ADD) {
        tick();
        E a=left(f),b=right(f);
        if(free_only) {
            /* Match depends(): ignore recipes and bound summation indices,
               but not free occurrences of an index in either limit. */
            int k=op(f);
            if(k==ALG_ROOT) return mask;
            if(k==SUM_MOMENT || k==RAY_VALUE) { f=a; continue; }
            if(k==FINITE_SUM || k==FINITE_PRODUCT) {
                uint32_t body=names_in(a,true);
                char c=letter(left(b));
                if(alpha(c)) body&=~bit(lower(c));
                mask|=body;
                f=right(b);
                continue;
            }
        }
        if(a!=b) mask|=names_in(a,free_only);
        f=b;
    }
    if(op(f)==VAR && alpha(letter(f))) mask|=bit(lower(letter(f)));
    return mask;
}
static uint32_t letters(E f) { return names_in(f,false); }

uint32_t cas_binding_letters(E f,bool function) {
    uint32_t m=names_in(cas_plain(function?right(f):f),true);
    if(function) for(E p=left(f);p;p=right(p))
        m&=~bit(letter(internal(left(p))));
    return m;
}
static E fresh(uint32_t *used) {
    for(char c='a';c<='z';c++) if(c!='i' && c!='e' && !(*used&bit(c))) {
        E v=var(c);
        if(lookup(c)!=v) continue;
        *used|=bit(c);
        return v;
    }
    return fail("No free parameter");
}

/* y:=x followed by f(x):=x+y must keep the x stored in y free.
   Scan only referenced slots. Other bindings need no extra aliases. */
static uint32_t captured(const char *s,uint32_t formal,uint32_t *used) {
    uint32_t saved=0,seen=0;
    bool ans=false;
    while(*s) {
        if(!alpha(*s)) { s++; continue; }
        const char *p=s;
        while(alpha(*s)) s++;
        if(s-p==3 && lower(p[0])=='a' && lower(p[1])=='n' && lower(p[2])=='s') {
            if(!ans && !cas_graph_get(0)) saved|=letters(cas_input_slot(0));
            ans=true;
            continue;
        }
        if(s-p!=1 || cas_letter_constant(*p)) continue;
        char c=lower(*p);
        uint32_t key=bit(c);
        *used|=key;
        if((formal|seen)&key || cas_graph_get(c)) continue;
        seen|=key;
        E def=cas_function_get(c);
        if(!def) saved|=letters(cas_input_slot(c));
        else {
            uint32_t free=letters(right(def));
            for(E t=left(def);t;t=right(t)) free&=~bit(letter(internal(left(t))));
            saved|=free;
        }
    }
    *used|=saved;
    return saved&formal;
}
uint32_t cas_referenced_letters(const char *s) {
    uint32_t used=0;
    captured(s,0,&used);
    return used;
}
const char *cas_function_header(const char *s,int *slot,E *params,uint32_t *mask) {
    const char *name=skip(s);
    if(!alpha(*name)) return NULL;
    const char *open=skip(name+1);
    if(*open!='(') return NULL;
    /* Ordinary f(x), including implicit multiplication, must not be
       mistaken for a definition when its arguments contain expressions. */
    const char *p=open;
    int depth=1;
    while(depth) {
        if(!*++p) return NULL;
        if(*p=='(') depth++;
        if(*p==')') depth--;
    }
    const char *op=skip(p+1);
    if(*op!=':' || *skip(op+1)!='=') return NULL;
    if(cas_letter_constant(*name)) fail("Reserved e,i");
    const char *rhs=skip(skip(op+1)+1);
    E names[CAS_FORMALS];
    int n=0;
    uint32_t bits=0;
    p=skip(open+1);
    for(;;) {
        if(!alpha(*p)) fail("Need parameter name");
        if(cas_letter_constant(*p)) fail("Reserved e,i");
        char c=lower(*p);
        if(bits&bit(c)) fail("Repeated parameter");
        bits|=bit(c);
        names[n++]=var(c);
        p=skip(p+1);
        if(*p==')') break;
        if(*p!=',') fail("Need parameter name");
        p=skip(p+1);
    }
    if(!*rhs) fail("Expected expression");
    uint32_t used=bits|bit(lower(*name));
    uint32_t conflicts=captured(rhs,bits,&used);
    for(int i=0;i<n;i++) if(conflicts&bit(letter(names[i])))
        names[i]=node(PAIR,names[i],fresh(&used));
    *params=list(names,n);
    *slot=lower(*name)-'a';
    *mask=bits;
    return rhs;
}
E cas_function_formal(E params,char c) {
    for(E t=params;t;t=right(t)) {
        E p=left(t);
        if(letter(op(p)==PAIR?left(p):p)==c) return internal(p);
    }
    return fail("Need parameter name");
}
E cas_function_make(E params,E body) { return node(PAIR,params,body); }
E cas_function_body(E def) { return right(def); }

typedef struct {
    E name[CAS_FORMALS],*args;
    int n;
} Call;

/* Held sums, algebraic roots and guarded parameter specializations have
   their own binder and replay rules. Before using at(), rename any later
   formals that occur in earlier arguments. A swap must not become a copy. */
static __attribute__((noinline)) E special(const Call *c,E body,bool guarded) {
    uint32_t seen=0,used=letters(body),conflicts=0;
    E name[CAS_FORMALS];
    for(int i=0;i<c->n;i++) {
        name[i]=c->name[i];
        uint32_t key=bit(letter(name[i]));
        if(seen&key) conflicts|=key;
        used|=key;
        seen|=letters(c->args[i]);
    }
    used|=seen;
    for(int i=0;i<c->n;i++) if(conflicts&bit(letter(name[i]))) {
        E alias=fresh(&used);
        body=cas_guard_at(body,name[i],alias);
        name[i]=alias;
    }
    int saved=mark();
    for(int i=0;i<c->n;i++) {
        E arg=cas_plain(c->args[i]);
        if(body==name[i]) return c->args[i];
        if(arg!=name[i]) body=guarded && op(body)!=PAIR
            ?cas_guarded_subst(body,name[i],arg):cas_guard_at(body,name[i],arg);
        if(mark()-saved>96) body=retain_expr(saved,body);
    }
    return body;
}

/* Rebuild each parent only after both children have received their
   arguments. In particular A*B must not first turn into a matrix times
   the still-symbolic scalar B. A selected piece visits only its live arm. */
static E apply(const Call *c,E f,bool guarded) {
    tick();
    int k=op(f);
    if(k==VAR) for(int i=0;i<c->n;i++) if(c->name[i]==f) return c->args[i];
    if(k<ADD || k==SOLUTION_TABLE) return f;
    if(k==LIST) {
        int mem=scratch_mark(),n=length(f);
        E *items=scratch(n*sizeof(E));
        for(int i=0;i<n;i++,f=right(f)) items[i]=apply(c,left(f),guarded);
        E y=cas_guard_list(items,n);
        scratch_release(mem);
        return y;
    }
    E a=left(f),b=right(f);
    if(k==PIECE) {
        E test=apply(c,a,guarded);
        double d=numeric(cas_plain(test),0,0);
        if(isfinite(d) && op(test)!=PAIR)
            return apply(c,d?left(b):right(b),guarded);
        E yes=apply(c,left(b),true),no=apply(c,right(b),true);
        return cas_guard_piece(test,yes,no);
    }
    if(k==SUBSCRIPT) {
        E index=apply(c,b,guarded);
        if(op(a)==LIST && op(index)!=PAIR) {
            E child=cas_pick(a,index,guarded);
            if(op(child)!=SUBSCRIPT || left(child)!=a) return apply(c,child,guarded);
        }
        E data=apply(c,a,guarded || op(a)==LIST);
        return cas_guard_pick(data,index,guarded);
    }
    if(k>FACT && (k<ERF_FN || k>ZETA_FN) && k!=MIN_FN && k!=MAX_FN && k!=GAMMA_UPPER && k!=GAMMA_STAR && k!=PSI720) return special(c,f,guarded);
    E u=apply(c,a,guarded),v=b?apply(c,b,guarded):0;
    E p=cas_plain(u),q=cas_plain(v),value;
    /* A yet-symbolic denominator may vanish in a nested call, in a
       plot, or at the point at which the derivative is requested. */
    if((k==DIV && op(p)!=LIST && op(q)!=LIST && contains_kind(q,VAR)) ||
       (k==POW && op(p)!=LIST && cas_exact_num(q)<0 && contains_kind(p,VAR)) ||
       (guarded && (k==DIV || k==POW || k==SQRT || op(p)==LIST || op(q)==LIST ||
                    cas_hold_op(k,p,q)))) value=node(k,p,q);
    else value=b?binary(k,p,q):unary(k,p);
    return cas_guard_op(k,u,v,value);
}
E cas_function_call(E def,E *args,int n,bool guarded) {
    E params=left(def);
    if(n<=0 || n>CAS_FORMALS || n!=length(params)) return fail("Function arguments");
    Call c={.args=args,.n=n};
    for(int i=0;i<n;i++,params=right(params)) c.name[i]=internal(left(params));
    return apply(&c,right(def),guarded);
}
#endif
