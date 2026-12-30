/* Local zeta limits (DLMF 25.2, 25.4, 25.6).
   For t -> 0+ keep a short expansion in q^(1/t) t^p, q>0 rational.
   A null coefficient means an O bound, never an exact zero. Beyond
   such a term no cancellation, inversion or sign decision is allowed. */
#include "integrate.h"
#define O integer(1)
#define Z integer(0)
enum { NTERM=9 };
typedef struct { E q,c; int16_t p; } Term;
typedef struct { int n; Term v[NTERM]; } Jet;
typedef struct { E x,at; int direction,scale,retry,budget; bool outside,logscale; } Local;
static Term term(E c) { return (Term){O,c,0}; }
static int compare(Term a,Term b) {
    int64_t u=(int64_t)num(a.q)*den(b.q),v=(int64_t)num(b.q)*den(a.q);
    return u==v?b.p-a.p:u>v?1:-1;
}
static int signof(E f) {
    int k=op(f);
    if(!f || isint(f,0)) return 0;
    if(k==NUM || k==WIDE) return num64(f)>0?1:-1;
    if(k==EULERG || k==PI || k==EULER || k==EXP) return 1;
    E a=left(f),b=right(f);
    if(k==ZETA_FN && cas_exact_num(a)>0) return num(a)>den(a)?1:num(a)<den(a)?-1:0;
    if(k==LOG && op(a)==MUL && isint(left(a),2) && op(right(a))==PI) return 1;
    /* For integer n>=2, ln(ln n) changes sign strictly between
       n=2 and n=3. This also certifies nonzero denominators. */
    if(k==LOG && op(a)==LOG && op(left(a))==NUM &&
       den(left(a))==1 && num(left(a))>=2) return isint(left(a),2)?-1:1;
    if(k==NEG) return -signof(a);
    if(k==MUL || k==DIV) return signof(a)*signof(b);
    if(k==POW && cas_exact_den(b)==1) {
        int s=signof(a);
        return num(b)%2?s:s*s;
    }
    return cas_strict_sign(f);
}
static bool push(Jet *u,Term a) {
    if(cas_exact_num(a.q)<=0 || (a.c && contains_kind(a.c,REAL))) return false;
    if(isint(a.c,0)) return true;
    int i=0;
    while(i<u->n && compare(u->v[i],a)>0) {
        if(!u->v[i].c) return true;
        i++;
    }
    if(i<u->n && !compare(u->v[i],a)) {
        E old=u->v[i].c;
        if(!a.c || !old) { u->v[i].c=0;u->n=i+1;return true; }
        E y=add(old,a.c);
        if(contains_kind(y,REAL)) return false;
        if(isint(y,0)) {
            --u->n;
            memmove(u->v+i,u->v+i+1,sizeof a*(u->n-i));
        } else u->v[i].c=y;
        return true;
    }
    if(i==NTERM) return true; /* last slot is always an O bound */
    if(u->n<NTERM) u->n++;
    memmove(u->v+i+1,u->v+i,sizeof a*(u->n-i-1));
    u->v[i]=a;
    if(!a.c) u->n=i+1;
    if(u->n==NTERM) u->v[NTERM-1].c=0;
    return true;
}
static bool mix(Jet *a,const Jet *b,int sign) {
    for(int i=0;i<b->n;i++) {
        Term t=b->v[i];
        if(sign<0 && t.c) t.c=neg(t.c);
        if(!push(a,t)) return false;
    }
    return true;
}
static bool pair(Term *r,Term a,Term b,bool inverse) {
    int p=a.p+(inverse?-b.p:b.p);
    if(p>4096 || p< -4096) return false;
    r->p=p;
    r->q=inverse?divide(a.q,b.q):mul(a.q,b.q);
    if(cas_exact_num(r->q)<=0) return false;
    r->c=a.c && b.c?(inverse?divide(a.c,b.c):mul(a.c,b.c)):0;
    return !r->c || !contains_kind(r->c,REAL);
}
static bool product(Jet *v,const Jet *a,const Jet *b) {
    v->n=0;
    for(int i=0;i<a->n;i++) for(int j=0;j<b->n;j++) {
        Term t;
        if(!pair(&t,a->v[i],b->v[j],false) || !push(v,t)) return false;
    }
    return true;
}
/* Long division of series. Remove the leading dividend term by
   construction, not by relying on a syntactic (a/b)*b cancellation. */
static bool quotient(Jet *v,const Jet *a,const Jet *b) {
    if(!b->n || !signof(b->v[0].c)) return false;
    Jet w=*a;
    v->n=0;
    while(w.n && v->n<NTERM) {
        tick();
        Term q;
        if(!pair(&q,w.v[0],b->v[0],true) || !push(v,q)) return false;
        if(!q.c || v->n==NTERM) break;
        w.n--;memmove(w.v,w.v+1,sizeof q*w.n);
        for(int i=1;i<b->n;i++) {
            Term t;
            if(!pair(&t,q,b->v[i],false)) return false;
            if(t.c) t.c=neg(t.c);
            if(!push(&w,t)) return false;
        }
    }
    return true;
}
static bool constant(Jet *v,E c) {
    v->n=0;
    return push(v,term(c));
}
static __attribute__((noinline)) bool integer_power(Jet *v,const Jet *a,int n) {
    if(n< -32 || n>32 || (!n && (!a->n || !signof(a->v[0].c)))) return false;
    Jet b=*a,u;
    constant(v,O);
    if(n<0) {
        if(!quotient(&b,v,a)) return false;
        n=-n;
    }
    while(n) {
        if(n%2) { if(!product(&u,v,&b)) return false; *v=u; }
        if((n>>=1)) { if(!product(&u,&b,&b)) return false; b=u; }
    }
    return true;
}
/* Split a finite argument as c+h, h=o(1). */
static E split(Jet *h) {
    if(!h->n) return Z;
    Term a=h->v[0];
    int d=compare(a,term(O));
    if(d>0 || (!d && !a.c)) return 0;
    if(d<0) return Z;
    h->n--;memmove(h->v,h->v+1,sizeof a*h->n);
    return a.c;
}
static bool bound(Jet *v,const Jet *h,int order) {
    if(!h->n) return true;
    Term r=term(0);
    while(order--) if(!pair(&r,r,h->v[0],false)) return false;
    return push(v,r);
}
static bool scaled(Jet *v,const Jet *h,E c) {
    Jet u;
    if(!constant(&u,c)) return false;
    return product(v,h,&u);
}
static bool taylor(Jet *v,const Jet *h,E c,E slope,int order) {
    if(!slope) return constant(v,c) && bound(v,h,1);
    return scaled(v,h,slope) && push(v,term(c)) && bound(v,h,order);
}
static bool quadratic(Jet *v,const Jet *h,E c,E slope,E second,int order) {
    Jet a,b;
    return taylor(v,h,c,slope,order) && product(&a,h,h) &&
           scaled(&b,&a,second) && mix(v,&b,1);
}
static void retry(Local *s,E m) {
    if(op(m)==NUM && den(m)>1 && den(m)<=16/s->scale)
        s->retry=den(m)*s->scale;
}
/* For g=A/t+B+h with A>0, h=o(1), each finite Dirichlet term
   n^-g=(n^-A)^(1/t) n^-B (1+O(h)). The tail from m is bounded
   by m^-g (1+m/(g-1)) for g>1 by the integral comparison. */
static bool tail(Jet *v,Jet *g,Local *s) {
    Term lead=g->v[0];
    if(signof(lead.c)<=0 || !constant(v,O)) return false;
    if(!isint(lead.q,1) || lead.p!= -1)
        return push(v,(Term){rat(1,1048576),0,0}); /* faster than any q^(1/t) */
    E a=lead.c;
    if(cas_exact_den(a)!=1 || num(a)>24) {
        retry(s,a);
        return push(v,(Term){O,0,64});
    }
    g->n--;memmove(g->v,g->v+1,sizeof lead*g->n);
    E b=split(g);
    if(!b || op(b)!=NUM) return push(v,(Term){O,0,64});
    for(int n=2;n<=NTERM;n++) {
        E q=cas_pow_int(integer(n),-num(a));
        if(cas_exact_num(q)<=0) {
            if(n==2) return push(v,(Term){O,0,64});
            Term t=v->v[v->n-1];t.c=0;
            return push(v,t);
        }
        Term t={q,power(integer(n),neg(b)),0};
        if(!push(v,t)) return false;
        if(g->n) {
            t.c=0;
            t.p=1; return push(v,t);
        }
    }
    return true;
}
static E trivial_slope(int n) {
    /* Functional equation at -n, n even positive. */
    E c=divide(unary(FACT,integer(n)),integer(2<<n));
    return divide(mul(n%4?neg(c):c,zeta_integer(n+1)),cas_pow_int(cas_pi(),n));
}
static bool zeta(Jet *v,Jet *g,Local *s) {
    if(g->n && compare(g->v[0],term(O))>0) return tail(v,g,s);
    E c=split(g);
    if(op(c)!=NUM) return false;
    if(isint(c,1)) {
        Jet u;
        constant(&u,O);
        return quotient(v,&u,g) && push(v,term(node(EULERG,0,0))) && bound(v,g,1);
    }
    if(num(c)>0) return taylor(v,g,unary(ZETA_FN,c),0,1);
    if(den(c)!=1) return false;
    if(!num(c)) {
        E slope=mul(rat(-1,2),unary(LOG,cas_scale(2,cas_pi())));
        return taylor(v,g,rat(-1,2),slope,2);
    }
    if(!(num(c)%2))
        return taylor(v,g,Z,num(c)>=-12?trivial_slope(-num(c)):0,2);
    if(num(c)< -25) return false;
    extern E cas_even_bern629(int);
    int k=1-num(c);
    return taylor(v,g,divide(cas_even_bern629(k),integer(-k)),0,1);
}
static bool logarithm(Jet *v,Jet *g) {
    if(!g->n || signof(g->v[0].c)!=1 || g->v[0].p) return false;
    Term a=g->v[0];
    Jet r;
    r.n=0;
    for(int i=1;i<g->n;i++) {
        Term t;
        if(!pair(&t,g->v[i],a,true) || !push(&r,t)) return false;
    }
    return quadratic(v,&r,unary(LOG,a.c),O,rat(-1,2),3) &&
           push(v,(Term){O,unary(LOG,a.q),-1});
}
static E exponential_rate(E f,Local *s) {
    E m=O;
    if(op(f)==NEG) {
        E u=exponential_rate(left(f),s);
        return u?divide(O,u):0;
    }
    if(op(f)==MUL && op(left(f))==NUM) {m=left(f);f=right(f);}
    else if(op(f)==DIV && op(right(f))==NUM) {m=divide(O,right(f));f=left(f);}
    if(op(f)!=LOG || cas_exact_num(left(f))<=0) return 0;
    if(cas_exact_den(m)!=1 || num(m)<-24 || num(m)>24) {
        retry(s,m);return 0;
    }
    return cas_pow_int(left(f),num(m));
}
static bool exponential(Jet *v,Jet *g,Local *s) {
    E q=O;
    if(g->n && compare(g->v[0],term(O))>0) {
        Term a=g->v[0];
        if(!a.c || !isint(a.q,1) || a.p!= -1) return false;
        q=exponential_rate(a.c,s);
        if(cas_exact_num(q)<=0) return false;
        g->n--;memmove(g->v,g->v+1,sizeof a*g->n);
    }
    E c=split(g);
    if(!c) return false;
    E y=exponential_rate(c,s);
    if(cas_exact_num(y)<=0) y=unary(EXP,c);
    if(!quadratic(v,g,y,y,mul(rat(1,2),y),3)) return false;
    for(int i=0;i<v->n;i++) {
        Term *t=v->v+i;
        t->q=mul(q,t->q);
        if(cas_exact_num(t->q)<=0) return false;
    }
    return true;
}
static bool root(Jet *v,Jet *g,Local *s) {
    if(!g->n) return constant(v,Z);
    Term a=g->v[0];
    if(signof(a.c)!=1) return false;
    if(a.p%2) return false;
    a.q=unary(SQRT,a.q);
    if(cas_exact_num(a.q)<=0) { retry(s,rat(1,2));return false; }
    a.p/=2;
    a.c=unary(SQRT,a.c);
    if(!constant(v,Z) || !push(v,a)) return false;
    if(g->n>1) {
        Term b=g->v[1];
        b.c=0;
        if(!pair(&b,b,a,true) || !push(v,b)) return false;
    }
    return true;
}
static __attribute__((noinline)) bool compose(Jet *v,Jet *g,int k,Local *s) {
    if(k==ZETA_FN) return zeta(v,g,s);
    if(k==EXP) return exponential(v,g,s);
    if(k==LOG) return logarithm(v,g);
    if(k==SQRT) return root(v,g,s);
    if(k==NEG) return scaled(v,g,integer(-1));
    if(k==ABS) {
        if(!g->n) return constant(v,Z);
        int d=signof(g->v[0].c);
        return d && scaled(v,g,integer(d));
    }
    if(k!=SIN && k!=COS && k!=TAN && k!=ATAN && k!=SINH && k!=COSH) return false;
    E c=split(g);
    if(!c) return false;
    if(isint(c,0)) {
        if(k==COS || k==COSH) return quadratic(v,g,O,Z,rat(k==COS?-1:1,2),4);
        return taylor(v,g,Z,O,3);
    }
    if(k==TAN && op(c)!=NUM) return false;
    return taylor(v,g,unary(k,c),0,1);
}
/* At a large positive order a/t+b+O(t), retain consecutive
   terms of a logarithmically weighted Dirichlet series in the
   same rational scales as zeta. The coefficient at each fixed n
   is exact. Factoring out the first omitted base leaves a uniformly
   bounded tail by comparison at one fixed, convergent order. */
extern E cas_log_den741(E,const E *,const int *,int);
E cas_log_weight743(E m,const E *p,const int *shift)
{
    E a[3],b[3];
    for(int j=0;j<3;j++){
        bool up=num(p[j])<0;
        a[j]=up?neg(p[j]):Z;
        b[j]=up?Z:p[j];
    }
    return divide(cas_log_den741(m,a,shift,0),cas_log_den741(m,b,shift,0));
}
static bool expand(Jet *,E,Local *,int);
static bool weighted743(Jet *v,Jet *g,E f,Local *s,int depth)
{
    extern bool cas_log_args77(E,E,E *,int *);
    E row=left(f),args=right(f),k=left(args),bounds=right(args),m=left(bounds);
    E p[3]; int shift[3];
    if(op(right(bounds))!=INF || k==s->x || cas_exact_den(m)!=1 || num(m)<1 ||
       num(m)>INT32_MAX-NTERM || !cas_log_args77(row,k,p,shift) ||
       op(p[1])!=NUM || op(p[2])!=NUM ||
       (den(p[2])!=1 && (int64_t)num(m)+shift[2]<3) ||
       !expand(g,p[0],s,depth-1) || !g->n) return false;
    Term lead=g->v[0];
    E a=lead.c;
    if(!isint(lead.q,1) || lead.p!=-1 || op(a)!=NUM || num(a)<=0) return false;
    if(den(a)!=1){retry(s,a);return false;}
    if(num(a)>24) return false;
    g->n--;memmove(g->v,g->v+1,sizeof lead*g->n);
    E b=split(g);
    if(op(b)!=NUM) return false;
    p[0]=b;
    v->n=0;
    for(int n=num(m);n<num(m)+NTERM;n++){
        if(shift[0]>INT32_MAX-n) return false;
        int base=n+shift[0];
        E q=cas_pow_int(integer(base),-num(a));
        if(op(q)!=NUM || num(q)<=0){
            if(!v->n) return false;
            v->v[v->n-1].c=0;
            return true;
        }
        E c=cas_log_weight743(integer(n),p,shift);
        if(!isint(left(row),1) && n%2) c=neg(c);
        if(!push(v,(Term){q,c,0})) return false;
        /* Keep the first two algebraic corrections to a varying
           exponent. Later bases are smaller than q^(1/t) t^3. */
        if(g->n && base!=1){
            Jet u;
            if(!scaled(&u,g,neg(unary(LOG,integer(base)))) ||
               !exponential(g,&u,s)) return false;
            for(int j=1;j<g->n;j++){
                Term t=g->v[j];
                if(!isint(t.q,1) || t.p>=3) break;
                t.q=q;
                if(t.c) t.c=mul(c,t.c);
                if(!push(v,t)) return false;
            }
            return push(v,(Term){q,0,3});
        }
    }
    return v->n==NTERM;
}

static bool expand(Jet *v,E f,Local *s,int depth) {
    tick();
    if(!depth || --s->budget<0 || scratch_available()<1400) return false;
    int k=op(f);
    if(f==s->x) {
        if(op(s->at)==NUM)
            return constant(v,s->at) && push(v,(Term){O,rat(s->direction,s->scale),1});
        E c=integer(s->direction*s->scale);
        if(s->logscale) c=mul(c,unary(LOG,integer(2)));
        return constant(v,Z) && push(v,(Term){O,c,-1});
    }
    if(k==NUM || k==PI || k==EULER || k==EULERG || k==VAR) return constant(v,f);
    if(k==DIVERGES) { s->outside=true;return false; }
    if(k<ADD || k==LIST || !left(f)) return false;
    int mem=scratch_mark();
    Jet *a=scratch_try(sizeof *a),*b=scratch_try(sizeof *b);
    if(!a || !b) return false;
    E l=left(f),r=right(f);
    bool ok=false;
    if(k==FINITE_SUM){
        ok=weighted743(v,a,f,s,depth);
        scratch_release(mem);
        return ok;
    }
    if(k==PIECE) {
        int cond=op(l);
        if(cond<EQ || cond>NE || op(r)!=PAIR ||
           !expand(a,left(l),s,depth-1) || !expand(b,right(l),s,depth-1) ||
           !mix(a,b,-1)) return false;
        int d=a->n?signof(a->v[0].c):0;
        if(a->n && !d) return false;
        bool choose=cond==EQ?!d:cond==NE?d!=0:cond==GT?d>0:
                    cond==GE?d>=0:cond==LT?d<0:d<=0;
        scratch_release(mem);
        return expand(v,choose?left(r):right(r),s,depth-1);
    }
    if(!expand(a,l,s,depth-1)) return false;
    if(!r) ok=compose(v,a,k,s);
    else if(k==POW && cas_exact_den(r)==1) ok=integer_power(v,a,num(r));
    else if(k==POW && r==rat(1,2)) ok=root(v,a,s);
    else if(k>=ADD && k<=POW && expand(b,r,s,depth-1)) {
        if(k==ADD || k==SUB) { *v=*a;ok=mix(v,b,k==SUB?-1:1); }
        if(k==MUL) ok=product(v,a,b);
        if(k==DIV) ok=quotient(v,a,b);
        if(k==POW) {
            Jet *u=scratch_try(sizeof *u);
            ok=u && logarithm(u,a) && product(a,u,b) && exponential(v,a,s);
        }
    }
    scratch_release(mem);
    return ok;
}
/* Compare exp((n/d)/t) and a rational Dirichlet scale without
   floating point: 19/7 < e < 11/4. Never infer equality from bounds. */
static int exp_sign(E q,E rate) {
    if(op(rate)!=NUM) return 0;
    int n=num(rate),d=den(rate);
    if(n<0) return -exp_sign(divide(O,q),neg(rate));
    if(!n || n>10 || d>20) return 0;
    E h=cas_pow_int(q,d);
    if(cas_exact_num(h)<=0) return 0;
    E lo=mul(h,cas_pow_int(rat(19,7),n));
    if(op(lo)==NUM && num(lo)>den(lo)) return 1;
    E hi=mul(h,cas_pow_int(rat(11,4),n));
    return op(hi)==NUM && num(hi)<den(hi)?-1:0;
}
static E compare_exp(E f,Local *s) {
    if(op(f)!=MUL && op(f)!=DIV) return 0;
    E a=left(f),b=right(f);
    if(op(b)!=EXP && op(f)==MUL) { E w=b;b=a;a=w; }
    if(op(b)!=EXP) return 0;
    Jet g,h;
    if(!expand(&g,a,s,18) || !expand(&h,left(b),s,18) || !h.n) return 0;
    if(!g.n) return Z;
    Term p=h.v[0],q=g.v[0];
    if(!isint(p.q,1) || p.p>=0 || !p.c) return 0;
    E c=op(f)==DIV?neg(p.c):p.c;
    int d=p.p== -1?exp_sign(q.q,c):signof(c);
    if(d<0) return Z;
    int sign=signof(q.c);
    if(!d || !sign) return 0;
    return sign<0?neg(node(INF,0,0)):node(INF,0,0);
}
static E directed(E f,E x,E at,int direction) {
    int scale=1;
    bool logscale=false;
    for(;;) {
        CasCheckpoint save=cas_checkpoint();
        Local s={x,at,direction,scale,0,180,false,logscale};
        Jet v;
        bool ok=expand(&v,f,&s,24);
        E y=0;
        if(ok) {
            if(!v.n || compare(v.v[0],term(O))<0) y=Z;
            else if(!compare(v.v[0],term(O))) y=v.v[0].c;
            else {
                int d=signof(v.v[0].c);
                if(d) y=d<0?neg(node(INF,0,0)):node(INF,0,0);
            }
        }
        scratch_release(save.mem);
        if(y) return retain_expr(save.pool,y);
        rewind_pool(save.pool);
        if(s.outside) return node(DIVERGES,0,0);
        if(!s.retry) {
            y=compare_exp(f,&s);
            scratch_release(save.mem);
            if(y || logscale || op(at)==NUM || !contains_kind(f,EXP))
                return retain_expr(save.pool,y);
            /* x = +/- ln(2)/t is another positive rescaling of the
               local coordinate; exp(x) now has a rational base. */
            rewind_pool(save.pool);
            logscale=true;
            scale=1;
        } else scale=s.retry;
    }
}
E cas_limit_zeta710(E f,E x,E at,int side) {
    if(!contains_kind(f,ZETA_FN) && !(contains_kind(f,FINITE_SUM) && contains_kind(f,LOG))) return 0;
    if(!depends(f,x) || scratch_available()<2500) return 0;
    if(op(at)==INF) return directed(f,x,at,1);
    if(op(at)==NEG && op(left(at))==INF) return directed(f,x,at,-1);
    if(op(at)!=NUM) return 0;
    if(side) return directed(f,x,at,side<0?-1:1);
    int kept=mark();
    E l=directed(f,x,at,-1),r=directed(f,x,at,1);
    if(op(l)==DIVERGES || op(r)==DIVERGES) return node(DIVERGES,0,0);
    if(l && r && same(l,r)) return retain_expr(kept,r);
    bool proved=l && r && (op(l)==INF || op(r)==INF ||
        (op(l)==NEG && op(left(l))==INF) || (op(r)==NEG && op(left(r))==INF) ||
        (op(l)==NUM && op(r)==NUM));
    rewind_pool(kept);
    if(proved) return fail("Unequal limits");
    return 0;
}
