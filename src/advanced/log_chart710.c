/* Finite asymptotic jets in T, log T, log log T, ... as T -> +inf.
   Terms decrease lexicographically. The first discarded monomial is
   carried through products and inverses: O(w) is never an exact zero. */
#include "qfield.h"
#define Z integer(0)
#define O integer(1)
/* Five faster coordinates can be introduced on demand, without
   renumbering a key that already occurs in another partial expansion.
   X = T, followed by ln T, ln ln T, ... . A fast coordinate is exp(H)
   with H a positive monomial strictly larger than ln T in this order.
   Its logarithm must be recovered exactly when taking another log. */
enum { X=5, DIM=X+6, N=10 };
typedef struct { int16_t p[DIM]; } Key;
typedef struct { Key key; E c; } Term;
typedef struct { int n; bool cut; Key error; Term t[N]; } Jet;
typedef struct { E x; int dir,side,budget; Key fast[X]; E weight[X],center; bool shifts; } Env;
static const Key unit={{0}};
static int compare(Key a,Key b) {
    for(int j=0;j<DIM;j++) if(a.p[j]!=b.p[j]) return a.p[j]-b.p[j];
    return 0;
}
static bool step(Key *r,Key a,Key b,int m) {
    for(int j=0;j<DIM;j++) {
        int d=a.p[j]+b.p[j]*m;
        if(d<-32767 || d>32767) return false;
        r->p[j]=d;
    }
    return true;
}
static void truncate_at(Jet *v,Key k) {
    if(v->cut && compare(v->error,k)>=0) return;
    v->cut=true;v->error=k;
    while(v->n && compare(v->t[v->n-1].key,k)<=0) v->n--;
}
extern E cas_limcoeff629(E,bool);
static bool put(Jet *v,Key k,E c) {
    /* Leave room for exact coefficient arithmetic and let the pole
       coordinate retry a long, single-phase expression on low memory. */
    if(scratch_available()<2048) return false;
    /* Constant factors left by removing the pole can cancel too.
       For example exp(1/(exp(x)-1)) supplies exp(-1/2). */
    if(op(c)>=ADD && op(c)<=NEG && contains_kind(c,EXP)) {
        E t=cas_limcoeff629(c,false);
        if(t) c=t;
    }
    if(isint(c,0) || (v->cut && compare(k,v->error)<=0)) return true;
    /* Losing exactness at a later order need not destroy a certified
       leading term. Bound that order and every smaller term together. */
    if(contains_kind(c,REAL)) { truncate_at(v,k); return true; }
    int j=0;
    while(j<v->n && compare(v->t[j].key,k)>0) j++;
    if(j<v->n && !compare(v->t[j].key,k)) {
        E w=add(v->t[j].c,c);
        /* Combine logs at the same order before deciding if the
           coefficient vanishes. Every logarithm in this real chart
           already has a strictly positive argument. Only accept an
           exact rational product, never a rounded equality. */
        if((op(w)==ADD || op(w)==SUB) && contains_kind(w,LOG)) {
            E p=risch_log_product(w,1);
            if(p) {
                E u=subst(p,var('~'),Z);
                if(cas_exact_num(u)>0) w=unary(LOG,u);
            }
        }
        if((op(w)==ADD || op(w)==SUB) && (contains_kind(w,PI) || contains_kind(w,ZETA_FN) || contains_kind(w,LOG) ||
             contains_kind(w,EULER) || contains_kind(w,EULERG))) {
            extern E cas_simple_terms710(E);
            w=cas_simple_terms710(w);
        }
        if((op(w)==ADD || op(w)==SUB) && (contains_kind(w,EXP) || contains_kind(w,EULER) ||
             contains_kind(w,LOG)) &&
           cas_limcoeff629(w,true)) w=Z;
        if(contains_kind(w,REAL)) { truncate_at(v,k); return true; }
        if(!isint(w,0)) v->t[j].c=w;
        else {
            v->n--;
            memmove(v->t+j,v->t+j+1,(v->n-j)*sizeof(Term));
        }
        return true;
    }
    if(j>=N) { truncate_at(v,k);return true; }
    if(v->n==N) truncate_at(v,v->t[N-1].key);
    memmove(v->t+j+1,v->t+j,(v->n-j)*sizeof(Term));
    v->t[j]=(Term){k,c};v->n++;
    return true;
}
static bool append(Jet *r,const Jet *u,E scale) {
    if(u->cut) truncate_at(r,u->error);
    for(int i=0;i<u->n;i++)
        if(!put(r,u->t[i].key,mul(u->t[i].c,scale))) return false;
    return true;
}
static Key bound(const Jet *a) { return a->n?a->t[0].key:a->error; }
static bool times(Env *env,Jet *r,const Jet *a,const Jet *b) {
    *r=(Jet){0};
    if((!a->n&&!a->cut)||(!b->n&&!b->cut)) return true;
    Key k;
    if(a->cut) {
        if(!step(&k,a->error,bound(b),1)) return false;
        truncate_at(r,k);
    }
    if(b->cut) {
        if(!step(&k,b->error,bound(a),1)) return false;
        truncate_at(r,k);
    }
    for(int i=0;i<a->n;i++) {
        tick();
        for(int j=0;j<b->n;j++) {
            if(--env->budget<0 || !step(&k,a->t[i].key,b->t[j].key,1)) return false;
            if(r->cut && compare(k,r->error)<=0) break;
            if(!put(r,k,mul(a->t[i].c,b->t[j].c))) return false;
        }
    }
    return true;
}
static bool shift(Jet *u,Key k,int n,E c) {
    if(u->cut && !step(&u->error,u->error,k,n)) return false;
    for(int i=0;i<u->n;i++) {
        if(!step(&u->t[i].key,u->t[i].key,k,n)) return false;
        E t=mul(u->t[i].c,c);
        if(contains_kind(t,REAL)) {
            u->n=i;
            truncate_at(u,u->t[i].key);
            return true;
        }
        if(t!=c && n==-1 && op(c)==POW && op(left(c))==MUL && contains_kind(c,LOG)){
            E q=cas_limcoeff629(t,false);
            if(q) t=q;
        }
        u->t[i].c=t;
    }
    return true;
}
/* Assign exp(c H) to a power of an existing exponential or insert
   a new axis in decreasing order. An unrepresentable rational ratio,
   fractional power of T or lack of space must leave this chart. */
static int grid(Env *e) { return e->dir<0?-e->dir:e->dir; }
static bool axis(Env *e,Key *k,Term t) {
    if(!cas_exact_num(t.c)) return false;
    int d=grid(e);
    Key logT=unit; logT.p[X+1]=d;
    int j=X;
    if(compare(t.key,logT)>0) {
        int lo=0,hi=X;
        for(int i=0;i<X;i++) if(e->weight[i]) {
            int d=compare(t.key,e->fast[i]);
            if(!d) { j=i; break; }
            if(d<0) lo=i+1;
            else { hi=i; break; }
        }
        if(j==X) {
            if(lo>=hi) return false;
            /* Nested exponentials introduce the slower axis first.
               On the fine-grid retry leave room for an intervening
               scale from (p-1)*ln(t) as well as a faster scale. */
            j=hi==X && !lo?X-2:e->center && d>1?(lo+hi-1)/2:hi-1;
            e->fast[j]=t.key;
            if(den(t.c)>INT32_MAX/d) return false;
            e->weight[j]=rat(1,d*den(t.c));
        }
        t.c=divide(t.c,e->weight[j]);
    } else {
        for(j=X+1;j<DIM && !t.key.p[j];j++);
        if(j==DIM || t.key.p[j]!=d) return false;
        t.c=cas_scale(d,t.c);
        t.key.p[j]=0;
        if(compare(t.key,unit)) return false;
        j--;
    }
    if(cas_exact_den(t.c)!=1 || num(t.c)<-126 || num(t.c)>126) return false;
    k->p[j]=num(t.c);
    return true;
}
static bool series(Env *env,Jet *out,const Jet *u,int kind,int n) {
    if(kind!=LOG && kind!=SIN && kind!=SINH && !put(out,unit,O)) return false;
    if(!u->n) {
        if(u->cut) truncate_at(out,u->error);
        return true;
    }
    if(compare(u->t[0].key,unit)>=0) return false;
    Jet a=*u,b;
    E c=O;
    int pool=mark();
    for(int j=1;j<=N;j++) {
        if(kind!=LOG && kind!=POW) c=divide(c,integer(j));
        if(kind==LOG) c=rat((j&1)?1:-1,j);
        if(kind==POW) c=mul(c,rat(n-j+1,j));
        bool odd=kind==SIN || kind==SINH,even=kind==COS || kind==COSH;
        if((j&1)?!even:!odd) {
            E v=(kind==SIN || kind==COS) && (j&2)?neg(c):c;
            if(!append(out,&a,v)) return false;
        }
        if(kind==POW && j==n) return true;
        if(!times(env,&b,&a,u)) return false;
        a=b;
        if(!a.n && !a.cut) return true;
        if(out->cut && compare(bound(&a),out->error)<=0) return true;
        /* Later terms of composed series create many discarded
           products. Keep the partial sum, power and scale only. */
        if(mark()>pool+96) {
            E keep[2*N+1];
            int n=0;
            for(int i=0;i<out->n;i++) keep[n++]=out->t[i].c;
            for(int i=0;i<a.n;i++) keep[n++]=a.t[i].c;
            keep[n]=c;
            cas_retain_many(pool,keep,n+1);
            c=keep[n]; n=0;
            for(int i=0;i<out->n;i++) out->t[i].c=keep[n++];
            for(int i=0;i<a.n;i++) a.t[i].c=keep[n++];
        }
    }
    truncate_at(out,bound(&a));return true;
}
static bool transform(Env *env,Jet *r,const Jet *a,int kind,int n) {
    *r=(Jet){0};
    Jet u={0};
    if(kind!=LOG && kind!=POW && kind!=EXP) {
        if(a->cut && compare(a->error,unit)>=0) return false;
        return series(env,r,a,kind,0);
    }
    if(kind==EXP) {
        Key k=unit;
        E c=O;
        if(a->cut && compare(a->error,unit)>=0) return false;
        for(int i=0;i<a->n;i++) {
            Term t=a->t[i];
            int cmp=compare(t.key,unit);
            if(cmp<0) { if(!put(&u,t.key,t.c)) return false; continue; }
            if(!cmp) {
                E v=t.c;
                if(env->center && op(v)==MUL && op(left(v))==NUM &&
                   op(right(v))==LOG && cas_exact_num(left(right(v)))>0)
                    c=power(left(right(v)),left(v));
                else c=unary(EXP,v);
                continue;
            }
            if(!axis(env,&k,t)) return false;
        }
        if(a->cut) truncate_at(&u,a->error);
        return series(env,r,&u,EXP,0) && shift(r,k,1,c);
    }
    if(!a->n) return false;
    Term t=a->t[0];
    int sign=cas_strict_sign(t.c);
    if(!sign || (kind==LOG && sign<0)) return false;
    if(kind==POW && !n) return put(r,unit,O);
    E inv=power(t.c,integer(-1));
    for(int i=1;i<a->n;i++) if(!put(&u,a->t[i].key,a->t[i].c)) return false;
    if(a->cut) truncate_at(&u,a->error);
    if(!shift(&u,t.key,-1,inv)) return false;
    if(kind==POW) return series(env,r,&u,POW,n) && shift(r,t.key,n,power(t.c,integer(n)));
    if(t.key.p[DIM-1]) return false;
    for(int i=0;i<X;i++) if(t.key.p[i]) {
        if(!put(r,env->fast[i],mul(integer(t.key.p[i]),env->weight[i]))) return false;
    }
    for(int i=X;i<DIM-1;i++) if(t.key.p[i]) {
        int d=grid(env);
        Key k=unit;k.p[i+1]=d;
        if(!put(r,k,rat(t.key.p[i],d))) return false;
    }
    E log=env->center && op(t.c)==NUM && num(t.c)<den(t.c)?
        neg(unary(LOG,inv)):unary(LOG,t.c);
    return put(r,unit,log) && series(env,r,&u,LOG,0);
}
/* Real asymptotic expansions on a moving scale. Unlike a polynomial
   in 1/x, a term in 1/u can contain extra powers of log x, or several
   exponential scales. Propagate the first omitted power in the same
   ordering as the rest of the expression. */
extern E cas_even_bern629(int);
static bool expand(Env *,E,Jet *,int);
static bool at_infinity(Env *env,Jet *r,Jet *u,int kind,int m) {
    int saved=scratch_mark();
    Jet *a=scratch_try(sizeof *a),*b=scratch_try(sizeof *b);
    if(!a || !b || !u->n ||
       compare(u->t[0].key,unit)<=0) return false;
    int sign=cas_strict_sign(u->t[0].c);
    bool stirling=kind==GAMMA_FN,psi=kind==PSI720;
    if(!sign || (sign<0 && (stirling || psi))) return false;
    *r=(Jet){0};
    if(stirling) {
        /* The common ln(2 pi)/2 is omitted only in a paired log
           difference. Each argument must tend to positive infinity. */
        if(!transform(env,a,u,LOG,0) || !times(env,r,u,a) ||
           !append(r,a,rat(-1,2)) || !append(r,u,integer(-1))) return false;
    } else if(psi && !m && !transform(env,r,u,LOG,0)) return false;
    E c=O,bin=O;
    for(int i=1;i<m;i++) c=cas_scale(-i,c);
    int first=m?m:1;
    int stride=stirling || kind==ERFI_FN || kind==ERF_FN?2:1;
    int last=first+(N-1)*stride;
    for(int j=first;j<=last;j+=stride) {
        E coeff;
        if(stirling) coeff=divide(cas_even_bern629(j+1),integer(j*(j+1)));
        else if(psi) {
            /* Differentiate ln u - 1/(2u) - sum B_j/(j u^j). */
            int h=j-m;
            if(!m) coeff=j==1?rat(-1,2):j%2?0:divide(cas_even_bern629(j),integer(-j));
            else {
                if(h) bin=mul(bin,rat(j-1,h));
                coeff=!h?c:h==1?mul(c,rat(m,2)):h%2?0:mul(mul(c,bin),cas_even_bern629(h));
            }
        } else {
            /* Integration by parts for Ei and the Gaussian tails,
               before restoring the common exponential. */
            if(j>1) c=mul(c,rat(j-stride,kind==EINT?1:kind==ERF_FN?-2:2));
            coeff=c;
        }
        if(!coeff) continue;
        Key k;
        if(!step(&k,unit,u->t[0].key,-j)) return false;
        if(r->cut && compare(r->error,k)>=0) break;
        if(!transform(env,a,u,POW,-j) || !append(r,a,coeff)) return false;
    }
    Key error;
    if(!step(&error,unit,u->t[0].key,-last-stride)) return false;
    truncate_at(r,error);
    if(!stirling && !psi) {
        if(kind!=EINT) {
            if(!times(env,a,u,u) || !shift(a,unit,0,integer(kind==ERF_FN?-1:1))) return false;
            *u=*a;
        }
        if(!transform(env,b,u,EXP,0) || !times(env,a,r,b)) return false;
        *r=*a;
        if(kind!=EINT && !shift(r,unit,0,divide(integer(kind==ERF_FN?-1:1),
                                                 unary(SQRT,cas_pi())))) return false;
        if(kind==ERF_FN && !put(r,unit,integer(sign))) return false;
    }
    scratch_release(saved);
    return true;
}
/* A finite linear combination of shifted log-Gamma derivatives.
   Use m=-1 for log Gamma and m>=0 for psi^(m). At large positive
   z, expanding each argument separately can erase every trace of
   a shift as small as exp(-z). Combine like derivatives FIRST:
       sum_i w_i f_{m_i}(z+d_i) = sum_k C_k f_k(z)
       C_k = sum_{m_i<=k} w_i d_i^(k-m_i)/(k-m_i)! .
   The next derivative f_{k+1}(z+theta*d) is uniformly O(z^(-k-1))
   for k>=0 and d=o(z). Thus even a term lost to truncation has a
   definite error scale, independent of cancellation in C_k. */
typedef struct { E arg,w; int m; Jet a,d; } Move;
typedef struct { int n,sign; E product,constant; Move *v[12]; } Moves;
static bool gamma_term(E f)
{
    return contains_kind(f,PSI720) || contains_kind(f,GAMMA_FN);
}
/* Translation proves every Gamma argument tends to +infinity
   before any of these positive-factor logarithm laws are used. */
static E logs(E f,int depth)
{
    if(depth>12) return 0;
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==GAMMA_FN) return node(LOG,f,0);
    if(k==EXP && contains_kind(a,PSI720) && !contains_kind(a,GAMMA_FN)) return a;
    if(k==POW && op(a)==GAMMA_FN && op(b)==NUM)
        return node(MUL,b,node(LOG,a,0));
    if(k!=MUL && k!=DIV) return 0;
    E u=logs(a,depth+1),v=u?logs(b,depth+1):0;
    return v?node(k==MUL?ADD:SUB,u,v):0;
}
static bool collect(Moves *s,E f,bool minus,int depth)
{
    if(depth>16 || s->n==12) return false;
    int k=op(f);
    if(k==ADD || k==SUB)
        return collect(s,left(f),minus,depth+1) && collect(s,right(f),minus^(k==SUB),depth+1);
    if(k==NEG) return collect(s,left(f),!minus,depth+1);
    if(k==NUM) {
        s->constant=minus?sub(s->constant,f):add(s->constant,f);
        return op(s->constant)==NUM;
    }
    if(k==LOG && op(left(f))!=GAMMA_FN) {
        E y=logs(left(f),0);
        return y && collect(s,y,minus,depth+1);
    }
    E w=integer(minus?-1:1);
    if((k==MUL || k==DIV) && contains_kind(f,GAMMA_FN)) {
        E y=logs(f,0);
        if(y) {
            if(s->product) return false;
            s->product=y; s->sign=minus?-1:1;
            s->constant=add(s->constant,w);
            return collect(s,y,minus,depth+1);
        }
    }
    while(k==MUL || k==DIV || k==NEG) {
        E a=left(f),b=right(f);
        if(k==NEG) w=neg(w);
        else {
            if(k==MUL && gamma_term(b)) { E t=b;b=a;a=t; }
            if(gamma_term(b)) return false;
            w=node(k,w,b);
        }
        k=op(f=a);
    }
    int m;
    E z;
    if(k==PSI720 && cas_exact_den(left(f))==1 && num(left(f))>=0 && num(left(f))<=12) {
        m=num(left(f)); z=right(f);
    } else if(k==LOG && op(left(f))==GAMMA_FN) {
        m=-1; z=left(left(f));
    } else return false;
    if(gamma_term(z)) return false;
    Move *u=scratch_try(sizeof *u);
    if(!u) return false;
    u->arg=z;u->w=w;u->m=m;
    s->v[s->n++]=u;
    return true;
}
static E center(const Moves *s)
{
    E f=s->v[0]->arg;
    E c[4]={f,left(f),right(f),op(f)==SUB?neg(right(f)):0};
    for(int j=0;j<4;j++) {
        E z=c[j];
        if(!z) continue;
        int i=0;
        bool shifted=false;
        for(;i<s->n;i++) {
            E q=s->v[i]->arg;
            if(q==z) continue;
            if(!((op(q)==ADD && (left(q)==z || right(q)==z)) ||
                 (op(q)==SUB && (left(q)==z || neg(right(q))==z)))) break;
            shifted=true;
        }
        if(i==s->n && shifted) return z;
    }
    return 0;
}
static bool translate(Env *env,Jet *r,E f,int depth,bool logarithm)
{
    Moves s={.constant=Z};
    if(!collect(&s,f,false,0) || s.n<(logarithm?2:3) || !put(r,unit,s.constant)) return false;
    if(s.product) {
        /* Combine the linear part of exp(L) exactly with all the
           other shifts before adding L^2/2 + O(L^3). */
        if(logarithm) return false;
        int mem=scratch_mark();
        Jet *a=scratch_try(sizeof *a),*b=scratch_try(sizeof *b);
        Key error;
        if(!a || !b || !translate(env,a,s.product,depth,true) || !a->n ||
           compare(a->t[0].key,unit)>=0 || !step(&error,unit,a->t[0].key,3) ||
           !times(env,b,a,a) || !append(r,b,rat(s.sign,2))) return false;
        truncate_at(r,error);
        scratch_release(mem);
    }
    E base=center(&s);
    if(!base) return false;
    Jet *z=scratch_try(sizeof *z),*c=scratch_try(sizeof *c);
    Jet *v=scratch_try(sizeof *v),*t=scratch_try(sizeof *t);
    if(!z || !c || !v || !t || !expand(env,base,z,depth+1) || !z->n ||
       compare(z->t[0].key,unit)<=0 || cas_strict_sign(z->t[0].c)!=1) return false;
    for(int i=0;i<s.n;i++) {
        Move *u=s.v[i];
        E q=u->arg;
        if(!expand(env,u->w,&u->a,depth+1)) return false;
        if(q==base) continue;
        E d=left(q)==base?right(q):left(q);
        if(!expand(env,d,&u->d,depth+1) ||
           ((u->d.n || u->d.cut) && compare(bound(&u->d),z->t[0].key)>=0) ||
           (op(q)==SUB && left(q)==base && !shift(&u->d,unit,0,integer(-1)))) return false;
    }
    for(int k=-1;k<=12;k++) {
        *c=(Jet){0};
        for(int i=0;i<s.n;i++) {
            Move *u=s.v[i];
            if(k<u->m || (!u->a.n && !u->a.cut)) continue;
            if(!append(c,&u->a,O) || !times(env,t,&u->a,&u->d) ||
               !shift(t,unit,0,rat(1,k+1-u->m))) return false;
            u->a=*t;
        }
        if(c->n || c->cut) {
            if(k<0 || !at_infinity(env,v,z,PSI720,k) ||
               !times(env,t,c,v) || !append(r,t,O)) return false;
        }
        if(k<0) continue;
        int more=0;
        for(int i=0;i<s.n;i++) {
            Move *u=s.v[i];
            if(!u->a.n && !u->a.cut) continue;
            int m=k<u->m?u->m:k+1;
            Key error;
            if(!step(&error,bound(&u->a),z->t[0].key,-m)) return false;
            if(k==12) truncate_at(r,error);
            else if(!r->cut || compare(error,r->error)>0) more++;
        }
        if(!more) return true;
    }
    return false;
}
static __attribute__((noinline)) bool displaced(Env *env,Jet *r,E f,int depth)
{
    CasCheckpoint saved=cas_checkpoint();
    Env e=*env;
    e.center=Z;
    int k=op(f);
    bool product=k==MUL || k==DIV;
    E y=product?logs(f,0):f;
    Jet *t=product?scratch_try(sizeof *t):r;
    bool ok=y && t && translate(&e,t,y,depth,product) &&
        (!product || transform(&e,r,t,EXP,0));
    scratch_release(saved.mem);
    if(ok) { e.center=0;*env=e; }
    else { rewind_pool(saved.pool);*r=(Jet){0}; }
    return ok;
}

static bool special(Env *env,Jet *r,E f,int depth) {
    int k=op(f);
    E a=left(f),b=right(f);
    bool pair=k==SUB || k==DIV;
    int m=0;
    if(k==SUB && op(a)==LOG) { a=left(a); b=left(b); }
    int kind=pair?op(a):k;
    if(kind==PSI720) {
        E order=pair?left(a):a;
        if(cas_exact_den(order)!=1 || num(order)<0 || num(order)>12) return false;
        m=num(order);
        a=pair?right(a):b;
        if(pair) b=right(b);
    } else if(pair) { a=left(a); b=left(b); }
    Jet *u=scratch_try(sizeof *u);
    if(!u || !expand(env,a,u,depth+1)) return false;
    if(!pair) return at_infinity(env,r,u,kind,m);
    Jet *v=scratch_try(sizeof *v),*d=scratch_try(sizeof *d);
    if(!v || !d || !expand(env,b,v,depth+1) || !v->n ||
       compare(v->t[0].key,unit)<=0 || cas_strict_sign(v->t[0].c)!=1) return false;
    /* For shifts smaller than v^-3 the ordinary truncated tails
       can agree to every stored order. Factor the actual gap before
       truncating, using Taylor with remainder O(gap^2 / v^(m+1)).
       m denotes the derivative order of psi used in the linear term. */
    /* If an exponential base has a nontrivial Laurent tail, even
       forming (base+h)-base can lose the entire shift. Recover h
       from the exact operands before inspecting its order. */
    if(op(a)==ADD && right(a)==b) {
        if(!expand(env,left(a),d,depth+1)) return false;
    } else if((op(a)==ADD || op(a)==SUB) && left(a)==b) {
        if(!expand(env,right(a),d,depth+1) ||
           (op(a)==SUB && !shift(d,unit,0,integer(-1)))) return false;
    } else {
        *d=*u;
        if(!append(d,v,integer(-1))) return false;
    }
    Key threshold;
    if(!step(&threshold,unit,v->t[0].key,-3)) return false;
    if(v->cut && compare(v->error,threshold)>0) threshold=v->error;
    if(d->n && compare(d->t[0].key,threshold)<0) {
        if(kind==PSI720) m++;
        Key error;
        if(!step(&error,unit,d->t[0].key,2) || !step(&error,error,v->t[0].key,-m-1) ||
           !at_infinity(env,r,v,PSI720,m) || !times(env,u,r,d)) return false;
        truncate_at(u,error);
        d=u;
    } else if(!at_infinity(env,d,u,kind,m) || !at_infinity(env,r,v,kind,m) ||
              !append(d,r,integer(-1))) return false;
    if(k==DIV) return transform(env,r,d,EXP,0);
    *r=*d;
    return true;
}
/* Separate the limiting order from the varying part h=o(1).
   A rounded constant, or an unknown constant in the omitted
   terms, cannot justify a change of convergence regime. */
static E moving_order(Env *env,E p,Jet *h,int depth)
{
    if(!expand(env,p,h,depth+1) || !h->n) return 0;
    E r=Z;
    if(compare(h->t[0].key,unit)>0) {
        int sign=cas_strict_sign(h->t[0].c);
        return sign?cas_scale(sign,node(INF,0,0)):0;
    }
    if(!compare(h->t[0].key,unit)) {
        r=h->t[0].c;
        if(op(r)!=NUM || !put(h,unit,neg(r))) return 0;
    }
    return h->n && compare(h->t[0].key,unit)<0?r:0;
}

/* Put q=exp(-t), p=r+h, A=t^(p-1). For r<1 the singular term
   is Gamma(1-r)*A + O(h*A). At r=1 the two poles must be paired:
       Gamma(-h)*A + zeta(1+h)
         = (1-A)*(1/h + EulerGamma) + O(|h|*(1+A)).
   The remaining power series and any finite prefix vary by O(h)
   uniformly for t close to zero. Keep A unexpanded until the product
   (p-1)*log(t) is known: its limit need not be zero or even finite. */
static bool collision(Env *env,Jet *out,E r,Jet *h,const Jet *logt,Jet *w,Jet *b)
{
    if(scalar(r)<-64) return false;
    bool critical=isint(r,1);
    E g=node(EULERG,0,0),z=sub(O,r);
    Key k=h->t[0].key;
    if(!critical && !put(h,unit,neg(z))) return false;
    if(!times(env,b,h,logt)) return false;
    /* At a very slow approach from the right, A can be smaller
       than every power of h even on nested logarithmic scales. */
    if(critical && b->n && compare(b->t[0].key,unit)>0 &&
       cas_strict_sign(b->t[0].c)<0 && transform(env,w,h,LOG,0) && w->n &&
       compare(b->t[0].key,w->t[0].key)>0)
        return transform(env,w,h,POW,-1) && append(out,w,O) && put(out,unit,g);
    if(!transform(env,w,b,EXP,0) || !w->n) return false;
    /* Carry two log-Gamma derivatives. Their remainders after
       multiplication are O(h^3 A) or, at the pole, O(h^2 A). */
    if(!step(&k,w->t[0].key,k,critical?2:3)) return false;
    truncate_at(out,k);
    Jet *a=scratch_try(sizeof *a);
    if(!a) return false;
    if(critical) {
        if(!times(env,a,w,h)) return false;
        E second=add(mul(g,g),cas_psi720(O,O));
        if(!append(out,a,divide(neg(second),integer(2))) ||
           !put(w,unit,integer(-1)) || !transform(env,b,h,POW,-1) || !put(b,unit,g)) return false;
        return times(env,a,w,b) && append(out,a,integer(-1));
    }
    E gamma=unary(GAMMA_FN,z),psi=cas_psi720(Z,z);
    E second=add(mul(psi,psi),cas_psi720(O,z));
    return put(h,unit,z) && append(out,w,gamma) &&
           times(env,b,w,h) && append(out,b,neg(mul(gamma,psi))) &&
           times(env,a,b,h) && append(out,a,divide(mul(gamma,second),integer(2)));
}
/* The guard belongs to the series. Certify its strict interior on
   the entire punctured ray, before combining any counterterms. */
static bool abel(Env *env,E f,Jet *out,int depth)
{
    E cond=left(f),sum=left(right(f));
    if(op(cond)!=LT || !isint(right(cond),1) || op(sum)!=FINITE_SUM) return false;
    E y=left(sum),args=right(sum),i=left(args),bounds=right(args);
    E m=left(bounds),u=left(y),v=right(y),q=left(u),p=right(v);
    bool variable=op(p)==VAR && p!=i && p!=env->x;
    bool moving=depends(p,env->x) && !depends(p,i);
    if(i==env->x || op(y)!=DIV || op(u)!=POW || right(u)!=i || op(v)!=POW ||
       left(v)!=i || (!variable && !moving && op(p)!=NUM) || cas_exact_den(m)!=1 ||
       num(m)<1 || num(m)>64 || op(right(bounds))!=INF ||
       !depends(q,env->x) || depends(q,i) || unary(ABS,q)!=left(cond)) return false;
    Jet *a=scratch_try(sizeof *a),*t=scratch_try(sizeof *t);
    if(!a || !t || !expand(env,q,a,depth+1) || !a->n) return false;
    int cmp=compare(a->t[0].key,unit);
    E c=a->t[0].c;
    bool interior=false;
    if(!cmp && !isint(c,1) && !isint(c,-1)) {
        if(!moving || op(c)!=NUM) return false;
        if(num(c)>-den(c) && num(c)<den(c)) interior=true;
        else cmp=1;
    }
    bool alt=!cmp && isint(c,-1);
    if(!cmp && !interior) {
        if(alt && !shift(a,unit,0,integer(-1))) return false;
        if(!transform(env,t,a,LOG,0) || !t->n || !shift(t,unit,0,integer(-1))) return false;
        int s=cas_strict_sign(t->t[0].c);
        if(!s) return false;
        if(s<0) cmp=1;
    }
    extern E cas_p_tail73(E,E,E,E,E,E);
    if(cmp>0) {
        if(cas_p_tail73(i,i,m,p,q,O)==f) fail("Limit domain");
        return false;
    }
    Jet *h=NULL;
    if(moving) {
        h=scratch_try(sizeof *h);
        if(!h || !(p=moving_order(env,p,h,depth))) return false;
        /* For p tending to +infinity only k=1 can survive, by
           domination by k^-2. For p tending to -infinity a single
           k>=2 forces divergence if q tends to a positive number. */
        if(op(p)!=NUM) {
            if(depth) return false;
            if(op(p)==INF) return put(out,unit,!cmp && isint(m,1)?c:Z);
            return !cmp && num(c)>0 && put(out,unit,node(INF,0,0));
        }
        if(interior) {
            /* Both first partial derivatives are bounded on any
               smaller disk and bounded interval of real orders. */
            truncate_at(out,h->t[0].key);
            if(a->n>1) truncate_at(out,a->t[1].key);
            else if(a->cut) truncate_at(out,a->error);
            E y;
            if(isint(p,1)) {
                y=neg(unary(LOG,sub(O,c)));
                for(int j=1;j<num(m);j++) y=sub(y,divide(power(c,integer(j)),integer(j)));
            } else y=cas_p_tail73(i,i,m,p,c,O);
            return y && put(out,unit,y);
        }
    }
    Jet *w=scratch_try(sizeof *w),*b=scratch_try(sizeof *b);
    if(!w || !b) return false;
    if(cmp<0) {
        /* At zero expand from the original first index. */
        if(!transform(env,w,a,POW,num(m))) return false;
        if(h) {
            /* Coefficients at k>=2 vary by O(h), while 1^p=1. */
            Key error;
            if(!step(&error,h->t[0].key,a->t[0].key,isint(m,1)?2:num(m))) return false;
            truncate_at(out,error);
        }
        for(int j=0;j<(variable?4:N);j++) {
            E d=divide(O,power(integer(num(m)+j),p));
            if(!append(out,w,d) || !times(env,b,w,a)) return false;
            Jet *tmp=b;b=w;w=tmp;
            if(out->cut && compare(bound(w),out->error)<=0) return true;
        }
        truncate_at(out,bound(w));
        return true;
    }
    /* A bare positive series with p<=1 blows up, even when the
       coefficient Gamma(1-p) has no elementary sign certificate. */
    if(!depth && !alt && !variable && num(p)<=den(p)) return put(out,unit,node(INF,0,0));
    /* For a bare variable-order series the positive edge follows
       directly from monotone convergence. Do not transfer the endpoint
       test to a negative Abel limit, or a cancellation of two series. */
    if(variable) {
        if(alt || depth) return false;
        extern E cas_tail_limit73(E,E,E,int);
        E tail=cas_p_tail73(i,i,m,p,env->x,O);
        E y=tail?cas_tail_limit73(tail,env->x,O,-1):0;
        return y && put(out,unit,y);
    }
    /* Expand Li_p(+/-exp(-t)) in t, retaining the logarithmic
       coefficient at the integer collision p-1, or the fractional
       Gamma term at a nonintegral order. */
    extern E cas_abel_terms733(E,int,bool,E [][3]);
    E terms[10][3],cut=cas_abel_terms733(p,num(m),alt,terms);
    if(!transform(env,a,t,LOG,0)) return false;
    bool singular=h && !alt && num(p)<=den(p);
    if(h) {
        truncate_at(out,h->t[0].key);
        if(singular && !collision(env,out,p,h,a,w,b)) return false;
        if(num(p)<=0 && !alt) {
            if(num(p)<0) truncate_at(out,unit);
            else {
                truncate_at(out,t->t[0].key);
                if(!put(out,unit,rat(1-2*num(m),2))) return false;
            }
            return true;
        }
    }
    if(!cut) return false;
    Key bound;
    if(!step(&bound,unit,t->t[0].key,num(cut))) return false;
    if(!alt && isint(p,num(cut)+1) && !step(&bound,bound,a->t[0].key,1)) return false;
    truncate_at(out,bound);
    for(int j=0;terms[j][0];j++) {
        E n=terms[j][0],co=terms[j][1];
        if(singular && (terms[j][2] || cas_exact_den(n)!=1)) continue;
        if(isint(n,0)) {
            if(terms[j][2]?!append(out,a,neg(co)):!put(out,unit,co)) return false;
            continue;
        }
        if(cas_exact_den(n)==1) {
            if(!transform(env,w,t,POW,num(n))) return false;
        } else {
            *b=*a;
            if(!shift(b,unit,0,n) || !transform(env,w,b,EXP,0)) return false;
        }
        if(terms[j][2]) {
            if(!times(env,b,w,a) || !append(out,b,neg(co))) return false;
        } else if(!append(out,w,co)) return false;
    }
    return true;
}
/* Keep temporary coefficient IDs outside the recursive expand frame. */
static __attribute__((noinline)) bool held_series(Env *env,E f,Jet *r,int depth)
{
    CasCheckpoint cp=cas_checkpoint();
    bool ok=abel(env,f,r,depth);
    scratch_release(cp.mem);
    if(ok) {
        /* Reclaim intermediate series before expanding a sibling.
           The independently introduced axes share the same pool. */
        E ids[N];
        for(int j=0;j<r->n;j++) ids[j]=r->t[j].c;
        CasRange keep[]={{ids,r->n},{env->weight,X}};
        cas_retain_ranges(cp.pool,keep,2);
        for(int j=0;j<r->n;j++) r->t[j].c=ids[j];
    }
    return ok;
}

static bool expand(Env *env,E f,Jet *r,int depth) {
    if(depth>22 || --env->budget<0) return false;
    tick();
    *r=(Jet){0};
    if(f==env->x) {
        Key k=unit;k.p[X]=env->dir;
        return (!env->center || put(r,unit,env->center)) && put(r,k,integer(env->side));
    }
    int k=op(f);
    if(env->center) {
        if(k==PIECE) return held_series(env,f,r,depth);
        if(k==ZETA_FN && depends(left(f),env->x)) {
            int m=scratch_mark();
            Jet *h=scratch_try(sizeof *h);
            E p=h?moving_order(env,left(f),h,depth):0;
            bool ok=isint(p,1) && transform(env,r,h,POW,-1) && put(r,unit,node(EULERG,0,0));
            if(ok) truncate_at(r,h->t[0].key);
            scratch_release(m);
            return ok;
        }
        if(k==PI || k==EULERG || (k==ZETA_FN && cas_exact_num(left(f))>0 && !isint(left(f),1)))
            return put(r,unit,f);
    }
    if(k==NUM || k==EULER || (k==SQRT && op(left(f))==PI) || (k==LOG && cas_strict_sign(f))
       || (k==EXP && op(left(f))==NUM)) return put(r,unit,f);
    if(!env->center && !depends(f,env->x) && (k<ADD || k>NEG || !contains_kind(f,LOG))) return false;
    if(env->shifts && !env->center && (((k==ADD || k==SUB) && gamma_term(f)) ||
       ((k==DIV || k==MUL || k==LOG) && contains_kind(f,GAMMA_FN))) &&
       displaced(env,r,f,depth)) return true;
    if(k==PSI720 || k==EINT || k==ERF_FN || k==ERFI_FN ||
       (k==DIV && op(left(f))==GAMMA_FN && op(right(f))==GAMMA_FN) ||
       (k==SUB && op(left(f))==PSI720 && op(right(f))==PSI720 &&
        left(left(f))==left(right(f))) ||
       (k==SUB && op(left(f))==LOG && op(right(f))==LOG &&
        op(left(left(f)))==GAMMA_FN && op(left(right(f)))==GAMMA_FN)) {
        int mem=scratch_mark();
        bool ok=special(env,r,f,depth);
        scratch_release(mem);
        return ok;
    }
    bool wave=(k>=SINH && k<=TANH) || ((k>=SIN && k<=TAN) && !cas_degrees());
    if(!wave && k!=LOG && k!=ABS && k!=EXP && k!=SQRT && (k<ADD || k>NEG)) return false;
    int m=scratch_mark();
    /* Long left-associated sums can reuse the caller's result.
       Reserve the right temporary only while it is actually live. */
    bool sum=k==ADD || k==SUB;
    Jet *a=sum?r:scratch_try(sizeof *a);
    if(!a || !expand(env,left(f),a,depth+1)) return false;
    bool ok=false;
    E e=right(f);
    bool whole=k==POW && cas_exact_den(e)==1 && num(e)>=-64 && num(e)<=64;
    Jet *b=NULL;
    if((e && !whole) || k==SQRT || k==TAN || k==TANH) {
        b=scratch_try(sizeof *b);
        if(!b) return false;
    }
    if(k==NEG) ok=append(r,a,integer(-1));
    else if(k==ABS) {
        int s=a->n?cas_strict_sign(a->t[0].c):0;
        ok=s && append(r,a,integer(s));
    } else if(k==SQRT) {
        /* The logarithm requires a strictly positive leading sign.
           Keep only exponents representable on the same axes. */
        ok=transform(env,b,a,LOG,0) && shift(b,unit,0,rat(1,2)) && transform(env,r,b,EXP,0);
    } else if(k==TAN || k==TANH) {
        Jet *c=scratch_try(sizeof *c);
        ok=c && transform(env,b,a,k==TAN?COS:COSH,0)
             && transform(env,c,b,POW,-1)
             && transform(env,b,a,k==TAN?SIN:SINH,0) && times(env,r,c,b);
    } else if(wave || k==LOG || k==EXP) ok=transform(env,r,a,k,0);
    else if(whole) ok=transform(env,r,a,k,num(e));
    else if(b && expand(env,e,b,depth+1)) {
        if(sum) ok=append(r,b,integer(k==ADD?1:-1));
        else if(k==MUL) ok=times(env,r,a,b);
        else {
            Jet *t=scratch_try(sizeof *t);
            if(env->center && !depth && k==DIV && b->n>1)
                truncate_at(b,b->t[1].key);
            if(k==DIV) ok=t && transform(env,t,b,POW,-1) && times(env,r,a,t);
            if(k==POW) ok=t && transform(env,t,a,LOG,0) && times(env,r,t,b)
                          && transform(env,t,r,EXP,0);
            if(k==POW && ok) *r=*t;
        }
    }
    scratch_release(m);
    return ok;
}
static int scans(E f,E x,int *count) {
    if(op(f)==PSI720 || op(f)==GAMMA_FN) { (*count)++; return 3; }
    if(op(f)<ADD) return 0;
    if((op(f)==POW && depends(right(f),x)) || op(f)==EINT || op(f)==ERF_FN || op(f)==ERFI_FN ||
       op(f)==SINT || op(f)==CINT || op(f)==FRESNEL_C || op(f)==FRESNEL_S) return 3;
    return (op(f)==LOG || op(f)==EXP)+scans(left(f),x,count)+scans(right(f),x,count);
}
/* When every occurrence of x lies inside the same logarithm,
   exponential or pole, use its proved side as a common coordinate.
   In exp(-exp(1/sin x)), replacing the inner exponential by any
   finite Laurent tail would give an unbounded exponent error. */
static bool outside(E f,E u,E x) {
    if(f==u) return false;
    if(op(f)<ADD) return f==x;
    tick();
    return outside(left(f),u,x) || (right(f) && outside(right(f),u,x));
}
static void shared_axis(Env *env,E f,Jet *work) {
    E p=f,x=env->x;
    bool denominator=false;
    for(int i=0;i<18 && op(p)>=ADD;i++) {
        int k=op(p);
        if(p!=f && (env->center?!contains_kind(p,FINITE_SUM):
                  (k==LOG || k==EXP || k==DIV || denominator)) && !outside(f,p,x)) {
            int mem=scratch_mark();
            E h=p;
            while(!env->center && op(h)==EXP) h=left(h);
            bool ok=expand(env,h,work,0) && work->n;
            scratch_release(mem);
            int d=ok?compare(work->t[0].key,unit):0;
            int sign=d?cas_strict_sign(work->t[0].c):0;
            if(sign && (h==p || (d>0 && sign>0))) {
                int n=grid(env);
                *env=(Env){.x=p,.dir=d>0?n:-n,.side=sign,.budget=env->budget,
                           .center=env->center?Z:0,.shifts=env->shifts};
                return;
            }
        }
        bool lhs=depends(left(p),x);
        denominator=k==DIV && !lhs;
        p=lhs?left(p):right(p);
    }
}
/* A polynomial of degree d in sin P and cos P has frequencies -d..d.
   Its coefficients are determined exactly by 2d+1 distinct points of
   the circle (multiply by exp(i*d*P) to obtain an ordinary polynomial).
   Evaluate the same Laurent algebra at each point. A common finite limit
   then holds uniformly by the fixed inverse interpolation matrix.
   This is not a test at selected numerical values of the input.
   Denominators must be phase-free monomials, and the remainders from
   integration by parts are uniform for the entire real circle. */
typedef struct {
    Env *env;
    E arg,c,s;
    Term u;
    int xscale;
    bool fresnel;
} Orbit;

static bool integral_wave(int k) {
    return k==SINT || k==CINT || k==FRESNEL_S || k==FRESNEL_C;
}
static E locate_wave(E f) {
    tick();
    if(op(f)<ADD) return 0;
    if(integral_wave(op(f))) return f;
    E g=locate_wave(left(f));
    return g || !right(f)?g:locate_wave(right(f));
}
/* Only the X component is a growth order in this calculation. The next
   component records exact powers of pi, never an asymptotic scale. */
static bool monomial_jet(const Jet *a) {
    return a->n==1 && !a->cut && cas_exact_num(a->t[0].c);
}
static __attribute__((noinline)) bool oscillating_tail(Orbit *w,Jet *r,int k,int dir) {
    Term u=w->u;
    if(dir<0) u.c=neg(u.c);
    int sign=num(u.c)>0?1:-1;
    bool cosine=k==CINT || k==FRESNEL_C;
    int stride=w->fresnel?2:1;
    Key key=unit;
    if(k==SINT) key.p[X+1]=1;
    if(k!=CINT && !put(r,key,rat(sign,2))) return false;
    key=unit;
    E c=divide(O,u.c);
    if(op(c)!=NUM) return false;
    E s=!w->fresnel && dir<0?neg(w->s):w->s;
    /* Ci: sin(P)/u - cos(P)/u^2 - 2 sin(P)/u^3 + ...
       Si: -cos(P)/u - sin(P)/u^2 + 2 cos(P)/u^3 + ...
       For Fresnel C,S replace u^(-j-1) j! by
       u^(-2j-1) (2j-1)!! / pi^(j+1). */
    for(int j=0;j<N;j++) {
        if(!step(&key,unit,u.key,-1-stride*j)) return false;
        if(w->fresnel) key.p[X+1]=-1-j;
        E h=(cosine!=!!(j&1))?s:w->c;
        if(((j+(cosine?1:2))&2)!=0) h=neg(h);
        if(!put(r,key,mul(c,h))) return false;
        if(j+1<N) {
            c=mul(c,integer(stride*j+1));
            c=divide(c,u.c);
            if(stride==2) c=divide(c,u.c);
            if(op(c)!=NUM) { truncate_at(r,key);return true; }
        }
    }
    if(!step(&key,unit,u.key,-1-stride*N)) return false;
    truncate_at(r,key);
    return true;
}
/* Powers and exponentials can be combined by ordinary input
   simplification. Accept only exact integer moments of the same
   argument. No asymptotic equivalence suffices inside a phase. */
static __attribute__((noinline)) bool moment(Orbit *w,E f,Jet *r) {
    E a=w->arg,n=0;
    if(op(a)==SQRT && f==left(a)) n=integer(2);
    if(op(a)==POW && op(f)==POW && left(a)==left(f) &&
       cas_exact_num(right(a)) && op(right(f))==NUM)
        n=divide(right(f),right(a));
    if(op(a)==EXP && op(f)==EXP) {
        E u=left(a),v=left(f);
        if(op(v)==MUL && right(v)==u) n=left(v);
        if(op(v)==MUL && left(v)==u) n=right(v);
        if(op(v)==DIV && op(u)==DIV && right(v)==right(u) &&
           cas_exact_num(left(u)) && op(left(v))==NUM)
            n=divide(left(v),left(u));
    }
    if(!n || cas_exact_den(n)!=1 || num(n)<-128 || num(n)>128) return false;
    Key k;
    return step(&k,unit,w->u.key,num(n)) && put(r,k,power(w->u.c,n));
}
static __attribute__((noinline)) int rotate(Orbit *w,Jet *r,int k) {
    Term phase=w->u;
    if(w->fresnel) {
        if(!step(&phase.key,unit,w->u.key,2)) return -1;
        phase.key.p[X+1]=1;
        phase.c=divide(mul(phase.c,phase.c),integer(2));
        if(op(phase.c)!=NUM) return -1;
    }
    if(!r->n || r->n>2 || r->cut || compare(phase.key,r->t[0].key)) return -1;
    E n=divide(r->t[0].c,phase.c);
    if(cas_exact_den(n)!=1 || num(n)<-4 || num(n)>4 || !num(n)) return -1;
    int m=num(n),turn=0;
    if(r->n==2) {
        Key pi=unit;
        pi.p[X+1]=1;
        E shift=cas_scale(2,r->t[1].c);
        if(compare(pi,r->t[1].key) || cas_exact_den(shift)!=1) return -1;
        turn=num(shift)&3;
    }
    E c=O,s=Z;
    int d=m<0?-m:m;
    for(int j=0;j<d;j++) {
        E temp=sub(mul(c,w->c),mul(s,w->s));
        s=add(mul(s,w->c),mul(c,w->s));
        c=temp;
        if(op(c)!=NUM || op(s)!=NUM) return -1;
    }
    if(m<0) s=neg(s);
    for(int i=0;i<turn;i++) { E t=c; c=neg(s); s=t; }
    *r=(Jet){0};
    return put(r,unit,k==SIN?s:c)?d:-1;
}
/* Keep the recursive reader's SH stack frame small. */
enum { READ_CHILDREN=-2 };
static __attribute__((noinline)) int orbit_atom(Orbit *w,E f,Jet *r) {
    if(f==w->arg) return put(r,w->u.key,w->u.c)?0:-1;
    if(moment(w,f,r)) return 0;
    int k=op(f);
    if(k==NUM || k==PI || (w->xscale && f==w->env->x)) {
        Key t=unit;
        if(k==PI) t.p[X+1]=1;
        if(k==VAR) t.p[X]=w->xscale;
        return put(r,t,k==PI?O:k==NUM?f:integer(w->env->side))?0:-1;
    }
    E a=left(f);
    if(integral_wave(k)) {
        if(w->fresnel!=(k==FRESNEL_C || k==FRESNEL_S)) return -1;
        int dir=op(a)==NEG?-1:1;
        if((dir<0?left(a):a)!=w->arg) return -1;
        return oscillating_tail(w,r,k,dir)?1:-1;
    }
    return (k<ADD || k>NEG) && k!=SIN && k!=COS?-1:READ_CHILDREN;
}
static __attribute__((noinline)) int orbit_op(Orbit *w,Jet *r,int k,E b,int p,Jet *v,int q) {
    int d=-1;
    if(k==NEG) return shift(r,unit,0,integer(-1))?p:-1;
    if(k==POW) {
        if(cas_exact_den(b)!=1 || num(b)<-128 || num(b)>128) return -1;
        int n=num(b);
        if(!p && monomial_jet(r)) {
            Term t=r->t[0];
            if(!step(&t.key,unit,t.key,n)) return -1;
            t.c=power(t.c,b);
            if(op(t.c)!=NUM) return -1;
            r->t[0]=t;
            d=0;
        } else {
            if(n<1 || n>4 || n*p>4) return -1;
            *v=*r;
            Jet *tmp=n>1?scratch_try(sizeof *tmp):NULL;
            for(int j=1;j<n;j++) {
                if(!tmp || !times(w->env,tmp,v,r)) return -1;
                *r=*tmp;
            }
            d=n*p;
        }
    } else {
        if(k==DIV) {
            if(q || !monomial_jet(v)) return -1;
            Term t=v->t[0];
            if(shift(r,t.key,-1,divide(O,t.c))) d=p;
        } else if(k==MUL) {
            Jet *tmp=scratch_try(sizeof *tmp);
            if(!tmp || p+q>4 || !times(w->env,tmp,r,v)) return -1;
            *r=*tmp;
            d=p+q;
        } else if(append(r,v,integer(k==SUB?-1:1))) d=p>q?p:q;
    }
    return d;
}
/* Return the harmonic degree, or -1 if the expression could leave
   this finite polynomial space. */
static int orbit_read(Orbit *w,E f,Jet *r,int depth) {
    if(depth>30 || --w->env->budget<0) return -1;
    tick();
    *r=(Jet){0};
    int q=orbit_atom(w,f,r);
    if(q!=READ_CHILDREN) return q;
    int k=op(f);
    E a=left(f),b=right(f);
    int p=orbit_read(w,a,r,depth+1);
    if(p<0) return -1;
    if(k==SIN || k==COS) return p || cas_degrees()?-1:rotate(w,r,k);
    int m=scratch_mark();
    Jet *v=k==NEG?NULL:scratch_try(sizeof *v);
    if(!v && k!=NEG) return -1;
    if(k!=POW && k!=NEG) {
        q=orbit_read(w,b,v,depth+1);
        if(q<0) return -1;
    }
    int d=orbit_op(w,r,k,b,p,v,q);
    scratch_release(m);
    return d;
}
static E orbit_value(const Jet *a,int *order,bool leading) {
    *order=a->n && (leading || a->t[0].key.p[X]>0)?a->t[0].key.p[X]:0;
    if(a->cut && a->error.p[X]>=*order) return 0;
    E y=Z;
    for(int i=0;i<a->n && a->t[i].key.p[X]==*order;i++) {
        Term t=a->t[i];
        int p=t.key.p[X+1];
        if(p< -64 || p>64 || op(t.c)!=NUM) return 0;
        E h=power(cas_pi(),integer(p<0?-p:p));
        y=add(y,p<0?divide(t.c,h):mul(t.c,h));
    }
    return contains_kind(y,REAL)?0:y;
}
/* Extract a polynomial limit. In a product, quotient or radical the
   caller can instead require a common nonzero leading coefficient
   and its power, including negative powers. */
static E project(Orbit *w,E f,Jet *work,E *exponent) {
    E answer=0;
    int order=0,degree=0;
    for(int j=0;j<=2*degree;j++) {
        /* Four cardinal directions and five rational rotations. */
        static const signed char rays[9][3]={{1,0,1},{-1,0,1},{0,1,1},{0,-1,1},
          {3,4,5},{-3,4,5},{3,-4,5},{-3,-4,5},{4,3,5}};
        CasCheckpoint mark=cas_checkpoint();
        w->c=rat(rays[j][0],rays[j][2]);
        w->s=rat(rays[j][1],rays[j][2]);
        int d=orbit_read(w,f,work,0);
        scratch_release(mark.mem);
        int p;
        E v=d<0?0:orbit_value(work,&p,exponent!=NULL);
        if(!v) { rewind_pool(mark.pool); return 0; }
        if(!j) {
            degree=d;
            order=p;
            answer=retain_expr(mark.pool,v);
        } else {
            if(d!=degree) return 0;
            if(p!=order || answer!=v) {
                if(exponent) return 0;
                int s=p?cas_strict_sign(v):0,u=order?cas_strict_sign(answer):0;
                if((!p && !order && cas_strict_sign(sub(v,answer))) ||
                   (s && (!order || s*u<0)) || (u && !p)) return fail("No limit");
                return 0;
            }
            rewind_pool(mark.pool);
        }
    }
    if(exponent) {
        *exponent=integer(order);
        return cas_strict_sign(answer)?answer:0;
    }
    if(!order) return answer;
    int s=cas_strict_sign(answer);
    return s?cas_scale(s,node(INF,0,0)):0;
}
static E envelope(Orbit *w,E f,Jet *work,E *p,int depth) {
    if(depth>18) return 0;
    int k=op(f);
    E a=left(f),b=right(f);
    E direct=project(w,f,work,p);
    if(direct || (k!=MUL && k!=DIV && k!=ABS && k!=NEG && k!=SQRT && k!=POW))
        return direct;
    E u=envelope(w,a,work,p,depth+1);
    if(!u) return 0;
    if(k==ABS || k==NEG) return unary(k,u);
    E q,v;
    if(k==MUL || k==DIV) {
        v=envelope(w,b,work,&q,depth+1);
        if(!v) return 0;
        *p=binary(k==MUL?ADD:SUB,*p,q);
        v=binary(k,u,v);
    } else {
        q=k==SQRT?rat(1,2):b;
        if(op(q)!=NUM || num(q)<-64 || num(q)>64 || (den(q)>1 && cas_strict_sign(u)!=1))
            return 0;
        *p=mul(*p,q);
        if(q==rat(1,2) && op(u)==DIV && op(right(u))==POW &&
           left(right(u))==cas_pi() && isint(right(right(u)),2))
            v=divide(unary(SQRT,left(u)),cas_pi());
        else v=k==SQRT?unary(SQRT,u):power(u,q);
    }
    return op(*p)==NUM && !contains_kind(v,REAL)?v:0;
}
static E circular_limit(Env *env,E f,Jet *work) {
    if(integral_wave(op(f)) || (op(f)==NEG && integral_wave(op(left(f))))) return 0;
    E h=locate_wave(f);
    if(!h) return 0;
    E a=left(h);
    if(op(a)==NEG) a=left(a);
    E test=a;
    while(op(test)==SQRT || op(test)==EXP) test=left(test);
    if(!expand(env,test,work,0) || !work->n || compare(work->t[0].key,unit)<=0) return 0;
    int sign=cas_strict_sign(work->t[0].c);
    if(!sign || (a!=test && sign<0)) return 0;
    Orbit w={.env=env,.arg=a,.fresnel=op(h)==FRESNEL_C || op(h)==FRESNEL_S};
    Term t=work->t[0];
    Key key=unit;
    key.p[X]=t.key.p[X];
    /* A tower of square roots may introduce half powers. Measure
       both the phase and every external x on a common integral grid. */
    E base=a;
    int scale=1;
    while(op(base)==SQRT && scale<128 && cas_exact_num(t.c)>0) {
        scale*=2;
        base=left(base);
        t.c=unary(SQRT,t.c);
    }
    if(base==test && monomial_jet(work) && !compare(t.key,key) && cas_exact_num(t.c)) {
        w.xscale=scale*env->dir;
        w.u=t;
    } else {
        key.p[X]=1;
        w.u=(Term){key,integer(sign)};
    }
    CasCheckpoint mark=cas_checkpoint();
    E result=project(&w,f,work,NULL);
    if(result) return result;
    cas_rewind(mark.mem,mark.pool);
    E p,c=envelope(&w,f,work,&p,0);
    if(!c) return 0;
    if(num(p)<0) return Z;
    if(!num(p)) return c;
    int s=cas_strict_sign(c);
    return s?cas_scale(s,node(INF,0,0)):0;
}
E cas_log_jet710(E f,E x,E at,int side) {
    int count=0;
    if((!isint(at,0) && op(at)!=INF) || (isint(at,0) && !side) ||
       cas_sum_parameters(f,x) || contains_kind(f,REAL) || scans(f,x,&count)<2) return 0;
    int dir=op(at)==INF?1:-1;
    if(count>=3 && contains_kind(f,SQRT)) dir*=2;
    if(op(at)==INF) side=1;
    /* The logarithm of a bare Gamma quotient suffices even if its
       exponential grows more slowly than every positive power. */
    bool ratio=op(f)==DIV && op(left(f))==GAMMA_FN && op(right(f))==GAMMA_FN;
    if(ratio) f=node(SUB,node(LOG,left(f),0),node(LOG,right(f),0));
    Jet jet;
    /* If all x-dependence is through a single small u, first prove its
       sign and decay in the mixed-scale chart. The ordinary series in
       |u| can then keep more terms than the fixed mixed jet. */
    E den=right(f);
    if(op(f)==DIV && op(den)==POW && cas_exact_den(right(den))==1 &&
       num(right(den))>=N && num(right(den))<=64 && !cas_degrees()) {
        E u=left(den);
        if(u!=x && depends(u,x) && !outside(left(f),u,x)) {
            CasCheckpoint cp=cas_checkpoint();
            Env first={.x=x,.dir=dir*24,.side=side,.budget=4096,.shifts=count>=3};
            int s=expand(&first,u,&jet,0) && jet.n && compare(jet.t[0].key,unit)<0?
                cas_strict_sign(jet.t[0].c):0;
            cas_rewind(cp.mem,cp.pool);
            if(s) {
                extern E cas_limit_lead(E,E,E*,bool);
                E g=subst(f,u,s>0?x:neg(x));
                E p,c=cas_limit_lead(g,x,&p,false);
                if(c && op(p)==NUM && num(p)>=0) return retain_expr(cp.pool,num(p)?Z:c);
                cas_rewind(cp.mem,cp.pool);
            }
        }
    }
    Env env={.x=x,.dir=dir,.side=side,.budget=4096,.shifts=count>=3};
    if(contains_kind(f,SINT) || contains_kind(f,CINT) || contains_kind(f,FRESNEL_C) ||
       contains_kind(f,FRESNEL_S)) return circular_limit(&env,f,&jet);
    if((contains_kind(f,LOG) || contains_kind(f,EXP)) && (contains_kind(f,GAMMA_FN) || contains_kind(f,PSI720) ||
       contains_kind(f,EINT) || contains_kind(f,ERF_FN) || contains_kind(f,ERFI_FN)))
        shared_axis(&env,f,&jet);
    int mem=scratch_mark();
    if(!expand(&env,f,&jet,0)) { scratch_release(mem); return 0; }
    if(!jet.n) return !jet.cut || compare(jet.error,unit)<0?(ratio?O:Z):0;
    Term lead=jet.t[0];
    int d=compare(lead.key,unit);
    if(d<0) return ratio?O:Z;
    if(!d) {
        if(ratio) return isint(lead.c,-1)?divide(O,node(EULER,0,0)):unary(EXP,lead.c);
        if(op(lead.c)==EXP && isint(left(lead.c),-1) && contains_kind(f,LOG))
            return divide(O,node(EULER,0,0));
        return lead.c;
    }
    int s=cas_strict_sign(lead.c);
    if(ratio && s<0) return Z;
    return s?cas_scale(s,node(INF,0,0)):0;
}

/* Retry a held series on a mixed scale, after the dedicated
   monomial and rational-coordinate methods. A finer grid can admit
   halves, thirds, fourths and sixths without changing the ray. */
E cas_abel_jet733(E f,E x,E at,int side)
{
    if(contains_kind(f,REAL) || contains_kind(f,IMAG)) return 0;
    CasCheckpoint saved=cas_checkpoint();
    for(int d=1;d<=24;d*=24) {
        Env env={.x=x,.dir=at?-d:d,.side=side,.budget=8192,.center=at?at:Z};
        Jet r;
        E y=0;
        shared_axis(&env,f,&r);
        if(expand(&env,f,&r,0)) {
            if(!r.n) y=!r.cut || compare(r.error,unit)<0?Z:0;
            else {
                Term t=r.t[0];
                int z=compare(t.key,unit);
                int s=z>0?cas_strict_sign(t.c):0;
                y=z<0?Z:!z?t.c:s?cas_scale(s,node(INF,0,0)):0;
            }
        }
        scratch_release(saved.mem);
        if(y) return retain_expr(saved.pool,y);
        rewind_pool(saved.pool);
    }
    return 0;
}
