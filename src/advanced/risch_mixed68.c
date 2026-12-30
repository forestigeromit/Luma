/* Normal poles of arbitrary shape in independent logarithmic, angular
   and exponential generators.  Liouville plus trace writes an elementary
   differential as Dv + sum c_i Dv_i/v_i in this field over C. Translate
   the primitives, scale exponentials and rotate the sin/cos pairs. Their
   infinitesimal generator delta fixes constants and commutes with D, so
   delta(f) MUST be an exact rational derivative.

   At a point of P=0 with DP nonzero, expand along the D-flow. A rational
   derivative cannot have a nonzero coefficient of t^-1. This obstruction
   does not require linearity, irreducibility, or factoring P. Compute the
   jet over F_p with one dual direction. All divisions must be units and
   all factorials below p. DP!=0 makes the chosen point smooth, hence it
   lifts to characteristic zero by Hensel's lemma. Equivalently work at
   the generic point of its component, then specialize the residue.
   A nonzero reduction disproves a zero in characteristic zero. A zero
   reduction is inconclusive and never a reason to accept an integral. */
#include "angle_field.h"

enum { PRIME=127, LIMIT=6, DEPTH=30 };
typedef struct { uint8_t a,b; } Dual;
typedef struct { E u,rate,root,condition; uint8_t type,order,scale; bool positive; QPoly base; QFrac h; Dual *v,*c; } Generator;
typedef struct {
    E x;
    int count,n,w,high;
    Generator g[LIMIT];
    Dual *tmp;
    uint8_t inv[PRIME];
} Flow;

static int family(int k) { return k==SIN?2:k==EXP || k==SQRT?1:0; }
static bool angle(int k) { return k==SIN || k==COS || k==TAN; }

/* Normalize integer harmonics before proving independence. */
static E argument(E f,int *mult) {
    E a=left(f);
    *mult=1;
    if(op(f)==LOG) return op(a)==ABS?left(a):a;
    if(op(f)==ATAN || op(f)==ASIN || op(f)==ACOS || op(f)==SQRT) return a;
    if(op(f)==POW) { *mult=num(right(f)); return a; }
    if(op(a)==NEG) { *mult=-1; return left(a); }
    if(op(f)==EXP && op(a)==MUL && cas_exact_den(left(a))==1) {
        *mult=num(left(a));
        return right(a);
    }
    return a;
}

static int order(E f) {
    if(op(f)==SQRT) return 2;
    return op(f)==POW && cas_exact_den(right(f))>1?den(right(f)):0;
}
/* exp(V) and exp(V/d) use one coordinate Z=exp(V/d). A
   positive power Z^k in atan has a private primitive 4k-th root
   of unity among its poles for maximal k. Descend in k to prove
   independence even when two smaller pole sets intersect. */
static int divisor(int k,E *u) {
    if(k!=EXP || op(*u)!=DIV) return 1;
    E d=right(*u);
    if(cas_exact_den(d)!=1 || num(d)<2 || num(d)>64) return 1;
    *u=left(*u);
    return num(d);
}
static bool gather(Flow *s,E f) {
    tick();
    int k=op(f);
    if(f==s->x || k==NUM || k==WIDE) return true;
    int d=order(f);
    if(d>ROOT_DEG) return false;
    if(d) k=SQRT;
    if(k>=ADD && k<=NEG) {
        if(k==POW && (cas_exact_den(right(f))!=1)) return false;
        return gather(s,left(f)) && (!right(f) || gather(s,right(f)));
    }
    if(!angle(k) && k!=LOG && k!=ATAN && k!=EXP && k!=ASIN && k!=ACOS && !d) return false;
    int mult;
    E u=argument(f,&mult);
    if(mult< -1024 || mult>1024) return false;
    if(angle(k)) k=SIN;
    int scale=divisor(k,&u);
    for(int i=0;i<s->count;i++)
        if(s->g[i].type==k && s->g[i].u==u) {
            if(s->g[i].order!=d) return false;
            if(scale!=1) {
                if(s->g[i].scale!=1 && s->g[i].scale!=scale) return false;
                s->g[i].scale=scale;
            }
            if(k==LOG && op(left(f))!=ABS) s->g[i].positive=true;
            return true;
        }
    if(s->count==LIMIT) return false;
    Generator *g=s->g+s->count++;
    g->type=k; g->u=u; g->order=d; g->scale=scale;
    if(k==LOG && op(left(f))!=ABS) g->positive=true;
    return true;
}

/* Add higher primitives or exponentials over rational-rate generators.
   asin and acos of a nonconstant rational u have nonzero residues
   over poles of u after adjoining sqrt(1-u^2). Exponentials of
   nonconstant algebraic arguments have an essential singularity,
   and logarithms of those arguments have nonzero residues.
   Rates from exp(atan) have opposite imaginary residues in a conjugate
   pair, whereas circular logarithmic phases give equal ones.
   Primitive upper arguments have simple poles at B=0 (log)
   or B=+/-i (atan), disjoint for distinct independent parents or
   distinct types over the same B. No derivative has such a pole.
   Products of exp(exp(u)) have positive-degree logarithmic rate
   in independent exponential parents. For exp(atan(u)), a nonzero
   integral combination of the parent rates has nonreal residues by
   the lower rank test. Neither can be a logarithmic derivative.
   Apply the dual direction only in the upper generators. */
/* The odd part of dlog(A+Y) under Y -> -Y is half the logarithmic
   differential of (A+Y)/(A-Y). With A rational nonzero and Y a
   genuine square root it has a nonzero residue. d atan(Y) is odd
   with purely imaginary residues. Only one primitive of either kind
   per Y is admitted. The odd exact dY cannot be a logarithmic
   derivative. Independent flips of different Y are proved by covers.
   A positive A is also sufficient for A+Y>0 on the real branch. */
static E shift(E u,E *root) {
    if(op(u)!=ADD) return 0;
    if(op(right(u))==SQRT) { *root=right(u); return left(u); }
    if(op(left(u))==SQRT) { *root=left(u); return right(u); }
    return 0;
}
static int layer(const Generator *g) {
    return g->root?1:g->rate?2:0;
}
static bool prepare(Flow *s) {
    int count=0,initial=s->count;
    for(int i=0;i<initial;i++) if(!s->g[i].order) count++;
    if(!count) return false;
    /* Visit appended parents too, irrespective of their input order. */
    for(int top=0;top<s->count;top++) {
        Generator *g=s->g+top;
        if(g->order) continue;
        E u=g->u,x=s->x;
        int k=g->type,l=op(u);
        if(k==SIN) continue;
        QFrac a;
        if(k==ASIN || k==ACOS) {
            if(count!=1 || !qf_read(u,x,&a) || (!a.p.d && !a.q.d)) return false;
        } else if(l==LOG || l==ATAN || l==EXP) {
            E h=left(u),root=0;
            if((k==EXP && l==LOG) || (k==LOG && l==EXP)) return false;
            int mult;
            if(argument(u,&mult)!=h || mult!=1) return false;
            E t=l==LOG?shift(h,&root):0;
            if(t) h=t;
            else if(l!=LOG && op(h)==SQRT) h=integer(1);
            else if(!qf_read(h,x,&a) || (!a.p.d && !a.q.d)) return false;
            if(k==LOG) g->condition=l==LOG?sub(h,integer(1)):h;
            /* Keep the parent's square in this basis. Simplifying it to
               exp(2*h) can create a dependent, differently scaled atom. */
            if(k==ATAN && l==EXP)
                g->rate=divide(diff(u,x),add(integer(1),node(POW,u,integer(2))));
        } else {
            E root=0,h=shift(u,&root);
            if(l==SQRT && (k==ATAN || k==EXP)) root=u;
            else if(!h) continue;
            else {
                if(!qf_read(h,x,&a)) return false;
                if(k==LOG) {
                    if(qp_zero(&a.p)) return false;
                    g->condition=cas_exact_num(h)<0?sub(left(root),mul(h,h)):h;
                } else if(count!=1) return false;
            }
            for(int j=0;j<top;j++)
                if(s->g[j].root==root && family(k)==family(s->g[j].type)) return false;
            g->root=root;
        }
        if(!g->rate) g->rate=diff(k==EXP?u:node(k,u,0),x);
        if(top<initial && (!s->high || layer(g)>layer(s->g+s->high-1))) s->high=top+1;
        if(!gather(s,u) || !gather(s,g->rate)) return false;
    }
    return true;
}

/* Peel one radical at a time. A simple zero away from every other
   branch locus is unramified in the remaining compositum. Eisenstein
   in this valuation gives the full extension degree even over
   algebraically closed constants. The order of input terms is immaterial. */
static bool covers(const Flow *s) {
    unsigned todo=0;
    for(int i=0;i<s->count;i++) if(s->g[i].order) todo|=1u<<i;
    while(todo) {
        unsigned progress=0;
        for(int i=0;i<s->count;i++) if(todo&(1u<<i)) {
            QPoly t=s->g[i].base,h;
            for(int j=0;j<s->count && t.d;j++) if(i!=j && (todo&(1u<<j))) {
                if(!qp_gcd(&h,&t,&s->g[j].base) || !qp_div(&t,&t,&h)) return false;
            }
            if(t.d) progress|=1u<<i;
        }
        if(!progress) return false;
        todo&=~progress;
    }
    return true;
}

static bool cover(Flow *s,int i,QFrac *a,QFrac *d) {
    Generator *g=s->g+i;
    if(a->q.d || !a->p.d || !qp_scale(&d->p,rat(1,g->order))) return false;
    g->base=a->p;
    QPoly h;
    return qp_gcd(&h,&a->p,&d->p) && !h.d && qf_op(&g->h,DIV,d,a);
}

/* Log and atan rates are proper fractions with simple poles. A rational
   derivative has none of their residues. Independent rates therefore
   give independent primitives. Exponential and circular phases are real
   rational functions, so a nontrivial integral combination of their
   logarithmic rates is a nonzero exact rational differential, never a
   logarithmic derivative. A circular log argument can add imaginary
   residues but none can be a nonzero integer. Once all residues have
   vanished only rational exact differentials are left. Real and
   imaginary ranks are independent. */
static bool certify(Flow *s) {
    if(!prepare(s)) return false;
    for(int i=0;i<s->count;i++) if(s->g[i].rate && s->g[i].scale!=1) return false;
    const QPoly *pos[LIMIT];
    QFrac *v=scratch_try((s->count+1)*sizeof *v);
    if(!v) return false;
    int cnt=0;
    /* A strict log may be discovered after log(abs(u)). Collect
       conditions only once every parent has been merged. */
    for(int i=0;i<s->count;i++) {
        Generator *g=s->g+i;
        if(!g->rate || !g->positive) continue;
        QPoly *p=scratch_try(sizeof *p);
        if(!g->condition || !p || !qf_read(g->condition,s->x,v) || !qp_mul(p,&v->p,&v->q)) return false;
        pos[cnt++]=p;
    }
    for(int j=0;j<3;j++) {
        int n=0;
        for(int i=0;i<s->count;i++) {
            Generator *g=s->g+i;
            if(g->rate || family(g->type)!=j) continue;
            if(g->type==ASIN || g->type==ACOS) return false;
            QFrac *a=v+s->count,*d=v+n++;
            E u=g->u;
            bool log_phase=j==2 && op(u)==LOG;
            if(log_phase) {
                u=left(u);
                if(op(u)==ABS) u=left(u);
                else g->positive=true;
            }
            if(!qf_read(u,s->x,a) || !qf_deriv(d,a) || qp_zero(&d->p)) return false;
            if(g->scale!=1 && !qp_scale(&d->p,rat(1,g->scale))) return false;
            if(g->order) {
                n--;
                if(!cover(s,i,a,d)) return false;
                if(!(g->order%2)) pos[cnt++]=&g->base;
                continue;
            }
            if(g->positive) {
                QPoly *p=scratch_try(sizeof *p);
                if(!p || !qp_mul(p,&a->p,&a->q)) return false;
                pos[cnt++]=p;
            }
            if(g->type==ATAN) {
                if(!qf_op(a,MUL,a,a) || !qp_addmul(&a->p,&a->q,0,integer(1))) return false;
            }
            if((!j || log_phase) && !qf_op(d,DIV,d,a)) return false;
            g->h=*d;
        }
        if(!angle_full_rank(v,n)) return false;
    }
    return covers(s) && (!cnt || qp_common_interval(pos,cnt)==1);
}

static int rational(Flow *s,E a) {
    if(op(a)==WIDE) return (num64(a)%PRIME+PRIME)%PRIME;
    if(op(a)!=NUM || den(a)%PRIME==0) return -1;
    return ((num(a)%PRIME+PRIME)*s->inv[den(a)%PRIME])%PRIME;
}

/* Cauchy product and division with first order perturbations. */
static bool product(Flow *s,Dual *a,const Dual *b,bool divide) {
    int n=s->n;
    if(divide && !b[0].a) return false;
    for(int i=0;i<n;i++) {
        int k=divide?i:n-1-i;
        int p=0,q=0;
        for(int j=divide;j<=k;j++) {
            p+=a[k-j].a*b[j].a;
            q+=a[k-j].a*b[j].b+a[k-j].b*b[j].a;
        }
        if(divide) {
            int inv=s->inv[b[0].a];
            p=(a[k].a-p%PRIME+PRIME)*inv%PRIME;
            q=(a[k].b-(q+p*b[0].b)%PRIME+PRIME)*inv;
        }
        a[k]=(Dual){p%PRIME,q%PRIME};
    }
    return true;
}
static bool raise_jet(Flow *s,Dual *a,int m,Dual *b) {
    if(m< -1024 || m>1024) return false;
    if(m==1) return true;
    int bytes=s->n*sizeof *a;
    memcpy(b,a,bytes);
    memset(a,0,bytes); a->a=1;
    if(m<0) {
        if(!product(s,a,b,true)) return false;
        memcpy(b,a,bytes);
        memset(a,0,bytes); a->a=1;
        m=-m;
    }
    for(;m;m/=2) {
        if(m&1) product(s,a,b,false);
        if(m>1) product(s,b,b,false);
    }
    return true;
}

static bool eval(Flow *s,E f,Dual *a,int depth) {
    if(depth>=DEPTH) return false;
    int k=op(f),n=s->n;
    Dual *b=a+n;
    if(f==s->x || k==NUM || k==WIDE) {
        int v=f==s->x?s->w:rational(s,f);
        if(v<0) return false;
        memset(a,0,n*sizeof *a);
        a[0].a=v;
        if(f==s->x && n>1) a[1].a=1;
        return true;
    }
    if(order(f)) k=SQRT;
    if(k>NEG) {
        int mult;
        E u=argument(f,&mult);
        int scale=divisor(k,&u);
        for(int i=0;i<s->count;i++) {
            Generator *g=s->g+i;
            if(g->u!=u || g->type!=(angle(k)?SIN:k)) continue;
            memcpy(a,k==COS?g->c:g->v,n*sizeof *a);
            if(k==EXP || k==SQRT) return raise_jet(s,a,mult*g->scale/scale,b);
            if(k==TAN && !product(s,a,g->c,true)) return false;
            if(mult==1 || k==COS) return true;
            k=NEG;
            break;
        }
        if(k!=NEG) return false;
    } else if(!eval(s,left(f),a,depth+1)) return false;
    if(k==POW) return raise_jet(s,a,num(right(f)),b);
    if(k!=NEG && !eval(s,right(f),b,depth+1)) return false;
    if(k==MUL || k==DIV) return product(s,a,b,k==DIV);
    for(int j=0;j<n;j++) {
        int p=k==NEG?0:a[j].a,q=k==NEG?0:a[j].b;
        Dual v=k==NEG?a[j]:b[j];
        a[j]=(Dual){(p+(k==ADD?v.a:PRIME-v.a))%PRIME,(q+(k==ADD?v.b:PRIME-v.b))%PRIME};
    }
    return true;
}

static bool polynomial(Flow *s,const QPoly *p,Dual *a) {
    memset(a,0,s->n*sizeof *a);
    for(int i=p->d;i>=0;i--) {
        int v=rational(s,p->c[i]);
        if(v<0) return false;
        for(int j=s->n-1;j>=0;j--)
            a[j].a=(s->w*a[j].a+(j?a[j-1].a:v))%PRIME;
    }
    return true;
}

/* D x=1. The flow is determined by the rational rates. */
static bool flow(Flow *s,Generator *g,int seed,int step) {
    Dual *v=g->v,*c=g->c,*r=s->tmp,*b=r+s->n;
    int kind=family(g->type);
    int u=seed;
    if(kind==2) {
        int h=s->inv[(1+u*u)%PRIME];
        if(!h) return false;
        v->a=2*u*h%PRIME;
        c->a=(PRIME+1-u*u%PRIME)*h%PRIME;
    } else v->a=u;
    if(s->n==1) return true;
    if(g->rate) {
        if(!eval(s,g->rate,r,0)) return false;
    } else if(!polynomial(s,&g->h.p,r) || !polynomial(s,&g->h.q,b) || !product(s,r,b,true)) return false;
    for(int i=1;i<s->n;i++) {
        int a=0,z=0;
        if(!kind) a=r[i-1].a;
        else for(int j=0;j<i;j++) {
            int h=r[i-1-j].a;
            a+=h*(kind==1?v:c)[j].a;
            if(kind==2) z+=h*v[j].a;
        }
        v[i].a=(a%PRIME)*s->inv[i]%PRIME;
        if(kind==2) c[i].a=(PRIME-z%PRIME)*s->inv[i]%PRIME;
    }
    for(int i=0;i<s->n;i++) {
        v[i].b=step*(!kind?(i==0):kind==1?v[i].a:c[i].a)%PRIME;
        if(kind==2) c[i].b=step*(PRIME-v[i].a)%PRIME;
    }
    return true;
}

/* For f=A/P^m, delta(f)=(delta(A)P-m A delta(P))/P^(m+1).
   The coefficient of degree m after division by (P/t)^(m+1) is its
   residue. The test sees the full numerator, including cancellations. */
static bool residue(Flow *s,E A,E P,int m) {
    Dual *p=s->tmp,*a=p+s->n;
    if(!eval(s,P,p,0) || p->a || !p[1].a || !eval(s,A,a,0)) return false;
    int n=s->n;
    Dual *top=a+n;
    for(int i=0;i<=m;i++) {
        int z=0;
        for(int j=0;j<=i;j++)
            z+=a[j].b*p[i-j].a-m*a[j].a*p[i-j].b;
        top[i]=(Dual){(z%PRIME+PRIME)%PRIME,0};
    }
    s->n=m+1;
    bool ok=raise_jet(s,p+1,m+1,a) && product(s,top,p+1,true) && top[m].a;
    s->n=n;
    return ok;
}
/* The sampled algebraic point must satisfy all defining equations.
   Nonzero roots are smooth since each order is less than PRIME. */
static int root_seed(Flow *s,Generator *g) {
    if(!polynomial(s,&g->base,s->tmp) || !s->tmp->a) return 0;
    for(int j=1;j<PRIME;j++) {
        int a=1,b=j;
        for(int k=g->order;k;k/=2) {
            if(k%2) a=a*b%PRIME;
            b=b*b%PRIME;
        }
        if(a==s->tmp->a) return j;
    }
    return 0;
}

/* Flow in the base generators before evaluating a higher rate. */
static bool point(Flow *s,int seed[],int free,int u,int attempt) {
    int last=s->high?layer(s->g+s->high-1):0;
    for(int pass=0;pass<=last;pass++) {
        for(int i=0;i<s->count;i++) {
            Generator *g=s->g+i;
            if(layer(g)!=pass) continue;
            int step=g->order || pass<last?0:(i+2)*(attempt+1)+i*i;
            if(!flow(s,g,i==free?u:seed[i],step)) return false;
        }
    }
    return true;
}

static bool probe(Flow *s,E a,E p,int m) {
    int n=m+2;
    Dual *buf=scratch_try((2*s->count+DEPTH+3)*n*sizeof *buf);
    if(!buf) return false;
    s->inv[1]=1;
    for(int j=2;j<PRIME;j++) s->inv[j]=PRIME-(PRIME/j*s->inv[PRIME%j])%PRIME;
    for(int i=0;i<s->count;i++) {
        s->g[i].v=buf;
        s->g[i].c=buf+n;
        buf+=2*n;
    }
    s->tmp=buf;
    int roots=0,seed[LIMIT],trials=0;
    for(int attempt=1;attempt<=48 && trials<12;attempt++) {
        int free=s->high?s->high-1:(attempt-1)%s->count;
        if(s->g[free].order) continue;
        s->n=1;
        s->w=(attempt*17+3)%PRIME;
        bool ok=true;
        for(int i=0;i<s->count;i++) {
            Generator *g=s->g+i;
            seed[i]=g->order?root_seed(s,g):(i*13+attempt*7+1)%PRIME;
            if(!seed[i]) ok=false;
        }
        if(!ok) continue;
        trials++;
        for(int j=0;j<PRIME;j++) {
            tick();
            s->n=1;
            if(!point(s,seed,free,j,attempt) || !eval(s,p,buf,0) || buf->a) continue;
            if(++roots>20) return false;
            s->n=n;
            if(point(s,seed,free,j,attempt) && residue(s,a,p,m)) return true;
        }
    }
    return false;
}
/* Top coefficients over independent primitive extensions.
   If f is elementary-integrable and U'=u in the smaller field,
   translation in U commutes with differentiation. Applying d/dU
   to a traced Liouville decomposition gives an exact derivative.
   A degree-d polynomial in U therefore has elementary-integrable
   leading coefficient by d successive translations (divide by d!).
   U itself is elementary over the smaller field, so we can descend
   again, starting with the upper generators. Zero coefficients and
   dependencies must never produce an obstruction. */
static E leading(E f,E u,int *degree) {
    tick();
    *degree=0;
    if(f==u) { *degree=1; return integer(1); }
    if(!depends(f,u)) return f;
    int k=op(f);
    if(k<ADD || k>NEG) return 0;
    int d,e;
    E a=leading(left(f),u,&d);
    if(!a) return 0;
    *degree=d;
    if(k==NEG) return neg(a);
    E b=right(f);
    if(k==POW) {
        if(cas_exact_den(b)!=1 || num(b)<1 || num(b)>128) return 0;
        *degree=d*num(b);
        return *degree>512?0:power(a,b);
    }
    b=leading(b,u,&e);
    if(!b) return 0;
    if(k==DIV) return e?0:divide(a,b);
    if(k==MUL) {
        *degree=d+e;
        return *degree>512?0:mul(a,b);
    }
    if(k!=ADD && k!=SUB) return 0;
    if(d==e) return binary(k,a,b);
    if(d>e) return a;
    *degree=e;
    return k==ADD?b:neg(b);
}
extern E risch_plain(E,E,bool *);
extern E risch_weighted(E,E,bool *,bool);
static bool top_coefficient(E f,E x) {
    if(contains_kind(f,ABS) || (!contains_kind(f,LOG) && !contains_kind(f,ATAN)) ||
       (!contains_kind(f,SQRT) && !contains_kind(f,POW))) return false;
    int mem=scratch_mark();
    Flow *s=scratch_try(sizeof *s);
    if(!s) return false;
    s->x=x;
    if(!gather(s,f) || !certify(s)) return false;
    bool radical=false,changed=false;
    for(int i=0;i<s->count;i++) {
        Generator *g=s->g+i;
        if(g->order) { radical=true; continue; }
        if((g->type!=LOG && g->type!=ATAN) ||
           (g->rate && op(g->u)!=LOG && op(g->u)!=ATAN)) return false;
    }
    if(!radical) return false;
    for(int level=1;level>=0;level--) for(int i=0;i<s->count;i++) {
        Generator *g=s->g+i;
        if(g->order || !!g->rate!=level) continue;
        int d;
        f=leading(f,node(g->type,g->u,0),&d);
        if(!f || isint(f,0)) return false;
        changed|=d!=0;
    }
    scratch_release(mem);
    if(!changed || contains_kind(f,LOG) || contains_kind(f,ATAN)) return false;
    bool no=false;
    if(risch_plain(f,x,&no)) return false;
    scratch_release(mem);
    if(!no && risch_weighted(f,x,&no,false)) return false;
    return no;
}
E risch_mixed68(E f,E x,bool *proved) {
    if(op(f)==MUL || op(f)==ADD || op(f)==SUB) {
        *proved=top_coefficient(f,x);
        return 0;
    }
    if(op(f)==NEG) f=left(f);
    E a=integer(1),p;
    if(op(f)==DIV) { a=left(f); p=right(f); }
    else if(op(f)==POW && cas_exact_num(right(f))<0) p=f;
    else return 0;
    int m=1;
    if(op(p)==POW && cas_exact_den(right(p))==1) {
        m=num(right(p));
        if(m< -120 || m>120) return 0;
        if(f==p) m=-m;
        p=left(p);
    }
    if(m<1 || op(p)<ADD) return 0;
    Flow *s=scratch_try(sizeof *s);
    if(!s) return 0;
    s->x=x;
    if(!gather(s,p) || !s->count || !gather(s,a)) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    bool ok=certify(s);
    scratch_release(mem);
    if(ok) *proved=probe(s,a,p,m);
    rewind_pool(saved);
    return 0;
}

