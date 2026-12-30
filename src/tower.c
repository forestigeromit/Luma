/* Bounded parallel Risch (Risch-Norman) reduction.
   Work over Q[x,t1,...,tn] with a single scaled derivation delta = W d/dx.
   Generator relations need not be algebraically independent: a polynomial
   identity is sufficient for a primitive, but failure is NEVER a proof.
   No expression is sampled. Only nonzero monomials are stored. */
#include "qfield.h"

enum { DIM=QF_DIM, TERMS=72, ROWS=96, COLS=34, FACTORS=8 };
typedef uint32_t Key;  /* four 6-bit exponents and an 8-bit highest exponent */
typedef struct { Key m[TERMS]; E c[TERMS]; int n; } Poly;
typedef struct { Poly p,q; } Fraction;
typedef struct {
    E g[DIM],factors[FACTORS];
    int n,nf;
    Poly *delta[DIM],*w;
} Field;
typedef struct {
    Key row[ROWS],mono[COLS];
    E fn[COLS],y[COLS];
    int n,r,logs,capacity;
    E *matrix;
} System;

static Key unit(int i) { return 1u<<(6*i); }
static int exponent(Key k,int i) { return (k>>(6*i))&(i==DIM-1?255:63); }
static E one(void) { return integer(1); }
static bool single(const Poly *p) {
    return p->n==1 && !p->m[0] && isint(p->c[0],1);
}
static void set(Poly *p,Key k,E c) {
    p->n=!isint(c,0); p->m[0]=k; p->c[0]=c;
}
static bool put(Poly *p,Key k,E v) {
    if(op(v)!=NUM) return false;
    if(isint(v,0)) return true;
    int i=0;
    while(i<p->n && p->m[i]>k) i++;
    if(i<p->n && p->m[i]==k) {
        v=add(p->c[i],v);
        if(op(v)!=NUM) return false;
        if(!isint(v,0)) { p->c[i]=v; return true; }
        p->n--;
        for(;i<p->n;i++) { p->m[i]=p->m[i+1]; p->c[i]=p->c[i+1]; }
        return true;
    }
    if(p->n==TERMS) return false;
    for(int j=p->n++;j>i;j--) { p->m[j]=p->m[j-1]; p->c[j]=p->c[j-1]; }
    p->m[i]=k; p->c[i]=v;
    return true;
}
static bool shift_add(Poly *p,const Poly *q,Key k,E c) {
    if(op(c)!=NUM) return false;
    for(int i=0;i<q->n;i++) {
        tick();
        Key m=q->m[i];
        for(int j=0;j<DIM;j++) if(exponent(m,j)+exponent(k,j)>(j==DIM-1?255:63)) return false;
        if(!put(p,m+k,mul(q->c[i],c))) return false;
    }
    return true;
}
static bool product(Poly *p,const Poly *a,const Poly *b) {
    int saved=mark();
    p->n=0;
    for(int i=0;i<a->n;i++) {
        if(!shift_add(p,b,a->m[i],a->c[i])) return false;
        if(mark()>saved+p->n+36) cas_retain_many(saved,p->c,p->n);
    }
    if(mark()>saved+p->n+6) cas_retain_many(saved,p->c,p->n);
    return true;
}
static bool times(Poly *p,const Poly *b) {
    if(single(b)) return true;
    int mem=scratch_mark();
    Poly *t=scratch_try(sizeof *t);
    bool ok=t && product(t,p,b);
    if(ok) *p=*t;
    scratch_release(mem);
    return ok;
}
static bool divrem(Poly *r,const Poly *b,Poly *q) {
    if(!b->n) return false;
    q->n=0;
    while(r->n) {
        for(int i=0;i<DIM;i++) if(exponent(r->m[0],i)<exponent(b->m[0],i)) return true;
        Key m=r->m[0]-b->m[0];
        E c=divide(r->c[0],b->c[0]);
        if(!put(q,m,c) || !shift_add(r,b,m,neg(c))) return false;
    }
    return true;
}
static bool multiple(const Poly *a,const Poly *b,Poly *q) {
    int mem=scratch_mark(),saved=mark();
    Poly *r=scratch(sizeof *r);
    *r=*a;
    bool ok=divrem(r,b,q) && !r->n;
    scratch_release(mem);
    if(!ok) rewind_pool(saved);
    else if(mark()>saved+12) cas_retain_many(saved,q->c,q->n);
    return ok;
}
static bool same_poly(const Poly *a,const Poly *b) {
    return a->n==b->n && !memcmp(a->m,b->m,a->n*sizeof(Key))
        && !memcmp(a->c,b->c,a->n*sizeof(E));
}
static int index_of(const Field *t,E g) {
    for(int i=0;i<t->n;i++) if(t->g[i]==g) return i;
    return -1;
}
static void include_factor(Field *t,E f) {
    if(op(f)==MUL) {
        include_factor(t,left(f)); include_factor(t,right(f)); return;
    }
    if(op(f)==POW) f=left(f);
    if(op(f)==NUM || op(f)==EXP || t->nf==FACTORS) return;
    for(int i=0;i<t->nf;i++) if(f==t->factors[i]) return;
    t->factors[t->nf++]=f;
}
static bool adjoin(Field *t,E f) {
    tick();
    if(!f || op(f)==NUM || index_of(t,f)>=0) return true;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k>=ADD && k<=NEG) {
        if(k==POW && (cas_exact_den(b)!=1 || num(b)<-32 || num(b)>32)) return false;
        if(k==DIV) include_factor(t,b);
        if(k==POW && num(b)<0) include_factor(t,a);
        return adjoin(t,a) && adjoin(t,b);
    }
    if(k!=LOG && k!=EXP && k!=SIN && k!=COS && k!=SINH && k!=COSH &&
       k!=ATAN && k!=TAN && k!=TANH) return false;
    if(!depends(f,t->g[0])) return false;
    if(k==LOG && op(a)==ABS) a=left(a);
    if(!adjoin(t,a) || t->n==DIM) return false;
    t->g[t->n++]=f;
    return true;
}
static bool expand(const Field *t,E f,Fraction *a) {
    tick();
    int saved=mark();
    int j=index_of(t,f),k=op(f);
    if(j>=0 || k==NUM) {
        set(&a->p,j<0?0:unit(j),j<0?f:one());
        set(&a->q,0,one());
        return true;
    }
    if(k<ADD || k>NEG || !expand(t,left(f),a)) return false;
    if(k==NEG) {
        for(int i=0;i<a->p.n;i++) a->p.c[i]=neg(a->p.c[i]);
        return true;
    }
    if(k==POW && (cas_exact_den(right(f))!=1 ||
             num(right(f)) < -255 || num(right(f))>255)) return false;
    int mem=scratch_mark();
    Fraction *b=scratch_try(sizeof *b);
    if(!b) return false;
    bool ok=true;
    if(k==POW) {
        int n=num(right(f));
        if(n<0) { b->p=a->q; b->q=a->p; n=-n; } else *b=*a;
        set(&a->p,0,one()); set(&a->q,0,one());
        while(ok && n) {
            if(n&1) ok=times(&a->p,&b->p) && times(&a->q,&b->q);
            n>>=1;
            if(n && ok) ok=times(&b->p,&b->p) && times(&b->q,&b->q);
        }
    } else if(!expand(t,right(f),b)) ok=false;
    else if(k==MUL) ok=times(&a->p,&b->p) && times(&a->q,&b->q);
    else if(k==DIV) ok=times(&a->p,&b->q) && times(&a->q,&b->p);
    else {
        if(!same_poly(&a->q,&b->q)) ok=times(&a->p,&b->q) &&
            times(&b->p,&a->q) && times(&a->q,&b->q);
        if(ok) ok=shift_add(&a->p,&b->p,0,integer(k==ADD?1:-1));
    }
    scratch_release(mem);
    if(ok && a->q.n && mark()>saved+12) {
        CasRange live[]={{a->p.c,a->p.n},{a->q.c,a->q.n}};
        cas_retain_ranges(saved,live,2);
    }
    return ok && a->q.n;
}

/* Formal rational identity test on independent generators.
   0 means inconclusive, 1 zero, 2 nonzero. */
int qf_multivariate(E f,const E *generators,int n) {
    if(n<1 || n>DIM) return 0;
    if(op(f)==NUM) return isint(f,0)?1:2;
    int mem=scratch_mark(),saved=mark(),status=0;
    Field *k=scratch(sizeof *k);
    for(int i=0;i<n;i++) k->g[k->n++]=generators[i];
    Fraction *r=scratch(sizeof *r);
    if(adjoin(k,f) && k->n==n && expand(k,f,r) && r->q.n)
        status=r->p.n?2:1;
    cas_rewind(mem,saved);
    return status;
}

/* Recover c in Q with a=c b. Treat free parameters as formal
   generators as well. Only proportional nonempty sparse coefficient
   arrays provide an answer, even if the generator set is dependent. */
static bool parameters(Field *k,E f) {
    if(!f || op(f)==NUM || index_of(k,f)>=0) return true;
    if(op(f)==VAR) {
        if(k->n==DIM) return false;
        k->g[k->n++]=f;
        return true;
    }
    return parameters(k,left(f)) && parameters(k,right(f));
}
E qf_proportion(E a,E b,E x) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E ratio=0;
    Field *k=scratch_try(sizeof *k);
    Fraction *r=scratch_try(sizeof *r);
    E q=node(DIV,a,b);
    if(k && r) {
        k->g[k->n++]=x;
        if(parameters(k,q) && adjoin(k,q) && expand(k,q,r) && r->p.n &&
           r->p.n==r->q.n && !memcmp(r->p.m,r->q.m,r->p.n*sizeof(Key))) {
            E c=divide(r->p.c[0],r->q.c[0]);
            if(op(c)==NUM) {
                int j=0;
                while(j<r->p.n && mul(c,r->q.c[j])==r->p.c[j]) j++;
                if(j==r->p.n) ratio=c;
            }
        }
    }
    scratch_release(mem);
    return retain_expr(saved,ratio);
}

int qf_bivariate(E f,E x,E t) {
    return qf_multivariate(f,(E[]){x,t},2);
}

/* Scatter P(x)+Y R(x) into dense tables. The top byte stores
   deg_x. Only the two coordinates of the quotient can be wide. */
static bool scatter(const Poly *s,QPoly *p,bool pair,QBlocks *high) {
    qp_set(p,integer(0));
    if(pair) qp_set(p+1,integer(0));
    if(high) for(int i=0;i<2*high->count;i++) qp_set(high->p+i,integer(0));
    for(int i=0;i<s->n;i++) {
        int k=exponent(s->m[i],0);
        unsigned d=exponent(s->m[i],DIM-1);
        if(k>pair) return false;
        QPoly *v=p+k;
        if(d>ROOT_DEG) {
            int block=d/(ROOT_DEG+1)-1;
            if(!high || block>=high->count) return false;
            v=high->p+2*block+k;
            d%=ROOT_DEG+1;
        }
        while(v->d<(int)d) v->c[++v->d]=integer(0);
        v->c[d]=s->c[i];
    }
    return true;
}

/* Polynomial division in x before converting to the small dense
   tables. Order the two generators as (Y,x), so each step of divrem
   eliminates the highest x degree even across different Y terms. */
bool qf_split_pair(E f,E x,E y,const QPoly *c,QPoly *q,QPoly *h,QPoly *r,QBlocks *high) {
    int mem=scratch_mark();
    enum { BLOCKS=255/(ROOT_DEG+1) };
    struct Buffer {
        union { struct { Field t; Fraction a; }; QPoly extra[2*BLOCKS]; };
        Poly b;
    } *v=scratch_try(sizeof *v);
    if(!v) return false;
    v->t.g[0]=y; v->t.g[DIM-1]=x; v->t.n=DIM;
    int saved=mark();
    if(!c->d && op(f)==DIV && op(left(f))==ADD) {
        /* A+B*Y may exceed the shared term limit even though each
           coordinate fits. Divide the two polynomials by the same Q
           in succession. Reuse the expansion denominator as quotient
           storage only after checking it is exactly one. */
        E a=left(f),u=left(a),b=qf_remove68(right(a),y);
        if(!b) { b=qf_remove68(u,y); u=right(a); }
        if(!b || !expand(&v->t,right(f),&v->a) || !single(&v->a.q) ||
           !scatter(&v->a.p,q,false,NULL) || qp_zero(q)) goto rejected;
        v->b=v->a.p;
        int first=mark();
        for(int i=0;i<2;i++) {
            if(!expand(&v->t,i?b:u,&v->a) || !single(&v->a.q) ||
               !divrem(&v->a.p,&v->b,&v->a.q) ||
               !scatter(&v->a.p,r+i,false,NULL) ||
               !scatter(&v->a.q,h+i,false,NULL)) goto rejected;
            /* Only the two coefficient vectors survive this division.
               Compact them together so identical entries stay shared. */
            if(!i && mark()-first>256) {
                E handles=0;
                for(int k=h->d;k>=0;k--) handles=cons(h->c[k],handles);
                for(int k=r->d;k>=0;k--) handles=cons(r->c[k],handles);
                handles=retain_expr(first,handles);
                for(int k=0;k<=r->d;k++,handles=right(handles)) r->c[k]=left(handles);
                for(int k=0;k<=h->d;k++,handles=right(handles)) h->c[k]=left(handles);
            }
        }
        scratch_release(mem);
        return true;
    }
rejected:
    rewind_pool(saved);
    bool ok=expand(&v->t,f,&v->a);
    /* The differential uses the denominator Q C^2. Cancel C^2
       by exact division even if the input is already expanded. */
    if(ok && c->d) {
        for(int i=0;i<=c->d;i++)
            if(!put(&v->b,unit(DIM-1)*i,c->c[i])) { ok=false; break; }
        for(int i=0;i<2 && ok;i++) ok=multiple(&v->a.q,&v->b,&v->a.q);
    }
    ok=ok && scatter(&v->a.q,q,false,NULL) &&
        divrem(&v->a.p,&v->a.q,&v->b) && scatter(&v->a.p,r,true,NULL);
    /* The quotient is in b. Keep the division buffer only when it
       needs more space than the caller's two spare polynomials.
       The outer reduction owns the scratch mark in this case. */
    high->count=1;
    if(ok && v->b.n && exponent(v->b.m[0],DIM-1)>2*ROOT_DEG+1) {
        high->p=v->extra;
        high->count=BLOCKS;
    }
    if(ok) ok=scatter(&v->b,h,true,high);
    if(!ok || high->count==1) scratch_release(mem);
    return ok;
}

/* Large sparse rational coefficient conversion for the differential
   field. Do not adjoin auxiliary generators in a Q(x) coefficient. */
bool qf_sparse(E f,E x,QFrac *out) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Field *t=scratch(sizeof *t);
    t->g[t->n++]=x;
    Fraction *a=scratch(sizeof *a);
    bool ok=adjoin(t,f) && t->n==1 && expand(t,f,a) && a->q.n;
    for(int j=0;j<2 && ok;j++) {
        Poly *s=j?&a->q:&a->p;
        QPoly *p=j?&out->q:&out->p;
        if(s->n && s->m[0]>ROOT_DEG) { ok=false; break; }
        p->d=s->n?(int)s->m[0]:0;
        for(int i=0;i<=p->d;i++) p->c[i]=integer(0);
        for(int i=0;i<s->n;i++) p->c[s->m[i]]=s->c[i];
    }
    scratch_release(mem);
    if(!ok) rewind_pool(saved);
    return ok;
}

/* Scale the derivation once. In each extension multiply earlier
   derivatives by any new denominator not already dividing W. */
static bool derivation(Field *t) {
    t->w=scratch(sizeof(Poly));
    set(t->w,0,one());
    t->delta[0]=scratch(sizeof(Poly));
    set(t->delta[0],0,one());
    for(int i=1;i<t->n;i++) {
        E d=diff(t->g[i],t->g[0]);
        if(!adjoin(t,d)) return false;
        t->delta[i]=scratch(sizeof(Poly));
        int mem=scratch_mark();
        Fraction *v=scratch(sizeof *v);
        Poly *q=scratch(sizeof *q);
        if(!expand(t,d,v)) return false;
        if(multiple(t->w,&v->q,q)) {
            if(!product(t->delta[i],&v->p,q)) return false;
        } else {
            if(!product(t->delta[i],&v->p,t->w) || !times(t->w,&v->q)) return false;
            for(int j=0;j<i;j++) if(!times(t->delta[j],&v->q)) return false;
        }
        scratch_release(mem);
    }
    return true;
}
static bool derive_term(const Field *t,Poly *p,Key m,E c) {
    for(int j=0;j<t->n;j++) {
        int n=exponent(m,j);
        if(n && !shift_add(p,t->delta[j],m-unit(j),mul(c,integer(n)))) return false;
    }
    return true;
}
static bool derive(const Field *t,Poly *p,const Poly *a) {
    p->n=0;
    for(int i=0;i<a->n;i++) if(!derive_term(t,p,a->m[i],a->c[i])) return false;
    return true;
}
static E emit(const Field *t,const Poly *p) {
    E result=integer(0);
    for(int i=0;i<p->n;i++) {
        E term=one();
        for(int j=0;j<t->n;j++) if(exponent(p->m[i],j))
            term=mul(term,power(t->g[j],integer(exponent(p->m[i],j))));
        result=cas_add_mul(result,p->c[i],term);
    }
    return result;
}

/* Exact division in the parameter polynomial ring. The divisor may
   vanish at a specialization. Only emit a quotient with no parameter
   denominator, so the resulting polynomial identity holds there too.
   Numerator and divisor are polynomials with rational coefficients. */
E qf_param_div626(E a,E b,const E *parameters,int n) {
    if(n<1 || n>DIM || scratch_available()<4096) return 0;
    CasCheckpoint saved=cas_checkpoint();
    Field *k=scratch_try(sizeof *k);
    Fraction *r=scratch_try(sizeof *r);
    Poly *q=scratch_try(sizeof *q);
    E y=0;
    if(k && r && q) {
        for(int i=0;i<n;i++) k->g[k->n++]=parameters[i];
        if(expand(k,node(DIV,a,b),r) && r->q.n && divrem(&r->p,&r->q,q)
           && !r->p.n && q->n<=20) {
            y=emit(k,q);
            if(contains_kind(y,REAL) || contains_kind(y,WIDE)) y=0;
        }
    }
    scratch_release(saved.mem);
    return retain_expr(saved.pool,y);
}

/* Reassemble a short polynomial after cancellations. Only a
   scalar denominator is allowed, so parameter specializations do
   not introduce holes. No independence assumption is needed. */
E qf_collect613(E f,const E *generators,int n,E x,int *degree) {
    if(n<1 || n>DIM) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Field *k=scratch_try(sizeof *k);
    Fraction *r=scratch_try(sizeof *r);
    E y=0;
    if(k && r) {
        for(int i=0;i<n;i++) k->g[k->n++]=generators[i];
        if(expand(k,f,r) && r->q.n==1 && !r->q.m[0] && r->p.n<=3) {
            if(r->p.n==1) {
                /* One monomial with a provably nonzero constant
                   coefficient after collecting the formal variables. */
                int d=0;
                for(int j=0;j<n;j++) {
                    int power=exponent(r->p.m[0],j);
                    if(!power) continue;
                    E u=generators[j];
                    if(u==x) d=power;
                    else if(depends(u,x) || contains_kind(u,VAR) ||
                        !(cas_strict_sign(u) || (op(u)==LOG && op(left(u))==NUM &&
                          num(left(u))>den(left(u))))) { d=0; break; }
                }
                *degree=d;
            }
            y=divide(emit(k,&r->p),r->q.c[0]);
            if(contains_kind(y,REAL)) y=0;
        }
    }
    scratch_release(mem);
    return retain_expr(saved,y);
}

/* Compare coefficients of
    Q delta(Y) - (Q/B) delta(B) Y + sum c_i B (Q/V_i) delta(V_i)
          = W P B
   for the primitive Y/B + sum c_i log|V_i| of P/Q. For V=1+u^2
   we also allow atan(u) by using delta(u) instead of delta(V). */
static bool column(System *s,int j,const Poly *p) {
    for(int k=0;k<p->n;k++) {
        int i=0;
        while(i<s->r && s->row[i]!=p->m[k]) i++;
        if(i==s->r) {
            if(i==s->capacity) return false;
            s->row[s->r++]=p->m[k];
        }
        s->matrix[i*(COLS+1)+j]=p->c[k];
    }
    return true;
}
static bool log_column(const Field *t,const Fraction *a,const Poly *b,
                       System *s,const Poly *v,E expr,E arg) {
    int mem=scratch_mark();
    Poly *q=scratch(sizeof *q),*d=scratch(sizeof *d);
    bool ok=true;
    if(!single(v) && multiple(&a->q,v,q)) {
        if(arg) {
            Fraction *u=scratch(sizeof *u);
            ok=expand(t,arg,u) && single(&u->q) && derive(t,d,&u->p);
        } else ok=derive(t,d,v);
        if(ok && d->n && times(d,q) && times(d,b)) {
            ok=column(s,s->n,d);
            s->fn[s->n++]=expr;
        }
    }
    scratch_release(mem);
    return ok;
}
static void keep_system(int saved,System *s,Poly *d) {
    if(mark()<=saved+32) return;
    CasRange live[]={{s->matrix,s->r*(COLS+1)},{s->fn,s->n},{NULL,0}};
    if(d) live[2]=(CasRange){d->c,d->n};
    cas_retain_ranges(saved,live,d?3:2);
}
static bool logarithms(const Field *t,const Fraction *a,const Poly *b,System *s) {
    int saved=mark();
    if(single(&a->q)) return true;
    bool whole=false;
    for(int i=0;i<t->nf;i++) {
        E f=t->factors[i];
        int mem=scratch_mark();
        Fraction *v=scratch(sizeof *v);
        if(expand(t,f,v) && single(&v->q)) {
            if(!log_column(t,a,b,s,&v->p,cas_log_abs(f),0)) return false;
            if(same_poly(&a->q,&v->p)) whole=true;
            E g=op(f)==ADD?(isint(left(f),1)?right(f):isint(right(f),1)?left(f):0):0;
            if(op(g)==POW && isint(right(g),2) &&
               !log_column(t,a,b,s,&v->p,unary(ATAN,left(g)),left(g))) return false;
        }
        scratch_release(mem);
        keep_system(saved,s,NULL);
    }
    if(!whole && a->q.n>1 && !log_column(t,a,b,s,&a->q,
            cas_log_abs(emit(t,&a->q)),0)) return false;
    s->logs=s->n;
    return true;
}
static void propose(System *s,Key key,bool constant) {
    if((!key && !constant) || s->n==COLS) return;
    for(int i=s->logs;i<s->n;i++) if(s->mono[i]==key) return;
    s->mono[s->n++]=key;
}
static void candidates(const Field *t,const Fraction *a,const Poly *b,System *s) {
    int max[DIM]={0};
    bool constant=!single(b);
    /* Prefer the support of the input and its neighbours to a dense
       tensor product. This also keeps high sparse powers affordable. */
    for(int j=0;j<t->n;j++) {
        for(int i=0;i<a->p.n;i++) {
            int d=exponent(a->p.m[i],j);
            if(d>max[j]) max[j]=d;
        }
        for(int i=0;i<b->n;i++) {
            int d=exponent(b->m[i],j);
            if(d>max[j]) max[j]=d;
        }
        if((!j || op(t->g[j])==LOG) && max[j]<63) max[j]++;
        if(!max[j]) max[j]=1;
    }
    propose(s,0,constant);
    for(int i=0;i<a->p.n;i++) {
        Key k=a->p.m[i];
        propose(s,k,constant);
        if(exponent(k,0)<63) propose(s,k+1,constant);
        for(int j=0;j<t->n;j++) if(exponent(k,j)) propose(s,k-unit(j),constant);
    }
    for(int j=0;j<t->n;j++) propose(s,unit(j),constant);
    Key m=0;
    do {
        propose(s,m,constant);
        int i=0;
        while(i<t->n && exponent(m,i)==max[i]) {
            m-=max[i]*unit(i); i++;
        }
        if(i==t->n) break;
        m+=unit(i);
    } while(s->n<COLS);
}
static E solve_field(const Field *t,const Fraction *a,const Poly *b) {
    int saved=mark();
    System *s=scratch(sizeof *s);
    /* In one generator the first six exponent bits permit at
       most 64 different rows. Enforce this also on insertion. */
    s->capacity=t->n==1?64:ROWS;
    s->matrix=scratch(s->capacity*(COLS+1)*sizeof(E));
    if(!logarithms(t,a,b,s)) return 0;
    candidates(t,a,b,s);
    int mem=scratch_mark();
    Poly *v=scratch(sizeof *v),*d=scratch(sizeof *d);
    if(!product(v,&a->p,t->w) || !times(v,b) || !column(s,s->n,v)) return 0;
    if(!multiple(&a->q,b,v) || !derive(t,d,b) || !times(d,v)) return 0;
    keep_system(saved,s,d);
    for(int j=s->logs;j<s->n;j++) {
        v->n=0;
        Key k=s->mono[j];
        if(!derive_term(t,v,k,one()) || !times(v,&a->q) ||
           !shift_add(v,d,k,integer(-1)) || !column(s,j,v)) return 0;
        if(mark()>saved+96) keep_system(saved,s,d);
    }
    scratch_release(mem);
    keep_system(saved,s,NULL);
    for(int i=1;i<s->r;i++)
        memmove(s->matrix+i*(s->n+1),s->matrix+i*(COLS+1),(s->n+1)*sizeof(E));
    if(exact_solve(s->matrix,s->r,s->n,s->y)!=1) return 0;
    Poly *y=scratch(sizeof *y);
    for(int j=s->logs;j<s->n;j++) if(!put(y,s->mono[j],s->y[j])) return 0;
    E ans=integer(0);
    if(y->n) {
        Poly *z=scratch(sizeof *z);
        ans=multiple(y,b,z)?emit(t,z):divide(emit(t,y),emit(t,b));
    }
    for(int j=0;j<s->logs;j++) if(!isint(s->y[j],0))
        ans=cas_add_mul(ans,s->y[j],s->fn[j]);
    return ans;
}
static E attempt(const Field *t,const Fraction *a,const Poly *b) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E y=solve_field(t,a,b);
    scratch_release(mem);
    if(!y) rewind_pool(saved);
    return y;
}
static E normalize(E f,E x) {
    tick();
    int k=op(f);
    if(k<ADD || k>ABS || (k>=EQ && k<=NE)) return f;
    E a=left(f),b=right(f);
    if(k==POW && depends(b,x) && (depends(a,x) || (cas_exact_num(a)>0)))
        return unary(EXP,mul(b,unary(LOG,a)));
    if(k==EXP && (op(a)==ADD || op(a)==SUB) && depends(left(a),x) && depends(right(a),x)) {
        E l=normalize(unary(EXP,left(a)),x),r=normalize(unary(EXP,right(a)),x);
        return node(op(a)==ADD?MUL:DIV,l,r);
    }
    if(k==EXP && op(a)==NEG)
        return node(POW,unary(EXP,left(a)),integer(-1));
    if(k==EXP && op(a)==MUL && cas_exact_den(left(a))==1)
        return node(POW,unary(EXP,right(a)),left(a));
    E c=normalize(a,x),d=b?normalize(b,x):0;
    return c==a && d==b?f:node(k,c,d);
}
/* A zero numerator in the free polynomial ring remains zero on
   substituting the original generators, even when they are related. */
bool tower_zero(E f,E x) {
    if(op(f)==NUM) return isint(f,0);
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Field *t=scratch(sizeof *t);
    t->g[t->n++]=x;
    Fraction *r=scratch(sizeof *r);
    f=normalize(f,x);
    bool ok=adjoin(t,f) && expand(t,f,r) && r->q.n && !r->p.n;
    cas_rewind(mem,saved);
    return ok;
}
/* Larger univariate inputs reuse the sparse polynomial engine. Separate
   the polynomial part, then write H=gcd(Q,Q'), S=Q/H. Solve the coefficient
   identity R = A'S - A (Q'/H-S') + B H for the proper remainder R/Q.
   This gives A/H plus a logarithmic root sum for B/S, with no explicit
   factorization or approximation of the roots. */
static E dense(const Poly *p,int d) {
    for(int i=0;i<p->n;i++) if((int)p->m[i]==d) return p->c[i];
    return integer(0);
}
static E high_rational(const Field *t,const Fraction *f) {
    E x=t->g[0],ans=integer(0);
    int n=f->q.m[0];
    if(n>ROOT_DEG) return 0;
    Poly *r=scratch(sizeof *r),*v=scratch(sizeof *v);
    *r=f->p;
    if(!divrem(r,&f->q,v)) return 0;
    for(int i=0;i<v->n;i++) {
        E k=integer(v->m[i]+1),c=divide(v->c[i],k);
        if(op(c)!=NUM) return 0;
        ans=cas_add_mul(ans,c,power(x,k));
    }
    if(!r->n) return ans;
    E *q=scratch((n+1)*sizeof(E)),*p=scratch(n*sizeof(E));
    for(int i=0;i<=n;i++) q[i]=dense(&f->q,i);
    Poly *h=scratch(sizeof *h),*s=scratch(sizeof *s),*d=scratch(sizeof *d);
    if(!derive(t,d,&f->q)) return 0;
    set(h,0,one());
    if(!squarefree_mod(q,n)) {
        Poly *a=scratch(sizeof *a),*b=scratch(sizeof *b);
        *a=f->q; *b=*d;
        while(b->n) {
            if(!divrem(a,b,v)) return 0;
            Poly *tmp=a; a=b; b=tmp;
        }
        if(!a->n) return 0;
        E scale=divide(one(),a->c[0]);
        h->n=0;
        if(!shift_add(h,a,0,scale)) return 0;
    }
    int m=h->m[0],l=n-m;
    if(l<=0 || !multiple(&f->q,h,s)) return 0;
    for(int i=0;i<=l;i++) q[i]=dense(s,i);
    if(!m) {
        for(int i=0;i<l;i++) p[i]=dense(r,i);
    } else {
        if(!multiple(d,h,v) || !derive(t,d,s) || !shift_add(v,d,0,integer(-1))) return 0;
        E (*matrix)[n+1]=scratch(n*(n+1)*sizeof(E)),*y=scratch(n*sizeof(E));
        for(int i=0;i<n;i++) {
            for(int j=0;j<m;j++) {
                E k=sub(mul(integer(j),dense(s,i-j+1)),dense(v,i-j));
                if(op(k)!=NUM) return 0;
                matrix[i][j]=k;
            }
            for(int j=0;j<l;j++) matrix[i][m+j]=dense(h,i-j);
            matrix[i][n]=dense(r,i);
        }
        if(exact_solve(&matrix[0][0],n,n,y)!=1) return 0;
        v->n=0;
        for(int i=0;i<m;i++) if(!put(v,i,y[i])) return 0;
        if(v->n) ans=add(ans,divide(emit(t,v),emit(t,h)));
        memcpy(p,y+m,l*sizeof(E));
    }
    int count=l;
    while(count && isint(p[count-1],0)) count--;
    if(!count) return ans;
    /* Keep small logarithms and arctangents in their ordinary form. */
    if(l<=8) {
        v->n=0;
        for(int i=0;i<count;i++) if(!put(v,i,p[i])) return 0;
        E tail=risch_base(divide(emit(t,v),emit(t,s)),x);
        if(tail) return add(ans,tail);
    }
    E scale=divide(p[l-1],cas_scale(l,q[l]));
    bool log=op(scale)==NUM;
    for(int i=0;i<l && log;i++)
        log=mul(mul(scale,integer(i+1)),q[i+1])==p[i];
    if(log) return add(ans,mul(scale,cas_log_abs(emit(t,s))));
    return add(ans,root_log_sum(list(p,count),list(q,l+1),x));
}

E tower_search(E f,E x) {
    Field *t=scratch(sizeof *t);
    t->g[t->n++]=x;
    f=normalize(f,x);
    if(!adjoin(t,f) || !derivation(t)) return 0;
    Fraction *a=scratch(sizeof *a);
    if(!expand(t,f,a)) return 0;
    if(!a->p.n) return integer(0);
    if(t->n==1) {
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        E r=high_rational(t,a);
        scratch_release(mem);
        if(r) return r;
        rewind_pool(saved);
    }
    Poly *b=scratch(sizeof *b);
    set(b,0,one());
    E y=attempt(t,a,b);
    if(y || single(&a->q)) return y;
    /* Remove one copy of each visible factor (Hermite denominator
       bound for normal poles). Keep the full denominator as a fallback
       for special differential factors and unrecognised products. */
    *b=a->q;
    for(int i=0;i<t->nf;i++) {
        int mem=scratch_mark();
        Fraction *r=scratch(sizeof *r);
        Poly *z=scratch(sizeof *z);
        if(expand(t,t->factors[i],r) && single(&r->q) && multiple(b,&r->p,z)) *b=*z;
        scratch_release(mem);
    }
    if(!single(b) && !same_poly(b,&a->q) && (y=attempt(t,a,b))) return y;
    return attempt(t,a,&a->q);
}
/* Recover A=sum m_i B_i+d, using one column per exponent and a
   constant column for the integer shift. Equate sparse coefficients
   only, never sample a parameter. The basis contains rational numbers,
   so a pivot remains nonzero under all parameter specializations. */
static bool lattice_rows(Fraction *v,Poly *d,int n,int *out) {
    Poly *p[DIM+1];
    for(int i=0;i<n;i++) p[i]=&v[i+1].p;
    p[n]=d;
    int rhs=n+1;
    p[rhs]=&v[0].p;
    E basis[DIM][DIM+1]={{0}};
    int at[DIM+1]={0};
    for(;;) {
        Key key=0;
        bool any=false;
        for(int i=0;i<=rhs;i++) if(at[i]<p[i]->n) {
            Key t=p[i]->m[at[i]];
            if(t>key) key=t;
            any=true;
        }
        if(!any) break;
        tick();
        E a[DIM+1];
        for(int i=0;i<=rhs;i++)
            a[i]=at[i]<p[i]->n && p[i]->m[at[i]]==key?p[i]->c[at[i]++]:integer(0);
        for(int i=0;i<rhs;i++) {
            if(isint(a[i],0)) continue;
            if(!basis[i][i]) {
                for(int j=i;j<=rhs;j++) {
                    E q=divide(a[j],a[i]);
                    if(op(q)!=NUM) return false;
                    basis[i][j]=q;
                }
                a[rhs]=integer(0);
                break;
            }
            for(int j=i+1;j<=rhs;j++) {
                E t=mul(a[i],basis[i][j]);
                if(op(t)!=NUM) return false;
                a[j]=sub(a[j],t);
                if(op(a[j])!=NUM) return false;
            }
        }
        if(!isint(a[rhs],0)) return false;
    }
    bool any=false;
    for(int i=n;i>=0;i--) {
        /* Zero is a safe particular choice for a free coefficient.
           Reject a nonintegral solution and let another basis try. */
        if(!basis[i][i]) { out[i]=0;continue; }
        E a=basis[i][rhs];
        for(int j=i+1;j<=n;j++) {
            E t=cas_scale(out[j],basis[i][j]);
            if(op(t)!=NUM) return false;
            a=sub(a,t);
            if(op(a)!=NUM) return false;
        }
        if(cas_exact_den(a)!=1 || num(a)<-32 || num(a)>32) return false;
        out[i]=num(a);
        if(i<n && out[i]) any=true;
    }
    return any;
}
/* Only the algebraic identity of the exponents is being checked.
   A complete nonlinear subexpression can be an independent generator.
   Its derivative is handled later by the differential field. */
static bool relation_atoms(Field *s,E f) {
    if(!f || op(f)==NUM || index_of(s,f)>=0) return true;
    int k=op(f);
    if(k>=ADD && k<=NEG && (k!=POW || cas_exact_den(right(f))==1))
        return relation_atoms(s,left(f)) && relation_atoms(s,right(f));
    if(s->n==DIM || k==REAL || k==WIDE) return false;
    s->g[s->n++]=f;
    return true;
}
bool qf_relation722(E a,const E *powers,int n,E x,int *out) {
    if(n<1 || n>=DIM || scratch_available()<4800+n*sizeof(Fraction)) return false;
    CasCheckpoint start=cas_checkpoint();
    Field *s=scratch_try(sizeof *s);
    Fraction *v=scratch_try((n+1)*sizeof *v);
    Poly *d=scratch_try(sizeof *d);
    bool ok=s && v && d;
    if(ok) {
        s->g[s->n++]=x;
        set(d,0,one());
        for(int i=0;i<=n && ok;i++) ok=relation_atoms(s,i?powers[i-1]:a);
        for(int i=0;i<=n && ok;i++) {
            ok=expand(s,i?powers[i-1]:a,v+i);
            /* Clear denominators only in Q[x]. */
            for(int j=0;ok && j<v[i].q.n;j++)
                if(v[i].q.m[j]>=unit(1)) ok=false;
        }
        for(int i=0;i<=n && ok;i++) {
            ok=times(d,&v[i].q);
            for(int j=0;j<=n && ok;j++)
                if(i!=j) ok=times(&v[j].p,&v[i].q);
        }
        if(ok) ok=lattice_rows(v,d,n,out);
    }
    cas_rewind(start.mem,start.pool);
    return ok;
}
