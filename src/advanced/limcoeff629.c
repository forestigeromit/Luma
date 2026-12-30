/* Exact cancellation in coefficients of local series. Numerical equality
   of two constants is insufficient: even a tiny nonzero remainder can
   decide the sign of a pole. Collect a small Laurent polynomial in
   independent atoms. Equality is a sufficient test only. Refuse unknown
   denominators, approximate numbers, and overflowing rational operations. */
#include "integrate.h"

enum { ATOMS=8, TERMS=12 };
typedef struct { E c; int8_t p[ATOMS]; } Monomial;
typedef struct { int n; Monomial t[TERMS]; } Poly;
typedef struct {
    E atoms[ATOMS];
    bool invertible[ATOMS];
    int count,budget,depth;
} Basis;

static E one(void) { return integer(1); }
static E zero(void) { return integer(0); }

static bool append(Poly *p,Monomial t) {
    if(op(t.c)!=NUM) return false;
    if(isint(t.c,0)) return true;
    for(int j=0;j<p->n;j++) {
        Monomial *u=&p->t[j];
        if(memcmp(t.p,u->p,ATOMS)) continue;
        u->c=add(u->c,t.c);
        if(op(u->c)!=NUM) return false;
        if(isint(u->c,0)) *u=p->t[--p->n];
        return true;
    }
    if(p->n==TERMS) return false;
    p->t[p->n++]=t;
    return true;
}
static bool atom(Basis *b,Poly *p,E x,int n,bool invertible) {
    int i=0;
    while(i<b->count && x!=b->atoms[i]) i++;
    if(i==ATOMS) return false;
    if(i==b->count) {
        b->atoms[i]=x;
        b->invertible[i]=invertible;
        b->count++;
    }
    Monomial v={.c=one()};
    v.p[i]=(int8_t)n;
    return append(p,v);
}
/* For a positive rational q retain only the parity of sqrt(q)'s
   exponent. Negative exponents require a floor division. */
static bool reduce_roots(const Basis *b,Monomial *t) {
    for(int j=0;j<b->count;j++) {
        E f=b->atoms[j];
        if(op(f)!=SQRT) continue;
        int power=t->p[j];
        if(power==0 || power==1) continue;
        int parity=power%2!=0;
        int pairs=(power-parity)/2;
        if(pairs>30 || pairs< -30) return false;
        E q=cas_pow_int(left(f),pairs);
        if(op(q)!=NUM || isint(q,0)) return false;
        t->c=mul(t->c,q);
        if(op(t->c)!=NUM) return false;
        t->p[j]=(int8_t)parity;
    }
    return true;
}
static bool multiply(Basis *b,Poly *v,const Poly *p,const Poly *q) {
    for(int i=0;i<p->n;i++) for(int j=0;j<q->n;j++) {
        if(--b->budget<0) return false;
        Monomial t={.c=mul(p->t[i].c,q->t[j].c)};
        for(int k=0;k<b->count;k++) {
            int n=p->t[i].p[k]+q->t[j].p[k];
            if(n>100 || n< -100) return false;
            t.p[k]=(int8_t)n;
        }
        if(!reduce_roots(b,&t) || !append(v,t)) return false;
    }
    return true;
}
static bool invert(const Basis *b,Poly *p) {
    if(p->n!=1) return false;
    Monomial *v=p->t;
    v->c=divide(one(),v->c);
    for(int k=0;k<b->count;k++) if(v->p[k]) {
        if(!b->invertible[k]) return false;
        v->p[k]=-v->p[k];
    }
    return reduce_roots(b,v);
}

static bool read_term(Basis *,Poly *,E);
static bool read_coeff(Basis *b,Poly *v,E f) {
    if(b->depth>=20 || --b->budget<0) return false;
    b->depth++;
    bool ok=read_term(b,v,f);
    b->depth--;
    return ok;
}
static bool unary_power(Basis *b,Poly *v,E a,int n) {
    if(!n || n< -100 || n>100) return false;
    Poly *p=scratch_try(sizeof *p),*t=scratch_try(sizeof *t);
    if(!p || !t || !read_coeff(b,p,a)) return false;
    if(n<0) {
        if(!invert(b,p)) return false;
        n=-n;
    }
    append(v,(Monomial){.c=one()});
    while(n) {
        if(n%2) {
            t->n=0;
            if(!multiply(b,t,v,p)) return false;
            *v=*t;
        }
        if(n>>=1) {
            t->n=0;
            if(!multiply(b,t,p,p)) return false;
            *p=*t;
        }
    }
    return true;
}
/* Split a square root only on an explicitly positive product.
   The caller must never replace sqrt(a*b) by sqrt(a)*sqrt(b)
   for arbitrary real parameters. */
static E split_root(E a,int *budget,int depth) {
    tick();
    if(depth>=20 || --*budget<0) return 0;
    int k=op(a);
    if(k==PI) return unary(SQRT,a);
    if(k==NUM && num(a)>0) {
        if(den(a)==1) return unary(SQRT,a);
        E p=mul(integer(num(a)),integer(den(a)));
        if(op(p)!=NUM) return 0;
        return divide(unary(SQRT,p),integer(den(a)));
    }
    if(k!=MUL && k!=DIV) return 0;
    E p=split_root(left(a),budget,depth+1),q=split_root(right(a),budget,depth+1);
    return p && q?binary(k,p,q):0;
}

static bool read_term(Basis *b,Poly *v,E f) {
    tick();
    CasView view=cas_view(f);
    int k=view.kind;
    E a=view.x,c=view.y;
    if(k==NUM) return append(v,(Monomial){.c=f});
    if(k==VAR || k==EULERG) return atom(b,v,f,1,false);
    if(k==PI) return atom(b,v,f,2,true);
    if(k==WIDE && num64(f)<0) { k=NEG; a=neg(f); }
    /* Compare a Taylor factorial and its typed digits in the same
       exact representation. Rebuild a quotient before atomizing so a
       common integer factor can be cancelled on both sides. */
    if(k==FACT || (k==DIV && op(c)==FACT)) {
        E h=k==FACT?f:c;
        if(cas_exact_den(left(h))!=1) return false;
        int n=num(left(h));
        if(n<0 || n>170) return false;
        E y=mul(n<=20?h:unary(FACT,integer(20)),one());
        for(int j=21;j<=n;j++) y=binary(MUL,y,integer(j));
        return read_coeff(b,v,k==FACT?y:binary(DIV,a,y));
    }
    if(k==EULER || k==WIDE || cas_long_integer712(f))
        return atom(b,v,f,1,true);
    if(k==SQRT && op(a)==PI) return atom(b,v,a,1,true);
    if(k==POW && op(a)==PI && cas_exact_den(c)==2 && num(c)>-101 && num(c)<101)
        return atom(b,v,a,num(c),true);
    if(k==SQRT) {
        if(cas_exact_num(a)>0 && den(a)==1) return atom(b,v,f,1,true);
        E r=split_root(a,&b->budget,b->depth);
        return r && r!=f && read_coeff(b,v,r);
    }
    if(k==EXP && op(a)==NUM)
        return atom(b,v,num(a)<0?unary(EXP,neg(a)):f,num(a)<0?-1:1,true);
    if((k==LOG && cas_strict_sign(f)) || (k==ZETA_FN && cas_exact_num(a)>1 &&
       den(a)==1) || ((k==SIN || k==COS || k==ERF_FN || k==ERFI_FN ||
        k==FRESNEL_C || k==FRESNEL_S || k==SINT) && op(a)==NUM))
        return atom(b,v,f,1,k==LOG || k==ZETA_FN);
    if(k==NEG) {
        if(!read_coeff(b,v,a)) return false;
        for(int i=0;i<v->n;i++) v->t[i].c=neg(v->t[i].c);
        return true;
    }
    int mem=scratch_mark();
    if(k==POW && cas_exact_den(c)==1) {
        bool ok=unary_power(b,v,a,num(c));
        scratch_release(mem);
        return ok;
    }
    if(k<ADD || k>DIV || !read_coeff(b,v,a)) return false;
    Poly *q=scratch_try(sizeof *q);
    if(!q || !read_coeff(b,q,c)) return false;
    if(k==ADD || k==SUB) {
        for(int i=0;i<q->n;i++) {
            Monomial t=q->t[i];
            if(k==SUB) t.c=neg(t.c);
            if(!append(v,t)) return false;
        }
    } else {
        if(k==DIV && !invert(b,q)) return false;
        Poly *t=scratch_try(sizeof *t);
        if(!t || !multiply(b,t,v,q)) return false;
        *v=*t;
    }
    scratch_release(mem);
    return true;
}

static E render(const Basis *b,const Poly *v) {
    E y=zero();
    for(int i=0;i<v->n;i++) {
        Monomial t=v->t[i];
        int s=num(t.c);
        E a=integer(s<0?-s:s),d=integer(den(t.c));
        for(int j=0;j<b->count;j++) if(t.p[j]) {
            int m=t.p[j];
            E *out=m<0?&d:&a,f=b->atoms[j];
            if(m<0) m=-m;
            if((op(f)==WIDE || cas_long_integer712(f)) && m>1) return 0;
            if(op(f)==PI) {
                if(m%2) *out=mul(*out,unary(SQRT,f));
                m/=2;
            }
            if(m) *out=mul(*out,cas_pow_int(f,m));
        }
        y=binary(s<0?SUB:ADD,y,binary(DIV,a,d));
    }
    return contains_kind(y,REAL)?0:y;
}

/* A zero is an actual integer handle. A null handle means that the
   input falls outside this exact ring and must retain its old form. */
E cas_limcoeff629(E f,bool zero_only) {
    if(op(f)<ADD || op(f)>NEG || scratch_available()<640) return 0;
    CasCheckpoint frame=cas_checkpoint();
    Basis b={.budget=220};
    Poly v={0};
    E y=0;
    if(read_coeff(&b,&v,f)) {
        if(!v.n) y=zero();
        else if(!zero_only) {
            /* Preserve an already factored scalar times a simple quotient. */
            E q=right(f);
            bool simple=op(f)==MUL && op(left(f))==NUM && op(q)==DIV &&
                        op(left(q))==NUM && op(right(q))==SQRT;
            if(!simple) y=render(&b,&v);
        }
    }
    scratch_release(frame.mem);
    return retain_expr(frame.pool,y);
}
