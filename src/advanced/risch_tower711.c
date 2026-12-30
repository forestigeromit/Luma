/* Positive Risch step in a finitely generated differential field.
   Factor off a product W of exponentials and powers. Seek W*H/D with H polynomial
   in x and generators L_i, where each L_i' is rational in that same field.
   Clear denominators only for the differential equation. Never split real
   logarithms. A failed search proves nothing about non-elementarity. */
#include "qfield.h"

#define O integer(1)
#define Z integer(0)
enum { LOGS=8, BASES=8, DEG=32, X_RADIX=65536, TERMS=192, STEPS=64 };
typedef struct {
    E x,w,params[QF_DIM],logs[LOGS],sym[LOGS],base[BASES];
    int np,nl,nb,nc,budget,depth,cap;
    bool reverse,alternate,joint,radicals,direct,wide;
    unsigned char powers;
    bool *overflow;
} Field;
typedef struct { E p; unsigned char d[BASES]; } Fraction;
/* Only the few active accumulators need room to grow. Freeze read-only
   columns at their actual length, with no pointers into temporary rows. */
typedef struct { int n,cap; uint32_t *key; E *c; } Poly;
static bool reserve(Poly *p,int n) {
    p->n=0;p->cap=n;
    if(!n){p->key=NULL;p->c=NULL;return true;}
    p->key=scratch_try(n*(sizeof(uint32_t)+sizeof(E)));
    if(!p->key) return false;
    p->c=(E *)(p->key+n);
    return true;
}
static Poly *fresh(const Field *s) {
    Poly *v=scratch_try(sizeof *v);
    return v && reserve(v,s->cap)?v:NULL;
}
static void copy_row(Poly *p,const Poly *q) {
    if(q->n>p->cap) fail("Invalid tower row");
    p->n=q->n;
    if(q->n) {
        memcpy(p->key,q->key,q->n*sizeof *p->key);
        memcpy(p->c,q->c,q->n*sizeof *p->c);
    }
}
static bool freeze(Poly *p,const Poly *q) {
    if(!reserve(p,q->n)) return false;
    copy_row(p,q);
    return true;
}

static bool exact(E v) {
    return v && !contains_kind(v,REAL) && !contains_kind(v,WIDE);
}
static bool zero(const Field *s,E v) {
    return isint(v,0) || (op(v)!=NUM && s->np && scratch_available()>=6000 &&
                          qf_multivariate(v,s->params,s->np)==1);
}
static E radical_power(E f) {
    if(op(f)==SQRT) return rat(1,2);
    return op(f)==POW && cas_exact_den(right(f))>1?right(f):0;
}
static E find_weight(E f,E x,int depth,bool inverse,bool *reciprocal,int *skip,bool roots) {
    if(!depth || op(f)<ADD || !depends(f,x)) return 0;
    E a=left(f),b=right(f);
    int k=op(f);
    if(roots ? radical_power(f)!=0 : k==EXP || (k==POW && depends(a,x) && contains_kind(b,VAR))) {
        if(*skip>0) { --*skip;return 0; }
        *reciprocal=inverse;
        return f;
    }
    if(k!=NEG && (k<ADD || k>DIV)) return 0;
    E w=find_weight(a,x,depth-1,inverse,reciprocal,skip,roots);
    return w || !b?w:find_weight(b,x,depth-1,inverse^(k==DIV),reciprocal,skip,roots);
}
/* Strip once in each additive branch; subsequent syntax checks reject
   residual occurrences or unsupported extra weights. */
static E strip(E f,E w,int depth,bool inverse) {
    if(f==w && !inverse) return O;
    /* A radical in one term can occur below the bar in another.
       Match by integer difference of rational exponents. */
    if(left(f)==left(w)) {
        E d=0;
        if(radical_power(w) && radical_power(f))
            d=binary(inverse?ADD:SUB,radical_power(f),radical_power(w));
        else if(!inverse && op(f)==POW && op(w)==POW) d=sub(right(f),right(w));
        if(cas_exact_den(d)==1 && num(d)>=-DEG && num(d)<=DEG)
            return cas_pow_int(left(w),num(d));
    }
    if(!depth || op(f)<ADD) return 0;
    E a=left(f),b=right(f);
    int k=op(f);
    if(k!=NEG && (k<ADD || k>DIV)) return 0;
    E l=strip(a,w,depth-1,inverse);
    if(k==NEG) return l?neg(l):0;
    if((k==MUL || k==DIV) && l) return binary(k,l,b);
    E r=strip(b,w,depth-1,inverse^(k==DIV));
    if(k==MUL || k==DIV) return r?binary(k,a,r):0;
    return l && r?binary(k,l,r):0;
}
static bool generator(int k) {
    if(k==LOG || k==EXP || k==SINH || k==COSH || k==TANH || k==SQRT) return true;
    return k>=SIN && k<=ATAN;
}
static bool variable_power(E f,E x) {
    if(op(f)!=POW || cas_exact_den(right(f))==1) return false;
    return depends(left(f),x) || (cas_exact_num(left(f))>0 && depends(right(f),x));
}
static bool syntax_node(Field *,E);
static bool syntax(Field *s,E f) {
    if(s->depth>=26) return false;
    s->depth++;
    bool valid=syntax_node(s,f);
    s->depth--;
    return valid;
}
static bool syntax_node(Field *s,E f) {
    tick();
    if(--s->budget<0) return false;
    int k=op(f);
    E a=left(f),b=right(f);
    if(f==s->x || k==NUM) return true;
    if(k==LOG && op(a)==ABS && depends(a,s->x)) return syntax(s,left(a));
    if(k==NEG || (generator(k) && depends(a,s->x))) return syntax(s,a);
    if(variable_power(f,s->x)) return syntax(s,a) && syntax(s,b);
    if(k==POW) {
        if(cas_exact_den(b)!=1) return false;
        int n=num(b);
        if(a==s->x && n>=100) s->wide=true;
        return n>=-DEG && n<=(a==s->x?X_RADIX-1:DEG) && syntax(s,a);
    }
    if(k>=ADD && k<=DIV) return syntax(s,a) && syntax(s,b);
    if(k!=PI && k!=EULER && !(k==VAR && letter(f)>='a' && letter(f)<='z') &&
       !((k==LOG || k==SQRT) && cas_exact_num(a)>0)) return false;
    for(int i=0;i<s->np;i++) if(s->params[i]==f) return true;
    if(s->np==QF_DIM) return false;
    s->params[s->np++]=f;
    return true;
}
/* Replace generators from inside out. Paired sin/cos or sinh/cosh
   are added lazily when their derivatives are read. Proving the
   polynomial identity in independent indeterminates suffices even
   when the actual generators have algebraic relations. */
static E formal(Field *s,E f,int depth) {
    if(!depth || --s->budget<0) return 0;
    if(f==s->x || !depends(f,s->x)) return f;
    E u=left(f);
    if(op(f)==LOG && op(u)==ABS) u=left(u);
    /* Expose every radical denominator to the signed exponent
       normalization below, including any chain-rule factors. */
    if(s->joint && (!isint(s->w,1) || s->radicals) && op(f)==DIV && op(right(f))==MUL &&
       (contains_kind(right(f),POW) || (s->radicals && contains_kind(right(f),SQRT)))) {
        E d=right(f);
        E t=op(left(d))==NUM?divide(u,left(d)):node(DIV,u,left(d));
        return formal(s,node(DIV,t,right(d)),depth-1);
    }
    E a=formal(s,u,depth-1);
    if(!a) return 0;
    if(generator(op(f)) || variable_power(f,s->x)) {
        /* A root inside a sum or phase need not be a common weight.
           Write B^(m/n) = B^h T^j with T=B^(1/n), 0<j<n. This uses
           only integer powers, even for odd roots of negative bases.
           Above the degree bound, retain B^(j/n) as one generator.
           T'/T=B'/(n B) then lives in the lower differential field. */
        E q=s->radicals?radical_power(f):0;
        int h=0,j=1;
        if(q) {
            int n=den(q);
            h=num(q)/n;j=num(q)%n;
            if(j<0) { h--;j+=n; }
            if(h< -DEG || h>DEG) return 0;
            f=node(POW,u,rat(j>DEG?j:1,n));
            if(j>DEG) j=1;
        }
        int i=0;
        for(;i<s->nl;i++) {
            E g=s->logs[i];
            if(g==f) break;
            /* Derivatives can shift an exponent by an integer. Keep
               the original power, pulling only integer factors into
               the coefficient field, without splitting its base. */
            if(!q && op(f)==POW && op(g)==POW && left(g)==u) {
                E n=sub(right(f),right(g));
                if(op(n)!=NUM && s->np && !depends(n,s->x) && scratch_available()>4900) {
                    E u=qf_param_div626(n,O,s->params,s->np);
                    if(u) n=u;
                }
                if(cas_exact_den(n)==1 && num(n)>=-DEG && num(n)<=DEG)
                    return mul(s->sym[i],cas_pow_int(a,num(n)));
            }
        }
        if(i==s->nl) {
            if(i==LOGS) return 0;
            s->nl++;
            s->logs[i]=f;s->sym[i]=var('A'+i);
        }
        E v=j==1?s->sym[i]:cas_pow_int(s->sym[i],j);
        return h?mul(v,cas_pow_int(a,h)):v;
    }
    /* The printed derivative may put the shifted rational power
       below a fraction bar instead of displaying a negative exponent. */
    E d=right(f);
    /* Nested derivatives may use sec(u)^2 or sech(u)^2.
       Reuse an existing tangent of the very same argument. */
    if(op(f)==DIV && op(d)==POW && isint(right(d),2)) {
        E c=left(d);
        int k=op(c);
        if(k==COS || k==COSH) for(int i=0;i<s->nl;i++) {
            E g=s->logs[i];
            if(op(g)==(k==COS?TAN:TANH) && left(g)==left(c))
                return mul(a,binary(k==COS?ADD:SUB,O,cas_pow_int(s->sym[i],2)));
        }
    }
    E q=op(f)==DIV && (s->radicals || op(d)==POW)?radical_power(d):0;
    if(q && depends(left(d),s->x)) {
        E b=formal(s,node(POW,left(d),neg(q)),depth-1);
        return b?mul(a,b):0;
    }
    E b=d?formal(s,d,depth-1):0;
    if(right(f) && !b) return 0;
    return node(op(f),a,b);
}
static bool active(const Field *s,E f) {
    if(depends(f,s->x)) return true;
    for(int i=0;i<s->nl;i++) if(depends(f,s->sym[i])) return true;
    return false;
}
static bool collect(const Field *,Poly *,E,int,uint32_t);
/* Retain denominator bases as formal polynomials. At least one
   nonzero numeric coefficient survives parameter specialization.
   Only factors already required by the input or its logarithmic
   derivatives are cleared, on the intervals where they are defined. */
static bool regular(const Field *s,E a) {
    /* Degree-mode inverse angles carry an explicit 180/pi. Clearing
       pi is safe and does not add a parameter specialization. */
    if(op(a)==PI || op(a)==EULER) return true;
    if(op(a)==VAR) return active(s,a);
    if(!active(s,a)) return false;
    int mem=scratch_mark();
    Poly *v=fresh(s);
    bool ok=false;
    if(v && collect(s,v,a,s->nl,0))
        for(int j=0;j<v->n;j++) if(cas_exact_num(v->c[j])) { ok=true;break; }
    scratch_release(mem);
    return ok;
}
static bool denominator(Field *s,Fraction *r,E a,int n) {
    if(n<1 || n>DEG || --s->budget<0) return false;
    if(cas_exact_num(a)) {
        E q=cas_pow_int(a,n);
        if(!cas_exact_num(q)) return false;
        r->p=divide(r->p,q);return exact(r->p);
    }
    if(op(a)==MUL)
        return denominator(s,r,left(a),n) && denominator(s,r,right(a),n);
    if(op(a)==POW && cas_exact_den(right(a))==1 && num(right(a))>0 &&
       num(right(a))<=DEG/n) return denominator(s,r,left(a),n*num(right(a)));
    int i=0;
    while(i<s->nb && s->base[i]!=a) i++;
    if(i==s->nb) {
        if(i==BASES || !regular(s,a)) return false;
        s->base[s->nb++]=a;
    }
    if(r->d[i]+n>DEG) return false;
    r->d[i]+=n;
    return true;
}
static Fraction common(Fraction a,const Fraction *b) {
    for(int i=0;i<BASES;i++) if(a.d[i]<b->d[i]) a.d[i]=b->d[i];
    return a;
}
static E scale(const Field *s,const Fraction *r,const Fraction *m) {
    E a=r->p;
    for(int i=0;i<s->nb;i++) {
        int power=m->d[i]-r->d[i];
        if(power<0) return 0;
        if(power) a=mul(a,cas_pow_int(s->base[i],power));
    }
    return exact(a)?a:0;
}
static bool fraction(Field *s,E f,Fraction *r,int depth) {
    if(!depth || --s->budget<0) return false;
    E a=left(f),b=right(f);
    int k=op(f);
    *r=(Fraction){.p=f};
    if(k==VAR || !active(s,f)) return true;
    if(k<ADD || k>NEG || !fraction(s,a,r,depth-1)) return false;
    if(k==NEG) { r->p=neg(r->p);return exact(r->p); }
    if(k==POW) {
        if(cas_exact_den(b)!=1 || num(b)<-DEG || num(b)>(a==s->x?X_RADIX-1:DEG)) return false;
        int n=num(b);
        if(n<0) {
            Fraction literal={.p=O};
            E p=r->p,t=scale(s,&literal,r);
            if(!t) return false;
            *r=(Fraction){.p=cas_pow_int(t,-n)};
            return exact(r->p) && denominator(s,r,p,-n);
        }
        for(int i=0;i<s->nb;i++) {
            if(r->d[i]*n>DEG) return false;
            r->d[i]*=n;
        }
        r->p=cas_pow_int(r->p,n);return exact(r->p);
    }
    Fraction v;
    if(!fraction(s,b,&v,depth-1)) return false;
    if(k==DIV) {
        Fraction literal={.p=r->p};
        r->p=scale(s,&literal,&v);
        return r->p && denominator(s,r,v.p,1);
    }
    if(k==MUL) {
        for(int i=0;i<s->nb;i++) {
            if(r->d[i]+v.d[i]>DEG) return false;
            r->d[i]+=v.d[i];
        }
        r->p=mul(r->p,v.p);
    } else {
        Fraction h=common(*r,&v);
        E p=scale(s,r,&h),q=scale(s,&v,&h);
        if(!p || !q) return false;
        *r=h;r->p=binary(k,p,q);
    }
    return exact(r->p);
}
/* Preserve the full generator degrees of ordinary inputs. For high
   powers of x, give x the low 16 bits and pack the remaining degrees
   into the upper half. regular() uses temporary rows only. All lasting
   rows are built after reading the field and fixing its layout. */
_Static_assert(LOGS==8 && DEG==32 && X_RADIX==65536 &&
               109ULL*33*33*33*33*33 <= (1ULL<<32) &&
               33ULL*22*22*22*22*22*22 <= (1ULL<<32) &&
               33ULL*14*14*14*14*14*14*14 <= (1ULL<<32) &&
               33ULL*10*10*10*10*10*10*10*10 <= (1ULL<<32) &&
               33*33*33<=65536 && 16*16*16*16<=65536 && 9*9*9*9*9<=65536 &&
               6*6*6*6*6*6<=65536 && 4*4*4*4*4*4*4*4<=65536, "mixed key overflow");
static unsigned xrange(const Field *s) {
    return s->wide?X_RADIX:s->nl<=5?109:DEG+1;
}
static int radix(const Field *s) {
    static const unsigned char base[2][LOGS+1]={
        {33,33,33,33,33,33,22,14,10},
        {33,33,33,33,16, 9, 6, 4, 4}};
    return base[s->wide][s->nl];
}
static int bound(const Field *s,int i) { return (i?radix(s):(int)xrange(s))-1; }
static int degree(const Field *s,uint32_t key,int j) {
    if(!j) return key%xrange(s);
    int b=radix(s);
    key/=xrange(s);
    while(--j>0) key/=b;
    return key%b;
}
static uint32_t unit(const Field *s,int j) {
    if(!j) return 1;
    uint32_t u=xrange(s);
    while(--j>0) u*=radix(s);
    return u;
}
static bool append(const Field *s,Poly *p,uint32_t key,E c) {
    if(!exact(c)) return false;
    if(isint(c,0)) return true;
    int i=0;
    while(i<p->n && p->key[i]!=key) i++;
    if(i==p->n) {
        if(i==p->cap) { *s->overflow=true;return false; }
        p->n++;p->key[i]=key;p->c[i]=c;
    } else {
        c=add(p->c[i],c);
        if(!exact(c)) return false;
        p->c[i]=c;
        if(isint(c,0)) {
            --p->n;p->key[i]=p->key[p->n];p->c[i]=p->c[p->n];
        }
    }
    return true;
}
/* Distribute short products of sparse polynomials directly into the
   mixed row. The caller has proved the degree bound, so a monomial
   cannot carry into the next digit. A pending factor list is shared by
   both sides of an addition. Stop before a dense expansion is costly. */
typedef struct Pending { const struct Pending *next; E f; int n; } Pending;
typedef struct { const Field *s; Poly *p; int left; } Sparse;
static bool sparse_terms(Sparse *r,E f,const Pending *more,uint32_t key,E c) {
    for(;;) {
        if(--r->left<0) return false;
        tick();
        E x=r->s->x;
        if(f==x) ++key;
        else if(!depends(f,x)) c=mul(c,f);
        else {
            CasView v=cas_view(f);
            int k=v.kind;
            if(k==ADD || k==SUB) {
                if(!sparse_terms(r,v.x,more,key,c)) return false;
                if(k==SUB) c=neg(c);
                f=v.y;continue;
            }
            if(k==MUL) {
                Pending tail={more,v.y,1};
                return sparse_terms(r,v.x,&tail,key,c);
            }
            if(k==NEG || k==DIV) {
                c=k==NEG?neg(c):divide(c,v.y);
                f=v.x;continue;
            }
            if(k!=POW) return false;
            int n=num(v.y);
            if(v.x!=x) {
                Pending tail={more,v.x,n-1};
                return sparse_terms(r,v.x,n>1?&tail:more,key,c);
            }
            key+=n;
        }
        if(!more) return append(r->s,r->p,key,c);
        if(more->n>1) {
            Pending tail={more->next,more->f,more->n-1};
            return sparse_terms(r,more->f,&tail,key,c);
        }
        f=more->f;more=more->next;
    }
}
static bool collect_poly(const Field *s,Poly *p,E f,int j,uint32_t key) {
    if(!exact(f) || scratch_available()<3100) return false;
    if(j<0) return append(s,p,key,f);
    E x=j?s->sym[j-1]:s->x;
    if(!depends(f,x)) return collect_poly(s,p,f,j-1,key);
    int d=polynomial_order(f,x);
    if(d<1 || d>bound(s,j)) return false;
    int mem=scratch_mark();
    if(!j && d>128) {
        Sparse r={s,p,2048};
        return sparse_terms(&r,f,NULL,key,O);
    }
    E *c=cas_dense_poly(f,x,&d);
    bool ok=true;
    for(int i=0;i<=d && ok;i++) if(!isint(c[i],0))
        ok=collect_poly(s,p,c[i],j-1,key+i*unit(s,j));
    scratch_release(mem);
    return ok;
}
static bool collect(const Field *s,Poly *p,E f,int j,uint32_t key) {
    int saved=mark();
    if(!collect_poly(s,p,f,j,key)) return false;
    cas_retain_many(saved,p->c,p->n);
    return true;
}
/* A power generator P(x)^b has logarithmic derivative b P'/P.
   High x-degree pivots can require division by b where a lower
   x-degree pivot is constant. Grade x by -1, power generators by 0,
   other generators by 1 and break ties with the usual key. This
   translation-invariant order is used only in a bounded search. */
static int grade(const Field *s,uint32_t key) {
    int n=-(int)(key%xrange(s));
    key/=xrange(s);
    unsigned b=radix(s),powers=s->powers;
    while(key) {
        if(!(powers&1)) n+=(int)(key%b);
        key/=b;powers>>=1;
    }
    return n;
}
static bool progress(const Field *s,uint32_t top,uint32_t next) {
    if(s->powers) {
        int d=grade(s,top)-grade(s,next);
        if(d) return d>0;
    }
    return s->reverse?top<next:top>next;
}
static int leading(const Field *s,Poly *p) {
    while(p->n) {
        int j=0;
        if(s->powers) {
            int best=grade(s,p->key[0]);
            for(int i=1;i<p->n;i++) {
                int g=grade(s,p->key[i]);
                if(g>best || (g==best && p->key[i]>p->key[j])) {
                    best=g;j=i;
                }
            }
        } else for(int i=1;i<p->n;i++)
            if(s->reverse?p->key[i]<p->key[j]:p->key[i]>p->key[j]) j=i;
        if(!zero(s,p->c[j])) return j;
        --p->n;p->key[j]=p->key[p->n];p->c[j]=p->c[p->n];
    }
    return -1;
}
static E quotient(const Field *s,E a,E b) {
    if(!exact(a) || !exact(b) || isint(b,0)) return 0;
    if(a==b) return O;
    if(isint(b,1)) return a;
    if(cas_exact_num(b) && op(a)==NUM) {
        E q=divide(a,b);
        return op(q)==NUM?q:0;
    }
    return s->np?qf_param_div626(a,b,s->params,s->np):0;
}
static bool subtract(const Field *s,Poly *r,const Poly *p,uint32_t shift,E scalar) {
    for(int i=0;i<p->n;i++) {
        if(shift) {
            uint32_t a=p->key[i],b=shift;
            unsigned width=xrange(s);
            if(a%width+b%width>=width) return false;
            a/=width;b/=width;
            unsigned rad=radix(s);
            while(a && b) {
                if(a%rad+b%rad>=rad) return false;
                a/=rad;b/=rad;
            }
        }
        if(!append(s,r,p->key[i]+shift,neg(mul(p->c[i],scalar)))) return false;
    }
    return true;
}
static E monomial(const Field *s,uint32_t key) {
    E u=cas_pow_int(s->x,degree(s,key,0));
    for(int i=1;i<=s->nl;i++) {
        int n=degree(s,key,i);
        if(n) u=mul(u,cas_pow_int(s->logs[i-1],n));
    }
    return u;
}
/* Before reduction, a single differential column is the union of
   at most one shifted copy of each coefficient. Reserve its support
   bound, not a second full-size residual in each projection. */
static Poly *image_row(const Field *s,const Poly *a,const Poly *c,const Poly *logs) {
    int n=a->n+c->n;
    for(int i=0;i<s->nl;i++) n+=logs[i].n;
    Poly *v=scratch_try(sizeof *v);
    return v && reserve(v,n<s->cap?n:s->cap)?v:NULL;
}
/* Complete column of H -> C H' + A H for a single monomial.
   Match the leading term after combining ties. The next layer of a
   logarithm tower need not have the same x-degree as its parent. */
static bool column(const Field *s,const Poly *a,const Poly *c,const Poly *logs,
                   uint32_t key,Poly *out) {
    out->n=0;
    if(!subtract(s,out,a,key,integer(-1))) return false;
    for(int i=0;i<=s->nl;i++) {
        int n=degree(s,key,i);
        if(n && !subtract(s,out,i?logs+i-1:c,key-unit(s,i),integer(-n))) return false;
    }
    return true;
}
static E pivot(const Field *s,Poly *a,Poly *c,Poly *logs,uint32_t top,E rhs,
               uint32_t *key,Poly *image) {
    for(int v=0;v<=s->nl+1;v++) {
        int i=v-1;
        if(s->alternate) i=a->n?(v==s->nl+1?-1:v):s->nl-v;
        Poly *p=i<0?a:i?logs+i-1:c;
        int j=leading(s,p);
        if(j<0) continue;
        uint32_t lead=p->key[j];
        bool fit=true;
        for(int k=0;k<=s->nl;k++) if(degree(s,top,k)<degree(s,lead,k)) fit=false;
        if(!fit || (i>=0 && degree(s,top,i)-degree(s,lead,i)>=bound(s,i))) continue;
        *key=top-lead+(i<0?0:unit(s,i));
        if(!column(s,a,c,logs,*key,image)) continue;
        j=leading(s,image);
        if(j<0 || image->key[j]!=top) continue;
        E z=quotient(s,rhs,image->c[j]);
        if(z && !isint(z,0)) return z;
    }
    /* At resonance the highest powers in T(x^m) can cancel. The
       lower surviving degree is not predicted by either leading term. */
    if(s->alternate) {
        int i=leading(s,a),j=leading(s,c);
        if(i>=0 && j>=0 && a->key[i]+1==c->key[j]) {
            E m=quotient(s,neg(a->c[i]),c->c[j]);
            if(cas_exact_den(m)==1 && num(m)>0 && num(m)<=DEG) {
                *key=num(m);
                if(column(s,a,c,logs,*key,image)) {
                    j=leading(s,image);
                    if(j>=0 && image->key[j]==top) return quotient(s,rhs,image->c[j]);
                }
            }
        }
    }
    return 0;
}
/* C clears FD, W'/W, D'/D and all L_i'. Set
     A = C (W'/W - D'/D),  G = C F D.
   Then C H' + A H = G. Differentiation of an L_i lowers that
   monomial, so at the current log degree we need just a univariate
   RDE. Even a vanishing pivot on specialization is safe: divide only
   in the polynomial ring of the parameters, then check the complete
   residual including the pivot. */
static E eliminate(const Field *s,Poly *a,Poly *c,Poly *r,Poly *logs,E answer,bool partial) {
    int ia=leading(s,a),ic=leading(s,c);
    if(ic<0) return 0;
    uint32_t ka=ia<0?0:a->key[ia];
    Poly *image=image_row(s,a,c,logs);
    if(!image) return 0;
    int saved=mark();
    int step=0;
    for(;;) {
        tick();
        int j=leading(s,r);
        if(j<0 || (partial && r->key[j]<ka)) break;
        /* The reverse order can start an infinite power series at a
           regular point. Stop the optional search well before that. */
        if(++step>(s->reverse?8:STEPS) || scratch_available()<5400) return 0;
        uint32_t top=r->key[j],key;
        E z=pivot(s,a,c,logs,top,r->c[j],&key,image);
        if(!z || !subtract(s,r,image,0,z)) return 0;
        j=leading(s,r);
        if(j>=0 && !progress(s,top,r->key[j])) return 0;
        if(s->powers && op(z)!=NUM && s->np) {
            E t=qf_param_div626(z,O,s->params,s->np);
            if(t) z=t;
        }
        answer=cas_add_mul(answer,z,monomial(s,key));
        if(!exact(answer)) return 0;
        CasRange keep[]={{r->c,r->n},{&answer,1}};
        cas_retain_ranges(saved,keep,2);
    }
    return answer;
}
/* A leading cancellation can hide an entire column, so its pivot
   is absent from the usual degree estimates. Check for a single
   resonant monomial with the logarithmic degree of the residual or
   one generator higher (when its derivative has exposed the pivot).
   A proposal is accepted only if the whole column is proportional. */
static E hidden(const Field *s,Poly *a,Poly *c,Poly *r,Poly *logs) {
    int i=leading(s,a),j=leading(s,c),k=leading(s,r);
    if(i<0 || j<0 || k<0 || a->key[i]+1!=c->key[j]) return 0;
    E m=quotient(s,neg(a->c[i]),c->c[j]);
    if(cas_exact_den(m)!=1 || num(m)<1 || num(m)>DEG) return 0;
    Poly *image=image_row(s,a,c,logs),*rest=fresh(s);
    if(!image || !rest) return 0;
    uint32_t base=num(m);
    for(int h=1;h<=s->nl;h++) {
        int d=degree(s,r->key[k],h)-degree(s,c->key[j],h);
        if(d>0) base+=d*unit(s,h);
    }
    for(int h=0;h<=s->nl;h++) {
        if(h && degree(s,base,h)>=bound(s,h)) continue;
        uint32_t key=h?base+unit(s,h):base;
        if(!column(s,a,c,logs,key,image)) continue;
        int t=leading(s,image);
        if(t<0 || image->key[t]!=r->key[k]) continue;
        E q=quotient(s,r->c[k],image->c[t]);
        copy_row(rest,r);
        if(q && subtract(s,rest,image,0,q) && leading(s,rest)<0)
            return mul(q,monomial(s,key));
    }
    return 0;
}
/* C H' + A H can lose every obvious leading pivot, even in a
   first-order pole. If H is a monomial, each surviving term has
   degree deg(H)+deg(A_j) or deg(H)-e_i+deg(C G_i'). Enumerate
   bounded candidates from one row, but certify the entire column. */
static E monomial_rde(const Field *s,Poly *a,Poly *c,Poly *r,Poly *logs) {
    int k=leading(s,r);
    if(k<0 || scratch_available()<8300) return 0;
    Poly *image=image_row(s,a,c,logs),*rest=fresh(s);
    if(!image || !rest) return 0;
    int saved=mark(),budget=32;
    uint32_t top=r->key[k];
    for(int i=-1;i<=s->nl;i++) {
        const Poly *p=i<0?a:i==0?c:logs+i-1;
        for(int j=0;j<p->n;j++) {
            uint32_t lead=p->key[j];
            bool fit=true;
            for(int h=0;h<=s->nl;h++) if(degree(s,top,h)<degree(s,lead,h)) fit=false;
            if(!fit || (i>=0 && degree(s,top,i)-degree(s,lead,i)>=bound(s,i))) continue;
            if(--budget<0) return 0;
            tick();
            rewind_pool(saved);
            uint32_t key=top-lead+(i<0?0:unit(s,i));
            if(!column(s,a,c,logs,key,image)) continue;
            int l=leading(s,image);
            if(l<0 || image->key[l]!=top) continue;
            E z=quotient(s,r->c[k],image->c[l]);
            if(!z) continue;
            copy_row(rest,r);
            if(subtract(s,rest,image,0,z) && leading(s,rest)<0)
                return mul(z,monomial(s,key));
        }
    }
    return 0;
}
/* Distribute a cleared angle scale over a sum to reconstruct the
   exact input form 180*(atan(u)/pi), which is displayed as atan(u)
   in degree mode. The scale is never cancelled for a parameter. */
static E remove_pi(E t,E pi) {
    if(op(t)==MUL && isint(left(t),180))
        return mul(left(t),divide(right(t),pi));
    return divide(t,pi);
}
static E render(const Field *s,E h,E d) {
    if(cas_degrees() && op(h)==PI && (op(d)==ADD || op(d)==SUB))
        return divide(s->w,binary(op(d),remove_pi(left(d),h),remove_pi(right(d),h)));
    if(op(s->w)==DIV) return divide(mul(left(s->w),h),mul(right(s->w),d));
    for(int i=0;i<s->nl;i++) if(contains_kind(d,op(s->logs[i])))
        return divide(mul(s->w,h),d);
    return mul(s->w,divide(h,d));
}
/* For a rational coefficient and W'/W=O(1/x^2) the term x^deg(D)
   can lose its pivot at infinity. Reduce once with that coefficient
   set to zero, then reduce its independent residual and solve for the
   missing coefficient. All residual equations must agree. */
static E solve(const Field *s,Poly *a,Poly *c,Poly *r,Poly *logs,E d) {
    if(s->nl && !s->reverse) {
        CasCheckpoint save=cas_checkpoint();
        E v=hidden(s,a,c,r,logs);
        if(!v && s->joint && !isint(d,1)) {
            cas_rewind(save.mem,save.pool);
            v=monomial_rde(s,a,c,r,logs);
        }
        scratch_release(save.mem);
        if(v && exact(v)) {
            E y=render(s,v,d);
            if(exact(y)) return y;
        }
        rewind_pool(save.pool);
    }
    int m=polynomial_order(d,s->x);
    bool resonant=false;
    if(!s->reverse && !s->nl && m>0 && m<=DEG) {
        int i=leading(s,a),j=leading(s,c);
        resonant=i>=0 && j>=0 && a->key[i]+1==c->key[j] &&
             zero(s,add(a->c[i],cas_scale(m,c->c[j])));
    }
    E y=eliminate(s,a,c,r,logs,Z,resonant);
    if(!y) return 0;
    if(r->n) {
        Poly *u=fresh(s);
        if(!resonant || !u || !subtract(s,u,a,m,O) ||
           !subtract(s,u,c,m-1,integer(m))) return 0;
        E h=eliminate(s,a,c,u,logs,cas_pow_int(s->x,m),true);
        int i=leading(s,r),j=leading(s,u);
        if(!h || i<0 || j<0 || r->key[i]!=u->key[j]) return 0;
        E z=quotient(s,r->c[i],u->c[j]);
        if(!z || !subtract(s,r,u,0,z) || leading(s,r)>=0) return 0;
        y=cas_sub_mul(y,z,h);
        /* Combine the two particular reductions before rendering. */
        int n;
        E *coeff=cas_dense_poly(y,s->x,&n);
        E compact=Z;
        for(int i=n;i>=0;i--) {
            E t=coeff[i];
            if(!exact(t)) return 0;
            if(op(t)!=NUM && s->np) {
                E u=qf_param_div626(t,O,s->params,s->np);
                if(u) t=u;
            }
            if(!isint(t,0)) compact=cas_add_mul(compact,t,cas_pow_int(s->x,i));
        }
        if(exact(compact)) y=compact;
    }
    if(isint(y,0) || !exact(y)) return 0;
    E answer=render(s,y,d);
    return exact(answer)?answer:0;
}
/* Mixed Hermite and logarithmic terms in the same tower.
   Unknown primitive H/D + sum b_i log|Q_i|. Only numerator factors
   of actual divisors of the integrand are eligible as Q_i. Use the
   cleared operator T(H) = C H' - (C D'/D) H. A term in the image of
   T can be stripped from any logarithmic column C D Q_i'/Q_i while
   solving for constant residues. This projection is only a search:
   replay the proposed residues in the full equation before return. */
typedef struct { Poly r; E b[2*BASES]; } Projection;

static bool project(const Field *s,Poly *p,Poly *r,Projection *out,
                    Projection *basis,int n,int *steps) {
    int m=scratch_mark(),saved=mark();
    Poly *image=NULL;
    if(s->direct) {
        copy_row(&out->r,r);
        r->n=0;
    } else {
        image=image_row(s,p,p+1,p+3);
        if(!image) return false;
        out->r.n=0;
    }
    while(r->n) {
        int i=leading(s,r);
        if(i<0) break;
        if(--*steps<0 || scratch_available()<5600) return false;
        tick();
        uint32_t top=r->key[i],key;
        E z=pivot(s,p,p+1,p+3,top,r->c[i],&key,image);
        if(z) {
            if(!subtract(s,r,image,0,z)) return false;
        } else {
            if(s->powers && s->np && op(r->c[i])!=NUM) {
                E t=qf_param_div626(r->c[i],O,s->params,s->np);
                if(t) r->c[i]=t;
            }
            if(!append(s,&out->r,top,r->c[i])) return false;
            --r->n;r->key[i]=r->key[r->n];r->c[i]=r->c[r->n];
        }
        i=leading(s,r);
        if(i>=0 && !progress(s,top,r->key[i])) return false;
        CasRange keep[]={{r->c,r->n},{out->r.c,out->r.n}};
        cas_retain_ranges(saved,keep,2);
    }
    scratch_release(m);
    /* Echelon form over the constants. Division by a potentially
       vanishing parameter is permitted only if the polynomial quotient
       is exact. Include all residual rows in the final verification. */
    for(;;) {
        int i=leading(s,&out->r);
        if(i<0) return true;
        uint32_t top=out->r.key[i];
        int j=0,k=-1;
        for(;j<n;j++) {
            k=leading(s,&basis[j].r);
            if(k>=0 && basis[j].r.key[k]==top) break;
        }
        if(j==n) return true;
        if(--*steps<0 || scratch_available()<5600) return false;
        E z=quotient(s,out->r.c[i],basis[j].r.c[k]);
        if(!z || !subtract(s,&out->r,&basis[j].r,0,z)) return false;
        for(int t=0;t<s->nc;t++) {
            out->b[t]=cas_sub_mul(out->b[t],z,basis[j].b[t]);
            if(!exact(out->b[t])) return false;
        }
        i=leading(s,&out->r);
        if(i>=0 && !progress(s,top,out->r.key[i])) return false;
        CasRange keep[]={{out->r.c,out->r.n},{out->b,s->nc}};
        cas_retain_ranges(saved,keep,2);
    }
}
static E unlift(const Field *s,E f) {
    for(int i=0;i<s->nl;i++) f=subst(f,s->sym[i],s->logs[i]);
    return f;
}
/* If every term has positive degree in an exponential generator
   and the cleared derivative preserves that degree, no degree-zero
   logarithmic column can help at positive degree. In the formal
   polynomial identity we may simply discard the degree-zero solution.
   Still replay the full remaining equation for the proposed H. */
static bool positive_weight(const Field *s,const Poly *p,const E *col) {
    for(int i=0;i<s->nl;i++) if(op(s->logs[i])==EXP) {
        bool ok=true;
        for(int j=0;j<s->nb && ok;j++)
            if(col[j] && depends(col[j],s->sym[i])) ok=false;
        for(int j=0;j<s->nl+3 && ok;j++) for(int k=0;k<p[j].n;k++) {
            int d=degree(s,p[j].key[k],i+1);
            if(j==2 ? !d : d!=(j==i+3)) { ok=false;break; }
        }
        if(ok) return true;
    }
    return false;
}
static E residues(const Field *s,Poly *p,E d,const E *col,const E *forms) {
    int n=0,steps=s->joint?(s->nc>s->nb?384:48):s->reverse?128:s->powers?768:512;
    int count=0;
    for(int i=0;i<s->nc;i++) if(col[i]) count++;
    Projection *table=scratch_try((count+1)*sizeof *table);
    Poly *r=fresh(s),*work=fresh(s);
    if(!table || !r || !work || scratch_available()<6400) return 0;
    for(int t=0;t<s->nc;t++) if(col[t]) {
        if(!collect(s,r,col[t],s->nl,0)) return 0;
        Projection *v=table+n;
        for(int i=0;i<s->nc;i++) v->b[i]=i==t?O:Z;
        v->r=*work;
        if(!project(s,p,r,v,table,n,&steps)) return 0;
        if(v->r.n) {
            Poly saved;
            if(!freeze(&saved,&v->r)) return 0;
            v->r=saved;
            n++;
        }
    }
    if(!n && !s->alternate) return 0;
    Projection *v=table+n;
    for(int i=0;i<s->nc;i++) v->b[i]=Z;
    v->r=*work;
    copy_row(r,p+2);
    if(!project(s,p,r,v,table,n,&steps) || (!s->direct && v->r.n)) return 0;
    E ans=Z;
    for(int i=0;i<s->nc;i++) if(!zero(s,v->b[i])) {
        r->n=0;
        E residue=neg(v->b[i]);
        if(op(residue)!=NUM && s->np) {
            E z=qf_param_div626(residue,O,s->params,s->np);
            if(z) residue=z;
        }
        if(!exact(residue) || !col[i] || !collect(s,r,col[i],s->nl,0) ||
           !subtract(s,p+2,r,0,residue)) return 0;
        ans=cas_add_mul(ans,residue,i>=s->nb?forms[i-s->nb]:cas_log_abs(unlift(s,s->base[i])));
    }
    E top=eliminate(s,p,p+1,p+2,p+3,Z,false);
    if(!top) return 0;
    E y=add(divide(top,d),ans);
    return exact(y)?y:0;
}
/* Two generators with the same argument and a closed derivative pair
   form a two-dimensional linear differential system. Order terms by
   the monomial outside the pair: the two coefficients of that monomial
   must be reduced together. */
typedef struct { int i,j; uint32_t u,v; int relation; } Pair;
/* In the quotient by S^2 = e (C^2 - 1), e = -1 for circular
   functions and +1 for hyperbolic ones, a homogeneous layer of
   degree d has only two monomials S*C^(d-1) and C^d. Expand each
   removed pair of S powers by exact integer binomial coefficients.
   Relation 2 is the swapped hyperbolic basis C^2 = 1 + S^2.
   None of these identities divides by a generator. */
static bool normal_pair(const Field *s,const Pair *b,Poly *p) {
    if(!b->relation) return true;
    for(int i=0;i<p->n;) {
        uint32_t key=p->key[i];
        int u=degree(s,key,b->i),v=degree(s,key,b->j);
        if(u+v>bound(s,b->j)) return false;
        if(u<2) { i++; continue; }
        tick();
        E c=p->c[i];
        --p->n;
        p->key[i]=p->key[p->n];
        p->c[i]=p->c[p->n];
        int m=u/2;
        key-=2*m*b->u;
        for(int j=0,t=1;j<=m;j++) {
            int sign=(b->relation<0?j:b->relation==1?m-j:0)&1;
            if(!append(s,p,key+2*j*b->v,cas_scale(sign?-t:t,c))) return false;
            t=t*(m-j)/(j+1);
        }
    }
    return true;
}
static E at_key(const Poly *p,uint32_t key) {
    for(int i=0;i<p->n;i++) if(p->key[i]==key) return p->c[i];
    return Z;
}
static int pair_top(const Field *s,const Pair *b,Poly *p,uint32_t *top) {
    if(!normal_pair(s,b,p)) return -1;
    for(;;) {
        int lead=-1,d=0;
        for(int i=0;i<p->n;i++) {
            uint32_t k=p->key[i];
            int u=degree(s,k,b->i),v=degree(s,k,b->j);
            if(!b->relation && u+v>1) return -1;
            if(!u && !v) continue;
            k-=u*b->u+v*b->v;
            if(u+v>d || (u+v==d && progress(s,k,*top))) {
                lead=i; *top=k; d=u+v;
            }
        }
        if(lead<0) return 0;
        if(!zero(s,p->c[lead])) return d;
        --p->n;
        p->key[lead]=p->key[p->n];
        p->c[lead]=p->c[p->n];
    }
}
static E cross(E a,E b,E c,E d) {
    return sub(mul(a,d),mul(b,c));
}
/* T(D*B) can lose all terms from differentiating D, where D is
   the trial denominator. Form the actual image by linearity before
   choosing a pivot, including terms below the selected layer. */
static bool pole_pair(const Field *s,const Pair *b,Poly *p,E d,uint32_t u,uint32_t v,
                      Poly *a,Poly *c) {
    int mem=scratch_mark();
    Poly *q=fresh(s),*tmp=fresh(s);
    if(!q || !tmp || !collect(s,q,d,s->nl,0)) return false;
    a->n=c->n=0;
    for(int j=0;j<q->n;j++) {
        /* Adding the layer key must not carry into another digit. */
        if(degree(s,q->key[j],b->i) || degree(s,q->key[j],b->j)) return false;
        E z=neg(q->c[j]);
        if(!column(s,p,p+1,p+3,q->key[j]+u,tmp) || !subtract(s,a,tmp,0,z) ||
           !column(s,p,p+1,p+3,q->key[j]+v,tmp) || !subtract(s,c,tmp,0,z)) return false;
    }
    scratch_release(mem);
    return true;
}
/* At a resonant hyperbolic frequency the two top rows measure
   only the same combination of the amplitudes. Look farther down
   this frequency for a row detecting the complementary combination.
   It may overlap a later pivot, so keep the complete residual test. */
static bool second_row(const Field *s,const Pair *b,const Poly *a,const Poly *c,
                       const Poly *r,E x,E u,E v,int order,E *z,E *t) {
    if(!b->relation || (zero(s,u) && zero(s,v))) return false;
    int parity=zero(s,sub(u,v))?-1:zero(s,add(u,v))?1:0;
    int saved=mark();
    for(int j=0;j<a->n+c->n;j++) {
        uint32_t k=j<a->n?a->key[j]:c->key[j-a->n];
        if(degree(s,k,b->i)+degree(s,k,b->j)!=order) continue;
        tick();
        rewind_pool(saved);
        E p=at_key(a,k),q=at_key(c,k),y=at_key(r,k);
        if(parity) {
            uint32_t other=degree(s,k,b->i)?k-b->u+b->v:k-b->v+b->u;
            p=add(p,cas_scale(parity,at_key(a,other)));
            q=add(q,cas_scale(parity,at_key(c,other)));
            y=add(y,cas_scale(parity,at_key(r,other)));
        }
        E det=cross(u,p,v,q);
        if(!exact(det) || zero(s,det)) continue;
        *z=quotient(s,cross(x,y,v,q),det);
        *t=*z?quotient(s,cross(u,p,x,y),det):0;
        if(*z && *t) return true;
    }
    rewind_pool(saved);
    return false;
}
/* Solve the two leading rows by exact polynomial division, even if
   the determinant can vanish on specialization. No division by a
   parameter remains in the result. Subtract both complete columns,
   so the coupled system can only succeed on a zero residual. */
static __attribute__((noinline)) E coupled_rows(const Field *s,Poly *p,const Pair *b,E d,E formal_d) {
    Poly *r=p+2,*a=fresh(s),*c=fresh(s);
    if(!a || !c) return 0;
    int saved=mark();
    E amp[3]={Z,Z,Z};
    uint32_t old=0;
    int previous=0;
    for(int step=0;step<(s->reverse?8:STEPS);step++) {
        tick();
        uint32_t top=0;
        int status=pair_top(s,b,r,&top);
        /* Factor out the shared C^(d-1) once per finished layer. */
        if(status>=0 && status<previous) {
            E c=s->logs[b->j-1],u=s->logs[b->i-1];
            E term=cas_add_mul(mul(amp[0],u),amp[1],c);
            amp[2]=cas_add_mul(amp[2],term,cas_pow_int(c,previous-1));
            if(!exact(amp[2])) return 0;
            amp[0]=amp[1]=Z;
        }
        if(!status) {
            if(!step) return 0;
            return r->n?eliminate(s,p,p+1,r,p+3,amp[2],false):amp[2];
        }
        if(status<0 || (step && (status>previous ||
           (status==previous && !progress(s,old,top)))) || scratch_available()<6400) return 0;
        previous=status;
        old=top;
        uint32_t power=(status-1)*b->v;
        uint32_t u=top+power+b->u,v=top+power+b->v;
        E x=at_key(r,u),y=at_key(r,v);
        bool found=false;
        int base=mark();
        /* At resonance A and C*d/dx can cancel the top degree.
           On the last pass also try the hidden degree predicted by
           the phase derivative. A diagonal contribution may coexist
           with an ordinary pivot at the same degree. Keep it only
           when the remaining rows are all eliminated exactly. */
        bool pole=s->alternate && b->relation && !isint(d,1);
        int limit=s->nl+(s->alternate && b->relation==1);
        for(int ii=s->alternate?-2:-1;ii<=limit+pole;ii++) {
            rewind_pool(base);
            uint32_t key=power,lead=0;
            if(ii>limit) {
                if(!pole_pair(s,b,p,formal_d,key+b->u,key+b->v,a,c)) return 0;
            } else if(ii>s->nl) {
                /* A constant amplitude can hide both leading terms. */
                if(!column(s,p,p+1,p+3,key+b->u,a) || !column(s,p,p+1,p+3,key+b->v,c)) continue;
            } else {
                /* The last pass tries differentiation before the
                   diagonal, giving a different pivot at tied degrees. */
                int i=ii==-2?b->i:ii;
                if(s->alternate && (ii==-1 || ii==0)) i=-1-ii;
                Poly *w=i<0?p:i==0?p+1:p+2+i;
                int j=leading(s,w);
                if(j<0) continue;
                lead=w->key[j];
                bool off=i==b->i || i==b->j;
                if(off) {
                    if(!degree(s,lead,i==b->i?b->j:b->i)) continue;
                    lead-=i==b->i?b->v:b->u;
                }
                bool fits=true;
                for(int h=0;h<=s->nl;h++)
                    if(degree(s,top,h)<degree(s,lead,h)) fits=false;
                if(!fits || (i>=0 && !off && degree(s,top,i)-degree(s,lead,i)>=bound(s,i))) continue;
                key+=top-lead+(i<0 || off?0:unit(s,i));
                if(!column(s,p,p+1,p+3,key+b->u,a) || !column(s,p,p+1,p+3,key+b->v,c)) continue;
            }
            uint32_t t0=0,t1=0;
            if(pair_top(s,b,a,&t0)!=status || pair_top(s,b,c,&t1)!=status ||
               t0!=t1) continue;
            /* With exp(+/-n*g), the sum or difference of the two
               degree-n columns can start strictly below either column.
               Combine the complete images, retaining all lower degrees. */
            int diagonal=0;
            if(t0!=top) {
                if(!s->alternate || b->relation!=1 || ii==-2 || !progress(s,t0,top)) continue;
                E p0=at_key(a,t0+power+b->u),q0=at_key(c,t0+power+b->u);
                if(zero(s,add(p0,q0))) diagonal=1;
                else if(zero(s,sub(p0,q0))) diagonal=-1;
                if(!diagonal || !subtract(s,a,c,0,integer(-diagonal)) ||
                   pair_top(s,b,a,&t0)!=status || t0!=top) continue;
            }
            E a0=at_key(a,u),a1=at_key(a,v),c0=at_key(c,u),c1=at_key(c,v);
            E z,t;
            if(diagonal) {
                if(!zero(s,cross(x,y,a0,a1))) continue;
                z=zero(s,a0)?quotient(s,y,a1):quotient(s,x,a0);
                if(!z) continue;
                t=diagonal==1?z:neg(z);
            } else if(ii==-2) {
                int h=leading(s,p);
                if(h<0 || p->key[h]<=lead || zero(s,a0) || zero(s,c1)) continue;
                z=quotient(s,x,a0);
                t=quotient(s,y,c1);
            } else {
                E det=cross(a0,a1,c0,c1);
                if(!exact(det)) continue;
                if(zero(s,det)) {
                    /* At a hyperbolic resonance the image may have
                       rank one. Pick a particular coefficient and
                       let the full residual certify compatibility. */
                    if(!s->alternate || !second_row(s,b,a,c,r,x,a0,c0,status,&z,&t)) {
                        E w=s->reverse?c0:a0;
                        z=zero(s,w)?quotient(s,y,s->reverse?c1:a1):quotient(s,x,w);
                        t=s->reverse?z:Z;
                        if(s->reverse) z=Z;
                    }
                } else {
                    z=quotient(s,cross(x,y,c0,c1),det);
                    t=z?quotient(s,cross(a0,a1,x,y),det):0;
                }
            }
            if(!z || !t || (isint(z,0) && isint(t,0))) continue;
            if(!subtract(s,r,a,0,z) || (!diagonal && !subtract(s,r,c,0,t))) return 0;
            E m=ii>limit?d:monomial(s,key-power);
            amp[0]=cas_add_mul(amp[0],z,m);
            amp[1]=cas_add_mul(amp[1],t,m);
            if(!exact(amp[0]) || !exact(amp[1])) return 0;
            if(ii==-2) {
                x=at_key(r,u);
                y=at_key(r,v);
                if(!zero(s,x) || !zero(s,y)) {
                    base=mark();
                    continue;
                }
            }
            found=true;
            break;
        }
        if(!found) return 0;
        CasRange keep[]={{r->c,r->n},{amp,3}};
        cas_retain_ranges(saved,keep,2);
    }
    return 0;
}
static E pair_trial(Field *s,Poly *p,const Poly *original,E d,E formal_d) {
    for(int i=0;i<s->nl;i++) {
        E f=s->logs[i];
        int k=op(f)==SIN?COS:op(f)==SINH?COSH:0;
        if(!k) continue;
        for(int j=0;j<s->nl;j++) if(op(s->logs[j])==k && left(s->logs[j])==left(f)) {
            Pair b={i+1,j+1,unit(s,i+1),unit(s,j+1),k==COS?-1:1};
            /* Keep the original formal search when any cleared
               denominator depends on the pair. */
            for(int h=0;h<s->nb;h++)
                if(depends(s->base[h],s->sym[i]) || depends(s->base[h],s->sym[j]))
                    b.relation=0;
            CasCheckpoint save=cas_checkpoint();
            /* Changing the eliminated square can avoid a dense
               expansion when the numerator contains higher S powers. */
            bool flip=false;
            if(b.relation) for(int r=0;r<original->n;r++) {
                if(degree(s,original->key[r],b.i)>1) { flip=true;break; }
            }
            for(int pass=0;pass<(flip?6:3);pass++) {
                if(pass==3) b=(Pair){j+1,i+1,unit(s,j+1),unit(s,i+1),k==COS?-1:2};
                if(scratch_available()<10600) scratch_reclaim();
                copy_row(p+2,original);
                s->reverse=pass%3==1;
                s->alternate=pass%3==2;
                E v=coupled_rows(s,p,&b,d,formal_d);
                s->reverse=s->alternate=false;
                if(v && exact(v)) {
                    E y=render(s,v,d);
                    if(exact(y)) return y;
                }
                cas_rewind(save.mem,save.pool);
            }
        }
    }
    return 0;
}
/* Real and imaginary logarithmic residues for Q=a U²+b V².
   The conjugate poles supply both DQ/Q and (V DU-U DV)/Q. Keep
   the matrix over the original constants. Introduce square roots
   only when rendering a nonzero residue, never in elimination. */
static E square_term(E p,E *c) {
    *c=O;
    if(op(p)==MUL && op(left(p))==NUM) { *c=left(p); p=right(p); }
    if(cas_exact_num(p)) { *c=mul(*c,p); return O; }
    if(op(p)!=POW || cas_exact_den(right(p))!=1) return 0;
    int n=num(right(p));
    return n>=2 && n<=DEG && !(n&1)?cas_pow_int(left(p),n/2):0;
}
/* 2 means strictly positive, 1 nonnegative. A half-angle chart
   for a nonnegative V is regular also where V vanishes but U does
   not. A raw atan(U/V) would jump across a regular point. */
static int side(E v) {
    tick();
    int k=op(v);
    if(k==EXP || k==COSH || k==PI || k==EULER) return 2;
    if(k==NUM) return num(v)>0?2:!num(v);
    if(k==SQRT || k==ABS) return side(left(v))==2?2:1;
    E a=left(v),b=right(v);
    if(k==POW && cas_exact_den(b)==1 && !(num(b)&1)) return 1;
    if((k==ADD || k==SUB) && isint(a,1) && (op(b)==SIN || op(b)==COS || op(b)==TANH))
        return 1;
    if(k!=ADD && k!=MUL) return 0;
    int p=side(a),q=side(b);
    return p && q?(k==ADD?(p>q?p:q):(p<q?p:q)):0;
}
/* A regular chart can also be chosen from the sign of V at the
   zeros of U. If U has at most one zero z, the half-angle formula
   with V(z)>=0 cannot have a removable cut: sqrt(U²+V²)+V=0
   requires U=0 and V<0. Do not sample signs numerically. */
static int crossing(E u,E v,E x,bool strict) {
    if(op(u)==MUL && side(right(u))==2 && !depends(right(u),x)) u=left(u);
    int k=op(u),j=op(v);
    bool log=k==LOG && op(left(u))!=ABS;
    if(log || k==ATAN || k==SINH || k==TANH ||
       (k==POW && !isint(right(u),0))) u=left(u);
    QFrac f;
    if(!qf_read(u,x,&f) || f.q.d || f.p.d!=1) return 0;
    E z=divide(sub(log?O:Z,f.p.c[0]),f.p.c[1]);
    if(op(z)!=NUM) return 0;
    if(j==ADD || j==SUB) {
        E t=right(v),w=left(v);
        if(!strict && j==ADD) {
            /* At a linear cut z, a same-sign sinh term reinforces
               the polynomial part. For a real power with base ±1
               the absolute value, wherever defined, is exactly 1. */
            E r=t,h=w;
            if(op(h)==SINH || op(h)==POW) { r=w;h=t; }
            if((op(r)==SINH || op(r)==POW) && qf_read(h,x,&f) && !f.q.d) {
                E m=qp_expr(&f.p,z);
                if(op(m)==NUM && qf_read(left(r),x,&f) && !f.q.d) {
                    E g=qp_expr(&f.p,z);
                    if(op(r)==SINH && op(g)==NUM) {
                        if(num(g)>=0 && num(m)>=0) return 1;
                        if(num(g)<=0 && num(m)<=0) return -1;
                    }
                    if(op(r)==POW && (isint(g,1) || isint(g,-1)) &&
                       (num(m)>=den(m) || num(m)<=-den(m))) return num(m)<0?-1:1;
                }
            }
        }
        if(j==ADD && (op(w)==SIN || op(w)==COS || op(w)==TANH)) {
            E r=t;t=w;w=r;
        }
        if((op(t)==SIN || op(t)==COS || op(t)==TANH) && qf_read(w,x,&f) && !f.q.d) {
            E h=qp_expr(&f.p,z);
            if(op(h)==NUM && (num(h)>=den(h) || num(h)<=-den(h))) return num(h)<0?-1:1;
        }
        if(!strict && j==ADD && (op(t)==LOG || op(t)==SQRT) && left(t)==x && cas_exact_num(z)<0)
            return 1;
    }
    bool simple=j==POW || j==SIN || j==ATAN || j==LOG || j==TANH || j==SINH;
    if(!qf_read(simple?left(v):v,x,&f) || f.q.d) return 0;
    E at=qp_expr(&f.p,z);
    if(op(at)!=NUM) return 0;
    int64_t n=num(at),d=den(at);
    if(strict && (!n || (j==LOG && (n<0 || n==d)))) return 0;
    if(j==POW) return n>=0?1:0;
    if(j==LOG) return n<=0 || n>=d?1:-1;
    if(j==SIN && (n>=3*d || n<=-3*d)) return 0;
    return n>=0?1:-1;
}
/* Recover a U^2 + b V^2 directly from the high coefficients.
   For deg(V^2)<deg(U), the polynomial part of sqrt(Q/lc(Q))
   at infinity uniquely determines monic U. The remainder must
   be exactly a rational multiple of a square. */
static bool high_square(E q,E z,E *u,E *v,E *a,E *b) {
    QFrac f;
    if(!qf_read(q,z,&f) || f.q.d || f.p.d<4 || (f.p.d&1)) return false;
    QPoly *p=&f.p,*h=&f.q,t;
    int n=p->d/2;
    *a=p->c[p->d];
    h->d=n;
    h->c[n]=O;
    for(int i=n-1;i>=0;i--) {
        E y=divide(p->c[i+n],*a);
        for(int j=i+1;j<n;j++) y=cas_sub_mul(y,h->c[j],h->c[i+n-j]);
        if(op(y)!=NUM) return false;
        h->c[i]=divide(y,integer(2));
        if(op(h->c[i])!=NUM) return false;
    }
    if(!qp_mul(&t,h,h) || !qp_addmul(p,&t,0,neg(*a)) || p->d>=n ||
       (p->d&1) || !qp_desquare(p,&t) || p->d) return false;
    *b=p->c[0];
    *u=qp_expr(h,z);*v=qp_expr(&t,z);
    return exact(*u) && exact(*v);
}
/* Complete the square in an arbitrary generator. The lower-field
   discriminant must be a rational constant times a proven square.
   Polynomial square-free decomposition also handles expanded squares.
   Thus the residue columns do not depend on a factored input. */
static bool complete(const Field *s,E q,E *u,E *v,E *a,E *b) {
    for(int j=s->nl-1;j>=0;j--) {
        E z=s->sym[j];
        int n=polynomial_order(q,z);
        if(n!=2) continue;
        int m=scratch_mark();
        E *c=cas_dense_poly(q,z,&n);
        if(n==2 && cas_exact_num(c[2])) {
            *a=c[2];
            E shift=divide(c[1],cas_scale(2,*a));
            E r=cas_sub_mul(c[0],*a,cas_pow_int(shift,2));
            *u=add(z,shift);
            *v=square_term(r,b);
            if(!*v && exact(r)) {
                QFrac f;
                QPoly t;
                if(qf_read(r,s->x,&f) && !f.q.d && !(f.p.d&1) &&
                   qp_desquare(&f.p,&t) && !f.p.d) {
                    *b=f.p.c[0];*v=qp_expr(&t,s->x);
                }
            }
            if(*v && cas_exact_num(*b) && exact(*u) && exact(*v)) {
                scratch_release(m);
                return true;
            }
        }
        scratch_release(m);
    }
    if(s->radicals) {
        for(int j=s->nl-1;j>=-1;j--) {
            E z=j<0?s->x:s->sym[j];
            if(polynomial_order(q,z)>=4 && high_square(q,z,u,v,a,b)) return true;
        }
    }
    return false;
}
static E angle_form(E u,E v,E a,E b,E x) {
    E ab=mul(a,b);
    if(op(ab)!=NUM || !num(ab)) return 0;
    if(num(ab)<0) {
        E w=divide(neg(b),a);
        if(op(w)!=NUM) return 0;
        E h=mul(unary(SQRT,w),v);
        E t=divide(sub(u,h),add(u,h));
        return divide(cas_log_abs(t),cas_scale(2,mul(a,unary(SQRT,w))));
    }
    if(num(a)<0) return 0;
    int p=side(u),q=side(v);
    int sign=1;
    if(!p && !q) {
        sign=crossing(u,v,x,false);
        if(sign) q=1;
        else if((sign=crossing(v,u,x,false))) p=1;
    }
    bool swap=p>q;
    if(swap) {
        E t=u;u=v;v=t;
        t=a;a=b;b=t;
        q=p;
    }
    if(!q) return 0;
    /* If a constant coordinate degenerates, V DU-U DV vanishes
       identically. Avoid introducing an artificial cut at U=0. */
    E zero=q==1 && !depends(v,x)?v:0;
    if(zero) q=2;
    E k=divide(a,b);
    if(op(k)!=NUM) return 0;
    if(sign<0) { v=neg(v);swap=!swap; }
    u=mul(unary(SQRT,k),u);
    if(q==1) v=add(v,unary(SQRT,add(cas_pow_int(u,2),cas_pow_int(v,2))));
    E t=unary(ATAN,divide(u,v));
    if(q==1) t=cas_scale(2,t);
    t=divide(swap?neg(t):t,unary(SQRT,ab));
    return zero?piece(node(EQ,zero,Z),Z,t):t;
}
/* Extract both residues before constructing one partial fraction
   per algebraic root. Work in a single ordinary coordinate z.
     P = Q^m (L Q' + A (V U' - U V')) + Q H' - m H Q'.
   Monic leading pivots determine L, A and then the coefficients of H.
   If a lower rational term contaminates either pivot, the complete
   coefficient check must still succeed. No interpolation is used. */
static E remove_head(E *p,int *n,E f,E z) {
    int k=polynomial_order(f,z);
    if(k<0 || k>96) return 0;
    int mem=scratch_mark();
    E *c=cas_dense_poly(f,z,&k);
    if(k>*n) { scratch_release(mem); return Z; }
    if(!cas_exact_num(c[k])) return 0;
    E scale=divide(p[k],c[k]);
    if(op(scale)!=NUM) return 0;
    for(int i=0;i<=k;i++) {
        p[i]=cas_sub_mul(p[i],scale,c[i]);
        if(op(p[i])!=NUM) return 0;
    }
    while(*n && isint(p[*n],0)) --*n;
    scratch_release(mem);
    return scale;
}
static E rational_square(E p,E q,E z,int m,bool interval) {
    int n=polynomial_order(q,z);
    if(n<6 || (n&1) || n>ROOT_DEG || (m+1)*n>96) return 0;
    E a,b,u=square_term(left(q),&a),v=square_term(right(q),&b);
    if(m && u && v && !isint(u,1) && !isint(v,1)) {
        if(op(q)==SUB) b=neg(b);
        QFrac check;
        if(!qf_read(q,z,&check) || check.q.d || check.p.d!=n) return 0;
    } else if(!high_square(q,z,&u,&v,&a,&b)) return 0;
    /* For endpoint subtraction require a chart with a strictly
       positive coordinate, hence no real pole and no branch cut. */
    if(interval && (cas_exact_num(a)<=0 || cas_exact_num(b)<=0 ||
       (side(v)!=2 && side(u)!=2))) return 0;
    int d=polynomial_order(p,z);
    if(d<1 || d>=(m+1)*n || scratch_available()<9200) return 0;
    E *c=cas_dense_poly(p,z,&d);
    for(int i=0;i<=d;i++) if(op(c[i])!=NUM) return 0;
    E *base=cas_dense_poly(q,z,&n);
    if(n<6 || !cas_exact_num(base[n])) return 0;
    for(int i=0;i<n;i++) if(op(base[i])!=NUM) return 0;
    E den=cas_pow_int(q,m);
    E w=cas_sub_mul(mul(v,diff(u,z)),u,diff(v,z));
    E l=remove_head(c,&d,mul(den,diff(q,z)),z);
    if(!l) return 0;
    E s=remove_head(c,&d,mul(den,w),z);
    if(!s || (!m && !cas_exact_num(s))) return 0;
    E h=Z;
    while(d>=n-1) {
        int k=d-n+1;
        if(!m || k>=n) return 0;
        E t=divide(c[d],cas_scale(k-m*n,base[n]));
        if(op(t)!=NUM) return 0;
        for(int i=k?0:1;i<=n;i++) {
            E y=cas_scale(k-m*i,base[i]);
            int j=k+i-1;
            if(op(y)!=NUM || op(c[j]=cas_sub_mul(c[j],t,y))!=NUM) return 0;
        }
        if(!isint(c[d],0)) return 0;
        while(d && isint(c[d],0)) d--;
        h=cas_add_mul(h,t,cas_pow_int(z,k));
    }
    if(d || !isint(c[0],0)) return 0;
    E y=divide(h,den);
    if(cas_exact_num(l)) y=cas_add_mul(y,l,cas_log_abs(q));
    if(cas_exact_num(s)) {
        E angle=angle_form(u,v,a,b,z);
        if(!angle) return 0;
        y=cas_add_mul(y,s,angle);
    }
    return exact(y)?y:0;
}
E risch_square731(E f,E x,bool interval) {
    if((op(f)!=MUL && op(f)!=DIV) || op(x)!=VAR || scratch_available()<12000) return 0;
    E dz=O;
    if(op(f)==MUL) {
        if(op(left(f))==DIV) { dz=right(f);f=left(f); }
        else if(op(right(f))==DIV) { dz=left(f);f=right(f); }
        else return 0;
    }
    E p=left(f),q=right(f);
    if(op(p)==DIV && op(q)==VAR) { dz=divide(dz,q);q=right(p);p=left(p); }
    if(op(q)==MUL && op(left(q))==VAR) { dz=divide(dz,left(q));q=right(q); }
    int m=0;
    if(op(q)==POW && cas_exact_den(right(q))==1) {
        int r=num(right(q));
        if(r<2 || r>16) return 0;
        m=r-1;q=left(q);
    }
    if(op(q)!=ADD && op(q)!=SUB) return 0;
    /* A repeated mixed divisor already present in the numerator
       can grow substantially under partial fraction expansion.
       Try its logarithmic and angular columns before that happens. */
    E coeff,a=left(q),b=right(q);
    if(op(a)==MUL && op(left(a))==NUM) a=right(a);
    if(op(b)==MUL && op(left(b))==NUM) b=right(b);
    bool mixed=false;
    if(m && depends(p,q)) {
        for(int k=SIN;k<=TANH && !mixed;k++) mixed=contains_kind(q,k);
    }
    if(!interval && isint(dz,1) && ((mixed && depends(a,x) && depends(b,x) &&
       square_term(a,&coeff) && square_term(b,&coeff)) ||
       (op(a)==POW && radical_power(a) && !(num(right(a))&1) && square_term(b,&coeff)) ||
       (op(b)==POW && radical_power(b) && !(num(right(b))&1) && square_term(a,&coeff)))) {
        extern E risch_conjugate730(E,E);
        CasCheckpoint start=cas_checkpoint();
        E y=risch_conjugate730(f,x);
        if(y) return y;
        cas_rewind(start.mem,start.pool);
    }
    E z=q;
    while(op(z)==ADD || op(z)==SUB) z=left(z);
    if(op(z)==MUL && op(left(z))==NUM) z=right(z);
    if(op(z)!=POW || cas_exact_den(right(z))!=1 || num(right(z))<2) return 0;
    z=left(z);
    if(!generator(op(z))) z=x;
    if(interval && z!=x) return 0;
    E t=x;
    if(z!=x) {
        if(!depends(z,x) || contains_kind(z,ABS)) return 0;
        E g=diff(z,x);
        if(isint(g,0)) return 0;
        if(g!=dz) {
            if(!isint(dz,1) || op(p)!=MUL) return 0;
            if(left(p)==g) p=right(p);
            else if(right(p)==g) p=left(p);
            else return 0;
        }
        t=var('~');
        if(depends(f,t)) return 0;
        q=subst(q,z,t);p=subst(p,z,t);
        if(depends(q,x) || depends(p,x)) return 0;
    } else if(!isint(dz,1)) return 0;
    E h=rational_square(p,q,t,m,interval);
    return h && z!=x?subst(h,t,z):h;
}
/* Earlier reductions can choose atan(U/V) on a regular zero of V.
   Only move additive primitives and their constant multiples; moving
   an angle under a nonconstant factor would change the derivative. */
E cas_angle_primitive730(E f,E x,E y,bool bounded) {
    int k=op(y);
    E a=left(y),b=right(y);
    if(k==ATAN) {
        /* Simplification can leave a positive scale outside U/V.
           Folding it into U keeps the chart regular at V = 0. */
        E ratio=a;
        while(op(ratio)==MUL) {
            E l=left(ratio),r=right(ratio);
            if(!depends(l,x) && side(l)==2) ratio=r;
            else if(!depends(r,x) && side(r)==2) ratio=l;
            else return y;
        }
        if(op(ratio)!=DIV) return y;
        E u=left(ratio),v=right(ratio);
        if(!depends(v,x) || side(v)==2 || depends(f,y) || scratch_available()<4600) return y;
        CasCheckpoint m=cas_checkpoint();
        for(E p=a;p!=ratio;) {
            E l=left(p),r=right(p);
            bool scale=!depends(l,x);
            u=mul(u,scale?l:r);
            p=scale?r:l;
        }
        E t=0;
        if(side(u)==2) t=neg(unary(ATAN,divide(v,u)));
        else {
            int sign=crossing(v,u,x,true);
            if(sign && bounded) {
                /* At a cut the oriented angle takes the value ±π/2.
                   The other half-plane differs by ±π. Endpoint
                   substitution evaluates only the selected branch. */
                E turn=sign>0?cas_pi():neg(cas_pi());
                t=piece(node(EQ,v,Z),divide(turn,integer(2)),
                        piece(node(LT,v,Z),add(y,turn),y));
            } else if(sign) t=angle_form(u,v,O,O,x);
        }
        scratch_release(m.mem);
        if(t && exact(t)) return retain_expr(m.pool,t);
        rewind_pool(m.pool);
    }
    if(k!=ADD && k!=SUB && k!=MUL && k!=DIV && k!=NEG) return y;
    tick();
    if((k!=MUL && k!=DIV) || !depends(b,x)) a=cas_angle_primitive730(f,x,a,bounded);
    if(b && k!=DIV && (k!=MUL || !depends(a,x))) b=cas_angle_primitive730(f,x,b,bounded);
    return a==left(y) && b==right(y)?y:(k==NEG?neg(a):binary(k,a,b));
}
/* Evaluate (C/Q) D u, with Q already removed from m. */
static E rate(const Field *s,const Fraction *l,const Fraction *m,E t,E u) {
    E v=mul(t,diff(u,s->x));
    for(int j=0;j<s->nl;j++) if(depends(u,s->sym[j])) {
        E w=scale(s,l+j,m);
        if(!w) return 0;
        v=cas_add_mul(v,w,diff(u,s->sym[j]));
    }
    return v;
}
static E conjugates(const Field *s,E q,const Fraction *l,const Fraction *m,E t,E d,E *form) {
    if(op(q)!=ADD && op(q)!=SUB) return 0;
    E a,b,u=square_term(left(q),&a),v=square_term(right(q),&b);
    if(u && v) {
        if(op(q)==SUB) b=neg(b);
    } else if(!complete(s,q,&u,&v,&a,&b)) return 0;
    if(u==v || !cas_exact_num(a) || !cas_exact_num(b)) return 0;
    E du=rate(s,l,m,t,u),dv=rate(s,l,m,t,v);
    if(!du || !dv) return 0;
    E w=mul(d,sub(mul(v,du),mul(u,dv)));
    if(isint(w,0) || !exact(w)) return 0;
    E y=angle_form(unlift(s,u),unlift(s,v),a,b,s->x);
    if(!exact(y)) return 0;
    *form=y;
    return w;
}
/* D=prod Q_i^n_i can contain logarithms. Use
       C D'/D = sum n_i (C/Q_i) [d_x Q_i + sum L_j' d_j Q_i].
   Increasing C by only the missing factors avoids a D^2 expansion.
   Terms denoted by d_j are formal partial derivatives. */
static E trial(Field *s,Fraction r,const Fraction *h,
               const Fraction *l,const unsigned char *n,bool logtest) {
    Fraction one={.p=O},m=one;
    E d=O;
    for(int j=0;j<s->nl;j++) m=common(m,l+j);
    E col[2*BASES]={0},forms[BASES];
    s->nc=s->nb;
    if(n) for(int i=0;i<s->nb;i++) if(n[i] || (logtest && r.d[i])) {
        if(n[i]>r.d[i] || m.d[i]>=DEG) return 0;
        r.d[i]-=n[i];
        if(logtest) {
            if(!m.d[i]) m.d[i]=1;
            for(int j=0;j<s->nl;j++) if(depends(s->base[i],s->sym[j]) && m.d[i]<=l[j].d[i])
                m.d[i]=l[j].d[i]+1;
        } else m.d[i]++;
        d=mul(d,cas_pow_int(s->base[i],n[i]));
    }
    m=common(common(m,&r),h);
    E g=scale(s,&r,&m),a=scale(s,h,&m),c=scale(s,&one,&m);
    if(!g || !a || !c || !exact(d)) return 0;
    if(n) for(int i=0;i<s->nb;i++) if(n[i] || (logtest && r.d[i])) {
        E q=s->base[i];
        m.d[i]--;
        E t=scale(s,&one,&m);
        if(!t) return 0;
        E v=rate(s,l,&m,t,q);
        if(!v) return 0;
        if(logtest && r.d[i]) {
            E w=conjugates(s,q,l,&m,t,d,forms+(s->nc-s->nb));
            if(w) col[s->nc++]=w;
        }
        m.d[i]++;
        if(logtest) col[i]=mul(d,v);
        if(n[i]) a=sub(a,cas_scale(n[i],v));
    }
    E formal_d=d;
    for(int i=0;i<s->nl;i++) d=subst(d,s->sym[i],s->logs[i]);
    if(!exact(a) || !exact(d)) return 0;
    Poly *p=scratch_try((3+s->nl)*sizeof *p);
    if(!p || !reserve(p+2,s->cap) || scratch_available()<5500) return 0;
    for(int i=0;i<s->nl+2;i++) {
        E w=i==0?a:i==1?c:scale(s,l+i-2,&m);
        p[2].n=0;
        if(!w || !collect(s,p+2,w,s->nl,0) || !freeze(p+i+(i>=2),p+2)) return 0;
    }
    p[2].n=0;
    if(!collect(s,p+2,g,s->nl,0)) return 0;
    if(logtest) {
        Poly original;
        bool orig=freeze(&original,p+2);
        CasCheckpoint m0=cas_checkpoint();
        unsigned powers=0;
        for(int i=0;i<s->nl;i++) if(op(s->logs[i])==POW) powers|=1u<<i;
        bool homogeneous=s->nc==s->nb && positive_weight(s,p,col);
        int passes=powers?4:2;
        if(powers && s->nl<=2) for(int i=0;i<s->nl;i++) {
            E g=s->logs[i];
            if(op(g)==POW && left(g)==s->x && !depends(right(g),s->x)) passes=6;
        }
        /* Attempt an echelon solve on the original residue columns
           first. A low-degree rational derivative may lie below both
           leading terms. Keeping this part intact avoids coefficient
           growth before extracting the logarithm and angle. */
        bool direct=orig && !isint(d,1) && s->nc>s->nb;
        for(int i=direct?-1:0;i<passes;i++) {
            if(i>0 || (direct && !i)) {
                cas_rewind(m0.mem,m0.pool);
                if(scratch_available()<15600) scratch_reclaim();
                copy_row(p+2,&original);
            }
            s->direct=i<0;
            s->alternate=i>0 && (i&1);
            /* At resonance the highest powers in the numerator may
               cancel. Try the opposite order in small towers only. */
            s->reverse=i>=4;
            s->powers=i>=2 && !s->reverse?powers:0;
            E v;
            if(homogeneous) {
                E h=eliminate(s,p,p+1,p+2,p+3,Z,false);
                v=h?divide(h,d):0;
                if(!exact(v)) v=0;
            } else v=residues(s,p,d,col,forms);
            if(v || !orig) return v;
        }
        return 0;
    }
    /* A disappearing high pivot may leave a regular triangular
       system in the opposite order. Only the residual is mutable;
       the other columns lose at most provably zero terms. */
    Poly *copy=fresh(s);
    if(copy) copy_row(copy,p+2);
    CasCheckpoint mark0=cas_checkpoint();
    E y=solve(s,p,p+1,p+2,p+3,d);
    if(y || !copy) return y;
    cas_rewind(mark0.mem,mark0.pool);
    copy_row(p+2,copy);
    s->reverse=true;
    y=solve(s,p,p+1,p+2,p+3,d);
    s->reverse=false;
    if(y || s->nl<2) return y;
    cas_rewind(mark0.mem,mark0.pool);
    if(scratch_available()<=8100) scratch_reclaim();
    return scratch_available()>8100?pair_trial(s,p,copy,d,formal_d):0;
}
/* Form W'/W without changing the original bases of nonintegral
   powers. A logarithm is needed only for a varying exponent. */
static E weight(Field *s,E *p) {
    E v=Z;
    s->w=O;
    /* An exponential in a sum or in a nontrivial denominator can
       remain a generator even when it cannot be factored out. */
    bool roots=s->joint;
    for(int i=0,miss=0;;) {
        bool inverse=false;
        int skip=miss;
        E u=miss<10?find_weight(*p,s->x,22,false,&inverse,&skip,roots):0;
        if(!u) {
            if(!roots) break;
            /* Retry with internal root generators only if some
               fractional powers were present but not factored out. */
            if(!i && !miss) return 0;
            s->radicals=!i;
            roots=false;miss=0;
            continue;
        }
        E rest=strip(*p,u,22,inverse);
        if(!rest) { miss++;continue; }
        if(++i>4) return 0;
        *p=rest;
        miss=0;
        E a=left(u),b=right(u);
        if(!syntax(s,a)) return 0;
        E t=diff(a,s->x);
        /* For a rational exponent q=n+r, 0<r<1, put B^n in
           the rational coefficient field and B^r in W. Its
           logarithmic derivative r B'/B stays in the lower field.
           Never split a product inside B or choose roots by sign. */
        E q=radical_power(u);
        if(q) {
            if(inverse) q=neg(q);
            if(op(q)!=NUM) return 0;
            int n=num(q)/den(q)-(num(q)<0);
            if(n< -DEG || n>DEG) return 0;
            if(n) *p=n<0?divide(*p,cas_pow_int(a,-n)):mul(*p,cas_pow_int(a,n));
            b=sub(q,integer(n));
            if(op(b)!=NUM) return 0;
            u=power(a,b);
            inverse=false;
        }
        if(q || op(u)==POW) {
            if(!syntax(s,b)) return 0;
            t=divide(mul(b,t),a);
            if(depends(b,s->x)) t=cas_add_mul(t,diff(b,s->x),unary(LOG,a));
        }
        s->w=binary(inverse?DIV:MUL,s->w,u);
        v=binary(inverse?SUB:ADD,v,t);
    }
    return exact(s->w) && exact(v)?v:0;
}
/* Regroup long algebraic sums only in the temporary integrand.
   The sign of a block is the sign of its first term. On prepending
   a term, change the operation if its sign differs from that block.
   This preserves order and avoids a deeper recursive reader. */
static __attribute__((noinline)) E shallow(E a) {
    E x=op(a)==DIV?left(a):a,v=x;
    for(int i=0;i<12;i++){
        if(op(v)!=ADD && op(v)!=SUB) return a;
        v=left(v);
    }
    E blocks[16];
    unsigned signs=0;
    int n=0;
    v=x;
    while(op(v)==ADD || op(v)==SUB){
        if(n==16) return a;
        E b=right(v);
        int sign=op(v);
        v=left(v);
        for(int i=1;i<6 && (op(v)==ADD || op(v)==SUB);i++){
            b=node(sign==op(v)?ADD:SUB,right(v),b);
            sign=op(v);
            v=left(v);
        }
        if(sign==SUB) signs|=1u<<n;
        blocks[n++]=b;
    }
    while(n){
        n--;
        v=node(signs&(1u<<n)?SUB:ADD,v,blocks[n]);
    }
    return op(a)==DIV?node(DIV,v,right(a)):v;
}
/* A large expanded numerator also reaches the domain and substitution
   passes before the tower. Bound their recursion on the same input.
   Leave the original numeric order and all denominator factors alone. */
E risch_compact744(E f,E x) {
    E p=left(f);
    if(op(p)!=MUL) return f;
    E a=left(p),b=right(p);
    bool second=op(b)==ADD || op(b)==SUB;
    E u=second?b:a;
    if(op(u)!=ADD && op(u)!=SUB) return f;
    extern int cas_tree_depth(E);
    /* Avoid constructing a deeper right-hand block close to the
       pool limit. At most 16 block joins, 5 inner links and 2
       enclosing operators can be added to an individual term. */
    /* Polynomials have their own coefficient reader. Duplicating their
       sum here could consume its working space before it even starts. */
    if(cas_tree_depth(u)<13 || cas_has_signal(f) || polynomial_order(u,x)>=0 ||
       contains_kind(f,REAL) || contains_kind(f,INF)) return f;
    /* Preserve an existing power series in a single lower generator.
       The polynomial reduction also uses that form to prove obstructions. */
    E end=right(u);
    if(op(end)==POW && polynomial_order(u,left(end))>=0) return f;
    if(cas_tree_depth(u)>73) {
        for(E t=u;op(t)==ADD || op(t)==SUB;t=left(t))
            if(cas_tree_depth(right(t))>73) return f;
    }
    E v=shallow(u);
    if(u==v) return f;
    return node(DIV,second?node(MUL,a,v):node(MUL,v,b),right(f));
}
static bool read(Field *s,E f,Fraction *r) {
    if(f) f=shallow(f);
    if(!f || !syntax(s,f)) return false;
    E q=formal(s,f,28);
    return q && fraction(s,q,r,26);
}
/* A radical indeterminate is useful for resolving a quadratic
   residue, but prunes relations among nested parameter powers in
   ordinary joint reduction. Keep the two bases separate. */
enum { SINGLE_FIELD, JOINT_FIELD, QUADRATIC_FIELD };
static E attempt_size(E f,E x,bool *stripped,int cap,bool *overflow,int joint) {
    Field s={.x=x,.w=O,.budget=2100,.cap=cap,.overflow=overflow,.joint=joint,.radicals=joint==QUADRATIC_FIELD};
    E p=f,v=stripped?weight(&s,&p):Z;
    if(!v) return 0;
    if(stripped) *stripped=!isint(s.w,1);
    Fraction r,h,l[LOGS];
    /* Give the denominator priority over a shifted derivative such
       as x^(a-1). This keeps x^a as the degree-one coordinate. */
    if(s.radicals && op(p)==DIV && (!syntax(&s,right(p)) || !formal(&s,right(p),24))) return 0;
    if(!read(&s,p,&r) || !read(&s,v,&h)) return 0;
    if(isint(s.w,1) && !s.nl && (stripped || !joint)) return 0;
    for(int i=0;i<s.nl;i++) {
        E g=s.logs[i];
        int k=op(g);
        E t;
        if(k==TAN || k==TANH)
            t=mul(diff(left(g),x),binary(k==TAN?ADD:SUB,O,cas_pow_int(g,2)));
        else if(k==POW && !depends(right(g),x))
            t=mul(g,divide(mul(right(g),diff(left(g),x)),left(g)));
        else t=diff(g,x);
        if(!read(&s,t,l+i)) return 0;
    }
    if(!s.nb && !s.nl) return 0;
    CasCheckpoint start=cas_checkpoint();
    E y;
    if(stripped || joint) {
        y=trial(&s,r,&h,l,NULL,false);
        if(y) return y;
        cas_rewind(start.mem,start.pool);
    }
    /* A pole of order j of the rational unknown normally contributes
       j+max(1,ord_pole(W'/W)) to F. This candidate is only a search
       heuristic. The full equation, not the estimate, certifies H. */
    unsigned char n[BASES]={0};
    bool any=false;
    for(int i=0;i<s.nb;i++) {
        int k=r.d[i]-(h.d[i]?h.d[i]:1);
        if(k>0) { n[i]=k;any=true; }
    }
    /* A normal pole gains one order under differentiation. For
       an exponential or a power generator the derivative contains
       the generator itself. Also account for poles supplied by the
       other derivatives before trying the ordinary degree estimate. */
    bool angular=stripped && (contains_kind(f,SIN) || contains_kind(f,SINH));
    if(any && (joint || angular)) {
        unsigned char special[BASES]={0};
        bool changed=false;
        for(int i=0;i<s.nb;i++) if(r.d[i]) {
            bool normal=true;
            int drop=h.d[i];
            for(int j=0;j<s.nl;j++) {
                if(l[j].d[i]>drop) drop=l[j].d[i];
                if(s.base[i]==s.sym[j] && (op(s.logs[j])==EXP || op(s.logs[j])==POW))
                    normal=false;
            }
            if(!drop && normal) drop=1;
            if(r.d[i]>drop) special[i]=r.d[i]-drop;
            if(special[i]!=n[i]) changed=true;
        }
        if(changed) {
            y=trial(&s,r,&h,l,special,false);
            if(y) return y;
            cas_rewind(start.mem,start.pool);
        }
    }
    if(any && (stripped || joint)) {
        y=trial(&s,r,&h,l,n,false);
        if(y) return y;
        cas_rewind(start.mem,start.pool);
    }
    /* A short residue projection also catches a logarithmic term
       sharing the pole with this rational part. */
    bool residue=false;
    for(int i=0;i<s.nb;i++) if(r.d[i]) residue=true;
    return (s.nl || joint) && residue && isint(s.w,1)?trial(&s,r,&h,l,n,true):0;
}
/* Keep coefficient arithmetic affordable in small arenas. Retry only
   when a mutable polynomial actually exhausted its term capacity. */
static E attempt(E f,E x,bool *stripped,int joint) {
    CasCheckpoint start=cas_checkpoint();
    int room=(int)scratch_available();
    int limit=room<12600?68:room<15600?112:TERMS;
    for(int cap=68;;cap=cap<112?112:TERMS) {
        bool overflow=false;
        E y=attempt_size(f,x,stripped,cap,&overflow,joint);
        if(y || !overflow || cap>=limit) return y;
        cas_rewind(start.mem,start.pool);
    }
}

/* In a common base, B^(m*p+q+d) = (B^p)^m B^q B^d.
   Both nonintegral powers must occur in the original field. Test the
   exponent difference as a polynomial identity, never dividing by a
   parameter. For exponentials use the same relation with d=0. */
typedef struct { E x,g,h,vars[QF_DIM]; int n,budget; bool joint; } Relation;
/* In a mixed field the denominator can contain unrelated bases.
   Each exponent is compared only to the exponents of the same base.
   Keep all exponentials together and treat nested functions as atoms. */
static E joint_power(const Relation *r,E f) {
    E g[QF_DIM],powers[QF_DIM];
    int c[QF_DIM],n=0,k=op(f);
    for(int i=0;i<r->n;i++) {
        E t=r->vars[i];
        if(f==t) return f;
        if(op(t)!=k || (k==POW && left(t)!=left(f))) continue;
        g[n]=t;
        powers[n++]=k==EXP?left(t):right(t);
    }
    E a=k==EXP?left(f):right(f);
    /* Homogeneous exponential relations survive multiplication by a
       common expression, even at its zeros. Leave that factor intact
       in the actual generators and only compare their coefficients. */
    if(k==EXP && n && op(a)==MUL) for(int j=0;j<2;j++) {
        E shared=j?left(a):right(a);
        int i=0;
        while(i<n && op(powers[i])==MUL &&
              (left(powers[i])==shared || right(powers[i])==shared)) i++;
        if(i!=n) continue;
        a=j?right(a):left(a);
        for(i=0;i<n;i++) {
            E t=powers[i];
            powers[i]=left(t)==shared?right(t):left(t);
        }
        break;
    }
    if(!n || !qf_relation722(a,powers,n,r->x,c) || (k==EXP && c[n])) return f;
    E p=0;
    for(int i=0;i<n;i++) if(c[i]) {
        /* Only exponentials are known to be nonzero here. */
        if(k==POW && c[i]<0) return f;
        E t=c[i]==1?g[i]:node(POW,g[i],integer(c[i]));
        p=p?node(MUL,p,t):t;
    }
    return !c[n]?p:node(MUL,p,node(POW,left(f),integer(c[n])));
}
static E related(Relation *r,E f,int depth) {
    if(!depth || --r->budget<0) return 0;
    E g=r->g,h=r->h;
    if(f==g || f==h || op(f)<ADD || !depends(f,r->x)) return f;
    int k=op(f);
    E u=left(f),v=right(f);
    if(r->joint && (k==EXP || variable_power(f,r->x))) return joint_power(r,f);
    if(!r->joint && k==op(g) && (k==EXP || (k==POW && left(g)==u && variable_power(f,r->x)))) {
        E a=k==EXP?u:v,b=k==EXP?left(g):right(g);
        for(int m=h?1:2;m<=(h?4:12);m++) {
            tick();
            int saved=mark();
            if(--r->budget<0) return 0;
            E t=cas_scale(m,b);
            if(!exact(t)) { rewind_pool(saved);continue; }
            E z=sub(a,t);
            if(h) z=sub(z,k==EXP?left(h):right(h));
            if(op(z)!=NUM && scratch_available()>4900)
                z=qf_param_div626(z,O,r->vars,r->n);
            int d=z?cas_exact_num(z):0;
            bool ok=z && cas_exact_den(z)==1 && d>=-DEG && d<=DEG && (!d || k==POW);
            rewind_pool(saved);
            if(ok) {
                t=m==1?g:node(POW,g,integer(m));
                if(h) t=node(MUL,t,h);
                return !d?t:node(MUL,t,node(POW,u,integer(d)));
            }
        }
    }
    if(k<ADD || k>NEG) return f;
    E a=related(r,u,depth-1);
    E b=v?related(r,v,depth-1):0;
    if(!a || (v && !b)) return 0;
    return a==u && b==v?f:node(k,a,b);
}
/* B B^(p-1) occurs in derivatives with B=exp(u). Folding that
   factor early keeps a positive base out of the pole candidates. */
static E fold_exp(E f,int depth) {
    int k=op(f);
    if(!depth || k<ADD || k>NEG) return f;
    E l=left(f),r=right(f);
    E a=fold_exp(l,depth-1), b=r?fold_exp(r,depth-1):0;
    if(k==MUL && op(b)==POW && op(left(b))==EXP &&
        (a==left(b) || (op(a)==MUL && right(a)==left(b)))) {
        E exponent=right(b);
        E t=op(exponent)==SUB && isint(right(exponent),1)?left(exponent):add(exponent,O);
        E g=node(POW,left(b),t);
        return a==left(b)?g:node(MUL,left(a),g);
    }
    return a==l && b==r?f:node(k,a,b);
}
/* Prefer the actual denominator powers. Distinct exponents in the
   expanded numerator need not include either basis exponent alone. */
typedef struct { E x,g[4]; int n,budget; } Seeds;
static void divisors(Seeds *s,E f,bool inv,int depth) {
    int k=op(f);
    if(!depth || k<ADD || s->n==4 || --s->budget<0) return;
    E a=left(f),b=right(f);
    if(inv && (k==EXP || (k==POW && op(b)!=NUM)) && depends(f,s->x)) {
        for(int i=0;i<s->n;i++) if(s->g[i]==f) return;
        s->g[s->n++]=f;
        return;
    }
    if(k==POW && cas_exact_den(b)==1) {
        divisors(s,a,inv!=(num(b)<0),depth-1);
    } else if((k>=ADD && k<=DIV) || k==NEG) {
        divisors(s,a,inv,depth-1);
        if(b) divisors(s,b,inv!=(k==DIV),depth-1);
    }
}
static E coupled(E f,E x,bool *rewritten) {
    Seeds s={.x=x,.budget=240};
    divisors(&s,f,false,22);
    if(s.n<2) return 0;
    Field check={.x=x,.budget=1400};
    if(!syntax(&check,f)) return 0;
    f=fold_exp(f,22);
    Relation r={.x=x,.budget=520,.joint=true};
    r.n=s.n;
    memcpy(r.vars,s.g,s.n*sizeof *s.g);
    E v=related(&r,f,22);
    if(v && v!=f) {
        *rewritten=true;
        return attempt(v,x,NULL,true);
    }
    return 0;
}
static E dependent(E f,E x) {
    Field s={.x=x,.budget=1400};
    if(!syntax(&s,f)) return 0;
    f=fold_exp(f,22);
    E q=formal(&s,f,26);
    if(!q || s.nl<2) return 0;
    Relation r={.x=x,.n=s.np,.budget=1200};
    memcpy(r.vars,s.params,r.n*sizeof *r.vars);
    if(r.n<QF_DIM) r.vars[r.n++]=x;
    for(int j=0;j<s.nl && r.n<QF_DIM;j++) r.vars[r.n++]=s.logs[j];
    /* Try one generator first. All transformed inputs go through the
       same exact differential equation and complete residual check. */
    int tries=0;
    for(int j=-1;j<s.nl;j++) for(int i=s.nl-1;i>=0;i--) {
        E g=s.logs[i],h=j<0?0:s.logs[j];
        if(op(g)!=EXP && (op(g)!=POW || op(right(g))==NUM)) continue;
        if(h && (i==j || op(g)!=op(h) || (op(g)==POW && left(g)!=left(h)))) continue;
        CasCheckpoint start=cas_checkpoint();
        r.g=g;r.h=h;
        E v=related(&r,f,22);
        if(!v) return 0;
        if(v!=f) {
            if(++tries>5) return 0;
            bool stripped=false;
            E y=attempt(v,x,&stripped,false);
            if(y) return y;
        }
        cas_rewind(start.mem,start.pool);
    }
    return 0;
}
static E single(E f,E x) {
    if(op(x)!=VAR || letter(x)<'a' || letter(x)>'z' || scratch_available()<8500 ||
       (op(f)!=MUL && op(f)!=DIV && op(f)!=ADD && op(f)!=SUB && op(f)!=NEG &&
        op(f)!=EXP && op(f)!=POW && op(f)!=LOG)) return 0;
    bool stripped=false;
    CasCheckpoint start=cas_checkpoint();
    bool rewritten=false;
    E y=coupled(f,x,&rewritten);
    if(y) return y;
    /* For one repeated pole, the normalized equation already covers
       all the denominator generators. Repeating the projection with
       dependent powers treated as independent can exhaust the budget.
       Products of distinct poles still get the separate basis search. */
    if(rewritten && op(f)==DIV && op(right(f))==POW &&
       cas_exact_den(right(right(f)))==1 && num(right(right(f)))>1) return 0;
    cas_rewind(start.mem,start.pool);
    if(scratch_available()<15600) scratch_reclaim();
    y=attempt(f,x,&stripped,false);
    if(y) return y;
    if(contains_kind(f,SQRT) || contains_kind(f,POW)) {
        cas_rewind(start.mem,start.pool);
        bool roots=false;
        y=attempt(f,x,&roots,true);
        if(y) return y;
    }
    if(!contains_kind(f,DIV)) {
        /* A common factor can be the phase derivative itself. Keep
           such exponentials in the field instead of factoring them out. */
        if(!stripped || !contains_kind(f,EXP) ||
           (!(contains_kind(f,SIN) && contains_kind(f,COS)) &&
            !(contains_kind(f,SINH) && contains_kind(f,COSH)))) return 0;
        cas_rewind(start.mem,start.pool);
        return attempt(f,x,NULL,true);
    }
    /* Factoring out a hyperexponential obscures a logarithm whose
       numerator already contains this factor. Retry in the full field. */
    cas_rewind(start.mem,start.pool);
    if(stripped) {
        y=attempt(f,x,NULL,false);
        if(y) return y;
        cas_rewind(start.mem,start.pool);
    }
    if(!contains_kind(f,POW) && !contains_kind(f,EXP)) return 0;
    if(scratch_available()<15600) scratch_reclaim();
    return dependent(f,x);
}
/* Before clearing unrelated denominators, try linearity on short sums
   of explicit fractions. Each term must be certified independently.
   Cancellations between terms still get the full joint search. */
static E separate(E f,E x) {
    E terms[BASES];
    int n=0,minus=0;
    while(op(f)==ADD || op(f)==SUB) {
        if(n>=BASES-1 || op(right(f))!=DIV) return 0;
        if(op(f)==SUB) minus|=1<<n;
        terms[n++]=right(f);
        f=left(f);
    }
    if(op(f)!=DIV) return 0;
    terms[n++]=f;
    CasCheckpoint start=cas_checkpoint();
    E out=Z;
    while(n) {
        n--;
        E y=single(terms[n],x);
        if(!y) return 0;
        scratch_release(start.mem);
        bool subtract_term=(minus&(1<<n))!=0;
        /* A primitive such as -1/Q may carry its sign inside DIV. */
        if(op(y)==DIV && cas_exact_num(left(y))<0){
            y=divide(neg(left(y)),right(y));
            out=subtract_term?add(y,out):sub(out,y);
        } else out=subtract_term?sub(out,y):add(out,y);
        out=retain_expr(start.pool,out);
        if(!exact(out)) return 0;
    }
    return out;
}
/* Keep a visible lower pole separate from a higher one.
   (A + B Q^j) / Q^n has the same denominator exclusion when
   0 < j < n. Only accept if each fraction is certified. */
static E split_poles(E f,E x) {
    E a=left(f),d=right(f);
    int k=op(a);
    if(k!=ADD && k!=SUB) return 0;
    /* Recover A/Q +/- B/V from (A V +/- B Q)/(Q V). Both
       denominator factors stay present in the separate equations.
       An unsolved summand still gets the joint search below. */
    if(op(d)==MUL && op(left(a))==MUL && op(right(a))==MUL) {
        E l=left(a),r=right(a);
        for(int i=0;i<2;i++) {
            E q=i?left(d):right(d),v=i?right(d):left(d);
            if(!depends(q,x) || !depends(v,x)) continue;
            E u=left(l)==v?right(l):right(l)==v?left(l):0;
            E w=left(r)==q?right(r):right(r)==q?left(r):0;
            if(u && w) return separate(node(k,node(DIV,u,q),node(DIV,w,v)),x);
        }
    }
    if(op(d)!=POW || cas_exact_den(right(d))!=1) return 0;
    E q=left(d);
    int n=num(right(d));
    if(n<2 || n>DEG || !depends(q,x)) return 0;
    for(int i=0;i<2;i++) {
        E u=i?left(a):right(a),v=i?right(a):left(a);
        if(op(u)!=MUL) continue;
        for(int j=0;j<2;j++) {
            E r=j?left(u):right(u),b=j?right(u):left(u);
            int m=r==q?1:op(r)==POW && left(r)==q && cas_exact_den(right(r))==1?num(right(r)):0;
            if(m<1 || m>=n) continue;
            E t=node(DIV,b,n==m+1?q:node(POW,q,integer(n-m))),w=node(DIV,v,d);
            return separate(node(k,i?t:w,i?w:t),x);
        }
    }
    return 0;
}
E risch_tower711(E f,E x) {
    /* Earlier failed methods may have left empty node pages. */
    if(scratch_available()<15600) scratch_reclaim();
    if(op(f)==ADD || op(f)==SUB || op(f)==DIV) {
        CasCheckpoint start=cas_checkpoint();
        E y=op(f)==DIV?split_poles(f,x):separate(f,x);
        if(y) return y;
        cas_rewind(start.mem,start.pool);
    }
    CasCheckpoint start=cas_checkpoint();
    E y=single(f,x);
    if(y) return y;
    cas_rewind(start.mem,start.pool);
    extern E risch_conjugate730(E,E);
    return risch_conjugate730(f,x);
}

/* Retry an implicit trace over a real quadratic pair in the original
   tower. No new root of the expanded denominator needs to be isolated. */
E risch_conjugate730(E f,E x) {
    if(op(f)!=DIV || op(x)!=VAR || scratch_available()<8500) return 0;
    E q=right(f);
    if(op(q)==POW && cas_exact_den(right(q))==1) q=left(q);
    if(op(q)!=ADD && op(q)!=SUB) return 0;
    E a,b;
    if((!square_term(left(q),&a) || !square_term(right(q),&b)) &&
       (!contains_kind(q,POW) || !contains_kind(q,VAR))) return 0;
    return attempt(f,x,NULL,QUADRATIC_FIELD);
}
