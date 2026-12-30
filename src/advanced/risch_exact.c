/* Exact differentials in a mixed elementary field. For a visible
   generator B, the product rule supplies a putative partner A from a
   term T = A DB. Divide Laurent monomials only by factors already
   present with the same polarity. No guessed singularities, numerical
   comparisons, or use of the source text. In every case require a
   complete second differentiation in the original variable. */
#include "integrate.h"

enum { FACTORS=18, TERMS=10, TRIALS=28 };
typedef struct { E atom,key; int16_t exponent; } Factor;
typedef struct { E coeff; int16_t n; Factor f[FACTORS]; } Product;
typedef struct {
    Product term[TERMS],d,r;
    E x,candidate[TRIALS];
    int n,count,used;
} Search;

/* Bit 0: small, exact, one real variable. Bit 1: at least one
   transcendental generator. Algebraic and parameter branches are left
   to their separate methods. */
static int safe(E e,E x,int depth,int *work)
{
    if(!depth || --*work<0) return false;
    int k=op(e);
    if(k<ADD) return k==NUM || e==x || k==PI || k==EULER || k==WIDE;
    if(k>ABS || (k>=EQ && k<=NE)) return false;
    if(k==POW && op(right(e))!=NUM) return false;
    int a=safe(left(e),x,depth-1,work);
    if(!a) return 0;
    int b=right(e)?safe(right(e),x,depth-1,work):1;
    return b?(a | b | ((k>=SIN && k<=LOG)?2:0)):0;
}

/* D(B) can contain sums whose terms were re-associated by typing,
   factoring or printing. Use collision-free keys for the two abelian
   operations. A signed list distinguishes subtraction or division.
   These comparison keys never enter a candidate expression. */
typedef struct { E a[16]; int n; } Group;
static bool collect(Group *g,int k,E e,bool inverse)
{
    int h=op(e);
    if(h==k || h==k+1) return collect(g,k,left(e),inverse) &&
        collect(g,k,right(e),inverse!=(h!=k));
    if(k==MUL && isint(e,1)) return true;
    /* x*x^u can be printed or read back as x^(u+1). Split only
       a variable base with an exact unit increment. */
    if(k==MUL && h==POW && op(left(e))==VAR && op(right(e))==ADD &&
       isint(right(right(e)),1)) {
        E v=node(POW,left(e),left(right(e)));
        return collect(g,k,left(e),inverse) && collect(g,k,v,inverse);
    }
    if(g->n==16) return false;
    g->a[g->n++]=inverse?node(LIST,e,0):e;
    return true;
}
static E key(E e,int depth)
{
    int k=op(e);
    if(!depth || k<ADD || k>DIV) return e;
    k=k<=SUB?ADD:MUL;
    Group g={0};
    if(!collect(&g,k,e,false) || !g.n) return e;
    for(int i=0;i<g.n;i++) {
        E a=g.a[i];
        a=op(a)==LIST?node(LIST,key(left(a),depth-1),0):key(a,depth-1);
        int j=i;
        while(j && g.a[j-1]>a) { g.a[j]=g.a[j-1]; --j; }
        g.a[j]=a;
    }
    if(g.n==1 && op(g.a[0])!=LIST) return g.a[0];
    while(g.n>1) {
        int j=0;
        for(int i=0;i<g.n;i+=2)
            g.a[j++]=i+1<g.n?node(PAIR,g.a[i],g.a[i+1]):g.a[i];
        g.n=j;
    }
    return node(k,g.a[0],0);
}

static int find(const Product *p,E atom)
{
    for(int i=0;i<p->n;i++) if(p->f[i].key==atom) return i;
    return -1;
}
static bool factors(Product *p,E e,int sign)
{
    CasView view_e=cas_view(e);
    int k=view_e.kind;
    E a=view_e.x,b=view_e.y;
    if(k==NEG) {
        p->coeff=neg(p->coeff);
        return op(p->coeff)==NUM && factors(p,a,sign);
    }
    if(k==MUL || k==DIV)
        return factors(p,a,sign) && factors(p,b,k==MUL?sign:-sign);
    if(k==NUM) {
        if(isint(e,0)) return false;
        p->coeff=binary(sign==1?MUL:DIV,p->coeff,e);
        return op(p->coeff)==NUM;
    }
    if(k==POW && cas_exact_den(b)>1 && num(b)<0 && num(b)>=-256) {
        e=power(a,neg(b));
        sign=-sign;
    } else if(k==POW && cas_exact_den(b)==1 && num(b)>=-256 && num(b)<=256) {
        sign*=num(b);
        e=a;
    }
    E id=op(e)==ADD || op(e)==SUB?key(e,5):e;
    int i=find(p,id);
    if(i<0) {
        if(p->n>=FACTORS) return false;
        p->f[p->n++]=(Factor){e,id,sign};
    } else {
        int n=p->f[i].exponent+sign;
        if(!n) p->f[i]=p->f[--p->n];
        else if(n>512 || n< -512) return false;
        else p->f[i].exponent=n;
    }
    return true;
}
static bool equal(const Product *p,const Product *q)
{
    if(p->coeff!=q->coeff || p->n!=q->n) return false;
    for(int i=0;i<p->n;i++) {
        int j=find(q,p->f[i].key);
        if(j<0 || p->f[i].exponent!=q->f[j].exponent) return false;
    }
    return true;
}

/* Treat additions inside products as indivisible atoms. An outer
   quotient may instead present both product-rule terms over a common
   denominator. Match signed terms with multiplicity. */
static bool terms(Search *s,E e,int sign,const Product *base,bool verify)
{
    int k=op(e);
    if(k==NEG) return terms(s,left(e),-sign,base,verify);
    if(k==ADD || k==SUB) return terms(s,left(e),sign,base,verify) &&
        terms(s,right(e),k==ADD?sign:-sign,base,verify);
    Product *p=&s->r;
    if(base) {
        *p=*base;
        if(sign<0) p->coeff=neg(p->coeff);
    } else { p->n=0; p->coeff=integer(sign); }
    if(!factors(p,e,1)) return false;
    if(!verify) {
        if(s->n==TERMS) return false;
        s->term[s->n++]=*p;
        return true;
    }
    for(int i=0;i<s->n;i++) if(!(s->used&(1<<i)) && equal(p,s->term+i)) {
        s->used|=1<<i;
        return true;
    }
    return false;
}
static E partner(Search *s,const Product *p)
{
    Product *d=&s->d,*r=&s->r;
    *r=*p;
    for(int i=0;i<d->n;i++) {
        int j=find(r,d->f[i].key);
        if(j<0) return 0;
        int n=d->f[i].exponent,m=r->f[j].exponent;
        if(n>0?m<n:m>n) return 0;
        r->f[j].exponent-=n;
    }
    E a=divide(p->coeff,d->coeff),b=integer(1);
    if(op(a)!=NUM) return 0;
    for(int i=0;i<r->n;i++) {
        int n=r->f[i].exponent;
        E v=r->f[i].atom;
        if(n>0) a=mul(a,cas_pow_int(v,n));
        if(n<0) b=mul(b,cas_pow_int(v,-n));
    }
    return divide(a,b);
}

static void offer(Search *s,E b)
{
    if(s->count>=TRIALS || !depends(b,s->x)) return;
    for(int i=0;i<s->count;i++) if(s->candidate[i]==b) return;
    s->candidate[s->count++]=b;
}
static void generators(Search *s,Factor f)
{
    E a=f.atom,u=left(a),v=right(a);
    int k=op(a),n=f.exponent;
    if(!depends(a,s->x)) return;
    if(n<0) {
        if(k==ADD && isint(v,1)) { E t=u; u=v; v=t; }
        if(k==ADD && isint(u,1) && op(v)==POW && isint(right(v),2))
            offer(s,unary(ATAN,left(v)));
        if(k==SQRT && op(u)==SUB && isint(left(u),1) &&
           op(right(u))==POW && isint(right(right(u)),2))
            offer(s,unary(ASIN,left(right(u))));
        if(n==-2 && (k==COS || k==COSH)) offer(s,unary(k==COS?TAN:TANH,u));
        if(n==-1) offer(s,cas_log_abs(a));
        if(n< -1) {
            offer(s,divide(integer(1),cas_pow_int(a,-n-1)));
            if(!(n%2)) offer(s,divide(integer(1),power(a,integer(-n/2))));
        }
    }
    if(n>0 && k>=SIN && k<=ABS) offer(s,a);
    if(n>0 && k==POW && cas_exact_den(v)>1) offer(s,a);
    if(k==SIN || k==COS || k==SINH || k==COSH)
        offer(s,unary(k==SIN?COS:k==COS?SIN:k==SINH?COSH:SINH,u));
    if(n>0 && n<64 && k>=SIN && k<=LOG) offer(s,cas_pow_int(a,n+1));
}
static E search(Search *s,E f)
{
    s->count=0;
    for(int i=0;i<s->n;i++) for(int j=0;j<s->term[i].n;j++)
        generators(s,s->term[i].f[j]);
    for(int i=0;i<s->count;i++) {
        int save=mark();
        E b=s->candidate[i],db=diff(b,s->x);
        s->d.n=0; s->d.coeff=integer(1);
        if(factors(&s->d,db,1)) for(int j=0;j<s->n;j++) {
            tick();
            int frame=mark();
            E a=partner(s,s->term+j);
            if(a) {
                int kind=op(op(a)==POW?left(a):a);
                E y=op(b)==DIV && isint(left(b),1)?divide(a,right(b)):
                    kind==LOG || kind==ATAN?mul(b,a):mul(a,b);
                int work=512;
                if(safe(y,s->x,26,&work)) {
                    E dy=diff(y,s->x);
                    if(dy==f) return y;
                    work=768; s->used=0;
                    if(safe(dy,s->x,32,&work) && terms(s,dy,1,0,true) &&
                        s->used==(1<<s->n)-1) return y;
                }
            }
            rewind_pool(frame);
        }
        rewind_pool(save);
    }
    return 0;
}

/* Detect exact pullbacks before expanding a large algebraic extension.
   Work in the free product of the visible atoms. The signed exponent
   vector of dy has to agree in full, up to a rational scalar. Logarithms
   only use factors already required to be nonzero in the input. */
static E proportional_term(Search *s,const Product *p,E y)
{
    Product *d=&s->d;
    d->coeff=integer(1); d->n=0;
    if(!factors(d,diff(y,s->x),1) || d->n!=p->n) return 0;
    E c=divide(p->coeff,d->coeff);
    if(op(c)!=NUM) return 0;
    d->coeff=p->coeff;
    return equal(p,d)?mul(c,y):0;
}
static E proportional(Search *s,E y) { return proportional_term(s,s->term,y); }
/* A manually written derivative may place the rational powers in
   the denominator of an individual summand. Compare signed products
   of the expanded numerator, not the parse tree of the entire sum. */
static E quotient_pullback(Search *s,E f)
{
    if(op(f)!=DIV || (op(left(f))!=ADD && op(left(f))!=SUB)) return 0;
    E g=right(f);
    int m=1;
    if(op(g)==POW && cas_exact_den(right(g))==1 &&
       num(right(g))>=2 && num(right(g))<=256) {
        m=num(right(g));
        g=left(g);
    }
    if((op(g)!=ADD && op(g)!=SUB) || !terms(s,left(f),1,NULL,false)) return 0;
    E d=diff(g,s->x);
    for(int sign=1;sign>=-1;sign-=2) {
        s->used=0;
        if(terms(s,d,sign,NULL,true) && s->used==(1<<s->n)-1)
            return m==1?mul(integer(sign),cas_log_abs(g)):
                divide(rat(sign,1-m),cas_pow_int(g,m-1));
    }
    return 0;
}
/* A derivative (B DA-A DB)/B^2 can have a simplified denominator
   (sqrt(P)^2=P). Try the visible factors of the two terms before
   expanding any of the lower fields. Require exact re-differentiation. */
static E ratio_derivative(Search *s,E f,E x)
{
    E n=left(f);
    if(op(f)!=DIV || op(n)!=SUB) return 0;
    E p=left(n),q=right(n);
    if(op(q)!=MUL) return 0;
    for(int i=0;i<(op(p)==MUL?2:1);i++) {
        E b=op(p)!=MUL?p:i?left(p):right(p);
        if(!depends(b,x) || power(b,integer(2))!=right(f)) continue;
        E deriv=diff(b,x);
        for(int j=0;j<2;j++) {
            E a=j?right(q):left(q),db=j?left(q):right(q);
            if(deriv!=db) continue;
            E y=divide(a,b);
            if(diff(y,x)==f) return y;
        }
        /* Rational constants can be pulled out of DB by the
           simplifier. Divide the second product by DB exactly. */
        s->term->coeff=s->d.coeff=integer(1);
        s->term->n=s->d.n=0;
        if(factors(s->term,q,1) && factors(&s->d,deriv,1)) {
            E a=partner(s,s->term);
            if(a) {
                E y=divide(a,b);
                if(diff(y,x)==f) return y;
            }
        }
    }
    return 0;
}
/* A logarithmic derivative may sit next to an exact product.
   Remove only terms verified individually, then check the signed
   multiset of ALL remaining terms against one product derivative. */
static E product_and_logs(Search *s,E f)
{
    if(!terms(s,f,1,NULL,false) || s->n<2) return 0;
    if(s->n==2) return search(s,f);
    E sum=integer(0);
    for(int j=s->n-1;j>=0;j--) {
        Product *p=s->term+j;
        E y=0;
        for(int i=0;i<p->n && !y;i++) {
            E a=p->f[i].atom;
            if(p->f[i].exponent!=-1 || (op(a)!=ADD && op(a)!=SUB)) continue;
            int t=mark();
            y=proportional_term(s,p,cas_log_abs(a));
            if(!y) rewind_pool(t);
        }
        if(y) {
            sum=add(sum,y);
            *p=s->term[--s->n];
        }
    }
    if(!s->n) return sum;
    if(isint(sum,0)) return search(s,f);
    E y=search(s,0);
    return y?add(sum,y):0;
}
E risch_factored_pullback(E f,E x)
{
    bool sum=op(f)==ADD || op(f)==SUB;
    if(!sum && op(f)!=DIV && op(f)!=MUL && op(f)!=NEG) return 0;
    int work=1536;
    if(safe(f,x,48,&work)!=1) return 0;
    CasCheckpoint check_save=cas_checkpoint();
    int save=check_save.pool,mem=check_save.mem;
    Search *s=scratch_try(sizeof *s);
    if(!s) return 0;
    s->x=x;
    Product *p=s->term;
    E y=sum?product_and_logs(s,f):ratio_derivative(s,f,x);
    if(!sum && !y) y=quotient_pullback(s,f);
    p->coeff=integer(1);
    p->n=0;
    if(!sum && !y && factors(p,f,1)) for(int i=0;i<p->n && !y;i++) {
        E a=p->f[i].atom;
        int k=op(a),n=p->f[i].exponent;
        if(!depends(a,x)) continue;
        int t=mark();
        if((k==ADD || k==SUB) && n>0 && n<64)
            y=proportional(s,cas_pow_int(a,n+1));
        if(n< -1 && n>=-256 && (k==ADD || k==SUB))
            y=proportional(s,divide(integer(1),cas_pow_int(a,-n-1)));
        /* For D(1/Y) the square Y^2 can simplify to a lower
           generator. Recover Y from the other fractional powers
           and compare all differentiated factors before accepting. */
        if(n<0 && (k==SQRT || (k==POW && cas_exact_den(right(a))>1))) {
            int m=k==SQRT?2:den(right(a));
            E root=power(left(a),rat(1,m));
            y=proportional(s,divide(integer(1),root));
        }
        if(n==-1) {
            E u=left(a),v=right(a);
            if(isint(v,1)) v=u,u=integer(1);
            if(k==ADD && isint(u,1) && op(v)==POW && isint(right(v),2))
                y=proportional(s,unary(ATAN,left(v)));
            for(int j=0;j<p->n && !y;j++) if(i!=j && p->f[j].exponent==-1) {
                E b=p->f[j].atom;
                if(depends(b,x))
                    y=proportional(s,cas_log_abs(divide(a,b)));
            }
        }
        if(!y) rewind_pool(t);
    }
    scratch_release(mem);
    return retain_expr(save,y);
}
E risch_exact(E f,E x)
{
    int work=512;
    if(safe(f,x,26,&work)!=3) return 0;
    CasCheckpoint check_save=cas_checkpoint();
    int save=check_save.pool,mem=check_save.mem;
    Search *s=scratch_try(sizeof *s);
    if(!s) return 0;
    s->x=x;
    E y=0;
    if(terms(s,f,1,NULL,false)) {
        int first=mark();
        y=search(s,f);
        if(!y && s->n==1) {
            /* Distribute one common factor at most. E.g. exp(h)(p'+p h')
               or the numerator of a quotient-rule differential. */
            rewind_pool(first);
            s->d=s->term[0];
            for(int i=0;i<s->d.n;i++) {
                Factor v=s->d.f[i];
                if(v.exponent!=1 || (op(v.atom)!=ADD && op(v.atom)!=SUB)) continue;
                s->d.f[i]=s->d.f[--s->d.n]; s->n=0;
                if(terms(s,v.atom,1,&s->d,false)) y=search(s,f);
                break;
            }
        }
    }
    scratch_release(mem);
    if(!y) rewind_pool(save);
    return y;
}

/* Reconstruct the two factors of a product or quotient rule from
   opposite summands. Parentheses may be different after re-entry.
   Accept only if the complete derivative agrees, including signs
   and all constant factors. A failed trial has no negative meaning. */
static bool agrees(E f,E y,E x) {
    E d=diff(y,x);
    return d==f || (!contains_kind(d,REAL) && key(d,5)==key(f,5));
}
static E recorded(E f,E x,int depth) {
    tick();
    if(op(f)==DIV) {
        E u=left(f),v=right(f);
        if(op(v)==POW && isint(right(v),2) && depends(v,x)) {
            E a=divide(integer(1),left(v));
            E d=diff(a,x);
            if(d==f) return a;
            if(neg(d)==f) return neg(a);
        }
        if(op(u)==MUL && depends(v,x) && depends(right(u),x)) {
            E a=cas_log_abs(divide(v,right(u)));
            if(agrees(f,a,x)) return a;
        }
    }
    E g=op(f)==DIV?left(f):f;
    if(op(g)==MUL) {
        for(int j=0;j<2;j++) {
            E v=j?right(g):left(g);
            if((op(v)==POW || op(v)==EXP) && depends(v,x) && agrees(f,v,x)) return v;
            if(op(v)==DIV && isint(left(v),1) && op(right(v))==ADD) {
                E a=right(v),b=right(a);
                if(isint(left(a),1) && op(b)==POW && isint(right(b),2)) {
                    E y=unary(ATAN,left(b));
                    if(agrees(f,y,x)) return y;
                }
            }
        }
    }
    if(op(g)!=ADD && op(g)!=SUB) return 0;
    E l=left(g),r=right(g);
    for(int i=0;i<2;i++) {
        E p=i?r:l,q=i?l:r;
        if(g==f && op(q)==MUL && depends(p,x)) {
            E y=mul(x,p);
            if(agrees(f,y,x)) return y;
        }
        if(op(p)!=MUL || op(q)!=MUL) continue;
        if(op(left(q))==NUM && op(right(q))==MUL) q=right(q);
        E b=right(p);
        if(op(left(p))==NUM && op(b)==MUL) b=right(b);
        if(!depends(b,x) || (op(f)==DIV && right(f)!=cas_pow_int(b,2))) continue;
        /* A factor may have acquired a rational coefficient from
           differentiation, or be a product flattened by printing. */
        for(int j=0;j<5 && op(q)==MUL;j++) {
            q=left(q);
            if(!depends(q,x)) break;
            int save=mark();
            E y=op(f)==DIV?divide(q,b):mul(q,b);
            if(agrees(f,y,x)) return y;
            rewind_pool(save);
        }
    }
    if(depth && g==f && (op(l)==ADD || op(l)==SUB)) {
        E a=recorded(l,x,depth-1),b=a?recorded(r,x,depth-1):0;
        if(b) return binary(op(f),a,b);
        /* Re-entered A+B+C-D is left-associated. Recover A+B and
           C-D without expanding any of their factors. */
        if(op(l)==ADD && (op(left(l))==ADD || op(left(l))==SUB)) {
            a=recorded(left(l),x,depth-1);
            b=a?recorded(node(op(g),right(l),r),x,depth-1):0;
            if(b) return add(a,b);
        }
    }
    return 0;
}
E risch_recorded617(E f,E x) {
    int fuel=384;
    extern bool risch_candidate617(E,int,int *);
    if(!risch_candidate617(f,23,&fuel)) return 0;
    return recorded(f,x,2);
}
