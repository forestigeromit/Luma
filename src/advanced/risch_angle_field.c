/* Primitive coefficients for trigonometric and hyperbolic extensions.
   First adjoin independent real logarithms and arctangents of rational
   functions. Their rates are proper fractions with only simple poles.
   A rational derivative has no residues. Thus full rank of these rates
   over constants suffices for algebraic independence of the primitives,
   also after any finite algebraic base change (normalized trace).

   At subsequent levels group generators by the highest primitive L
   in their argument R. Take partial derivatives with respect to L.
   Both dR/R and dR/(1+R^2) have only simple poles. Every irreducible
   polynomial in L is normal: an invariant monic polynomial would
   give a primitive of DL in the preceding field via the next-to-top
   coefficient. A nonzero partial residue therefore gives a simple
   pole for the total derivative as well. No rational derivative can
   have that pole. Test full constant rank within each group. Descend
   from the highest group; primitives of lower-field elements in a
   primitive extension are affine in the generator with constant
   slope. Dependent rates give no certificate. */
#include "angle_field.h"

enum { HEIGHT=4 };
typedef struct {
    AngleField base;
    Field gen[HEIGHT];
    E domain[5];
    int parent[HEIGHT];
    int n,count;
} Build;
static E one(void) { return integer(1); }
static E inner(E f) {
    E a=left(f);
    return op(f)==LOG && op(a)==ABS?left(a):a;
}
static bool primitive(E f) { return op(f)==LOG || op(f)==ATAN; }

/* Sufficient rational inequalities for an open real chart. For the
   third and fourth logarithm use e < 87/32 and exp(e) < 16. Never
   infer an empty domain when the stronger test fails. */
static bool nonnegative(E u) {
    tick();
    if(op(u)==NUM) return num(u)>=0;
    if(op(u)==POW) return cas_exact_den(right(u))==1 && !(num(right(u))%2);
    if(op(u)==ADD || op(u)==MUL || op(u)==DIV)
        return nonnegative(left(u)) && nonnegative(right(u));
    return false;
}
static bool positive(Build *b,E u) {
    tick();
    int level=0;
    while(primitive(u)) {
        if(op(u)==ATAN) {
            if(level) return false;
        } else {
            if(op(left(u))==ABS || ++level>3) return false;
        }
        u=left(u);
    }
    E bound=level==3?integer(16):level==2?rat(87,32):level==1?one():integer(0);
    /* Retain the sign of a whole rational function. Splitting a
       quotient would miss the chart where both terms are negative. */
    bool nested=false;
    for(int i=0;i<b->n;i++) if(depends(u,b->gen[i].t)) nested=true;
    if(nested) {
        if(level) return false;
        if(nonnegative(u)) return true;
        if(op(u)==ADD && nonnegative(left(u))) u=right(u);
        else if(op(u)==ADD && nonnegative(right(u))) u=left(u);
        if(primitive(u)) return positive(b,u);
        if((op(u)==MUL || op(u)==DIV))
            return positive(b,left(u)) && positive(b,right(u));
    }
    E g=sub(u,bound);
    for(int i=0;i<b->count;i++) if(b->domain[i]==g) return true;
    if(b->count==5) return false;
    b->domain[b->count++]=g;
    return true;
}
static __attribute__((noinline)) bool generator(Build *b,E f) {
    E u=inner(f),x=b->base.c.x;
    for(int i=0;i<b->n;i++) {
        E v=b->gen[i].t;
        if(v==f) return true;
        if(op(v)==op(f) && inner(v)==u) return false;
    }
    if(b->n==HEIGHT) return false;
    int j=b->n-1;
    while(j>=0 && !depends(u,b->gen[j].t)) j--;
    b->parent[b->n]=j;
    if(op(f)==LOG && op(left(f))!=ABS && !positive(b,u)) return false;
    Field *p=b->gen+b->n++;
    p->x=x;
    p->t=f;
    p->lower=b->base.k.lower;
    b->base.k.lower=p;
    return true;
}
static bool discover(Build *b,E f) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,z=view_f.y;
    if(primitive(f)) {
        E u=inner(f);
        return discover(b,u) && generator(b,f);
    }
    /* All lower exponential exponents stay algebraic. Allow primitive
       functions as coefficients, never as an untested exponent. */
    if(k==EXP) return rad_discover(&b->base.c,a);
    if(k==SQRT || (k==POW && cas_exact_den(z)>1))
        return rad_discover(&b->base.c,f);
    if(k>=ADD && k<=NEG) return discover(b,a) && (!z || discover(b,z));
    if((k>=SIN && k<=TAN) || (k>=SINH && k<=TANH)) return discover(b,a);
    return f==b->base.c.x || k==NUM || k==PI;
}

static E at(const QPoly *p,E x) {
    E y=p->c[p->d];
    for(int i=p->d-1;i>=0;i--) y=add(mul(y,x),p->c[i]);
    return y;
}
/* An invertible rational minor proves full rank. Poles, coefficient
   growth or a missing pivot can only cause a conservative failure. */
/* Specialize all variables strictly below the selected parent,
   keeping that parent as the sole indeterminate. The raw tree keeps
   zero denominators visible until qf_read has checked the slice. */
static E slice(const Build *b,E f,int parent) {
    tick();
    if(op(f)==NUM) return f;
    if(f==b->base.c.x) return parent<0?f:integer(2);
    if(primitive(f)) {
        for(int i=0;i<=parent;i++) if(f==b->gen[i].t)
            return i==parent?b->base.c.x:integer(i+3);
        return 0;
    }
    if(op(f)<ADD || op(f)>NEG ||
       (op(f)==POW && (cas_exact_den(right(f))!=1))) return 0;
    E a=slice(b,left(f),parent),v=right(f);
    if(v) v=slice(b,v,parent);
    return a && (v || !right(f))?node(op(f),a,v):0;
}
static bool independent(Build *b,QFrac *r,int parent) {
    int n=0;
    for(int i=0;i<b->n;i++) if(b->parent[i]==parent) {
        E f=b->gen[i].t,x=b->base.c.x;
        E u=slice(b,inner(f),parent);
        if(!u || !qf_read(u,x,r+n) || (!r[n].p.d && !r[n].q.d)) return false;
        u=qf_expr(r+n,x);
        E h=divide(diff(u,x),op(f)==LOG?u:add(one(),power(u,integer(2))));
        if(!qf_read(h,x,r+n) || qp_zero(&r[n].p)) return false;
        n++;
    }
    return angle_full_rank(r,n);
}
bool angle_full_rank(const QFrac *r,int n) {
    if(n>HEIGHT) return false;
    if(n<=1) return true;
    E row[HEIGHT],m[HEIGHT][HEIGHT]={{0}};
    int rank=0;
    for(int t=0;t<13;t++) {
        E x=integer(t%2?(t+1)/2:-t/2);
        int i=0;
        for(;i<n;i++) {
            E q=at(&r[i].q,x);
            if(op(q)!=NUM || isint(q,0)) break;
            E p=at(&r[i].p,x);
            if(op(p)!=NUM || op(row[i]=divide(p,q))!=NUM) break;
        }
        if(i!=n) continue;
        for(i=0;i<n;i++) if(!isint(row[i],0)) {
            if(!m[i][i]) {
                memcpy(m[i],row,n*sizeof(E));
                if(++rank==n) return true;
                break;
            }
            E v=divide(row[i],m[i][i]);
            if(op(v)!=NUM) return false;
            for(int j=i+1;j<n;j++)
                if(op(row[j]=cas_sub_mul(row[j],v,m[i][j]))!=NUM) return false;
        }
    }
    return false;
}
AngleField *angle_field(E f,E x,E lo,E hi) {
    Build *b=scratch_try(sizeof *b);
    if(!b) return NULL;
    Tower *c=&b->base.c;
    b->base.k.x=c->x=x; c->n=1;
    if(!discover(b,f) || !b->n) return NULL;
    if(c->depth) {
        if(!rad_build(c) || !rad_integral(c)) return NULL;
        b->gen[0].algebraic=true; b->gen[0].radical=c;
    }
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    QFrac *r=scratch_try(b->n*sizeof *r);
    bool ok=r && rad_open(c,b->domain,b->count,lo,hi);
    for(int j=-1;ok && j<b->n-1;j++) ok=independent(b,r,j);
    cas_rewind(mem,saved);
    if(!ok) return NULL;
    for(int i=0;i<b->n;i++) {
        Field *p=b->gen+i;
        E a=field_value(p,inner(p->t));
        if(p->bad || isint(a,0)) return NULL;
        E den=op(p->t)==LOG?a:add(one(),power(a,integer(2)));
        p->h=field_calc(p,DIV,field_diff(p,a),den);
        if(p->bad || isint(p->h,0)) return NULL;
    }
    return &b->base;
}

/* A specialization is a linear functional for rank tests and for
   finding a candidate constant, never a test for equality. Keep raw
   division nodes: the exact evaluator rejects a vanishing divisor. */
E angle_specialize(const Field *k,E a,E t) {
    tick();
    int i=1;
    for(const Field *p=k->lower;p;p=p->algebraic?NULL:p->lower,i++)
        if(a==p->t) return add(integer(i+3),cas_scale(i,t));
    if(op(a)<ADD) return a;
    E u=angle_specialize(k,left(a),t),v=right(a);
    if(v) v=angle_specialize(k,v,t);
    return node(op(a),u,v);
}
