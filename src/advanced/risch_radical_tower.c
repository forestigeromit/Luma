/* A finite tower of monic radical equations. All coordinates are exact
   polynomials in x. Index i is the mixed-radix exponent vector for the
   product of radicals; the last digit belongs to the outer extension.
   No factorization of the full primitive-element polynomial is needed. */
#include "radfield.h"
#include "tower_mod.h"

enum { DEGREE=144, COLUMNS=34 };
static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static int max2(int a,int b) { return a>b?a:b; }
static int gcd(int a,int b) { return b?gcd(b,a%b):a; }

static bool discover(Tower *c,E f) {
    tick();
    if(f==c->x || op(f)==NUM) return true;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==SQRT || (k==POW && cas_exact_den(b)>1)) {
        int m=k==SQRT?2:den(b);
        if(m>DEGREE || !discover(c,a)) return false;
        for(int i=0;i<c->depth;i++) if(c->layer[i].radicand==a) {
            int d=c->layer[i].m;
            c->layer[i].m=m*(d/gcd(d,m));
            return c->layer[i].m<=DEGREE;
        }
        if(c->depth>=LAYERS) return false;
        c->layer[c->depth++]=(Layer){.radicand=a,.m=m};
        return true;
    }
    if(k==POW) return op(b)==NUM && discover(c,a);
    return k>=ADD && k<=NEG && discover(c,a) && (!b || discover(c,b));
}
static void reset(QPoly *a,int n) {
    for(int i=0;i<n;i++) qp_set(a+i,z());
}
static QPoly *vector(int n) {
    QPoly *r=scratch_try(n*sizeof *r);
    if(r) reset(r,n);
    return r;
}
static bool empty(const QPoly *a,int n) {
    for(int i=0;i<n;i++) if(!qp_zero(a+i)) return false;
    return true;
}
static bool same_vector(const QPoly *a,const QPoly *b,int n) {
    for(int i=0;i<n;i++) if(a[i].d!=b[i].d ||
        memcmp(a[i].c,b[i].c,(a[i].d+1)*sizeof(E))) return false;
    return true;
}
/* Keep ranges off the recursive product stack. The accumulator is
   the only output of a completed layer, including any digit carries. */
static __attribute__((noinline)) void keep_small(int saved,QPoly *v,int n) {
    CasRange r[8];
    for(int i=0;i<n;i++) r[i]=(CasRange){v[i].c,v[i].d+1};
    cas_retain_ranges(saved,r,n);
}
/* Accumulate a product. A digit overflow at level h contributes the
   radicand G_h in the previous ring. Scratch only when that occurs. */
static bool plus_product(const Tower *c,int h,QPoly *v,const QPoly *a,const QPoly *b) {
    tick();
    if(!h) {
        if(qp_zero(a) || qp_zero(b)) return true;
        int saved=mark();
        for(int i=0;i<=a->d;i++) if(!qp_addmul(v,b,i,a->c[i])) return false;
        if(mark()>saved+5) cas_retain_many(saved,v->c,v->d+1);
        return true;
    }
    const Layer *l=c->layer+h-1;
    int s=l->step,m=l->m,anchor=mark();
    for(int i=0;i<m;i++) if(!empty(a+i*s,s))
        for(int j=0;j<m;j++) if(!empty(b+j*s,s)) {
            int k=i+j;
            if(k<m) {
                if(!plus_product(c,h-1,v+k*s,a+i*s,b+j*s)) return false;
            } else {
                int mem=scratch_mark();
                QPoly *w=vector(s);
                if(!w || !plus_product(c,h-1,w,a+i*s,b+j*s) ||
                   !plus_product(c,h-1,v+(k-m)*s,w,l->g)) return false;
                scratch_release(mem);
            }
            if(s*m<=8 && mark()>anchor+32) keep_small(anchor,v,s*m);
        }
    return true;
}
static int rank_at(const Tower *c,int h) {
    return h?c->layer[h-1].step*c->layer[h-1].m:1;
}
/* An expression in a lower field occupies a prefix of the basis. */
static int height_of(const Tower *c,int h,E f) {
    int k=op(f);
    if(!h || k<ADD) return 0;
    E a=left(f),b=right(f);
    if(k==SQRT || (k==POW && cas_exact_den(b)>1)) {
        for(int i=h-1;i>=0;i--) if(a==c->layer[i].radicand) return i+1;
        return h;
    }
    int l=height_of(c,h,a);
    return !b || l==h?l:max2(l,height_of(c,h,b));
}
/* Product into a, allowing squaring and a multiplier in a subfield. */
static bool product_using(const Tower *c,int h,QPoly *a,const QPoly *b,QPoly *work) {
    int mem=scratch_mark(),n=rank_at(c,h);
    if(!b->d && empty(b+1,n-1)) {
        E scale=b->c[0];
        for(int i=0;i<n;i++) if(!qp_scale(a+i,scale)) return false;
        return true;
    }
    int saved=mark();
    QPoly *v=work?work:vector(n);
    if(work) reset(v,n);
    if(!v || !plus_product(c,h,v,a,b)) return false;
    memcpy(a,v,n*sizeof *v);
    if(mark()>saved+48) {
        /* The copied result owns the live coefficients. Reuse the
           expired product buffer for the disjoint handle ranges. */
        CasRange *ranges=(void *)((unsigned char *)v+(-(uintptr_t)v)%_Alignof(CasRange));
        for(int i=0;i<n;i++) ranges[i]=(CasRange){a[i].c,a[i].d+1};
        cas_retain_ranges(saved,ranges,n);
    }
    scratch_release(mem);
    return true;
}
static bool product(const Tower *c,int h,QPoly *a,const QPoly *b) {
    return product_using(c,h,a,b,NULL);
}
static bool lower_product(const Tower *c,int n,QPoly *a,int h,const QPoly *b,QPoly *work) {
    int s=rank_at(c,h);
    for(int j=0;j<n;j+=s) if(!empty(a+j,s) && !product_using(c,h,a+j,b,work)) return false;
    return true;
}
/* Relative adjugates from the trace tr(a)=m*a_0. At each step the
   denominator descends a field. The optional numerator is multiplied
   by the same adjugate. In proof mode keep the full norm degree. */
static bool norm_down(const Tower *c,int h,QPoly *a,QPoly *b,bool *compressed) {
    for(int level=h;level;level--) {
        const Layer *l=c->layer+level-1;
        int s=l->step,m=l->m,n=m*s;
        if((a || compressed) && empty(b+s,n-s)) {
            if(compressed) *compressed=true;
            continue;
        }
        int mem=scratch_mark();
        QPoly *v=vector(n);
        if(!v) return false;
        memcpy(v,b,n*sizeof *v);
        for(int k=1;k<m;k++) {
            if(k>1 && !product(c,level,v,b)) return false;
            E d=rat(k-m,k);
            for(int j=0;j<s;j++) if(!qp_scale(v+j,d)) return false;
        }
        if(!product(c,level,b,v) || !empty(b+s,n-s)) return false;
        if(a) for(int i=0;i<rank_at(c,h);i+=n)
            if(!product(c,level,a+i,v)) return false;
        scratch_release(mem);
    }
    return !qp_zero(b);
}
static bool descend(const Tower *c,int h,QPoly *a,QPoly *b) {
    return norm_down(c,h,a,b,NULL);
}
/* Use polynomial numerator/denominator pairs until the last division,
   avoiding repeated inversion in high degree extensions. */
static bool read_using(const Tower *c,int h,E f,QPoly *a,QPoly *b,QPoly *work) {
    tick();
    int n=rank_at(c,h),k=op(f);
    E p=left(f),q=right(f);
    qp_set(b,one());
    if(f==c->x) { a->c[1]=one(); a->d=1; return true; }
    if(k==NUM) { qp_set(a,f); return true; }
    if(k==SQRT || (k==POW && cas_exact_den(q)>1)) {
        for(int i=0;i<h;i++) if(p==c->layer[i].radicand) {
            int m=c->layer[i].m,d=k==SQRT?1:num(q);
            if(d>ROOT_DEG || d< -ROOT_DEG) return false;
            if(d<0) { QPoly *r=a; a=b; b=r; d=-d; qp_set(a,z()); qp_set(b,one()); }
            int power=d*(m/(k==SQRT?2:den(q)));
            qp_set(a+(power%m)*c->layer[i].step,one());
            if(power>=m) {
                int mem=scratch_mark();
                QPoly *g=vector(n);
                if(!g) return false;
                memcpy(g,c->layer[i].g,c->layer[i].step*sizeof *g);
                for(int j=m;j<=power;j+=m) if(!product_using(c,h,a,g,work)) return false;
                scratch_release(mem);
            }
            return true;
        }
        return false;
    }
    if(k<ADD || k>NEG) return false;
    /* Parse the larger operand in place. Swapping output buffers
       preserves quotient order when reading the denominator first. */
    int lh=height_of(c,h,p),rh=k==POW?lh:q?height_of(c,h,q):0;
    if(k==POW) { h=lh; n=rank_at(c,h); }
    if((k==MUL || k==ADD || k==DIV) && rh>lh) {
        if(k==DIV) { QPoly *t=a; a=b; b=t; qp_set(a,z()); qp_set(b,one()); }
        E t=p; p=q; q=t;
        int th=lh; lh=rh; rh=th;
    }
    if(!read_using(c,lh,p,a,b,work)) return false;
    if(k==NEG) {
        for(int i=0;i<n;i++) if(!qp_scale(a+i,integer(-1))) return false;
        return true;
    }
    int mem=scratch_mark();
    int s=rank_at(c,rh);
    if((k==ADD || k==SUB) && op(q)==NUM) {
        E scale=k==ADD?q:neg(q);
        for(int i=0;i<n;i++) if(!qp_addmul(a+i,b+i,0,scale)) return false;
        return true;
    }
    bool unit=(k==ADD || k==SUB || k==POW) && !b->d && isint(b->c[0],1) && empty(b+1,n-1);
    bool compact=unit && k!=POW;
    if(unit && k==POW) {
        /* A unit denominator is a free copy of the base while the
           numerator is exponentiated. Restore the unit on the right
           for positive powers or on the left for reciprocals. */
        if(cas_exact_den(q)!=1 || !num(q) || num(q)>ROOT_DEG || num(q)< -ROOT_DEG)
            return false;
        int d=num(q);
        memcpy(b,a,n*sizeof *a);
        for(int i=1;i<(d<0?-d:d);i++) if(!product_using(c,h,a,b,work)) return false;
        if(d<0) memcpy(b,a,n*sizeof *a);
        QPoly *u=d<0?a:b;
        reset(u,n);
        qp_set(u,one());
        return true;
    }
    int len=!compact && (k==ADD || k==SUB)?n:s;
    /* A right operand in a lower field needs just s entries of
       product scratch. Its numerator and denominator can occupy
       the unused suffix, also during recursive reads below s. */
    /* For A +/- U/V the initially unit denominator is free for
       reading V. Its final value is V, and only A must be scaled. */
    int size=compact?len:len+s;
    QPoly *u;
    if(work && size+s<=n) {
        u=work+s;
        reset(u,size);
    } else {
        u=vector(size);
        if(!u) return false;
    }
    QPoly *v=compact?b:u+len;
    if(k==POW) {
        if(cas_exact_den(q)!=1 || num(q)>ROOT_DEG || num(q)<-ROOT_DEG) return false;
        int d=num(q);
        if(d<0) {
            memcpy(u,a,n*sizeof *a); memcpy(a,b,n*sizeof *b); memcpy(b,u,n*sizeof *a);
            d=-d;
        }
        if(!d) return false;
        memcpy(u,a,n*sizeof *a); memcpy(v,b,n*sizeof *b);
        for(int i=1;i<d;i++) if(!product_using(c,h,a,u,work) || !product_using(c,h,b,v,work)) return false;
    } else {
        if(!read_using(c,rh,q,u,v,work)) return false;
        if(k==MUL || k==DIV) {
            if(!lower_product(c,n,a,rh,k==DIV?v:u,work) || !lower_product(c,n,b,rh,k==DIV?u:v,work)) return false;
        } else {
            if(compact) {
                if(!lower_product(c,n,a,rh,v,work)) return false;
            } else if((!same_vector(b,v,s) || !empty(b+s,n-s)) &&
               (!lower_product(c,n,a,rh,v,work) || !lower_product(c,n,u,lh,b,work) ||
                !lower_product(c,n,b,rh,v,work))) return false;
            E sign=integer(k==SUB?-1:1);
            for(int i=0;i<len;i++) if(!qp_addmul(a+i,u+i,0,sign)) return false;
        }
    }
    scratch_release(mem);
    return true;
}
static bool read(const Tower *c,int h,E f,QPoly *a,QPoly *b) {
    return read_using(c,h,f,a,b,NULL);
}
/* Let H=product(y_i^(m_i-1)) and delta=H*d/dx. On adjoining y^m=G
   to the previous ring the new delta acts without any divisions:
   delta(b)=y^(m-1)*delta_old(b),
   delta(b*y^j)=y^(j-1)*(G*delta_old(b)+(j/m)*b*delta_old(G)). */
static bool deriv(const Tower *c,int h,QPoly *v,const QPoly *a) {
    tick();
    if(!h) return qp_deriv(v,a);
    const Layer *l=c->layer+h-1;
    int s=l->step,m=l->m;
    if(!deriv(c,h-1,v+(m-1)*s,a)) return false;
    for(int i=1;i<m;i++) if(!empty(a+i*s,s)) {
        int mem=scratch_mark();
        QPoly *u=vector(s),*r=v+(i-1)*s;
        if(!u || !deriv(c,h-1,u,a+i*s) ||
           !plus_product(c,h-1,r,l->g,u)) return false;
        memcpy(u,a+i*s,s*sizeof *u);
        for(int k=0;k<s;k++) if(!qp_scale(u+k,rat(i,m))) return false;
        if(!plus_product(c,h-1,r,u,l->dg)) return false;
        scratch_release(mem);
    }
    return true;
}
static int weight(const Tower *c,const QPoly *a,int n) {
    int top=-1;
    for(int i=0;i<n;i++) if(!qp_zero(a+i))
        top=max2(top,c->wt[i]+c->n*a[i].d);
    return top;
}
/* For a negative certificate require a nonempty open real branch.
   Positive values of all the bases at an integer suffice, even if
   the original input has an isolated pole there. Use sign bounds,
   never a floating approximation of a nearly zero radical. */
static bool positive(const QPoly *g,int s,E at) {
    bool seen=false;
    for(int i=0;i<s;i++) if(!qp_zero(g+i)) {
        E v=z();
        for(int k=g[i].d;k>=0;k--) {
            v=add(mul(v,at),g[i].c[k]);
            if(op(v)!=NUM) return false;
        }
        if(num(v)<0) return false;
        if(num(v)>0) seen=true;
    }
    return seen;
}
/* Dyadic enclosures for mixed signs. A successful sample must put
   every even radicand strictly above zero and every odd one strictly
   on one side of zero. All products below are at most 2^61. */
enum { UNIT=65536, LIMIT=1<<30 };
typedef struct { int lo,hi; } Range;
static int64_t floor_ratio(int64_t a,int b) {
    return a/b-(a%b<0);
}
static bool append(Range *r,int64_t l,int64_t h,int d) {
    l=r->lo+floor_ratio(l,d);
    h=r->hi-floor_ratio(-h,d);
    if(l< -LIMIT || h>LIMIT) return false;
    r->lo=(int)l;
    r->hi=(int)h;
    return true;
}
/* Lower root bound via rounded-up powers, upper via rounded-down
   powers. Once a power exceeds LIMIT the candidate is >1 and all
   later powers will also be too large. */
static int root_bound(int v,int m,bool upper) {
    int a=0,b=v>UNIT?v:UNIT;
    while(b-a>1) {
        int k=a+(b-a)/2;
        int64_t t=k;
        for(int j=1;j<m && t<=LIMIT;j++)
            t=(t*k+(upper?0:UNIT-1))/UNIT;
        if(upper?t>=v:t>v) b=k;
        else a=k;
    }
    return upper?b:a;
}
static bool branch_at(const Tower *c,E x,Range *basis) {
    int s0=c->layer[c->depth-1].step;
    memset(basis,0,s0*sizeof *basis);
    basis[0]=(Range){UNIT,UNIT};
    for(int i=0;i<c->depth;i++) {
        tick();
        const Layer *l=c->layer+i;
        int s=l->step;
        Range v={0,0};
        for(int j=0;j<s;j++) if(!qp_zero(l->g+j)) {
            const QPoly *g=l->g+j;
            E value=g->c[g->d];
            for(int k=g->d-1;k>=0;k--) {
                value=add(mul(value,x),g->c[k]);
                if(op(value)!=NUM) return false;
            }
            int64_t n=num(value);
            if(!append(&v,n*(n<0?basis[j].hi:basis[j].lo),
                    n*(n<0?basis[j].lo:basis[j].hi),den(value))) return false;
        }
        bool neg=v.hi<0;
        if(neg?!(l->m%2):v.lo<=0) return false;
        if(i+1==c->depth) break;
        int64_t lo=root_bound(neg?-v.hi:v.lo,l->m,false);
        int64_t hi=root_bound(neg?-v.lo:v.hi,l->m,true);
        for(int j=s;j<s*l->m;j++) {
            Range u=basis[j-s];
            if(neg) u=(Range){-u.hi,-u.lo};
            if(!append(basis+j,u.lo*(u.lo<0?hi:lo),u.hi*(u.hi<0?lo:hi),UNIT))
                return false;
        }
    }
    return true;
}
static bool branch(const Tower *c) {
    for(int j=0;j<15;j++) {
        int i=0;
        for(;i<c->depth;i++) {
            const Layer *l=c->layer+i;
            if(!positive(l->g,l->step,integer(j%2?1+j/2:-j/2))) break;
        }
        if(i==c->depth) return true;
    }
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Range *basis=scratch_try(c->layer[c->depth-1].step*sizeof *basis);
    if(!basis) return false;
    static const int8_t samples[]={0,4,-4,2,-2,8,-8,1,-1,3,-3,6,-6,12,-12,16,-16,32,-32};
    for(size_t j=0;j<sizeof samples;j++) {
        bool ok=branch_at(c,rat(samples[j],4),basis);
        rewind_pool(saved);
        if(ok) { scratch_release(mem); return true; }
    }
    scratch_release(mem);
    return false;
}
/* Square-free nonconstant norm implies a simple zero and hence
   irreducibility by Eisenstein at that point. The affine extension
   is smooth because every zero is simple. Its actual norm degree
   must attain the upper bound; this forces the leading value of G
   to be nonzero above EVERY branch at infinity. Consequently the
   leading equations at infinity are separable, and a nonzero reduced
   polynomial cannot lose its leading term at all infinity points. */
static bool regular(Tower *c,int i,int w) {
    const Layer *l=c->layer+i;
    int s=l->step;
    QPoly *g=vector(s);
    if(!g || w<=0) return false;
    if(i && empty(l->g+1,s-1)) {
        /* A base polynomial has a repeated norm when s>1. Its
           zeros remain simple upstairs if they avoid every earlier
           finite branch locus. This covers independent radicals. */
        const QPoly *p=l->g;
        if(!p->d || !squarefree_mod(p->c,p->d)) return false;
        for(int k=0;k<i;k++) {
            const Layer *a=c->layer+k;
            QPoly common;
            memcpy(g,a->g,a->step*sizeof *g);
            if(!descend(c,k,NULL,g) || !qp_gcd(&common,g,p) || common.d) return false;
        }
        return true;
    }
    memcpy(g,l->g,s*sizeof *g);
    if(!descend(c,i,NULL,g)) return false;
    if(!g->d) {
        if(i==c->depth-1 && !qp_zero(g)) c->unit=true;
        return false;
    }
    if(!squarefree_mod(g->c,g->d)) return false;
    int loss=s*w-g->d*c->n;
    if(!loss) return true;
    /* The last radicand alone may lose degree at infinity. The
       total deficit of its conjugates bounds every individual loss.
       For a primitive component C_j Y^j, the weight of C_j can
       increase by at most this deficit: the derivative shifts j to
       j-1, and H contains Y^(m-1). For j=0 the weights cancel.
       A log remainder R_i Y^i instead has i<=m-1 so its coefficient
       bound can only decrease. Apply the bounds separately after
       projecting onto each character of the top cyclic cover. */
    if(loss<0 || i!=c->depth-1) return false;
    c->defect=loss;
    return true;
}
static bool build(Tower *c,bool light) {
    if(!c->depth) return false;
    c->n=1;
    for(int i=0;i<c->depth;i++) {
        c->layer[i].step=c->n;
        c->n*=c->layer[i].m;
        if(c->n>DEGREE) return false;
    }
    if(light && c->n<=ROOT_DEG) return false;
    c->wt=scratch_try(c->n*sizeof *c->wt);
    if(!c->wt) return false;
    c->smooth=!light;
    c->unit=false;
    for(int i=0;i<c->depth;i++) {
        Layer *l=c->layer+i;
        int s=l->step;
        /* A modular obstruction needs the equations but not the
           dense derivatives. Retain the base derivative, since it
           witnesses simple zeros at negligible cost. */
        bool discard=light && s>1;
        l->g=vector(discard?s:2*s);
        if(!l->g) return false;
        int mark_g=scratch_mark();
        l->dg=discard?vector(s):l->g+s;
        if(!l->dg) return false;
        if(!read(c,i,l->radicand,l->g,l->dg) || l->dg->d ||
           !empty(l->dg+1,s-1) || qp_zero(l->dg)) return false;
        E scale=divide(one(),l->dg->c[0]);
        for(int k=0;k<s;k++) if(!qp_scale(l->g+k,scale)) return false;
        reset(l->dg,s);
        int w=weight(c,l->g,s);
        if(w<=0 || w%l->m) return false;
        if(discard) {
            scratch_release(mark_g);
            l->dg=NULL;
        } else if(!deriv(c,i,l->dg,l->g)) return false;
        if(c->smooth) {
            CasCheckpoint check_base=cas_checkpoint();
            int base=check_base.pool,mem=check_base.mem;
            c->smooth=regular(c,i,w);
            cas_rewind(mem,base);
        }
        for(int j=1;j<l->m;j++) for(int k=0;k<s;k++)
            c->wt[j*s+k]=j*(w/l->m)+c->wt[k];
    }
    return true;
}
bool rad_build(Tower *c) { return build(c,false); }
static bool reduce(QPoly *a,int n,QPoly *b) {
    QPoly g=*b;
    for(int i=0;i<n && g.d;i++) if(!qp_zero(a+i) && !qp_gcd(&g,&g,a+i)) return false;
    if(g.d) {
        if(!qp_div(b,b,&g)) return false;
        for(int i=0;i<n;i++) if(!qp_div(a+i,a+i,&g)) return false;
    }
    E inv=divide(one(),b->c[b->d]);
    for(int i=0;i<n;i++) if(!qp_scale(a+i,inv)) return false;
    return qp_scale(b,inv);
}
static E expression(const Tower *c,const QPoly *a,const QPoly *b) {
    E v=z();
    for(int i=0;i<c->n;i++) if(!qp_zero(a+i)) {
        E u=qp_expr(a+i,c->x);
        for(int j=0;j<c->depth;j++) {
            const Layer *l=c->layer+j;
            int e=i/l->step%l->m;
            if(e) u=mul(u,power(l->radicand,rat(e,l->m)));
        }
        v=add(v,u);
    }
    return divide(v,qp_expr(b,c->x));
}
/* T/L = H*f. dx/H generates regular differentials on the affine
   curve. If f dx has an elementary primitive, Liouville and trace
   split it as d(C/L) plus a sum of logarithmic differentials.
   Indeed at a point over a zero of L, ord(C/L) >= 1-ord(L).
   At infinity, in units where wt(x)=N, the bound for C is
      max(wt(L),wt(T)+N-wt(H)).
   After multiplying by L^2 H/dx an admissible logarithmic remainder
   must have weight <= 2 wt(L) + wt(H) - N and be divisible by
   L*gcd(L,L'). We discard just those rows subject to this freedom.
   An inconsistent reduced system is an obstruction, not its converse. */
static bool without_residues(const Tower *c,const QPoly *t,const QPoly *l) {
    if(l->d) return false;
    if(weight(c,t,c->n)+c->n+c->defect<c->wt[c->n-1]) return true;
    if(c->defect) return false;
    const Layer *top=c->layer+c->depth-1;
    /* Inertia above infinity acts by a root of unity on the last
       radical. A differential with nontrivial character has no
       residue there. H in T shifts the last digit by -1. */
    int n=c->n,s=top->step,common=n;
    for(int i=1;i<s;i++) common=gcd(common,c->wt[i]);
    for(int i=0;i<n;i++) if(!qp_zero(t+i) &&
       !(((i/s)+1)*c->wt[s]%common)) return false;
    return true;
}
static int reciprocal_mod(int a,int p);
/* A nonsingular augmented minor modulo a good prime proves that
   the rational system is inconsistent. Only the rows in the minor
   need good denominators. Never infer inconsistency from a drop
   in rank of the coefficient matrix. Stream rows to avoid a second
   rows-by-cols matrix and the rational elimination temporaries. */
static bool full_augmented(const E *a,int rows,int n) {
    enum { P=251 };
    if(n<9 || n>COLUMNS+1 || n>rows) return false;
    uint8_t (*pivot)[n]=scratch_try((n+1)*n);
    if(!pivot) return false;
    uint8_t *r=pivot[n];
    int rank=0;
    for(int i=0;i<rows;i++,a+=n) {
        tick();
        for(int j=0;j<n;j++) {
            E e=a[j];
            if(!e) r[j]=0;
            else if(op(e)!=NUM || !(den(e)%P)) return false;
            else r[j]=(num(e)%P+P)*reciprocal_mod(den(e)%P,P)%P;
        }
        for(int j=0;j<n;j++) if(r[j]) {
            int d=r[j];
            if(!pivot[j][j]) {
                d=reciprocal_mod(d,P);
                for(int k=j;k<n;k++) pivot[j][k]=d*r[k]%P;
                if(++rank==n) return true;
                break;
            }
            for(int k=j+1;k<n;k++) r[k]=(r[k]+(P-d)*pivot[j][k])%P;
        }
    }
    return false;
}
static int system_status(E *matrix,int rows,int cols,E *y) {
    CasCheckpoint check_save=cas_checkpoint();
    int save=check_save.pool,mem=check_save.mem;
    bool impossible=full_augmented(matrix,rows,cols+1);
    scratch_release(mem);
    if(impossible) return 2;
    if(!rows || (size_t)(cols+1)*rows*sizeof(E)+1024>scratch_available()) return 0;
    int r=exact_solve(matrix,rows,cols,y);
    scratch_release(mem);
    if(r!=1) rewind_pool(save);
    return r;
}
/* Cartier obstruction on a good reduction of the full tower.
   Require all layer norms square-free and nonconstant mod p, preserving
   degree, and preserving the union with the roots of L. Each
   extension then still has a simple zero and is geometrically integral.
   H=prod(Y_i^(m_i-1)) generates the different, so T dx/(L H) can have
   poles only above L and infinity. If a radicand lies in Q[x], use
   the polynomial itself instead of its repeated norm and additionally
   check that its simple zeros avoid all previous branch loci.
   Use x=t^-N at infinity and x=a+t^N at a root a of L.
   Even with a degree loss at infinity or a ramified fibre, the actual
   leading Laurent coefficients of the conjugate radicands multiply to
   the leading unit of the norm. Each is integral by the preceding lifts,
   hence each is a unit.
   Choose p=1 mod every m_i. Starting
   over a splitting field of L, the leading units and the values at
   finite marked points lift successively in unramified degrees m_i.
   Thus e=N*period(rad(L)) suffices, with N the total rank.

   As in risch_cartier.c, Liouville and trace imply C^k(C^e-1)w=0
   for sufficiently large k. The derivative of an exact term vanishes
   eventually because its local Taylor coefficient at r*p^k-1 carries
   the factor r*p^k. Choose the local x-coordinate off L and all norms
   by testing all elements of F_p. Clearing poles there and reducing in
   the etale power basis gives the same bounded-denominator and unit
   argument for exact and logarithmic terms as on a single cover.

   Clear (L H)^p. Descend from the outermost digit i to the innermost:
   Y^i Y^((m-1)(p-1)) = (Y^i)^p G^((m-1-i)(p-1)/m).
   After these steps select x^(p*j+p-1). Numerator weight <= B is
   stable for B >= wt(H)+N*(deg L-1). Kernels stabilize by the
   dimension of this space; only a failed periodicity proves anything. */
typedef struct { uint8_t d,c[ROOT_DEG+1]; } ModPoly;

static int reciprocal_mod(int a,int p) {
    int b=1;
    for(int n=p-2;n;n>>=1,a=a*a%p) if(n&1) b=b*a%p;
    return b;
}
static bool mod_poly(ModPoly *v,const QPoly *q,int p) {
    v->d=q->d;
    for(int i=0;i<=q->d;i++) {
        E a=q->c[i];
        if(op(a)!=NUM || !(den(a)%p)) return false;
        v->c[i]=(num(a)%p+p)*reciprocal_mod(den(a)%p,p)%p;
    }
    return true;
}
static bool good_norm(const QPoly *norm,const ModPoly *pole,int p,uint64_t *ordinary) {
    ModPoly f;
    int d=norm->d+pole->d;
    uint8_t a[2*ROOT_DEG+1]={0},b[2*ROOT_DEG+1];
    if(!mod_poly(&f,norm,p)) return false;
    for(int i=0;i<=f.d;i++) for(int j=0;j<=pole->d;j++)
        a[i+j]=(a[i+j]+f.c[i]*pole->c[j])%p;
    return cas_tower_squarefree(a,b,d,p,ordinary);
}
/* A multiplication matrix is usually sparse: in a chain of nested
   square roots many entries are just 1 or x. Store only nonzero
   monomials, grouped by source basis element. Count, then fill, so
   no dense temporary matrix or per-row allocation is needed. */
static Map *multiplication_mod(const Tower *c,int level,int p,Map **prior) {
    const Layer *l=c->layer+level;
    int s=l->step;
    Map *a=scratch_try(sizeof *a+(s+1)*sizeof(int));
    if(!a) return NULL;
    /* Multiply G by one basis monomial a digit at a time. A
       cyclic shift wraps high exponents onto the preceding field,
       where the already constructed map supplies the carry. */
    int w=1+(c->wt[s-1]+weight(c,l->g,s))/c->n;
    if(w<1 || w>256) return NULL;
    for(int pass=0;pass<2;pass++) {
        int count=0,mem=scratch_mark();
        uint8_t *v=scratch_try(2*s*w);
        if(!v) return NULL;
        uint8_t *tmp=v+s*w;
        for(int i=0;i<s;i++) {
            tick();
            memset(v,0,s*w);
            for(int j=0;j<s;j++) if(!qp_zero(l->g+j)) {
                ModPoly f;
                if(!mod_poly(&f,l->g+j,p) || f.d>=w) return NULL;
                memcpy(v+j*w,f.c,f.d+1);
            }
            for(int h=0;h<level;h++) {
                int step=c->layer[h].step,m=c->layer[h].m,d=i/step%m;
                int len=step*w,n=m*len;
                for(int j=0;d && j<w*s;j+=n) {
                    int block=d*len;
                    memcpy(tmp,v+j+n-block,block);
                    memmove(v+j+block,v+j,n-block);
                    memcpy(v+j,tmp,block);
                    for(int k=0;k<block;k+=len)
                        if(!cas_tower_times(v+j+k,tmp,prior[h],step,1,w,p)) return NULL;
                }
            }
            for(int j=0;j<s*w;j++) if(v[j]) {
                if(pass) a->data[count]=(Entry){j/w,j%w,v[j]};
                count++;
            }
            a->offset[i+1]=count;
        }
        scratch_release(mem);
        if(!pass && !(a->data=scratch_try(count*sizeof(Entry)))) return NULL;
    }
    return a;
}
/* Exact splitting degree of the reduced square-free support.
   The roots all lie in F_(p^k) iff Frobenius^k fixes x modulo R.
   Column j represents x^(p*j) mod R. Reject an overlong search. */
static int split_period(const ModPoly *r,int p) {
    int n=r->d;
    if(!n) return 1;
    if(!r->c[n]) return 0;
    if(n==1) return 1;
    uint8_t *map=scratch_try(n*n),u[ROOT_DEG+1]={1},v[ROOT_DEG+1];
    if(!map) return 0;
    int inv=reciprocal_mod(r->c[n],p);
    for(int j=0;j<n;j++) {
        tick();
        for(int i=0;i<n;i++) map[i*n+j]=u[i];
        if(j==n-1) break;
        for(int k=0;k<p;k++) {
            int f=p-u[n-1]*inv%p;
            for(int i=n-1;i>=0;i--) u[i]=((i?u[i-1]:0)+f*r->c[i])%p;
        }
    }
    memset(u,0,n);
    u[1]=1;
    for(int k=1;k<=256;k++) {
        tick();
        bool fixed=true;
        for(int i=0;i<n;i++) {
            int a=0;
            for(int j=0;j<n;j++) a+=map[i*n+j]*u[j];
            v[i]=a%p;
            if(v[i]!=(i==1)) fixed=false;
        }
        if(fixed) return k;
        memcpy(u,v,n);
    }
    return 0;
}
typedef struct {
    Map *map[LAYERS];
    uint8_t *pole;
    int p,e,bound,length;
    const uint8_t *raw,*period;
    int width,degree;
} Cartier;

/* Large actions are mostly zero, even when shifted rows overlap. A byte
   stores value + p*preceding_zeros. Split longer runs by emitting a
   zero coefficient. A dry pass sizes the actual allocation. */
static int action(const Tower *c,const Cartier *q,int base,const int *offset,
                  uint8_t *mat,bool packed,const uint8_t *input) {
    int n=c->n,s=c->layer[c->depth-1].step,p=q->p;
    /* Initial weight <= wt[s-1]. Processing digit d adds at most
       (p-1)*(m_d-1)*wt[step_d], reduced by the fixed top digit.
       Lower digits have not yet contributed. Widen the rows as we
       descend; the temporary image needs only one group at a time. */
    int width_at[LAYERS],tmp=0,bytes=0,skip=0,limit=256/p-1;
    for(int d=c->depth-1;d>=0;d--) {
        int step=c->layer[d].step;
        int gain=c->wt[n-1]-c->wt[base]-c->wt[step-1];
        width_at[d]=1+((input?q->bound-c->wt[base]:c->wt[s-1])+(p-1)*gain)/n;
        tmp=max2(tmp,(s+step)*width_at[d]);
    }
    int w=width_at[0];
    uint8_t *work=scratch_try(tmp);
    if(!work) return 0;
    for(int j=0;j<s;j++) if(offset[j+1]>offset[j]) {
        tick();
        int old=width_at[c->depth-1];
        memset(work,0,s*old);
        if(input) {
            for(int i=0;i<s;i++) memcpy(work+i*old,input+offset[i],offset[i+1]-offset[i]);
        } else work[j*old]=1;
        for(int d=c->depth-1;d>=0;d--) {
            int m=c->layer[d].m,step=c->layer[d].step,len=width_at[d];
            if(len!=old) for(int i=s-1;i>=0;i--) {
                memmove(work+i*len,work+i*old,old);
                memset(work+i*len+old,0,len-old);
            }
            old=len;
            for(int i=0;i<s;i+=step) {
                int count=(m-1-((base+i)/step)%m)*((p-1)/m);
                if(!cas_tower_times(work+i*len,work+s*len,q->map[d],step,count,len,p)) return 0;
            }
        }
        if(input) {
            for(int i=0;i<s;i++) for(int r=offset[i];r<offset[i+1];r++) {
                int k=p*(r-offset[i]+1)-1;
                mat[r]=k<w?work[i*w+k]:0;
            }
            return 1;
        }
        for(int i=0;i<s;i++) {
            uint8_t *a=work+i*w;
            int high=w-1;
            while(high>=0 && !a[high]) high--;
            int width=offset[j+1]-offset[j];
            for(int r=offset[i];r<offset[i+1];r++) {
                tick();
                int end=p*(r-offset[i]+1);
                int start=r==offset[i] || width<p?width:p;
                for(int k=end-start;k<end;k++) {
                    int z=0;
                    for(int x=max2(0,k-q->length);x<=high && x<=k;x++)
                        z+=a[x]*q->pole[k-x];
                    z%=p;
                    if(packed && !z && skip<limit) { skip++; continue; }
                    if(mat) mat[bytes]=skip*p+z;
                    bytes++;
                    skip=0;
                }
            }
        }
    }
    if(packed) {
        /* Final sentinel describes any trailing zeros. */
        if(mat) mat[bytes]=skip*p;
        bytes++;
    }
    return bytes;
}

/* The outermost exponent is unchanged by Cartier. Keep only its
   current eigenspace, and keep only monomials within the weight bound.
   All columns for x^k times a fixed basis monomial share one expansion:
   multiplying by x^k merely shifts the index to be selected. */
static bool cartier_block(const Tower *c,const QPoly *t,const Cartier *q,int base) {
    int n=c->n,s=c->layer[c->depth-1].step,p=q->p;
    int *offset=scratch_try((s+1)*sizeof *offset);
    if(!offset) return false;
    for(int i=0;i<s;i++) {
        int b=q->bound-c->wt[base+i];
        offset[i+1]=offset[i]+(b<0?0:1+b/n);
    }
    int dim=offset[s];
    if(!dim) return false;
    /* Rows of a source/target pair are shifted by p. Store a row in
       reverse column order, appending only min(p,width) new entries
       for each following row. This matters when deg L exceeds p. */
    int groups=0,stride=0;
    for(int i=0;i<s;i++) {
        int len=offset[i+1]-offset[i];
        groups+=len!=0;
        stride+=len<p?len:p;
    }
    int bytes=dim*groups+stride*(dim-groups);
    /* Very wide rows with extensive overlap are already compact. */
    /* For a polynomial differential in one outer character, a
       large matrix need never be built. Transform the whole current
       vector instead of each column, then select the p-th rows.
       Here L=1, so there is no pole polynomial to convolve. */
    bool stream=!t && !q->raw && bytes>8192;
    if(stream) bytes=0;
    bool packed=bytes>8192 && stride*2>=dim;
    if(packed) {
        int mem=scratch_mark();
        bytes=action(c,q,base,offset,NULL,true,NULL);
        scratch_release(mem);
        if(!bytes) return false;
    }
    uint8_t *mat=scratch_try(bytes+3*dim);
    if(!mat) return false;
    uint8_t *u=mat+bytes,*v=u+dim,*first=v+dim;
    if(q->raw) {
        for(int i=0;i<s;i++) {
            int len=offset[i+1]-offset[i];
            if(len>q->width) len=q->width;
            memcpy(u+offset[i],q->raw+i*q->width,len);
        }
    } else if(!t) {
        if(q->width) {
            if(offset[s-1]==dim) return false;
            u[offset[s-1]]=1;
        } else {
            const Map *a=q->map[c->depth-1];
            for(int j=a->offset[s-1];j<a->offset[s];j++) {
                Entry e=a->data[j];
                if(e.k>=offset[e.dst+1]-offset[e.dst]) return false;
                u[offset[e.dst]+e.k]=e.c;
            }
        }
    } else for(int i=0;i<s;i++) if(!qp_zero(t+base+i)) {
        ModPoly a;
        if(!mod_poly(&a,t+base+i,p) || a.d>=offset[i+1]-offset[i]) return false;
        memcpy(u+offset[i],a.c,a.d+1);
    }
    int mem=scratch_mark();
    if(!stream && action(c,q,base,offset,mat,packed,NULL)!=bytes) return false;
    scratch_release(mem);
    typedef struct { uint8_t value,skip; } Token;
    Token *lut=NULL;
    if(packed) {
        lut=scratch_try(256*sizeof *lut);
        if(!lut) return false;
        for(int i=0;i<256;i++) lut[i]=(Token){i%p,i/p};
    }
    int *sum=stream?NULL:scratch_try(dim*sizeof *sum);
    if(!stream && !sum) return false;
    int phase=0,end=dim;
    for(int k=0;;k++) {
        if(k==end) {
            if(phase) {
                bool seen=false;
                for(int i=0;i<dim;i++) if((u[i]=(p+u[i]-first[i])%p)) seen=true;
                if(!seen) return false;
            }
            if(!q->period) {
                if(phase) return true;
                phase=1;
            } else {
                do phase++; while(phase<=q->degree && !q->period[phase]);
                if(phase>q->degree) return true;
            }
            memcpy(first,u,dim);
            end+=q->e*phase;
        }
        if(stream) {
            if(!action(c,q,base,offset,v,false,u)) return false;
            scratch_release(mem);
            if(k>=dim && !memcmp(first,v,dim)) return q->e%(k+1-dim)!=0;
            uint8_t *swap=v;v=u;u=swap;
            continue;
        }
        memset(sum,0,dim*sizeof *sum);
        const uint8_t *read=mat;
        int skip=packed?lut[*read].skip:0;
        for(int j=0;j<s;j++) {
            int width=offset[j+1]-offset[j];
            if(!width) continue;
            const uint8_t *src=u+offset[j];
            if(packed) {
                tick();
                /* Each group stores its first row, then min(p,width)
                   new entries per row. Advance only as far as the next
                   row begins. Read the shared suffix on a local cursor
                   so runs crossing either boundary retain their length. */
                int groups=width>p?s:1;
                for(int i=0;i<groups;i++) {
                    int lo=width>p?offset[i]:0,hi=width>p?offset[i+1]:dim;
                    for(int r=lo;r<hi;r++) {
                        int keep=width>p && r+1<hi?width-p:0;
                        int x=width-1-skip;
                        while(x>=keep) {
                            sum[r]+=lut[*read].value*src[x];
                            x-=1+lut[*++read].skip;
                        }
                        skip=keep-1-x;
                        const uint8_t *tail=read;
                        while(x>=0) {
                            sum[r]+=lut[*tail].value*src[x];
                            x-=1+lut[*++tail].skip;
                        }
                    }
                }
                continue;
            }
            for(int i=0;i<s;i++) {
                tick();
                for(int r=offset[i];r<offset[i+1];r++) {
                    read+=r==offset[i] || width<p?width:p;
                    int z=0;
                    for(int x=0;x<width;x++) z+=read[-1-x]*src[x];
                    sum[r]+=z;
                }
            }
        }
        bool nonzero=false;
        for(int i=0;i<dim;i++) if((v[i]=sum[i]%p)) nonzero=true;
        if(!nonzero) return false;
        if(!q->period && k>=dim && !memcmp(first,v,dim)) return q->e%(k+1-dim)!=0;
        uint8_t *swap=u; u=v; v=swap;
    }
    return true;
}
/* The affine equations need not be smooth. At an ordinary point of
   the lower tower use x as parameter. If G=0 and delta G!=0 there,
   the triangular Jacobian of the lower equations and G is invertible.
   This gives a simple zero both modulo p and by Hensel in characteristic
   zero. The point can be different for every level. */
static int value_mod(const QPoly *v,int s,const uint8_t *basis,int x,int p) {
    int r=0;
    for(int j=0;j<s;j++) if(!qp_zero(v+j)) {
        ModPoly m;
        if(!mod_poly(&m,v+j,p)) return -1;
        int y=m.c[m.d];
        for(int i=m.d-1;i>=0;i--) y=(y*x+m.c[i])%p;
        r+=y*basis[j];
    }
    return r%p;
}
/* A second certificate also works when every projected zero is
   multiple, or G is a unit. If G is a q-th power over the algebraic
   closure of the constants, Frobenius acts on its root by a constant
   q-th root of unity. Ratios of its nonzero values at smooth rational
   points must therefore be q-th powers in F_p. If the observed
   character ratios generate mu_m, this excludes every prime q|m.
   Kummer then gives geometric irreducibility modulo p. This implies
   the same in characteristic zero: localize the preceding tower over
   any finite extension of the p-adic integers at its special fibre.
   By induction this is a DVR (prime generated by the uniformizer).
   A monic factorization would reduce to one of the same degrees. */
typedef struct { int missing; uint8_t first[LAYERS],order[LAYERS]; } Witness;
static int power_mod(int a,int n,int p) {
    int b=1;
    for(;n;n>>=1,a=a*a%p) if(n&1) b=b*a%p;
    return b;
}
static void local_zeros(const Tower *c,int i,int x,int p,uint8_t *basis,Witness *w) {
    tick();
    const Layer *l=c->layer+i;
    int s=l->step,v=value_mod(l->g,s,basis,x,p);
    if(v<0) return;
    if(!v) {
        if(l->dg && value_mod(l->dg,s,basis,x,p)>0) w->missing &= ~(1<<i);
        return;
    }
    if(w->missing & (1<<i)) {
        int t=power_mod(v,(p-1)/l->m,p);
        if(!w->first[i]) {
            w->first[i]=reciprocal_mod(t,p);
            w->order[i]=1;
        } else {
            int z=t*w->first[i]%p,order=1;
            for(int a=z;a!=1 && order<l->m;a=a*z%p) order++;
            w->order[i]*=order/gcd(order,w->order[i]);
            if(w->order[i]==l->m) w->missing &= ~(1<<i);
        }
    }
    for(int y=1;y<p && (w->missing>>(i+1));y++) {
        int u=1;
        for(int k=1;k<l->m;k++) {
            u=u*y%p;
            for(int j=0;j<s;j++) basis[k*s+j]=u*basis[j]%p;
        }
        if(u*y%p==v) local_zeros(c,i+1,x,p,basis,w);
    }
}
typedef struct {
    QPoly part[LAYERS+1];
    E lead[LAYERS];
    int missing,cut,degree;
} Support;
static bool include_roots(QPoly *a,const QPoly *b) {
    QPoly q;
    return qp_gcd(&q,a,b) && qp_div(&q,b,&q) && qp_mul(a,a,&q);
}
/* Preserve every projected zero of L and the norms, including
   multiplicities, by testing their square-free union and leading
   units. In local Laurent expansions the product of leading terms
   is then still a unit, even at a singularity (work on the
   normalization). Only repeated norm roots need to be ADDED to the
   pole set: over every other finite fibre each G either is a unit
   or has order one, so dx/H is regular there. A simple projected
   norm root always gives a simple zero in the preceding field by
   the valuation formula for norms. Omit norm steps that just raise
   the partial product to a power. At a root off all previous branch
   loci such a step duplicates a simple zero on distinct sheets.
   At a shared root keep the multiplicity bound conservative. */
static bool singular_support(const Tower *c,QPoly *rad,Support *a) {
    a->cut=c->depth;
    a->degree=a->missing=0;
    for(int i=0;i<c->depth;i++) {
        const Layer *h=c->layer+i;
        int mem=scratch_mark(),s=h->step,base=mark();
        QPoly *g=vector(s),r,d;
        if(!g) return false;
        memcpy(g,h->g,s*sizeof *g);
        bool compressed=false;
        if(!norm_down(c,i,NULL,g,&compressed)) {
            a->cut=i;
            cas_rewind(mem,base);
            break;
        }
        a->lead[i]=g->c[g->d];
        if(!qp_scale(g,divide(one(),a->lead[i])) || !qp_deriv(&d,g) ||
           !qp_gcd(&d,g,&d) || !qp_div(&r,g,&d) || !qp_gcd(&d,&r,&d)) return false;
        int degree=r.d;
        /* Store the square-free union in pairwise coprime parts.
           Their product can exceed the exact polynomial table. */
        for(int j=0;j<i && r.d;j++) {
            if(!qp_gcd(g,&r,a->part+j) || !qp_div(&r,&r,g)) return false;
            if(compressed && !include_roots(&d,g)) return false;
        }
        a->part[i]=r;
        a->degree+=r.d;
        if(!include_roots(rad,&d)) return false;
        if(d.d==degree) a->missing|=1<<i;
        scratch_release(mem);
    }
    QPoly r=*rad,g;
    for(int j=0;j<a->cut && r.d;j++)
        if(!qp_gcd(&g,&r,a->part+j) || !qp_div(&r,&r,&g)) return false;
    a->part[a->cut]=r;
    a->degree+=r.d;
    return true;
}
static bool singular_good(const Tower *c,const Support *a,int p,uint8_t *union_mod) {
    for(int i=0;i<a->cut;i++)
        if(!(num(a->lead[i])%p) || !(den(a->lead[i])%p)) return false;
    union_mod[0]=1;
    int d=0;
    for(int i=0;i<=a->cut;i++) {
        ModPoly r;
        if(!mod_poly(&r,a->part+i,p) || !r.c[r.d]) return false;
        for(int j=d;j>=0;j--) {
            int t=union_mod[j];
            union_mod[j]=0;
            if(t) for(int k=0;k<=r.d;k++) union_mod[j+k]=(union_mod[j+k]+t*r.c[k])%p;
        }
        d+=r.d;
    }
    Witness w={.missing=a->missing};
    uint8_t basis[DEGREE]={1};
    for(int x=0;x<p && w.missing;x++) local_zeros(c,0,x,p,basis,&w);
    return !w.missing;
}
static int missing_witness(const Tower *c,int p) {
    Witness w={.missing=(1<<c->depth)-1};
    uint8_t basis[DEGREE]={1};
    for(int x=0;x<p && w.missing;x++) local_zeros(c,0,x,p,basis,&w);
    return w.missing;
}
static bool fibre_integral(const Tower *c,int p) {
    return !missing_witness(c,p);
}
static bool tower_prime(const Tower *c,const QPoly *t,const QPoly *l,
                        const QPoly *norm,const Support *a,const QPoly *rad,
                        int p,int bound,int *left,int mask,int missing) {
    int n=c->n;
    ModPoly pole,r;
    if(!mod_poly(&pole,l,p) || !pole.c[pole.d] || !mod_poly(&r,rad,p)) return false;
    uint64_t ordinary=(UINT64_C(1)<<p)-1;
    uint8_t *support=r.c;
    if(a) {
        support=scratch_try(a->degree+1);
        if(!support || !singular_good(c,a,p,support)) return false;
    } else for(int i=0;norm && i<c->depth;i++) {
        ModPoly other;
        if(!mod_poly(&other,norm+c->depth+i,p) ||
           !good_norm(norm+i,&other,p,&ordinary)) return false;
        const Layer *h=c->layer+i;
        if(i && empty(h->g+1,h->step-1)) {
            if(!mod_poly(&other,norm+i,p)) return false;
            for(int j=0;j<i;j++)
                if(!good_norm(norm+j,&other,p,&ordinary)) return false;
        }
    }
    int mem=scratch_mark();
    int k=split_period(&r,p);
    scratch_release(mem);
    if(!k) return false;
    Cartier q={.p=p,.e=n*k,.bound=bound,.length=l->d*(p-1)};
    q.pole=cas_pole_power(pole.c,pole.d,p,0);
    if(!q.pole) return false;
    int s=c->layer[c->depth-1].step;
    for(int i=0;i<c->depth;i++)
        if(!(q.map[i]=multiplication_mod(c,i,p,q.map))) return false;
    if(!norm) {
        ModLayer levels[LAYERS];
        for(int i=0;i<c->depth;i++) {
            const Layer *h=c->layer+i;
            int degree=h->step*weight(c,h->g,h->step);
            if(degree<=0 || degree%n) return false;
            levels[i]=(ModLayer){q.map[i],h->step,h->m,degree/n};
        }
        mem=scratch_mark();
        if(missing) {
            int i=0;
            while(!(missing&1)) { missing>>=1;i++; }
            extern bool cas_tower_independent(const ModLayer *,int,int);
            if(!cas_tower_independent(levels,i,p)) return false;
        }
        if(mask>=0) {
            int period=cas_tower_period(levels,c->depth,p,mask,NULL,0);
            if(!period) return false;
            q.e=n*period;
        } else if(!cas_tower_good(levels,a?a->cut:0,c->depth,p,support,a?a->degree:r.d))
            return false;
        scratch_release(mem);
    }
    (*left)--;
    mem=scratch_mark();
    if(!t) {
        /* H*Y = H_lower*G, the last column of the top map.
           H/Y has just one nonzero coefficient, at index n-s-1.
           Both avoid two rank-sized polynomial arrays. */
        q.width=mask>0;
        return cartier_block(c,NULL,&q,mask>0?n-2*s:0);
    }
    for(int i=0;i<n;i+=s) if(!empty(t+i,s)) {
        if(cartier_block(c,t,&q,i)) return true;
        scratch_release(mem);
    }
    return false;
}
static const uint8_t primes[]={5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61};
static bool tower_cartier(const Tower *c,const QPoly *t,const QPoly *l) {
    if(!branch(c)) return false;
    int n=c->n,total=l->d;
    int bound=max2(weight(c,t,n),c->wt[n-1]+n*(l->d-1));
    /* Test the union N_i * rad(L)/gcd(N_i,rad(L)), not the product:
       an actual intersection may be retained, a new collision may not. */
    QPoly *norm=NULL,rad,gcd_l;
    Support *a=NULL;
    if(!qp_deriv(&rad,l) || !qp_gcd(&gcd_l,l,&rad) ||
       !qp_div(&rad,l,&gcd_l)) return false;
    if(!c->smooth) {
        CasCheckpoint check_base=cas_checkpoint();
        int base=check_base.pool,mem=check_base.mem;
        QPoly original=rad;
        a=scratch_try(sizeof *a);
        if(!a || !singular_support(c,&rad,a)) {
            /* Large norms and coefficient overflow need not rule out
               a smooth special fibre. Prove it separately modulo p. */
            rewind_pool(base);
            scratch_release(mem);
            a=NULL;
            rad=original;
        } else total=a->degree;
    } else if(!(norm=vector(2*c->depth))) return false;
    for(int i=0;norm && i<c->depth;i++) {
        int mem=scratch_mark(),s=c->layer[i].step;
        QPoly *g=vector(s);
        if(!g) return false;
        memcpy(g,c->layer[i].g,s*sizeof *g);
        if((!empty(g+1,s-1) && !descend(c,i,NULL,g)) || !g->d) return false;
        if(!qp_gcd(&gcd_l,g,&rad) || !qp_div(norm+c->depth+i,&rad,&gcd_l))
            return false;
        norm[i]=*g;
        total+=g->d;
        scratch_release(mem);
    }
    int base=mark(),mem=scratch_mark(),left=3,small=2;
    for(size_t i=0;i<sizeof primes && left;i++) {
        int p=primes[i],k=0;
        while(k<c->depth && (p-1)%c->layer[k].m==0) k++;
        if(k<c->depth) continue;
        if(p<=total && !small) continue;
        bool proof=tower_prime(c,t,l,norm,a,&rad,p,bound,p<=total?&small:&left,-1,0);
        cas_rewind(mem,base);
        if(proof) return true;
    }
    return false;
}
static bool obstruction(const Tower *c,const QPoly *t,const QPoly *l,
                        E *a,int cols,const int *row) {
    if(!c->smooth || !branch(c)) return false;
    if(without_residues(c,t,l)) return true;
    int n=c->n,w=c->wt[n-1]+(2*l->d-1)*n;
    QPoly p,g;
    if(!qp_deriv(&g,l) || !qp_gcd(&g,l,&g) || !qp_mul(&p,&g,l) ||
       !qp_scale(&p,divide(one(),p.c[p.d]))) return false;
    int kept=0,stride=cols+1;
    for(int i=0;i<n;i++) {
        int len=row[i+1]-row[i];
        int r=w<c->wt[i]?0:1+(w-c->wt[i])/n;
        if(r>len) r=len;
        E *v=a+row[i]*stride;
        for(int k=r-1;k>=p.d;k--) if(p.d) {
            for(int j=0;j<stride;j++) {
                E m=v[k*stride+j];
                if(!m || isint(m,0)) continue;
                for(int d=0;d<p.d;d++) {
                    E *b=v+(k-p.d+d)*stride+j;
                    *b=sub(*b?*b:z(),mul(m,p.c[d]));
                    if(op(*b)!=NUM) return false;
                }
            }
        }
        for(int k=0;k<len;k++) if(k<p.d || k>=r) {
            memmove(a+stride*kept,v+stride*k,stride*sizeof(E));
            kept++;
        }
    }
    E temp[COLUMNS];
    return system_status(a,kept,cols,temp)==2;
}
static E solve(const Tower *c,QPoly *t,QPoly *l,bool *proved) {
    int n=c->n,wh=c->wt[n-1],bound=max2(l->d*n,weight(c,t,n)+n-wh)+c->defect;
    int top=bound+wh+(l->d-1)*n;
    int *row=scratch_try((2*n+1)*sizeof *row);
    if(!row) return 0;
    int cols=0,*count=row+n+1;
    int s=c->layer[c->depth-1].step;
    for(int i=0;i<n;i++) {
        row[i+1]=row[i]+(top<c->wt[i]?0:1+(top-c->wt[i])/n);
        count[i]=bound<c->wt[i]?0:1+(bound-c->wt[i])/n;
        /* delta lowers the last digit by one. A zero right hand
           side in that eigenspace never needs a nonzero primitive. */
        if(empty(t+(i/s*s+n-s)%n,s)) count[i]=0;
        if(empty(t+i/s*s,s)) row[i+1]=row[i];
        cols+=count[i];
    }
    if(!cols) {
        *proved=(c->smooth && branch(c) && (without_residues(c,t,l) ||
            weight(c,t,n)>wh+(l->d-1)*n)) || tower_cartier(c,t,l);
        return 0;
    }
    /* A large pole polynomial makes rational elimination much more
       expensive than a finite-field obstruction. On an inconclusive
       result give the exact solver back its original workspace. */
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,start=check_saved.mem;
    bool early=l->d>=4 || cols>COLUMNS || !row[n];
    if(early) {
        *proved=tower_cartier(c,t,l);
        if(*proved || cols>COLUMNS || !row[n]) return 0;
        cas_rewind(start,saved);
    }
    size_t bytes=(size_t)row[n]*(cols+1)*sizeof(E);
    E (*mat)[cols+1]=bytes>scratch_available()/2?NULL:scratch_try(bytes);
    if(!mat) {
        if(!early) *proved=tower_cartier(c,t,l);
        return 0;
    }
    QPoly dl,q;
    if(!qp_deriv(&dl,l)) return 0;
    for(int i=0;i<n;i++) if(!qp_zero(t+i)) {
        if(!qp_mul(&q,t+i,l) || q.d>=row[i+1]-row[i]) return 0;
        for(int k=0;k<=q.d;k++) mat[row[i]+k][cols]=q.c[k];
    }
    int mem=scratch_mark(),col=0;
    QPoly *u=vector(n*4);
    if(!u) return 0;
    QPoly *h=u+n,*v=h+n,*d=v+n;
    qp_set(h+n-1,one());
    for(int i=0;i<n;i++) if(count[i]) {
        reset(v,2*n);
        qp_set(u+i,one());
        if(!deriv(c,c->depth,d,u) || !plus_product(c,c->depth,v,h,u)) return 0;
        qp_set(u+i,z());
        for(int j=0;j<n;j++) if(!qp_zero(v+j) || !qp_zero(d+j)) {
            if(!qp_mul(&q,v+j,&dl) || !qp_mul(d+j,d+j,l) ||
               !qp_addmul(d+j,&q,0,integer(-1)) || !qp_mul(v+j,v+j,l)) return 0;
            int size=max2(qp_zero(d+j)?-1:d[j].d,v[j].d-1);
            if(size+count[i]>row[j+1]-row[j]) return 0;
            for(int k=0;k<count[i];k++) for(int m=k? -1:0;m<=size;m++) {
                E coeff=add(qp_at(d+j,m),mul(integer(k),qp_at(v+j,m+1)));
                if(op(coeff)!=NUM) return 0;
                mat[row[j]+k+m][col+k]=coeff;
            }
        }
        col+=count[i];
    }
    scratch_release(mem);
    E y[COLUMNS];
    int status=system_status(&mat[0][0],row[n],cols,y);
    if(status!=1) {
        *proved=status==2 && obstruction(c,t,l,&mat[0][0],cols,row);
        if(!*proved && !early) {
            cas_rewind(start,saved);
            *proved=tower_cartier(c,t,l);
        }
        return 0;
    }
    for(int i=0,k=0;i<n;i++) {
        qp_set(t+i,z());
        for(int j=0;j<count[i];j++) {
            t[i].c[j]=y[k++];
            if(!isint(t[i].c[j],0)) t[i].d=j;
        }
    }
    return reduce(t,n,l)?expression(c,t,l):0;
}
/* A rational differential may be shorter in U=R(x)*y_top than in
   the full field. Test A/B = P(U) delta(U)/Q(U) by coefficient matching
   in the original ring. A monic equation with nonzero leading norm
   gives nonconstant U. Also allow chains G_i=a(x)+b(x)*y_(i-1):
   were y_top rational, descent would make y_1 rational, impossible
   for a nonconstant square-free first radicand. */
static bool variable(const Tower *c) {
    if(c->smooth) return true;
    const QPoly *p=c->layer[0].g;
    if(!p->d || !squarefree_mod(p->c,p->d)) return false;
    for(int i=1;i<c->depth;i++) {
        int j=c->layer[i-1].step;
        const Layer *l=c->layer+i;
        if(qp_zero(l->g+j)) return false;
        for(int k=1;k<l->step;k++) if(k!=j && !qp_zero(l->g+k)) return false;
    }
    return true;
}
/* All chart trials below own an extra vector after b. It held H
   while scaling the input and may now be reused across attempts. */
static E pullback(const Tower *c,const QPoly *a,QPoly *b,E factor,int d) {
    int n=c->n,s=c->layer[c->depth-1].step,m=2*d+1;
    QPoly *v=vector(2*n);
    if(!v) return 0;
    QPoly *u=b+n;
    reset(u,n);
    /* Once p=B*delta(U) is formed, reuse delta(U) for A*U^k. */
    QPoly *p=v+n,*q=v;
    if(factor==c->x) { u[s].c[1]=one(); u[s].d=1; }
    else if(isint(factor,1)) qp_set(u+s,one());
    else {
        QFrac frac;
        if(!qf_read(factor,c->x,&frac) || frac.q.d || qp_zero(&frac.p)) return 0;
        u[s]=frac.p;
    }
    if(!deriv(c,c->depth,v,u) || !plus_product(c,c->depth,p,b,v)) return 0;
    memcpy(q,a,n*sizeof *a);
    int w=max2(weight(c,p,n),weight(c,q,n))+d*weight(c,u,n);
    if(w/n>ROOT_DEG) return 0;
    /* At basis element i the x-degree is at most (w-wt[i])/n. */
    int *row=scratch_try((n+1)*sizeof *row);
    if(!row) return 0;
    for(int i=0;i<n;i++)
        row[i+1]=row[i]+(w<c->wt[i]?0:1+(w-c->wt[i])/n);
    E (*mat)[m+1]=scratch_try((size_t)row[n]*(m+1)*sizeof(E));
    if(!mat) return 0;
    for(int k=0;k<=d;k++) {
        for(int i=0;i<n;i++) {
            int len=row[i+1]-row[i];
            if(!len && qp_zero(p+i) && qp_zero(q+i)) continue;
            if(p[i].d>=len || q[i].d>=len) return 0;
            for(int j=0;j<=p[i].d;j++) mat[row[i]+j][k]=p[i].c[j];
            for(int j=0;j<=q[i].d;j++)
                mat[row[i]+j][k?d+k:m]=k?neg(q[i].c[j]):q[i].c[j];
        }
        if(k<d && (!product(c,c->depth,p,u) || !product(c,c->depth,q,u))) return 0;
    }
    int rows=0;
    for(int i=0;i<row[n];i++) for(int j=0;j<=m;j++)
        if(mat[i][j] && !isint(mat[i][j],0)) {
            if(rows!=i) memcpy(mat[rows],mat[i],sizeof *mat);
            rows++; break;
        }
    /* Fix one nonzero denominator coefficient. Try the constant first
       and then powers with a pole at U=0. */
    for(int fix=0;fix<=d;fix++) {
        E coeff[10];
        if(fix) for(int i=0;i<rows;i++) {
            E a=mat[i][m],b=mat[i][d+fix];
            mat[i][m]=b?neg(b):0;
            mat[i][d+fix]=a?neg(a):0;
        }
        int status=system_status(&mat[0][0],rows,m,coeff);
        if(status==1) {
            E t=var('#'),num=z(),den=z();
            for(int k=d;k>=0;k--) {
                num=add(mul(num,t),coeff[k]);
                den=add(mul(den,t),k==fix?one():coeff[d+(k?k:fix)]);
            }
            if(isint(den,0)) return 0;
            E y=risch_base(divide(num,den),t);
            E root=power(c->layer[c->depth-1].radicand,rat(1,c->layer[c->depth-1].m));
            return y?subst(y,t,mul(factor,root)):0;
        }
        if(fix) for(int i=0;i<rows;i++) {
            E a=mat[i][m],b=mat[i][d+fix];
            mat[i][m]=b?neg(b):0;
            mat[i][d+fix]=a?neg(a):0;
        }
    }
    return 0;
}
static void factors(const Tower *c,E f,E *r,int *size) {
    if(*size>=5 || op(f)<ADD) return;
    E a=left(f),b=right(f),g=c->layer[c->depth-1].radicand;
    if(f==g) return;
    if(op(f)==MUL) {
        E v=depends(a,g)?b:depends(b,g)?a:0;
        if(v && depends(v,c->x) && !depends(v,g)) {
            int k=0;
            while(k<*size && r[k]!=v) k++;
            if(k==*size) r[(*size)++]=v;
        }
    }
    factors(c,a,r,size);
    if(b) factors(c,b,r,size);
}
static E rational_chart(const Tower *c,E f,const QPoly *a,QPoly *b) {
    /* H may cancel an entire denominator such as U^m-1=Y, even
       though the rational differential in U has finite poles. */
    bool cancelled=empty(b+1,c->n-1);
    if((cancelled && (op(f)!=DIV || !height_of(c,c->depth,right(f)))) ||
       !variable(c)) return 0;
    int size=cancelled?1:2;
    E r[5]={one(),c->x};
    if(!cancelled) factors(c,f,r,&size);
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    for(int d=2;d<=4;d+=2) for(int j=0;j<size;j++) {
        E ans=pullback(c,a,b,r[j],d);
        scratch_release(mem);
        if(ans) return ans;
        rewind_pool(saved);
    }
    return 0;
}
/* Fit a = c*p + d*q over Q. Use at most two pivot rows and then
   verify every coefficient. This avoids allocating (degree+1)*N rows.
   A missing second pivot just means the first generator suffices. */
static bool span(const QPoly *a,const QPoly *p,const QPoly *q,int n,E *r,E *s) {
    E pa=0,pb=0,rhs=0;
    bool full=false;
    for(int i=0;i<n && !full;i++) {
        int m=max2(p[i].d,q?q[i].d:0);
        for(int j=0;j<=m;j++) {
            E x=qp_at(p+i,j),y=q?qp_at(q+i,j):z();
            if(isint(x,0) && isint(y,0)) continue;
            E b=qp_at(a+i,j);
            if(!pa) {
                /* Repeated clearing of nested denominators can leave
                   the entire pivot row scaled by a large integer.
                   Normalize before forming products in Cramer's rule. */
                pa=x; pb=y; rhs=b;
                if(q && !isint(x,0) && den(x)==1 && den(y)==1 && den(b)==1) {
                    E u=divide(y,x),v=divide(b,x);
                    if(op(u)==NUM && op(v)==NUM) { pa=one(); pb=u; rhs=v; }
                }
                continue;
            }
            if(!q) break;
            E det=sub(mul(pa,y),mul(pb,x));
            if(op(det)!=NUM) return false;
            if(isint(det,0)) continue;
            *r=divide(sub(mul(rhs,y),mul(pb,b)),det);
            *s=divide(sub(mul(pa,b),mul(x,rhs)),det);
            full=true;
            break;
        }
    }
    if(!pa) return false;
    if(!full) {
        bool first=!isint(pa,0);
        *r=first?divide(rhs,pa):z();
        *s=first?z():divide(rhs,pb);
    }
    if(op(*r)!=NUM || op(*s)!=NUM) return false;
    for(int i=0;i<n;i++) {
        QPoly v;
        qp_set(&v,z());
        if(!qp_addmul(&v,p+i,0,*r) || (q && !qp_addmul(&v,q+i,0,*s)) ||
           !same_vector(a+i,&v,1)) return false;
    }
    return true;
}
static bool polynomial_at(const Tower *c,int h,E f,QPoly *p,QPoly *t) {
    int n=rank_at(c,h);
    reset(t,n);
    if(!read(c,h,f,p,t) || !empty(t+1,n-1) || t->d || qp_zero(t)) return false;
    E k=divide(one(),t->c[0]);
    for(int j=0;j<n;j++) if(!qp_scale(p+j,k)) return false;
    return true;
}
static bool polynomial(const Tower *c,E f,QPoly *p,QPoly *t) {
    return polynomial_at(c,c->depth,f,p,t);
}
static E logabs(E t) { return cas_log_abs(t); }
static bool fixed_nonnegative(E a) {
    if(op(a)==NUM) return num(a)>=0;
    if(op(a)==SQRT) return true;
    if(op(a)==POW && op(right(a))==NUM)
        return !(den(right(a))%2) || !(num(right(a))%2);
    return (op(a)==ADD || op(a)==MUL) && fixed_nonnegative(left(a)) &&
           fixed_nonnegative(right(a));
}
static bool positive_at(const Tower *c,const QPoly *q,E t) {
    for(int i=0;i<c->depth;i++) {
        const Layer *l=c->layer+i;
        if(!positive(l->g,l->step,t)) return false;
    }
    return positive(q,c->n,t);
}
/* Prove Q>0 at every real zero of the polynomial P without
   evaluating algebraic roots. The Sturm index of P' a / P is the
   sum of signs of a at distinct roots. It agrees with the index
   for a² exactly when a is nonnegative there. Induct up the tower:
   all coefficients of each radicand must be nonnegative and
   their sum must be positive at every root. */
static int positive_on_zeros(const Tower *c,const QPoly *p,const QPoly *q,QPoly *work) {
    int roots;
    if(!qp_deriv(work,p) || !qp_variation(p,work,&roots) || roots<0) return -1;
    if(!roots) return 0;
    QPoly *v=work+1;
    for(int j=0;j<=c->depth;j++) {
        const QPoly *g=j==c->depth?q:c->layer[j].g;
        bool strict=false;
        for(int i=0;i<rank_at(c,j);i++) if(!qp_zero(g+i)) {
            if(!g[i].d) {
                if(num(g[i].c[0])<0) return -1;
                strict=true;
                continue;
            }
            int signs,nonzero,save=mark();
            if(!qp_mul(v,work,g+i) || !qp_divrem(v,p,NULL) ||
               !qp_variation(p,v,&signs)) return -1;
            if(signs==roots) strict=true;
            else if(signs<0 || !qp_mul(v,v,g+i) || !qp_divrem(v,p,NULL) ||
                    !qp_variation(p,v,&nonzero) || nonzero!=signs) return -1;
            rewind_pool(save);
        }
        if(!strict) {
            /* Different coefficients can vanish at different roots. */
            int count;
            qp_set(v,z());
            for(int i=0;i<rank_at(c,j);i++)
                if(!qp_addmul(v,g+i,0,one())) return -1;
            if(!qp_mul(v,work,v) || !qp_divrem(v,p,NULL) ||
               !qp_variation(p,v,&count) || count!=roots) return -1;
        }
    }
    return 1;
}
/* A continuous angle with derivative (x Q' - Q)/(x^2+Q^2)
   when Q(0)>0. If Q can change sign, the half-angle chart has
   its cut on the negative Q axis, which the curve cannot meet. */
static E half_angle(E x,E q) {
    E r=unary(SQRT,add(power(x,integer(2)),power(q,integer(2))));
    return mul(integer(-2),unary(ATAN,divide(x,add(q,r))));
}
static E centered_angle(E x,E q) {
    if(fixed_nonnegative(q)) return neg(unary(ATAN,divide(x,q)));
    return half_angle(x,q);
}
/* Two logarithmic differentials with polynomial arguments P,Q.
   For a split denominator P*Q fit Q dP and P dQ. For P² +/- Q²
   fit the radial and angular parts P dP +/- Q dQ, P dQ - Q dP.
   Never divide in the extension. Compare after clearing the common
   denominator, which is known nonzero wherever f is defined. */
static E pair_chart(const Tower *c,const QPoly *a,QPoly *b,E u,E v,int k,bool cleared) {
    int n=c->n,h=c->depth;
    /* For a unit first coordinate, delta(P) is identically zero.
       Reuse its slot for Q delta(Q) once D = 1 +/- Q^2 is formed. */
    bool unit=k!=MUL && isint(u,1);
    QPoly *p=vector(n*(unit?3:4));
    if(!p) return 0;
    QPoly *q=p+n,*dp=unit?p:q+n,*dq=unit?q+n:dp+n,*d=b+n;
    /* After forming P*Q the split case no longer needs P or Q. */
    QPoly *s=q,*t=p;
    if(!polynomial(c,u,p,d) || !polynomial(c,v,q,d) ||
       (!unit && !deriv(c,h,dp,p)) || !deriv(c,h,dq,q)) return 0;
    reset(d,n);
    if(k==MUL) {
        if(!plus_product(c,h,d,p,q) || !product(c,h,s,dp) ||
           !product(c,h,t,dq)) return 0;
    } else if(unit) {
        s=dp;
        t=dq;
        if(!cleared) {
            if(!plus_product(c,h,d,q,q)) return 0;
            if(k==SUB) for(int i=0;i<n;i++) if(!qp_scale(d+i,integer(-1))) return 0;
            if(!qp_addmul(d,p,0,one())) return 0;
        }
        reset(s,n);
        if(!plus_product(c,h,s,q,dq)) return 0;
        if(k==SUB) for(int i=0;i<n;i++) if(!qp_scale(s+i,integer(-1))) return 0;
    } else {
        s=vector((cleared?1:2)*n);
        if(!s) return 0;
        t=cleared?d:s+n;
        if((!cleared && !plus_product(c,h,d,p,p)) || !plus_product(c,h,s,p,dp) ||
           !plus_product(c,h,t,p,dq)) return 0;
        for(int i=0;i<n;i++) if(!qp_scale(dp+i,integer(-1))) return 0;
        if(!plus_product(c,h,t,q,dp)) return 0;
        memcpy(dp,q,n*sizeof *q);
        if(k==SUB) for(int i=0;i<n;i++) if(!qp_scale(q+i,integer(-1))) return 0;
        if(!cleared && !plus_product(c,h,d,q,dp)) return 0;
        if(!plus_product(c,h,s,q,dq)) return 0;
    }
    E r,w,factor;
    /* B = factor * D: verify directly against A, before both
       sides acquire the same potentially high-degree polynomial. */
    if(!cleared && span(b,d,NULL,n,&factor,&w) && !isint(factor,0)) {
        if(!span(a,s,t,n,&r,&w)) return 0;
        r=divide(r,factor);
        w=divide(w,factor);
        if(op(r)!=NUM || op(w)!=NUM) return 0;
    } else {
        /* With unit P, Q is dead once Q delta(Q) is formed. */
        QPoly *work=unit?q:NULL;
        if((!cleared && !product_using(c,h,d,a,work)) || !product_using(c,h,s,b,work) ||
           !product_using(c,h,t,b,work) || !span(cleared?a:d,s,t,n,&r,&w)) return 0;
    }
    if(k==MUL) return add(mul(r,logabs(u)),mul(w,logabs(v)));
    E base=isint(r,0)?z():mul(mul(r,rat(1,2)),
        logabs(binary(k,power(u,integer(2)),power(v,integer(2)))));
    if(isint(w,0)) return base;
    if(k==SUB) return add(base,mul(mul(w,rat(1,2)),logabs(divide(add(u,v),sub(u,v)))));
    /* A rational denominator is nonzero off isolated points. In an
       integral extension the same holds for each nonzero field element. */
    if(u==c->x && positive_at(c,q,z())) return add(base,mul(w,centered_angle(u,v)));
    if(unit || (!empty(p,n) && (c->smooth || empty(p+1,n-1)))) return cas_add_mul(base,w,unary(ATAN,divide(v,u)));
    if(!empty(q,n) && (c->smooth || empty(q+1,n-1))) return cas_sub_mul(base,w,unary(ATAN,divide(u,v)));
    return 0;
}
static E exact_power(const Tower *c,const QPoly *a,QPoly *b,E u,int e) {
    int n=c->n,h=c->depth;
    QPoly *p=vector(n);
    if(!p) return 0;
    QPoly *v=b+n;
    E r,w;
    if(!polynomial(c,u,p,v)) return 0;
    reset(v,n);
    if(!deriv(c,h,v,p) || !product(c,h,v,b)) return 0;
    for(int j=0;j<e;j++) if(!product(c,h,v,p)) return 0;
    if(!span(a,v,NULL,n,&r,&w)) return 0;
    E k=divide(r,integer(e+1));
    return op(k)==NUM?mul(k,cas_pow_int(u,e+1)):0;
}
enum { CHARTS=6 };
typedef struct {
    E denom[CHARTS],powers[CHARTS];
    int nd,np;
} Chart;
static void candidates(E f,bool inverse,Chart *l) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==MUL || k==DIV || k==NEG || (!inverse && (k==ADD || k==SUB))) {
        candidates(a,inverse,l);
        if(b) candidates(b,inverse!=(k==DIV),l);
        return;
    }
    if(k==POW && cas_exact_den(b)==1) {
        if(!inverse && num(b)>=2 && num(b)<=12 && l->np<CHARTS &&
           (op(a)==ADD || op(a)==SUB)) l->powers[l->np++]=f;
        if((num(b)<0)!=inverse) candidates(a,true,l);
    }
    if(inverse && (k==ADD || k==SUB) && l->nd<CHARTS) {
        for(int j=0;j<l->nd;j++) if(l->denom[j]==f) return;
        l->denom[l->nd++]=f;
    }
}
static E square_arg(const Tower *c,E a) {
    if(isint(a,1)) return a;
    if(op(a)==POW && isint(right(a),2)) return left(a);
    /* Squaring a radical may simplify it to its radicand or to a
       smaller extension. Only use roots present in this tower. */
    for(int i=c->depth-1;i>=0;i--) {
        const Layer *l=c->layer+i;
        E g=l->radicand;
        if(a==g && l->m%2==0) return unary(SQRT,g);
        if(left(a)==g && (op(a)==SQRT || (op(a)==POW && op(right(a))==NUM))) {
            int p=op(a)==SQRT?1:num(right(a)),d=op(a)==SQRT?2:den(right(a));
            if(p>0 && d<=DEGREE && ((int64_t)l->m*p)%(2*d)==0)
                return power(g,rat(p,2*d));
        }
    }
    return 0;
}
static E short_chart(const Tower *c,E f,const QPoly *a,QPoly *b) {
    Chart l={0};
    candidates(f,false,&l);
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    for(int i=0;i<l.np;i++) {
        E y=exact_power(c,a,b,left(l.powers[i]),num(right(l.powers[i])));
        scratch_release(mem);
        if(y) return y;
        rewind_pool(saved);
    }
    for(int i=0;i<l.nd;i++) {
        E d=l.denom[i],u=square_arg(c,left(d)),v=square_arg(c,right(d));
        int sign=op(d);
        /* A typed A²+B+C has a different parse tree from A²+(B+C).
           Regroup the last two terms if they make a known square. */
        E head=left(d);
        if((!u || !v) && (op(head)==ADD || op(head)==SUB)) {
            E lead=square_arg(c,left(head));
            if(lead) {
                E rest=binary(op(head)==sign?ADD:SUB,right(head),right(d));
                E tail=square_arg(c,rest);
                if(tail) { u=lead; v=tail; sign=op(head); }
            }
        }
        saved=mark();
        for(int j=-1;j<=i;j++) {
            if(j<0 && (!u || !v)) continue;
            E y=j<0?pair_chart(c,a,b,u,v,sign,false):pair_chart(c,a,b,d,j==i?one():l.denom[j],MUL,false);
            scratch_release(mem);
            if(y) return y;
            rewind_pool(saved);
        }
    }
    return 0;
}
/* Save two field coordinates in the expired product buffer. */
static void keep_pair(int save,int n,QPoly *a,QPoly *b,QPoly *h) {
    if(mark()>save+64) {
        /* h may start at an odd QPoly stride on a 64-bit host. */
        _Static_assert(sizeof(QPoly)>=2*sizeof(CasRange)+_Alignof(CasRange)-1,
                       "range workspace");
        size_t skip=_Alignof(QPoly)%_Alignof(CasRange)
            ? (-(uintptr_t)h)%_Alignof(CasRange):0;
        CasRange *keep=(void *)((unsigned char *)h+skip);
        for(int i=0;i<n;i++) {
            keep[i]=(CasRange){a[i].c,a[i].d+1};
            keep[n+i]=(CasRange){b[i].c,b[i].d+1};
        }
        cas_retain_ranges(save,keep,2*n);
        reset(h,n);
    }
}
/* Write H*f=a/b without adjoining any inverses. */
static bool scaled_mask(const Tower *c,E f,QPoly *a,QPoly *b,QPoly *h,int *mask) {
    int n=c->n,save=mark();
    /* Until the input has been read, H's slot can serve as the
       temporary destination of each exact ring product. */
    if(!read_using(c,c->depth,f,a,b,h)) return false;
    reset(h,n);
    keep_pair(save,n,a,b,h);
    /* Cancel a multivariate monomial in the denominator against H
       before descending. This also handles a full product of chain
       denominators without creating any resultant. */
    int shift=0;
    for(int i=0;i<c->depth;i++) {
        const Layer *l=c->layer+i;
        int d=l->m-1;
        for(int j=0;j<n && d;j++) if(!qp_zero(b+j) && (j/l->step)%l->m<d)
            d=(j/l->step)%l->m;
        shift+=d*l->step;
        if(mask && d) *mask|=1<<i;
    }
    if(shift) {
        memmove(b,b+shift,(n-shift)*sizeof *b);
        reset(b+n-shift,shift);
    }
    qp_set(h+n-1-shift,one());
    return product(c,c->depth,a,h);
}
static bool scaled(const Tower *c,E f,QPoly *a,QPoly *b,QPoly *h) {
    return scaled_mask(c,f,a,b,h,NULL);
}
bool rad_discover(Tower *c,E f) { return discover(c,f); }
bool rad_nested(const Tower *c) {
    for(int i=1;i<c->depth;i++)
        if(height_of(c,i,c->layer[i].radicand)) return true;
    return false;
}
bool rad_branch(const Tower *c) { return branch(c); }
bool rad_branch_at(const Tower *c,E t) {
    int mem=scratch_mark();
    Range *basis=scratch_try(c->layer[c->depth-1].step*sizeof *basis);
    bool ok=basis && branch_at(c,t,basis);
    scratch_release(mem);
    return ok;
}
QPoly *rad_vector(int n) { return vector(n); }
void rad_reset(QPoly *r,int n) { reset(r,n); }
int rad_weight(const Tower *c,const QPoly *v) { return weight(c,v,c->n); }
bool rad_delta(const Tower *c,QPoly *r,const QPoly *v) {
    return deriv(c,c->depth,r,v);
}
bool rad_add_product(const Tower *c,QPoly *v,const QPoly *a,const QPoly *b) {
    return plus_product(c,c->depth,v,a,b);
}
/* Read either f or H*f, leaving one common monic denominator in x. */
bool rad_read(const Tower *c,E f,bool times_h,QPoly *a,QPoly *den) {
    int mem=scratch_mark(),n=c->n;
    QPoly *b=vector(times_h?2*n:n);
    if(!b || !(times_h?scaled(c,f,a,b,b+n):read(c,c->depth,f,a,b)) ||
       !descend(c,c->depth,a,b) || !reduce(a,n,b)) return false;
    *den=*b;
    scratch_release(mem);
    return true;
}
E rad_expression(const Tower *c,QPoly *a,QPoly *b) {
    return reduce(a,c->n,b)?expression(c,a,b):0;
}
/* A sum of dP/P terms can have a huge common denominator even when
   every individual numerator is small. Verify H*A = r*delta(P)
   directly in the extension, before multiplying by any P. Also
   covers higher powers in A/P^k. No cancellation of a guessed pole. */
static E direct_quotient(const Tower *c,E f) {
    E d=right(f);
    if(op(f)!=DIV || (op(d)!=ADD && op(d)!=SUB && op(d)!=POW && op(d)!=SQRT)) return 0;
    int n=c->n,h=c->depth;
    QPoly *a=vector(n*4);
    if(!a) return 0;
    QPoly *b=a+n,*p=b+n,*dp=p+n;
    if(!scaled(c,left(f),a,b,p)) return 0;
    int m=1;
    if(op(d)==POW && cas_exact_den(right(d))==1 &&
       num(right(d))>1 && num(right(d))<=ROOT_DEG) {
        m=num(right(d)); d=left(d);
    }
    reset(p,n);
    if(!polynomial(c,d,p,dp)) return 0;
    reset(dp,n);
    E r,w;
    if(!deriv(c,h,dp,p) || !product(c,h,dp,b) ||
       !span(a,dp,NULL,n,&r,&w)) return 0;
    return m==1?mul(r,logabs(d)):divide(r,mul(integer(1-m),cas_pow_int(d,m-1)));
}
extern E risch_factored_pullback(E f,E x);
static E direct_sum(const Tower *c,E f,int depth) {
    if(!depth) return 0;
    int k=op(f);
    tick();
    if(k==ADD || k==SUB) {
        E l=direct_sum(c,left(f),depth-1);
        if(!l) return 0;
        E r=direct_sum(c,right(f),depth-1);
        return r?binary(k,l,r):0;
    }
    if(k==NEG || (k==MUL && op(left(f))==NUM)) {
        E v=direct_sum(c,k==NEG?left(f):right(f),depth-1);
        return v?(k==NEG?neg(v):mul(left(f),v)):0;
    }
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E y=direct_quotient(c,f);
    scratch_release(mem);
    if(!y && (k==MUL || k==DIV)) {
        rewind_pool(saved);
        y=risch_factored_pullback(f,c->x);
        if(!y) {
            int n=c->n;
            QPoly *a=vector(3*n);
            if(a && scaled(c,f,a,a+n,a+2*n)) y=short_chart(c,f,a,a+n);
            scratch_release(mem);
        }
    }
    return retain_expr(saved,y);
}
/* Work with homogeneous denominator forms before expanding in the
   radical basis. D(P,Q)=P^d D(1,U) with U=Q/P. Reconstruct only
   literal monomials (including powers shortened by the parser). */
typedef struct { E p,q,p2,q2,t,charge; bool centered,strict,vertical,orbit; } ChartPair;
/* Powers of a radical can be shortened to the radicand itself,
   to a smaller root, or to a nonintegral power. Recognize only
   integer multiples of the original exponent in the same tower. */
static int root_degree(E f,E root) {
    E v=right(root);
    int n=op(root)==SQRT?2:op(root)==POW && cas_exact_num(v)==1?den(v):0;
    if(n<2 || n>DEGREE) return 0;
    if(f==left(root)) return n;
    if(left(f)!=left(root)) return 0;
    if(op(f)==SQRT) return n%2?0:n/2;
    if(op(f)!=POW) return 0;
    E e=right(f);
    return cas_exact_num(e)>0 && num(e)<=ROOT_DEG && !(n%den(e))?n/den(e)*num(e):0;
}
static int homogeneous(E f,const ChartPair *g,E *value) {
    tick();
    bool affine=isint(g->p,1);
    if(affine && op(f)==NUM) { *value=f; return 0; }
    if(f==g->p || f==g->q) {
        *value=f==g->p?one():g->t;
        return 1;
    }
    if(f==g->p2 || f==g->q2) {
        *value=f==g->p2?one():power(g->t,integer(2));
        return 2;
    }
    if(g->strict) {
        /* (R^i)^j can likewise be stored as R^(i*j). */
        if(op(g->p)==POW && op(f)==POW && left(f)==left(g->p)) {
            E a=right(g->p),b=right(f);
            if(cas_exact_den(a)==1 && cas_exact_den(b)==1 && num(a)>1 &&
               num(b)>0 && num(b)%num(a)==0 && num(b)/num(a)<=ROOT_DEG) {
                *value=one();
                return num(b)/num(a);
            }
        }
        int n=root_degree(f,g->q);
        if(n && n<=ROOT_DEG) { *value=cas_pow_int(g->t,n); return n; }
    }
    int k=op(f);
    if(k==NUM) { *value=f; return 0; }
    if(k<ADD || k>NEG) return -1;
    E a,b;
    int u=homogeneous(left(f),g,&a);
    if(u<0) return -1;
    if(k==NEG) { *value=neg(a); return u; }
    if(k==POW) {
        b=right(f);
        if(cas_exact_den(b)!=1 || num(b)<1 || num(b)>ROOT_DEG) return -1;
        *value=power(a,b);
        return u*num(b)<=ROOT_DEG?u*num(b):-1;
    }
    int v=homogeneous(right(f),g,&b);
    if(v<0 || (k==DIV && v) || ((k==ADD || k==SUB) && u!=v && !affine)) return -1;
    *value=binary(k,a,b);
    return k==MUL?u+v:max2(u,v);
}
/* Return P^k f(Q/P) without expanding powers of sums. Removing
   matching P factors before substitution preserves ordinary points
   where P=0, e.g. t/(1+t^2) becomes PQ/(P^2+Q^2). */
static int lift_poly(E f,const ChartPair *g,E *v) {
    tick();
    if(f==g->t) { *v=g->q; return 1; }
    if(!depends(f,g->t)) { *v=f; return 0; }
    E a,b,r=right(f);
    int k=op(f);
    if(k<ADD || k>NEG) return -1;
    int m=lift_poly(left(f),g,&a);
    if(m<0) return -1;
    if(k==NEG) { *v=neg(a); return m; }
    if(k==POW) {
        if(cas_exact_den(r)!=1 || num(r)<=0 || num(r)>ROOT_DEG ||
           m*num(r)>ROOT_DEG) return -1;
        *v=power(a,r);
        return m*num(r);
    }
    int n=lift_poly(r,g,&b);
    if(n<0 || (k==DIV && n)) return -1;
    if(k==ADD || k==SUB) {
        if(m<n) a=mul(a,cas_pow_int(g->p,n-m));
        if(m>n) b=mul(b,cas_pow_int(g->p,m-n));
    }
    *v=binary(k,a,b);
    return k==MUL?m+n:max2(m,n);
}
extern E cas_simple_terms710(E);
static E restore_ratio(E f,ChartPair *g,E scale) {
    if(!depends(f,g->t)) return f;
    tick();
    E a=left(f),b=right(f),u,v;
    int k=op(f);
    if(k==DIV) {
        int m=lift_poly(a,g,&u),n=lift_poly(b,g,&v);
        if(m>=0 && n>=0) {
            if(g->strict && g->centered && m>n) return 0;
            if(m<n) u=mul(u,cas_pow_int(g->p,n-m));
            if(m>n) v=mul(v,cas_pow_int(g->p,m-n));
            return divide(u,v);
        }
    }
    if(g->strict && g->centered) {
        /* With either Q positive wherever P vanishes or P everywhere
           nonnegative, select a pole-free half-angle for atan(a Q/P+b).
           Combined logarithms likewise need the quotient lifted as
           a whole so artificial powers of P cancel at the crossing. */
        if(k==ATAN && lift_poly(a,g,&u)==1) {
            if(g->vertical) return neg(half_angle(u,g->p));
            /* Each nonreal conjugate pair is represented by its
               upper-half-plane root. The affine argument (t-u)/v
               then has positive slope because v is strictly positive. */
            if(g->orbit) return half_angle(g->p,u);
            E slope=diff(a,g->t);
            int sign=cas_strict_sign(slope);
            /* Real factors of t^n +/- a introduce a sine of a rational
               multiple of pi. Prove its sign in the open upper half. */
            if(!sign && op(slope)==DIV) {
                E bot=right(slope),v=op(bot)==MUL?right(bot):bot;
                E turn=op(v)==SIN?cas_pi_turns(left(v)):0;
                if(cas_exact_num(turn)>0 && num(turn)<den(turn))
                    sign=cas_strict_sign(left(slope))*(v==bot?1:cas_strict_sign(left(bot)));
            }
            if(sign) {
                E v=sign<0?neg(u):u;
                E y=half_angle(g->p,v);
                return sign<0?neg(y):y;
            }
        }
        if(k==LOG) {
            /* A split rational primitive can emit separate logs.
               Lifting a degree-j polynomial drops j log|P|. Reject
               unless the weighted total of the dropped logs is zero. */
            int j=lift_poly(op(a)==ABS?left(a):a,g,&u);
            if(j>=0) {
                g->charge=cas_add_mul(g->charge,scale,integer(j));
                return logabs(u);
            }
        }
        if(k==LOG || k==ABS || k==NEG) {
            u=restore_ratio(a,g,k==NEG?neg(scale):scale);
            return u?unary(k,u):0;
        }
        if(k==DIV && !depends(b,g->t)) {
            u=restore_ratio(a,g,divide(scale,b));
            return u?divide(u,b):0;
        }
        if(k==MUL) {
            if(depends(a,g->t)) { E t=a; a=b; b=t; }
            if(depends(a,g->t)) return 0;
            /* Cancel paired logarithmic degrees before distributing
               a shared algebraic multiplier across the whole orbit. */
            E before=g->charge;
            g->charge=z();
            u=restore_ratio(b,g,one());
            if(!u) return 0;
            g->charge=cas_add_mul(before,mul(scale,a),cas_simple_terms710(g->charge));
            return mul(a,u);
        }
        if(k==ADD || k==SUB) {
            u=restore_ratio(a,g,scale);
            v=restore_ratio(b,g,k==SUB?neg(scale):scale);
            return u && v?binary(k,u,v):0;
        }
        return 0;
    }
    if(k==ATAN && g->centered) {
        E scale=a==g->t?one():op(a)==MUL && left(a)==g->t?right(a):
            op(a)==MUL && right(a)==g->t?left(a):0;
        int sign;
        if(scale && cas_cut_square(scale,&sign) && sign>0)
            return centered_angle(g->p,mul(g->q,scale));
    }
    if(k==ADD || k==SUB || k==MUL)
        return binary(k,restore_ratio(a,g,scale),restore_ratio(b,g,scale));
    if(k==NEG) return neg(restore_ratio(a,g,scale));
    return subst(f,g->t,divide(g->q,g->p));
}
/* For f=A/D, fit H*A=(P delta(Q)-Q delta(P))*S(P,Q)
   with S homogeneous of degree d-2. The integral is then the pullback
   of the ordinary rational differential S(1,U)/D(1,U) dU. The
   original denominator already excludes singular values of D(1,U).
   This construction requires no division by the derivative of U. */
static E ratio_form(const Tower *c,E f,E a,E b,bool strict) {
    int n=c->n,h=c->depth;
    if((!depends(a,c->x) && (!strict || !isint(a,1))) || !depends(b,c->x) || a==b) return 0;
    if(height_of(c,h,a)>height_of(c,h,b)) {
        E v=a; a=b; b=v;
    }
    ChartPair g={a,b,power(a,integer(2)),power(b,integer(2)),var('#'),z(),false,strict,false,false};
    E deno;
    int d=homogeneous(right(f),&g,&deno);
    if(d<2 || d>ROOT_DEG || isint(deno,0)) return 0;
    /* P-Q divides a difference of like powers. A sum has the
       analogous P+Q factor at odd degree. Use that divisor for the
       chart whenever possible, leaving even sums on the guarded lift. */
    bool pure=strict && d>2 && (op(deno)==SUB || op(deno)==ADD) &&
              isint(left(deno),1) && right(deno)==cas_pow_int(g.t,d);
    E hi=right(deno),lead=one();
    if(op(hi)==MUL) { lead=left(hi);hi=right(hi); }
    bool direct=strict && d>8 && (op(deno)==SUB || op(deno)==ADD) &&
                cas_exact_num(left(deno)) && cas_exact_num(lead) &&
                hi==cas_pow_int(g.t,d);
    if(d>10 && !direct) return 0;
    bool binomial=pure && !direct && (op(deno)==SUB || d%2);
    if(binomial) g.strict=strict=false;
    int m=d-2,shift=0;
    E body=left(f);
    if(direct) {
        /* Pull visible factors P^a Q^b into the univariate coefficient
           vector. Verify the remaining numerator in the extension.
           This uses multiplication only, with no excluded zeros. */
        while(op(body)==MUL && m) {
            E factor;
            int k=homogeneous(right(body),&g,&factor);
            if(k<=0 || k>m) break;
            int j=factor==g.t?1:isint(factor,1)?0:
                op(factor)==POW && left(factor)==g.t && cas_exact_den(right(factor))==1?
                num(right(factor)):-1;
            if(j<0 || j>k) break;
            m-=k; shift+=j; body=left(body);
        }
    }
    CasCheckpoint cp=cas_checkpoint();
    /* Read the numerator before reserving the chart coordinates.
       Reuse the two derivative slots for the alternating product. */
    QPoly *dp=vector(n*3);
    if(!dp) return 0;
    QPoly *dq=dp+n,*zv=dq+n;
    if(!scaled(c,body,dp,dq,zv)) return 0;
    int saved=mark(),mem=scratch_mark(),ph=height_of(c,h,a),np=rank_at(c,ph);
    QPoly *q=vector(2*n);
    if(!q) return 0;
    int coords=scratch_mark();
    QPoly *p=vector(np),*s=q+n;
    if(!p) return 0;
    if(!polynomial_at(c,ph,a,p,zv) || !polynomial(c,b,q,zv) || empty(p,np) ||
       (!c->smooth && !empty(p+1,np-1))) return 0;
    bool pos=false;
    if(strict) {
        /* At a zero of P, D can remain nonzero only if Q is
           nonzero. A sign proof there is enough for the angle cut.
           A strictly positive P needs no change of chart at all. */
        if(op(a)==ADD && fixed_nonnegative(a) &&
           (cas_exact_num(left(a))>0 || cas_exact_num(right(a))>0)) pos=false;
        else if(isint(a,1)) pos=false;
        else if(fixed_nonnegative(b)) pos=true;
        else if(fixed_nonnegative(a)) g.vertical=pos=true;
        else if(!ph && p->d && n>=2) {
            int save=mark(),sign=positive_on_zeros(c,p,q,zv);
            rewind_pool(save);
            if(sign<0) return 0;
            pos=sign!=0;
        } else return 0;
    } else pos=g.p==c->x && positive_at(c,q,z());
    if(!deriv(c,h,s,q) || !lower_product(c,n,s,ph,p,zv)) return 0;
    /* Above ph the scaled derivative gains the product of all
       maximal generator powers, occupying the final np entries. */
    reset(zv,n);
    if(!deriv(c,ph,zv+n-np,p)) return 0;
    for(int i=0;i<n;i++) if(!qp_scale(zv+i,integer(-1))) return 0;
    if(!plus_product(c,h,s,q,zv) || empty(s,n) || !product_using(c,h,s,dq,zv)) return 0;
    E r[ROOT_DEG],unused;
    /* A constant numerator acquires no visible P powers in the unit
       chart. Prove it with one exact span before forming a matrix. */
    if(m && direct && isint(a,1) && span(dp,s,NULL,n,r,&unused)) m=0;
    if(!m) {
        if(!span(dp,s,NULL,n,r,&unused)) {
            /* A quadratic can carry a logarithmic derivative along
               with the angular one. Fit both in the full field. */
            if(!strict || direct) return 0;
            /* Interpolate the three exact coefficients in the
               rational chart. Reuse Q for P² and delta(D), avoiding
               a second recursive read of the whole denominator. */
            E A=subst(deno,g.t,z()),u=subst(deno,g.t,one());
            E B=divide(sub(u,subst(deno,g.t,integer(-1))),integer(2));
            E C=sub(sub(u,B),A);
            reset(zv,n);
            if(!plus_product(c,h,zv,q,q)) return 0;
            for(int i=0;i<n;i++)
                if(!qp_scale(zv+i,C) || !qp_scale(q+i,B)) return 0;
            for(int i=0;i<n;i+=np)
                if(!plus_product(c,ph,zv+i,p,q+i)) return 0;
            reset(q,n);
            if(!plus_product(c,ph,q,p,p)) return 0;
            for(int i=0;i<np;i++) if(!qp_addmul(zv+i,q+i,0,A)) return 0;
            /* P is dead after forming D. Release it before the final
               product may grow the expression pool by another page. */
            scratch_release(coords);
            reset(q,n);
            if(!deriv(c,h,q,zv)) return 0;
            keep_pair(saved,n,s,q,zv);
            if(!product_using(c,h,q,dq,zv) || !span(dp,s,q,n,r,r+1)) return 0;
        } else r[1]=z();
    } else {
        int wp=weight(c,p,np),wq=weight(c,q,n);
        int top=max2(weight(c,s,n)+m*max2(wp,wq),weight(c,dp,n));
        int len=1+top/n;
        if(len>ROOT_DEG+1) return 0;
        size_t bytes=(size_t)n*len*(m+2)*sizeof(E);
        /* If the chart weights differ, a descending triangular
           reduction can avoid a large coefficient matrix. Verify
           actual leading weights and a zero residual throughout. */
        bool triangular=wp!=wq && bytes>scratch_available()/2;
        E (*cols)[m]=triangular?NULL:scratch_try((size_t)n*len*m*sizeof(E));
        if(!cols && !triangular) return 0;
        bool flip=triangular && wp<wq;
        int previous=top+1;
        for(int k=0;k<m+triangular;k++) {
            memcpy(zv,s,n*sizeof *s);
            for(int j=k;j<m;j++) if(!lower_product(c,n,zv,flip?h:ph,flip?q:p,dq)) return 0;
            if(k<m && !lower_product(c,n,s,flip?ph:h,flip?p:q,dq)) return 0;
            if(triangular) {
                int high=weight(c,zv,n);
                if(high<0 || high>=previous) return 0;
                previous=high;
                int i=0;
                while(i<n && (qp_zero(zv+i) || c->wt[i]+n*zv[i].d!=high)) i++;
                if(i>=n) return 0;
                int d=zv[i].d;
                E coeff=divide(qp_at(dp+i,d),zv[i].c[d]);
                if(op(coeff)!=NUM) return 0;
                r[flip?m-k:k]=coeff;
                if(!isint(coeff,0)) {
                    E minus=neg(coeff);
                    for(i=0;i<n;i++) if(!qp_addmul(dp+i,zv+i,0,minus)) return 0;
                }
                continue;
            }
            for(int i=0;i<n;i++) {
                if(zv[i].d>=len) return 0;
                for(int j=0;j<=zv[i].d;j++) cols[i*len+j][k]=zv[i].c[j];
            }
        }
        if(triangular) {
            if(!empty(dp,n)) return 0;
        } else {
            /* The last column and right side already occupy s and dp.
               Move dp into the expired Q, then collect only nonzero
               equations in the three free derivative work vectors. */
            memcpy(q,dp,n*sizeof *q);
            E (*mat)[m+2]=(void *)dp;
            int rows=0;
            for(int i=0;i<n;i++) {
                if(s[i].d>=len || q[i].d>=len) return 0;
                for(int j=0;j<len;j++) {
                    E last=qp_at(s+i,j),rhs=qp_at(q+i,j),*v=cols[i*len+j];
                    int k=m;
                    if(isint(last,0) && isint(rhs,0)) {
                        while(k && (!v[k-1] || isint(v[k-1],0))) k--;
                        if(!k) continue;
                    }
                    if((rows+1)*sizeof *mat>3*n*sizeof *dp && mat==(void *)dp) {
                        /* For an unusually dense fit, grow only when
                           the live rows no longer fit the reused space. */
                        mat=scratch_try(bytes);
                        if(!mat) return 0;
                        memcpy(mat,dp,rows*sizeof *mat);
                    }
                    memcpy(mat[rows],v,m*sizeof(E));
                    mat[rows][m]=last;
                    mat[rows++][m+1]=rhs;
                }
            }
            if(mat==(void *)dp) scratch_release(mem);
            if(system_status(&mat[0][0],rows,m+1,r)!=1) return 0;
        }
    }
    scratch_release(cp.mem);
    cas_retain_many(cp.pool,r,m?m+1:2);
    E radial=!m && !isint(r[1],0)?mul(r[1],logabs(right(f))):z();
    if(!m && isint(r[0],0)) return radial;
    E nume=z(),y=0;
    if(direct) {
        /* The dense rational integrator stops at degree eight.
           a + b*t^d is square-free, and the verified numerator has
           degree at most d-2. Build its proper log trace immediately. */
        E coeff[ROOT_DEG+1];
        coeff[0]=left(deno); coeff[d]=op(deno)==SUB?neg(lead):lead;
        for(int i=1;i<d;i++) coeff[i]=z();
        E poly=list(r,m+1);
        for(int i=0;i<shift;i++) poly=cons(z(),poly);
        E den=list(coeff,d+1);
        if(pos) {
            extern E cas_orbit621(E,E,int,E);
            g.orbit=true;
            y=cas_orbit621(poly,den,d,g.t);
            if(!y || contains_kind(y,REAL)) return 0;
        } else y=root_log_sum(poly,den,g.t);
    } else if(binomial) {
        /* Use T=Q/(P+eQ) when P+eQ divides P^d+eQ^d. This
           coordinate has no artificial pole or atan jump at P=0.
           P/(P+eQ)=1-eT, and dT=(P dQ-Q dP)/(P+eQ)^2. */
        int k=op(deno);
        E v=binary(k==ADD?SUB:ADD,one(),g.t);
        deno=binary(k,cas_pow_int(v,d),cas_pow_int(g.t,d));
        for(int i=0;i<=m;i++) if(!isint(r[i],0))
            nume=cas_add_mul(nume,r[i],mul(cas_pow_int(v,m-i),cas_pow_int(g.t,i)));
        g.p=binary(k,a,b);
    } else for(int i=m;i>=0;i--) nume=add(mul(nume,g.t),r[i]);
    if(!y) y=risch_base(divide(nume,deno),g.t);
    g.centered=pos && (strict || g.p==c->x);
    if(g.strict && g.centered && op(y)==ROOTSUM) {
        extern E cas_explicit620(E);
        y=cas_explicit620(y);
    }
    if(y) y=restore_ratio(y,&g,one());
    /* On a direct orbit the sum of the finite residues is zero:
       N(t)/(a + b*t^d) is O(t^-2) at infinity. Each real linear or
       monic quadratic lift drops its share of exactly this term. */
    return y && (direct || isint(cas_simple_terms710(g.charge),0))?add(radial,y):0;
}
static E strip_scale(E f) {
    if(op(f)==NEG) f=left(f);
    return op(f)==MUL && op(left(f))==NUM?right(f):f;
}
/* For a mixed binary form a P² + b P Q + c Q² the individual
   squares need not survive simplification. The mixed term still
   supplies both chart coordinates. It is only a candidate: verify
   the full homogeneous denominator and every numerator coefficient
   before accepting a rational pullback. */
static E mixed_product(E f) {
    int k=op(f);
    tick();
    if(k==ADD || k==SUB) {
        E p=mixed_product(left(f));
        return p?p:mixed_product(right(f));
    }
    E p=strip_scale(f);
    return op(p)==MUL && op(left(p))!=NUM && op(right(p))!=NUM?p:0;
}
/* A mixed monomial may be P^i Q^j instead of P Q. Undo an
   integer power or the shortening of the outer radical. The
   homogeneous test still checks the entire denominator. */
static E root_coordinate(E f,const Tower *c) {
    const Layer *l=c->layer+c->depth-1;
    E a=left(f),b=right(f);
    if(f==l->radicand || ((op(f)==POW || op(f)==SQRT) && a==l->radicand))
        return power(l->radicand,rat(1,l->m));
    return op(f)==POW && cas_exact_den(b)==1 && num(b)>1 && num(b)<=ROOT_DEG?a:f;
}
static E ratio_trials(const Tower *c,E f) {
    if(op(f)!=DIV) return 0;
    E d=right(f),terms[3]={d,0,0};
    if(op(d)==MUL) { terms[1]=left(d); terms[2]=right(d); }
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E base=op(d)==POW?left(d):d;
    if(op(base)==ADD || op(base)==SUB) {
        /* Pure powers supply their own chart coordinates. In
           particular Q^m may be the whole outer radicand. */
        E root=c->layer[c->depth-1].radicand;
        E l=left(base),r=right(base);
        E p=((l==root && op(r)==POW && cas_exact_num(right(r))>=3) ||
             (r==root && op(l)==POW && cas_exact_num(right(l))>=3))?base:mixed_product(base);
        if(!p) {
            E a=strip_scale(l),b=strip_scale(r);
            if((op(a)==POW && cas_exact_num(right(a))>=3) ||
               (op(b)==POW && cas_exact_num(right(b))>=3)) p=base;
        }
        if(p) {
            E a=left(p)==root?root:strip_scale(left(p)),b=right(p)==root?root:strip_scale(right(p));
            E y=ratio_form(c,f,a,b,true);
            scratch_release(mem);
            if(y) return y;
            rewind_pool(saved);
            if(height_of(c,c->depth,a)>height_of(c,c->depth,b)) { E t=a; a=b; b=t; }
            E u=root_coordinate(a,c),v=root_coordinate(b,c);
            int keep=mark();
            if(a!=u || b!=v) {
                y=ratio_form(c,f,u,v,true);
                scratch_release(mem);
                if(y) return y;
            }
            /* If the lower coordinate was a power itself, test the
               proper divisors of its visible exponent. */
            int k=op(a)==POW && cas_exact_den(right(a))==1?num(right(a)):0;
            for(int j=2;k<=ROOT_DEG && 2*j<=k;j++) if(!(k%j)) {
                rewind_pool(keep);
                y=ratio_form(c,f,cas_pow_int(left(a),j),v,true);
                scratch_release(mem);
                if(y) return y;
            }
            rewind_pool(saved);
        }
        if(op(l)==NUM || op(r)==NUM || op(l)==ADD || op(l)==SUB || op(r)==ADD || op(r)==SUB) {
            const Layer *l=c->layer+c->depth-1;
            E u=power(l->radicand,rat(1,l->m));
            E y=ratio_form(c,f,one(),u,true);
            scratch_release(mem);
            if(y) return y;
            rewind_pool(saved);
        }
    }
    for(int i=2;i>=0;i--) {
        if(!terms[i]) continue;
        E t=terms[i];
        if(op(t)==POW && cas_exact_den(right(t))==1) t=left(t);
        if(op(t)!=ADD && op(t)!=SUB && op(t)!=MUL) continue;
        E a=strip_scale(left(t)),b=strip_scale(right(t));
        E u=square_arg(c,a),v=square_arg(c,b);
        if(t==d && op(d)!=MUL && a==left(t) && b==right(t)) {
            /* D is exactly P² +/- Q². Clear it symbolically, before
               multiplying by any chain-rule denominator in A. */
            int n=c->n;
            QPoly *num=u && v?vector(3*n):NULL;
            E r=num && scaled(c,left(f),num,num+n,num+2*n)?
                pair_chart(c,num,num+n,u,v,op(d),true):0;
            scratch_release(mem);
            if(r) return r;
            rewind_pool(saved);
            continue;
        }
        E y=u && v?ratio_form(c,f,u,v,false):0;
        scratch_release(mem);
        if(y) return y;
        rewind_pool(saved);
        if(t==d && op(d)!=MUL) continue;
        y=ratio_form(c,f,a,b,false);
        scratch_release(mem);
        if(y) return y;
        rewind_pool(saved);
    }
    return 0;
}
/* Here we need geometric integrality only, not good reduction of
   the whole tower at the prime used by the projected Cartier test.
   Test every level in order on the same fibre for the Kummer test. */
bool rad_integral(const Tower *c) {
    if(c->smooth) return true;
    for(int j=(int)sizeof primes-1;j>=0;j--) {
        int p=primes[j],i=0;
        for(;i<c->depth;i++) if((p-1)%c->layer[i].m) break;
        if(i<c->depth) continue;
        if(fibre_integral(c,p)) return true;
    }
    return false;
}
/* Independent radicals need no dense adjugate for a binomial pole.
   Each of W, A and B is a polynomial times a power-basis monomial. */
typedef struct { QPoly q; int index; } Mono;
static bool mono_factor(const Tower *c,E f,Mono *u) {
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==MUL) return mono_factor(c,a,u) && mono_factor(c,b,u);
    if(k==NEG) return mono_factor(c,a,u) && qp_scale(&u->q,integer(-1));
    if(k==SQRT || (k==POW && cas_exact_den(b)>1)) {
        for(int i=0;i<c->depth;i++) if(a==c->layer[i].radicand) {
            const Layer *l=c->layer+i;
            if(k!=SQRT && (num(b)<0 || num(b)>=den(b))) return false;
            int e=k==SQRT?l->m/2:num(b)*(l->m/den(b));
            if(u->index/l->step%l->m+e>=l->m) return false;
            u->index+=l->step*e;
            return true;
        }
        return false;
    }
    int mem=scratch_mark();
    QPoly *v=vector(2);
    bool ok=v && read(c,0,f,v,v+1) && !v[1].d && !qp_zero(v+1) &&
        qp_scale(v,divide(one(),v[1].c[0])) && qp_mul(&u->q,&u->q,v);
    scratch_release(mem);
    return ok;
}
static bool times_powers(uint8_t *v,int *d,int w,const QPoly *q,int m,int p) {
    ModPoly a;
    if(!m) return true;
    if(!mod_poly(&a,q,p) || *d+m*a.d>=w) return false;
    while(m-->0) {
        tick();
        for(int i=*d+a.d;i>=0;i--) {
            int t=0;
            for(int j=max2(0,i-*d);j<=i && j<=a.d;j++) t+=v[i-j]*a.c[j];
            v[i]=t%p;
        }
        *d+=a.d;
    }
    return true;
}
/* The rank n is even and divisible by every radical order. Hence
   S=B^n-A^n is rational. Multiply W/(A+B) by a quadratic generator Y,
   then take the normalized trace to Q(x). In each term of
   W Y sum_{k=0}^{n-1} (-A)^k B^(n-1-k) / S
   only multiples of every radical order survive. If T/S is this trace,
   T dx/(Y S) is the anti-invariant part of the original normalized
   trace to Q(x,Y), so non-elementarity here proves it upstairs.
   All divisions by the field degree cancel before reduction mod p. */
static bool mono_product(const Tower *c,const Mono *u,int j,int a,int b,
                         int sign,uint8_t *v,int w,int p) {
    int r=a+b<c->n,d=0;
    int e[LAYERS];
    for(int i=0;i<c->depth;i++) {
        const Layer *l=c->layer+i;
        e[i]=a*(u[0].index/l->step%l->m)+b*(u[1].index/l->step%l->m)
            +r*((i==j)+u[2].index/l->step%l->m);
        if(e[i]%l->m) return true;
        e[i]/=l->m;
    }
    uint8_t *tmp=v+2*w;
    tmp[0]=sign;
    if(!times_powers(tmp,&d,w,&u[0].q,a,p) || !times_powers(tmp,&d,w,&u[1].q,b,p)
       || !times_powers(tmp,&d,w,&u[2].q,r,p)) return false;
    for(int i=0;i<c->depth;i++)
        if(!times_powers(tmp,&d,w,c->layer[i].g,e[i],p)) return false;
    v+=r*w;
    for(int i=0;i<=d;i++) v[i]=(v[i]+tmp[i])%p;
    return true;
}
/* For W and A with the same basis monomial, both W/A and the
   logarithmic derivative of R=A/B lie in Q(x). A constant quotient
   (W/A)/(R'/R) = h gives the primitive h log|1+R|. */
static E mono_log(const Tower *c,const Mono *u) {
    if(u[0].index==u[1].index) return 0;
    int k=u[2].index==u[1].index;
    const Mono *a=u+k,*b=u+1-k;
    if(a->index!=u[2].index) return 0;
    QFrac *q=scratch_try(3*sizeof *q);
    if(!q) return 0;
    QFrac *d=q+1,*t=q+2;
    q->p=a->q;
    q->q=b->q;
    if(!qf_reduce(q) || !qf_deriv(d,q) || !qf_op(d,DIV,d,q)) return 0;
    E top=one(),bottom=one();
    for(int i=0;i<c->depth;i++) {
        const Layer *l=c->layer+i;
        int e=a->index/l->step%l->m-b->index/l->step%l->m;
        if(!e) continue;
        t->q=*l->g;
        if(!qp_deriv(&t->p,l->g) || !qp_scale(&t->p,rat(e,l->m)) ||
           !qf_op(d,ADD,d,t)) return 0;
        /* Cancel whole radicands in the displayed ratio when possible. */
        if(e>0 && qp_div(&q->q,&q->q,l->g)) e-=l->m;
        else if(e<0 && qp_div(&q->p,&q->p,l->g)) e+=l->m;
        E v=power(l->radicand,rat(e<0?-e:e,l->m));
        if(e<0) bottom=mul(bottom,v); else top=mul(top,v);
    }
    t->p=u[2].q;
    t->q=a->q;
    if(qp_zero(&d->p) || !qf_op(t,DIV,t,d) || t->p.d || t->q.d) return 0;
    E r=divide(mul(qp_expr(&q->p,c->x),top),mul(qp_expr(&q->q,c->x),bottom));
    return mul(t->p.c[0],logabs(add(one(),r)));
}
static E sparse_form(const Tower *c,E f,bool *proved) {
    int n=c->n;
    E den=right(f);
    if(op(f)!=DIV || (op(den)!=ADD && op(den)!=SUB)) return 0;
    for(int i=0;i<c->depth;i++) {
        const Layer *l=c->layer+i;
        if(!empty(l->g+1,l->step-1)) return 0;
    }
    Mono *u=scratch_try(3*sizeof *u);
    if(!u) return 0;
    for(int i=0;i<3;i++) {
        qp_set(&u[i].q,one());
        if(!mono_factor(c,i==0?left(den):i==1?right(den):left(f),u+i)) return 0;
    }
    if(op(den)==SUB && !qp_scale(&u[1].q,integer(-1))) return 0;
    if(!branch(c) || !rad_integral(c)) return 0;
    CasCheckpoint saved=cas_checkpoint();
    E direct=mono_log(c,u);
    if(direct) return direct;
    cas_rewind(saved.mem,saved.pool);
    int d=max2(c->wt[u[0].index]+n*u[0].q.d,c->wt[u[1].index]+n*u[1].q.d);
    if(d<=ROOT_DEG || d>196) return 0;
    for(int j=0;j<c->depth;j++) {
        const Layer *l=c->layer+j;
        if(l->m!=2 || l->g->d<3) continue;
        int top=u[2].q.d+(c->wt[u[2].index]+c->wt[l->step]+(n-1)*d)/n;
        int w=max2(top+1,d+l->g->d/2);
        int mem=scratch_mark();
        for(size_t k=0;k<sizeof primes;k++) {
            int p=primes[k];
            ModPoly base;
            if(!mod_poly(&base,l->g,p) || !base.c[base.d]) continue;
            scratch_release(mem);
            uint8_t *v=scratch_try(3*w);
            if(!v) return 0;
            if(!mono_product(c,u,j,n,0,p-1,v,w,p) || !mono_product(c,u,j,0,n,1,v,w,p)
               || !v[d]) continue;
            int i=0;
            for(;i<n;i++) if(!mono_product(c,u,j,i,n-1-i,i%2?p-1:1,v,w,p)) break;
            if(i==n && cas_trace_obstruction(v+w,w,v,d,base.c,base.d,p,false)) {
                *proved=true;
                return 0;
            }
        }
        scratch_release(mem);
    }
    return 0;
}
static bool trace_prime(const Tower *c,const QPoly *a,const QPoly *b,
                        int j,int d,int width,int p,bool *tested,bool prefix) {
    int n=c->n;
    ModLayer levels[LAYERS];
    const Layer *y=c->layer+j;
    int keep=prefix?y->step:1;
    Map *prior[LAYERS];
    ModPoly base;
    if(!prefix && (!mod_poly(&base,y->g,p) || !base.c[base.d])) return false;
    uint8_t *t=scratch_try(width*keep),*s=scratch_try(width);
    if(!t || !s) return false;
    int mem=scratch_mark();
    for(int i=0;i<c->depth;i++) {
        const Layer *l=c->layer+i;
        Map *map=prior[i]=multiplication_mod(c,i,p,prior);
        if(!map) return false;
        levels[i]=(ModLayer){map,l->step,l->m,0};
        if(prefix && i<=j) {
            int top=l->step*weight(c,l->g,l->step);
            if(top<=0 || top%n) return false;
            levels[i].degree=top/n;
            mem=scratch_mark();
        }
    }
    int h=c->depth;
    if(!a) { n/=2; h--; }
    uint8_t *u=scratch_try(width*n),*v=scratch_try(width*n);
    if(!u || !v) return false;
    if(!a) {
        /* For 1/(x+Y), Y^2=G, first take the normalized trace
           x/(x^2-G) down one level. Store its numerator times the
           lower tower's last basis monomial directly modulo p. */
        const Map *g=levels[h].map;
        if(width<=2) return false;
        u[(n-1)*width+1]=1;
        v[2]=1;
        for(int i=0;i<g->offset[1];i++) {
            Entry r=g->data[i];
            if(r.k>=width) return false;
            uint8_t *z=v+r.dst*width+r.k;
            *z=(*z+p-r.c)%p;
        }
    } else for(int i=0;i<n;i++) {
        ModPoly r;
        if(!mod_poly(&r,a+i,p) || r.d>=width) return false;
        memcpy(u+i*width,r.c,r.d+1);
        if(!mod_poly(&r,b+i,p) || r.d>=width) return false;
        memcpy(v+i*width,r.c,r.d+1);
    }
    if(!cas_tower_fraction(levels,h,p,u,v,width,n-1-y->step,keep)) return false;
    memcpy(t,u,width*keep);
    memcpy(s,v,width);
    scratch_release(mem);
    for(int i=d+1;i<width;i++) if(s[i]) return false;
    if(!s[d]) return false;
    *tested=true;
    if(!prefix) return cas_trace_obstruction(t,width,s,d,base.c,base.d,p,false);
    /* Keep the anti-invariant block of a short quadratic prefix.
       Recompute its weights in units of its own rank. */
    Tower sub=*c;
    sub.depth=j+1;
    sub.n=2*keep;
    sub.wt=scratch_try(sub.n*sizeof(int));
    if(!sub.wt) return false;
    for(int i=0;i<sub.n;i++) {
        if(c->wt[i]*sub.n%n) return false;
        sub.wt[i]=c->wt[i]*sub.n/n;
    }
    if(!fibre_integral(&sub,p)) return false;
    mem=scratch_mark();
    int period=cas_tower_period(levels,j+1,p,(1<<(j+1))-1,s,d);
    scratch_release(mem);
    if(!period || period>4) return false;
    uint8_t *cycles=scratch_try(d+1);
    if(!cycles || !cas_trace_cycles(s,d,p,cycles)) return false;
    Cartier q={.p=p,.e=sub.n*period,.width=width,.raw=t,.period=cycles,
        .length=d*(p-1),.degree=d,.bound=sub.wt[sub.n-1]+(d-1)*sub.n};
    for(int i=0;i<=j;i++) q.map[i]=(Map *)levels[i].map;
    for(int i=0;i<keep;i++) {
        int k=width-1;
        while(k>=0 && !t[i*width+k]) k--;
        if(k>=0) q.bound=max2(q.bound,sub.wt[i]+k*sub.n);
    }
    q.pole=cas_pole_power(s,d,p,0);
    return q.pole && cartier_block(&sub,NULL,&q,0);
}
/* Normalized trace preserves elementary integrability. Move an
   independent quadratic generator Y to the bottom, then descend the
   other generators in reverse order. In A adj(B)/H, each exponent
   ranges from 1-m through 0. Only exponent zero survives the trace.
   The anti-invariant part for Y keeps exponent -1, i.e. digit 0.
   Its numerator is precisely coordinate n-1-step(Y). */
static bool trace_certificate(const Tower *c,const QPoly *a,const QPoly *b) {
    int n=c->n,d=b?weight(c,b,n):max2(n,c->wt[n/2]);
    if(d<2 || d>196 || (b && empty(b+1,n-1))) return false;
    if(!branch(c) || !rad_integral(c)) return false;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    for(int pass=0;pass<2;pass++) for(int j=0;j<c->depth-(!a);j++) {
        const Layer *l=c->layer+j;
        if(l->m!=2) continue;
        if(!pass && (l->g->d<3 || !empty(l->g+1,l->step-1))) continue;
        if(pass && (j<1 || j>2 || l->step!=(1<<j))) continue;
        int width=d+1+max2((a?weight(c,a,n):c->wt[n-1])/n,l->g->d/2);
        int left=pass?3:16;
        for(size_t k=0;k<sizeof primes && left;k++) {
            int p=primes[k],i=0;
            for(;i<c->depth;i++) if(p<=c->layer[i].m) break;
            if(i<c->depth) continue;
            bool tested=false;
            bool ok=trace_prime(c,a,b,j,d,width,p,&tested,pass);
            cas_rewind(mem,saved);
            if(ok) return true;
            if(tested) left--;
        }
    }
    return false;
}
/* Reverse an affine chain Y_0^2=u*x^2+v, Y_i^2=u_i*Y_(i-1)+v_i.
   With z the last generator, x^2=P(z), not necessarily square-free.
   For f=(A(z)+b*x)/(B(z)+d*x) the anti-invariant part of f dx is
        (A B - b d P) P' dz / (2 x (B^2 - d^2 P)).
   It has no extra finite poles even at multiple roots of P. */
static bool reverse_prime(const Tower *c,const QPoly *a,const QPoly *b,int p) {
    int n=c->n,top=n/2,d=1,width=2*n+4;
    uint8_t *r=scratch_try(n+1),*t=scratch_try(width),*s=scratch_try(n+1);
    if(!r || !t || !s) return false;
    r[1]=1;
    for(int i=c->depth-1;i>=0;i--) {
        const QPoly *g=c->layer[i].g;
        ModPoly v,u;
        if(!mod_poly(&v,g,p)) return false;
        int coeff=v.c[v.d];
        if(i) {
            if(!mod_poly(&u,g+(1<<(i-1)),p)) return false;
            coeff=u.c[0];
        }
        if(!coeff) return false;
        int scale=reciprocal_mod(coeff,p);
        tick();
        for(int k=2*d;k>=0;k--) {
            int z=k?0:p-v.c[0];
            for(int j=max2(0,k-d);j<=d && j<=k;j++) z+=r[j]*r[k-j];
            r[k]=z%p*scale%p;
        }
        d*=2;
    }
    ModPoly u,v;
    int x[3]={0},y[3]={0};
    if(!mod_poly(&u,a,p) || !mod_poly(&v,b,p)) return false;
    x[0]=u.c[0]; y[0]=v.c[0];
    if(u.d) x[2]=u.c[1];
    if(v.d) y[2]=v.c[1];
    if(!y[2] || !mod_poly(&u,a+top,p) || !mod_poly(&v,b+top,p)) return false;
    x[1]=u.c[0]; y[1]=v.c[0];
    for(int i=0;i<=n;i++) {
        int h=-x[2]*y[2]*r[i],q=-y[2]*y[2]*r[i];
        for(int j=0;j<2;j++) if(i>=j && i-j<2) {
            h+=x[j]*y[i-j];
            q+=y[j]*y[i-j];
        }
        s[i]=(p+q%p)%p;
        h=(p+h%p)%p;
        if(h) for(int j=1;j<=n;j++) t[i+j-1]=(t[i+j-1]+h*j*r[j])%p;
    }
    return cas_trace_obstruction(t,width,s,n,r,n,p,true);
}
static bool reverse_chart(const Tower *c,E f,QPoly *a,QPoly *b) {
    int n=c->n,top=n/2;
    for(int i=0;i<c->depth;i++) {
        const Layer *l=c->layer+i;
        const QPoly *g=l->g;
        if(l->m!=2) return false;
        if(!i) {
            if(g->d!=2 || !isint(g->c[1],0)) return false;
        } else {
            int h=l->step/2;
            if(g->d || g[h].d || qp_zero(g+h) || !empty(g+1,h-1) ||
               !empty(g+h+1,h-1)) return false;
        }
    }
    reset(a,n);
    reset(b,n);
    if(!read(c,c->depth,f,a,b)) return false;
    for(int i=0;i<2;i++) {
        const QPoly *v=i?b:a;
        if(v->d>1 || v[top].d || !empty(v+1,top-1) || !empty(v+top+1,top-1))
            return false;
    }
    if(!b->d || !branch(c) || !rad_integral(c)) return false;
    int mem=scratch_mark();
    for(size_t i=0;i<sizeof primes;i++) {
        if(reverse_prime(c,a,b,primes[i])) return true;
        scratch_release(mem);
    }
    return false;
}
/* A polynomial divided by a monomial in the Y_i, each exponent
   less than m_i. At a simple zero of G_i the new ramification
   contributes m_i-1 to the order of dx, cancelling this factor.
   Thus every finite pole on the normalization projects to a repeated
   root of a full norm with a denominator digit. On lifting a place
   through a cyclic degree-m step, a Frobenius power fixing that
   place permutes the places over it by translation, since p=1 mod m.
   Its m-th power fixes them all, even for ramified coefficients.
   Use the ramified congruence in risch_trace.c at an ordinary point. */
static bool singular_certificate(const Tower *c,const QPoly *t,int mask) {
    if(!branch(c)) return false;
    int n=c->n,w=c->wt[c->layer[c->depth-1].step];
    int bound=max2(t?weight(c,t,n):c->wt[n-1]+(mask?-w:w),c->wt[n-1]-n);
    QPoly unit;
    qp_set(&unit,one());
    int saved=mark(),mem=scratch_mark(),left=4;
    for(size_t k=0;k<sizeof primes && left;k++) {
        int p=primes[k],i=0;
        for(;i<c->depth;i++) if((p-1)%c->layer[i].m) break;
        if(i<c->depth) continue;
        int missing=missing_witness(c,p);
        if(missing && (t || (missing&(missing-1)))) continue;
        bool proof=tower_prime(c,t,&unit,NULL,NULL,&unit,p,bound,&left,mask,missing);
        cas_rewind(mem,saved);
        if(proof) return true;
    }
    return false;
}
static E mixed_sequence(const Tower *c,E f);
static bool marked_denominator(E f) {
    return op(f)==MUL ? marked_denominator(left(f)) || marked_denominator(right(f)) :
           op(f)==ADD || op(f)==SUB;
}
static bool pole_product(E f) {
    return op(f)==DIV && op(right(f))==MUL && marked_denominator(right(f));
}
static E integrate(Tower *c,E f,bool *proved) {
    if(!discover(c,f) || c->depth<2) return 0;
    bool skip=c->depth==2 && c->layer[0].m==2;
    if(skip && (2*c->layer[1].m<=ROOT_DEG || op(f)!=DIV)) return 0;
    /* Try the smaller quadratic cover before allocating the full
       tower basis. Failure here never gives a negative certificate. */
    if(c->depth>=3 && pole_product(f)) {
        CasCheckpoint check_base=cas_checkpoint();
        int base=check_base.pool,mem=check_base.mem;
        E y=mixed_sequence(c,f);
        scratch_release(mem);
        if(y) return y;
        rewind_pool(base);
    }
    const Layer *outer=c->layer+c->depth-1;
    bool inverse=op(f)==DIV && isint(left(f),1);
    E key=inverse?right(f):f;
    bool trace=inverse && op(key)==ADD && left(key)==c->x && outer->m==2;
    if(trace) key=right(key);
    if(c->depth>=3 && left(key)==outer->radicand &&
       ((op(key)==SQRT && outer->m==2) || (op(key)==POW && right(key)==rat(1,outer->m)))) {
        CasCheckpoint cp=cas_checkpoint();
        *proved=build(c,true) &&
            (trace?trace_certificate(c,NULL,NULL):
                   singular_certificate(c,NULL,inverse?1<<(c->depth-1):0));
        if(*proved) return 0;
        cas_rewind(cp.mem,cp.pool);
    }
    if(!rad_build(c)) return 0;
    int n=c->n;
    if(n>ROOT_DEG && op(f)==DIV) {
        CasCheckpoint saved=cas_checkpoint();
        E direct=sparse_form(c,f,proved);
        scratch_release(saved.mem);
        if(direct) return direct;
        rewind_pool(saved.pool);
        if(*proved) return 0;
    }
    if(skip) return 0;
    E ratio=ratio_trials(c,f);
    if(ratio) return ratio;
    if(op(f)==ADD || op(f)==SUB || (op(f)==DIV && op(right(f))==POW)) {
        int saved=mark();
        E direct=direct_sum(c,f,12);
        if(direct) return direct;
        rewind_pool(saved);
    }
    QPoly *a=vector(n);
    int mem=scratch_mark();
    QPoly *b=vector(2*n);
    if(!a || !b) return 0;
    int mask=0;
    if(!scaled_mask(c,f,a,b,b+n,&mask)) return 0;
    bool monomial=!b->d && !qp_zero(b) && empty(b+1,n-1);
    E short_form=short_chart(c,f,a,b);
    if(!short_form) short_form=rational_chart(c,f,a,b);
    if(short_form) return short_form;
    CasCheckpoint check_base=cas_checkpoint();
    int base=check_base.pool,saved=check_base.mem;
    if(!descend(c,c->depth,a,b) || !reduce(a,n,b)) {
        cas_rewind(saved,base);
        if(reverse_chart(c,f,a,b)) { *proved=true; return 0; }
        cas_rewind(saved,base);
        reset(a,n);
        reset(b,2*n);
        if(scaled(c,f,a,b,b+n)) *proved=trace_certificate(c,a,b);
        return 0;
    }
    if(empty(a,n)) return z();
    QPoly l=*b;
    scratch_release(mem);
    base=mark();
    E result=solve(c,a,&l,proved);
    if(!result && !*proved && monomial) {
        rewind_pool(base);
        scratch_release(mem);
        reset(a,n);
        b=vector(2*n);
        if(b && scaled(c,f,a,b,b+n)) {
            scratch_release(mem);
            *proved=singular_certificate(c,a,mask);
        }
    }
    return result;
}
/* Rationalize the whole tower from the bottom up. At every stage
   x and all roots already seen are rational functions in t, while
   back is t in the original real branch. Only use identities which
   recover these values on every open branch. In particular a failed
   parametrization says nothing about elementary integrability. */
typedef struct { E back,val[LAYERS+1]; } Param;
/* At a negative level convert every root of the lower tower,
   retaining the two remaining generators as formal radicals. */
static E parameter_image(const Tower *c,const Param *r,E f,int level) {
    tick();
    if(f==c->x) return r->val[0];
    int k=op(f);
    if(k==NUM) return f;
    E a=left(f),b=right(f);
    if(k==SQRT || (k==POW && den(b)>1)) {
        for(int j=0;j<(level<0?c->depth:level);j++) if(c->layer[j].radicand==a) {
            int m=c->layer[j].m,n=k==SQRT?1:num(b);
            int d=k==SQRT?2:den(b);
            if(m%d) return 0;
            int limit=level<0?255/(m/d):ROOT_DEG;
            if(n>limit || n< -limit) return 0;
            int e=n*(m/d);
            return e==1?r->val[j+1]:node(POW,r->val[j+1],integer(e));
        }
        if(level>=0) return 0;
        a=parameter_image(c,r,a,level);
        return a?node(k,a,b):0;
    }
    if(k<ADD || k>NEG) return 0;
    a=parameter_image(c,r,a,level);
    if(b) { b=parameter_image(c,r,b,level); if(!b) return 0; }
    return a?node(k,a,b):0;
}
static E rational_value(const QPoly *p,E t) {
    E a=p->c[p->d];
    for(int i=p->d-1;i>=0;i--) {
        a=mul(a,t);
        if(op(a)!=NUM || op(a=add(a,p->c[i]))!=NUM) return 0;
    }
    return a;
}
/* For Z^2=D(t)=a*t^2+b*t+c, use a rational point (j,z) and
   parameter s=(Z-z)/(t-j). Its continuous expression is
   (a(t+j)+b)/(Z+z). A cut is possible only at j and -b/a-j.
   Check the sign of Z=M(t)*sqrt(P/Q) at both points. */
static E secant(const QPoly *d,const QPoly *m,E t,E back,E Z,E *T,E *V) {
    E a=d->c[2],b=d->c[1],axis=divide(neg(b),a),two=integer(2);
    if(op(axis)!=NUM) return 0;
    for(int i=0;i<11;i++) {
        E j=integer(i%2?-(i+1)/2:i/2),h=sub(axis,j);
        E v=rational_value(d,j);
        if(!v || num(v)<=0 || op(h)!=NUM) continue;
        E z0=unary(SQRT,v);
        if(op(z0)!=NUM) continue;
        E u=rational_value(m,j),w=rational_value(m,h);
        if(!u || !w || !num(u) || (num(w) && (num(w)<0)!=(num(u)<0))) continue;
        if(num(u)<0) z0=neg(z0);
        E slope=add(mul(mul(two,a),j),b);
        if(op(slope)!=NUM) return 0;
        E delta=divide(cas_sub_mul(slope,mul(two,z0),t),sub(power(t,two),a));
        *T=add(j,delta);
        *V=cas_add_mul(z0,t,delta);
        return divide(add(mul(a,add(back,j)),b),add(Z,z0));
    }
    return 0;
}
/* Express the old parameter T and new radical Y in the next
   parameter t. For a Mobius radicand T -> (aT+b)/(cT+d),
   t=Y gives T=(d*t^m-b)/(a-c*t^m), with no sign choice.
   Otherwise try a nonsingular conic for the double cover.
   P*Q=K^2 D, Z=(Q/K)*Y. If K divides Q, its zeros are poles
   of the reduced radicand. Also allow a linear K whose zero
   lies strictly outside D>=0, hence on no real open branch.
   In either case parametrization introduces no cuts at regular
   zeros of the radicand. */
static E parameter_step(const Layer *l,QFrac *q,E t,E back,E *T,E *Y) {
    E root=power(l->radicand,rat(1,l->m)),two=integer(2);
    if(!q->p.d && !q->q.d) return 0;
    if(q->p.d<=1 && q->q.d<=1) {
        E v=power(t,integer(l->m));
        *T=divide(sub(mul(q->q.c[0],v),q->p.c[0]),
                  sub(qp_at(&q->p,1),mul(qp_at(&q->q,1),v)));
        *Y=t;
        return root;
    }
    if(l->m!=2) return 0;
    QPoly d,k,m;
    if(!qp_mul(&d,&q->p,&q->q) || !qp_desquare(&d,&k) || d.d<1 || d.d>2) return 0;
    bool polynomial=qp_div(&m,&q->q,&k);
    E scale;
    if(polynomial) scale=qp_expr(&m,back);
    else {
        if(k.d!=1) return 0;
        E u=divide(neg(k.c[0]),k.c[1]);
        if(op(u)!=NUM) return 0;
        E v=rational_value(&d,u);
        if(!v || num(v)>=0 || !qp_mul(&m,&q->q,&k)) return 0;
        /* Q*K has the sign of Q/K wherever K is nonzero. */
        scale=divide(qp_expr(&q->q,back),qp_expr(&k,back));
    }
    E Z=mul(scale,root),V=t,s=Z;
    if(d.d==1) *T=divide(sub(power(t,two),d.c[0]),d.c[1]);
    else {
        E a=num(d.c[2])>0?unary(SQRT,d.c[2]):0;
        if(a && op(a)==NUM) {
            E b=divide(d.c[1],mul(two,a)),h=cas_sub_mul(d.c[0],b,b);
            if(op(b)!=NUM || op(h)!=NUM || !num(h)) return 0;
            s=add(Z,add(mul(a,back),b));
            E u=divide(h,t);
            *T=divide(sub(sub(t,u),mul(two,b)),mul(two,a));
            V=divide(add(t,u),two);
        } else {
            s=secant(&d,&m,t,back,Z,T,&V);
            if(!s) return 0;
        }
    }
    *Y=polynomial?divide(V,qp_expr(&m,*T)):
                  divide(mul(V,qp_expr(&k,*T)),qp_expr(&q->q,*T));
    return s;
}
/* Reject any promotion during composition or reconstruction. */
static bool parameter_exact(E f) {
    if(!f || op(f)<ADD) return !f || op(f)!=REAL;
    tick();
    return parameter_exact(left(f)) && parameter_exact(right(f));
}
extern E risch_rational_extra(E,E);
static bool parameterize(const Tower *c,E t,Param *chart,QFrac *q) {
    Param r={.back=c->x,.val={t}};
    for(int i=0;i<c->depth;i++) {
        const Layer *l=c->layer+i;
        if(l->m>ROOT_DEG) return 0;
        E a=parameter_image(c,&r,l->radicand,i),T=0,Y=0;
        if(!a || !qf_read(a,t,q)) return 0;
        E s=parameter_step(l,q,t,r.back,&T,&Y);
        if(!s) {
            extern E risch_rad733(QFrac *,E,E,Layer *,int *);
            extern bool risch_lower735(QFrac *,E,Layer *);
            Layer reduced=*l;
            if(risch_lower735(q,r.back,&reduced)) {
                if(reduced.m==1) {
                    s=r.back; T=t; Y=qf_expr(q,t);
                } else s=parameter_step(&reduced,q,t,r.back,&T,&Y);
            }
            extern E risch_bridge735(const QFrac *,int,E,E,E *,E *);
            if(!s) s=risch_bridge735(q,reduced.m,t,r.back,&T,&Y);
            int exponent;
            E scale=s?0:risch_rad733(q,t,r.back,&reduced,&exponent);
            if(scale) {
                s=parameter_step(&reduced,q,t,r.back,&T,&Y);
                if(s) Y=mul(subst(scale,t,T),cas_pow_int(Y,exponent));
            }
        }
        if(!s || !qf_read(T,t,q) || (!q->p.d && !q->q.d)) return 0;
        T=qf_expr(q,t);
        for(int j=0;j<=i;j++) {
            E g=subst(r.val[j],t,T);
            if(!qf_read(g,t,q)) return 0;
            r.val[j]=qf_expr(q,t);
        }
        if(!qf_read(Y,t,q)) return 0;
        r.val[i+1]=qf_expr(q,t);
        r.back=s;
    }
    *chart=r;
    return true;
}
/* Map each input to the same local rational coordinate. The first
   count entries are functions, the following entries are one-forms. */
bool rad_pullback(const Tower *c,E t,E *back,E *images,int count) {
    Param r;
    QFrac *q=scratch_try(3*sizeof *q);
    if(!q || c->x==t || !parameterize(c,t,&r,q)) return false;
    if(!qf_read(r.val[0],t,q+1) || !qf_deriv(q+2,q+1) ||
       qp_zero(&q[2].p) || !parameter_exact(r.back)) return false;
    for(int j=0;j<2*count;j++) {
        E f=parameter_image(c,&r,images[j],c->depth);
        if(!f || !qf_read(f,t,q) || (j>=count && !qf_op(q,MUL,q,q+2))) return false;
        images[j]=qf_expr(q,t);
        if(!parameter_exact(images[j])) return false;
    }
    *back=r.back;
    return true;
}
static E rational_sequence(const Tower *c,E f) {
    E t=var('#');
    CasCheckpoint cp=cas_checkpoint();
    if(c->x==t) return 0;
    Param r;
    QFrac *q=scratch_try(3*sizeof *q);
    if(!q || !parameterize(c,t,&r,q)) return 0;
    E g=parameter_image(c,&r,f,c->depth);
    if(!g || !qf_read(g,t,q) || !qf_read(r.val[0],t,q+1) ||
       !qf_deriv(q+2,q+1) || qp_zero(&q[2].p)) return 0;
    E h,y=0;
    if(qf_op(q,MUL,q,q+2)) {
        h=qf_expr(q,t);
        /* Only the final rational differential and the inverse chart
           are needed by the Hermite step. Drop all intermediate powers. */
        scratch_release(cp.mem);
        CasRange keep[]={{&h,1},{&r.back,1}};
        cas_retain_ranges(cp.pool,keep,2);
        y=risch_base(h,t);
    } else {
        /* A final polynomial product may exceed the fixed-degree
           field even when each factor fits separately. */
        if(q->q.d || q[2].q.d || q->p.d+q[2].p.d<=ROOT_DEG) return 0;
        h=node(MUL,qf_expr(q,t),qf_expr(q+2,t));
    }
    if(!y) y=risch_rational_extra(h,t);
    if(!y || !parameter_exact(y) || !parameter_exact(r.back)) return 0;
    y=subst(y,t,r.back);
    return parameter_exact(y)?y:0;
}
/* Near t=0 the logarithm can contain Z-Z(0) with
   Z=sqrt(a+sqrt(R(t))). Subtracting the rounded roots can lose
   every significant digit even at ordinary t. Rationalize twice:
   both new denominator factors are strictly positive on the
   original branch. Reduce R(t)-R(0) before composing with t=u. */
static E stable_difference(const Tower *r,E y) {
    if(r->depth!=2 || r->layer[0].m!=2 || r->layer[1].m!=2) return y;
    E a=r->layer[1].radicand,h=r->layer[0].radicand;
    if(op(a)!=ADD) return y;
    E b=unary(SQRT,h),k=left(a)==b?right(a):right(a)==b?left(a):0;
    if(!k || op(k)!=NUM) return y;
    QFrac v;
    if(!qf_read(h,r->x,&v) || qp_zero(&v.q) || isint(v.q.c[0],0)) return y;
    E h0=divide(v.p.c[0],v.q.c[0]);
    if(cas_exact_num(h0)<=0) return y;
    E b0=unary(SQRT,h0),a0=add(k,b0);
    if(cas_exact_num(a0)<=0) return y;
    E z=unary(SQRT,a),z0=unary(SQRT,a0),delta=sub(z,z0);
    if(!depends(y,delta) || !qp_addmul(&v.p,&v.q,0,neg(h0))) return y;
    E stable=divide(qf_expr(&v,r->x),mul(add(b,b0),add(z,z0)));
    return subst(y,delta,stable);
}
/* A tower of positive genus can still carry a differential from
   a rational curve. Test rational subexpressions in the bottom
   radicand. No inverse of u(x) or choice of an n-th root of u
   is needed: compose the primitive with the original u. */
static E quotient_chart(E f,E x,E u,int *budget) {
    int k=op(u);
    if(k<ADD || k>NEG || !*budget) return 0;
    tick();
    E y=0,t=var('~');
    if(x==t) return 0;
    if(k!=NEG && (k!=POW || (op(right(u))==NUM && num(right(u))))) {
        --*budget;
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        E h=cas_pull_rational(f,x,u,t);
        if(h && parameter_exact(h)) {
            Tower *r=scratch_try(sizeof *r);
            if(r) {
                r->x=t;
                if(discover(r,h) && r->depth) y=rational_sequence(r,h);
                if(y) {
                    y=subst(stable_difference(r,y),t,u);
                    if(!parameter_exact(y)) y=0;
                }
            }
        }
        scratch_release(mem);
        if(y) return y;
        rewind_pool(saved);
    }
    y=quotient_chart(f,x,left(u),budget);
    return y || !right(u)?y:quotient_chart(f,x,right(u),budget);
}
/* Parameterize only the lower levels. Keep y^2=P(t) and
   W^m=A(t)+B(t)*y in the quadratic cover solver. Multiplication
   by dx/dt is exact; cancel polynomial factors of the Jacobian
   early to avoid a spurious repeated pole at a ramification point. */
static E cancel_measure(E f,E t,QPoly *jac,QFrac *q) {
    tick();
    if(op(f)==MUL) {
        E a=cancel_measure(left(f),t,jac,q),b=cancel_measure(right(f),t,jac,q);
        return isint(a,1)?b:isint(b,1)?a:node(MUL,a,b);
    }
    if((op(f)==NUM || jac->d) && qf_read(f,t,q) && !q->q.d &&
       qp_div(jac,jac,&q->p)) return one();
    return f;
}

/* The open real branch found by the two-level solver must also
   be reachable through the lower chart. If t parameterizes an
   even root, the negative sheet of its image is inadmissible.
   Check the signs simultaneously. For w=A+B*y, y=sqrt(P)>0,
   the sign when A and B disagree follows from A^2-B^2 P. */
static bool mixed_open(const Tower *c,const Param *r,E t,E w,E y,int m) {
    int n=0;
    for(int i=0;i<c->depth;i++) if(!(c->layer[i].m%2)) n++;
    if(!n) return true;
    QPoly *s=scratch_try((n+4)*sizeof *s);
    QFrac *q=scratch_try(3*sizeof *q);
    if(!s || !q) return false;
    const QPoly *p[LAYERS+3];
    n=0;
    for(int i=0;i<c->depth;i++) if(!(c->layer[i].m%2)) {
        if(!qf_read(r->val[i+1],t,q) || !qp_mul(s,&q->p,&q->q)) return false;
        p[n++]=s++;
    }
    if(!qf_read(left(y),t,q) || !qp_mul(s,&q->p,&q->q)) return false;
    p[n++]=s++;
    QFrac *a=q+1,*b=q+2;
    if(!qf_pair67(w,t,y,left(y),a,b) || !qp_mul(s,&a->p,&a->q) ||
       !qp_mul(s+1,&b->p,&b->q)) return false;
    p[n]=s+1; p[n+1]=s;
    if(qp_common_interval(p,n+1+!qp_zero(s))==1) return true;
    if(!qf_op(a,MUL,a,a) || !qf_op(b,MUL,b,b) || !qf_op(b,MUL,b,q) ||
       !qf_op(a,SUB,a,b) || qp_zero(&a->p)) return false;
    if(m%2) return qp_common_interval(p,n)==1;
    p[n]=s; p[n+1]=s+2;
    if(!qp_mul(s+2,&a->p,&a->q)) return false;
    if(qp_common_interval(p,n+2)==1) return true;
    p[n]=s+1;
    return qp_scale(s+2,integer(-1)) && qp_common_interval(p,n+2)==1;
}
static E mixed_chart(const Tower *c,E f,E t,E w,E y,int m) {
    Param r;
    QFrac *q=scratch_try(3*sizeof *q);
    if(!q || !parameterize(c,t,&r,q) || !qf_read(r.val[0],t,q+1) ||
       !qf_deriv(q+2,q+1) || qp_zero(&q[2].p) || !parameter_exact(r.back)) return 0;
    E g=parameter_image(c,&r,f,-1),a=parameter_image(c,&r,w,-1),b=parameter_image(c,&r,y,-1);
    if(!g || !a || !b) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    if(!mixed_open(c,&r,t,a,b,m)) return 0;
    cas_rewind(mem,saved);
    E u=op(g)==DIV?left(g):g,v=op(g)==DIV?right(g):one();
    v=cancel_measure(v,t,&q[2].p,q);
    E dx=qp_expr(&q[2].p,t),d=qp_expr(&q[2].q,t);
    if(!isint(dx,1)) u=node(MUL,dx,u);
    if(!isint(d,1)) v=node(MUL,d,v);
    E h=risch_cover68(node(DIV,u,v),t);
    if(!h) return 0;
    h=subst(subst(subst(h,a,w),b,y),t,r.back);
    return parameter_exact(h)?h:0;
}
static E mixed_sequence(const Tower *c,E f) {
    E t=var('7');
    if(c->x==t) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    for(int j=c->depth-1;j>0;j--) for(int i=j-1;i>=0;i--) {
        if(c->layer[i].m!=2) continue;
        E w=c->layer[j].radicand,y=node(SQRT,c->layer[i].radicand,0);
        if(!depends(w,y)) continue;
        Tower lower={.x=c->x};
        for(int k=0;k<c->depth;k++) if(k!=i && k!=j)
            lower.layer[lower.depth++]=c->layer[k];
        E result=mixed_chart(&lower,f,t,w,y,c->layer[j].m);
        scratch_release(mem);
        if(result) return result;
        rewind_pool(saved);
    }
    return 0;
}
E risch_radical_tower(E f,E x,bool *proved) {
    E direct=risch_factored_pullback(f,x);
    if(direct) return direct;
    CasCheckpoint check_base=cas_checkpoint();
    int base=check_base.pool,mem=check_base.mem;
    Tower *c=scratch_try(sizeof *c);
    if(!c) return 0;
    c->x=x;
    int arena=scratch_mark();
    E y=integrate(c,f,proved);
    if(!y && !*proved && c->depth>=2) {
        cas_rewind(arena,base);
        *c=(Tower){.x=x};
        if(discover(c,f) && c->depth>=2) {
            y=rational_sequence(c,f);
            if(!y && (op(f)==DIV || op(f)==MUL)) {
                cas_rewind(arena,base);
                int budget=10;
                y=quotient_chart(f,x,c->layer[0].radicand,&budget);
            }
            if(!y && c->depth>=3 && !pole_product(f)) {
                cas_rewind(arena,base);
                y=mixed_sequence(c,f);
            }
        }
    }
    scratch_release(mem);
    return retain_expr(base,y);
}

/* A single cover can also become rational after extracting complete
   powers. Only attempt it after the smaller existing primitives. */
/* Allocate this chart's local arrays only when it is selected. */
__attribute__((noinline)) E risch_single735(E f,E x) {
    Tower c={.x=x};
    if(!discover(&c,f) || c.depth!=1 || c.layer[0].radicand==x) return 0;
    return rational_sequence(&c,f);
}
