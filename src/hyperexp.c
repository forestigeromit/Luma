/* T_u = exp(u), u in Q(x), Z=exp(v) with v Laurent in finitely many
   T_u. Monomials multiply by adding arguments in Q(x) modulo constants.
   For a nonzero mode F Z^k solve Y' + k v' Y = F. D preserves Laurent
   support, so a Laurent polynomial p dividing Dp would have Dp/p in
   the coefficient field. Comparing two terms gives a rational logarithmic
   derivative equal to a nonzero rational derivative, which is impossible.
   Thus every non-unit denominator would create an unmatched higher pole
   in DY. The same argument excludes k v'=Dg/g since v' has nonconstant
   support. Laurent Y is necessary, even after extending constants. */
#include "qfield.h"

enum { DEG=12, TERMS=32 };
typedef struct { E c,u,g; int16_t z; } Term; /* c exp(u) Z^z, g = u' */
typedef struct { int count; Term a[TERMS]; } Series;
typedef struct {
    E x,v,v0,h0;
    Series input,phase,h,b,y;
    int low,high,dir;
    bool irrational_offset;
} Tower;
static E zero(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool small(E e) {
    return cas_exact_den(e)==1 && num(e)>=-DEG && num(e)<=DEG;
}
static bool precise(E f) {
    if(op(f)<ADD) return op(f)!=REAL;
    tick();
    return precise(left(f)) && precise(right(f));
}
/* A failed coefficient operation is never evidence that a rational
   coefficient is nonzero. In particular reject any promotion to REAL. */
static E normal(E f,E x) {
    if(f==x || op(f)==NUM) return f;
    QFrac r;
    if(!precise(f) || !qf_read(f,x,&r)) return 0;
    E y=qf_expr(&r,x);
    return precise(y)?y:0;
}
static E first_exp(E f) {
    if(op(f)==EULER) return f;
    if(op(f)<ADD) return 0;
    tick();
    if(op(f)==EXP) return f;
    E a=first_exp(left(f));
    return a?a:first_exp(right(f));
}
static E outer(E f) {
    if(op(f)<ADD) return 0;
    tick();
    if(op(f)==EXP) return first_exp(left(f))?f:0;
    E a=outer(left(f));
    return a?a:outer(right(f));
}
/* Recognize small integer powers of the outer exponential. */
static int exponent(E *arg) {
    E a=*arg;
    if(op(a)==NEG) { *arg=left(a); return -1; }
    if(op(a)==MUL && small(left(a))) {
        *arg=right(a); return num(left(a));
    }
    return 1;
}
static bool insert(Series *p,E c,E u,int z) {
    if(!c || !precise(c) || !u || !precise(u)) return false;
    if(isint(c,0)) return true;
    if(z< -DEG || z>DEG) return false;
    for(int i=0;i<p->count;i++) if(p->a[i].u==u && p->a[i].z==z) {
        E v=add(p->a[i].c,c);
        if(!precise(v)) return false;
        if(isint(v,0)) p->a[i]=p->a[--p->count];
        else p->a[i].c=v;
        return true;
    }
    if(p->count==TERMS) return false;
    p->a[p->count++]=(Term){c,u,0,z};
    return true;
}
static bool product(Series *p,const Series *q,E x) {
    Series r={0};
    for(int i=0;i<p->count;i++) for(int j=0;j<q->count;j++) {
        Term a=p->a[i],b=q->a[j];
        E u=normal(add(a.u,b.u),x);
        if(!insert(&r,mul(a.c,b.c),u,a.z+b.z)) return false;
    }
    *p=r;
    return true;
}
static bool collect(Tower *w,E f,Series *p,int depth) {
    if(depth>18) return false;
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(f==w->x || k==NUM) return insert(p,f,zero(),0);
    if(k==EULER) return insert(p,one(),one(),0);
    if(k==EXP) {
        if(!first_exp(a)) return insert(p,one(),normal(a,w->x),0);
        int n=exponent(&a);
        return a==w->v && insert(p,one(),zero(),n);
    }
    if(k<ADD || k>NEG) return false;
    if(!first_exp(f)) {
        E c=normal(f,w->x);
        return c && insert(p,c,zero(),0);
    }
    if(!collect(w,a,p,depth+1)) return false;
    if(k==NEG) {
        for(int i=0;i<p->count;i++) p->a[i].c=neg(p->a[i].c);
        return true;
    }
    int mem=scratch_mark();
    Series *q=scratch(sizeof(Series));
    if(k==POW) {
        if(!small(b)) return false;
        int n=num(b);
        if(n<0) {
            if(p->count!=1) return false;
            Term t=p->a[0];
            E c=normal(t.c,w->x);
            if(!c || isint(c,0)) return false;
            p->count=0;
            if(!insert(p,power(c,b),normal(mul(b,t.u),w->x),n*t.z)) return false;
        } else {
            *q=*p; p->count=0;
            insert(p,one(),zero(),0);
            for(int i=0;i<n;i++) if(!product(p,q,w->x)) return false;
        }
    } else {
        if(!collect(w,b,q,depth+1)) return false;
        if(k==DIV) {
            if(q->count!=1) return false;
            Term *t=q->a;
            E c=normal(t->c,w->x);
            if(!c || isint(c,0)) return false;
            *t=(Term){divide(one(),c),neg(t->u),0,-t->z};
        }
        if(k==DIV || k==MUL) {
            if(!product(p,q,w->x)) return false;
        } else for(int i=0;i<q->count;i++) {
            Term t=q->a[i];
            if(!insert(p,k==ADD?t.c:neg(t.c),t.u,t.z)) return false;
        }
    }
    scratch_release(mem);
    return true;
}
/* Order the exponent group by the sign of (u-v)' at +infinity.
   This is an exact, translation-invariant total order on Q(x)/Q.
   The leading numerator suffices since QFrac denominators are monic.
   Neither point evaluation nor an independence guess is needed. */
enum { UNKNOWN=2 };
static int order(const Tower *w,E a,E b) {
    if(a==b) return 0;
    if(op(a)==NUM && op(b)==NUM) {
        int64_t p=(int64_t)num(a)*den(b),q=(int64_t)num(b)*den(a);
        return w->dir*((p>q)-(p<q));
    }
    QFrac r;
    E d=sub(a,b);
    if(!precise(d) || !qf_read(d,w->x,&r)) return UNKNOWN;
    if(qp_zero(&r.p)) return UNKNOWN; /* equal canonical slopes share a handle */
    return num(r.p.c[r.p.d])>0 ? w->dir:-w->dir;
}
static E slope(E u,E x) {
    if(op(u)==NUM) return zero();
    if(u==x) return one();
    QFrac r;
    if(!qf_read(u,x,&r) || !qf_deriv(&r,&r)) return 0;
    return qf_expr(&r,x);
}
static bool normalize(Tower *w,Series *p,bool phase) {
    for(int i=0;i<p->count;) {
        Term *t=p->a+i;
        t->c=normal(t->c,w->x);
        if(!t->c) return false;
        if(isint(t->c,0)) { *t=p->a[--p->count]; continue; }
        if(phase && t->z) return false;
        t->g=slope(t->u,w->x);
        if(!t->g) return false;
        /* Equal slopes may have different rational offsets. Multiplying
           the finitely many offsets by a common N gives distinct integer
           powers of the transcendental exp(1/N), linearly independent
           over Q(x). Only identical full arguments can cancel. */
        i++;
    }
    return true;
}
static bool extremes(const Tower *w,const Series *p,int *lo,int *hi) {
    *lo=*hi=0;
    for(int i=1;i<p->count;i++) {
        int l=order(w,p->a[i].g,p->a[*lo].g);
        int h=order(w,p->a[i].g,p->a[*hi].g);
        if(l==UNKNOWN || h==UNKNOWN) return false;
        if(l<0) *lo=i;
        if(h>0) *hi=i;
    }
    return true;
}
static E derivative(const Term *t,E x) {
    return normal(add(diff(t->c,x),mul(t->g,t->c)),x);
}
static bool prepare(Tower *w,E f) {
    if(!collect(w,w->v,&w->phase,0) || !normalize(w,&w->phase,true) ||
       !collect(w,f,&w->input,0) || !normalize(w,&w->input,false)) return false;
    E z=zero();
    w->v0=w->h0=z;
    w->dir=1;
    bool oriented=false;
    for(int i=0;i<w->phase.count;i++) {
        Term t=w->phase.a[i];
        E h=derivative(&t,w->x);
        if(!h) return false;
        if(t.g==z) {
            if(t.u==z) { w->v0=t.c; w->h0=h; }
            else if(h!=z) w->irrational_offset=true;
            if(h==z) continue;
        } else {
            if(h==z) return false;
            if(!oriented) {
                int s=order(w,t.g,z);
                if(!s || s==UNKNOWN) return false;
                w->dir=s; oriented=true;
            }
        }
        t.c=h;
        w->h.a[w->h.count++]=t;
    }
    if(oriented) return extremes(w,&w->h,&w->low,&w->high);
    /* All inner exponentials may have cancelled, e.g. exp(x)-e exp(x-1).
       Collapse Z into the inner arguments and reduce the sum jointly. */
    for(int i=0;i<w->phase.count;i++) if(w->phase.a[i].u!=z) return false;
    for(int i=0;i<w->input.count;i++) {
        Term *t=&w->input.a[i];
        t->u=normal(cas_add_mul(t->u,integer(t->z),w->v0),w->x);
        if(!t->u) return false;
        t->z=0;
    }
    return true;
}
static bool remove_term(Tower *w,E c,E u,E g) {
    if(!c || !u || !g || !precise(c)) return false;
    if(isint(c,0)) return true;
    Series *p=&w->b;
    for(int i=0;i<p->count;i++) if(p->a[i].u==u) {
        Term *a=&p->a[i];
        if(a->g!=g) return false;
        a->c=normal(sub(a->c,c),w->x);
        if(!a->c) return false;
        if(isint(a->c,0)) *a=p->a[--p->count];
        return true;
    }
    c=normal(neg(c),w->x);
    if(!c) return false;
    if(isint(c,0)) return true;
    if(p->count==TERMS) return false;
    p->a[p->count++]=(Term){c,u,g,0};
    return true;
}
/* If H=v' has support on both sides, min(Y)=min(F)-min(H).
   Otherwise a minimum below F can survive only if its rational
   coefficient y has y'/y = -(u' + k v_0'). A logarithmic derivative
   cannot equal a nonzero rational derivative, so include the one
   possible resonance u'=-k v_0'. A nonzero coefficient at an
   irrational constant exp(r), r rational nonzero, excludes resonance
   entirely because u' is rational over Q. */
static E lower(const Tower *w,E minimum,E K) {
    E g=w->h.a[w->low].g;
    int side=order(w,g,zero());
    if(side==UNKNOWN) return 0;
    if(side<0) return normal(sub(minimum,g),w->x);
    if(w->irrational_offset) return minimum;
    E r=normal(neg(mul(K,w->h0)),w->x);
    if(!r) return 0;
    int c=order(w,r,minimum);
    return c==UNKNOWN?0:c<0?r:minimum;
}
static E expression(const Tower *w,E K) {
    E z=zero(),offset=z,outer=w->v;
    if(w->v0!=z) {
        E c=normal(mul(K,w->v0),w->x);
        if(!c) return 0;
        for(int i=0;i<w->y.count;i++)
            if(normal(add(w->y.a[i].u,c),w->x)==z) offset=c;
    }
    if(offset!=z) {
        outer=z;
        for(int i=0;i<w->phase.count;i++) {
            Term t=w->phase.a[i];
            if(t.u!=z) outer=cas_add_mul(outer,t.c,unary(EXP,t.u));
        }
    }
    E sum=z;
    for(int i=0;i<w->y.count;i++) {
        Term t=w->y.a[i];
        E arg=offset==z?t.u:normal(add(t.u,offset),w->x);
        if(!arg) return 0;
        sum=cas_add_mul(sum,t.c,unary(EXP,arg));
    }
    return mul(sum,unary(EXP,mul(K,outer)));
}
static E image(const Series *p) {
    E sum=zero();
    for(int i=0;i<p->count;i++) {
        Term t=p->a[i];
        sum=cas_add_mul(sum,t.c,unary(EXP,t.u));
    }
    return sum;
}
static bool accumulate(Series *p,Series *tmp,const Series *v,const Series *q,E k,E x) {
    *tmp=*v;
    if(!product(tmp,q,x)) return false;
    for(int i=0;i<tmp->count;i++) {
        Term t=tmp->a[i];
        if(!insert(p,mul(k,t.c),t.u,0)) return false;
    }
    return true;
}
/* Often P is just a monomial multiple of U. Cancel it before the
   recurrence, so long polynomial primitives need no common denominator. */
static bool proportional(Series *p,const Series *u,E x) {
    if(p->count!=u->count) return false;
    /* U's minimum offset is zero. P consists of one slope, so its
       minimum offset identifies the entire exponential multiplier. */
    E shift=p->a[0].u;
    for(int i=1;i<p->count;i++) {
        E d=normal(sub(p->a[i].u,shift),x);
        if(op(d)!=NUM) return false;
        if(num(d)<0) shift=p->a[i].u;
    }
    E ratio=0;
    for(int i=0;i<p->count;i++) {
        Term t=p->a[i];
        E d=normal(sub(t.u,shift),x);
        int j=0;
        while(j<u->count && u->a[j].u!=d) j++;
        if(j==u->count) return false;
        E a=normal(divide(t.c,u->a[j].c),x);
        if(!a || (i && a!=ratio)) return false;
        ratio=a;
    }
    p->count=1;
    p->a[0]=(Term){ratio,shift,p->a[0].g,0};
    return true;
}
/* When several arguments share the highest slope, H=v'=U exp(o)+V,
   U=sum_i c_i(x) exp(r_i), r_i rational constants. U is nonzero, but
   its inverse need not be a Laurent polynomial in the constant powers.
   Keep the residual as B/U^r. Removing its entire highest group gives
   a forced solution term P/U^(r+1). The next numerator is
      ((B_rest U - k V P - P') U + (r+1) P U')
   over U^(r+2). Since U has slope zero the order bounds are unchanged. */
static E grouped(Tower *w,E K,bool *proved) {
    E x=w->x,ans=zero();
    Term H=w->h.a[w->high];
    Series *u=scratch(5*sizeof(Series)),*du=u+1,*v=u+2,*p=u+3,*tmp=u+4;
    for(int i=0;i<w->h.count;i++) if(w->h.a[i].g==H.g) {
        E d=normal(sub(w->h.a[i].u,H.u),x);
        if(op(d)!=NUM) return 0;
        if(num(d)<0) H=w->h.a[i];
    }
    for(int i=0;i<w->h.count;i++) {
        Term t=w->h.a[i];
        if(t.g!=H.g) { v->a[v->count++]=t; continue; }
        E d=normal(sub(t.u,H.u),x),c=normal(diff(t.c,x),x);
        if(op(d)!=NUM || !c || !insert(u,t.c,d,0) || !insert(du,c,d,0)) return 0;
    }
    E U=image(u);
    int r=0;
    for(int step=0;w->b.count;step++) {
        tick();
        int lo,hi;
        if(!extremes(w,&w->b,&lo,&hi)) return 0;
        E h=w->b.a[hi].g;
        E g=normal(sub(h,H.g),x),m=lower(w,w->b.a[lo].g,K);
        if(!g || !m || step==TERMS) return 0;
        int cmp=order(w,g,m);
        if(cmp==UNKNOWN) return 0;
        if(cmp<0) { *proved=true; return 0; }
        p->count=0;
        for(int i=0;i<w->b.count;) {
            Term t=w->b.a[i];
            if(t.g!=h) { i++; continue; }
            if(!insert(p,divide(t.c,K),normal(sub(t.u,H.u),x),0)) return 0;
            w->b.a[i]=w->b.a[--w->b.count];
        }
        if(!normalize(w,p,true) || !p->count) return 0;
        if(!proportional(p,u,x)) {
            if(!product(&w->b,u,x)) return 0;
            r++;
        }
        E piece=image(p),denominator=cas_pow_int(U,r);
        ans=cas_exact_num(piece)<0
            ?sub(ans,divide(neg(piece),denominator)):add(ans,divide(piece,denominator));
        if(!accumulate(&w->b,tmp,v,p,neg(K),x)) return 0;
        for(int i=0;i<p->count;i++) {
            Term t=p->a[i];
            E d=derivative(&t,x);
            if(!d || !insert(&w->b,neg(d),t.u,0)) return 0;
        }
        if(r && du->count) {
            if(!normalize(w,&w->b,true) || !product(&w->b,u,x) ||
               !accumulate(&w->b,tmp,du,p,integer(r),x)) return 0;
            r++;
        }
        if(!normalize(w,&w->b,true)) return 0;
    }
    return mul(ans,unary(EXP,mul(K,w->v)));
}
static E mode(Tower *w,int k,bool *proved) {
    E x=w->x,K=integer(k);
    w->b.count=w->y.count=0;
    for(int i=0;i<w->input.count;i++) if(w->input.a[i].z==k) {
        w->b.a[w->b.count++]=w->input.a[i];
        w->b.a[w->b.count-1].z=0;
    }
    if(!k) {
        E f=image(&w->b);
        if(!precise(f)) return 0;
        return first_exp(f)?multilogs_int(f,x,proved):risch_base(f,x);
    }
    Term H=w->h.a[w->high];
    for(int i=0;i<w->h.count;i++) if(i!=w->high && w->h.a[i].g==H.g)
        return grouped(w,K,proved);
    E lead=normal(mul(K,H.c),x);
    if(!lead || isint(lead,0)) return 0;
    while(w->b.count) {
        tick();
        int lo,hi;
        if(!extremes(w,&w->b,&lo,&hi)) return 0;
        Term top=w->b.a[hi];
        E g=normal(sub(top.g,H.g),x),m=lower(w,w->b.a[lo].g,K);
        if(!g || !m) return 0;
        int c=order(w,g,m);
        if(c==UNKNOWN) return 0;
        if(c<0) { *proved=true; return 0; }
        /* The order need not be Archimedean. A step or storage cap
           cannot replace the lower-bound proof. */
        if(w->y.count==TERMS) return 0;
        Term t={normal(divide(top.c,lead),x),normal(sub(top.u,H.u),x),g,0};
        if(!t.c || !t.u || isint(t.c,0)) return 0;
        w->y.a[w->y.count++]=t;
        w->b.a[hi]=w->b.a[--w->b.count];
        if(!remove_term(w,derivative(&t,x),t.u,g)) return 0;
        for(int i=0;i<w->h.count;i++) if(i!=w->high) {
            Term b=w->h.a[i];
            E u=normal(add(t.u,b.u),x),d=normal(add(g,b.g),x);
            if(!remove_term(w,mul(K,mul(t.c,b.c)),u,d)) return 0;
        }
    }
    return expression(w,K);
}
E hyperexp_int(E f,E x,bool *proved) {
    E z=outer(f);
    if(!z) return 0;
    E v=left(z);
    exponent(&v);
    int mem=scratch_mark();
    Tower *w=scratch(sizeof(Tower));
    w->x=x; w->v=v;
    E result=0;
    if(prepare(w,f)) {
        result=zero();
        for(int i=0;i<w->input.count;i++) {
            int k=w->input.a[i].z,j=0;
            while(j<i && w->input.a[j].z!=k) j++;
            if(j<i) continue;
            int saved=scratch_mark();
            E y=mode(w,k,proved);
            scratch_release(saved);
            if(!y) { result=0; break; }
            result=add(result,y);
        }
    }
    scratch_release(mem);
    return result && precise(result)?result:0;
}
