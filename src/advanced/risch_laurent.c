/* Liouville reduction of iterated exponential sums. The lower field
   is C(x) with a finite lattice of exp(P), P in Q(x) modulo constants.
   Use P itself to index a monomial, without expanding an integral basis.
   On a real cell, U+iV is a finite Laurent sum with rational coefficients
   plus a rational drift and rational multiples of real logarithms.
   Distinct nonconstant Laurent parts of exp(U+iV) separate characters:
   a logarithmic derivative has degree <=0 for any monomial order,
   whereas the derivative of such a difference has positive degree
   for a suitable order. Project onto this character in Liouville's
   equation, divide by it and take a normalized trace over any algebraic
   extensions. Constant Laurent coefficients in all remaining independent
   generators give a necessary equation over the lower field,
         DY + (DU+i DV)Y = sum A_P exp(P).
   A nonunit irreducible Laurent polynomial cannot divide its derivative:
   comparison of two terms would give dlog R=d(P-Q) for a rational R
   and nonconstant P-Q. Thus any denominator would create a pole one
   order higher in DY, so Y itself must be a finite Laurent sum.

   A pair represents S+i C. The real primitive is Im(Y exp(U+iV)). */
#include "radfield.h"
#include "wave.h"

enum { TERMS=2*MODES, STEPS=64 };
typedef struct { E s,c; } Pair;
typedef struct { E key,degree; Pair v; } Term;
typedef struct { int n; Term t[TERMS]; } Polynomial;
typedef struct { E body,logs,rate; } Offset;
typedef struct { Offset re,im; Pair *v; } Direction;
typedef struct {
    E x,site;
    const Tower *rad;
    Series *m;
    Direction *axis;
    int n;
    E keys[TERMS],degrees[TERMS];
} Lattice;
static E z(void) { return integer(0); }
static bool zero(E a) { return isint(a,0); }
static bool less(E a,E b) { return (int64_t)num(a)*den(b)<(int64_t)num(b)*den(a); }

static __attribute__((noinline)) E reduce(E f,E x) {
    if(op(f)==NUM) return f;
    int saved=mark();
    QFrac q;
    return retain_expr(saved,qf_read(f,x,&q)?qf_expr(&q,x):0);
}
static E field_scalar(E f,E x,const Tower *c) {
    return c?rad_laurent_scalar(c,f):reduce(f,x);
}
static E normal(const Lattice *s,E f) {
    return field_scalar(f,s->x,s->rad);
}
/* P -> P'(t) is an additive weight on the exponent lattice. Choose
   t exactly, avoiding ties except between rational translates.
   For distinct rational constants c_j the exp(c_j) are independent
   over Q(i,x): clear denominators by writing them as powers of
   exp(1/N), which is transcendental. Thus such leading terms cannot
   cancel. To find polynomial answers prefer the largest translation
   in a tie. A non-polynomial quotient in the constant field can end
   this search without establishing any obstruction. */
static E evaluate(const QPoly *p,E t) {
    E a=p->c[p->d];
    for(int i=p->d-1;i>=0;i--) {
        a=add(mul(t,a),p->c[i]);
        if(op(a)!=NUM) return 0;
    }
    return a;
}
static __attribute__((noinline)) E degree(const Lattice *s,E p,E site) {
    E x=s->x;
    if(op(p)==NUM) return z();
    if(s->rad) return rad_laurent_degree(s->rad,p,site);
    int saved=mark();
    QFrac q;
    if(!qf_read(p,x,&q) || !qf_deriv(&q,&q)) return 0;
    E a=evaluate(&q.p,site),b=evaluate(&q.q,site);
    E w=a && b && !zero(b)?divide(a,b):0;
    return retain_expr(saved,w && op(w)==NUM?w:0);
}
static bool order(Lattice *s,int start) {
    int saved=mark();
    for(int i=start;i<12;i++) {
        rewind_pool(saved);
        E t=i==11?divide(integer(1),integer(2)):integer(i%2?(i+1)/2:-i/2);
        s->site=t;
        int j=0;
        for(;j<s->n;j++) {
            E d=degree(s,s->keys[j],t);
            if(!d || zero(d)) break;
            int k=0;
            for(;k<j;k++) if(s->degrees[k]==d) {
                E c=normal(s,sub(s->keys[k],s->keys[j]));
                if(!c || op(c)!=NUM || zero(c)) break;
            }
            if(k<j) break;
            s->degrees[j]=d;
        }
        if(j==s->n) return true;
    }
    return false;
}
static bool direction(Lattice *s,E f,Offset *offset,Pair *c,bool imag) {
    E x=s->x,body=z();
    int mem=scratch_mark();
    Series *v=curve_expand(f);
    if(!v) body=f;
    else for(int j=0;j<v->n;j++) {
        Mode m=v->t[j];
        if(!zero(m.b) || !zero(m.u)) return false;
        if(zero(m.v)) { body=add(body,m.a);continue; }
        E key=normal(s,m.v);
        if(!key || op(key)==NUM) return false;
        int i=0;
        while(i<s->n && s->keys[i]!=key) i++;
        if(i==s->n) {
            if(c || i==TERMS) return false;
            s->keys[s->n++]=key;
        }
        if(c) {
            E *r=imag?&c[i].c:&c[i].s;
            E a=normal(s,*r?add(*r,m.a):m.a);
            if(!a) return false;
            *r=zero(a)?0:a;
        }
    }
    scratch_release(mem);
    if(!offset) return true;
    offset->logs=z();
    offset->body=s->rad?rad_offset(s->rad,body,&offset->logs):wave_body(body,x,&offset->logs);
    if(!offset->body) return false;
    offset->body=normal(s,offset->body);
    offset->rate=normal(s,diff(body,x));
    return offset->body && offset->rate;
}
/* A failed exact comparison never establishes distinct characters. */
static bool match(const Lattice *s,const Pair *a,const Pair *b,bool flip,bool *ok) {
    for(int i=0;i<s->n;i++) {
        if(a[i].s!=b[i].s) {
            if(!a[i].s || !b[i].s) return false;
            E delta=normal(s,sub(a[i].s,b[i].s));
            if(!delta) { *ok=false;return false; }
            if(!zero(delta)) return false;
        }
        E v=a[i].c,w=b[i].c;
        if(v==w && (!v || !flip)) continue;
        if(!v || !w) return false;
        E e=normal(s,flip?add(v,w):sub(v,w));
        if(!e) { *ok=false;return false; }
        if(!zero(e)) return false;
    }
    return true;
}
static bool equal_offset(const Lattice *s,Offset a,Offset b,bool flip) {
    E x=s->x;
    if(!wave_same_log(flip?neg(a.logs):a.logs,b.logs,x)) return false;
    if(!flip && a.body==b.body) return true;
    E q=normal(s,flip?add(a.body,b.body):sub(a.body,b.body));
    return q && zero(q);
}
static E coefficient(const Lattice *s,E b,E dp) {
    E x=s->x;
    return b?normal(s,add(diff(b,x),mul(dp,b))):z();
}
static bool divide_pair(Pair *y,Pair t,Pair d,E x,const Tower *r) {
    E a=t.s,b=t.c,u=d.s,v=d.c;
    if(r) {
        E k=zero(u)?v:u;
        E m=rad_laurent_ratio(r,a,k),n=rad_laurent_ratio(r,b,k);
        if(m && n && (zero(u) || zero(v))) {
            *y=zero(u)?(Pair){n,neg(m)}:(Pair){m,n};
            return true;
        }
        if(!zero(u) && !zero(v)) {
            if(m && zero(field_scalar(cas_sub_mul(b,v,m),x,r))) {
                *y=(Pair){m,z()};return true;
            }
            if(n && zero(field_scalar(cas_add_mul(a,v,n),x,r))) {
                *y=(Pair){z(),n};return true;
            }
        }
    }
    if(zero(u)) { y->s=field_scalar(divide(b,v),x,r); y->c=field_scalar(divide(neg(a),v),x,r); }
    else if(zero(v)) { y->s=field_scalar(divide(a,u),x,r); y->c=field_scalar(divide(b,u),x,r); }
    else {
        E n=add(mul(u,u),mul(v,v));
        y->s=field_scalar(divide(add(mul(a,u),mul(b,v)),n),x,r);
        y->c=field_scalar(divide(sub(mul(b,u),mul(a,v)),n),x,r);
    }
    return y->s && y->c;
}
static Pair minus_product(Pair h,Pair d,Pair t) {
    return (Pair){add(cas_sub_mul(h.s,d.s,t.s),mul(d.c,t.c)),
                  sub(cas_sub_mul(h.c,d.s,t.c),mul(d.c,t.s))};
}
/* Distinct rational translates are independent over Q(i,x). Retain
   separate terms, so a polynomial quotient in exp(1/N) can be
   reconstructed without expanding the common denominator N. */
static bool insert(Polynomial *f,const Lattice *s,E key,E d,Pair a) {
    if(!d || op(d)!=NUM || !key) return false;
    if(zero(a.s) && zero(a.c)) return true;
    int i=0;
    for(;i<f->n;i++) if(f->t[i].degree==d) {
        Term b=f->t[i];
        E q=key==b.key?z():normal(s,sub(key,b.key));
        if(!q || op(q)!=NUM) return false;
        if(!zero(q)) continue;
        if(s->rad) {
            a.s=normal(s,a.s);
            a.c=normal(s,a.c);
            if(!a.s || !a.c) return false;
        }
        a.s=add(a.s,b.v.s);
        a.c=add(a.c,b.v.c);
        break;
    }
    a.s=normal(s,a.s);
    a.c=normal(s,a.c);
    if(!a.s || !a.c) return false;
    if(zero(a.s) && zero(a.c)) {
        if(i<f->n) f->t[i]=f->t[--f->n];
        return true;
    }
    if(i==TERMS) return false;
    f->t[i]=(Term){key,d,a};
    if(i==f->n) f->n++;
    return true;
}
static int extreme(const Polynomial *p,bool high) {
    int i=0;
    for(int j=1;j<p->n;j++) if(less(p->t[i].degree,p->t[j].degree)==high) i=j;
    return i;
}
static int leading(const Polynomial *p,const Lattice *s) {
    int i=extreme(p,true);
    for(int j=0;j<p->n;j++) if(i!=j && p->t[i].degree==p->t[j].degree) {
        E q=normal(s,sub(p->t[i].key,p->t[j].key));
        if(!q || op(q)!=NUM || zero(q)) return -1;
        if(less(q,z())) i=j;
    }
    return i;
}
static E solve(const Lattice *s,int index,Polynomial *f,bool *bad) {
    Direction *d=s->axis+index;
    E x=s->x;
    if(!f->n) return z();
    Polynomial *p=scratch_try(sizeof *p);
    if(!p) return 0;
    for(int i=0;i<s->n;i++) {
        Pair c=d->v[i];
        if(!c.s && !c.c) continue;
        E k=s->keys[i],dp=diff(k,x);
        E a=coefficient(s,c.s,dp),b=coefficient(s,c.c,dp);
        if(!a || !b || (zero(a)&&zero(b))) return 0;
        p->t[p->n++]=(Term){k,s->degrees[i],{a,b}};
    }
    if(!p->n) return 0;
    int h=extreme(p,true);
    bool reverse=less(p->t[h].degree,z());
    if(reverse) {
        for(int i=0;i<p->n;i++) p->t[i].degree=neg(p->t[i].degree);
        for(int i=0;i<f->n;i++) f->t[i].degree=neg(f->t[i].degree);
    }
    h=leading(p,s);
    if(h<0) return 0;
    Term top=p->t[h];
    E bottom=p->t[extreme(p,false)].degree;
    E low=f->t[extreme(f,false)].degree;
    /* The leading product cannot cancel. A negative trailing order
       similarly fixes the bottom. If all orders are positive, a lower
       term must solve a rational homogeneous equation dlog Y_Q =
       -d(U0+Q+iV0). Its imaginary log residues must vanish and its
       rational drift must be constant. Hence weight(Q)=-weight(U0). */
    if(less(bottom,z())) {
        low=sub(low,bottom);
        if(op(low)!=NUM) return 0;
    } else if(zero(d->im.rate)) {
        E k=degree(s,d->re.body,s->site);
        if(!k) return 0;
        if(!reverse) k=neg(k);
        if(op(k)!=NUM) return 0;
        if(less(k,low)) low=k;
    }
    E total=z();
    Mode ref=s->m->t[index];
    for(int step=0;f->n;step++) {
        tick();
        if(step>=STEPS) return 0;
        int i=leading(f,s);
        if(i<0) return 0;
        Term b=f->t[i];
        f->t[i]=f->t[--f->n];
        E dkey=sub(b.degree,top.degree);
        if(op(dkey)!=NUM) return 0;
        if(less(dkey,low)) { *bad=true;return 0; }
        E key=normal(s,sub(b.key,top.key));
        Pair a;
        if(!key || !divide_pair(&a,b.v,top.v,x,s->rad)) return 0;
        Pair v={add(d->re.rate,diff(key,x)),d->im.rate};
        Pair t={neg(diff(a.s,x)),neg(diff(a.c,x))};
        bool last=!f->n && bottom==top.degree && dkey==low;
        if(!insert(f,s,key,dkey,minus_product(t,v,a))) return 0;
        /* At the lower bound a one-degree solution has no term
           below it. Its homogeneous equation must hold even at
           the highest power in a rational translation: expand
           the forced quotient at exp(1/N)=infinity. The
           derivation acts on the coefficients of this series. */
        if(last && f->n) { *bad=true;return 0; }
        for(int j=0;j<p->n;j++) if(j!=h) {
            Term u=p->t[j];
            Pair q=minus_product((Pair){z(),z()},u.v,a);
            if(!insert(f,s,normal(s,add(key,u.key)),add(dkey,u.degree),q)) return 0;
        }
        E phase=add(ref.v,key);
        E w=add(mul(a.s,unary(SIN,ref.u)),mul(a.c,unary(COS,ref.u)));
        total=cas_add_mul(total,unary(EXP,phase),w);
    }
    return total;
}
/* For an ordinary mode in a product-to-sum expansion use only
   constructive lower-field results. It cannot cancel a nonzero
   Laurent direction. */
static E lower(Mode t,E x) {
    if(!zero(t.u) || !zero(t.b)) return 0;
    if(zero(t.v)) return rational_int(t.a,x);
    E y=0;
    if(rational_rde(diff(t.v,x),t.a,x,&y)!=1) return 0;
    return mul(y,unary(EXP,t.v));
}
static E groups(Lattice *s,bool *proved) {
    Series *m=s->m;
    uint32_t done=0;
    E total=z();
    bool missing=false;
    for(int i=0;i<m->n;i++) if(!(done&(1u<<i))) {
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        Direction *a=s->axis+i;
        bool real=false,imag=false;
        for(int k=0;k<s->n;k++) {
            if(a->v[k].c) imag=true;
            if(a->v[k].s) real=true;
        }
        bool bad=false,independent=true;
        E y=0;
        if(!real && !imag) y=lower(m->t[i],s->x);
        else {
            if(!imag && zero(a->im.rate) && !zero(m->t[i].u)) independent=false;
            Polynomial *f=scratch_try(sizeof *f);
            if(!f) return 0;
            for(int j=0;j<m->n;j++) {
                Direction *b=s->axis+j;
                bool direct=match(s,a->v,b->v,false,&independent);
                bool reverse=match(s,a->v,b->v,true,&independent);
                if(!direct && !reverse) continue;
                bool flip=false;
                if(!direct || !equal_offset(s,a->im,b->im,false)) {
                    if(!reverse || !equal_offset(s,a->im,b->im,true)) {
                        independent=false;continue;
                    }
                    flip=true;
                }
                if(!wave_same_log(a->re.logs,b->re.logs,s->x) || (done&(1u<<j))) {
                    independent=false;continue;
                }
                E key=normal(s,sub(b->re.body,a->re.body));
                Mode t=m->t[j];
                Pair v={flip?t.b:neg(t.b),t.a};
                if(!key || !insert(f,s,key,degree(s,key,s->site),v)) return 0;
                done|=1u<<j;
            }
            if(!(done&(1u<<i))) return 0;
            y=solve(s,i,f,&bad);
        }
        scratch_release(mem);
        y=retain_expr(saved,y);
        if(y) total=add(total,y);
        else if(bad && independent) { *proved=true;return 0; }
        else missing=true;
    }
    return missing?0:total;
}
static bool nested(E f,bool inner) {
    int k=op(f);
    if(k<ADD) return false;
    tick();
    if(inner && k==EXP) return true;
    if(k==EXP || k==COS || k==SIN || k==COSH || k==SINH)
        return nested(left(f),true);
    if(k>NEG) return false;
    return nested(left(f),inner) || (right(f) && nested(right(f),inner));
}

/* One more exponential level. Z = exp(P), W = exp(Z), P in Q(x).
   Write each phase as A + n Z + a W where A is rational plus logs.
   The real coefficients of W must agree, the circular phases must be
   identical up to sign, and A may differ only by rational shifts. */
typedef struct { E drift,body,logs,n,a; } Deep;
static __attribute__((noinline)) bool deep_phase(E f,E x,E *base,Deep *t) {
    *t=(Deep){z(),0,0,z(),z()};
    int mem=scratch_mark();
    Series *v=curve_expand(f);
    if(!v) t->drift=f;
    else for(int i=0;i<v->n;i++) {
        Mode m=v->t[i];
        if(!zero(m.u) || !zero(m.b)) return false;
        if(zero(m.v)) t->drift=add(t->drift,m.a);
        else {
            bool high=op(m.v)==EXP;
            E key=high?left(m.v):m.v;
            if(op(m.a)!=NUM || (*base && *base!=key)) return false;
            *base=key;
            E *a=high?&t->a:&t->n;
            *a=add(*a,m.a);
            if(op(*a)!=NUM) return false;
        }
    }
    scratch_release(mem);
    t->body=wave_body(t->drift,x,&t->logs);
    return t->body!=0;
}
/* At each W degree retain distinct rational shifts R in exp(R).
   A difference constant in x needs a larger coefficient field. */
static bool deep_add(Polynomial *p,E x,E r,E n,Pair v) {
    if(!r || op(n)!=NUM) return false;
    int i=0;
    for(;i<p->n;i++) if(p->t[i].degree==n) {
        Term b=p->t[i];
        E d=r==b.key?z():reduce(sub(r,b.key),x);
        if(!d) return false;
        if(zero(d)) {
            v.s=add(v.s,b.v.s);
            v.c=add(v.c,b.v.c);
            break;
        }
        if(op(d)==NUM) return false;
    }
    v.s=reduce(v.s,x);
    v.c=reduce(v.c,x);
    if(!v.s || !v.c) return false;
    if(zero(v.s) && zero(v.c)) {
        if(i<p->n) p->t[i]=p->t[--p->n];
        return true;
    }
    if(i==TERMS) return false;
    p->t[i]=(Term){r,n,v};
    if(i==p->n) p->n++;
    return true;
}
/* The leading term of the character rate is (a+i b) P' Z W.
   A logarithmic derivative cannot have positive W-degree. Thus the
   character (and its conjugate if b!=0) separates as above. Over
   C(x)(exp(R)), work in W^(1/d) clearing all denominators of n.
   A nonunit irreducible in this Laurent ring cannot divide its
   derivative: the ratio of two coefficients would have logarithmic
   derivative k P' Z with k!=0, impossible by its positive Z-degree.
   Therefore a solution is polynomial in these powers. Each highest
   coefficient is forced by division by (a+i b)P' Z, so it belongs
   to the lower Laurent ring too. At degree j below the forcing the
   homogeneous rate contains (j+i h)P' Z, excluding j!=0 by the same
   argument. Taking min(0, lowest forcing degree) is conservative. */
static __attribute__((noinline)) E deep_wave(Series *m,E x,bool *proved) {
    E base=0,u=m->t[0].u;
    Deep a,b;
    if(!deep_phase(u,x,&base,&b) || !deep_phase(m->t[0].v,x,&base,&a)
       || !base || (zero(a.a) && zero(b.a))) return 0;
    E P=reduce(base,x);
    if(!P || op(P)==NUM) return 0;
    E d=reduce(diff(P,x),x);
    E du=reduce(diff(b.drift,x),x),dv=reduce(diff(a.drift,x),x);
    if(!d || zero(d) || !du || !dv) return 0;
    Polynomial *p=scratch_try(sizeof *p);
    if(!p) return 0;
    for(int i=0;i<m->n;i++) {
        Mode t=m->t[i];
        bool flip=t.u!=u;
        if(flip && t.u!=neg(u)) return 0;
        Deep g=a;
        if(i && t.v!=m->t[0].v && !deep_phase(t.v,x,&base,&g)) return 0;
        if(a.a!=g.a || !wave_same_log(a.logs,g.logs,x)) return 0;
        E r=reduce(sub(g.body,a.body),x);
        if(!deep_add(p,x,r,g.n,(Pair){flip?t.b:neg(t.b),t.a})) return 0;
    }
    if(!p->n) return z();
    Pair top={mul(a.a,d),mul(b.a,d)};
    E low=p->t[extreme(p,false)].degree;
    if(less(z(),low)) low=z();
    E total=z();
    for(int step=0;p->n;step++) {
        tick();
        if(step>=STEPS) return 0;
        int i=extreme(p,true);
        Term t=p->t[i];
        p->t[i]=p->t[--p->n];
        E n=sub(t.degree,integer(1));
        if(op(n)!=NUM) return 0;
        if(less(n,low)) {
            if(!zero(b.a) || zero(u)) *proved=true;
            return 0;
        }
        E key=reduce(sub(t.key,P),x);
        Pair y;
        if(!key || !divide_pair(&y,t.v,top,x,NULL)) return 0;
        Pair v={add(dv,diff(key,x)),du};
        Pair q={mul(n,d),mul(b.n,d)};
        Pair dy={neg(diff(y.s,x)),neg(diff(y.c,x))};
        if(!deep_add(p,x,key,n,minus_product(dy,v,y)) ||
           !deep_add(p,x,t.key,n,minus_product((Pair){z(),z()},q,y))) return 0;
        E shift=sub(n,a.n);
        if(op(shift)!=NUM) return 0;
        E r=cas_add_mul(key,shift,unary(EXP,base));
        E w=add(mul(y.s,unary(SIN,u)),mul(y.c,unary(COS,u)));
        total=cas_add_mul(total,unary(EXP,add(m->t[0].v,r)),w);
    }
    return total;
}

static E laurent(E f,E x,const Tower *rad,bool *proved) {
    Series *m=curve_expand(f);
    if(!m || (!rad && !wave_source(f,x))) return 0;
    if(!m->n) return z();
    if(nested(m->t[0].u,false) || nested(m->t[0].v,false)) return rad?0:deep_wave(m,x,proved);
    Lattice *s=scratch_try(sizeof *s);
    if(!s) return 0;
    s->x=x;
    s->rad=rad;
    s->m=m;
    for(int i=0;i<m->n;i++) {
        Mode t=m->t[i];
        if(!direction(s,t.v,NULL,NULL,false) || !direction(s,t.u,NULL,NULL,true)) return 0;
    }
    if(!s->n) return 0;
    s->axis=scratch_try(m->n*sizeof *s->axis);
    if(!s->axis) return 0;
    for(int i=0;i<m->n;i++) {
        Mode t=m->t[i];
        Direction *a=s->axis+i;
        a->v=scratch_try(s->n*sizeof *a->v);
        if(!a->v || !direction(s,t.v,&a->re,a->v,false)
           || !direction(s,t.u,&a->im,a->v,true)
           || !normal(s,t.a) || !normal(s,t.b)) return 0;
    }
    /* A valid order on the initial support can still identify two
       different powers in an intermediate residual. Try again at
       other exact specializations (3 and 1/2). Neither
       collision nor exhaustion proves non-elementarity. */
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    for(int i=0;i<3;i++) {
        if(!order(s,i==2?11:i?5:0)) return 0;
        E y=groups(s,proved);
        if(y || *proved) return y;
        rewind_pool(saved);
        scratch_release(mem);
    }
    return 0;
}

E risch_laurent(E f,E x,bool *proved) {
    return nested(f,false)?laurent(f,x,NULL,proved):0;
}
E risch_rad_laurent(E f,E x,E lo,E hi,bool *proved) {
    if(!nested(f,false)) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Tower *c=rad_laurent_input(f,x,lo,hi);
    E y=c?laurent(f,x,c,proved):0;
    scratch_release(mem);
    return retain_expr(saved,y);
}
