/* Exponentials of finite Fourier sums over a primitive tower K.
   Order rational phases by eventual sign after suppressing the
   constant part at infinity. Break ties by the actual rational shift.
   Distinct shifts give linearly independent exp(i c) over algebraic
   numbers by Lindemann-Weierstrass. They stay independent over K:
   the algebraic base is over Q(x), and the primitive generators
   are algebraically independent even over the complex constants.
   The tie breaker permits exact Laurent arithmetic in these constants.
   It is NOT a differential monomial order for proving obstructions.

   A basis of the finitely generated phase lattice gives independent
   T_j=exp(i P_j) over K. Otherwise logarithmic differentiation of a
   shortest relation gives a logarithmic derivative i D(P) for nonzero
   P. For rational P, descend through primitive extensions by leading
   coefficients, then through algebraic ones by norm. This is impossible
   since dP has a multiple pole. The logarithmic case is treated below.
   Equally, no nonunit irreducible in the
   Laurent ring is invariant (compare extreme terms).

   Write U for a real Fourier sum and H=DU, with highest phase h>0.
   Since a logarithmic derivative in K(T) has degree <=0, Z=exp(U)
   is a further exponential monomial. Projection to Z in Liouville's
   equation after trace forces DY+H Y=R in K(T) for the input R Z.
   Normality excludes all denominators in Y except monomials. Its
   leading term is forced by leading(R)/leading(H). By conjugation
   the solution is real (a homogeneous solution is impossible), so
   its leading phase must be >=0. Remove both conjugate terms and
   repeat. Only exact inconsistencies prove non-elementarity. */
#include "angle_field.h"
#include "wave.h"

static E z(void) { return integer(0); }
static bool zero(E a) { return isint(a,0); }

/* Phases may be rational in independent real logarithms as well.
   Suppose i DP = dlog H over the complexified log tower. In a
   primitive variable every finite prime is normal. At such a prime
   a derivative has no simple pole as its highest pole, whereas dlog H
   has integer multiplicity. Descending, each removed log contributes
   i*c*dlog R for a real constant c: the remaining multiplicities on
   that side are purely imaginary. They cannot cancel nonzero integer
   multiplicities. Thus H descends and DP has no finite poles in this
   variable. All logarithmic derivatives are bounded at infinity, so DP
   descends too, forcing P affine with constant slope. The same residue comparison
   over C(x) forces H constant, hence P constant. Extra independent
   primitives and algebraic bases descend first by leading coefficient
   and norm, respectively. Never include atan in a phase: exp(i atan x)
   is algebraic.

   Order by the first nonconstant Laurent term in the highest generator
   present. Its coefficient is ordered by ordinary successive Laurent
   leading terms. Five balanced base-64 digits encode the degrees
   (-31..31) for exact elimination of parameter offsets. */
static __attribute__((noinline)) E bottom(E v,E x,int *key,E *lead) {
    QFrac q;
    if(!qf_read(v,x,&q)) return 0;
    E u=qf_expr(&q,x);
    if(!*key && q.p.d==q.q.d && q.q.d &&
       !qp_addmul(&q.p,&q.q,0,neg(q.p.c[q.p.d]))) return 0;
    *key=64*(*key)+q.p.d-q.q.d;
    *lead=q.p.c[q.p.d];
    return u;
}
static E order(Field *k,E v,int *key,E *lead) {
    *key=0;
    if(!contains_kind(v,LOG)) return bottom(v,k->x,key,lead);
    if(contains_kind(v,ATAN) || contains_kind(v,SQRT)) return 0;
    E u=field_value(k,v);
    if(k->bad) return 0;
    int mem=scratch_mark();
    Frac *q=scratch_try(sizeof *q);
    if(!q) return 0;
    v=u;
    bool ok=true;
    while(!k->algebraic && k->lower) {
        k=k->lower;
        *key*=64;
        if(!depends(v,k->t)) continue;
        if(op(k->t)!=LOG || !field_expand(k,v,q)) { ok=false; break; }
        int d=q->p.d,e=q->q.d;
        E b=q->q.c[e];
        v=field_calc(k,DIV,q->p.c[d],b);
        if(!*key && d==e && d) {
            E r;
            do {
                --d;
                r=field_calc(k,SUB,q->p.c[d],field_calc(k,MUL,v,q->q.c[d]));
            } while(d && zero(r));
            if(!zero(r)) v=field_calc(k,DIV,r,b);
            else d=e;
        }
        if(k->bad || d-e>31 || d-e< -31) { ok=false; break; }
        *key+=d-e;
    }
    scratch_release(mem);
    return ok && bottom(v,k->x,key,lead)?u:0;
}
static E phase(Field *k,E v,int *sign) {
    E lead;
    int key;
    E u=order(k,v,&key,&lead);
    if(!u) { k->bad=true; return z(); }
    int weight=key?2:1;
    *sign=zero(lead)?0:num(lead)>0?weight:-weight;
    return u;
}

#define PLUS(a,b) field_calc(k,ADD,a,b)
#define MINUS(a,b) field_calc(k,SUB,a,b)
#define TIMES(a,b) field_calc(k,MUL,a,b)
#define OVER(a,b) field_calc(k,DIV,a,b)

/* In the absence of a common translation, v stores an additive real
   constant. Equal shifts can always be merged. Unequal shifts may
   coincide after specialization, so never infer a nonzero leading
   coefficient from a whole group of such terms. */
static void insert(Field *k,Series *s,E u,E a,E b,E shift) {
    int sign=0;
    u=phase(k,u,&sign);
    if(k->bad) return;
    for(int i=0;i<s->n;i++) if(s->t[i].u==u && s->t[i].v==shift) {
        Mode *p=s->t+i;
        p->a=PLUS(p->a,a); p->b=PLUS(p->b,b);
        if(zero(p->a) && zero(p->b)) *p=s->t[--s->n];
        return;
    }
    if(zero(a) && zero(b)) return;
    if(s->n>=MODES) { k->bad=true; return; }
    s->t[s->n++]=(Mode){shift,u,a,b};
}
static int top(Field *k,const Series *s) {
    int i=0,sign=0;
    for(int j=1;j<s->n && !k->bad;j++) {
        phase(k,sub(s->t[j].u,s->t[i].u),&sign);
        if(sign>0) i=j;
    }
    if(s->t[i].v) for(int j=0;j<s->n && !k->bad;j++) if(i!=j) {
        phase(k,sub(s->t[i].u,s->t[j].u),&sign);
        if(sign!=2) k->bad=true;
    }
    return i;
}
static void derivative(Field *k,Series *s,E u,E a,E b,E shift) {
    E h=field_diff(k,u);
    E r=MINUS(field_diff(k,a),TIMES(h,b));
    E i=PLUS(field_diff(k,b),TIMES(h,a));
    insert(k,s,u,r,i,shift);
}
static void subtract_product(Field *k,Series *r,const Series *h,E u,E a,E b,E shift) {
    for(int j=0;j<h->n && !k->bad;j++) {
        Mode m=h->t[j];
        E v=MINUS(TIMES(b,m.b),TIMES(a,m.a));
        E w=PLUS(TIMES(a,m.b),TIMES(b,m.a));
        insert(k,r,add(u,m.u),v,neg(w),shift?add(shift,m.v):0);
    }
}
static void remove_mode(Field *k,Series *r,const Series *h,E u,E a,E b,E shift) {
    derivative(k,r,u,neg(a),neg(b),shift);
    subtract_product(k,r,h,u,a,b,shift);
}

/* Coefficients at the highest *moving* phase. Keep the shifts formal. */
static Series *leading(Field *k,const Series *s,E u) {
    Series *t=scratch_try(sizeof *t);
    if(!t) return NULL;
    for(int j=0;j<s->n && !k->bad;j++) {
        Mode m=s->t[j];
        int sign=0;
        m.u=phase(k,sub(m.u,u),&sign);
        if(sign>=-1 && sign<=1) t->t[t->n++]=m;
    }
    return !k->bad && t->n ? t:NULL;
}
static E component(const Series *s,E center,bool imag) {
    E v=z();
    for(int j=0;j<s->n;j++) {
        Mode m=s->t[j];
        E c=sub(m.u,center);
        bool minus=cas_exact_num(c)<0;
        if(minus) c=neg(c);
        E a=mul(imag?m.b:m.a,unary(COS,c));
        E b=mul(imag?m.a:m.b,unary(SIN,c));
        if(minus) b=neg(b);
        v=add(v,imag?add(a,b):sub(a,b));
    }
    return v;
}

/* The moving degrees coincide. Y must be A/B, a scalar with respect
   to all moving phases. Its leading shift, unlike its moving degree,
   may be negative (e.g. 1/cos(1)). Test the full residual after
   clearing B^2, without assuming the quotient a Laurent polynomial. */
static E scalar_term(Field *k,const Series *r,const Series *h,E u,bool *proved) {
    Series *a=leading(k,r,u),*b=leading(k,h,u);
    Series *c=scratch_try(sizeof *c),*t=scratch_try(sizeof *t);
    if(!a || !b || !c || !t) return 0;
    for(int i=0;i<a->n && !k->bad;i++) {
        Mode m=a->t[i];
        remove_mode(k,c,h,m.u,m.a,m.b,0);
    }
    for(int i=0;i<b->n && !k->bad;i++) {
        Mode m=b->t[i];
        subtract_product(k,c,r,m.u,neg(m.a),neg(m.b),0);
    }
    /* C=R B-H A-D A. Every nonconstant phase would survive in
       C B + A D B because B has only constant phases. */
    for(int i=0;i<c->n && !k->bad;i++)
        if(op(c->t[i].u)!=NUM) { *proved=true; return 0; }
    for(int i=0;i<b->n && !k->bad;i++) {
        Mode m=b->t[i];
        subtract_product(k,t,c,m.u,m.a,m.b,0);
        subtract_product(k,t,a,m.u,field_diff(k,m.a),field_diff(k,m.b),0);
    }
    if(k->bad) return 0;
    if(t->n) { *proved=true; return 0; }
    /* Uniqueness and conjugation prove A/B real. */
    E center=z();
    if(b->n==2) {
        E mid=mul(rat(1,2),add(b->t[0].u,b->t[1].u));
        if(op(mid)==NUM) center=mid;
    }
    E x=component(b,center,false),y=component(b,center,true);
    E v=component(a,center,false),w=component(a,center,true);
    if(zero(y)) return divide(v,x);
    if(zero(x)) return divide(w,y);
    return divide(add(mul(v,x),mul(w,y)),add(mul(x,x),mul(y,y)));
}
static E reduce(Field *k,Series *r,const Series *h,bool *proved) {
    if(k->bad || !h->n) return 0;
    Mode p=h->t[top(k,h)];
    if(k->bad || op(p.u)==NUM) return 0;
    E norm=PLUS(TIMES(p.a,p.a),TIMES(p.b,p.b));
    E y=z();
    for(int m=0;r->n;m++) {
        if(m>=MODES || k->bad) return 0;
        Mode v=r->t[top(k,r)];
        int sign=0;
        E u=phase(k,sub(v.u,p.u),&sign);
        if(k->bad) return 0;
        if(sign==-2) { *proved=true; return 0; }
        E b=OVER(MINUS(TIMES(v.b,p.a),TIMES(v.a,p.b)),norm);
        if(k->bad) return 0;
        E shift=p.v?sub(v.v,p.v):0;
        if(shift && sign!=2) {
            if(sign || !zero(shift)) return 0;
            if(!zero(b)) { *proved=true; return 0; }
        }
        if(sign<0 || (!sign && !zero(b))) {
            E tail=scalar_term(k,r,h,p.u,proved);
            return tail?add(y,tail):0;
        }
        E a=OVER(PLUS(TIMES(v.a,p.a),TIMES(v.b,p.b)),norm);
        if(k->bad) return 0;
        remove_mode(k,r,h,u,a,b,shift);
        if(sign) {
            remove_mode(k,r,h,neg(u),a,neg(b),shift?neg(shift):0);
            if(shift) u=add(u,shift);
            E term=sub(mul(a,unary(COS,u)),mul(b,unary(SIN,u)));
            y=cas_add_mul(y,integer(2),term);
        } else y=add(y,a);
    }
    return k->bad?0:y;
}
/* Translating the exponential generators T(P)=exp(i P) by real
   constants is an invertible differential substitution provided
   P -> shift is Q-linear modulo constants. Certify this on the input
   phase lattice, without ordering or comparing the parameters.
   The first nonconstant Laurent coefficient at infinity supplies
   a pivot. Distinct pivot orders certify independence. */
enum { PIVOTS=6 };
typedef struct { E f,lead,c; int d; } Pivot;
typedef struct { E x; Field *k; int n; Pivot p[PIVOTS]; } Gauge;

static __attribute__((noinline)) E translate(Gauge *g,E f,E c,bool restore) {
    for(int step=0;step<=PIVOTS;step++) {
        int d;
        E lead;
        if(!order(g->k,f,&d,&lead)) return 0;
        if(!d) return restore || zero(c)?c:0;
        int j=0;
        while(j<g->n && g->p[j].d!=d) j++;
        if(j==g->n) {
            if(restore || j==PIVOTS) return 0;
            g->p[g->n++]=(Pivot){f,lead,c,d};
            return c;
        }
        Pivot p=g->p[j];
        E t=divide(lead,p.lead);
        if(op(t)!=NUM || zero(t)) return 0;
        f=cas_sub_mul(f,t,p.f);
        c=binary(restore?ADD:SUB,c,mul(t,p.c));
    }
    return 0;
}
static bool atom(E a,E x) {
    return (op(a)==VAR && a!=x) || op(a)==PI ||
        (op(a)==SQRT && cas_exact_num(left(a))>0);
}
static bool parameter(E f,E x) {
    tick();
    if(atom(f,x)) return true;
    return op(f)>=ADD && (parameter(left(f),x) || (right(f) && parameter(right(f),x)));
}
/* Separate a moving argument and additive constants. An
   unknown slope or an unverified domain must not enter the gauge. */
static E split_angle(E f,E x,E *offset) {
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(atom(f,x)) { *offset=f; return z(); }
    if(!parameter(f,x)) { *offset=z(); return f; }
    if(k==MUL && op(a)==NUM) { E t=a; a=b; b=t; }
    if(k==NEG || ((k==MUL || k==DIV) && op(b)==NUM)) {
        E u=split_angle(a,x,offset);
        if(!u) return 0;
        *offset=k==NEG?neg(*offset):binary(k,*offset,b);
        return k==NEG?neg(u):binary(k,u,b);
    }
    if(k!=ADD && k!=SUB) return 0;
    E c,d,u=split_angle(a,x,&c),v=split_angle(b,x,&d);
    if(!u || !v) return 0;
    *offset=binary(k,c,d);
    return binary(k,u,v);
}
static E adjust(Gauge *g,E f,bool restore) {
    tick();
    int k=op(f);
    if(k<ADD) return f;
    E a=left(f),b=right(f);
    if(k==SIN || k==COS) {
        E u,c;
        if(restore) {
            c=translate(g,a,z(),true);
            if(!c) return 0;
            u=add(a,c);
        } else {
            u=split_angle(a,g->x,&c);
            if(!u || (g->k && !translate(g,u,c,false))) return 0;
        }
        return unary(k,u);
    }
    E u=adjust(g,a,restore),v=b?adjust(g,b,restore):0;
    if(!u || (b && !v)) return 0;
    return u==a && v==b?f:node(k,u,v);
}
E risch_circle62(E f,E x,E lo,E hi,bool *proved) {
    if(!contains_kind(f,EXP) ||
       (!contains_kind(f,SIN) && !contains_kind(f,COS))) return 0;
    Gauge *gauge=NULL;
    E input=f;
    if(parameter(f,x)) {
        gauge=scratch_try(sizeof *gauge);
        if(!gauge) return 0;
        gauge->x=x;
        f=adjust(gauge,f,false);
        if(!f) return 0;
    }
    bool primitive=contains_kind(f,LOG) || contains_kind(f,ATAN);
    if(!gauge && !primitive && !contains_kind(f,SQRT)) return 0;
    Series *s=curve_expand(f);
    if(!s || !s->n) return 0;
    E u=s->t[0].v,g=u;
    if(!contains_kind(u,SIN) && !contains_kind(u,COS)) return 0;
    Series *v=curve_expand(u);
    if(!v) return 0;
    for(int i=0;i<s->n;i++) {
        Mode m=s->t[i];
        if(m.v!=u) return 0;
        g=node(ADD,g,node(ADD,m.a,m.b));
        if(contains_kind(m.u,LOG)) g=node(ADD,g,m.u);
    }
    Field base={.x=x},*k=&base;
    if(primitive) {
        AngleField *a=angle_field(g,x,lo,hi);
        if(!a) return 0;
        k=&a->k;
    } else if(contains_kind(f,SQRT)) {
        k->radical=rad_laurent_input(f,x,lo,hi);
        if(!k->radical) return 0;
        k->algebraic=true;
    }
    bool shifted=false;
    if(gauge) {
        gauge->k=k;
        if(!adjust(gauge,input,false)) {
            if(k->bad) return 0;
            /* Keep the actual shifts instead. Every division in the
               recurrence now requires an isolated moving frequency. */
            shifted=true;
            gauge=NULL;
            s=curve_expand(input);
            if(!s || !s->n) return 0;
            u=s->t[0].v;
            v=curve_expand(u);
            if(!v) return 0;
        }
    }
    Series *h=scratch_try(sizeof *h),*r=scratch_try(sizeof *r);
    if(!h || !r) return 0;
    for(int i=0;i<v->n && !k->bad;i++) {
        Mode m=v->t[i];
        if(!zero(m.v)) return 0;
        E shift=0;
        if(shifted && !(m.u=split_angle(m.u,x,&shift))) return 0;
        derivative(k,h,m.u,field_value(k,m.a),field_value(k,m.b),shift);
    }
    for(int i=0;i<s->n && !k->bad;i++) {
        Mode m=s->t[i];
        E shift=0;
        if(m.v!=u || (shifted && !(m.u=split_angle(m.u,x,&shift)))) return 0;
        insert(k,r,m.u,field_value(k,m.a),field_value(k,m.b),shift);
    }
    E y=reduce(k,r,h,proved);
    if(!y) return 0;
    E result=mul(y,unary(EXP,u));
    return gauge?adjust(gauge,result,true):result;
}

/* Work modulo exact turns before a vanished mode reaches the RDE.
   Atom handles are compared only for equality. In particular we never
   assume distinct letters denote distinct values. One small temporary
   vector is shared by all levels of the bottom-up walk. */
enum { TERMS=16 };
typedef struct { E base,q; } Term;
typedef struct { E x,pi; int n; bool merged,changed,invalid; Term t[TERMS]; } Linear;

static bool collect(Linear *l,E f,E q,bool angle) {
    tick();
    if(op(q)!=NUM) return false;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==ADD || k==SUB)
        return collect(l,a,q,angle) && collect(l,b,k==SUB?neg(q):q,angle);
    if(k==NEG) return collect(l,a,neg(q),angle);
    if(k==MUL && op(a)==NUM) return collect(l,b,mul(q,a),angle);
    if(k==DIV && op(b)==NUM && !zero(b)) return collect(l,a,divide(q,b),angle);
    if(angle && (k==PI || (k==MUL && op(a)==WIDE && op(b)==PI))) {
        /* Reduce before combining rational offsets: even if the full
           sum exceeds a machine rational, its residue may be tiny. */
        int64_t d=den(q),n=num(q);
        if(k==MUL) {
            n*=num64(a)%(2*d);
            l->changed=true;
        }
        if(n>=2*d || n<=-2*d) l->changed=true;
        n%=2*d;
        if(n>d) n-=2*d;
        if(n< -d) n+=2*d;
        E v=rational64(n,d);
        if(op(v)!=NUM) return false;
        l->pi=add(l->pi,v);
        return op(l->pi)==NUM;
    }
    if(k==NUM) { q=mul(q,f); f=integer(1); if(op(q)!=NUM) return false; }
    int i=0;
    while(i<l->n && l->t[i].base!=f) i++;
    if(i<l->n) {
        l->merged=true;
        l->t[i].q=add(l->t[i].q,q);
        return op(l->t[i].q)==NUM;
    }
    if(l->n==TERMS) return false;
    if(angle) {
        bool m=depends(f,l->x);
        while(i) {
            E v=l->t[i-1].base;
            bool n=depends(v,l->x);
            if(n!=m?n:(isint(f,1) || (!isint(v,1) && v<f))) break;
            l->t[i]=l->t[i-1];
            i--;
        }
    }
    l->t[i]=(Term){f,q};
    l->n++;
    return true;
}
static E build(Linear *l) {
    E v=z();
    for(int i=0;i<l->n;i++) {
        Term t=l->t[i];
        if(!zero(t.q)) v=cas_add_mul(v,t.q,t.base);
    }
    return v;
}
static E turn(Linear *l,int k,E a,E extra) {
    l->n=0; l->pi=extra;
    if(!collect(l,a,integer(1),true)) return 0;
    E p=l->pi;
    int first=0;
    while(first<l->n && zero(l->t[first].q)) first++;
    bool reflect=first<l->n && num(l->t[first].q)<0;
    if(reflect) {
        for(int i=0;i<l->n;i++) l->t[i].q=neg(l->t[i].q);
        p=neg(p);
    }
    E v=build(l);
    if(op(p)!=NUM) return 0;
    int64_t d=den(p),n=2*(int64_t)num(p);
    if(k==TAN) d*=2;
    if(n/d) l->changed=true;
    int j=(int)((n/d)%4);
    n%=d;
    if(n<0) { n+=d; --j; }
    E r=rational64(n,2*(int64_t)den(p));
    if(op(r)!=NUM) return 0;
    if(!zero(r)) v=cas_add_mul(v,r,cas_pi());
    bool minus=reflect && k!=COS;
    if(k!=TAN) {
        int u=(j+(k==COS)+8)%4;
        k=u%2?COS:SIN;
        if(u>=2) minus=!minus;
    }
    if(k==TAN && zero(unary(COS,v))) return 0;
    E y=unary(k,v);
    return minus?neg(y):y;
}
/* For each complete orbit of a nontrivial root of unity the sum
   vanishes. Odd primes suffice: composite orders split into such
   orbits, and opposite pairs already have the same atom. Never
   subtract an incomplete orbit or a different symbolic multiplier. */
static __attribute__((noinline)) void cycles(Linear *l) {
    Linear r={.x=l->x};
    for(int i=0;i<l->n;i++) {
        E f=l->t[i].base;
        int k=op(f);
        if((k!=SIN && k!=COS) || zero(l->t[i].q)) continue;
        for(int n=3;n<=l->n-i;n+=2) {
            if(n==9 || n==15) continue;
            unsigned mask=1u<<i;
            int j=1;
            for(;j<n;j++) {
                E g=turn(&r,k,left(f),rat(2*j,n)),q=l->t[i].q;
                if(!g) break;
                if(op(g)==NEG) { g=left(g); q=neg(q); }
                int h=i+1;
                while(h<l->n && (l->t[h].base!=g || l->t[h].q!=q)) h++;
                if(h==l->n || (mask&(1u<<h))) break;
                mask|=1u<<h;
            }
            if(j==n) {
                for(int h=i;h<l->n;h++) if(mask&(1u<<h)) l->t[h].q=z();
                l->merged=true;
                break;
            }
        }
    }
}
static E periodic(Linear *l,E f) {
    tick();
    int k=op(f);
    if(k<ADD || (k>NEG && (k<SIN || k>ABS))) return f;
    E a=left(f),b=right(f);
    E u=periodic(l,a),v=b?periodic(l,b):0;
    if(k>=SIN && k<=TAN) {
        E y=turn(l,k,u,z());
        return y?y:f;
    }
    E y=f;
    if(u!=a || v!=b) {
        if((k==DIV && zero(v)) || (k==POW && zero(u) && cas_exact_num(v)<0)) {
            l->invalid=true;
            return f;
        }
        y=b?binary(k,u,v):unary(k,u);
    }
    if(k==ADD || k==SUB) {
        l->n=0; l->merged=false;
        if(collect(l,y,integer(1),false)) {
            if(l->n>=3 && contains_kind(y,PI)) cycles(l);
            if(l->merged) { y=build(l); l->changed=true; }
        }
        if((u!=a || v!=b) && op(y)!=k) l->changed=true;
    }
    return y;
}
E risch_periodic65(E f,E x) {
    if((!contains_kind(f,SIN) && !contains_kind(f,COS) && !contains_kind(f,TAN)) ||
       !parameter(f,x) || contains_kind(f,REAL)) return f;
    int saved=mark();
    Linear l={.x=x};
    E v=periodic(&l,f);
    if(l.invalid) { rewind_pool(saved); return 0; }
    return retain_expr(saved,l.changed && !contains_kind(v,REAL)?v:f);
}
