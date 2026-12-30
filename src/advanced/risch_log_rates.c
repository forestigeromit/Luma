/* A common exponential exp(V) times a finite Fourier polynomial.
   V=P+sum a log F, U=Q+sum b log H, all data rational over Q(x).
   Keep each original logarithm in the output, including absolute values.
   The real logarithms only contribute an algebraic factor H to exp(V).
   If P is nonconstant, P' has an irregular pole as a differential.
   If U'!=0, iU' has an irregular pole or a nonzero imaginary residue.
   No integer combination cancels dP against i dQ (P and Q are real).
   Thus exp(iU), and exp(P) when nonconstant, are independent exponential
   monomials over C(x,H). Project onto the required character in Liouville's
   equation, divide its coefficient by H and take normalized trace to C(x).
   This gives the necessary rational equation
          Y' + (V' + i U') Y = S + i C
   for exp(V)(S sin U + C cos U). The real-only case drops i U'. */
#include "qfield.h"
#include "wave.h"
#include "phase_bound.h"

extern E risch_wave_rates(E,Wave,E,const QPoly *,bool *);
typedef struct {
    E x;
    QPoly gauge;
    const QPoly *sign[5];
    E arg[5];
    int n;
    bool active,wave;
} Rates;

/* The real residues of V'+iU' may hide poles of Y. With F=p/q
   include p^ceil(a) in G when a>0, q^ceil(-a) when a<0. Then
   Z=G Y has rate V'-G'/G+iU' with all simple residues of nonpositive
   real part, even for repeated or shared factors. The wave solver's
   ordinary denominator bound is now valid. */
static __attribute__((noinline)) bool factor(Rates *r,E f,E c) {
    bool absolute=op(f)==ABS;
    QFrac a;
    if(!qf_read(absolute?left(f):f,r->x,&a) || qp_zero(&a.p)) return false;
    bool known=absolute;
    for(int i=0;!known && i<r->n;i++) known=r->arg[i]==f;
    if(!known) {
        if(r->n==5) return false;
        QPoly *p=scratch_try(sizeof *p);
        if(!p || !qp_mul(p,&a.p,&a.q)) return false;
        r->arg[r->n]=f;
        r->sign[r->n++]=p;
    }
    r->active=true;
    if(!r->wave) return true;
    const QPoly *p=num(c)>0?&a.p:&a.q;
    if(!p->d) return true;
    int64_t n=num(c);
    n=((n<0?-n:n)+den(c)-1)/den(c);
    if(n*p->d>ROOT_DEG) return false;
    while(n--) if(!qp_mul(&r->gauge,&r->gauge,p)) return false;
    return true;
}
static __attribute__((noinline)) bool rational(E f,E x) {
    QFrac a;
    return qf_read(f,x,&a);
}
static bool phase(Rates *r,E f,E c) {
    tick();
    if(op(c)!=NUM) return false;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==LOG) return factor(r,a,c);
    if(k==NEG) return phase(r,a,neg(c));
    if(k==ADD || k==SUB)
        return phase(r,a,c) && phase(r,b,k==SUB?neg(c):c);
    if(k==MUL && op(a)==NUM) return phase(r,b,mul(a,c));
    if(k==DIV && op(b)==NUM) return phase(r,a,divide(c,b));
    return rational(f,r->x);
}
/* A vanished Fourier term still restricts the real domain. Check all
   original log arguments even when expansion cancels their coefficients.
   A rational denominator must not vanish identically. */
static __attribute__((noinline)) bool divisor(E f,E x) {
    QFrac q;
    return qf_read(f,x,&q) && !qp_zero(&q.p);
}
static bool source(Rates *r,E f) {
    tick();
    int k=op(f);
    if(k==NUM || f==r->x) return true;
    E a=left(f),b=right(f);
    if(k==EXP || k==SIN || k==COS) {
        bool old=r->active;
        if(!phase(r,a,integer(1))) return false;
        if(k!=EXP) r->active=old;
        return true;
    }
    if(k==NEG || (k==POW && cas_exact_den(b)==1 &&
                  (num(b)>0 || op(a)==EXP))) return source(r,a);
    if(k==DIV) return source(r,a) && (op(b)==EXP?source(r,b):divisor(b,r->x));
    if(k==ADD || k==SUB || k==MUL) return source(r,a) && source(r,b);
    return rational(f,r->x);
}
/* For a scalar mode an algebraic integrand may integrate to logarithms.
   An irregular pole of V' dx certifies a nonconstant P. */
static __attribute__((noinline)) bool irregular(E rate,E x) {
    QFrac q;
    QPoly d,g;
    return qf_read(rate,x,&q) && !qp_zero(&q.p) &&
           (q.p.d>=q.q.d || (qp_deriv(&d,&q.q) && qp_gcd(&g,&d,&q.q) && g.d));
}
/* For a common real gain, exp(iU) and exp(iV) are the same
   character over the algebraic field iff U'=V'. Indeed i d(U-V)
   has either an irregular pole or a nonzero imaginary residue, unless
   it vanishes. This separates even harmonically related characters,
   not just algebraically independent generators. It does NOT identify
   the constant shift of two angles with the same derivative. */
typedef struct { E key,body,logs; int scale; } Angle;

static int lcm(int a,int b) {
    if(!a || !b || b>ROOT_DEG) return 0;
    int p=a,q=b;
    while(q) { int t=p%q; p=q; q=t; }
    int d=a/p*b;
    return d<=ROOT_DEG?d:0;
}
/* Separate the rational and log parts of an already checked angle. */
static void split(Angle *a,E f,E c) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E u=view_f.x,v=view_f.y;
    if(k==LOG) {
        a->scale=lcm(a->scale,den(c));
        a->logs=cas_add_mul(a->logs,c,f);
    } else if(k==NEG) split(a,u,neg(c));
    else if(k==ADD || k==SUB) {
        split(a,u,c);
        split(a,v,k==ADD?c:neg(c));
    } else if(k==MUL && op(u)==NUM) split(a,v,mul(u,c));
    else if(k==DIV && op(v)==NUM) split(a,u,divide(c,v));
    else a->body=cas_add_mul(a->body,c,f);
}
static __attribute__((noinline)) E constant(E f,E x) {
    QFrac q;
    return qf_read(f,x,&q) && !q.p.d && !q.q.d?q.p.c[0]:0;
}
/* U-V = angle + log(ratio)/scale. Log arguments keep their original
   branch restrictions. The product may equal -1 on a real branch. */
static bool shift(PhaseShift *d,Angle a,Angle b,E x) {
    d->gain=integer(0);
    d->angle=constant(sub(a.body,b.body),x);
    if(!d->angle) return false;
    d->scale=1;
    d->ratio=integer(1);
    E v=sub(a.logs,b.logs);
    if(isint(v,0)) return true;
    d->scale=lcm(a.scale,b.scale);
    E p=d->scale?risch_log_product(v,d->scale):0;
    E c=p?constant(p,x):0;
    if(!c || isint(c,0)) return false;
    d->ratio=unary(ABS,c);
    return op(d->ratio)==NUM;
}
static bool equal(Angle a,Angle b,E x) {
    int saved=mark();
    PhaseShift d;
    bool ok=shift(&d,a,b,x) && isint(d.angle,0) && isint(d.ratio,1);
    rewind_pool(saved);
    return ok;
}
/* Canonical monic denominator, reduced numerator. Orient conjugate
   modes together by taking their real parts. All source coefficients
   and angles are real. Replacing U by -U reverses the sine weight. */
static __attribute__((noinline)) E orient(Mode *t,E x) {
    int saved=mark();
    QFrac q;
    if(!qf_read(diff(t->u,x),x,&q)) return 0;
    bool reverse=num(q.p.c[q.p.d])<0;
    if(reverse && !qp_scale(&q.p,integer(-1))) return 0;
    E key=retain_expr(saved,qf_expr(&q,x));
    if(reverse) { t->u=neg(t->u); t->b=neg(t->b); }
    return key;
}
static bool fold(Series *s,Rates *r,Angle *a) {
    E z=integer(0),x=r->x;
    int n=0;
    for(int i=0;i<s->n;i++) {
        Mode t=s->t[i];
        if(t.v!=s->t[0].v || !phase(r,t.u,integer(1)) ||
           !rational(t.a,x) || !rational(t.b,x)) return false;
        E original=t.u;
        Angle u={orient(&t,x),z,z,1};
        if(!u.key) return false;
        split(&u,original,integer(1));
        if(original!=t.u) { u.logs=neg(u.logs); u.body=neg(u.body); }
        if(isint(u.key,0) && equal(u,(Angle){z,z,z,1},x)) {
            t.u=z; t.b=z;
        }
        int j=0;
        for(;j<n;j++) if(a[j].key==u.key &&
           (s->t[j].u==t.u || equal(u,a[j],x))) break;
        if(j==n) { a[n]=u; s->t[n++]=t; }
        else {
            s->t[j].a=add(s->t[j].a,t.a);
            s->t[j].b=add(s->t[j].b,t.b);
        }
    }
    s->n=n;
    return !r->n || qp_common_interval(r->sign,r->n)==1;
}
/* A failed RDE with a nonzero constant right hand side stays
   impossible after multiplication by any nonzero complex constant.
   For several translates, enclose the whole coefficient first.
   At zero frequency only its real projection matters. */
static bool distinct(const Series *s,const Angle *a,int k,E x) {
    int n=0;
    E key=a[k].key,z=integer(0);
    bool dc=isint(key,0);
    for(int i=0;i<s->n;i++) if(a[i].key==key) n++;
    if(n==1 && (!dc || isint(s->t[k].u,0))) return true;
    PhaseShift *d=scratch_try(n*sizeof *d);
    E *row=scratch_try(4*n*sizeof *row);
    if(!d || !row) return false;
    Angle ref=dc?(Angle){z,z,z,1}:a[k];
    for(int i=0,j=0;i<s->n;i++) if(a[i].key==key) {
        Mode t=s->t[i];
        if(op(t.a)!=NUM || op(t.b)!=NUM || !shift(d+j,a[i],ref,x)) return false;
        row[2*j]=row[2*n+2*j+1]=t.a;
        row[2*j+1]=neg(t.b);
        row[2*n+2*j]=t.b;
        j++;
    }
    return phase_obstruction(row,dc?1:2,0,n,d);
}
static E real_mode(Mode t,E rate,E x,bool *bad) {
    E sum=integer(0);
    for(int i=0;i<2;i++) {
        E b=i?neg(t.b):t.a,y;
        if(isint(b,0)) continue;
        int status=rational_rde(rate,b,x,&y);
        if(status!=1) {
            *bad=status==2 && irregular(rate,x);
            return 0;
        }
        sum=cas_add_mul(sum,y,unary(i?SIN:COS,t.u));
    }
    return sum;
}
static E fourier(Series *s,Rates *r,bool *proved) {
    Angle *a=scratch_try(s->n*sizeof *a);
    r->wave=false;
    if(!a || !fold(s,r,a)) return 0;
    E x=r->x,v=s->t[0].v,rate=diff(v,x),g=qp_expr(&r->gauge,x);
    E h=sub(rate,divide(diff(g,x),g));
    E sum=integer(0);
    bool missing=false;
    for(int i=0;i<s->n;i++) {
        Mode t=s->t[i];
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        bool bad=false;
        E y;
        if(isint(a[i].key,0)) y=real_mode(t,rate,x,&bad);
        else {
            Wave w={t.u,mul(g,neg(t.b)),mul(g,t.a)};
            y=risch_wave_rates(h,w,x,&r->gauge,&bad);
        }
        scratch_release(mem);
        y=retain_expr(saved,y);
        if(!y) {
            missing=true;
            if(bad && distinct(s,a,i,x)) { *proved=true; return 0; }
            cas_rewind(mem,saved);
        } else if(!missing) sum=add(sum,y);
    }
    return missing?0:mul(unary(EXP,v),sum);
}
static __attribute__((noinline)) E expanded(E f,E x,bool *proved) {
    Series *s=curve_expand(f);
    if(!s) return 0;
    Rates r={.x=x};
    if(s->n!=1) {
        if(!source(&r,f) || !r.active) return 0;
        if(!s->n) return (!r.n || qp_common_interval(r.sign,r.n)==1)?integer(0):0;
        r.active=false;
    }
    Mode t=s->t[0];
    r.wave=s->n>1;
    qp_set(&r.gauge,integer(1));
    if(!phase(&r,t.v,integer(1)) || !r.active) return 0;
    if(r.wave) return fourier(s,&r,proved);
    if(!isint(t.u,0) || !isint(t.b,0) ||
       (r.n && qp_common_interval(r.sign,r.n)!=1)) return 0;
    E y=real_mode(t,diff(t.v,x),x,proved);
    return y?mul(unary(EXP,t.v),y):0;
}

/* A product of large integer powers need not fit the Fourier table.
   Order the rational derivatives by eventual sign at +infinity in
   Q(x). This formal ordering does not require the real branch to
   reach infinity. After orienting every factor, the sum of the top
   frequencies occurs exactly once: lowering even one of them strictly
   decreases the derivative. Its coefficient is a nonzero complex
   constant times the rational prefactor, so only an obstruction can
   be transferred from this one equation. */
typedef struct { Rates r; E v,u; } Extreme;
static E highest(Extreme *t,E f) {
    tick();
    int k=op(f);
    E a=left(f),b=right(f),x=t->r.x;
    if(k==NEG) {
        E y=highest(t,a);
        return y?neg(y):0;
    }
    if(k==MUL || k==DIV) {
        E l=highest(t,a);
        if(!l) return 0;
        E h=k==MUL?highest(t,b):divisor(b,x)?b:0;
        return h?binary(k,l,h):0;
    }
    if(k==EXP) {
        if(t->v) return 0;
        t->v=a;
        return integer(1);
    }
    E w=k==POW?a:f,n=k==POW?b:integer(1);
    if(op(w)!=SIN && op(w)!=COS) return rational(f,x)?f:0;
    Mode m={0,left(w),0,integer(0)};
    if(cas_exact_den(n)!=1 || num(n)<1 ||
       !phase(&t->r,m.u,integer(1))) return 0;
    E key=orient(&m,x);
    if(!key || isint(key,0)) return 0;
    t->u=cas_add_mul(t->u,n,m.u);
    return integer(1);
}
/* An iterated exponential may involve several exp(P). Check every original logarithm before Fourier expansion.
   The logarithm-free coefficient at z^0 is needed for resonance. */
static bool nested_arg(Rates *r,E f) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==EXP) return rational(op(a)==EXP?left(a):a,r->x);
    if(k==NEG || (k==POW && cas_exact_den(b)==1 && (num(b)>0 || op(a)==EXP)))
        return nested_arg(r,a);
    if(k==DIV) return nested_arg(r,a) && (op(b)==EXP?nested_arg(r,b):divisor(b,r->x));
    if(k==MUL || k==ADD || k==SUB) return nested_arg(r,a) && nested_arg(r,b);
    return phase(r,f,integer(1));
}
static bool nested_source(Rates *r,E f) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==EXP || k==COS || k==SIN || k==COSH || k==SINH)
        return nested_arg(r,a);
    if(k==NEG || (k==POW && cas_exact_den(b)==1 && (num(b)>0 || op(a)==EXP)))
        return nested_source(r,a);
    if(k==ADD || k==SUB || k==MUL)
        return nested_source(r,a) && nested_source(r,b);
    if(k==DIV) return nested_source(r,a) && (op(b)==EXP?nested_source(r,b):divisor(b,r->x));
    return rational(f,r->x);
}

bool wave_source(E f,E x) {
    Rates r={.x=x};
    int mem=scratch_mark();
    bool ok=nested_source(&r,f) && (!r.n || qp_common_interval(r.sign,r.n)==1);
    scratch_release(mem);
    return ok;
}
E wave_body(E f,E x,E *logs) {
    Rates r={.x=x};
    int mem=scratch_mark();
    bool ok=phase(&r,f,integer(1));
    scratch_release(mem);
    if(!ok) return 0;
    Angle a={.body=integer(0),.logs=integer(0),.scale=1};
    split(&a,f,integer(1));
    *logs=a.logs;
    return a.body;
}

bool wave_same_log(E u,E v,E x) {
    if(u==v) return true;
    Angle a={.body=integer(0),.logs=integer(0),.scale=1};
    Angle b=a;
    split(&a,sub(u,v),integer(1));
    return equal(a,b,x);
}

E risch_log_rates(E f,E x,bool *proved) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E y=expanded(f,x,proved);
    if(y || *proved) return y;
    cas_rewind(mem,saved);
    y=risch_laurent(f,x,proved);
    if(y || *proved) return y;
    cas_rewind(mem,saved);
    Extreme t={.r={.x=x},.u=integer(0)};
    E a=highest(&t,f);
    if(!a || !t.v || isint(t.u,0) || !divisor(a,x)) return 0;
    t.r.active=false; t.r.wave=true;
    qp_set(&t.r.gauge,integer(1));
    if(!phase(&t.r,t.v,integer(1)) || !t.r.active ||
       (t.r.n && qp_common_interval(t.r.sign,t.r.n)!=1)) return 0;
    E g=qp_expr(&t.r.gauge,x),h=sub(diff(t.v,x),divide(diff(g,x),g));
    Wave w={t.u,mul(g,a),integer(0)};
    risch_wave_rates(h,w,x,&t.r.gauge,proved);
    return 0;
}
