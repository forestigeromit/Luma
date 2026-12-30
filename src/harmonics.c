/* Laurent polynomials in exponentials of rational functions.
   A mode (v,u,a,b) represents (a+i b) exp(v+i u). Combining equal
   modes before reduction catches cancellations between different
   products, including real conjugate pairs. No complex CAS nodes. */
#include "qfield.h"
#include "wave.h"

static E one(void) { return integer(1); }
static E z(void) { return integer(0); }
static bool zero(E a) { return isint(a,0); }
static bool active(E f) {
    int k=op(f);
    if(k==SIN || k==COS || k==SINH || k==COSH || k==EXP) return true;
    if(k<ADD || k>NEG) return false;
    tick();
    return active(left(f)) || (right(f) && active(right(f)));
}
static __attribute__((noinline)) E canonical(E a,E x,bool deriv) {
    if(!x) return a; /* raw coefficients, reduced later in expcurve */
    if(op(a)==NUM) return deriv?z():a;
    if(a==x) return deriv?one():a;
    int saved=mark();
    QFrac r;
    E y=qf_read(a,x,&r) && (!deriv || qf_deriv(&r,&r))?qf_expr(&r,x):0;
    return retain_expr(saved,y);
}
static int find(const Series *s,E v,E u) {
    for(int i=0;i<s->n;i++) if(s->t[i].v==v && s->t[i].u==u) return i;
    return -1;
}
static bool insert(Series *s,Mode a,E x) {
    tick();
    if(!(a.v=canonical(a.v,x,false)) || !(a.u=canonical(a.u,x,false))) return false;
    int i=find(s,a.v,a.u);
    if(i>=0) {
        a.a=add(s->t[i].a,a.a);
        a.b=add(s->t[i].b,a.b);
    }
    if(!(a.a=canonical(a.a,x,false)) || !(a.b=canonical(a.b,x,false))) return false;
    if(zero(a.a) && zero(a.b)) {
        if(i>=0) s->t[i]=s->t[--s->n];
        return true;
    }
    if(i<0) {
        if(s->n>=MODES) return false;
        i=s->n++;
    }
    s->t[i]=a;
    return true;
}
static Mode times(Mode m,Mode n) {
    return (Mode){add(m.v,n.v),add(m.u,n.u),
                  sub(mul(m.a,n.a),mul(m.b,n.b)),
                  add(mul(m.a,n.b),mul(m.b,n.a))};
}
/* Only the combined modes are live across rows of a product. Keep all
   four components, including both phases of raw algebraic modes. */
static __attribute__((noinline)) void keep_modes(int saved,Series *p) {
    E live[4*MODES];
    _Static_assert(sizeof(Mode)==4*sizeof(E),"mode padding");
    memcpy(live,p->t,p->n*sizeof(Mode));
    cas_retain_many(saved,live,4*p->n);
    memcpy(p->t,live,p->n*sizeof(Mode));
}
static bool product(Series *p,const Series *a,const Series *b,E x) {
    int saved=mark(),last=saved;
    p->n=0;
    for(int i=0;i<a->n;i++) {
        for(int j=0;j<b->n;j++) if(!insert(p,times(a->t[i],b->t[j]),x)) return false;
        if(mark()>last+96) {
            keep_modes(saved,p);
            last=mark();
        }
    }
    if(mark()>last+24) keep_modes(saved,p);
    return true;
}
static bool invert(Series *a) {
    if(a->n!=1 || !zero(a->t[0].b) || !zero(a->t[0].u) || zero(a->t[0].a))
        return false;
    a->t[0].a=divide(one(),a->t[0].a);
    a->t[0].v=neg(a->t[0].v);
    return true;
}
static bool leaf(Series *s,int k,E arg,E x) {
    E h=rat(1,2),m=neg(h);
    if(k==EXP) return insert(s,(Mode){arg,z(),one(),z()},x);
    if(k==SINH || k==COSH)
        return insert(s,(Mode){arg,z(),h,z()},x) &&
               insert(s,(Mode){neg(arg),z(),k==SINH?m:h,z()},x);
    if(k==SIN || k==COS)
        return insert(s,(Mode){z(),arg,k==COS?h:z(),k==SIN?m:z()},x) &&
               insert(s,(Mode){z(),neg(arg),k==COS?h:z(),k==SIN?h:z()},x);
    return false;
}
static void copy(Series *a,const Series *b) {
    a->n=b->n;
    memcpy(a->t,b->t,b->n*sizeof(Mode));
}
/* A divisor must have a single mode. In the ordered group of phases
   both extreme terms survive multiplication, hence each factor of a
   monomial (including a power base) must be a monomial. Sums still
   need full expansion: opposite modes may cancel before the test. */
static bool expand(Series *s,E f,E x,int depth,bool single) {
    if(depth>16) return false;
    tick();
    s->n=0;
    if(!active(f)) return insert(s,(Mode){z(),z(),f,z()},x);
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k<ADD || k>NEG) return leaf(s,k,a,x);
    int saved=mark();
    if(k==DIV) {
        if(!expand(s,b,x,depth+1,true) || !invert(s)) return false;
        Mode d=s->t[0];
        if(!expand(s,a,x,depth+1,single)) return false;
        /* At most one output per input, so reuse the numerator buffer. */
        int n=s->n;
        s->n=0;
        for(int i=0;i<n;i++) if(!insert(s,times(s->t[i],d),x)) return false;
        if(mark()>saved+48) keep_modes(saved,s);
        return true;
    }
    if(k==POW && (cas_exact_den(b)!=1 || num(b)<-64 || num(b)>64)) return false;
    bool factor=single && (k==NEG || k==MUL);
    if(k==POW && num(b)) factor=single || num(b)<0;
    if(!expand(s,a,x,depth+1,factor) || (factor && s->n!=1)) return false;
    if(k==NEG) {
        for(int i=0;i<s->n;i++) {
            s->t[i].a=neg(s->t[i].a);
            s->t[i].b=neg(s->t[i].b);
        }
        return true;
    }
    int mem=scratch_mark();
    Series *t=scratch_try(sizeof *t);
    if(!t) return false;
    if(k==POW) {
        int n=num(b);
        if(n<0 && !invert(s)) return false;
        if(n<0) n=-n;
        copy(t,s);
        s->n=0;
        if(!insert(s,(Mode){z(),z(),one(),z()},x)) return false;
        Series *q=scratch_try(sizeof *q);
        if(!q) return false;
        while(n) {
            if(n&1) {
                if(!product(q,s,t,x)) return false;
                copy(s,q);
            }
            n>>=1;
            if(n) {
                if(!product(q,t,t,x)) return false;
                copy(t,q);
            }
        }
    } else {
        if(!expand(t,b,x,depth+1,factor) || (factor && t->n!=1)) return false;
        if(k==MUL) {
            Series *q=scratch_try(sizeof *q);
            if(!q) return false;
            if(!product(q,s,t,x)) return false;
            copy(s,q);
        } else {
            for(int i=0;i<t->n;i++) {
                Mode a=t->t[i];
                if(k==SUB) { a.a=neg(a.a); a.b=neg(a.b); }
                if(!insert(s,a,x)) return false;
            }
        }
    }
    scratch_release(mem);
    if(mark()>saved+48) keep_modes(saved,s);
    return true;
}

Series *curve_expand(E f) {
    if(!active(f)) return NULL;
    Series *s=scratch_try(sizeof *s);
    return s && expand(s,f,0,0,false)?s:NULL;
}

/* Distinct rational phases modulo constants define separate RDEs.
   Equal logarithmic derivatives give the same operator. Its rational
   coefficient matching equations are defined over Q(i), even if the
   common pole and degree bounds must be enlarged. For distinct shifts
   in Q(i) their exponential multipliers are linearly independent over
   algebraic numbers (Lindemann-Weierstrass). Hence a shifted combination
   cannot solve the system when one individual right side is inconsistent.
   Test the shifts exactly; do not apply this to arbitrary constants. */
static bool isolated(const Series *s,int i,E x) {
    E v=canonical(s->t[i].v,x,true),u=canonical(s->t[i].u,x,true);
    if(!v || !u || (zero(u) && zero(v))) return false;
    for(int j=0;j<s->n;j++) if(i!=j) {
        E a=canonical(s->t[j].v,x,true),b=canonical(s->t[j].u,x,true);
        if(!a || !b) return false;
        if(a==v && b==u) {
            E re=canonical(sub(s->t[i].v,s->t[j].v),x,false);
            E im=canonical(sub(s->t[i].u,s->t[j].u),x,false);
            if(!re || !im || op(re)!=NUM || op(im)!=NUM || (zero(re)&&zero(im)))
                return false;
        }
    }
    return true;
}
static E integrate(const Series *s,E x,bool *proved) {
    uint32_t done=0;
    E y=z();
    bool incomplete=false;
    for(int i=0;i<s->n;i++) {
        if(done&((uint32_t)1<<i)) continue;
        int saved=mark();
        Mode m=s->t[i];
        E t=0;
        bool obstruction=false;
        if(zero(m.u)) {
            if(!zero(m.b)) return 0;
            if(op(m.v)==NUM) t=risch_base(m.a,x);
            else {
                E dv=canonical(m.v,x,true);
                if(dv && !zero(dv)) {
                    int status=rational_rde(dv,m.a,x,&t);
                    obstruction=status==2;
                    if(status!=1) t=0;
                }
            }
        } else {
            E u=canonical(neg(m.u),x,false);
            int j=u?find(s,m.v,u):-1;
            if(j<0 || j==i || m.a!=s->t[j].a ||
               canonical(neg(m.b),x,false)!=s->t[j].b) return 0;
            done|=(uint32_t)1<<j;
            E a,b;
            if(wave_mode(m.v,m.u,cas_scale(-2,m.b),mul(integer(2),m.a),
                         x,&a,&b,&obstruction))
                t=add(mul(a,unary(SIN,m.u)),mul(b,unary(COS,m.u)));
        }
        if(!t) {
            if(obstruction && isolated(s,i,x)) { *proved=true; return 0; }
            incomplete=true;
            rewind_pool(saved);
            continue;
        }
        if(!zero(m.v)) t=mul(t,unary(EXP,m.v));
        y=add(y,retain_expr(saved,t));
    }
    return incomplete?0:y;
}
E harmonic_int(E f,E x,bool *proved) {
    if(!active(f)) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Series *s=scratch(sizeof *s);
    E y=expand(s,f,x,0,false)?integrate(s,x,proved):0;
    scratch_release(mem);
    return retain_expr(saved,y);
}
