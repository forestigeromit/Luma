/* Let t be a rational linear combination of real logarithms of
   algebraic functions plus a constant, with nonzero rational t'.
   If f/t'=H R(t), H'/H=t' (lambda P'(t) + offset), then locally
   H=c exp(lambda P(t) + offset t). For a nonconstant phase, the
   exponential-monomial reduction requires a rational solution of
      Y' + (lambda P' + offset) Y = R.
   Clearing the denominators of the log weights makes exp(N t)
   algebraic over C(x), hence x algebraic over C(exp(N t)). The
   substitution therefore preserves elementary integrability. */
#include "qfield.h"

typedef struct { E x,t,z,a,u,r,g; int fuel,n,ray; const QPoly *sign[5]; } Input;
static E one(void) { return integer(1); }
static E zero(void) { return integer(0); }
static E find_log(E f,E x) {
    int k=op(f);
    if(k==LOG) return depends(f,x)?f:0;
    if(k==EXP) return find_log(left(f),x);
    if(k<ADD || k>NEG) return 0;
    tick();
    E t=find_log(left(f),x);
    return t || !right(f)?t:find_log(right(f),x);
}
static E rational_in(Input *s,E f) {
    tick();
    if(--s->fuel<0) return 0;
    if(f==s->t) return s->z;
    int k=op(f);
    if(k==NUM) return f;
    if(k<ADD || k>NEG || (k==POW && (cas_exact_den(right(f))!=1))) return 0;
    E a=rational_in(s,left(f)),b=right(f)?rational_in(s,right(f)):0;
    return a && (b || !right(f))?node(k,a,b):0;
}
static bool split(Input *s,E f,bool inverse) {
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==MUL || k==DIV) return split(s,a,inverse) && split(s,b,inverse^(k==DIV));
    if(k==NEG) { s->g=neg(s->g); return split(s,a,inverse); }
    if(!s->u && (k==SQRT || (k==POW && (op(b)!=NUM || den(b)>1) && !depends(b,s->x)))
       && depends(a,s->x)) {
        s->u=a;
        s->a=k==SQRT?rat(1,2):b;
        if(inverse) s->a=neg(s->a);
        return true;
    }
    E t=rational_in(s,f);
    E *slot=t?&s->r:&s->g;
    *slot=node(inverse?DIV:MUL,*slot,t?t:f);
    return s->fuel>=0;
}
static E constant(const QFrac *u,const QFrac *dt,QFrac *d) {
    if(!qf_deriv(d,u) || !qf_op(d,DIV,d,u)) return 0;
    /* Reduced fractions have monic denominators. Compare them
       directly to avoid a spurious product of two degree-31 powers. */
    if(qp_zero(&d->p)) return zero();
    if(d->p.d!=dt->p.d || d->q.d!=dt->q.d) return 0;
    for(int i=0;i<=d->q.d;i++) if(d->q.c[i]!=dt->q.c[i]) return 0;
    E k=divide(d->p.c[d->p.d],dt->p.c[d->p.d]);
    return qp_addmul(&d->p,&dt->p,0,neg(k)) && qp_zero(&d->p)?k:0;
}
static E reduce_constant(E f) {
    if(op(f)==NUM) return f;
    E t=risch_const68(f);
    return t?t:f;
}
typedef struct {
    QPoly l,s,b,d,y,temp,lead;
    E residual[ROOT_DEG+1];
} Equation;
/* Q=S L, S=gcd(Q,Q'), B=S' L/S. A finite pole of order k
   forces a pole of Y of order k-1. With Y=N/S the equation is
   L N' + ((lambda W + offset) L-B) N=P, where W is the
   polynomial phase derivative. Descending division extracts the
   unique polynomial part N, retaining each low-degree remainder.
   Arithmetic in 1/lambda stays separate from rational polynomials. */
static E solve(Equation *e,QFrac *r,E rate,E t,E h,const QPoly *phase,E offset,bool *proved) {
    QPoly *p=&r->p,*q=&r->q,*l=&e->l,*s=&e->s,*b=&e->b;
    QPoly *d=&e->d,*y=&e->y,*v=&e->temp;
    if(!qp_deriv(d,q) || !qp_gcd(s,d,q) || !qp_div(l,q,s) ||
       !qp_div(b,d,s) || !qp_deriv(d,l) || !qp_addmul(b,d,0,integer(-1))) return 0;
    QPoly *lead=l;
    if(phase) {
        lead=&e->lead;
        if(!qp_mul(lead,phase,l) || qp_zero(lead)) return 0;
        if(offset && !qp_addmul(b,l,0,neg(offset))) return 0;
    }
    E z=reduce_constant(divide(one(),rate));
    E out=zero(),c=one();
    uint32_t seen=0,repeated=0;
    for(int i=0;i<lead->d;i++) e->residual[i]=zero();
    for(int i=0;i<=ROOT_DEG+1;i++) {
        if(!qp_divrem(p,lead,y)) return 0;
        for(int j=0;j<=p->d;j++) if(!isint(p->c[j],0)) {
            if(j>=lead->d) return 0;
            uint32_t bit=1u<<j;
            repeated|=seen&bit;
            seen|=bit;
            E a=cas_add_mul(e->residual[j],c,p->c[j]);
            if(op(a)==REAL) return 0;
            e->residual[j]=reduce_constant(a);
        }
        if(qp_zero(y)) break;
        c=reduce_constant(mul(c,z));
        if(op(c)==REAL) return 0;
        out=add(out,mul(c,qp_expr(y,t)));
        if(!qp_deriv(d,y) || !qp_mul(v,l,d) || !qp_mul(p,b,y) ||
           !qp_addmul(p,v,0,integer(-1))) return 0;
        if(qp_zero(p)) break;
        if(i==ROOT_DEG+1) return 0;
    }
    /* A single nonzero rational times a power of 1/lambda
       cannot vanish, even when lambda itself is transcendental. */
    if(seen&~repeated) { *proved=true; return 0; }
    bool unknown=false;
    for(int j=0;j<lead->d;j++) {
        E a=e->residual[j];
        if(!isint(a,0)) {
            if(cas_strict_sign(a)) { *proved=true; return 0; }
            unknown=true;
        }
    }
    return unknown?0:mul(h,divide(out,qp_expr(s,t)));
}
typedef struct { QFrac dt,a,u,v,d; QPoly p; Equation eq; } Work;
static bool positive(Input *s,QFrac *v) {
    if(s->n==5) return false;
    QPoly *p=scratch_try(sizeof *p);
    if(!p || !qp_mul(p,&v->p,&v->q)) return false;
    if(qp_zero(p)) return false;
    /* The signs at +/- infinity follow from degree and leading
       coefficient alone, even when the product exceeds ROOT_DEG. */
    bool pos=num(p->c[p->d])>0;
    s->ray&=pos | ((pos^(p->d & 1))<<1);
    s->sign[s->n++]=p;
    return true;
}
static int rate_sign(E a) {
    if(op(a)==POW && op(right(a))==NUM && cas_strict_sign(left(a))>0) return 1;
    if(op(a)==NEG) return -rate_sign(left(a));
    if(op(a)==MUL || op(a)==DIV) return rate_sign(left(a))*rate_sign(right(a));
    int sign=cas_strict_sign(a);
    if(!sign && (op(a)==ADD || op(a)==SUB)) {
        int p=rate_sign(left(a));
        if(p && p==(op(a)==ADD?1:-1)*rate_sign(right(a))) return p;
    }
    return sign;
}
/* Accumulate t' directly, retaining the original real t in the
   result. Splitting products requires BOTH factors to have a
   common positive interval. This never assumes log(a b) is real
   merely because its logarithmic derivative is rational. */
static bool derive(Input *s,Work *w,E t,E c,bool arg) {
    if(--s->fuel<0 || op(c)!=NUM || isint(c,0)) return false;
    tick();
    if(!depends(t,s->x)) {
        int sign=rate_sign(t);
        return arg?sign>0:sign || isint(t,0);
    }
    CasView view_t=cas_view(t);
    int k=view_t.kind;
    E a=view_t.x,b=view_t.y;
    if(arg) {
        if(k==SQRT || (k==POW && op(b)==NUM && den(b)!=1))
            return derive(s,w,a,mul(c,b?b:rat(1,2)),true);
        if(qf_read(k==ABS?a:t,s->x,&w->v)) {
            if(qp_zero(&w->v.p) || (k!=ABS && !positive(s,&w->v)) ||
               !qf_deriv(&w->d,&w->v) || !qf_op(&w->d,DIV,&w->d,&w->v) ||
               !qp_scale(&w->d.p,c)) return false;
            return qf_op(&w->dt,ADD,&w->dt,&w->d);
        }
        if(k==ABS) return derive(s,w,a,c,true);
        return (k==MUL || k==DIV) && derive(s,w,a,c,true) &&
            derive(s,w,b,k==DIV?neg(c):c,true);
    }
    if(k==LOG) return derive(s,w,a,c,true);
    if(k==ADD || k==SUB)
        return derive(s,w,a,c,false) && derive(s,w,b,k==ADD?c:neg(c),false);
    if(k==NEG) return derive(s,w,a,neg(c),false);
    if(k==MUL && op(a)==NUM) { E v=a; a=b; b=v; }
    return (k==MUL || k==DIV) && op(b)==NUM && !isint(b,0)
        && derive(s,w,a,binary(k,c,b),false);
}
/* A sum containing the first log can itself serve as coordinate.
   Every candidate is subsequently proved by derive and split. */
static bool linear_log(E f,E x) {
    tick();
    int k=op(f);
    if(k==LOG || !depends(f,x)) return true;
    E a=left(f),b=right(f);
    if(k==NEG) return linear_log(a,x);
    if(k==MUL && op(a)==NUM) return linear_log(b,x);
    if((k==MUL || k==DIV) && op(b)==NUM) return linear_log(a,x);
    return (k==ADD || k==SUB) && linear_log(a,x) && linear_log(b,x);
}
static E joined(E f,E t,E x) {
    tick();
    int k=op(f);
    if(k==EXP) return joined(left(f),t,x);
    if(f==t || k<ADD || k>NEG) return 0;
    if((k==ADD || k==SUB) && linear_log(f,x)) return f;
    E a=left(f),b=right(f);
    return joined(depends(a,t)?a:b,t,x);
}
/* For a polynomial exponential P over the original variable the
   same finite-pole bound holds. Multiplication by P' only changes
   the leading polynomial in the descending divisions. */
static E take_exp(E f,E x,E *h,bool inverse) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==MUL || k==DIV || k==NEG) {
        E u=take_exp(a,x,h,inverse);
        E v=b?take_exp(b,x,h,inverse^(k==DIV)):0;
        return u==a && v==b?f:node(k,u,v);
    }
    if(!*h && ((k==EXP && depends(a,x)) || (k==POW && cas_exact_num(a)>0 && depends(b,x)))) {
        *h=inverse?node(DIV,one(),f):f;
        return one();
    }
    return f;
}
/* Discard a proved real phase shift only in the derivative. */
static E phase_part(E h,E x,E *rate) {
    bool inv=op(h)==DIV;
    E e=inv?right(h):h;
    E p=op(e)==POW?right(e):left(e);
    E c=op(e)==POW?unary(LOG,left(e)):one();
    while(op(p)>=ADD && op(p)<=NEG && op(p)!=POW) {
        CasView view_p=cas_view(p);
        int k=view_p.kind;
        E a=view_p.x,b=view_p.y;
        if(k==NEG) { c=neg(c); p=a; }
        else if(!depends(b,x) && rate_sign(b)) {
            if(k==MUL || k==DIV) c=binary(k,c,b);
            p=a;
        } else if(k!=DIV && !depends(a,x) && rate_sign(a)) {
            if(k==MUL) c=mul(c,a);
            if(k==SUB) c=neg(c);
            p=b;
        } else break;
    }
    *rate=inv?neg(c):c;
    return p;
}
static E run(Input *s,Work *w,E f,bool *proved) {
    QFrac *v=&w->v,*u=&w->u,*a=&w->a,*dt=&w->dt;
    E exp=0;
    qp_set(&dt->p,zero()); qp_set(&dt->q,one());
    if(!derive(s,w,s->t,one(),false) || qp_zero(&dt->p) ||
       !split(s,take_exp(f,s->x,&exp,false),false) ||
       !qf_read(s->g,s->x,a) || qp_zero(&a->p)) return 0;
    /* Cancel the Jacobian before multiplying at the degree limit. */
    if(!qf_op(a,DIV,a,dt) && (!qp_div(&a->p,&a->p,&dt->p) ||
       !qp_mul(&a->p,&a->p,&dt->q) || !qf_reduce(a))) return 0;
    E offset=constant(a,dt,&w->d);
    if(!offset) return 0;
    E h=qf_expr(a,s->x),rate=offset;
    if(s->u) {
        if(!qf_read(s->u,s->x,u) || !positive(s,u)) return 0;
        E slope=constant(u,dt,&w->d);
        if(!slope || isint(slope,0)) return 0;
        rate=mul(slope,add(s->a,divide(offset,slope)));
        h=mul(h,power(s->u,s->a));
    }
    QPoly *phase=NULL;
    if(exp) {
        E c,p=phase_part(exp,s->x,&c);
        p=rational_in(s,p);
        if(!p || !qf_read(p,s->z,v) || v->q.d || !v->p.d ||
           !qp_deriv(&w->p,&v->p)) return 0;
        if(!w->p.d) rate=cas_add_mul(rate,c,w->p.c[0]);
        else {
            if(op(rate)!=NUM) return 0;
            offset=rate; rate=c; phase=&w->p;
        }
        h=mul(h,exp);
    }
    if(!rate_sign(rate) || (!s->ray && qp_common_interval(s->sign,s->n)!=1) ||
       !qf_read(s->r,s->z,v) || qp_zero(&v->p)) return 0;
    return solve(&w->eq,v,rate,s->t,h,phase,offset,proved);
}
static E exponential(Work *w,E f,E x,bool *proved) {
    E h=0,a=take_exp(f,x,&h,false);
    if(!h || !qf_read(a,x,&w->a)) return 0;
    E c,p=phase_part(h,x,&c);
    if(!rate_sign(c) || !qf_read(p,x,&w->v) || w->v.q.d ||
       !w->v.p.d || !qp_deriv(&w->p,&w->v.p)) return 0;
    if(qp_zero(&w->a.p)) return zero();
    return solve(&w->eq,&w->a,c,x,h,&w->p,0,proved);
}
/* A translation is safe when it is the sole occurrence of x.
   Keep the shift symbolic to avoid approximate polynomial arithmetic. */
static E translated(E f,E x) {
    tick();
    int k=op(f);
    if(k<ADD || (k>NEG && k!=SQRT && k!=LOG && k!=EXP && k!=ABS)) return 0;
    E a=left(f),b=right(f);
    if(k==ADD && b==x) { b=a; a=x; }
    if((k==ADD || k==SUB) && a==x && op(b)!=NUM && !depends(b,x) && rate_sign(b)) return f;
    return translated(!b || depends(a,x)?a:b,x);
}
E risch_logode69(E f,E x,bool *proved) {
    if(op(f)!=MUL && op(f)!=DIV && op(f)!=NEG && op(f)!=EXP && op(f)!=POW) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E t=find_log(f,x);
    if(!t && !contains_kind(f,EXP) && !contains_kind(f,POW)) return 0;
    Work *w=scratch_try(sizeof *w);
    E ans=0,z=var('~');
    E shift=0;
    if(w && !depends(f,z)) {
        if((shift=translated(f,x))) {
            E u=var(':');
            E g=depends(f,u)?0:subst(f,shift,u);
            if(g && !depends(g,x)) { f=g; x=u; t=find_log(g,u); }
            else shift=0;
        }
        for(int i=0;i<2 && t;i++) {
            CasCheckpoint check_m=cas_checkpoint();
            int m=check_m.pool,sp=check_m.mem;
            Input s={.t=t,.x=x,.z=z,.g=one(),.r=one(),.fuel=240,.ray=3};
            ans=run(&s,w,f,proved);
            scratch_release(sp);
            if(ans || *proved) break;
            rewind_pool(m);
            t=i?0:joined(f,t,x);
        }
        if(!ans && !*proved) ans=exponential(w,f,x,proved);
        if(ans && shift) ans=subst(ans,x,shift);
    }
    scratch_release(mem);
    return retain_expr(saved,ans);
}
