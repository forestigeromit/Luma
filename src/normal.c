/* Normal denominators of Q(x)(t), t'=h or t'=h*t.
   Use square-free factorization with respect to t, Hermite reduction
   with the *total* derivative, and a constant-residue test in Q(x)[t]/V. */
#include "dfield.h"

static E lower_value(Field *k,E a);
static E total(Field *k,E a);

static E one(void) { return integer(1); }
static E z(void) { return integer(0); }
static bool zero(E v) { return isint(v,0); }
static bool empty(const Poly *p) { return !p->d && zero(p->c[0]); }
static void set(Poly *p,E c) { p->d=0; p->c[0]=c; }
static void trim(Poly *p) { while(p->d && zero(p->c[p->d])) p->d--; }
static E error(Field *k) { k->bad=true; return z(); }
/* The Q(x) conversion frame belongs only at the bottom of the tower.
   Inlining it reserves a dense fraction in every recursive SH frame. */
static __attribute__((noinline)) E base_value(Field *k,E a,bool derivative) {
    QFrac t;
    if(k->bad || !qf_read(a,k->x,&t) || (derivative && !qf_deriv(&t,&t)))
        return error(k);
    return qf_expr(&t,k->x);
}
#ifdef CAS_GIII
extern E risch_radical_value(const void *,E,bool);
static E radical_value(Field *k,E a,bool derivative) {
    if(k->bad) return z();
    E v=risch_radical_value(k->radical,a,derivative);
    return v?v:error(k);
}
#endif
static E coefficient(Field *k,E a,bool derivative) {
    Field *p=k;
    /* lower and radical share storage. Stop on the tag at every
       level before dereferencing the next lower field. */
    while(true) {
#ifdef CAS_GIII
        if(p->algebraic) {
            E v=radical_value(p,a,derivative);
            return p->bad?error(k):v;
        }
#endif
        if(!p->lower || depends(a,p->lower->t)) break;
        p=p->lower;
    }
    E y=p->lower?(derivative?total(p,a):lower_value(p,a)):base_value(p,a,derivative);
    return p->bad?error(k):y;
}
E field_value(Field *k,E a) {
    if(op(a)==NUM || a==k->x) return a;
    return coefficient(k,a,false);
}
E field_calc(Field *k,int opn,E a,E b) {
    if(k->bad || (opn==DIV && zero(b))) return error(k);
    if(op(a)==NUM && op(b)==NUM) {
        E v=binary(opn,a,b);
        return op(v)==NUM?v:error(k);
    }
    if(opn==MUL && (zero(a) || zero(b))) return z();
    if((opn==ADD || opn==SUB) && zero(b)) return a;
    if((opn==MUL || opn==DIV) && isint(b,1)) return a;
    if(opn==MUL && isint(a,1)) return b;
    if(opn==ADD && zero(a)) return b;
    if(opn==SUB && a==b) return z();
    if(opn==DIV && a==b) return one();
    if(opn==DIV && zero(a)) return z();
    int saved=mark();
    E result=field_value(k,binary(opn,a,b));
    return retain_expr(saved,result);
}
E field_diff(Field *k,E a) {
#ifdef CAS_GIII
    if(k->constants) return z();
#endif
    if(op(a)==NUM) return z();
    return coefficient(k,a,true);
}
static void keep(int saved,Poly *a,Poly *b) {
    if(mark()<=saved+10) return;
    CasRange ranges[2]={{a->c,a->d+1},{NULL,0}};
    if(b) ranges[1]=(CasRange){b->c,b->d+1};
    cas_retain_ranges(saved,ranges,b?2:1);
}
static void scale(Field *k,Poly *p,E c) {
    for(int i=0;i<=p->d;i++) p->c[i]=field_calc(k,MUL,p->c[i],c);
    trim(p);
}
static bool monic(Field *k,Poly *p) {
    if(k->bad || empty(p)) return false;
    scale(k,p,field_calc(k,DIV,one(),p->c[p->d]));
    return !k->bad;
}
static bool accumulate(Field *k,Poly *p,const Poly *q,int delta,E c) {
    if(k->bad || delta<0 || delta+q->d>=DF_SIZE) return false;
    if(zero(c) || empty(q)) return true;
    int d=q->d,saved=mark();
    while(p->d<d+delta) p->c[++p->d]=z();
    for(int i=d;i>=0;i--) if(!zero(q->c[i])) {
        E a=field_calc(k,MUL,c,q->c[i]);
        p->c[i+delta]=field_calc(k,ADD,p->c[i+delta],a);
    }
    trim(p);
    keep(saved,p,NULL);
    return !k->bad;
}
static bool product(Field *k,Poly *r,const Poly *a,const Poly *b) {
    int saved=mark();
    Poly t;
    set(&t,z());
    for(int i=0;i<=a->d;i++) {
        if(!zero(a->c[i]) && !accumulate(k,&t,b,i,a->c[i])) return false;
        if(mark()>saved+64) keep(saved,&t,NULL);
    }
    keep(saved,&t,NULL);
    *r=t;
    return !k->bad;
}
static bool divrem(Field *k,Poly *r,const Poly *b,Poly *q) {
    if(k->bad || empty(b)) return false;
    int saved=mark();
    if(q) {
        q->d=r->d<b->d?0:r->d-b->d;
        for(int i=0;i<=q->d;i++) q->c[i]=z();
    }
    while(r->d>=b->d && !empty(r)) {
        tick();
        int d=r->d-b->d;
        E c=field_calc(k,DIV,r->c[r->d],b->c[b->d]);
        if(q) q->c[d]=c;
        if(!accumulate(k,r,b,d,neg(c))) return false;
        if(mark()>saved+64) keep(saved,r,q);
    }
    keep(saved,r,q);
    return true;
}
static bool quotient(Field *k,Poly *v,const Poly *a,const Poly *b) {
    Poly r=*a,q;
    if(!divrem(k,&r,b,&q) || !empty(&r)) return false;
    *v=q;
    return true;
}
static bool gcd_poly(Field *k,Poly *v,const Poly *a,const Poly *b) {
    int saved=mark();
    Poly tmp[2]={*a,*b},*p=tmp,*q=tmp+1;
    while(!empty(q)) {
        if(!q->d) { rewind_pool(saved);set(v,one());return true; }
        if(!monic(k,q) || !divrem(k,p,q,NULL)) return false;
        keep(saved,p,q);
        Poly *t=p; p=q; q=t;
    }
    *v=*p;
    if(!monic(k,v)) return false;
    keep(saved,v,NULL);
    return true;
}
/* Return a/b modulo a square-free polynomial. Extended Euclid keeps
   just the coefficient of b, and works in the quotient even if V
   is reducible, provided b is a unit at all roots. */
bool field_modular(Field *k,Poly *out,const Poly *a,const Poly *b,const Poly *v) {
    int mem=scratch_mark();
    Poly *p=scratch(6*sizeof *p),*q=p+1,*m=p+2,*n=p+3,*t=p+4,*w=p+5;
#ifdef CAS_GIII
    if((k->algebraic || (k->tangent && k->lower)) && v->d==1) {
        /* Reduce both operands before dividing, especially when the
           integrand is a logarithmic derivative of a moving factor. */
        *p=*a; *q=*b;
        bool ok=divrem(k,p,v,NULL) && divrem(k,q,v,NULL) && !empty(q);
        if(ok) set(out,field_calc(k,DIV,p->c[0],q->c[0]));
        scratch_release(mem);
        return ok && !k->bad;
    }
#endif
    int saved=mark();
    *p=*v; *q=*b; set(m,z()); set(n,one());
    while(q->d) {
        if(!divrem(k,p,q,t) || !product(k,w,t,n) ||
           !accumulate(k,m,w,0,integer(-1))) break;
        if(mark()>saved+24) {
            CasRange live[]={{p->c,p->d+1},{q->c,q->d+1},{m->c,m->d+1},{n->c,n->d+1}};
            cas_retain_ranges(saved,live,4);
        }
        Poly *u=p; p=q; q=u;
        u=m; m=n; n=u;
    }
    bool ok=!q->d && !empty(q) && !k->bad;
    if(ok) {
        scale(k,n,field_calc(k,DIV,one(),q->c[0]));
        ok=product(k,out,n,a) && divrem(k,out,v,NULL);
    }
    scratch_release(mem);
    if(ok) keep(saved,out,NULL);
    return ok;
}
enum { PARTIAL_X, PARTIAL_T, TOTAL };
static bool differentiate(Field *k,Poly *out,const Poly *a,int mode) {
    Poly p;
    set(&p,z());
    p.d=a->d;
    for(int i=0;i<=p.d;i++) p.c[i]=mode==PARTIAL_T?z():field_diff(k,a->c[i]);
    if(mode==TOTAL && k->tangent && a->d) {
        if(a->d+1>=DF_SIZE) return false;
        p.c[++p.d]=z();
    }
    if(mode!=PARTIAL_X) for(int i=1;i<=a->d;i++) {
        int j=i-1+(mode==TOTAL && k->exp);
        E u=field_calc(k,MUL,integer(i),a->c[i]);
        if(mode==TOTAL) u=field_calc(k,MUL,u,k->h);
        int combine=ADD;
#ifdef CAS_GIII
        if(mode==TOTAL && k->tangent<0) combine=SUB;
#endif
        p.c[j]=field_calc(k,combine,p.c[j],u);
        if(mode==TOTAL && k->tangent)
            p.c[j+2]=field_calc(k,ADD,p.c[j+2],u);
    }
    trim(&p);
    *out=p;
    return !k->bad;
}
static E expression(const Poly *p,E t) {
    E ans=z();
    for(int i=p->d;i>=0;i--) if(!zero(p->c[i]))
        ans=add(ans,i?mul(p->c[i],cas_pow_int(t,i)):p->c[i]);
    return ans;
}
bool field_expand(Field *k,E f,Frac *a) {
    tick();
    if(f==k->t || !depends(f,k->t)) {
        set(&a->p,f==k->t?z():field_value(k,f)); set(&a->q,one());
        if(f==k->t) a->p.c[++a->p.d]=one();
        return !k->bad;
    }
    int kind=op(f);
    if(kind<ADD || kind>NEG || !field_expand(k,left(f),a)) return false;
    if(kind==NEG) { scale(k,&a->p,integer(-1)); return !k->bad; }
    int mem=scratch_mark();
    Frac *b=scratch(sizeof *b);
    bool ok=true;
    if(kind==POW) {
        E e=right(f);
        if(cas_exact_den(e)!=1 || num(e)<-DF_MAX || num(e)>DF_MAX) ok=false;
        else {
            int n=num(e);
            if(n<0) { b->p=a->q; b->q=a->p; n=-n; } else *b=*a;
            set(&a->p,one()); set(&a->q,one());
            for(int i=0;i<n && ok;i++) ok=product(k,&a->p,&a->p,&b->p) &&
                                           product(k,&a->q,&a->q,&b->q);
        }
    } else if(!field_expand(k,right(f),b)) ok=false;
    else if(kind==MUL || kind==DIV)
        ok=product(k,&a->p,&a->p,kind==MUL?&b->p:&b->q) &&
           product(k,&a->q,&a->q,kind==MUL?&b->q:&b->p);
    else ok=product(k,&a->p,&a->p,&b->q) && product(k,&b->p,&b->p,&a->q) &&
            accumulate(k,&a->p,&b->p,0,integer(kind==ADD?1:-1)) &&
            product(k,&a->q,&a->q,&b->q);
    scratch_release(mem);
    return ok && !empty(&a->q) && a->q.d<=DF_MAX;
}

/* Coefficients may themselves live in an earlier extension. Keep the
   field generators as independent slots until the final substitution.
   Canonical zero testing at a lower level requires division by a gcd,
   not numeric simplification of the original syntax tree. */
static E rationalize(Field *k,Frac *f) {
    Field *b=k->lower;
    Poly *g=scratch(sizeof *g);
    E result=0;
    if(!empty(&f->q)) {
        if(empty(&f->p)) result=z();
        else if(!f->p.d || !f->q.d || (gcd_poly(b,g,&f->p,&f->q) &&
                (!g->d || (quotient(b,&f->p,&f->p,g) && quotient(b,&f->q,&f->q,g))))) {
            E c=field_calc(b,DIV,one(),f->q.c[f->q.d]);
            scale(b,&f->p,c); scale(b,&f->q,c);
            if(!b->bad) result=divide(expression(&f->p,b->t),expression(&f->q,b->t));
        }
    }
    return result && !b->bad?result:error(k);
}
static E lower_value(Field *k,E a) {
    tick();
    Field *b=k->lower;
    if(k->bad || b->bad) return error(k);
    if(a==b->t) return a;
    int mem=scratch_mark();
    Frac *f=scratch(sizeof *f);
    E result=field_expand(b,a,f)?rationalize(k,f):0;
    scratch_release(mem);
    return result && !b->bad?result:error(k);
}
static E total(Field *k,E a) {
    Field *b=k->lower;
    if(!b) return field_diff(k,a);
    if(!depends(a,b->t)) {
        E d=field_diff(b,a);
        return b->bad?error(k):d;
    }
    /* Differentiate a reduced fraction exactly once at this level.
       A sum of partial derivatives duplicates squared denominators
       and can exceed the degree bound before cancellation. */
    int mem=scratch_mark();
    Frac *f=scratch(2*sizeof *f),*d=f+1;
    E result=0;
    if(field_expand(b,a,f) && differentiate(b,&d->p,&f->p,TOTAL) &&
       differentiate(b,&d->q,&f->q,TOTAL) &&
       product(b,&d->p,&d->p,&f->q) && product(b,&d->q,&d->q,&f->p) &&
       accumulate(b,&d->p,&d->q,0,integer(-1)) && product(b,&d->q,&f->q,&f->q))
        result=rationalize(k,d);
    scratch_release(mem);
    return result && !b->bad?result:error(k);
}

/* If alpha is any root of V, its derivative is -V_x(alpha)/V_t(alpha).
   The derivative of the residue K(alpha) vanishes for every root iff
            K_x V_t - K_t V_x = 0 mod V.
   No factoring over the algebraic closure, interpolation or sampling. */
static bool invariant(Field *k,const Poly *a,const Poly *v,const Poly *x,
                      const Poly *t,bool *proved) {
    int mem=scratch_mark();
    Poly *l=scratch(2*sizeof *l),*r=l+1;
    bool ok=differentiate(k,l,a,PARTIAL_X) && product(k,l,l,t) &&
            differentiate(k,r,a,PARTIAL_T) && product(k,r,r,x) &&
            accumulate(k,l,r,0,integer(-1)) && divrem(k,l,v,NULL);
    if(ok && !empty(l)) { *proved=true; ok=false; }
    scratch_release(mem);
    return ok;
}
static E parametric(Field *k,const Poly *p,const Poly *v,const Poly *a,const Poly *x) {
    int mem=scratch_mark();
    Poly *r=scratch(sizeof *r);
    E result=0;
    if(product(k,r,a,x) && divrem(k,r,v,NULL)) {
        /* Store the second numerator R=K V_x mod V and x itself, so
           substituting x=g(y) keeps the chain rule without re-solving. */
        E aux=node(PAIR,k->x,list(r->c,r->d+1));
        E data=node(PAIR,list(v->c,v->d+1),aux);
        result=node(ROOTSUM,k->t,node(PAIR,list(p->c,p->d+1),data));
    }
    scratch_release(mem);
    return result;
}
/* A simultaneous translation of every root has no effect on its
   residue. Test V(U-c),P(U-c) over Q before retaining a parameterized
   sum. This gives ordinary arctangents and logarithms whenever possible. */
static bool translate(Field *k,Poly *v,const Poly *a,E c) {
    set(v,z());
    for(int i=a->d;i>=0;i--) {
        for(int j=a->d-i;j>0;j--)
            v->c[j]=field_calc(k,SUB,v->c[j-1],field_calc(k,MUL,c,j<=v->d?v->c[j]:z()));
        v->c[0]=field_calc(k,SUB,a->c[i],field_calc(k,MUL,c,v->c[0]));
        v->d=a->d-i;
        if(k->bad) return false;
    }
    for(int j=0;j<=v->d;j++) if(op(v->c[j])!=NUM) return false;
    return true;
}
/* V=(t+c)^2+delta, P=a(t+c)+b. When delta/b^2 is a
   nonzero rational constant, both roots move but all residues stay
   fixed. Integrating at fixed x yields the same logarithmic sum up to
   constants: the two logs of b in the arctangent cancel. */
static E moving_pair(Field field,const Poly *p,const Poly *v) {
    Field *k=&field;
    if(v->d!=2 || p->d>1) return 0;
    E a=p->d?p->c[1]:z();
    if(op(a)!=NUM) return 0;
    E c=field_calc(k,DIV,v->c[1],integer(2));
    E b=field_calc(k,SUB,p->c[0],field_calc(k,MUL,a,c));
    if(k->bad || zero(b)) return 0;
    E delta=field_calc(k,SUB,v->c[0],field_calc(k,MUL,c,c));
    E d=field_calc(k,DIV,delta,field_calc(k,MUL,b,b));
    if(k->bad || !cas_exact_num(d)) return 0;
    E u=add(k->t,c);
    if(num(d)<0) {
        /* Keep the signed separation b*s. Sorting the roots with
           |b| would swap their residues at a crossing. The residues
           are (a +/- 1/s)/2, even by continuation at b=0. No new
           pole is introduced where V(t) itself stays nonzero. */
        E s=unary(SQRT,neg(d)),h=mul(b,s),w=divide(one(),s);
        E l=divide(sub(a,w),integer(2)),r=divide(add(a,w),integer(2));
        return add(mul(l,cas_log_abs(add(k->t,add(c,h)))),
                   mul(r,cas_log_abs(add(k->t,sub(c,h)))));
    }
    E scale=unary(SQRT,d),width=mul(b,scale);
    /* The exponential generator never vanishes. Choose the chart
       that extends through b=0, where atan(u/width) would jump. */
    E angle=k->exp && (zero(c) || cas_strict_sign(c)>0)
        ?neg(unary(ATAN,divide(width,u))):unary(ATAN,divide(u,width));
    E y=divide(angle,scale);
    if(zero(a)) return y;
    return add(mul(divide(a,integer(2)),cas_log_abs(expression(v,k->t))),y);
}
static E translated(Field field,const Poly *p,const Poly *v) {
    Field *k=&field;
    E c=field_calc(k,DIV,v->c[v->d-1],integer(v->d));
    if(k->bad || zero(c)) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Poly *a=scratch(2*sizeof *a),*b=a+1;
    E result=0;
    if(translate(k,b,v,c) && translate(k,a,p,c)) {
        E u=var('Z');
        E y=risch_base(divide(expression(a,u),expression(b,u)),u);
        if(y) result=subst(y,u,add(c,k->t));
    }
    scratch_release(mem);
    if(!result) rewind_pool(saved);
    return result;
}
static E simple(Field *k,const Poly *r,const Poly *v,const Poly *dv,
                E *correction,bool *proved) {
    if(empty(r)) return z();
#ifdef CAS_GIII
    if(k->constants) {
        /* All elements below t are constants for this derivative. */
        if(r->d==dv->d) {
            E c=field_calc(k,DIV,r->c[r->d],dv->c[dv->d]);
            Poly h=*r;
            if(accumulate(k,&h,dv,0,neg(c)) && empty(&h))
                return mul(c,cas_log_abs(expression(v,k->t)));
        }
        return root_log_sum(list(r->c,r->d+1),list(v->c,v->d+1),k->t);
    }
#endif
    Poly *a=scratch(4*sizeof *a),*x=a+1,*t=a+2,*p=a+3;
#ifdef CAS_GIII
    /* A nonzero constant divided by a moving value cannot be constant.
       At a single rational root the test needs no norm inversion. */
    if(k->algebraic && v->d==1 && !r->d && op(r->c[0])==NUM) {
        *a=*dv;
        if(!divrem(k,a,v,NULL) || empty(a)) return 0;
        E rate=field_value(k,a->c[0]);
        if(k->bad) return 0;
        if(op(rate)!=NUM) { *proved=true; return 0; }
    }
#endif
    if(!field_modular(k,a,r,dv,v) || k->bad) return 0;
    if(!a->d) {
        /* In a tower with constant field Q a reduced coefficient
           is constant iff it is rational. Avoid differentiating a large
           moving denominator just to test whether it moves. */
        E c=field_value(k,a->c[0]);
        if(k->bad) return 0;
        if(op(c)!=NUM) { *proved=true; return 0; }
        if(k->exp) *correction=field_calc(k,ADD,*correction,field_calc(k,MUL,c,integer(v->d)));
        if(k->tangent) {
            E term=sub(mul(integer(v->d),k->t),v->c[v->d-1]);
            *correction=add(*correction,mul(c,term));
        }
        return mul(c,cas_log_abs(expression(v,k->t)));
    }
    if(!differentiate(k,x,v,PARTIAL_X) || !differentiate(k,t,v,PARTIAL_T) ||
       !invariant(k,a,v,x,t,proved) || !product(k,p,a,t) || !divrem(k,p,v,NULL)) return 0;
    /* P=K V_t mod V. From P/V at infinity get sum(c_i) and
       sum(c_i alpha_i). For Dt=h(t^2+/-1), each logarithmic derivative
       contributes h c_i (t+alpha_i) to the polynomial part. */
    if(k->tangent) {
        E trace=p->d==v->d-1?p->c[p->d]:z();
        E next=v->d>=2 && p->d>=v->d-2?p->c[v->d-2]:z();
        E moment=field_calc(k,SUB,next,field_calc(k,MUL,trace,v->c[v->d-1]));
        if(k->bad || op(trace)!=NUM) return 0;
        *correction=add(*correction,add(mul(trace,k->t),moment));
    }
    if(k->exp && p->d==v->d-1) {
        if(op(p->c[p->d])!=NUM) return 0;
        *correction=field_calc(k,ADD,*correction,p->c[p->d]);
    }
    if(empty(x)) {
        E y=risch_base(divide(expression(p,k->t),expression(v,k->t)),k->t);
        if(y) return y;
        return root_log_sum(list(p->c,p->d+1),list(v->c,v->d+1),k->t);
    }
    E translated_result=translated(*k,p,v);
    if(translated_result) return translated_result;
    E y=moving_pair(*k,p,v);
    return y?y:parametric(k,p,v,a,x);
}

/* For a square-free normal block V^m choose B modulo V so that
   R+(m-1)B DV vanishes modulo V. Subtract D(B/V^(m-1)), divide
   the numerator by V and continue one pole order lower. */
static E block(Field *k,const Poly *p,const Poly *q,const Poly *v,int m,
               E *correction,bool *proved,const Poly *rate,E *residues,E *excess) {
    Poly *a=scratch(7*sizeof *a),*b=a+1,*c=a+2,*r=a+3,*dv=a+4,*u=a+5,*y=a+6;
    set(a,one());
    for(int i=0;i<m;i++) if(!product(k,a,a,v)) return 0;
    *c=*p;
    if(!quotient(k,b,q,a) || !divrem(k,c,a,NULL) || !field_modular(k,r,c,b,a) ||
       !differentiate(k,dv,v,TOTAL)) return 0;
    E ans=z(),den=expression(v,k->t);
    for(int j=m-1;j>=1;j--) {
        if(!field_modular(k,u,r,dv,v)) return 0;
        scale(k,u,rat(-1,j));
        if(!empty(u)) ans=add(ans,divide(expression(u,k->t),cas_pow_int(den,j)));
        if(!product(k,c,u,dv) || !accumulate(k,r,c,0,integer(j)) ||
           !quotient(k,r,r,v) || !differentiate(k,y,u,TOTAL) ||
           !accumulate(k,r,y,0,integer(-1))) return 0;
        /* For (D + rate)Y the pole of order j+1 is unchanged. The
           additional product first contributes at pole order j. */
        if(rate && (!product(k,c,u,rate) || !accumulate(k,r,c,0,integer(-1)))) return 0;
    }
    if(residues || k->tangent) {
        if(!divrem(k,r,v,u)) return 0;
        *excess=add(*excess,expression(u,k->t));
    }
    if(residues) {
        if(!empty(r)) *residues=add(*residues,divide(expression(r,k->t),den));
        return ans;
    }
    E s=simple(k,r,v,dv,correction,proved);
    return s && !k->bad?add(ans,s):0;
}
static E reduce(Field *k,Frac *a,E rate,E *tail,E *residues,bool *proved) {
    if(residues) *residues=z();
    if(empty(&a->q)) return 0;
    E inv=field_calc(k,DIV,one(),a->q.c[a->q.d]);
    scale(k,&a->p,inv); scale(k,&a->q,inv);
    if(k->bad) return 0;
    Poly *q=&a->q,*p=&a->p;
    int power_t=0;
    if(k->exp) while(power_t<q->d && zero(q->c[power_t])) power_t++;
    if(power_t==q->d) {
        *tail=divide(expression(p,k->t),cas_pow_int(k->t,power_t));
        return z();
    }
    Poly *extra=NULL;
    E excess=z();
    if(rate && !zero(rate)) {
        Frac *w=scratch(sizeof *w);
        if(!field_expand(k,rate,w) || w->q.d) return 0;
        scale(k,&w->p,field_calc(k,DIV,one(),w->q.c[0]));
        extra=&w->p;
    }
    q->d-=power_t;
    memmove(q->c,q->c+power_t,(q->d+1)*sizeof(E));
    Poly *rem=scratch(6*sizeof *rem),*w=rem+1,*g=rem+2,*r=rem+3,*u=rem+4,*v=rem+5;
    /* Split off the special power of t and the polynomial quotient. */
    *w=*p;
    set(u,z()); u->d=power_t; u->c[power_t]=one();
    if(!divrem(k,w,q,NULL) || !field_modular(k,r,w,u,q) ||
       !accumulate(k,p,r,power_t,integer(-1)) || !quotient(k,rem,p,q)) return 0;
    E ans=z(),correction=z();
    if(!differentiate(k,w,q,PARTIAL_T) || !gcd_poly(k,g,q,w) || !quotient(k,w,q,g)) return 0;
    for(int i=1;w->d && i<=q->d;i++) {
        if(!gcd_poly(k,u,w,g) || !quotient(k,v,w,u)) return 0;
        if(v->d) {
            int mem=scratch_mark();
            E t=block(k,r,q,v,i,&correction,proved,extra,residues,&excess);
            scratch_release(mem);
            if(!t || k->bad) return 0;
            ans=add(ans,t);
        }
        *w=*u;
        if(!quotient(k,g,g,u)) return 0;
    }
    if(w->d || g->d || k->bad) return 0;
    *tail=add(excess,sub(divide(expression(rem,k->t),cas_pow_int(k->t,power_t)),mul(correction,k->h)));
    return ans;
}
E normal_poles(E f,E x,E t,E h,bool exponential,E *tail,bool *proved) {
    Field k={.x=x,.t=t,.h=h,.exp=exponential};
    E answer=field_split(&k,f,0,tail,NULL,proved);
    return answer && !zero(answer)?answer:0;
}

E field_split(Field *k,E f,E rate,E *tail,E *residues,bool *proved) {
    int mem=scratch_mark();
    Frac *a=scratch(sizeof *a);
    E answer=field_expand(k,f,a)?reduce(k,a,rate,tail,residues,proved):0;
    scratch_release(mem);
    return answer;
}

#ifdef CAS_GIII
/* Q(a,b,...)(t). Keep the constants algebraically independent until
   explicit substitution. Each coefficient is reduced in its own
   rational function field so a zero test uses no floating samples. */
typedef struct { E names[26],t; int n; } Parameters;
static bool identify(Parameters *s,E f) {
    tick();
    int k=op(f);
    if(k==NUM || f==s->t) return true;
    if(k==VAR) {
        for(int i=0;i<s->n;i++) if(f==s->names[i]) return true;
        if(s->n>=26) return false;
        s->names[s->n++]=f;
        return true;
    }
    if(k==POW && (cas_exact_den(right(f))!=1)) return false;
    return k>=ADD && k<=NEG && identify(s,left(f)) &&
           (!right(f) || identify(s,right(f)));
}
static Field *parameter_field(Parameters *s) {
    Field *chain=scratch(s->n*sizeof(Field));
    for(int i=0;i<s->n;i++) {
        chain[i]=(Field){.x=s->names[0],.t=i+1==s->n?s->t:s->names[i+1],
            .lower=i?chain+i-1:NULL,.h=i+1==s->n?one():z(),.constants=true};
    }
    return chain+s->n-1;
}
/* One specialization with nonzero leading coefficient and nonzero
   discriminant proves the generic discriminant is not identically zero.
   Every intermediate value must be an exact rational at that point.
   An unlucky specialization is not a proof of a repeated root. */
static E sample_coefficient(E a,int trial) {
    tick();
    int k=op(a);
    if(k==NUM) return a;
    if(k==VAR) {
        int i=(unsigned char)letter(a);
        return integer(!trial?1:trial==1?(i&1?1:-1):1+(i*trial)%7);
    }
    E l=sample_coefficient(left(a),trial);
    if(!l) return 0;
    if(k==NEG) return neg(l);
    E r=sample_coefficient(right(a),trial);
    if(!r || (k==DIV && zero(r)) || (k==POW && zero(l) && num(r)<0)) return 0;
    E b=binary(k,l,r);
    return op(b)==NUM?b:0;
}
/* A variable times nonzero constants can vanish only at that
   variable's zero. A translation has an equally explicit test. */
static E variable_factor(E a,E t) {
    int k=op(a);
    if(k==VAR) return depends(t,a)?0:a;
    if(k<ADD || k>NEG) return 0;
    E l=left(a),r=right(a);
    if(k==NEG || (k==POW && cas_exact_den(r)==1 && num(r)>0))
        return variable_factor(l,t);
    if(k==MUL && cas_strict_sign(l)) return variable_factor(r,t);
    if((k==MUL || k==DIV) && cas_strict_sign(r)) return variable_factor(l,t);
    if(k==ADD || k==SUB) {
        if((op(l)==VAR && !depends(t,l) && cas_strict_sign(r)) ||
           (op(r)==VAR && !depends(t,r) && cas_strict_sign(l))) return a;
    }
    return 0;
}
E cas_simple_parameters(E *p,int m,E *q,int n,E t,E *at_zero) {
    if(m<0 || m>=n) return 0;
    /* For Q=a*t^n+b, Q' can vanish only at zero. Prove a,b
       nonzero directly, even outside the rational parameter field.
       Share this check with the reader of a printed root sum. */
    if(n>=3 && n<=ROOT_DEG && (op(q[0])!=NUM || op(q[n])!=NUM)) {
        int i=1;
        while(i<n && zero(q[i])) ++i;
        if(i==n) {
            bool a=cas_strict_sign(q[n]),b=cas_strict_sign(q[0]);
            E v=0;
            if(a!=b) v=variable_factor(a?q[0]:q[n],t);
            /* Preserve the existing rational-parameter representation.
               Only the mixed non-rational case needs this extension. */
            Parameters test={0};
            if((a && b) || (v && (!identify(&test,q[0]) || !identify(&test,q[n])))) {
                for(int j=0;j<=m;j++) if(!zero(p[j]) && !cas_strict_sign(p[j]) &&
                   !variable_factor(p[j],t)) return 0;
                if(at_zero && v) *at_zero=v;
                return root_log_sum(list(p,m+1),list(q,n+1),t);
            }
        }
    }
    Parameters s={0};
    for(int i=0;i<=n;i++) if(!identify(&s,q[i])) return 0;
    for(int i=0;i<=m;i++) if(!identify(&s,p[i])) return 0;
    if(!s.n) return 0;
    for(int i=0;i<s.n;i++) if(depends(t,s.names[i])) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    bool ok=false;
    for(int j=0;j<4 && !ok;j++) {
        E *b=scratch((n+1)*sizeof *b);
        int i=0;
        while(i<=n && (b[i]=sample_coefficient(q[i],j))) ++i;
        ok=i>n && !zero(b[n]) && cas_squarefree(b,n);
        cas_rewind(mem,saved);
    }
    return ok?root_log_sum(list(p,m+1),list(q,n+1),t):0;
}
E cas_constant_integral(E f,E x) {
    Parameters s={.t=x};
    if(!identify(&s,f) || !s.n) return 0;
    Field *k=parameter_field(&s);
    E tail=z();
    bool ignored=false;
    E y=field_split(k,f,0,&tail,NULL,&ignored);
    if(!y || k->bad || zero(tail)) return k->bad?0:y;
    Frac *r=scratch(sizeof *r);
    if(!field_expand(k,tail,r) || r->q.d) return 0;
    for(int i=0;i<=r->p.d;i++) if(!zero(r->p.c[i])) {
        E b=field_calc(k,MUL,integer(i+1),r->q.c[0]);
        E c=field_calc(k,DIV,r->p.c[i],b);
        y=cas_add_mul(y,c,cas_pow_int(x,i+1));
    }
    return k->bad?0:y;
}
static Field *read_parameters(E p,E q,E t,Frac *r) {
    Parameters s={0};
    r->p.d=length(p)-1; r->q.d=length(q)-1;
    if(r->q.d>DF_MAX || r->p.d<0 || r->p.d>=r->q.d) return NULL;
    for(int i=0;i<=r->p.d;i++,p=right(p))
        if(!identify(&s,r->p.c[i]=left(p))) return NULL;
    for(int i=0;i<=r->q.d;i++,q=right(q))
        if(!identify(&s,r->q.c[i]=left(q))) return NULL;
    if(!s.n) return NULL;
    if(t) for(int i=0;i<s.n;i++) if(depends(t,s.names[i])) return NULL;
    s.t=var('@');
    Field *k=parameter_field(&s);
    for(int i=0;i<=r->p.d;i++) r->p.c[i]=field_value(k,r->p.c[i]);
    for(int i=0;i<=r->q.d;i++) r->q.c[i]=field_value(k,r->q.c[i]);
    trim(&r->p);
    return k->bad || zero(r->q.c[r->q.d])?NULL:k;
}
E cas_parameter_sum(E p,E q,E t) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    int n=length(q)-1,m=length(p)-1;
    if(n<1 || m<0 || m>=n) return 0;
    E *a=scratch((m+n+2)*sizeof *a),*b=a+m+1;
    int i=0;
    for(E u=q;u;u=right(u)) b[i++]=left(u);
    i=0;
    for(E u=p;u;u=right(u)) a[i++]=left(u);
    E sum=cas_simple_parameters(a,m,b,n,t,NULL);
    scratch_release(mem);
    if(sum || n>DF_MAX) return sum;
    Frac *r=scratch(sizeof *r);
    Field *k=read_parameters(p,q,t,r);
    Poly *dv=scratch(2*sizeof *dv),*g=dv+1;
    bool ok=k && differentiate(k,dv,&r->q,PARTIAL_T) &&
        gcd_poly(k,g,&r->q,dv) && !g->d && !k->bad;
    cas_rewind(mem,saved);
    return ok?root_log_sum(p,q,t):0;
}
/* Differentiate the logarithmic sum L(P,Q,t) with respect to a
   parameter x. Each root r moves at -Q_x(r)/Q_t(r). Taking
   B=P Q_x/Q_t mod Q gives
   D L = (Dt P+B)/Q + L(P_x - B_t + (B Q_t-P Q_x)/Q,Q,t).
   This also differentiates the residues when they vary with x. */
static E derivative_in_field(E p,E q,E t,E x) {
    Frac *r=scratch(sizeof *r);
    Field *k=read_parameters(p,q,0,r);
    if(!k) return 0;
    Poly *v=&r->q,*a=&r->p;
    Poly *dx=scratch(7*sizeof *dx),*dt=dx+1,*h=dx+2,*b=dx+3,
         *l=dx+4,*w=dx+5,*c=dx+6;
    dx->d=v->d; l->d=a->d;
    for(int i=0;i<=v->d;i++) dx->c[i]=field_value(k,diff(v->c[i],x));
    for(int i=0;i<=a->d;i++) l->c[i]=field_value(k,diff(a->c[i],x));
    trim(dx); trim(l);
    if(!differentiate(k,dt,v,PARTIAL_T) || !product(k,h,a,dx)) return 0;
    *w=*h;
    if(!divrem(k,w,v,NULL) || !field_modular(k,b,w,dt,v) ||
       !product(k,w,b,dt) || !accumulate(k,w,h,0,integer(-1)) ||
       !quotient(k,c,w,v) || !accumulate(k,l,c,0,one()) ||
       !differentiate(k,w,b,PARTIAL_T) || !accumulate(k,l,w,0,integer(-1)) ||
       k->bad || l->d>=v->d) return 0;
    E y=divide(add(mul(diff(t,x),expression(a,t)),expression(b,t)),expression(v,t));
    if(!empty(l)) y=add(y,root_log_sum(list(l->c,l->d+1),q,t));
    return y;
}
E cas_parameter_diff(E p,E q,E t,E x) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E y=derivative_in_field(p,q,t,x);
    scratch_release(mem);
    if(!y) rewind_pool(saved);
    return y?retain_expr(saved,y):0;
}
#endif

/* Build a checked extension tower for rational functions involving more
   than one generator. Every field step must be transcendental before a
   residue obstruction is meaningful. Unverified dependencies are skipped. */
enum { LEVELS=20 };
typedef struct {
    int n;
    E x,atom[LEVELS],arg[LEVELS],display[LEVELS];
    Field step[LEVELS];
    bool nested;
} Chain;

static bool independent(const Chain *s,const Field *k) {
    int n=0;
    for(Field *p=k->lower;p;p=p->lower) if(p->exp==k->exp) n++;
    if(!n) return true;
    int mem=scratch_mark();
    QFrac *v=scratch((n+1)*sizeof *v);
    QPoly *common=scratch(3*sizeof *common),*g=common+1,*w=common+2;
    qp_set(common,one());
    int j=n;
    for(const Field *p=k;p;p=p->lower) if(p->exp==k->exp) {
        if(!qf_read(p->h,s->x,&v[j]) || !qp_gcd(g,common,&v[j].q) ||
           !qp_div(w,&v[j].q,g) || !qp_mul(common,common,w)) return false;
        j--;
    }
    E (*a)[n+1]=scratch((ROOT_DEG+1)*(n+1)*sizeof(E));
    int rows=0;
    for(j=0;j<=n;j++) {
        if(!qp_div(w,common,&v[j].q) || !qp_mul(w,w,&v[j].p)) return false;
        if(rows<w->d+1) rows=w->d+1;
        for(int i=0;i<=w->d;i++) a[i][j]=w->c[i];
    }
    E y[LEVELS];
    bool ok=exact_solve(&a[0][0],rows,n,y)==2;
    scratch_release(mem);
    return ok;
}
static bool monomial(const Poly *p) {
    for(int i=0;i<p->d;i++) if(!zero(p->c[i])) return false;
    return true;
}
/* For a primitive logarithm the only special factors are constants;
   for an exponential the generator itself is also special. A normal
   divisor of u gives Du/u a simple pole, impossible for a derivative.
   A normal pole of u gives Du a multiple pole, impossible for a
   logarithmic derivative. At infinity use the polynomial degree of Du. */
static bool nested_step(Field *k,E u,int kind) {
    Field *p=k->lower;
    /* An unrelated exponential cannot supply a missing primitive:
       take the constant Laurent coefficient at zero. Likewise an
       unrelated primitive cannot supply a missing exponential:
       take the leading coefficient of a logarithmic derivative
       at infinity. Never skip another step of the same type. */
    while(p && k->exp!=p->exp && !depends(u,p->t)) p=p->lower;
    if(!p || !depends(u,p->t)) return false;
    Frac *r=scratch(sizeof *r);
    /* atan(u) is a primitive of Du/(1+u^2). At a normal divisor
       of u-i or u+i its derivative has a simple pole with nonzero
       residue. A pole of u alone gives no such certificate. */
    if(kind==ATAN) {
        E v=field_calc(k,ADD,one(),field_calc(k,MUL,u,u));
        return !k->bad && field_expand(p,v,r) && r->p.d &&
               (!p->exp || !monomial(&r->p));
    }
    if(!field_expand(p,u,r)) return false;
    bool normal_den=r->q.d && (!p->exp || !monomial(&r->q));
    if(!k->exp)
        return normal_den || (r->p.d && (!p->exp || !monomial(&r->p)));
    if(normal_den) return true;
    if(!field_expand(p,k->h,r)) return false;
    return r->p.d>r->q.d || (p->exp && r->q.d>0 && !zero(r->p.c[0]));
}
static E encode_generator(Chain *,E,int,E);
static E encode(Chain *s,E f) {
    tick();
    int kind=op(f);
    if(f==s->x || kind==NUM) return f;
    /* A variable power on a positive real base introduces an exponential
       of a logarithmic generator. Reuse the same checked tower when the
       base is itself an exponential, e.g. (x^x)^x. */
    if(kind==POW && depends(left(f),s->x) && depends(right(f),s->x)) {
        E a=left(f),b=right(f);
        while(op(a)==POW && depends(right(a),s->x)) {
            b=mul(b,right(a));
            a=left(a);
        }
        if(op(a)==NUM || op(a)==ABS) return 0;
        E y=encode(s,unary(EXP,mul(b,unary(LOG,a))));
        if(y) for(int j=0;j<s->n;j++)
            if(s->step[j].t==y && s->step[j].exp) s->display[j]=f;
        return y;
    }
    if(kind>=ADD && kind<=NEG) {
        if(kind==POW && (cas_exact_den(right(f))!=1 ||
             num(right(f))< -DF_MAX || num(right(f))>DF_MAX)) return 0;
        E a=encode(s,left(f));
        if(!a) return 0;
        if(kind==NEG) return neg(a);
        E b=encode(s,right(f));
        if(!b || (kind==DIV && zero(b)) || (kind==POW && zero(a) && num(b)<0)) return 0;
        return binary(kind,a,b);
    }
    if(kind!=EXP && kind!=LOG && kind!=ATAN) return 0;
    for(int i=0;i<s->n;i++) if(f==s->atom[i]) return s->step[i].t;
    E arg=left(f);
    if(kind==EXP && op(arg)==NEG) {
        E t=encode(s,unary(EXP,left(arg)));
        return t?divide(one(),t):0;
    }
    if(kind==EXP && op(arg)==MUL && cas_exact_den(left(arg))==1 &&
       num(left(arg))>=-DF_MAX && num(left(arg))<=DF_MAX && !isint(left(arg),1)) {
        E t=encode(s,unary(EXP,right(arg)));
        return t?power(t,left(arg)):0;
    }
    if(kind==LOG && op(arg)==ABS) arg=left(arg);
    return encode_generator(s,f,kind,encode(s,arg));
}
/* A long polynomial may have dozens of nested arithmetic nodes. Keep
   the rational-function workspace in the generator step only, after
   the recursive descent through its argument has returned. */
static __attribute__((noinline)) E encode_generator(Chain *s,E f,int kind,E u) {
    if(!u || s->n>=LEVELS) return 0;
    int i=s->n;
    Field *k=&s->step[i];
    *k=(Field){.x=s->x,.t=var('D'+i),.exp=kind==EXP,.lower=i?k-1:NULL};
    u=field_value(k,u);
    if(k->bad || op(u)==NUM) return 0;
    for(int j=0;j<i;j++) if(u==s->arg[j] && kind==op(s->atom[j]))
        return s->step[j].t;
    /* Generators already have a checked derivative. Reuse it for
       chains such as log(log(...)) without re-expanding their defining
       fractions at every earlier level. */
    E d=0;
    for(Field *b=k->lower;b;b=b->lower) if(b->t==u) {
        d=b->exp?mul(b->h,u):b->h;
        break;
    }
    if(!d) d=field_diff(k,u);
    if(k->bad || zero(d)) return 0;
    E den=kind==ATAN?field_calc(k,ADD,one(),field_calc(k,MUL,u,u)):u;
    k->h=k->exp?d:field_calc(k,DIV,d,den);
    if(k->bad || zero(k->h)) return 0;
    int mem=scratch_mark();
    bool nested=false;
    for(int j=0;j<i;j++) if(depends(u,s->step[j].t)) nested=true;
    bool ok=nested?nested_step(k,u,kind):(!s->nested && independent(s,k));
    /* If Du is rational, partial differentiation in any of the
       independent primitive generators commutes with D. Hence u is
       affine in those generators with rational constant coefficients.
       A nonzero atan component contributes a nonzero imaginary residue
       somewhere (the checked atan rates are independent). Logs have
       real residues. Rational derivatives and earlier exp(R) rates
       have zero residues. A logarithmic derivative in this tower with
       rational value descends by leading coefficients, up to integer
       multiples of those earlier rates. Its residues must be integers.
       Thus no power of exp(u) can lie in the preceding field. */
    if(!ok && nested && k->exp && !s->nested && !k->bad) {
        QFrac r;
        if(qf_read(k->h,s->x,&r)) {
            for(int j=0;j<i;j++) if(op(s->atom[j])==ATAN && depends(u,s->step[j].t)) {
                E v=diff(u,s->step[j].t);
                v=field_value(k,v);
                if(!k->bad && op(v)==NUM && !zero(v)) { ok=true; break; }
            }
        }
    }
    scratch_release(mem);
    if(!ok || k->bad) return 0;
    s->nested|=nested;
    s->atom[i]=f; s->arg[i]=u; s->n++;
    return k->t;
}
/* Adjoin independent rational arguments outside nested generators
   first. Thus a*log(log(x)) and log(log(x))*a get the same tower when
   a=exp(x), even though a later syntactic visit would encounter a
   rational argument after an already nested step. */
static bool has_function(E f) {
    if(op(f)<ADD) return false;
    if(op(f)==EXP || op(f)==LOG || op(f)==ATAN) return true;
    return has_function(left(f)) || has_function(right(f));
}
static bool preload(Chain *s,E f,int first) {
    if(op(f)<ADD) return true;
    tick();
    int kind=op(f);
    if(kind==EXP || kind==LOG || kind==ATAN) {
        if(has_function(left(f))) return !first || preload(s,left(f),first);
        return (first && (kind==EXP)!=(first==EXP)) || encode(s,f);
    }
    return preload(s,left(f),first) && preload(s,right(f),first);
}
static E decode(const Chain *s,E f) {
    for(int i=s->n-1;i>=0;i--) if(depends(f,s->step[i].t))
        f=subst(f,s->step[i].t,s->display[i]?s->display[i]:s->atom[i]);
    return f;
}
/* For a wave of phase U and nonzero rational amplitude, check its
   rate DU in the last field F(t). If DU has positive polynomial
   degree in a primitive t, a Laurent mode would require
       DY + lambda*DU*Y = r(x).
   Normal finite poles exclude denominators of Y, and the top
   polynomial degree cannot match. In an exponential t with DU a
   nonconstant Laurent polynomial without constant term, neither 0
   nor infinity permits a pole of Y. At least one forces a zero.
   In both cases a logarithmic derivative has no such principal
   part, so the new exponential is transcendental, also for lambda=i.
   A tangent has a simple pole whose residue is proportional to r/DU,
   hence nonconstant in t. */
bool field_wave_obstruction(E phase,E x) {
    Chain *s=scratch(sizeof *s);
    s->x=x;
    if(!preload(s,phase,0)) return false;
    E u=encode(s,phase);
    if(!u || !s->n) return false;
    Field *k=&s->step[s->n-1];
    Field parent={.x=x,.lower=k};
    E h=field_diff(&parent,u);
    Frac *r=scratch(sizeof *r);
    if(parent.bad || !field_expand(k,h,r) || k->bad || empty(&r->p)) return false;
    if(!k->exp) return !r->q.d && r->p.d>0;
    return monomial(&r->q) && (r->q.d>r->p.d || zero(r->p.c[r->q.d]));
}
E tower_poles(E f,E x,E *tail,bool *proved) {
    if(op(f)<ADD) return 0;
    int mem=scratch_mark(),saved=mark(),first=0;
    E ans=0;
    for(int pass=0;pass<2;pass++) {
        Chain *s=scratch(sizeof *s);
        s->x=x;
        E a=preload(s,f,first) && (!first || preload(s,f,first==EXP?LOG:EXP))
            ?encode(s,f):0,rem=0;
        if(a && s->n) {
            Field *k=s->step+s->n-1;
            int checkpoint=scratch_mark();
            ans=field_integrate(k,a,&rem,proved);
            scratch_release(checkpoint);
            if(ans && !k->bad) {
                ans=decode(s,ans);
                *tail=decode(s,rem);
            } else ans=0;
        }
        if(ans || *proved || pass || s->n<2) break;
        /* A different order can make the rate polynomial in a primitive
           generator, avoiding resonant exponential modes or a large
           intermediate fraction. Only reorder the independent steps. */
        for(int j=1;j<s->n;j++) if(s->step[j].exp!=s->step[0].exp) {
            first=s->step[0].exp?LOG:EXP;
            break;
        }
        if(!first) break;
        cas_rewind(mem,saved);
    }
    scratch_release(mem);
    return ans;
}

static bool parameter(E f,E *x) {
    if(op(f)==NUM) return true;
    if(op(f)==VAR) {
        if(!*x) *x=f;
        return f==*x;
    }
    if(op(f)==EXP || op(f)==LOG || op(f)==ATAN || op(f)==ABS) return parameter(left(f),x);
    return op(f)>=ADD && op(f)<=NEG && parameter(left(f),x) &&
           (!right(f) || parameter(right(f),x));
}
/* Validate a user-supplied parametric root sum instead of accepting an
   identity that differentiates incorrectly when the residues vary. */
E parse_parametric(E p,E q,E t) {
    int mem=scratch_mark();
    Poly *a=scratch(5*sizeof *a),*v=a+1,*x=a+2,*u=a+3,*r=a+4;
    Field k={.t=t};
    a->d=length(p)-1; v->d=length(q)-1;
    for(int i=0;i<=a->d;i++) if(!parameter(a->c[i]=nth(p,i),&k.x)) return fail("RootSum field");
    for(int i=0;i<=v->d;i++) if(!parameter(v->c[i]=nth(q,i),&k.x)) return fail("RootSum field");
    if(!k.x || !isint(v->c[v->d],1)) return fail("Need monic Q");
    Chain *s=scratch(sizeof *s);
    s->x=k.x;
    for(int j=0;j<2;j++) {
        Poly *b=j?a:v;
        for(int i=0;i<=b->d;i++)
            if(!(b->c[i]=encode(s,b->c[i]))) return fail("RootSum field");
    }
    if(s->n) k.lower=s->step+s->n-1;
    for(int i=0;i<=a->d;i++) a->c[i]=field_value(&k,a->c[i]);
    for(int i=0;i<=v->d;i++) v->c[i]=field_value(&k,v->c[i]);
    if(k.bad) return fail("RootSum field");
    bool obstruction=false;
    if(!differentiate(&k,x,v,PARTIAL_X) || !differentiate(&k,u,v,PARTIAL_T) ||
       !field_modular(&k,r,a,u,v)) return fail("RootSum modulus");
    if(!invariant(&k,r,v,x,u,&obstruction)) return fail("RootSum residues");
    E result=parametric(&k,a,v,r,x);
    if(result) result=decode(s,result);
    scratch_release(mem);
    return result?result:fail("RootSum field");
}
/* Differential equations with a normal pole in the coefficient.
   For Dy + (A/B)y = C/D, assume every normal factor of B occurs at
   least twice. At such a pole the product dominates Dy. Consequently
   y=(B/D)t^s P with polynomial P. At all other normal poles D already
   bounds the denominator of y. The special factors are handled below. */
static int valuation(const Poly *p) {
    int i=0;
    while(i<p->d && zero(p->c[i])) i++;
    return i;
}
static bool cancel(Field *k,Frac *f) {
    if(!f->p.d || !f->q.d) return !empty(&f->q);
    Poly *g=scratch(sizeof *g);
    return gcd_poly(k,g,&f->p,&f->q) && (!g->d ||
        (quotient(k,&f->p,&f->p,g) && quotient(k,&f->q,&f->q,g)));
}
static bool shift_poly(Poly *p,int n) {
    if(empty(p)) return true;
    if(n<0 || p->d+n>=DF_SIZE) return false;
    memmove(p->c+n,p->c,(p->d+1)*sizeof(E));
    for(int j=0;j<n;j++) p->c[j]=z();
    p->d+=n;
    return true;
}
/* At infinity in a primitive or exponential generator s, every
   logarithmic derivative has nonpositive degree. The same holds at
   s=0 if s is exponential. If h has a pole there, a resonant mode
   n must cancel the leading coefficient of c+n*h. */
static E leading_ratio(Field *p,E h,E c) {
    if(p->tangent || p->constants) return 0;
    int mem=scratch_mark();
    Frac *u=scratch(2*sizeof *u),*v=u+1;
    E q=0;
    if(field_expand(p,h,u) && field_expand(p,c,v) && !p->bad) {
        int i=u->p.d,j=u->q.d,r=v->p.d,s=v->q.d;
        int d=i-j,e=r-s;
        if(d<=0 && p->exp) {
            i=valuation(&u->p); j=valuation(&u->q);
            r=valuation(&v->p); s=valuation(&v->q);
            d=j-i; e=s-r;
        }
        if(d>0 && e<d) q=z();
        if(d>0 && e==d) {
            E a=field_calc(p,MUL,v->p.c[r],u->q.c[j]);
            E b=field_calc(p,MUL,u->p.c[i],v->q.c[s]);
            q=field_calc(p,DIV,a,b);
        }
    }
    scratch_release(mem);
    return p->bad?0:q;
}
#ifdef CAS_GIII
/* Below an exponential, adjoining primitive generators cannot turn
   a rational function with a nonzero polynomial part into a logarithmic
   derivative. In a primitive z, take the leading coefficients at z=infinity
   in DY/Y. The limit is the logarithmic derivative of the ratio of
   those coefficients. Repeat down to Q(x), where it tends to zero.
   Thus c+n*h must cancel at least its highest nonnegative power of x. */
static E infinity_mode(Field *k,E c,bool *impossible) {
    if(!k->exp || !k->lower || k->algebraic || k->bad) return 0;
    for(Field *p=k->lower;p;p=p->lower)
        if(p->exp || p->tangent || p->constants || p->algebraic) return 0;
    QFrac a,b;
    if(!qf_read(c,k->x,&a) || !qf_read(k->h,k->x,&b) || qp_zero(&b.p)) return 0;
    int dc=a.p.d-a.q.d, dh=b.p.d-b.q.d;
    if(dh<0 && dc<0) return 0;
    if(dc>dh) { *impossible=true; return 0; } /* no integer can cancel the leading term */
    if(dc<dh) return z();
    return divide(mul(a.p.c[a.p.d],b.q.c[b.q.d]),mul(a.q.c[a.q.d],b.p.c[b.p.d]));
}
#endif
/* When the leading coefficient is c*h, a resonance could occur
   only in degree -c. Otherwise a rational multiple of the checked
   generator (or its logarithmic derivative) would be exact below. */
int field_resonance(Field *k,E a,E b,int bound,bool upper,bool *known) {
    E c=field_calc(k,DIV,a,b);
    E q=field_calc(k,DIV,c,k->h);
    if(op(q)!=NUM && k->exp && k->lower && !k->bad) {
        E r=leading_ratio(k->lower,k->h,c);
        if(k->lower->bad) k->bad=true;
        if(r && op(r)==NUM) q=r;
    }
#ifdef CAS_GIII
    if(op(q)!=NUM && k->exp && !k->algebraic && k->lower && !k->bad) {
        bool impossible=false;
        int saved=mark(),mem=scratch_mark();
        E r=infinity_mode(k,c,&impossible);
        scratch_release(mem);
        if(r && op(r)==NUM) q=retain_expr(saved,r);
        else rewind_pool(saved);
        if(impossible) return bound;
    }
#endif
    if(op(q)!=NUM) {
        /* At the first level a nonzero rational derivative has
           either a polynomial part or a multiple pole. It cannot be
           the logarithmic derivative of a rational function. */
        E primitive=0;
        if(!k->lower && !k->bad && rational_rde(z(),c,k->x,&primitive)==1) {
            if(k->exp) return bound;
            return bound<0?0:bound;
        }
        *known=false;
        return bound;
    }
    if(den(q)>1) return bound;
    int n=-num(q);
    if((upper && n<=bound) || (!upper && n>=bound)) return bound;
    if(n>DF_MAX || n< -DF_MAX) { *known=false; return bound; }
    return n;
}
static int pole_bounds(Field *k,const Frac *a,const Frac *b,int *s,bool *known) {
    int da=a->p.d-a->q.d,db=b->p.d-b->q.d;
    int top=db-da;
    *s=0;
    if(k->exp) {
        int i=valuation(&a->p),j=valuation(&a->q);
        int lo=valuation(&b->p)-valuation(&b->q);
        if(i<j) lo+=j-i;
        else if(i>j) lo=lo>0?0:lo;
        else lo=field_resonance(k,a->p.c[i],a->q.c[j],lo,false,known);
        *s=lo-j+valuation(&b->q);
        if(da<0) top=db>0?db:0;
        else if(!da) top=field_resonance(k,a->p.c[a->p.d],a->q.c[a->q.d],db,true,known);
    } else if(da<0) {
        /* In degree n the leading coefficient must be constant when
           n > db. The next equation contains n*h plus the 1/t term. */
        top=db+1;
        if(da< -1) top=top<0?0:top;
        else top=field_resonance(k,a->p.c[a->p.d],a->q.c[a->q.d],top,true,known);
    } else if(!da) *known=false;
    return top-a->q.d+b->q.d-*s;
}
/* Lift P modulo successive powers of W, the product of the distinct
   normal factors of B. In M DP + N P = R, M is divisible by W^2
   and N is a unit modulo W. Hence P0 = R/N mod W. Substitution
   P=P0+W P1 gives the next equation without growing M. */
E field_pole_rde(Field *k,E rate,E rhs,bool *proved) {
    Frac *a=scratch(2*sizeof *a),*b=a+1;
    if(!field_expand(k,rate,a) || !a->q.d || !cancel(k,a) || empty(&a->p)) return 0;
    Poly *w=scratch(11*sizeof *w),*g=w+1,*u=g+1,*v=u+1,*m=v+1,*n=m+1,*r=n+1;
    Poly *p=r+1,*base=p+1,*part=base+1,*step=part+1;
    *u=a->q;
    if(k->exp) {
        int j=valuation(u);
        u->d-=j;
        memmove(u->c,u->c+j,(u->d+1)*sizeof(E));
    }
    if(!u->d || !differentiate(k,v,u,PARTIAL_T) || !gcd_poly(k,g,u,v) ||
       !quotient(k,w,u,g) || !w->d || !quotient(k,v,g,w)) return 0;
    if(!field_expand(k,rhs,b) || !cancel(k,b) || k->bad) return 0;
    if(empty(&b->p)) return z();
    int s;
    bool known=true;
    int d=pole_bounds(k,a,b,&s,&known);
    if(k->bad) return 0;
    if(d<0) { *proved=known; return 0; }
    if(d>DF_MAX || s>DF_MAX || s< -DF_MAX) return 0;
    /* M=BD, N=D(A+DB)-B DD+s h M, R=CD t^(-s). */
    if(!product(k,m,&a->q,&b->q) || !differentiate(k,u,&a->q,TOTAL) ||
       !accumulate(k,u,&a->p,0,one()) || !product(k,n,&b->q,u) ||
       !differentiate(k,u,&b->q,TOTAL) || !product(k,v,&a->q,u) ||
       !accumulate(k,n,v,0,integer(-1)) || !product(k,r,&b->p,&b->q)) return 0;
    if(s && !accumulate(k,n,m,0,field_calc(k,MUL,integer(s),k->h))) return 0;
    if(s<0 && !shift_poly(r,-s)) return 0;
    if(s>0 && (!shift_poly(m,s) || !shift_poly(n,s))) return 0;
    if(!gcd_poly(k,g,m,n) || !quotient(k,m,m,g) || !quotient(k,n,n,g) ||
       !divrem(k,r,g,v)) return 0;
    if(!empty(r)) { *proved=known; return 0; }
    *r=*v;
    if(!quotient(k,u,m,w) || !quotient(k,v,u,w) ||
       !differentiate(k,step,w,TOTAL) || !product(k,step,step,u)) return 0;
    set(p,z()); set(base,one());
    for(int i=0;i<=d && !empty(r);i+=w->d) {
        *v=*n; *u=*r;
        if(!divrem(k,v,w,NULL) || !divrem(k,u,w,NULL) || !field_modular(k,part,u,v,w)) return 0;
        if(!empty(part) && part->d+i>d) { *proved=known; return 0; }
        if(!product(k,u,base,part) || !accumulate(k,p,u,0,one()) ||
           !differentiate(k,u,part,TOTAL) || !product(k,v,m,u) ||
           !accumulate(k,r,v,0,integer(-1)) || !product(k,v,n,part) ||
           !accumulate(k,r,v,0,integer(-1)) || !quotient(k,r,r,w) ||
           !accumulate(k,n,step,0,one()) || !product(k,base,base,w)) return 0;
    }
    if(k->bad) return 0;
    if(!empty(r)) { *proved=known; return 0; }
    E y=mul(expression(p,k->t),cas_pow_int(k->t,s));
    return divide(mul(y,expression(&a->q,k->t)),expression(&b->q,k->t));
}

/* In Q(x)(tan(u/2)), S=t^2+1 is special. Write the normalized
   denominator as W S^m and split off the W part by modular inversion.
   Return its primitive, leaving a polynomial and proper N/S^m. */
E field_tangent_parts(Field *k,E f,Poly *poly,Poly *proper,int *order,bool *proved) {
    int mem=scratch_mark();
    Frac *a=scratch(2*sizeof *a),*b=a+1;
    Poly *s=scratch(4*sizeof *s),*d=s+1,*r=s+2,*u=s+3;
    if(!field_expand(k,f,a) || empty(&a->q)) return 0;
    /* Hermite reduction also works on unreduced fractions. Avoid
       a separate numerator gcd over an algebraic coefficient field. */
#ifdef CAS_GIII
    if(!k->algebraic && !k->lower)
#endif
        if(!cancel(k,a)) return 0;
    E c=field_calc(k,DIV,one(),a->q.c[a->q.d]);
    scale(k,&a->p,c);
    scale(k,&a->q,c);
    *order=0;
    set(d,one());
    s->d=2; s->c[0]=s->c[2]=one(); s->c[1]=z();
#ifdef CAS_GIII
    /* Hyperbolic t has TWO special linear factors. Pair all copies
       into S=t^2-1. For an unmatched t+e, multiply the numerator by
       t-e as well, so neither special factor enters normal reduction. */
    if(k->tangent<0) s->c[0]=integer(-1);
    while(a->q.d>=(k->tangent<0?1:2)) {
#else
    while(a->q.d>=2) {
#endif
        *r=a->q;
        if(!divrem(k,r,s,u)) return 0;
        if(!empty(r)) {
#ifdef CAS_GIII
            if(k->tangent>=0 || !r->d) break;
            /* q = a+b*t mod S, and q(-e)=0 iff a=e*b. */
            E e=field_calc(k,DIV,r->c[0],r->c[1]);
            if(k->bad) return 0;
            if(!isint(e,1) && !isint(e,-1)) break;
            Poly *l=&b->q;
            l->d=1; l->c[0]=e; l->c[1]=one();
            if(!quotient(k,u,&a->q,l)) return 0;
            l->c[0]=neg(e);
            if(!product(k,&a->p,&a->p,l)) return 0;
#else
            break;
#endif
        }
        a->q=*u;
        if(!product(k,d,d,s)) return 0;
        (*order)++;
    }
    E y=z(),rest=z();
    if(a->q.d) {
        *u=a->p;
        if(!divrem(k,u,&a->q,NULL) || !field_modular(k,&b->p,u,d,&a->q) ||
           !product(k,r,&b->p,d) || !accumulate(k,&a->p,r,0,integer(-1)) ||
           !quotient(k,&a->p,&a->p,&a->q)) return 0;
        b->q=a->q;
        y=reduce(k,b,0,&rest,NULL,proved);
        if(!y || k->bad) return 0;
    }
    *proper=a->p;
    if(!divrem(k,proper,d,poly)) return 0;
    if(!zero(rest)) {
        if(!field_expand(k,rest,b) || b->q.d) return 0;
        E v=field_calc(k,DIV,one(),b->q.c[0]);
        if(!accumulate(k,poly,&b->p,0,v)) return 0;
    }
    scratch_release(mem);
    return k->bad?0:y;
}
