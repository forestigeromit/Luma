/* Principal real roots and absolute values in products. On any
   regular interval, f = sign(P) g with P in Q[x]. Integrate g once.
   This also preserves a conic substitution on the full original ray
   when the smaller open intervals would require different charts. */
#include "qfield.h"

extern int rational_factor(const E *,int,E *);
extern int risch_cut_compare(E,E);
extern E risch_conic_branch(E,E,E,E,bool *);

typedef struct { E x; QPoly sign,h; QFrac w; } State;

/* Remove square factors of rational subproducts of a radicand.
   Never separate a product of two possibly negative values into
   their individual square roots. Square factors in denominators give reciprocal weights. */
static E remove_squares(State *s,E a,E *weight) {
    tick();
    if(qf_read(a,s->x,&s->w)) {
        E old=*weight;
        for(int i=0;i<2;i++) {
            QPoly *p=i?&s->w.q:&s->w.p;
            if(p->d<2) continue;
            if(!qp_desquare(p,&s->h)) return 0;
            if(!s->h.d) continue;
            if(!qp_mul(&s->sign,&s->sign,&s->h)) return 0;
            *weight=binary(i?DIV:MUL,*weight,qp_expr(&s->h,s->x));
        }
        return old==*weight?a:qf_expr(&s->w,s->x);
    }
    int k=op(a);
    if(k!=MUL && k!=DIV && k!=NEG) return a;
    E u=remove_squares(s,left(a),weight);
    E w=integer(1);
    E v=k==MUL?remove_squares(s,right(a),weight):
        k==DIV?remove_squares(s,right(a),&w):0;
    if(!isint(w,1)) *weight=divide(*weight,w);
    if(!u || (!v && k!=NEG)) return 0;
    if(u==left(a) && v==right(a)) return a;
    return k==NEG?neg(u):binary(k,u,v);
}
static E signed_product(State *s,E f) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==ABS && qf_read(a,s->x,&s->w) && !qp_zero(&s->w.p)) {
        if(!qp_mul(&s->sign,&s->sign,&s->w.p) ||
           !qp_mul(&s->sign,&s->sign,&s->w.q)) return 0;
        return a;
    }
    if(k==SQRT || (k==POW && cas_exact_den(b)==2 && num(b)>0)) {
        E w=integer(1);
        E u=remove_squares(s,a,&w);
        if(!u) return 0;
        if(isint(w,1)) return f;
        E v=mul(w,unary(SQRT,u));
        return k==SQRT?v:power(v,integer(num(b)));
    }
    if(k!=MUL && k!=DIV && k!=NEG) return f;
    E u=signed_product(s,a);
    E v=k==NEG?0:signed_product(s,b);
    if(!u || (!v && k!=NEG)) return 0;
    if(u==a && v==b) return f;
    return node(k,u,v);
}

/* Reduce P modulo squares. Only accept a complete list of sign
   changes. A quadratic without real roots contributes none. */
typedef struct { E center,delta; } Cut;

/* Compare h+u and k+v for rational h,k and signed rational square
   roots u,v. The first comparison fixes the sign of z=h-k+u.
   Only when z,v have the same nonzero sign compare z^2 to v^2,
   which requires a single signed radical. No floating sort. */
static int order(Cut a,Cut b) {
    E d=sub(a.center,b.center);
    if(isint(d,0)) return risch_cut_compare(a.delta,b.delta);
    if(op(d)!=NUM) return 2;
    if(op(a.delta)==NUM) return risch_cut_compare(add(d,a.delta),b.delta);
    if(op(b.delta)==NUM) return risch_cut_compare(a.delta,sub(b.delta,d));
    int z=risch_cut_compare(a.delta,neg(d));
    if(z==2) return 2;
    int s,t;
    E u=cas_cut_square(a.delta,&s),v=cas_cut_square(b.delta,&t);
    if(!u || !v) return 2;
    if(z!=t) return z<t?-1:1;
    if(!z) return 0;
    E r=sub(sub(v,u),mul(d,d)),w=mul(mul(integer(2),d),a.delta);
    if(op(r)!=NUM) return 2;
    int cmp=risch_cut_compare(w,r);
    return cmp==2?2:z*cmp;
}
static int cuts(State *s,Cut *c) {
    QPoly *p=&s->sign,*a=&s->h;
    if(!qp_desquare(p,a)) return -1;
    QPoly all=*p;
    int n=0;
    while(p->d) {
        if(p->d<=2) { *a=*p; qp_set(p,integer(1)); }
        else {
            a->d=rational_factor(p->c,p->d,a->c);
            if(a->d<1 || !qp_div(p,p,a)) {
                /* Use a single original polynomial, not a floating
                   merge of its low- and high-degree factors. */
                E *roots=scratch_try(ROOT_DEG*sizeof *roots);
                if(!roots) return -1;
                n=cas_isolate_simple(&all,roots);
                for(int i=0;i<n;i++) c[i]=(Cut){integer(0),roots[i]};
                return n;
            }
        }
        if(a->d==1) {
            E t=divide(neg(a->c[0]),a->c[1]);
            if(op(t)!=NUM) return -1;
            c[n++]=(Cut){integer(0),t};
        } else {
            E b=a->c[1],d=a->c[2];
            E r=sub(mul(b,b),mul(integer(4),mul(d,a->c[0])));
            if(op(r)!=NUM || !num(r)) return -1;
            if(num(r)<0) continue;
            E v=mul(integer(2),d);
            E h=divide(neg(b),v),q=divide(r,mul(v,v));
            if(op(v)!=NUM || op(h)!=NUM || op(q)!=NUM) return -1;
            E t=unary(SQRT,q);
            c[n++]=(Cut){h,neg(t)};
            c[n++]=(Cut){h,t};
        }
    }
    for(int i=0;i<n;i++) {
        if(order(c[i],c[i])!=0) return -1;
        Cut t=c[i];
        int j=i;
        while(j) {
            int cmp=order(c[j-1],t);
            if(cmp==2 || !cmp) return -1;
            if(cmp<0) break;
            c[j]=c[j-1]; j--;
        }
        c[j]=t;
    }
    return n;
}
static bool continuous_form(E f) {
    tick();
    int k=op(f);
    if(k==ALG_ROOT) return true;
    if(k==ROOTSUM) {
        E q=right(f);
        if(op(right(q))!=LIST) return false;
        for(int i=0;i<2;i++)
            for(E p=i?left(q):right(q);p;p=right(p))
                if(op(left(p))!=NUM) return false;
        return continuous_form(left(f));
    }
    if(k<ADD) return k!=REAL && k!=INF;
    if(k>ABS || (k>=EQ && k<=NE) || k==TAN) return false;
    return continuous_form(left(f)) && (!right(f) || continuous_form(right(f)));
}

/* A zero outside the natural real domain needs no correction.
   Prune only an entire outer ray proved empty by the domain checker.
   An unsupported shifted radical remains a possible boundary. */
static bool empty_ray(E g,E x,Cut c,bool upper) {
    int m=mark(),mem=scratch_mark(),sign;
    E a=add(c.center,c.delta);
    if(op(a)==ALG_ROOT) {
        /* Narrow the exterior test towards the root. Only use the
           proposed rational if its side was verified exactly. */
        E root=a;
        a=cas_root_edge(root,!upper);
        double u=numeric(root,0,0);
        if(isfinite(u) && fabs(u)<46340) {
            for(int d=256;d;d/=2) {
                E r=rat((int)(u*d)+(upper?-1:1),d);
                if(cas_root_order(root,r)==(upper?1:-1)) { a=r;break; }
            }
        }
    }
    /* Enclose a shifted radical ray by a slightly larger rational
       ray. Floating point only proposes a short dyadic. Verify the
       direction exactly before the domain check, or use the center. */
    if(op(a)!=NUM && !isint(c.center,0) &&
       risch_cut_compare(c.delta,integer(0))==(upper?1:-1)) {
        a=c.center;
        double u=numeric(c.delta,0,0);
        if(isfinite(u) && fabs(u)<46341) {
            int d=32768;
            while(d>1 && fabs(u)*d>=46341) d/=2;
            E r=rat((int)(u*d),d),v=add(c.center,r);
            if(op(v)==NUM && risch_cut_compare(c.delta,r)==(upper?1:-1)) a=v;
        }
    }
    bool empty=(op(a)==NUM || cas_cut_square(a,&sign)) &&
               !cas_branch_input(g,x,upper?a:0,upper?0:a);
    cas_rewind(mem,m);
    return empty;
}

/* Never mistake a roundoff residual P(alpha) for a nonzero
   denominator or logarithm argument. A common factor with the
   defining polynomial can represent a pole at this root. */
static bool regular_at(E v,E x,const QPoly *p,QFrac *q) {
    tick();
    int k=op(v);
    if(k==ROOTSUM) return false;
    if(k<ADD || k==ALG_ROOT) return true;
    E a=left(v),b=right(v),d=0;
    if(k==DIV) d=b;
    if(k==LOG || (k==POW && cas_exact_num(b)<0)) d=a;
    if(op(d)==ABS) d=left(d);
    if(d && depends(d,x)) {
        if(!qf_read(d,x,q) || qp_zero(&q->p)) return false;
        if(q->p.d && (!qp_gcd(&q->q,p,&q->p) || q->q.d)) return false;
    }
    return regular_at(a,x,p,q) && (!b || regular_at(b,x,p,q));
}
/* On every rational subexpression substitute in Q[t]/(P).
   The defining polynomial need not be irreducible. Reduce numerator
   and denominator separately, only after the nonzero divisor check. */
static E reduce_at(E v,E x,E t,const QPoly *p,QFrac *q) {
    tick();
    if(!depends(v,x)) return v;
    if(v==x) return t;
    int k=op(v);
    int mark0=mark();
    if(k>=ADD && k<=NEG && qf_read(v,x,q) &&
       (q->p.d>=p->d || q->q.d>=p->d) &&
       qp_divrem(&q->p,p,NULL) && qp_divrem(&q->q,p,NULL) && !qp_zero(&q->q))
        return retain_expr(mark0,qf_expr(q,t));
    rewind_pool(mark0);
    E a=reduce_at(left(v),x,t,p,q),b=right(v);
    if(!b) return unary(k,a);
    b=reduce_at(b,x,t,p,q);
    if((k==DIV && isint(b,0)) ||
       (k==POW && isint(a,0) && cas_exact_num(b)<0)) return node(k,a,b);
    return binary(k,a,b);
}
static E specialize(E v,E x,E *t) {
    E root=*t;
    if(op(root)!=ALG_ROOT) return cas_guarded_subst(v,x,root);
    CasCheckpoint check_pos=cas_checkpoint();
    int pos=check_pos.pool,mem=check_pos.mem;
    QPoly p={0};
    for(E a=left(root);a;a=right(a)) p.c[p.d++]=left(a);
    p.d--;
    QFrac *q=scratch_try(sizeof *q);
    bool ok=q && regular_at(v,x,&p,q);
    rewind_pool(pos);
    E y=0;
    if(ok) {
        extern E cas_root_radical(E);
        *t=cas_root_radical(root);
        y=reduce_at(v,x,*t,&p,q);
    }
    scratch_release(mem);
    return y;
}

static E joined(E f,E x,E lo,E hi,bool definite) {
    int mem=scratch_mark();
    State *s=scratch_try(sizeof *s);
    if(!s) return 0;
    s->x=x;
    qp_set(&s->sign,integer(1));
    E g=signed_product(s,f);
    if(!g || g==f || !s->sign.d) return 0;
    bool flip=num(s->sign.c[s->sign.d])<0;
    Cut c[ROOT_DEG];
    bool higher=s->sign.d>2;
    int n=cuts(s,c);
    bool isolated=false;
    for(int i=0;i<n;i++) if(op(c[i].delta)==ALG_ROOT) isolated=true;
    if(n<0) return 0;
    scratch_release(mem);
    int begin=0;
    /* An unknown order never removes a branch. Keep the extra
       endpoint and require a valid continuous correction there. */
    while(begin<n && lo) {
        int cmp=order(c[begin],(Cut){integer(0),lo});
        if(cmp==2) break;
        if(cmp>0) break;
        begin++;
    }
    while(n>begin && hi) {
        int cmp=order(c[n-1],(Cut){integer(0),hi});
        if(cmp==2) break;
        if(cmp<0) break;
        n--; flip=!flip;
    }
    if(n==begin && !higher && !isolated) return 0; /* Leave single-sign charts to the original solver. */
    if(!lo) while(begin<n && empty_ray(g,x,c[begin],false)) begin++;
    if(!hi) while(begin<n && empty_ray(g,x,c[n-1],true)) { n--; flip=!flip; }
    int pos=mark();
    bool ignored=false;
    E v=risch_conic_branch(g,x,hi?0:lo,lo?0:hi,&ignored);
    scratch_release(mem);
    if(!v) {
        rewind_pool(pos);
        ignored=false;
        v=cas_risch_mode(g,x,&ignored,false);
        scratch_release(mem);
    }
    if(!v || !continuous_form(v)) return 0;
    v=retain_expr(pos,v);
    /* Traverse right to left. At c with sign e to its right,
       C_left - C_right = 2 e F(c). Emit these constant steps
       separately so the printed result needs just one copy of F
       and one of each endpoint, even with many changes of sign. */
    if(flip) v=neg(v);
    E sign=integer(1),step=sign,offset=integer(0);
    bool single=n-begin==1;
    while(n>begin) {
        n--;
        E t=add(c[n].center,c[n].delta);
        /* At a divergent cut the open components have independent
           constants. Never evaluate a local logarithm at its pole.
           Retain the sign switch itself, even on a disconnected ray. */
        if(cas_cut_pole(g,x,c[n].center,c[n].delta)) {
            if(definite) return fail("Pole in interval");
            step=neg(step);
            sign=piece(node(LT,x,t),step,sign);
            continue;
        }
        if(!isfinite(numeric(v,x,numeric(t,0,0)))) return 0;
        E at=specialize(v,x,&t);
        if(!at || !continuous_form(at) || !isfinite(numeric(at,0,0))) return 0;
        E cond=node(LT,x,t);
        if(!single) {
            E jump=mul(mul(integer(2),step),at);
            offset=add(offset,piece(cond,jump,integer(0)));
        }
        step=neg(step);
        sign=piece(cond,step,sign);
        if(single) {
            /* A short product reads more naturally in two rows.
               Avoid duplicating long fractions and nested radicals. */
            if((lo && hi) || (op(v)==MUL && op(left(v))<ADD && op(right(v))>=SIN &&
               op(right(v))<=ABS && op(left(right(v)))<ADD))
                return piece(cond,sub(mul(integer(2),at),v),v);
            return mul(sign,sub(v,at));
        }
    }
    return add(mul(sign,v),offset);
}


static bool candidate(E f) {
    tick();
    int k=op(f);
    if(k==NEG) return candidate(left(f));
    if(k==MUL || k==DIV) return candidate(left(f)) || candidate(right(f));
    return k==ABS || k==SQRT || (k==POW && cas_exact_den(right(f))==2);
}

/* A local primitive may have a finite jump at a zero of |P| even
   though the integrand is continuous. Try the signed form first,
   including before taking endpoint differences in definite(). */
E risch_join_product(E f,E x,E lo,E hi,bool definite) {
    /* The standalone power rule already gives a continuous,
       compact answer for sqrt(x^n), including at zero. */
    if((op(f)==ABS && left(f)==x) || (op(f)==SQRT && op(left(f))==POW &&
       left(left(f))==x) || !candidate(f)) return 0;
    CasCheckpoint check_pos=cas_checkpoint();
    int pos=check_pos.pool,mem=check_pos.mem;
    E y=joined(f,x,lo,hi,definite);
    scratch_release(mem);
    return retain_expr(pos,y);
}

/* The general int command may reuse a positive result after its
   direct and special-function rules fail. Leave the real-domain
   diagnostics and negative certificates to the strict command. */
E risch_real_primitive(E f,E x) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    if(!cas_branch_input(f,x,0,0)) return 0;
    bool ignored=false;
    E y=risch_conic_branch(f,x,0,0,&ignored);
    scratch_release(mem);
    return retain_expr(saved,y);
}

/* Collect rational weights before testing the poles of a mixed
   integrand.  Record the sign of each absolute value separately.
   For example, (x-c) g(x)/|x-c| has no rational pole at c. */
static E weights(State *s,E f,bool inv,QFrac *w,bool *denom) {
    tick();
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==MUL || k==DIV) {
        E u=weights(s,a,inv,w,denom);
        E v=weights(s,b,inv^(k==DIV),w,denom);
        if(!u || !v) return 0;
        if(isint(v,1)) return u;
        if(isint(u,1) && k==MUL) return v;
        return node(k,u,v);
    }
    if(k==NEG) {
        E u=weights(s,a,inv,w,denom);
        return u?neg(u):0;
    }
    /* A scalar has no zeros or poles in x. Keep it outside Q(x)
       so a large multiple of a removable factor still cancels. */
    if(k==NUM || k==WIDE || !qf_read(k==ABS?a:f,s->x,&s->w)) return f;
    if(qp_zero(&s->w.p)) return 0;
    if(k==ABS && (!qp_mul(&s->sign,&s->sign,&s->w.p) ||
                  !qp_mul(&s->sign,&s->sign,&s->w.q))) return 0;
    if(inv?s->w.p.d:s->w.q.d) *denom=true;
    return qf_op(w,inv?DIV:MUL,w,&s->w)?integer(1):0;
}
static E signed_cells(E f,E x) {
    if(!candidate(f)) return 0;
    State *s=scratch_try(sizeof *s);
    QFrac *w=scratch_try(sizeof *w);
    if(!s || !w) return 0;
    s->x=x;
    qp_set(&s->sign,integer(1));
    qp_set(&w->p,integer(1)); w->q=w->p;
    bool denom=false;
    E g=weights(s,f,false,w,&denom);
    if(!g || !denom || !s->sign.d) return 0;
    /* After this step no rational absolute-value factor remains in
       the product.  Split the coefficient before the pole check, so
       endpoints as well as interior poles are seen on each side. */
    E y=mul(qf_expr(w,x),g);
    if(num(s->sign.c[s->sign.d])<0) y=neg(y);
    Cut c[ROOT_DEG];
    int n=cuts(s,c);
    if(n<0) return 0;
    E v=y;
    while(n>0) {
        n--;
        E t=add(c[n].center,c[n].delta);
        if(op(t)!=NUM && w->q.d) return 0;
        y=neg(y);
        v=piece(node(LT,x,t),y,v);
    }
    return v;
}
E cas_signed_cells(E f,E x) {
    CasCheckpoint check_m=cas_checkpoint();
    int m=check_m.pool,s=check_m.mem;
    E y=signed_cells(f,x);
    scratch_release(s);
    return retain_expr(m,y);
}

