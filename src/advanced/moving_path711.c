/* Real primitives of rational differentials between finite moving
   ends. Isolate the roots of the REDUCED denominator: removable
   holes do not divide the path, every remaining pole does. */
#include "qfield.h"
extern E risch_rational_extra(E,E);
extern int risch_cut_compare(E,E);
extern E cas_root_radical(E);
extern bool cas_poly_pull711(const QFrac *,int,QPoly *,QFrac *);

#define Z integer(0)
static E diverges(void) { return node(DIVERGES,0,0); }

/* Polynomial pullback P dx/Q = V(U) dU/R(U). The derivative factor
   must divide P exactly. A sign change of U' needs no split, since
   the original polynomial denominator is checked before this step. */
static E primitive(const QFrac *f,E x) {
    int n=f->q.d;
    for(int m=n/2;m>=2;m--) if(n%m==0 && (f->p.d+1)%m==0) {
        CasCheckpoint cp=cas_checkpoint();
        QFrac g;
        QPoly u;
        if(cas_poly_pull711(f,m,&u,&g)) {
            E inner=qp_expr(&u,x);
            E out=rational_int(qf_expr(&g,x),x);
            if(out) {
                E v=subst(out,x,inner);
                if(!contains_kind(v,REAL)) return v;
            }
        }
        cas_rewind(cp.mem,cp.pool);
    }
    E form=qf_expr(f,x);
    E v=n<=8 && f->p.d<=8?rational_int(form,x):0;
    if(!v) v=risch_rational_extra(form,x);
    return v && !contains_kind(v,REAL)?v:0;
}

/* The isolator returns ordered roots. With one fixed endpoint only
   the immediate neighbours can bound its component. */
static int poles(const QPoly *p,E *r) {
    if(!p->d) return 0;
    QPoly d,s;
    if(!qp_deriv(&d,p)) return -1;
    int count;
    if(!(p->d&1) && qp_variation(p,&d,&count) && !count) return 0;
    if(!qp_gcd(&d,p,&d) || !qp_div(&s,p,&d)) return -1;
    return cas_isolate_simple(&s,r);
}

static E path(const QFrac *f,E x,E l,E h) {
    E r[ROOT_DEG];
    int nr=poles(&f->q,r);
    if(nr<0) return 0;
    E fixed=contains_kind(l,VAR)?(contains_kind(h,VAR)?0:h):l;
    E moving=fixed==l?h:l,lower=0,upper=0;
    /* A radical endpoint can annihilate Q exactly even when the
       isolating interval cannot be ordered against that radical. */
    if(nr && fixed && op(fixed)!=NUM && isint(subst(qp_expr(&f->q,x),x,fixed),0))
        return piece(node(EQ,moving,fixed),Z,diverges());
    if(nr && fixed) for(int j=0;j<nr;j++) {
        int sign=risch_cut_compare(r[j],fixed);
        if(sign==2) return 0;
        if(!sign) return piece(node(EQ,moving,fixed),Z,diverges());
        if(sign>0) { upper=cas_root_radical(r[j]); break; }
        lower=cas_root_radical(r[j]);
    }
    E v=primitive(f,x);
    if(!v) return 0;
    E y=sub(subst(v,x,h),subst(v,x,l));
    if(!nr) return y;
    E bad=diverges();
    if(fixed) {
        if(upper) y=piece(node(LT,moving,upper),y,bad);
        if(lower) y=piece(node(GT,moving,lower),y,bad);
        return y;
    }
    /* Both ends move. They must be strictly on the same side of every
       distinct real pole. Test equal ends separately for zero width. */
    bad=piece(node(EQ,l,h),Z,bad);
    for(int j=nr-1;j>=0;j--) {
        E pole=cas_root_radical(r[j]);
        E side=mul(sub(l,pole),sub(h,pole));
        y=piece(node(GT,side,Z),y,bad);
    }
    return y;
}
E cas_moving_path711(E f,E x,E l,E h) {
    if(cas_sum_parameters(f,x) || contains_kind(l,INF) || contains_kind(h,INF)
       || contains_kind(f,REAL) || contains_kind(f,IMAG) || contains_kind(f,PIECE)
       || scratch_available()<3200) return 0;
    CasCheckpoint cp=cas_checkpoint();
    QFrac v;
    E y=qf_read(f,x,&v)?path(&v,x,l,h):0;
    scratch_release(cp.mem);
    if(y) return retain_expr(cp.pool,y);
    rewind_pool(cp.pool);
    return 0;
}
