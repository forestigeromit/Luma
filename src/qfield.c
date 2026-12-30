#include "qfield.h"

/* Coefficients remain valid until the owner of each operation has
   committed its outputs. Do not keep all partial sums and remainders
   of an entire Euclidean chain live in the expression pool. */
static void keep(int saved,QPoly *a,QPoly *b) {
    if(mark()<=saved+8) return;
    CasRange r[2]={{a->c,a->d+1},{NULL,0}};
    if(b) r[1]=(CasRange){b->c,b->d+1};
    cas_retain_ranges(saved,r,b?2:1);
}
static E one(void) { return integer(1); }
static E z(void) { return integer(0); }
static bool exact(E v) { return op(v)==NUM; }
static void trim(QPoly *p) {
    while(p->d && isint(p->c[p->d],0)) p->d--;
}
bool qp_zero(const QPoly *p) { return !p->d && isint(p->c[0],0); }
E qp_at(const QPoly *p,int i) { return i>=0 && i<=p->d?p->c[i]:z(); }
void qp_set(QPoly *p,E c) { p->d=0; p->c[0]=c; }
bool qp_scale(QPoly *p,E c) {
    if(!exact(c)) return false;
    if(isint(c,1)) return true;
    if(isint(c,0)) { qp_set(p,c); return true; }
    for(int i=0;i<=p->d;i++) if(!exact(p->c[i]=mul(p->c[i],c))) return false;
    return true;
}
bool qp_addmul(QPoly *p,const QPoly *q,int shift,E c) {
    if(!exact(c)) return false;
    if(isint(c,0) || qp_zero(q)) return true;
    if(q->d+shift>ROOT_DEG || shift<0) return false;
    int d=q->d;
    while(p->d<d+shift) p->c[++p->d]=z();
    for(int i=d;i>=0;i--) if(!isint(q->c[i],0)) {
        E t=mul(c,q->c[i]);
        if(!exact(t) || !exact(p->c[i+shift]=add(p->c[i+shift],t))) return false;
    }
    trim(p);
    return true;
}
bool qp_mul(QPoly *v,const QPoly *a,const QPoly *b) {
    int saved=mark();
    QPoly p;
    qp_set(&p,z());
    for(int i=0;i<=a->d;i++) {
        if(!qp_addmul(&p,b,i,a->c[i])) { rewind_pool(saved);return false; }
        if(mark()>saved+p.d+35) keep(saved,&p,NULL);
    }
    keep(saved,&p,NULL);
    *v=p;
    return true;
}
bool qp_divrem(QPoly *r,const QPoly *d,QPoly *q) {
    if(qp_zero(d)) return false;
    int saved=mark();
    if(q) {
        q->d=r->d<d->d?0:r->d-d->d;
        for(int i=0;i<=q->d;i++) q->c[i]=z();
    }
    while(r->d>=d->d && !qp_zero(r)) {
        tick();
        int delta=r->d-d->d;
        E t=divide(r->c[r->d],d->c[d->d]);
        if(!exact(t) || !qp_addmul(r,d,delta,neg(t))) return false;
        if(q) q->c[delta]=t;
        if(mark()>saved+48) keep(saved,r,q);
    }
    keep(saved,r,q);
    return true;
}
bool qp_div(QPoly *v,const QPoly *p,const QPoly *d) {
    QPoly r=*p,q;
    if(!qp_divrem(&r,d,&q) || !qp_zero(&r)) return false;
    *v=q;
    return true;
}
static bool gcd_plain(QPoly *v,const QPoly *p,const QPoly *q) {
    int saved=mark();
    QPoly tmp[2]={*p,*q},*a=tmp,*b=tmp+1;
    while(!qp_zero(b)) {
        if(!b->d) { qp_set(v,one()); return true; }
        if(!qp_scale(b,divide(one(),b->c[b->d])) || !qp_divrem(a,b,NULL)) return false;
        if(mark()>saved+a->d+b->d+16) keep(saved,a,b);
        QPoly *t=a; a=b; b=t;
    }
    if(qp_zero(a) || !qp_scale(a,divide(one(),a->c[a->d]))) return false;
    *v=*a;
    return true;
}
/* When rational Euclidean remainders overflow, reconstruct a monic
   candidate at one good prime. A modular GCD degree is an upper
   bound, and two exact divisions give the matching lower bound.
   Keep the candidate separate because v may alias either input. */
extern int cas_pair_gcd_mod(const E *a,int m,const E *b,int n,E *out,bool scaled);
static bool gcd_exact(QPoly *v,const QPoly *p,const QPoly *q,int saved) {
    if(gcd_plain(v,p,q)) return true;
    rewind_pool(saved);
    QPoly r;
    if(!p->d || !q->d) return false;
    for(int i=0;i<=p->d;i++) if(!exact(p->c[i])) return false;
    for(int i=0;i<=q->d;i++) if(!exact(q->c[i])) return false;
    for(int pass=0;pass<2;pass++) {
        r.d=cas_pair_gcd_mod(p->c,p->d,q->c,q->d,r.c,pass!=0);
        if(r.d<0) return false;
        QPoly t;
        if(r.d && (!qp_div(&t,p,&r) || !qp_div(&t,q,&r))) continue;
        *v=r;
        return true;
    }
    return false;
}
bool qp_gcd(QPoly *v,const QPoly *p,const QPoly *q) {
    int saved=mark();
    if(!gcd_exact(v,p,q,saved)) { rewind_pool(saved);return false; }
    keep(saved,v,NULL);
    return true;
}
bool qp_deriv(QPoly *v,const QPoly *p) {
    int d=p->d;
    if(!d) { qp_set(v,z()); return true; }
    for(int i=1;i<=d;i++) if(!exact(v->c[i-1]=cas_scale(i,p->c[i]))) return false;
    v->d=d-1;
    return true;
}
E qp_expr(const QPoly *p,E x) {
    E y=z();
    for(int i=p->d;i>=0;i--) if(!isint(p->c[i],0))
        y=add(y,i?mul(p->c[i],cas_pow_int(x,i)):p->c[i]);
    return y;
}
/* Sign changes at -infinity minus sign changes at +infinity of the
   signed remainder chain. Positive rescaling preserves the signs. */
bool qp_variation(const QPoly *p,const QPoly *second,int *difference) {
    QPoly q[2]={*p,*second};
    QPoly *a=q,*b=q+1;
    int changes=0;
    while(!qp_zero(b)) {
        tick();
        bool opposite=(num(a->c[a->d])<0)!=(num(b->c[b->d])<0);
        if((a->d+b->d)%2) changes+=opposite?-1:1;
        E scale=divide(one(),unary(ABS,b->c[b->d]));
        if(!qp_scale(b,scale) || !qp_divrem(a,b,NULL) ||
           !qp_scale(a,integer(-1))) return false;
        QPoly *t=a; a=b; b=t;
    }
    *difference=changes;
    return true;
}
/* Write D=H^2*D0, keeping the scalar unit in the square-free part.
   rad(gcd(D,D')) contains each repeated factor exactly once. */
bool qp_desquare(QPoly *d,QPoly *root) {
    QPoly g,t,factor;
    qp_set(root,one());
    if(qp_zero(d)) return false;
    while(d->d>1 && !squarefree_mod(d->c,d->d)) {
        if(!qp_deriv(&t,d) || !qp_gcd(&g,d,&t)) return false;
        if(!g.d) break;
        if(!qp_deriv(&t,&g) || !qp_gcd(&t,&g,&t) || !qp_div(&factor,&g,&t) ||
           !factor.d || !qp_div(d,d,&factor) || !qp_div(d,d,&factor) ||
           !qp_mul(root,root,&factor)) return false;
    }
    return true;
}
static bool reduce(QFrac *v) {
    if(qp_zero(&v->q)) return false;
    if(qp_zero(&v->p)) { qp_set(&v->q,one()); return true; }
    if(v->p.d && v->q.d) {
        QPoly g;
        if(!qp_gcd(&g,&v->p,&v->q)) return false;
        if(g.d && (!qp_div(&v->p,&v->p,&g) || !qp_div(&v->q,&v->q,&g))) return false;
    }
    E c=divide(one(),v->q.c[v->q.d]);
    return qp_scale(&v->p,c) && qp_scale(&v->q,c);
}
bool qf_reduce(QFrac *v) {
    int saved=mark();
    if(!reduce(v)) return false;
    keep(saved,&v->p,&v->q);
    return true;
}
bool qf_read(E f,E x,QFrac *out) {
    int saved=mark();
    if(!rational_parts(f,x,out->p.c,&out->p.d,out->q.c,&out->q.d) &&
       !qf_sparse(f,x,out)) return false;
    if(!qf_reduce(out)) return false;
    keep(saved,&out->p,&out->q);
    return true;
}
/* A product denominator may overflow even when the reduced
   numerator is small. Use the LCM for overlapping denominators. */
static bool sum(QFrac *t,const QFrac *a,const QFrac *b,E sign) {
    QPoly w,g,s;
    if(a->q.d && b->q.d && qp_gcd(&g,&a->q,&b->q) && g.d &&
       qp_div(&s,&b->q,&g) && qp_mul(&t->q,&s,&a->q) &&
       qp_mul(&t->p,&s,&a->p) && qp_div(&s,&a->q,&g) &&
       qp_mul(&w,&s,&b->p)) return qp_addmul(&t->p,&w,0,sign);
    return qp_mul(&t->p,&a->p,&b->q) && qp_mul(&w,&b->p,&a->q) &&
        qp_addmul(&t->p,&w,0,sign) && qp_mul(&t->q,&a->q,&b->q);
}
static bool product_or_sum(QFrac *v,int k,const QFrac *a,const QFrac *b) {
    QFrac t;
    if(k==MUL || k==DIV) {
        if(!qp_mul(&t.p,&a->p,k==MUL?&b->p:&b->q) ||
           !qp_mul(&t.q,&a->q,k==MUL?&b->q:&b->p)) return false;
    } else if(!sum(&t,a,b,integer(k==ADD?1:-1))) return false;
    if(!qf_reduce(&t)) return false;
    *v=t;
    return true;
}
bool qf_op(QFrac *v,int k,const QFrac *a,const QFrac *b) {
    int saved=mark();
    if(!product_or_sum(v,k,a,b)) { rewind_pool(saved);return false; }
    keep(saved,&v->p,&v->q);
    return true;
}
bool qf_deriv(QFrac *v,const QFrac *a) {
    int saved=mark();
    QFrac t;
    QPoly w;
    if(!qp_deriv(&t.p,&a->p) || !qp_mul(&t.p,&t.p,&a->q) ||
       !qp_deriv(&w,&a->q) || !qp_mul(&w,&w,&a->p) ||
       !qp_addmul(&t.p,&w,0,integer(-1)) || !qp_mul(&t.q,&a->q,&a->q) ||
       !qf_reduce(&t)) { rewind_pool(saved);return false; }
    keep(saved,&t.p,&t.q);
    *v=t;
    return true;
}
E qf_expr(const QFrac *f,E x) {
    return divide(qp_expr(&f->p,x),qp_expr(&f->q,x));
}
