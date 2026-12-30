/* Certify finite improper integrals with a sum of radicals in the
   denominator. On a<b let x=(a+b t)/(1+t), t>0. A rational function
   whose numerator and denominator each have coefficients of one sign
   has no interior zero or pole. Its orders at a,b are differences of
   the lowest and highest exponents respectively. Propagate *exact*
   orders through real powers and products. Only add orders by minimum
   when terms have the same sign, never across possible cancellation. */
#include "qfield.h"

typedef struct { E l,h; int sign; } Orders;
typedef struct { E x,t,X; int budget; } Chart;

static int sign_order(const QPoly *p,int *order) {
    if(qp_zero(p)) return 0;
    int i=0;
    while(!num(p->c[i])) i++;
    *order=i;
    int s=num(p->c[i])<0?-1:1;
    for(;i<=p->d;i++) if(num(p->c[i]) && (num(p->c[i])<0)!=(s<0)) return 0;
    return s;
}

static bool rational(const Chart *c,E f,Orders *v) {
    QFrac q;
    if(!qf_read(f,c->x,&q) || !qf_read(qf_expr(&q,c->X),c->t,&q)) return false;
    int i,j;
    int p=sign_order(&q.p,&i),d=sign_order(&q.q,&j);
    if(!p || !d) return false;
    *v=(Orders){integer(i-j),integer(q.q.d-q.p.d),p*d};
    return true;
}

static E smaller(E a,E b) {
    return (int64_t)num(a)*den(b)<(int64_t)num(b)*den(a)?a:b;
}
static bool combine(Orders *v,int k,const Orders *w) {
    v->sign*=w->sign;
    return op(v->l=binary(k,v->l,w->l))==NUM && op(v->h=binary(k,v->h,w->h))==NUM;
}
static int index_of(E a) {
    return op(a)==SQRT?2:op(a)==POW?cas_exact_den(right(a)):1;
}
static E raised(E a,int m) {
    if(op(a)==SQRT) return cas_pow_int(left(a),m/2);
    if(op(a)!=POW) return cas_pow_int(a,m);
    E e=cas_scale(m,right(a));
    return op(e)==NUM && den(e)==1?power(left(a),e):0;
}

static bool orders(Chart *c,E f,Orders *v,int depth) {
    if(c->budget--<=0 || depth>16) return false;
    tick();
    if(f==c->x) return rational(c,f,v);
    int k=op(f);
    if(k==NUM && num(f)) {
        *v=(Orders){integer(0),integer(0),num(f)>0?1:-1};
        return true;
    }
    if((k<ADD || k>NEG) && k!=SQRT) return false;
    E a=left(f),b=right(f);
    if((k==ADD || k==SUB) && rational(c,f,v)) return true;
    if(!orders(c,a,v,depth+1)) return false;
    if(k==NEG) { v->sign=-v->sign; return true; }
    if(k==SQRT || k==POW) {
        E e=k==SQRT?rat(1,2):b;
        if(op(e)!=NUM || (v->sign<0 && !(den(e)%2))) return false;
        if(!(num(e)%2)) v->sign=1;
        return combine(v,MUL,&(Orders){e,e,1});
    }
    Orders w;
    if(!orders(c,b,&w,depth+1)) return false;
    if(k==MUL || k==DIV) return combine(v,k==MUL?ADD:SUB,&w);
    v->l=smaller(v->l,w.l);
    v->h=smaller(v->h,w.h);
    if(v->sign==(k==ADD?w.sign:-w.sign)) return true;
    /* Opposite signs. In u^m-(-v)^m=(u+v) S all m monomials of
       S have the same sign. Its two orders are (m-1) times the minima
       computed above, even when u+v vanishes to higher order. */
    int i=index_of(a),j=index_of(b),m=i;
    if(i<1 || j<1) return false;
    while(m<=ROOT_DEG && m%j) m+=i;
    if(m<2 || m>ROOT_DEG) return false;
    E p=raised(a,m),q=raised(b,m),e=integer(m-1);
    if(!p || !q || !combine(v,MUL,&(Orders){e,e,1})) return false;
    if(m%2) v->sign=1;
    E diff=binary(k==ADD && m%2?ADD:SUB,p,q);
    if(!orders(c,diff,&w,depth+1) || !combine(&w,SUB,v)) return false;
    *v=w;
    return true;
}

static bool certified(E f,E x,E lo,E hi) {
    E t=var('#'),one=integer(1);
    Chart c={x,t,divide(cas_add_mul(lo,hi,t),add(one,t)),64};
    Orders p,q;
    if(!orders(&c,right(f),&q,0) || (num(q.l)<=0 && num(q.h)<=0) ||
       !orders(&c,left(f),&p,0) || !combine(&p,SUB,&q)) return false;
    if(num(p.l)<=-den(p.l) || num(p.h)<=-den(p.h)) fail("Pole in interval");
    return true;
}

bool cas_edge733(E f,E x,E lo,E hi) {
    if(op(f)!=DIV || op(lo)!=NUM || op(hi)!=NUM) return false;
    E d=right(f);
    if(op(d)==POW) d=left(d);
    if(op(d)!=ADD && op(d)!=SUB) return false;
    if(!contains_kind(d,SQRT) && !contains_kind(d,POW)) return false;
    CasCheckpoint cp=cas_checkpoint();
    bool ok=certified(f,x,lo,hi);
    cas_rewind(cp.mem,cp.pool);
    return ok;
}

/* When p*r approaches 1, expose the affine singular factor explicitly.
   Only for certified intervals and only on the numerical fallback:
       (A^p + B^p)^r = A^(pr) (1 + (B/A)^p)^r,   A>0.
   Reduce B/A before sampling, so at a shared endpoint the remaining
   weight can be evaluated without a division by zero. */
E cas_edge_weight733(E f,E x,E lo,E hi) {
    E d=right(f),base=left(d),r=right(d);
    if(op(d)!=POW || (op(base)!=ADD && op(base)!=SUB)) return f;
    E a=left(base),b=right(base);
    int k=op(a);
    if(op(b)!=k || (k!=SQRT && (k!=POW || right(a)!=right(b)))) return f;
    E p=k==SQRT?rat(1,2):right(a),e=mul(p,r);
    if(op(e)!=NUM || num(e)>=den(e) || (int64_t)8*num(e)<=(int64_t)7*den(e)) return f;
    for(int i=0;i<2;i++) {
        E u=left(i?b:a),v=left(i?a:b);
        if(polynomial_order(u,x)!=1) continue;
        E l=subst(u,x,lo),h=subst(u,x,hi);
        if(!(isint(l,0) && cas_exact_num(h)>0) && !(isint(h,0) && cas_exact_num(l)>0)) continue;
        QFrac q;
        if(!qf_read(node(DIV,v,u),x,&q)) continue;
        E g=power(qf_expr(&q,x),p),one=integer(1);
        E z=i?binary(op(base),g,one):binary(op(base),one,g);
        return node(DIV,node(DIV,left(f),node(POW,u,e)),node(POW,z,r));
    }
    return f;
}
