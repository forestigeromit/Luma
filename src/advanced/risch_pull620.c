/* Exact pullbacks through elementary exponentials. No independence
   assumption is needed: accept only identities, never obstructions.
   A failed match (including exhausted sparse arithmetic) is inconclusive. */
#include "qfield.h"


static E one(void) { return integer(1); }
static E sq(E u) { return cas_pow_int(u,2); }
static bool power_base(E h) {
    return op(h)==POW && cas_exact_num(left(h))>0 && !isint(left(h),1);
}

/* Give each formal atom a distinct variable, including any existing
   variables. Neither variables in the input nor user assignments can
   collide with these temporary handles. Preserve denominators verbatim.
   On the tangent chart only replace squared sine and cosine. */
typedef struct { E id[QF_DIM],phase; int n; } Chart;
static E chart(Chart *p,E f) {
    tick();
    int k=op(f);
    if(k==NUM) return f;
    E a=left(f),b=right(f);
    if(p->phase && k==POW && isint(b,2) && (op(a)==SIN || op(a)==COS)
       && left(a)==p->phase) {
        E t=chart(p,node(TAN,p->phase,0));
        if(!t) return 0;
        E r=sq(t);
        return node(DIV,op(a)==COS?one():r,add(one(),r));
    }
    if(k>=ADD && k<=NEG && (k!=POW || cas_exact_den(b)==1)) {
        E l=chart(p,a);
        if(!l) return 0;
        if(k==NEG || k==POW) return node(k,l,b);
        E r=chart(p,b);
        return r?node(k,l,r):0;
    }
    if(k==REAL) return 0;
    int i=0;
    while(i<p->n && p->id[i]!=f) i++;
    if(i==QF_DIM) return 0;
    if(i==p->n) p->id[p->n++]=f;
    return var('z'-i);
}
static E ratio(E f,E g,E phase) {
    int saved=mark();
    Chart p={.phase=phase};
    E a=chart(&p,f),b=a?chart(&p,g):0;
    E c=b?qf_proportion(a,b,var('z')):0;
    return retain_expr(saved,c);
}

/* Find multiplicative exponential modes and logistic denominators.
   For H = B^u and L = log(B), pull back H du, H v^j dv when
   u = log v, and du/(a+bH).  No root or sign choice for v is needed
   since its logarithm already occurs in the supplied integrand. */
static E pull(E f,E h,E x,E sum,E a) {
    if((op(h)!=EXP && !power_base(h)) || !depends(h,x)) return 0;
    E u=op(h)==EXP?left(h):right(h);
    E L=op(h)==EXP?one():unary(LOG,left(h));
    E d=diff(u,x);
    if(isint(d,0) || contains_kind(d,REAL)) return 0;
    if(sum) {
        if(!depends(d,x) && op(sum)==ADD && cas_strict_sign(a)>0) return 0;
        E c=ratio(f,node(DIV,d,sum),0);
        if(!c) return 0;
        E y=cas_log_abs(divide(h,sum));
        return divide(mul(c,y),mul(a,L));
    }
    E c=ratio(f,node(MUL,h,d),0);
    if(c) return divide(mul(c,h),L);
    c=ratio(f,node(DIV,d,h),0);
    if(c) return divide(neg(c),mul(h,L));
    if(op(u)!=LOG) return 0;
    E v=left(u),w=diff(v,x);
    if(contains_kind(w,REAL)) return 0;
    /* L is 1 or log of a positive rational, never a negative integer. */
    for(int j=0;j<=4;j++) {
        E t=cas_pow_int(v,j);
        c=ratio(f,node(MUL,h,node(MUL,t,w)),0);
        if(c) return divide(mul(c,mul(h,mul(v,t))),add(integer(j+1),L));
    }
    return 0;
}
static E modes(E f,E v,E x,bool inv) {
    int k=op(v);
    if(k==NEG) return modes(f,left(v),x,inv);
    if(k==MUL || k==DIV) {
        E y=modes(f,left(v),x,inv);
        return y?y:modes(f,right(v),x,inv!=(k==DIV));
    }
    if(inv && (k==ADD || k==SUB)) {
        E a=left(v),h=right(v);
        if(depends(a,x)) {
            E t=h;
            h=a;
            a=k==ADD?t:neg(t);
        }
        if(op(h)==MUL && !depends(left(h),x)) h=right(h);
        if(!depends(a,x) && cas_strict_sign(a)) return pull(f,h,x,v,a);
        return 0;
    }
    return pull(f,v,x,0,0);
}

/* Select the first available mode. A match must cover the entire
   expression even when it contains several modes or angular variables. */
static E find(E f,E x,bool angle) {
    int k=op(f);
    if(k<ADD) return 0;
    if(angle?(k>=SIN && k<=TAN):k==EXP || power_base(f)) {
        if(depends(f,x)) return angle?left(f):f;
    }
    E a=find(left(f),x,angle);
    return a || !right(f)?a:find(right(f),x,angle);
}

/* Recover a prefactor of tan(v) from its sec^2 term. It is merely
   a candidate until the entire derivative agrees in the formal chart. */
static E tangent(E f,E z,E v,E x) {
    int k=op(z);
    if(k==ADD || k==SUB) {
        E y=tangent(f,left(z),v,x);
        return y?y:tangent(f,right(z),v,x);
    }
    if(k!=DIV || right(z)!=sq(unary(COS,v))) return 0;
    E y=mul(left(z),unary(TAN,v));
    E c=ratio(f,diff(y,x),v);
    return c?mul(c,y):0;
}
static E harmonic(E f,E h,E u,E x,E d,E L,int *budget) {
    if(--*budget<0) return 0;
    int k=op(f);
    if(k==ADD || k==SUB) {
        E a=harmonic(left(f),h,u,x,d,L,budget);
        E b=a?harmonic(right(f),h,u,x,d,L,budget):0;
        return b?binary(k,a,b):0;
    }
    E s=unary(SIN,u),c=unary(COS,u);
    E a=ratio(f,h,u);
    if(a) return divide(mul(a,h),L);
    for(int j=0;j<2;j++) {
        E v=j?s:c;
        a=ratio(f,mul(h,sq(v)),u);
        if(!a) continue;
        /* (D+L)(L v^2 - (v^2)' + 2 d^2/L) = (L^2+4d^2) v^2 */
        E t=cas_scale(j?-2:2,mul(d,mul(s,c)));
        E w=add(add(mul(L,sq(v)),t),divide(cas_scale(2,sq(d)),L));
        return divide(mul(a,mul(h,w)),add(sq(L),cas_scale(4,sq(d))));
    }
    return 0;
}
static E angular(E f,E x) {
    E h=find(f,x,false);
    if(!h) return 0;
    E v=find(f,x,true);
    if(!v) return 0;
    E y=tangent(f,f,v,x);
    if(y) return y;
    E u=op(h)==EXP?left(h):right(h);
    E L=op(h)==EXP?one():unary(LOG,left(h));
    E d=diff(v,x),r=mul(L,diff(u,x));
    if(contains_kind(r,REAL) || contains_kind(d,REAL)) return 0;
    E a=sq(unary(COS,v));
    if(contains_kind(u,TAN)) {
        /* D(H cos^2 v) = H cos^2 v (H'/H - 2 v' tan v). */
        E g=mul(h,a),w=sub(r,cas_scale(2,mul(d,unary(TAN,v))));
        E c=ratio(f,mul(g,w),v);
        if(c) return mul(c,g);
    }
    if(depends(d,x) || depends(r,x) || !cas_strict_sign(r)) return 0;
    E c=ratio(f,h,v);
    if(c) return divide(mul(c,h),r);
    int budget=7;
    return harmonic(f,h,v,x,d,r,&budget);
}

/* Multiplicative log identities on the original real domain. Products
   are positive there, and the logarithm is injective. A common formal
   atom may itself be a logarithm or a composite expression. */
static E constant_part(E p,E x) {
    if(!depends(p,x)) return p;
    int k=op(p);
    if(k!=MUL && k!=DIV) return one();
    E a=constant_part(left(p),x),b=constant_part(right(p),x);
    if(k==DIV && op(b)==DIV && isint(left(b),1)) return node(MUL,a,right(b));
    if(isint(b,1)) return a;
    if(k==MUL && isint(a,1)) return b;
    return node(k,a,b);
}
static E log_const(E p,E x) {
    if(!p || !depends(p,x)) return 0;
    E c=ratio(p,one(),0);
    if(c) return num(c)>0 && !isint(c,1)?unary(LOG,c):0;
    E a=constant_part(p,x);
    if(!isint(ratio(p,a,0),1)) return 0;
    c=risch_const68(a);
    if(!c || cas_strict_sign(c)<=0) return 0;
    E d=sub(c,one());
    if(!cas_strict_sign(d) && !cas_strict_sign(risch_const68(d))) return 0;
    return unary(LOG,c);
}
static E logarithms(E f,E x) {
    if(op(f)==DIV && !depends(left(f),x)) {
        E c=log_const(risch_log_product(right(f),1),x);
        if(c) return divide(mul(left(f),x),c);
    }
    if(op(f)!=SUB) return 0;
    E a=left(f),b=right(f);
    if(op(a)!=DIV || op(b)!=DIV || left(a)!=left(b)) return 0;
    E p=risch_log_product(right(a),1),q=risch_log_product(right(b),1);
    if(!p || !q || !isint(ratio(p,q,0),1) || isint(ratio(p,one(),0),1)) return 0;
    return integer(0);
}

/* The explicit denominator requires r=sqrt(U) nonzero. For every
   differentiable v, D atan(v/r)=(2 U v'-v U')/(2r(U+v^2)).
   Try the variable and any squared expression already in the sum. */
static E root_factor(E f) {
    if(op(f)==SQRT) return f;
    if(op(f)!=MUL) return 0;
    E a=root_factor(left(f));
    return a?a:root_factor(right(f));
}
static E radical(E f,E x) {
    if(op(f)!=DIV) return 0;
    E r=root_factor(right(f));
    if(!r) return 0;
    E U=left(r);
    if(!depends(U,x)) return 0;
    E v=x;
    E w=right(f);
    if(op(w)==MUL) w=root_factor(left(w))?right(w):left(w);
    if(op(w)==ADD) {
        E g=op(left(w))==POW?left(w):right(w);
        if(op(g)==POW && isint(right(g),2)) v=left(g);
    }
    E a=sub(cas_scale(2,mul(U,diff(v,x))),mul(v,diff(U,x)));
    E b=cas_scale(2,mul(r,add(U,sq(v))));
    if(contains_kind(a,REAL) || contains_kind(b,REAL)) return 0;
    E c=ratio(f,node(DIV,a,b),0);
    return c?mul(c,unary(ATAN,divide(v,r))):0;
}

/* Split off even arctangent phases. Their sine and cosine are
   rational in the argument, so no square roots or quadrant choices
   are required. Residual constant powers are retained as atoms. */
typedef struct { E s,c,w,logs; int count; } Rotation;
static bool split(Rotation *r,E f,int sign,E x) {
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==ADD || k==SUB)
        return split(r,a,sign,x) && split(r,b,k==ADD?sign:-sign,x);
    if(k==NEG) return split(r,a,-sign,x);
    if(k==LOG) {
        r->logs=node(sign>0?MUL:DIV,r->logs,a);
        return true;
    }
    if(k==MUL && op(a)==ATAN) { E t=a; a=b; b=t; }
    if(k==MUL && (isint(a,2) || isint(a,-2)) && op(b)==ATAN) {
        if(++r->count>3) return false;
        E u=left(b),p=sq(u),d=add(one(),p);
        E s=divide(cas_scale(sign*num(a),u),d),c=divide(sub(one(),p),d);
        E t=cas_add_mul(mul(r->s,c),r->c,s);
        r->c=cas_sub_mul(mul(r->c,c),r->s,s);
        r->s=t;
        return true;
    }
    r->w=binary(sign>0?ADD:SUB,r->w,f);
    return true;
}

/* After clearing the rational part of an angle, the remaining
   affine oscillation supports every polynomial weight in range.
   At each integration by parts the polynomial degree decreases. */
static E moment(E g,E u,int kind,E x) {
    QFrac p;
    if(!qf_read(g,x,&p) || p.p.d>8 || p.q.d>6) return 0;
    if(qp_zero(&p.p)) return integer(0);
    if(!depends(u,x)) {
        E v=rational_int(qf_expr(&p,x),x);
        return v?mul(v,unary(kind,u)):0;
    }
    if(p.q.d || polynomial_order(u,x)!=1) return 0;
    E d=diff(u,x);
    if(!cas_strict_sign(d)) return 0;
    E y=integer(0),c=one();
    for(int j=p.p.d;j>=0;j--) {
        tick();
        E t=mul(qf_expr(&p,x),unary(kind==SIN?COS:SIN,u));
        c=divide(kind==SIN?neg(c):c,d);
        E reduced=risch_const68(c);
        if(reduced) c=reduced;
        y=cas_add_mul(y,c,t);
        c=neg(c);
        kind=kind==SIN?COS:SIN;
        if(j && !qf_deriv(&p,&p)) return 0;
    }
    return y;
}
static E rotation(E f,E x) {
    E p=one();
    if(op(f)==MUL) {
        p=left(f); f=right(f);
        if(op(p)==SIN || op(p)==COS || (op(p)==POW &&
           (op(left(p))==SIN || op(left(p))==COS))) { E t=p; p=f; f=t; }
    }
    if(op(f)==POW && isint(right(f),2)) {
        E a=left(f);
        if(op(a)!=SIN && op(a)!=COS) return 0;
        E v=moment(p,cas_scale(2,left(a)),COS,x);
        if(!v) return 0;
        E w=rational_int(p,x);
        return w?divide(binary(op(a)==SIN?SUB:ADD,w,v),integer(2)):0;
    }
    int k=op(f);
    if((k!=SIN && k!=COS) || !contains_kind(f,ATAN)) return 0;
    Rotation r={.s=integer(0),.c=one(),.w=integer(0),.logs=one()};
    if(!split(&r,left(f),1,x) || !r.count) return 0;
    if(!isint(r.logs,1)) {
        E v=ratio(r.logs,one(),0);
        if(!v || num(v)<=0) return 0;
        r.w=add(r.w,unary(LOG,v));
    }
    E a=moment(mul(p,r.c),r.w,k,x);
    if(!a) return 0;
    E b=moment(mul(p,r.s),r.w,k==SIN?COS:SIN,x);
    return b?binary(k==SIN?ADD:SUB,a,b):0;
}

/* Only differentiate real smooth generators. A square root with a
   variable argument is accepted only by the explicit denominator
   chart. Variable powers with unknown bases are not log-linearized. */
static bool smooth(E f,E x,E allowed,int depth,int *room) {
    if(--*room<0 || depth<=0) return false;
    int k=op(f);
    if(k<ADD) return k==VAR || k==NUM || k==PI || k==EULER;
    if((k>NEG && k<SIN) || k>SQRT || k==ASIN || k==ACOS) return false;
    E a=left(f),b=right(f);
    if(k==POW && cas_exact_den(b)!=1 && cas_exact_num(a)<=0) return false;
    if(k==SQRT && f!=allowed && depends(a,x)) return false;
    return smooth(a,x,allowed,depth-1,room) && (!b || smooth(b,x,allowed,depth-1,room));
}
E risch_pull620(E f,E x,bool *proved,bool *empty) {
    (void)proved;
    (void)empty;
    int budget=70;
    if(scratch_available()<9000) return 0;
    E r=op(f)==DIV?root_factor(right(f)):0;
    if(!smooth(f,x,r,14,&budget)) return 0;
    E y=0;
    if(contains_kind(f,LOG)) y=logarithms(f,x);
    if(!y && r) y=radical(f,x);
    if(!y && (contains_kind(f,POW) || contains_kind(f,EXP))) {
        y=modes(f,f,x,false);
        if(!y && (contains_kind(f,SIN) || contains_kind(f,COS) || contains_kind(f,TAN)))
            y=angular(f,x);
    }
    if(!y && (contains_kind(f,SIN) || contains_kind(f,COS))) y=rotation(f,x);
    return y && !contains_kind(y,REAL)?y:0;
}
