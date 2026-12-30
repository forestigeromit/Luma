/* Polynomially weighted logarithms of one Kummer generator.
   Integrate by parts first: the remaining differential is algebraic.
   A failed construction is not evidence of non-elementarity. */
#include "qfield.h"

#define O integer(1)
#define Z integer(0)
static E sq(E a) { return cas_pow_int(a,2); }
static E root(E a) { return unary(SQRT,a); }
static E twice(E a) { return cas_scale(2,a); }
static E half(E a) { return mul(rat(1,2),a); }
static E angle(E a,E d) { return unary(ATAN,divide(a,d)); }

typedef struct {
    QPoly u,p,g;
    E x,f,y,v; /* g(x)*f, f=log(U+v*y), y^m=P */
    int m;
    bool absolute;
} Field;

static bool polynomial(E f,E x,QPoly *p) {
    int n=polynomial_order(f,x);
    QFrac q;
    if(n<0 || n>ROOT_DEG || !qf_read(f,x,&q) || q.q.d ||
       !isint(q.q.c[0],1) || qp_zero(&q.p)) return false;
    *p=q.p;
    return true;
}
static bool generator(Field *s,E u,E y,int sign) {
    E v=integer(sign);
    if(op(y)==NEG) { v=neg(v); y=left(y); }
    if(op(y)==MUL && op(left(y))==NUM) { v=mul(v,left(y)); y=right(y); }
    if(op(y)==DIV && op(right(y))==NUM) { v=divide(v,right(y)); y=left(y); }
    int m=op(y)==SQRT?2:op(y)==POW && cas_exact_num(right(y))==1?den(right(y)):0;
    if(m<2 || m>ROOT_DEG || !cas_exact_num(v) ||
       !polynomial(u,s->x,&s->u) || !polynomial(left(y),s->x,&s->p) || !s->p.d) return false;
    s->v=v; s->y=y; s->m=m;
    return true;
}

static bool read_log(Field *s,E f,E x) {
    E g=O;
    s->x=x;
    for(int i=0;i<10 && (op(f)==MUL || op(f)==NEG);i++) {
        if(op(f)==NEG) { g=neg(g); f=left(f); continue; }
        E a=left(f),b=right(f);
        if(contains_kind(a,LOG)) { E t=a; a=b; b=t; }
        if(contains_kind(a,LOG)) return false;
        g=mul(g,a);
        f=b;
    }
    if(op(f)!=LOG || !polynomial(g,x,&s->g)) return false;
    s->f=f;
    E a=left(f);
    s->absolute=op(a)==ABS;
    if(s->absolute) a=left(a);
    if(op(a)!=ADD && op(a)!=SUB) return false;
    bool minus=op(a)==SUB;
    return generator(s,left(a),right(a),minus?-1:1) ||
           generator(s,minus?neg(right(a)):right(a),left(a),1);
}

/* An actual open real interval must exist. Check the leading signs at
   either end, or a rational point with strict inequalities. */
static bool domain(const Field *s) {
    int k=s->u.d,d=s->p.d,m=s->m;
    for(int i=0;i<2;i++) {
        bool p=(num(s->p.c[d])>0)^(i && d%2);
        bool u=(num(s->u.c[k])>0)^(i && k%2);
        if(!p && !(m%2)) continue;
        bool y=p==(num(s->v)>0);
        if(d!=m*k && (s->absolute || (d>m*k?y:u))) return true;
        if(y && u) return true;
    }
    E p=s->p.c[0],u=s->u.c[0];
    if(num(p)<=0) return false;
    if(num(u)>=0 && num(s->v)>0) return true;
    E r=cas_pow_int(divide(neg(u),s->v),m);
    if(op(r)!=NUM || r==p) return false;
    int64_t gap=(int64_t)num(p)*den(r)-(int64_t)num(r)*den(p);
    return s->absolute || (num(s->v)>0?num(u)<0 && gap>0:num(u)>0 && gap<0);
}

/* Find g = scale * T'(x), with exact matching including all zeros. */
static E differential(const QPoly *g,const QPoly *t) {
    QPoly d;
    if(t->d!=g->d+1 || !qp_deriv(&d,t)) return 0;
    E q=divide(g->c[g->d],d.c[d.d]);
    QPoly v=*g;
    return op(q)==NUM && qp_addmul(&v,&d,0,neg(q)) && qp_zero(&v)?q:0;
}

/* Recognize g dx=d(T Q(T^2)), rather than searching for T by
   numerical interpolation. Its monic normalization is already known. */
static bool weight(QPoly *q,const QPoly *g,const QPoly *t) {
    QPoly dt,h,square;
    if(!qp_deriv(&dt,t) || !qp_div(&h,g,&dt) || h.d%(2*t->d) ||
       h.d>16*t->d || !qp_mul(&square,t,t)) return false;
    q->d=h.d/(2*t->d);
    for(int j=0;j<=q->d;j++) {
        /* Remainder by the monic polynomial T^2 must be a constant. */
        QPoly next;
        if(!qp_divrem(&h,&square,&next) || h.d) return false;
        q->c[j]=divide(h.c[0],integer(2*j+1));
        h=next;
        if(op(q->c[j])!=NUM) return false;
    }
    return qp_zero(&h);
}

/* Polynomial part after both rationalizations. With t=T^2 use
   H=quotient(Q(-e*t-2*C),S). Subtract (2Q+H)dT and integrate
   c/2*(Q+H)dt/Y by eliminating the leading power with d(t^(n-1)Y).
   Only Q mod S survives in the two logarithmic residues. */
static E polynomial_part(QPoly *q,E t,E y,E f,E b,E c,E d,E e,E l) {
    QPoly s={.d=2,.c={d,e,O}},r={.d=1,.c={neg(twice(d)),neg(e)}},h;
    if(isint(e,0)) r.d=0;
    if(!qp_mul(&r,&r,q) || !qp_divrem(&r,&s,&h) || !qp_addmul(&h,q,0,O)) return 0;
    E x=sq(t),u=Z,v=Z;
    for(int j=q->d;j>=0;j--) {
        E a=divide(add(q->c[j],qp_at(&h,j)),integer(2*j+1));
        if(op(a)!=NUM) return 0;
        u=cas_add_mul(u,a,cas_pow_int(t,2*j+1));
    }
    E result=sub(mul(mul(t,qp_expr(q,x)),f),u);
    for(int j=h.d;j>0;j--) {
        E a=divide(h.c[j],integer(j));
        if(op(a)!=NUM) return 0;
        v=cas_add_mul(v,a,cas_pow_int(x,j-1));
        h.c[j-1]=cas_sub_mul(h.c[j-1],mul(a,b),rat(2*j-1,2));
        if(j>1) h.c[j-2]=cas_sub_mul(h.c[j-2],mul(a,d),integer(j-1));
    }
    if(!qp_divrem(q,&s,NULL)) return 0;
    return cas_add_mul(result,half(c),cas_add_mul(mul(v,y),h.c[0],l));
}

/* Y^2=T^4+B*T^2+C, U+v*y proportional to Y+c*T.
   Set t=T^2, z=t+Y, S=t^2+(B-c^2)t+C. Then
   T dlog(Y+c*T) = T dlog(S)/2 + c(C-t^2) dt/(2*S*Y).
   Both parts are rational: dt/Y=2 dz/(2z+B). Each root p^2 of
   S contributes p/2 log((T+p)(z-p^2-cp)/((T-p)(z-p^2+cp)))
   to the primitive after integration by parts. The real formulas
   below pair conjugates and remove the spurious poles at T=p. */
static E quartic(const Field *s,QPoly *q,E t,E y,E b,E c,E c2,E d) {
    E e=sub(b,c2),delta=sub(sq(e),cas_scale(4,d));
    E discr=sub(sq(b),cas_scale(4,d));
    if(op(e)!=NUM || op(delta)!=NUM || !cas_exact_num(discr)) return 0;
    E r=root(d),z=add(sq(t),y),l=add(z,half(b));
    /* z+B/2 has fixed positive sign if Y^2 has no real zero or
       B>=0. On the other arcs the absolute value is necessary. */
    l=(num(b)>=0 || num(discr)<0)?unary(LOG,l):cas_log_abs(l);
    E base=polynomial_part(q,t,y,s->f,b,c,d,e,l);
    if(!base) return 0;
    E a0=q->c[0],a1=qp_at(q,1);
    if(num(delta)<0) {
        /* p=(h+i*k)/2. Each arctangent is a continuous real
           argument up to a constant since its imaginary part is fixed. */
        E h=root(sub(twice(r),e)),k2=add(twice(r),e),k=root(k2);
        E a=add(twice(t),h),w=sub(twice(t),h),u,v;
        if(isint(b,0)) {
            /* h^2-c^2=2r cancels the two constant offsets. */
            E zz=divide(z,r);
            u=sub(mul(sub(h,c),zz),c);
            v=add(mul(add(h,c),zz),c);
        } else {
            E zz=twice(add(z,r));
            u=sub(divide(zz,add(h,c)),h);
            v=sub(divide(zz,sub(h,c)),h);
        }
        E p=unary(LOG,divide(add(sq(a),k2),add(sq(w),k2)));
        E logz=unary(LOG,divide(add(sq(u),k2),add(sq(v),k2)));
        E angles=add(sub(add(angle(a,k),angle(w,k)),angle(u,k)),angle(v,k));
        E m=cas_sub_mul(a0,a1,e),a2=mul(a1,r);
        E re=mul(mul(rat(1,4),h),sub(m,a2)),im=mul(half(k),add(m,a2));
        return add(cas_add_mul(base,re,add(p,logz)),mul(im,angles));
    }
    E disc=root(delta);
    if(isint(delta,0)) { a0=twice(a0); a1=twice(a1); }
    for(int i=0;i<(isint(delta,0)?1:2);i++) {
        E h=half(binary(i?SUB:ADD,unary(ABS,e),disc));
        E p=root(h);
        if(num(e)>0) {
            /* Negative t root, p here denotes the positive modulus. */
            E scale=mul(p,cas_sub_mul(a0,a1,h));
            base=cas_add_mul(base,scale,sub(angle(t,p),angle(add(z,h),mul(c,p))));
        } else {
            /* Choose cp positive. The second denominator can then
               never vanish, even when S(t)=0 and Y=c*T. */
            if((num(s->u.c[s->u.d])<0)!=(num(s->v)<0)) p=neg(p);
            E ratio=divide(add(t,p),add(sub(z,h),mul(c,p)));
            E scale=mul(p,cas_add_mul(a0,a1,h));
            base=cas_add_mul(base,scale,add(cas_log_abs(ratio),half(l)));
        }
    }
    return base;
}

static E biquadratic(const Field *s) {
    int k=s->u.d;
    if(s->m!=2 || k<1 || s->p.d!=4*k) return 0;
    QPoly t=s->u,h,g;
    E a=s->p.c[4*k],u=t.c[k];
    if(num(a)<=0 || !qp_scale(&t,divide(O,u))) return 0;
    if(!qp_mul(&h,&t,&t) || !qp_mul(&g,&h,&h) ||
       !qp_scale(&g,neg(a)) || !qp_addmul(&g,&s->p,0,O)) return 0;
    E b=qp_at(&g,2*k);
    if(!qp_addmul(&g,&h,0,neg(b)) || g.d || num(g.c[0])<=0) return 0;
    E q=divide(u,s->v),d=divide(g.c[0],a),c2=divide(sq(q),a);
    if(op(d)!=NUM || !cas_exact_num(c2) || op(divide(b,a))!=NUM) return 0;
    E y=divide(s->y,root(a)),c=divide(q,root(a));
    if(!weight(&g,&s->g,&t)) return 0;
    return quartic(s,&g,qp_expr(&t,s->x),y,divide(b,a),c,c2,d);
}

/* For constant U and g proportional to P', put y^m=P. Polynomial
   division of y^m by y-r supplies all coefficients without roots. */
static E direct(const Field *s) {
    if(s->u.d) return 0;
    E c=differential(&s->g,&s->p);
    if(!c) return 0;
    E r=divide(neg(s->u.c[0]),s->v),p=O,sum=Z;
    for(int i=s->m;i;i--) {
        E v=i==s->m?left(s->y):cas_pow_int(s->y,i);
        sum=cas_add_mul(sum,divide(p,integer(i)),v);
        p=mul(p,r);
        if(op(p)!=NUM) return 0;
    }
    return mul(c,sub(mul(sub(left(s->y),p),s->f),sum));
}

/* Let W'=g, V=U/v and S=P-(-V)^m. On projecting W dlog(V+y)
   onto a nontrivial character of the cyclic cover y^m=P one gets,
   up to a nonzero constant,
       W (m P V' - V P') V^(j-1) dx / (S y^j),   1<=j<m.
   Squarefree P ensures irreducibility and regularity at its roots.
   Coprime V,P and squarefree S leave only simple finite poles. In
   Liouville's decomposition the exact part must therefore be regular
   at finite points, i.e. A(x)y^(m-j) with A polynomial. At infinity
   logarithmic derivatives cannot supply a pole of order >1. If the
   required pole weight of the primitive is positive but strictly
   smaller than d*(m-j)/m, no such polynomial exists. */
static bool obstruction(const Field *s) {
    int m=s->m,d=s->p.d,k=s->u.d,r=s->g.d+1;
    if(d==m*k || m*k>ROOT_DEG) return false;
    int h=d>m*k?d:m*k;
    bool gap=false;
    for(int j=1;j<m;j++) {
        int order=m*(r+d+j*k-h)-d*j;
        if(order>0 && order<d*(m-j)) gap=true;
    }
    if(!gap || !squarefree_mod(s->p.c,d)) return false;
    QPoly w,t,v=s->u;
    if(!qp_gcd(&w,&s->p,&v) || w.d || !qp_scale(&v,divide(integer(-1),s->v))) return false;
    qp_set(&t,O);
    for(int j=0;j<m;j++) if(!qp_mul(&t,&t,&v)) return false;
    return qp_addmul(&t,&s->p,0,integer(-1)) && t.d==h && squarefree_mod(t.c,t.d);
}

__attribute__((noinline)) E risch_alglog71(E f,E x,bool *proved) {
    if((op(f)!=LOG && op(f)!=MUL && op(f)!=NEG) || !contains_kind(f,LOG) ||
       op(x)!=VAR || scratch_available()<4800) return 0;
    Field s;
    if(!read_log(&s,f,x) || !domain(&s)) return 0;
    E y=direct(&s);
    if(!y) y=biquadratic(&s);
    if(y) return contains_kind(y,REAL)?0:y;
    if(obstruction(&s)) *proved=true;
    return 0;
}
