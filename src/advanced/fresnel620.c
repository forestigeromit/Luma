/* Fresnel moments for a real quadratic phase. The constant term left
   after polynomial reduction is integrated in the normalized variable
   u=(x-h)/s, s=sqrt(pi/(2*abs(a))). Keep sign and zero cases separate
   so specialization does not evaluate an inactive division by zero. */
#include "integrate.h"

static E zero(void) { return integer(0); }
static E one(void) { return integer(1); }
static E twice(E v) { return cas_scale(2,v); }
static bool ray(E x) { return op(x)==INF || (op(x)==NEG && op(left(x))==INF); }
static bool trig(E f) { return op(f)==SIN || op(f)==COS; }
static bool broad(E f) { return contains_kind(f,VAR); }

typedef struct {
    E x,lo,hi,q,a,b,c,weight;
    int k,n;
    bool infinite;
} Phase;

static E ends(E v,const Phase *p) {
    if(!p->lo) return v;
    return sub(subst(v,p->x,p->hi),subst(v,p->x,p->lo));
}
static E axis(E t,E h,E s,int k) {
    if(ray(t)) return rat(op(t)==INF?1:-1,2);
    return unary(k,divide(sub(t,h),s));
}
static E span(const Phase *p,E h,E s,int k) {
    if(!p->lo) return axis(p->x,h,s,k);
    return sub(axis(p->hi,h,s,k),axis(p->lo,h,s,k));
}
static E moment(const Phase *p,E a,E h,E v,int sign,E sine,E cosine) {
    E s=unary(SQRT,divide(cas_pi(),twice(a)));
    E c=unary(COS,v),d=unary(SIN,v);
    E u=add(mul(sine,d),mul(cosine,c));
    E w=sub(mul(sine,c),mul(cosine,d));
    E y=isint(u,0)?zero():mul(u,span(p,h,s,FRESNEL_C));
    if(!isint(w,0)) y=binary(sign<0?SUB:ADD,y,mul(w,span(p,h,s,FRESNEL_S)));
    return mul(s,y);
}

/* a=0. An affine sine or cosine is periodic on a ray. A constant
   integrand can still vanish identically. */
static E affine(const Phase *p,E *coef,int n) {
    E x=p->x,b=p->b,k=p->k,flat=zero(),t=unary(k,p->c);
    if(p->infinite) {
        E bad=node(DIVERGES,0,0);
        if(isint(t,0)) flat=zero();
        else if(!broad(t)) flat=bad;
        else flat=piece(node(EQ,t,zero()),zero(),bad);
        return isint(b,0)?flat:piece(node(EQ,b,zero()),flat,bad);
    }
    for(int i=0;i<=n;i++) if(!isint(coef[i],0))
        flat=cas_add_mul(flat,divide(coef[i],integer(i+1)),cas_pow_int(x,i+1));
    flat=ends(mul(flat,t),p);
    if(isint(b,0)) return flat;
    E v=cas_add_mul(p->c,b,x),y=zero(),g=p->weight;
    for(int j=0;j<=n;j++) {
        E factor=divide(g,b);
        if(k==SIN) factor=neg(factor);
        k=k==SIN?COS:SIN;
        y=cas_add_mul(y,factor,unary(k,v));
        if(j<n) g=neg(diff(factor,x));
    }
    return piece(node(EQ,b,zero()),flat,ends(y,p));
}

/* Remove the leading powers of P*sin(q)+Q*cos(q) in pairs. At
   degree m, subtract D[x^(m-1)*(Q_m*sin(q)-P_m*cos(q))/(2*a)].
   Only the two constant remainders need Fresnel functions. */
static E reduce(const Phase *p) {
    int n=p->n,sign=cas_strict_sign(p->a);
    E a=p->a,b=p->b,d=twice(a),x=p->x;
    if(!sign && !broad(a)) {
        double r=numeric(a,0,0);
        if(!isfinite(r) || !r) return 0;
        sign=r>0?1:-1;
    }
    E *coef=cas_dense_poly(p->weight,x,&n);
    E *u=scratch((n+1)*sizeof(E)),*w=scratch((n+1)*sizeof(E));
    for(int i=0;i<=n;i++) {
        u[i]=p->k==SIN?coef[i]:zero();
        w[i]=p->k==COS?coef[i]:zero();
    }
    E y=zero();
    for(int m=n;m>0;m--) {
        tick();
        E s=divide(u[m],d),c=divide(w[m],d);
        if(!isint(s,0) || !isint(c,0)) {
            E t=sub(mul(c,unary(SIN,p->q)),mul(s,unary(COS,p->q)));
            y=cas_add_mul(y,cas_pow_int(x,m-1),t);
        }
        u[m-1]=cas_sub_mul(u[m-1],s,b);
        w[m-1]=cas_sub_mul(w[m-1],c,b);
        if(m>1) {
            u[m-2]=sub(u[m-2],cas_scale(m-1,c));
            w[m-2]=add(w[m-2],cas_scale(m-1,s));
        }
    }
    y=ends(y,p);
    if(!isint(u[0],0) || !isint(w[0],0)) {
        E h=divide(neg(b),d),v=add(p->c,divide(mul(b,h),integer(2)));
        E pos=sign<0?0:moment(p,a,h,v,1,u[0],w[0]);
        E negv=sign>0?0:moment(p,neg(a),h,v,-1,u[0],w[0]);
        y=add(y,sign>0?pos:sign<0?negv:piece(node(GT,a,zero()),pos,negv));
    }
    if(!sign) y=piece(node(EQ,a,zero()),affine(p,coef,n),y);
    return y;
}

extern double cas_fresnel_end(double,double,bool,bool);
static E fast(const Phase *p) {
    double a=numeric(p->a,0,0),b=numeric(p->b,0,0),c=numeric(p->c,0,0);
    double l=numeric(p->lo,0,0),r=numeric(p->hi,0,0);
    if(!isfinite(a) || !a || !isfinite(b) || !isfinite(c) ||
       !isfinite(l) || !isfinite(r)) return 0;
    double h=-.5*b/a,v=c+.5*b*h,s=sqrt(1.57079632679489661923/fabs(a));
    double u=(l-h)/s,w=(r-h)/s;
    if(!isfinite(v) || !isfinite(u) || !isfinite(w) || !s) return 0;
    bool tail=(u>1.5 && w>1.5) || (u< -1.5 && w< -1.5);
    if(fabs((r-l)/s)*fmax(fabs(u),fabs(w))<(tail?.25:32)) {
        if(!tail || fmax(fabs(u),fabs(w))<256) return 0;
        return quadrature(unary(p->k,p->q),p->x,l,r);
    }
    /* A distant vertex can put the reduced phase and its rotation
       many orders of magnitude above the actual endpoint phases.
       Rotate the tails in one step using the original polynomial. */
    if(tail) v=0;
    double delta[2];
    for(int j=0;j<2;j++) {
        double t=j?r:l,z=j?w:u;
        double phase=tail?(a<0?-1:1)*numeric(p->q,p->x,t):fabs(a)*(t-h)*(t-h);
        if(!isfinite(phase)) return 0;
        double cs=cas_fresnel_end(z,phase,false,tail);
        double sn=cas_fresnel_end(z,phase,true,tail);
        if(a<0) sn=-sn;
        delta[j]=p->k==SIN?cos(v)*sn+sin(v)*cs:cos(v)*cs-sin(v)*sn;
    }
    double y=s*(tail?delta[0]-delta[1]:delta[1]-delta[0]);
    return isfinite(y)?real(y):0;
}

/* Resolve exact complementary squares before any numerical sign
   test. A tiny roundoff in a zero leading coefficient can change a
   divergent constant ray into a very large finite Fresnel value. */
static E complementary(E t) {
    int k=op(t);
    if(k!=ADD && k!=SUB && k!=MUL && k!=NEG) return t;
    tick();
    E a=left(t),b=right(t);
    if(k==ADD && op(a)==POW && op(b)==POW && isint(right(a),2) && isint(right(b),2)) {
        E u=left(a),v=left(b),arg=left(u);
        if(trig(u) && trig(v) && op(u)!=op(v) && arg==left(v) &&
           (op(arg)==VAR || isfinite(numeric(arg,0,0)))) return one();
    }
    E u=complementary(a),v=complementary(b);
    if(a==u && b==v) return t;
    return k==NEG?neg(u):binary(k,u,v);
}

static E solve(E f,E x,E lo,E hi) {
    E weight=one();
    if(op(f)==NEG) { weight=neg(weight); f=left(f); }
    if(op(f)==MUL) {
        E r=right(f);
        if(!trig(r)) { r=left(f); weight=mul(weight,right(f)); }
        else weight=mul(weight,left(f));
        f=r;
    }
    if(!trig(f) || polynomial_order(left(f),x)!=2) return 0;
    int n=polynomial_order(weight,x);
    if(n<0 || n>12 || contains_kind(f,IMAG) || contains_kind(f,INF) ||
       contains_kind(f,PIECE) || contains_kind(weight,IMAG) ||
       contains_kind(weight,INF) || contains_kind(weight,PIECE)) return 0;
    int degree;
    E *q=cas_dense_poly(left(f),x,&degree);
    if(degree!=2) return 0;
    if(contains_kind(q[2],SIN) && contains_kind(q[2],COS))
        q[2]=complementary(q[2]);
    Phase p={x,lo,hi,left(f),q[2],q[1],q[0],weight,op(f),n,ray(lo)||ray(hi)};
    if(isint(q[2],0)) {
        if(p.infinite && (n || !isint(weight,1))) return 0;
        int m;
        E *coef=cas_dense_poly(weight,x,&m);
        return affine(&p,coef,m);
    }
    bool params=broad(q[0]) || broad(q[1]) || broad(q[2]) || broad(lo) || broad(hi)
                || cas_sum_parameters(weight,x);
    if(lo && !params) {
        if(!p.infinite) {
            if(n) {
                /* For many cycles about the origin the moment recurrence
                   is well conditioned. A nearby vertex displacement or
                   a tiny leading coefficient requires direct quadrature. */
                if(!isint(p.b,0)) return 0;
                double l=numeric(lo,0,0),r=numeric(hi,0,0);
                double a=numeric(p.a,0,0);
                if(!isfinite(a) || fabs(a)*(r-l)*(r-l)<256) return 0;
                E y=reduce(&p);
                double value=numeric(y,0,0);
                return isfinite(value)?real(value):0;
            }
            E v=fast(&p);
            if(!v) return 0;
            return mul(weight,v);
        }
        /* The non-parametric ray kernel uses the tail directly. */
        return 0;
    }
    if(p.infinite && (n || !isint(weight,1))) return 0;
    return reduce(&p);
}

E cas_fresnel620(E f,E x,E lo,E hi) {
    if(!trig(f) && op(f)!=MUL && op(f)!=NEG) return 0;
    CasCheckpoint frame=cas_checkpoint();
    E v=solve(f,x,lo,hi);
    if(v && !lo && !contains_kind(f,REAL) && contains_kind(v,REAL)) v=0;
    scratch_release(frame.mem);
    return retain_expr(frame.pool,v);
}
