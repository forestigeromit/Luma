/* Real powers of U=sqrt(K x+a)+s sqrt(L x+b). Both roots have
   their principal real signs. A single chart must work through U'=0,
   and through A=B when s=1, including after parameter substitution. */
#include "integrate.h"
#define Z integer(0)
#define O integer(1)
#define TWO integer(2)
#define BAD node(NO_REAL,0,0)
typedef struct { E k,l,a,b,t,v,u,p,scale; bool plus,allow_zero; } Form;
static bool zero(E a) { return isint(a,0); }
static E sq(E a) { return cas_pow_int(a,2); }
static E root(E a) { return unary(SQRT,a); }
static E cond(int k,E a,E b,E u,E v) { return piece(node(k,a,b),u,v); }

static E radical(E t) {
    if(op(t)==SQRT || (op(t)==POW && cas_exact_num(right(t))==1 && cas_exact_den(right(t))==2)) return left(t);
    return 0;
}
static bool linear(E t,E x,E *slope,E *constant) {
    E f=radical(t);
    if(!f || polynomial_order(f,x)!=1) return false;
    int d;
    E *p=cas_dense_poly(f,x,&d);
    if(d!=1 || op(p[1])!=NUM || zero(p[1])) return false;
    *slope=p[1]; *constant=p[0];
    return true;
}
static bool read_form(E f,E x,Form *r) {
    bool inv=op(f)==DIV;
    r->scale=O;
    if(inv) { r->scale=left(f); f=right(f); }
    E p=O;
    if(op(f)==POW) { p=right(f); f=left(f); }
    else if(op(f)==SQRT) { p=rat(1,2); f=left(f); }
    if((op(f)!=ADD && op(f)!=SUB) || !radical(left(f)) || !radical(right(f)) ||
       op(p)!=NUM || !num(p) || num(p)>48 || num(p)<-48 || den(p)>48 ||
       depends(r->scale,x) || contains_kind(f,REAL) || contains_kind(f,IMAG) ||
       contains_kind(f,PIECE) || contains_kind(f,INF)) return false;
    r->plus=op(f)==ADD;
    r->t=left(f); r->v=right(f); r->u=f;
    /* Inverting a negative power still excludes a zero base. */
    r->allow_zero=!inv && num(p)>0;
    r->p=inv?neg(p):p;
    return linear(r->t,x,&r->k,&r->a) && linear(r->v,x,&r->l,&r->b);
}

/* If K=L then V=sqrt(A)-s sqrt(B), UV=a-b, and
   dx=(U-(a-b)^2/U^3)dU/(2K). Keep V instead of (a-b)/U.
   The logarithms at p=2,-2 need separate constant-field limits. */
static E parallel(const Form *r) {
    E u=r->u,v=r->plus?sub(r->t,r->v):add(r->t,r->v);
    E h=sub(r->a,r->b),p=r->p,d=cas_scale(2,r->k);
    int s=cas_strict_sign(h);
    if(!r->plus) {
        if(zero(h)) return r->allow_zero?Z:BAD;
        if(!(den(p)%2) && s<0) return BAD;
    }
    E y;
    if(isint(p,2)) {
        y=sub(divide(cas_pow_int(u,4),integer(4)),mul(sq(h),cas_log_abs(u)));
    } else if(isint(p,-2)) {
        y=add(cas_log_abs(u),divide(sq(v),cas_scale(4,sq(u))));
    } else if(isint(p,-1)) {
        y=add(u,divide(sq(v),cas_scale(3,u)));
    } else {
        y=mul(power(u,p),sub(divide(sq(u),add(p,TWO)),divide(sq(v),sub(p,TWO))));
    }
    y=divide(y,d);
    if(!r->plus && !s) {
        E collapsed=r->allow_zero?Z:BAD;
        if(den(p)%2) return cond(EQ,r->a,r->b,collapsed,y);
        return cond(GT,r->a,r->b,y,r->allow_zero?cond(EQ,r->a,r->b,Z,BAD):BAD);
    }
    return y;
}

/* K != L. W=L sqrt(A)+s K sqrt(B), W^2=M U^2+Q with
   M=KL, Q=(K-L)(Kb-La). Thus
   dx=2((K+L)U-2W+Q/W)dU/(K-L)^2.
   Use d(U^(j+1) W) to reduce H_j=int U^j/W dU. */
typedef struct { E u,w,m,q; bool plus; } Chart;
static E h0(const Chart *c) {
    if(num(c->m)>0) {
        E z=root(c->m);
        return divide(cas_log_abs(add(c->w,mul(z,c->u))),z);
    }
    E z=root(neg(c->m)),a=mul(z,c->u);
    /* On a bounded arc U>0 for addition and W!=0 for subtraction.
       Use the angle chart whose denominator cannot change sign. */
    E t=c->plus?neg(unary(ATAN,divide(c->w,a))):unary(ATAN,divide(a,c->w));
    return divide(t,z);
}
static E hm1(const Chart *c) {
    E q=c->q,w=c->w;
    int s=cas_strict_sign(q);
    E a=0,b=0;
    if(s>=0) {
        E z=root(q);
        a=divide(cas_log_abs(divide(sub(w,z),add(w,z))),cas_scale(2,z));
    }
    if(s<=0 && num(c->m)>0) {
        E z=root(neg(q));
        b=divide(unary(ATAN,divide(w,z)),z);
    }
    return !b?a:!a?b:cond(GT,q,Z,a,b);
}
static E h(const Chart *c,int p) {
    E v;
    if(p>=0) {
        v=p%2?divide(c->w,c->m):h0(c);
        for(int j=p%2+2;j<=p;j+=2) {
            E t=mul(cas_pow_int(c->u,j-1),c->w);
            v=divide(sub(t,cas_scale(j-1,mul(c->q,v))),cas_scale(j,c->m));
        }
    } else {
        v=p%2?hm1(c):neg(divide(c->w,mul(c->q,c->u)));
        for(int j=p%2?-1:-2;j>p;j-=2) {
            E t=divide(c->w,cas_pow_int(c->u,1-j));
            v=divide(sub(t,cas_scale(j,mul(c->m,v))),cas_scale(j-1,c->q));
        }
    }
    return v;
}

/* For a real centered conic U=t+sqrt(d*t^2+a), t=k*x+c, put
   W=U+(d-1)t. Then W^2=d U^2+(1-d)a, and
   k(1-d)dx=(1-d U/W) dU. A nonintegral rational power leaves the
   binomial differential U^(p+1)/W. Test the open domain first. */
static bool linear_parameter(E a) {
    if(op(a)==NUM || op(a)==VAR) return true;
    return (op(a)==NEG && op(left(a))==VAR) ||
        (op(a)==MUL && op(left(a))==NUM && op(right(a))==VAR);
}
static void cone(E f,E x,bool *obstruction) {
    if(op(f)!=POW || cas_exact_den(right(f))<=1) return;
    E u=left(f);
    if(op(u)!=ADD && op(u)!=SUB) return;
    E t=right(u),r=radical(left(u));
    if(!r && op(u)==ADD) { t=left(u); r=radical(right(u)); }
    if(!r || polynomial_order(r,x)!=2 || polynomial_order(t,x)!=1 ||
       contains_kind(u,IMAG) || contains_kind(u,REAL)) return;
    int n,m;
    E *p=cas_dense_poly(r,x,&n),*b=cas_dense_poly(t,x,&m);
    if(n!=2 || m!=1 || op(b[1])!=NUM || zero(b[1]) || op(b[0])!=NUM ||
       op(p[2])!=NUM || !linear_parameter(p[0])) return;
    E d=divide(p[2],sq(b[1]));
    if(op(d)!=NUM || zero(d) || isint(d,1) ||
       !zero(sub(p[1],cas_scale(2,mul(d,mul(b[0],b[1])))))) return;
    E a=sub(p[0],mul(d,sq(b[0])));
    if(op(a)!=NUM && !linear_parameter(a)) return;
    if(num(d)<0 && op(a)==NUM && num(a)<=0) fail("No real interval");
    if(zero(a)) return;
    if(op(a)==NUM) *obstruction=true;
    else cas_non_elementary_if(node(num(d)<0?GT:NE,a,Z));
}

static E distinct(const Form *r,bool *obstruction) {
    E d=sub(r->k,r->l),m=mul(r->k,r->l);
    if(op(m)!=NUM || op(d)!=NUM || zero(d)) return 0;
    E q=mul(d,sub(mul(r->k,r->b),mul(r->l,r->a)));
    if(contains_kind(q,REAL)) return 0;
    int sign=cas_strict_sign(q);
    /* Opposing slopes require a nonempty overlap. For equal signs,
       an even radical of a difference with |K|<|L| requires A>B
       at the finite end of the common half-line. */
    bool positive=num(m)<0 || (!r->plus && den(r->p)%2==0 &&
                               ((num(d)>0)!=(num(r->k)>0)));
    if(positive && (sign<0 || zero(q))) return BAD;
    E u=r->u,w=binary(r->plus?ADD:SUB,mul(r->l,r->t),mul(r->k,r->v));
    E sum=add(r->k,r->l),factor=divide(TWO,sq(d)),p=r->p;
    /* Proportional linear forms: W/U is constant. */
    E flat=0;
    if(num(m)>0 && !sign) {
        if(isint(p,-2)) flat=mul(cas_log_abs(u),sub(sum,divide(cas_scale(2,w),u)));
        else flat=divide(mul(power(u,add(p,O)),sub(mul(sum,u),cas_scale(2,w))),add(p,TWO));
        flat=mul(factor,flat);
        if(zero(q)) return flat;
    }
    if(den(p)>1) {
        /* Chebyshev's binomial criterion for H_p (exponent -1/2)
           requires p integral. Its multiplier p Q/(p+2) is nonzero.
           A real interval must exist, and a variable scale may vanish. */
        if(cas_strict_sign(r->scale)) {
            if(sign && !contains_kind(q,VAR)) *obstruction=true;
            else if(!sign && linear_parameter(r->a) && linear_parameter(r->b))
                cas_non_elementary_if(node(positive?GT:NE,q,Z));
        }
        return 0;
    }
    int j=num(p);
    if(j>16 || j< -16) return 0;
    Chart c={u,w,m,q,r->plus};
    E y;
    if(j==-2) {
        y=sub(add(mul(sum,cas_log_abs(u)),divide(w,u)),cas_scale(2,mul(m,h0(&c))));
    } else {
        E t=mul(cas_pow_int(u,j+1),sub(mul(sum,u),cas_scale(2,w)));
        E weight=cas_scale(j,mul(q,h(&c,j)));
        y=divide(add(t,weight),integer(j+2));
    }
    y=mul(factor,y);
    if(num(m)<0 && !sign) return cond(GT,q,Z,y,BAD);
    return flat?cond(EQ,q,Z,flat,y):y;
}

E cas_affine622(E f,E x,E lo,E hi) {
    if(op(f)!=DIV && op(f)!=POW && op(f)!=SQRT) return 0;
    CasCheckpoint frame=cas_checkpoint();
    Form r;
    E y=0;
    bool obstruction=false;
    if(read_form(f,x,&r)) {
        bool param=contains_kind(r.a,VAR) || contains_kind(r.b,VAR);
        if(!lo && !param && op(f)==DIV && den(r.p)==1 &&
           num(r.p)>=-2 && num(r.p)<=1) {
            /* Keep the smaller rational conic chart already available
               for unparameterized simple poles. */
        } else if(!lo) {
            if(r.k==r.l) y=parallel(&r);
            else y=distinct(&r,&obstruction);
        } else if(r.plus && isint(r.p,-1) && param &&
                  !contains_kind(lo,INF) && !contains_kind(hi,INF) &&
                  op(lo)==NUM && op(hi)==NUM && r.k==r.l) {
            /* On a closed interval equal slopes put both minima
               at the same end. A simultaneous zero is integrable.
               Take the collapsed limit before evaluating 0/0. */
            E end=num(r.k)>0?lo:hi;
            E a=cas_add_mul(r.a,r.k,end),b=cas_add_mul(r.b,r.k,end);
            if(cas_strict_sign(a)<0 || cas_strict_sign(b)<0) y=BAD;
            else {
                E primitive=parallel(&r);
                E v=sub(subst(primitive,x,hi),subst(primitive,x,lo));
                E flat=divide(sub(root(cas_add_mul(r.a,r.k,hi)),
                                  root(cas_add_mul(r.a,r.k,lo))),r.k);
                y=cond(EQ,r.a,r.b,flat,v);
                y=cond(LT,a,Z,BAD,cond(LT,b,Z,BAD,y));
            }
        }
        if(y && op(y)!=NO_REAL) y=mul(r.scale,y);
    }
    if(!lo && !y && !obstruction) cone(f,x,&obstruction);
    scratch_release(frame.mem);
    if(obstruction) return fail("Non-elementary");
    if(y && op(y)==NO_REAL) return fail("No real interval");
    if(y) return retain_expr(frame.pool,y);
    rewind_pool(frame.pool);
    return 0;
}
