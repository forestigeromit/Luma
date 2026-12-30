/* Exact complementary inverse angles and folded double-angle maps.
   The real domain check in risch_piece runs before these reductions. */
#include "qfield.h"
#define Z integer(0)
#define O integer(1)
#define TWO integer(2)
extern int risch_cut_compare(E,E);
extern bool risch_identity611(E,E);
static bool zero(E f) { return isint(f,0); }
static E sq(E f) { return cas_pow_int(f,2); }

/* The usual exponential primitive divides by log(base), which is
   undefined for base zero. Restrict it to positive exponents. */
E cas_zero_base622(E f,E x,E lo,E hi) {
    if(op(f)!=POW || !zero(left(f))) return 0;
    E t=right(f);
    if(polynomial_order(t,x)!=1 || contains_kind(t,IMAG)) return 0;
    int n;
    int mem=scratch_mark();
    E *p=cas_dense_poly(t,x,&n);
    if(n!=1 || op(p[1])!=NUM || zero(p[1])) { scratch_release(mem); return 0; }
    E limit=divide(neg(p[0]),p[1]);
    bool up=num(p[1])>0;
    scratch_release(mem);
    if(!contains_kind(limit,VAR) && !isfinite(numeric(limit,0,0))) return fail("No real interval");
    E a=up?lo:hi,b=up?hi:lo;
    int sign=up?1:-1;
    int ca=a?risch_cut_compare(a,limit):2,cb=b?risch_cut_compare(b,limit):2;
    if(cb!=2 && sign*cb<=0) return fail("No real interval");
    if(ca!=2 && sign*ca>=0) return Z;
    return piece(node(up?GT:LT,x,limit),Z,node(NO_REAL,0,0));
}

static E complementary(E a,E b,E x) {
    int k=op(a),j=op(b);
    if(k<ASIN || k>ATAN || j<ASIN || j>ATAN) return 0;
    if(k==j && risch_identity611(add(left(a),left(b)),x))
        return k==ACOS?cas_pi():Z;
    if(k!=j && k!=ATAN && j!=ATAN &&
       risch_identity611(sub(left(a),left(b)),x)) return divide(cas_pi(),TWO);
    return 0;
}

/* Complete D(x)=K[(x-h)^2+r^2], r>0.
   On each monotonic interval the angle is c +/- 2 atan((x-h)/r).
   For degree n>=2 the next polynomial coefficient in the primitive
   would need a rational derivative (alpha*u+beta)/(1+u^2) with
   alpha nonzero. Its two residues cannot both vanish. Logarithmic
   derivatives contribute only degree zero in the atan generator. */
static E double_angle(E f,E x,bool *proved) {
    E n=O,divisor=0;
    if(op(f)==DIV) { divisor=right(f); f=left(f); }
    if(op(f)==POW) { n=right(f); f=left(f); }
    int k=op(f);
    if((k!=ASIN && k!=ACOS) || cas_exact_den(n)!=1 || num(n)<1) return 0;
    QFrac *p=scratch_try(sizeof *p);
    if(!p || !qf_read(left(f),x,p) || p->q.d!=2 || p->p.d>2 || !qf_reduce(p) || p->q.d!=2) return 0;
    E a=p->q.c[2],b=p->q.c[1],c=p->q.c[0],h=divide(neg(b),cas_scale(2,a));
    if(op(h)!=NUM) return 0;
    E rr=sub(divide(c,a),sq(h));
    if(op(rr)!=NUM || num(rr)<=0) return 0;
    E a1=qp_at(&p->p,2),b1=qp_at(&p->p,1),c1=qp_at(&p->p,0);
    bool sine=zero(a1);
    int sign;
    if(sine) {
        E l=sq(b1),r=cas_scale(4,mul(sq(a),rr));
        if(op(l)!=NUM || l!=r || !zero(cas_add_mul(c1,b1,h))) return 0;
        sign=(num(b1)>0)==(num(a)>0)?1:-1;
    } else {
        sign=a1==a?-1:a1==neg(a)?1:0;
        if(!sign || b1!=cas_scale(-sign,b) ||
           !zero(sub(c1,cas_scale(sign,mul(a,sub(rr,sq(h))))))) return 0;
    }
    if(!divisor && num(n)>=2) { *proved=true;return 0; }
    E r=unary(SQRT,rr),u=divide(sub(x,h),r),pi=cas_pi(),half=divide(pi,TWO);
    if(divisor) {
        /* With a matching quadratic denominator the differential is
           proportional to d(angle) on each arc. Reflect its primitive
           about the endpoint value each time the sign reverses. */
        if(num(n)>32 || polynomial_order(divisor,x)!=2) return 0;
        int degree;
        E *coeff=cas_dense_poly(divisor,x,&degree);
        if(degree!=2 || op(coeff[2])!=NUM || zero(coeff[2])) return 0;
        E d=coeff[2];
        if(coeff[1]!=cas_scale(-2,mul(d,h)) || coeff[0]!=mul(d,add(sq(h),rr))) return 0;
        int m=num(n)+1,orientation=k==ASIN?sign:-sign;
        E hi=k==ASIN?half:Z,lo=k==ASIN?neg(half):pi;
        if(sign<0) { E t=lo;lo=hi;hi=t; }
        E J=cas_pow_int(f,m);
        E y=piece(node(GT,u,sine?O:Z),sub(cas_scale(2,cas_pow_int(hi,m)),J),J);
        if(sine) y=piece(node(LT,u,integer(-1)),sub(cas_scale(2,cas_pow_int(lo,m)),J),y);
        return mul(divide(rat(orientation,2*m),mul(d,r)),y);
    }
    E H=sub(cas_scale(2,mul(u,unary(ATAN,u))),unary(LOG,add(O,sq(u))));
    E y;
    if(sine) {
        E correction=add(H,cas_scale(2,unary(LOG,TWO)));
        E t=mul(pi,u);
        /* Match both constants at u=+/-1. */
        y=piece(node(LT,u,integer(-1)),sub(neg(t),correction),
           piece(node(GT,u,O),sub(t,correction),H));
    } else {
        E a=piece(node(LT,u,Z),neg(H),H);
        y=sub(mul(half,u),a);
    }
    if(sign<0) y=neg(y);
    if(k==ACOS) y=sub(mul(half,u),y);
    return mul(r,y);
}

static E exact_decimal(E f,int *budget) {
    tick();
    if(--*budget<0) return 0;
    int k=op(f);
    if(k==REAL) {
        double v=scalar(f);
        if(fabs(v)>1000000 || floor(v)!=v) return 0;
        return integer((int)v);
    }
    if(k<ADD) return f;
    if(k>ABS) return 0;
    E a=exact_decimal(left(f),budget),b=right(f)?exact_decimal(right(f),budget):0;
    if(!a || (right(f) && !b)) return 0;
    return node(k,a,b);
}

static E square_angle(E f,int *kind,E *coef) {
    E a=O;
    if(op(f)==MUL && op(left(f))==NUM) { a=left(f); f=right(f); }
    if(op(f)!=POW || !isint(right(f),2)) return 0;
    *coef=a;
    *kind=op(left(f));
    if(*kind!=SIN && *kind!=COS && *kind!=SINH && *kind!=COSH) return 0;
    return left(left(f));
}
static E norm(E f) {
    if(op(f)!=ADD && op(f)!=SUB) return 0;
    int i,j;
    E c,d;
    E a=square_angle(left(f),&i,&c),b=square_angle(right(f),&j,&d);
    if(!a || a!=b) return 0;
    if(op(f)==SUB) d=neg(d);
    if(((i==SIN && j==COS) || (i==COS && j==SIN)) && c==d) return c;
    if(i==COSH && j==SINH && c==neg(d)) return c;
    if(i==SINH && j==COSH && d==neg(c)) return d;
    return 0;
}
/* Sum/difference of opposite shifts; match the remaining product
   by exact multiplication, never by numerical phase samples. */
static E shifted(E f) {
    if(op(f)!=ADD && op(f)!=SUB) return 0;
    E a=left(f),b=right(f);
    int k=op(a);
    if((k!=SIN && k!=COS) || op(b)!=k) return 0;
    E p=left(a),q=left(b);
    if(op(p)==SUB && op(q)==ADD) { E t=p;p=q;q=t; }
    if(op(p)!=ADD || op(q)!=SUB || left(p)!=left(q) || right(p)!=right(q)) return 0;
    E u=left(p),v=right(p);
    if(op(f)==ADD) return cas_scale(2,mul(unary(COS,v),unary(k,u)));
    E r=cas_scale(2,mul(unary(SIN,v),unary(k==SIN?COS:SIN,u)));
    return (k==SIN)==(p==left(a))?r:neg(r);
}
static E log_pair(E u,E v) {
    if(op(u)!=LOG || op(v)!=LOG) return 0;
    for(int i=0;i<2;i++) {
        E q=left(v);
        if(op(q)==DIV && left(u)==right(q) && cas_exact_num(left(q))>0)
            return unary(LOG,left(q));
        E t=u;u=v;v=t;
    }
    return 0;
}
static E reduce(E f,E x,int *budget,bool *empty) {
    if(--*budget<0) return 0;
    int k=op(f);
    if(k<ADD) return f;
    if(k>ABS) return 0;
    E a=left(f),b=right(f),u=reduce(a,x,budget,empty);
    if(!u || *empty) return 0;
    E v=b?reduce(b,x,budget,empty):0;
    if((b && !v) || *empty) return 0;
    if(k==DIV && zero(v)) { *empty=true;return 0; }
    if((k==LOG && zero(u)) || (k==POW && zero(u) && cas_exact_num(v)<0)) {
        *empty=true;return 0;
    }
    if(k==POW && zero(u) && v==x) return piece(node(GT,x,Z),Z,node(NO_REAL,0,0));
    if(k==ADD) {
        E y=complementary(u,v,x);
        if(!y) y=log_pair(u,v);
        if(y) return y;
    }
    if(k==ADD || k==SUB) {
        E y=norm(f);
        if(!y) y=shifted(f);
        if(y) return y;
        if(k==SUB && u==v) return Z;
        if((u!=a || v!=b || k==ADD) && (op(u)==DIV || op(v)==DIV ||
           op(u)==MUL || op(v)==MUL) && risch_identity611(node(k,u,v),x)) return Z;
    }
    if(u==a && v==b) return f;
    if(op(u)==PIECE || op(v)==PIECE) return 0;
    return b?binary(k,u,v):unary(k,u);
}
E risch_fold622(E f,E x,bool *proved,bool *empty) {
    if(scratch_available()<6200 || contains_kind(f,IMAG) || contains_kind(f,INF)) return 0;
    if(contains_kind(f,REAL)) {
        if(op(f)!=SUB) return 0;
        int budget=60;
        E g=exact_decimal(f,&budget);
        if(!g || left(g)!=right(g)) return 0;
        return Z;
    }
    E y=double_angle(f,x,proved);
    if(y || *proved) return y;
    if(!contains_kind(f,ASIN) && !contains_kind(f,ACOS) && !contains_kind(f,SIN) &&
       !contains_kind(f,COSH) && !contains_kind(f,LOG)) return 0;
    int budget=85;
    E g=reduce(f,x,&budget,empty);
    if(*empty || !g || g==f) return 0;
    if(op(g)==PIECE) return g;
    if(!depends(g,x)) return mul(x,g);
    if(!cas_branch_input(g,x,0,0)) { *empty=true;return 0; }
    bool ignored=false;
    return cas_risch_mode(g,x,&ignored,true);
}
