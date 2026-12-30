/* Derivatives of F(Q(x)), deg Q <= 2. Extract the t^n term from
   F(Q + Q' t + A t^2). j choices of the quadratic term leave n-2j
   linear factors and use derivative n-j of the outer function. */
#include "integrate.h"
#define Z integer(0)
#define O integer(1)
typedef struct {
    E q,slope,a,r,scale;
    int kind,n;
} Quad;

static bool read_quad(Quad *s,E f,E x,int n) {
    E q=left(f),r=right(f),scale=O;
    int kind=op(f);
    if(kind==DIV && !depends(q,x)) {
        scale=q;
        q=r; r=integer(-1);
        if(op(q)==POW && !depends(right(q),x)) {
            r=neg(right(q)); q=left(q);
        } else if(op(q)==SQRT) {
            r=rat(-1,2); q=left(q);
        }
        kind=POW;
    } else if(kind==SQRT) {
        r=rat(1,2); kind=POW;
    } else if(kind==ASIN || kind==ACOS || kind==ERF_FN || kind==ERFI_FN) {
        if(polynomial_order(q,x)!=1) return false;
        scale=diff(q,x);
        q=cas_pow_int(q,2);
        if(kind==ASIN || kind==ACOS) {
            if(kind==ACOS) scale=neg(scale);
            q=sub(O,q);
            r=rat(-1,2); kind=POW;
        } else {
            scale=divide(cas_scale(2,scale),unary(SQRT,cas_pi()));
            if(kind==ERF_FN) q=neg(q);
            kind=EXP;
        }
        --n;
    } else if(kind!=POW && kind!=EXP && kind!=SIN && kind!=COS &&
              kind!=SINH && kind!=COSH) return false;
    if(kind==POW && depends(r,x)) return false;
    if(polynomial_order(q,x)!=2) return false;
    E slope=diff(q,x);
    E a=divide(diff(slope,x),integer(2));
    *s=(Quad){q,slope,a,r,scale,kind,n};
    return true;
}
static E fresh(E f,E avoid) {
    for(const char *c="jklmnstuvwabcyzdfghprq";*c;c++) {
        E j=var(*c);
        if(j!=avoid && lookup(*c)==j && !depends(f,j)) return j;
    }
    return 0;
}
static E wave(int kind,E q,int n) {
    if(kind==EXP) return unary(EXP,q);
    if(kind==SINH || kind==COSH)
        return unary((n&1)?(kind==COSH?SINH:COSH):kind,q);
    int t=(n+(kind==COS))&3;
    E y=unary(t&1?COS:SIN,q);
    return t&2?neg(y):y;
}
static E hold_pow(E a,E b) {
    return isint(a,1)?O:node(POW,a,b);
}
static E block(const Quad *s,E j,E k,int start,int step) {
    int n=s->n;
    int lo=0,hi=(n/2-start)/step;
    E v=add(integer(start),cas_scale(step,j));
    E r=s->r;
    if(s->kind==POW && cas_exact_den(r)==1 && num(r)>=0) {
        /* Never create a negative power of Q with a zero coefficient. */
        if(num(r)<n) lo=n-num(r);
        if(lo>hi) return Z;
    }
    /* prod_i (n-2i+2)(n-2i+1)/i = n!/(j!(n-2j)!).
       No individual factorial needs to fit in floating point. */
    E a=sub(integer(n+1),cas_scale(2,k));
    E weight=cas_finite_fold(FINITE_PRODUCT,divide(mul(a,sub(integer(n+2),cas_scale(2,k))),k),k,O,v);
    E exponent=sub(integer(n),cas_scale(2,v));
    if(n>=24 && n<=160 && s->kind==POW)
        weight=node(DIV,node(FACT,integer(n),0),
                    node(MUL,node(FACT,v,0),node(FACT,exponent,0)));
    E y=mul(mul(weight,hold_pow(s->a,v)),hold_pow(s->slope,exponent));
    if(s->kind==POW) {
        E order=sub(integer(n),v);
        E falling=cas_finite_fold(FINITE_PRODUCT,sub(r,k),k,Z,sub(integer(n-1),v));
        y=mul(mul(y,falling),hold_pow(s->q,sub(r,order)));
    } else if(step==2 && (s->kind==SIN || s->kind==COS)) {
        y=mul(hold_pow(integer(-1),j),y);
    }
    E sum=cas_finite_sum(y,j,integer(lo),integer(hi));
    return s->kind==POW?sum:mul(wave(s->kind,s->q,n-start),sum);
}
static E symbolic(const Quad *s,E f) {
    if(s->kind==POW && cas_exact_den(s->r)==1 && num(s->r)>=0 &&
       num(s->r)<(s->n+1)/2) return Z;
    E j=fresh(f,0),k=fresh(f,j);
    if(!j || !k) return 0;
    bool pair=s->kind!=EXP && s->kind!=POW;
    E y=block(s,j,k,0,pair?2:1);
    if(pair) y=add(y,block(s,j,k,1,2));
    return mul(s->scale,y);
}

/* Point evaluation uses a short differential recurrence. This avoids
   subtracting nearly equal terms of a high-degree alternating sum.
   The two adjacent derivatives and two temporary rows suffice. */
#include "jet_ratio713.h"

/* For r=u/v, T_i=(vQ)^i D^i(Q^r)/Q^r.
   T_i=[u-(i-1)v] Q' T_(i-1)+(i-1)[2u-(i-2)v] A v Q T_(i-2).
   The common denominator of Q, Q' and A cancels. */
static E point_power(const Quad *s,E q,int c,int b,int a,int m,Big *z) {
    int n=s->n;
    if(op(s->r)!=NUM || den(s->r)>=BASE || num(s->r)<=-BASE || num(s->r)>=BASE) return 0;
    int u=num(s->r),v=den(s->r);
    if(v==1 && u>=0 && 2*u<n) return Z;
    Big *p=z,*t=z+1,*d=z+2;
    set(p,1); set(t,0); set(d,1);
    if(!c) {
        if(v!=1 || u<0) return 0;
        if(u>n) return Z;
        for(int i=1;i<=n;i++) if(!scale(p,i)) return 0;
        for(int i=1;i<=n-u;i++) {
            if(!scale(p,u+1-i) || rem(p,i,true)) return 0;
        }
        if(!times(p,a,n-u) || !times(p,b,2*u-n) || !over(p,d,m,u)) return 0;
        return ratio(p,d);
    }
    if(!b && (n&1)) return Z;
    for(int i=1;i<=n;i++) {
        tick();
        if(!scale(t,i-1) || !scale(t,2*u-(i-2)*v) || !scale(t,a) ||
           !scale(t,v) || !scale(t,c)) return 0;
        Big *next=z+3;
        *next=*p;
        if(!scale(next,u-(i-1)*v) || !scale(next,b) || !plus(next,t,false)) return 0;
        *t=*p; *p=*next;
    }
    if(!p->n) return Z;
    if(v==1) {
        if(!times(p,c,u-n) || !times(p,m,-u) ||
           !over(p,d,c,n-u) || !over(p,d,m,u)) return 0;
        return ratio(p,d);
    }
    if(!over(p,d,v,n) || !over(p,d,c,n)) return 0;
    E r=ratio(p,d);
    return isint(q,1)?r:mul(r,power(q,s->r));
}
/* For exp(wQ) use H_i=w(B H_(i-1)+2(i-1) A m H_(i-2)).
   Work with integer pairs modulo w^2 = +/-1. For exp use w=1. */
static E point_wave(const Quad *s,E q,int b,int a,int m,Big *z) {
    int n=s->n,k=s->kind;
    bool circular=k==SIN || k==COS;
    Big *p=z,*t=z+2,*y=z+4,*d=z+6;
    set(p,1); set(p+1,0); set(t,0); set(t+1,0);
    for(int i=1;i<=n;i++) {
        tick();
        for(int j=0;j<2;j++) {
            Big *v=y+(j^1);
            *v=p[j];
            if(!scale(v,b) || !scale(t+j,2*(i-1)) || !scale(t+j,a) ||
               !scale(t+j,m) || !plus(v,t+j,false)) return 0;
            if(circular && j) v->n=-v->n;
        }
        Big *h=t; t=p;p=y;y=h;
    }
    if(k==EXP) {
        if(!plus(p,p+1,false)) return 0;
        set(p+1,0);
    }
    E out=Z;
    for(int j=0;j<2;j++) if(p[j].n) {
        set(d,1);
        if(!over(p+j,d,m,n)) return 0;
        out=add(out,mul(ratio(p+j,d),wave(k,q,j)));
    }
    return out;
}
static E point(const Quad *s,E x,E p) {
    if(s->n>192 || op(p)!=NUM) return 0;
    E q=subst(s->q,x,p),b=subst(s->slope,x,p);
    int m=1;
    if(!lcm(b,&m) || !lcm(s->a,&m) || (s->kind==POW && !lcm(q,&m))) return 0;
    Big *z=scratch_try((s->kind==POW?4:7)*sizeof(Big));
    if(!z) return 0;
    int B=scaled(b,m),A=scaled(s->a,m);
    E y=s->kind==POW?point_power(s,q,scaled(q,m),B,A,m,z):point_wave(s,q,B,A,m,z);
    if(!y) return 0;
    E v=mul(s->scale,y);
    return contains_kind(v,REAL)?0:v;
}

/* Re-entering the displayed power derivative as a finite sum must
   not lose the alternating cancellations at a rational point. Verify
   the exact multiplication tree, free and bound variables and both
   limits before using the recurrence. */
E cas_quad_subst712(E f,E x,E value) {
    E body=left(f),args=right(f),j=left(args);
    if(op(body)!=MUL || op(right(body))!=POW || op(left(body))!=MUL) return 0;
    E power=right(body),q=left(power),e=right(power),fall=right(left(body));
    if(op(fall)!=FINITE_PRODUCT || op(e)!=SUB || op(left(e))!=NUM ||
       op(right(e))!=SUB || right(right(e))!=j) return 0;
    E degree=left(right(e)),k=left(right(fall));
    if(cas_exact_den(degree)!=1 || num(degree)<2 || num(degree)>192 ||
       x==k || x==j || j==k || depends(q,k) || depends(q,j) ||
       !depends(q,x) || polynomial_order(q,x)!=2) return 0;
    CasCheckpoint cp=cas_checkpoint();
    Quad s;
    E y=0;
    if(read_quad(&s,node(POW,q,left(e)),x,num(degree)) &&
       block(&s,j,k,0,1)==f) {
        E t=subst(q,x,value);
        if(op(t)==NUM && (num(t)>0 || (den(s.r)&1))) y=point(&s,x,value);
    }
    scratch_release(cp.mem);
    if(y) return retain_expr(cp.pool,y);
    rewind_pool(cp.pool);
    return 0;
}

/* Apply Leibniz only through the degree of a polynomial multiplier,
   never through n recursive differentiations of the whole product. */
static E polynomial_factor(E f,E x,int n,E p) {
    int kind=op(f);
    if(kind!=MUL && kind!=DIV) return 0;
    E a=left(f),b=right(f);
    int degree=polynomial_order(a,x);
    if((degree<0 || degree>6) && kind==MUL) {
        E tmp=a;a=b;b=tmp;degree=polynomial_order(a,x);
    }
    if(degree<0 || degree>6 || degree+3>n || (kind==DIV && !degree)) return 0;
    if(kind==DIV) b=node(DIV,O,b);
    Quad s;
    if(!read_quad(&s,b,x,n)) return 0;
    int m=s.n;
    if(m-degree<2) return 0;
    E y=Z;
    int64_t coefficient=1;
    for(int i=0;i<=degree;i++) {
        s.n=m-i;
        E weight=p?subst(a,x,p):a;
        if(!isint(weight,0)) {
            int mem=scratch_mark();
            E d=p?point(&s,x,p):symbolic(&s,f);
            scratch_release(mem);
            if(!d) return 0;
            E u=mul(integer64(coefficient),weight);
            if(op(u)==REAL && op(weight)!=REAL) u=node(MUL,integer64(coefficient),weight);
            E term=mul(u,d);
            if(op(term)==REAL && op(d)!=REAL && op(u)!=REAL) term=node(MUL,u,d);
            E next=add(y,term);
            y=op(next)==REAL && op(y)!=REAL && op(term)!=REAL?node(ADD,y,term):next;
        }
        if(i<degree) {
            if(coefficient>INT64_MAX/(n-i)) return 0;
            coefficient=coefficient*(n-i)/(i+1);
            a=diff(a,x);
        }
    }
    return contains_kind(y,REAL)?0:y;
}
static E affine_core(int k,E t,E v,E p,E a,E c,E j,E i,int n) {
    E y=Z;
    int step=k==EXP?1:2,max=n;
    if(cas_exact_den(p)==1 && num(p)>=0 && num(p)<n) max=num(p);
    for(int r=0;r<step && r<=max;r++) {
        E u=add(integer(r),cas_scale(step,j));
        E bin=divide(mul(sub(integer(n+1),i),sub(add(p,O),i)),i);
        E weight=cas_finite_fold(FINITE_PRODUCT,bin,i,O,u);
        if(k==SIN || k==COS) weight=mul(hold_pow(integer(-1),j),weight);
        E term=mul(mul(weight,hold_pow(a,sub(integer(n),u))),
                         mul(hold_pow(c,u),hold_pow(v,sub(p,u))));
        E sum=cas_finite_sum(term,j,Z,integer((max-r)/step));
        y=add(y,mul(wave(k,t,n-r),sum));
    }
    return y;
}

/* F(ax+b)*(cx+d)^p, for elementary waves and exponentials.
   The two parity blocks keep angles fixed even at very high orders. */
static E affine_product(E f,E x,int n) {
    int kind=op(f);
    if(kind!=MUL && kind!=DIV) return 0;
    E w=left(f),v=right(f),p=O;
    if(kind==MUL && (op(w)==POW || op(w)==SQRT)) { E h=w;w=v;v=h; }
    int k=op(w);
    if(k!=EXP && k!=SIN && k!=COS && k!=SINH && k!=COSH) return 0;
    if(op(v)==POW) { p=right(v);v=left(v); }
    else if(op(v)==SQRT) { p=rat(1,2);v=left(v); }
    else if(kind==MUL) return 0;
    if(kind==DIV) p=neg(p);
    E t=left(w);
    if(depends(p,x) || polynomial_order(t,x)!=1 || polynomial_order(v,x)!=1) return 0;
    E j=fresh(f,0),i=fresh(f,j);
    if(!j || !i) return 0;
    E a=diff(t,x),c=diff(v,x);
    if((k==SIN || k==SINH) && isint(p,-1) && isint(sub(mul(subst(t,x,Z),c),mul(subst(v,x,Z),a)),0)
       && (t==v || (cas_strict_sign(a) && cas_strict_sign(c)))) {
        E scale=t==v?O:divide(a,c);
        return mul(mul(scale,cas_pow_int(a,n)),affine_core(k,t,t,p,O,O,j,i,n));
    }
    return affine_core(k,t,v,p,a,c,j,i,n);
}

/* At argument 1 the power in each hyperbolic moment vanishes.
   Retain just the two parity rows with their exact matching bounds. */
bool cas_sinhrow713(E body,E j,E lo,E hi) {
    if(op(body)!=FINITE_PRODUCT || !isint(lo,0) || cas_exact_den(hi)!=1) return false;
    E w=left(body),args=right(body),index=left(args),bound=right(args);
    if(op(w)!=NEG || op(left(w))!=SUB || right(left(w))!=index ||
       index==j || !isint(left(bound),1)) return false;
    E a=left(left(w)),e=right(bound);
    if(cas_exact_den(a)!=1 || num(a)<6 || num(a)>4097) return false;
    int r=op(e)==ADD;
    if(r) { if(!isint(left(e),1)) return false; e=right(e); }
    return op(e)==MUL && isint(left(e),2) && right(e)==j && num(hi)==(num(a)-1-r)/2;
}
/* A finite derivative of sin(t)/t is exact in the display basis but
   evaluating its two sums separately loses all digits near zero.
   Confirm the whole expression, including the two bounds, factor
   signs and binding variables, before using its integral moment. */
E cas_sinc_argument712(E f,int *order,bool *hyperbolic) {
    bool single=op(f)==FINITE_SUM;
    E l=left(f);
    if(op(l)==NEG) l=left(l);
    if(!single && op(l)==MUL && op(right(l))==MUL) l=right(l);
    if(!single && (op(l)!=MUL || op(right(l))!=FINITE_SUM)) return 0;
    E s=single?f:right(l),j=left(right(s)),body=left(s);
    bool hyper=!single && (op(left(l))==SINH || op(left(l))==COSH);
    if(op(body)!=MUL && !(hyper && op(body)==FINITE_PRODUCT)) return 0;
    E tail=right(body);
    E p=hyper?(op(body)==FINITE_PRODUCT?body:left(body)):
            op(tail)==FINITE_PRODUCT?tail:right(left(body));
    if(op(p)!=FINITE_PRODUCT || op(left(p))!=NEG || op(left(left(p)))!=SUB) return 0;
    E i=left(right(p)),m=left(left(left(p)));
    if(cas_exact_den(m)!=1 || num(m)<6 || num(m)>4097) return 0;
    int n=num(m)-1;
    E v=left(l),q;
    if(!single && (op(v)==COS || op(v)==SIN || hyper)) q=left(v);
    else if(op(tail)==POW) q=left(tail);
    else return 0;
    if(!q || depends(q,j) || depends(q,i) || i==j || (single && !contains_kind(q,PI))) return 0;
    CasCheckpoint cp=cas_checkpoint();
    int kind=hyper?SINH:SIN;
    E expected=affine_core(kind,q,q,integer(-1),O,O,j,i,n);
    if(f!=expected && (op(q)==REAL || contains_kind(q,PI))) {
        E t=var(i!=var('x') && j!=var('x')?'x':(i!=var('a') && j!=var('a')?'a':'b'));
        expected=subst(affine_core(kind,t,t,integer(-1),O,O,j,i,n),t,q);
    }
    bool minus=single && op(expected)==NEG && left(expected)==f;
    bool ok=f==expected || minus;
    cas_rewind(cp.mem,cp.pool);
    *order=minus?-n:n;
    *hyperbolic=hyper;
    return ok?q:0;
}
double cas_sinc_value712(double x,int n,bool hyperbolic) {
    if(!isfinite(x) || x==0) return NAN;
    if(hyperbolic) {
        /* Integral of t^n cosh(xt) (even n) or t^n sinh(xt) (odd n).
           The entire series has one sign. Update the divided term
           directly to avoid an overflowing undivided exponential. */
        int j=n%2;
        double u=(j?x:1)/(n+1+j),sum=u;
        for(;j<1800;j+=2) {
            tick();
            u*=x*x/((j+1.)*(j+2.))*((n+j+1.)/(n+j+3.));
            if(!isfinite(u)) return NAN;
            sum+=u;
            if(fabs(u)<=fabs(sum)*1.e-17) break;
        }
        return sum;
    }
    bool flip=n<0;
    if(flip) n=-n;
    double c=cos(x),s=sin(x),re,im;
    if(fabs(x)>n) {
        /* I_n=int_0^1 t^n exp(i*x*t)dt. Integration by parts is
           contractive through order n in this region. */
        re=s/x; im=(1-c)/x;
        for(int j=1;j<=n;j++) {
            tick();
            double r=(s-j*im)/x;
            im=(j*re-c)/x; re=r;
        }
    } else {
        /* Expand around t=1. Successive terms have ratio -ix/(n+k+1).
           Their moduli decrease even when x is close to n. */
        double a=1./(n+1),b=0,u=a,v=b;
        for(int k=1;k<=1024;k++) {
            tick();
            double z=x/(n+1+k),r=b*z;
            b=-a*z; a=r;
            u+=a; v+=b;
            if(fabs(a)+fabs(b)<1e-18/(n+1)) break;
        }
        re=c*u-s*v; im=c*v+s*u;
    }
    double y=(n&1)?-im:re;
    return ((n&2)!=0)!=flip?-y:y;
}

E cas_high_quad712(E f,E x,int n,E p) {
    if(n<5 || n>4096 || op(x)!=VAR || op(f)<MUL || contains_kind(f,IMAG)) return 0;
    CasCheckpoint frame=cas_checkpoint();
    Quad s;
    E y=0;
    if(op(f)==NEG && op(left(f))!=NEG) {
        E inner=cas_high_quad712(left(f),x,n,p);
        if(inner) y=neg(inner);
    } else if(read_quad(&s,f,x,n)) {
        if(p) y=point(&s,x,p);
        else y=symbolic(&s,f);
    } else if(op(f)==MUL || op(f)==DIV) {
        y=polynomial_factor(f,x,n,p);
        if(!y && !p) y=affine_product(f,x,n);
    }
    scratch_release(frame.mem);
    if(!y) { rewind_pool(frame.pool); return 0; }
    return retain_expr(frame.pool,y);
}
