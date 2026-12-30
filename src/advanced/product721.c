/* Products with parameter shifts and exponential counterterms.
   For k+r the regular part is 1/Gamma(lo+r). Keep the k powers
   and the drift until all numerator and denominator tests finish. */
#include "qfield.h"
#include "product64.h"
#define O integer(1)
#define Z integer(0)
#define BAD node(DIVERGES,0,0)
enum { CAP=20, MAX_MULT=128 };
typedef struct {E t,disc; int m;} Factor;
typedef struct {
    E x,lo,lead,drift,corr,guard,trend,pref;
    int degree,n;
    Factor a[CAP];
} Balance;
extern E cas_simple_terms710(E);
static E simple(E a){return op(a)==SUB || op(a)==ADD?cas_simple_terms710(a):a;}
static E when(int k,E u,E v,E yes,E no) {
    if(yes==no) return yes;
    return piece(node(k,u,v),yes,no);
}
static bool whole(E t){return cas_exact_den(t)==1;}
static bool lattice(E t) {
    if(op(t)==NUM) return den(t)==1 && num(t)<=0;
    if(op(t)==WIDE || op(t)==REAL) return scalar(t)<=0 && scalar(t)==floor(scalar(t));
    return false;
}
static bool record(Balance *p,E shift,E disc,int m) {
    if(p->n==CAP) return false;
    int d=disc?2*m:m;
    p->degree+=d;
    p->drift=cas_add_mul(p->drift,integer(d),shift);
    p->a[p->n++]=(Factor){simple(add(p->lo,shift)),disc,m};
    return true;
}
static bool scale(Balance *p,E c,int m) {
    if(op(c)!=NUM) return false;
    if(isint(c,0)) {
        if(m<0) fail("Divide by zero");
        p->lead=Z;
        return true;
    }
    p->lead=mul(p->lead,cas_pow_int(c,m));
    return op(p->lead)==NUM;
}
static bool polynomial(Balance *p,E f,int m) {
    int d=polynomial_order(f,p->x);
    if(d<0 || d>2) return false;
    int mem=scratch_mark();
    E *a=cas_dense_poly(f,p->x,&d);
    if(!a || !scale(p,a[d],m)) return false;
    E h=0,w=0;
    if(d>0) h=simple(divide(a[d-1],a[d]));
    if(d==2) {
        h=divide(h,integer(2));
        w=simple(sub(mul(h,h),divide(a[0],a[2])));
    }
    scratch_release(mem);
    if(!d) return true;
    if(!w || !isint(w,0)) return record(p,h,w,m);
    return record(p,h,0,2*m);
}

/* c/(k+h)^r contributes c(log N-psi(lo+h)) for r=1,
   or c*(-1)^r psi(r-1,lo+h)/(r-1)! for higher powers. */
static E valid_shift(E t);
static bool exponent(Balance *p,E f,E c) {
    tick();
    E u=left(f),v=right(f);
    int k=op(f);
    if(k==NUM) {
        E v=mul(c,f);
        if(op(v)!=NUM) return false;
        p->trend=add(p->trend,v);
        p->corr=cas_add_mul(p->corr,v,sub(O,p->lo));return true;
    }
    if(k==NEG) return exponent(p,u,neg(c));
    if(k==ADD || k==SUB) return exponent(p,u,c) && exponent(p,v,k==SUB?neg(c):c);
    if(k==MUL && !depends(v,p->x)) return exponent(p,u,mul(v,c));
    if(k==MUL && !depends(u,p->x)) return exponent(p,v,mul(u,c));
    int r=1;
    if(k==DIV && !depends(u,p->x)) {
        c=mul(c,u);
        if(op(v)==POW && whole(right(v))) {r=num(right(v));v=left(v);}
    } else if(k==POW && whole(v) && num(v)>=-32 && num(v)<0) {
        r=-num(v);v=u;
    } else return false;
    if(r<1 || r>32 || polynomial_order(v,p->x)!=1) return false;
    int mem=scratch_mark(),d;
    E *a=cas_dense_poly(v,p->x,&d);
    if(!a || d!=1 || !cas_exact_num(a[1])) return false;
    E t=simple(add(p->lo,divide(a[0],a[1])));
    c=divide(c,cas_pow_int(a[1],r));
    scratch_release(mem);
    E ok=valid_shift(t);
    if(!ok) return false;
    if(isint(ok,0)) return fail("Divide by zero");
    p->guard=mul(p->guard,ok);
    if(r==1) p->drift=add(p->drift,c);
    E h=binary(PSI720,integer(r-1),t);
    if(r>2) h=divide(h,unary(FACT,integer(r-1)));
    p->corr=cas_add_mul(p->corr,r&1?neg(c):c,h);
    return true;
}
/* Write F(k) = product (k+s)^m with sum m=0, all shifts
   congruent modulo one. For F(k)^k, move each block to the
   least shift h and cancel the common interior. Two moments remain:
   A=sum(m*s), B=sum(m*s^2)/2. Through N the result is
   prefix * exp(A*N + B + A/2) * N^(-B) * (1+O(1/N)).
   No divergent product is evaluated in isolation. */
extern int rational_factor(const E *,int,E *);
static bool weighted(Balance *p,E f,E degree,int outer) {
    if(num(p->lo)<1 || num(p->lo)>64 || polynomial_order(degree,p->x)!=1 ||
       !cas_product_simple(f,p->x)) return false;
    int mem=scratch_mark(),d;
    E *line=cas_dense_poly(degree,p->x,&d);
    if(!line || d!=1 || !whole(line[1]) || !whole(line[0])) return false;
    int64_t slope=(int64_t)outer*num(line[1]),intercept=(int64_t)outer*num(line[0]);
    if(!slope || slope>32 || slope< -32 || intercept>32 || intercept< -32) return false;
    scratch_release(mem);
    QPoly u,v;
    if(!rational_parts(f,p->x,u.c,&u.d,v.c,&v.d) || u.d!=v.d ||
        !u.d || u.d>8 || u.c[u.d]!=v.c[v.d] || isint(u.c[u.d],0)) return false;
    E shift[16],h=0,a=Z,b=Z;
    int n=u.d;
    bool zero=false,nonpositive=false;
    for(int i=0;i<2*n;i++){
        tick();
        QPoly *q=i<n?&u:&v,r;
        if(rational_factor(q->c,q->d,r.c)!=1) return false;
        r.d=1;
        if(!qp_div(q,q,&r)) return false;
        E s=divide(r.c[0],r.c[1]);
        if(op(s)!=NUM || fabs(scalar(s))>32) return false;
        if(scalar(s)<=-num(p->lo)) {
            nonpositive=true;
            if(whole(s)) {
                int64_t z=intercept-slope*num(s);
                if(i>=n || outer<0 || z<0) return fail("Divide by zero");
                if(z>0) zero=true;
            }
        }
        if(!h || scalar(s)<scalar(h)) h=s;
        shift[i]=s;
        int m=i<n?(int)slope:-(int)slope;
        a=add(a,cas_scale(m,s));b=add(b,cas_scale(m,mul(s,s)));

    }
    if(zero) {p->lead=Z;return true;}
    if(nonpositive || !whole(a) || op(b)!=NUM) return false;
    if(intercept) for(int i=0;i<2*n;i++)
        if(!record(p,shift[i],0,i<n?(int)intercept:-(int)intercept)) return false;
    b=divide(b,integer(2));
    E base=add(p->lo,h);
    for(int i=0;i<2*n;i++){
        E g=sub(shift[i],h);
        if(!whole(g) || num(g)>24 || num(g)<0) return false;
        int m=i<n?(int)slope:-(int)slope;
        for(int j=0;j<num(g);j++) {
            tick();
            int r=m*(num(g)-j-num(p->lo));
            if(!r) continue;
            E t=add(base,integer(j));
            if(isint(t,1)) continue;
            E value=cas_pow_int(t,r);
            if(op(value)==REAL) value=node(POW,t,integer(r));
            p->pref=mul(p->pref,value);
        }
    }
    if(!isint(a,0)) {
        E c=divide(unary(GAMMA_FN,base),unary(SQRT,cas_scale(2,cas_pi())));
        p->pref=mul(p->pref,power(c,a));
        p->trend=add(p->trend,a);
    }
    p->drift=sub(p->drift,b);
    p->corr=add(p->corr,add(b,divide(a,integer(2))));
    return !contains_kind(p->pref,REAL);
}
static bool collect(Balance *p,E f,int m) {
    tick();
    E u=left(f),v=right(f);
    int k=op(f);
    if(k==NEG) return scale(p,integer(-1),m) && collect(p,u,m);
    if(k==MUL) return collect(p,u,m) && collect(p,v,m);
    if(k==DIV) return m>0 && collect(p,v,-m) && collect(p,u,m);
    if(k==EULER) return exponent(p,O,integer(m));
    if(k==EXP) return exponent(p,u,integer(m));
    if(k==POW && depends(v,p->x)) return weighted(p,u,v,m);
    if(k==POW && whole(v) && num(v)) {
        int64_t d=(int64_t)m*num(v);
        if(d>MAX_MULT || d< -MAX_MULT || (num(v)<0 && m<0)) return false;
        return collect(p,u,(int)d);
    }
    if((k==ADD || k==SUB) && m>0) {
        if(k==ADD && op(u)==DIV){E w=v;v=u;u=w;}
        if(!depends(u,p->x) && op(v)==DIV && depends(right(v),p->x)){
            E a=right(v),b=left(v);
            if(!collect(p,a,-m)) return false;
            return polynomial(p,binary(k,mul(u,a),b),m);
        }
    }
    return polynomial(p,f,m);
}

/* A nonpositive integral shift means an actual zero in the product.
   Test the denominator even if the numerator also has a zero. */
static E valid_shift(E t) {
    if(lattice(t)) return Z;
    if(!contains_kind(t,VAR)) {
        double y=numeric(t,0,0);
        if(!isfinite(y) || (y<=0 && op(t)!=NUM && fabs(y-round(y))<1e-11)) return 0;
        return O;
    }
    /* Clip at 1/2. The sine has precisely the nonpositive integers
       as zeros, and this single condition avoids duplicated branches. */
    E v=binary(MIN_FN,t,rat(1,2));
    return unary(SIN,mul(cas_pi(),v));
}
static E valid_factor(Factor a) {
    if(!a.disc) return valid_shift(a.t);
    if(numeric(a.disc,0,0)<0) return O;
    E d=unary(SQRT,binary(MAX_FN,a.disc,Z));
    E l=valid_shift(sub(a.t,d)),r=valid_shift(add(a.t,d));
    if(!l || !r) return 0;
    E y=mul(l,r);
    return contains_kind(a.disc,VAR)?binary(MAX_FN,neg(a.disc),unary(ABS,y)):y;
}
static E gamma_factor(E t) {
    if(op(t)==NUM && (scalar(t)>64 || scalar(t)<-64)) return node(GAMMA_FN,t,0);
    return unary(GAMMA_FN,t);
}
static E factor(Factor a) {
    if(!a.disc) return gamma_factor(a.t);
    E d=unary(SQRT,a.disc);
    return mul(gamma_factor(add(a.t,d)),gamma_factor(sub(a.t,d)));
}
static E evaluate(Balance *p) {
    E d=simple(p->drift);
    /* A residual below the precision of floating coefficients does
       not establish the sign of the harmonic tail. */
    if(op(d)!=NUM && !contains_kind(d,VAR)) {
        double delta=numeric(d,0,0);
        if(!isfinite(delta) || fabs(delta)<1e-13) return 0;
    }
    E lead=unary(ABS,p->lead);
    if(op(lead)!=NUM) return 0;
    int growth=p->degree?p->degree:num(lead)-den(lead);
    if(!isint(lead,0) && !isint(p->trend,0)) {
        if(op(p->trend)!=NUM || !isint(lead,1)) return 0;
        if(!p->degree) growth=num(p->trend);
    }
    if(isint(lead,0)) growth=-1;
    bool symbolic=contains_kind(d,VAR);
    bool balanced=!growth && isint(p->lead,1) && (symbolic || isint(d,0));
    E ok[2]={p->guard,O};
    E reflected=p->pref;
    /* Gamma(1+u) Gamma(1-u) = pi*u/sin(pi*u). The regular
       reciprocal has a removable singularity at u=0. */
    if(balanced && isint(d,0)) for(int i=0;i<p->n;i++){
        Factor *a=p->a+i;
        if(a->disc || a->m<=0 || !contains_kind(a->t,VAR)) continue;
        for(int j=i+1;j<p->n;j++){
            Factor *b=p->a+j;
            if(b->m!=a->m || b->disc || !isint(simple(add(a->t,b->t)),2)) continue;
            E u=simple(sub(a->t,O));
            if(op(u)==NEG) u=left(u);
            if(!isint(u,0)){
                E h=mul(cas_pi(),u);
                E v=when(EQ,u,Z,O,divide(unary(SIN,h),h));
                reflected=mul(reflected,cas_pow_int(v,a->m));
            }
            a->m=b->m=0;break;
        }
    }
    for(int side=0;side<2;side++) for(int i=0;i<p->n;i++){
        Factor a=p->a[i];
        if(!a.m || (a.m>0)!=side) continue;
        E h=valid_factor(a);
        if(!h) return 0;
        if(isint(h,0)){
            if(!side) return fail("Divide by zero");
            growth=-1;balanced=false;
        }
        ok[side]=mul(ok[side],h);
    }
    E y=BAD;
    if(balanced) {
        E top=mul(reflected,unary(EXP,simple(p->corr))),bot=O;
        for(int i=0;i<p->n;i++){
            Factor *a=p->a+i;
            if(!a->m || a->disc) continue;
            for(int j=i+1;j<p->n;j++){
                Factor *b=p->a+j;
                if(a->m!=-b->m || b->disc) continue;
                E g=simple(sub(a->t,b->t));
                if(!whole(g) || num(g)<-5 || num(g)>5) continue;
                E v=num(g)<0?a->t:b->t;
                int m=num(g)<0?-a->m:a->m;
                for(int l=0;l<(num(g)<0?-num(g):num(g));l++){
                    E z=add(v,integer(l));
                    if(m>0) bot=mul(bot,cas_pow_int(z,m));
                    else top=mul(top,cas_pow_int(z,-m));
                }
                a->m=b->m=0;break;
            }
        }
        for(int i=0;i<p->n;i++){
            Factor a=p->a[i];
            int m=a.m;
            for(int j=i+1;j<p->n;j++) if(a.t==p->a[j].t && a.disc==p->a[j].disc) {
                m+=p->a[j].m;p->a[j].m=0;
            }
            if(!m) continue;
            E v=factor(a);
            if(m>0) bot=mul(bot,cas_pow_int(v,m));
            else top=mul(top,cas_pow_int(v,-m));
        }
        y=divide(top,bot);
        if(!isint(d,0)) y=when(EQ,d,Z,y,BAD);
    }
    if(growth<0) y=Z;
    else {
        if(!growth && !isint(d,0)) y=when(LT,d,Z,Z,y);
        y=when(EQ,ok[1],Z,Z,y);
    }
    if(op(y)==DIVERGES && isint(ok[0],1)) return fail("Divergent product");
    return when(EQ,ok[0],Z,node(NO_REAL,0,0),y);
}

/* Repeated doubling: sin(2t)=2 sin(t) cos(t), and likewise for sinh.
   The argument has already been converted to radians by the parser. */
static bool dyadic(E f,E x,int sign) {
    tick();
    int k=op(f);
    E u=left(f),v=right(f);
    if(k==NEG) return dyadic(u,x,sign);
    if(k==MUL || k==DIV) {
        if(!depends(v,x)) return dyadic(u,x,sign);
        return !depends(u,x) && dyadic(v,x,k==MUL?sign:-sign);
    }
    if(k!=POW || polynomial_order(v,x)!=1) return false;
    if(isint(u,2)) sign=-sign;
    else if(u!=rat(1,2)) return false;
    int d,mem=scratch_mark();
    E *a=cas_dense_poly(v,x,&d);
    bool match=a && d==1 && isint(a[1],sign);
    scratch_release(mem);
    return match;
}
static E doubling(E f,E x,E lo) {
    int k=op(f);
    if((k!=COS && k!=COSH) || !dyadic(left(f),x,1)) return 0;
    E t=mul(integer(2),subst(left(f),x,lo));
    if(isint(t,0) || (op(t)==REAL && !scalar(t))) return O;
    E y=divide(unary(k==COS?SIN:SINH,t),t);
    return contains_kind(t,VAR)?when(EQ,t,Z,O,y):y;
}
/* Positive or negative real ratio, including the exceptional
   endpoints. Take the limit of the partial *products*, so a
   strictly negative infinite exponent gives zero. */
static E geometric(E f,E x,E lo) {
    E u=left(f),v=right(f);
    if(op(f)==ADD && isint(v,1)){v=u;u=O;}
    if(op(f)==ADD && isint(u,1) && op(v)==POW && !depends(left(v),x) &&
       op(right(v))==POW && isint(left(right(v)),2) && right(right(v))==x &&
       num(lo)>=0 && num(lo)<=30) {
        /* (1-q) prod(1+q^(2^j)) = 1-q^(2^(N+1)). */
        E a=left(v);
        double t=numeric(a,0,0);
        if(isfinite(t) && fabs(t)>=1)
            return t==-1 && isint(lo,0)?Z:BAD;
        E q=cas_pow_int(a,1<<num(lo));
        E y=when(LT,unary(ABS,a),O,divide(O,sub(O,q)),BAD);
        return isint(lo,0)?when(EQ,a,integer(-1),Z,y):y;
    }
    if((op(f)==POW && v==x && !depends(u,x)) || !depends(f,x)){
        E a=op(f)==POW && v==x?u:f;
        if(isint(a,0) && num(lo)<0 && depends(f,x)) return fail("Divide by zero");
        if(!contains_kind(a,VAR) && !isfinite(numeric(a,0,0))) return 0;
        E y=when(EQ,a,O,O,when(LT,unary(ABS,a),O,Z,BAD));
        return depends(f,x) && num(lo)<0?when(EQ,a,Z,node(NO_REAL,0,0),y):y;
    }
    if(op(f)!=EXP) return 0;
    int d=polynomial_order(u,x);
    if(d>=1 && d<=8) {
        int mem=scratch_mark();
        E *a=cas_dense_poly(u,x,&d);
        if(!a) return 0;
        E y=O;
        for(int j=0;j<=d;j++){
            E c=simple(a[j]);
            if(!contains_kind(c,VAR) && !isfinite(numeric(c,0,0))) return 0;
            y=when(EQ,c,Z,y,when(LT,c,Z,Z,BAD));
        }
        scratch_release(mem);
        return y;
    }
    E c=O;
    if(op(u)==NEG){c=integer(-1);u=left(u);}
    if(op(u)==MUL) {
        E a=left(u),b=right(u);
        if(depends(a,x)){E t=b;b=a;a=t;}
        if(depends(a,x)) return 0;
        c=mul(c,a);u=b;
    }
    bool inverse=op(u)==DIV && !depends(left(u),x);
    if(inverse){c=mul(c,left(u));u=right(u);}
    if(op(u)!=POW || depends(left(u),x) || polynomial_order(right(u),x)!=1) return 0;
    E r=left(u),e=right(u);
    int mem=scratch_mark();
    E *line=cas_dense_poly(e,x,&d);
    if(!line || d!=1 || !whole(line[0]) || !whole(line[1]) ||
       !num(line[1]) || num(line[1])>128 || num(line[1])< -128 ||
       num(line[0])>128 || num(line[0])< -128) return 0;
    int slope=num(line[1]),shift=num(line[0]);
    scratch_release(mem);
    bool pole=inverse || slope<0 || (int64_t)slope*num(lo)+shift<0;
    E base=r;
    if(isint(r,0)) return pole?fail("Divide by zero"):
        ((int64_t)slope*num(lo)+shift==0?unary(EXP,c):O);
    if(inverse) r=divide(O,r);
    c=mul(c,cas_pow_int(r,shift));
    r=cas_pow_int(r,slope);
    if(isint(c,0)) return O;
    E bad=when(GE,r,O,when(LT,c,Z,Z,BAD),BAD);
    E y=bad;
    double t=numeric(r,0,0);
    if(!isfinite(t) || fabs(t)<1) {
        E s=divide(mul(c,power(r,lo)),sub(O,r));
        y=when(LT,unary(ABS,r),O,unary(EXP,s),bad);
    }
    if(contains_kind(c,VAR) && isfinite(t) && fabs(t)<1) return y;
    if(contains_kind(c,VAR)) y=when(EQ,c,Z,O,y);
    return pole?when(EQ,base,Z,node(NO_REAL,0,0),y):y;
}

E cas_product721(E f,E x,E lo) {
    if(!whole(lo) || num(lo)<-32768 || num(lo)>32768 ||
       contains_kind(f,LIST) || contains_kind(f,IMAG) || contains_kind(f,INF) ||
       contains_kind(f,PIECE)) return 0;
    E y=geometric(f,x,lo);
    if(op(y)==DIVERGES) return fail("Divergent product");
    if(y) return y;
    y=doubling(f,x,lo);
    if(y) return y;
    Balance p={.lo=lo,.x=x,.lead=O,.drift=Z,.corr=Z,.guard=O,.trend=Z,.pref=O};
    return collect(&p,f,1)?evaluate(&p):0;
}

