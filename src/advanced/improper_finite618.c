/* Finite, real improper integrals. Only take an endpoint value after
   checking convergence on each incident open interval independently. */
#include "qfield.h"
extern E cas_interval(E,E,E,E);

static E one(void) { return integer(1); }
static E zero(void) { return integer(0); }
static bool number(E a) { return op(a)==NUM || op(a)==REAL; }

/* On (0,1), integrate C x^p (1-x)^q (-log x)^s. The logarithm
   may also be at the other endpoint. Keep its real sign explicit. */
typedef struct { E c,p[2],s,u[2]; int side; } Moment;
static bool read_weight(E f,Moment *w,E d) {
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    if(den(d)>1 && k!=LOG && k!=ABS && k!=NEG && f!=w->u[0] && f!=w->u[1]) return false;
    if(k==MUL || k==DIV)
        return read_weight(a,w,d) && read_weight(b,w,k==DIV?neg(d):d);
    if(k==NUM && num(f) && den(d)==1) {
        w->c=mul(w->c,power(f,d));
        return op(w->c)==NUM;
    }
    for(int i=0;i<2;i++) {
        if(f==w->u[i]) return op(w->p[i]=add(w->p[i],d))==NUM;
        if((k==LOG && a==w->u[i]) || ((k==NEG || k==ABS) && op(a)==LOG && left(a)==w->u[i])) {
            if(w->side>=0 && w->side!=i) return false;
            w->side=i;
            if(k==LOG) {
                if(!(den(d)%2)) return false;
                if(num(d)%2) w->c=neg(w->c);
            }
            return op(w->s=add(w->s,d))==NUM;
        }
    }
    if(k==NEG && den(d)==1) {
        if(num(d)%2) w->c=neg(w->c);
        return read_weight(a,w,d);
    }
    if(k==SQRT || (k==POW && op(b)==NUM && num(b)>-32 && num(b)<32)) {
        E power=mul(d,k==SQRT?rat(1,2):b);
        return op(power)==NUM && read_weight(a,w,power);
    }
    return false;
}

/* Psi(a)-Psi(1) for positive half-integers. */
static E psi(int n) {
    E y=n%2?mul(integer(-2),unary(LOG,integer(2))):zero();
    for(int j=n-2;j>0;j-=2) y=add(y,rat(2,j));
    return y;
}

static E logarithmic(E f,E x,E lo,E hi) {
    Moment w={one(),{zero(),zero()},zero(),{x,sub(one(),x)},-1};
    if(!read_weight(f,&w,one()) || w.side<0) return 0;
    E p=add(one(),w.p[w.side]),q=add(one(),w.p[1-w.side]),s=add(one(),w.s);
    if(op(p)!=NUM || op(q)!=NUM || op(s)!=NUM) return 0;
    if(isint(q,1) && den(w.s)>1 && isint(p,0) && !w.side &&
       isint(lo,0) && numeric(hi,0,0)>0 && numeric(hi,0,0)<=1) {
        if(num(s)>=0 || numeric(hi,0,0)==1) return fail("Diverges");
        return neg(mul(w.c,divide(power(neg(unary(LOG,hi)),s),s)));
    }
    if(!isint(lo,0) || !isint(hi,1)) return 0;
    if(isint(q,1) && den(w.s)>1) {
        if(num(s)<=0 || num(p)<=0) return fail("Diverges");
        return mul(w.c,divide(unary(GAMMA_FN,s),power(p,s)));
    }
    if(!isint(w.s,1) || isint(q,1) || den(p)>2 || den(q)>2 ||
       num(p)>10 || num(q)>10) return 0;
    /* log x has a simple zero at x=1, so q=0 is a separate,
       possibly convergent, case handled by the zeta moments. */
    if(num(p)<=0 || num(q)<0) return fail("Diverges");
    if(!num(q)) return 0;
    int i=2*num(p)/den(p),j=2*num(q)/den(q);
    E beta=(i%2 && j%2)?cas_pi():(i%2 || j%2)?integer(2):one();
    for(int a=i;a>2;a-=2) beta=mul(beta,rat(a-2,a+j-2));
    for(int b=j;b>2;b-=2) beta=mul(beta,rat(b-2,(i%2?1:2)+b-2));
    return mul(w.c,mul(beta,sub(psi(i+j),psi(i))));
}

/* Primitive on each side of a zero of a linear factor. Real powers
   with odd denominators can change sign; an absolute base cannot. */
static E simple(E f,E x,E lo,E hi) {
    E c=one(),a=f;
    bool inverse=op(f)==DIV;
    if(inverse || (op(f)==MUL && !depends(left(f),x))) { c=left(f); a=right(f); }
    if(depends(c,x) || (op(a)!=POW && op(a)!=SQRT)) return 0;
    E d=op(a)==SQRT?rat(1,2):right(a),u=left(a);
    if(!number(d)) return 0;
    bool abs=op(u)==ABS;
    if(abs) u=left(u);
    if(!abs && op(d)!=REAL) return 0;
    if(op(u)==POW && cas_exact_den(right(u))==1 && num(right(u))>0 && !(num(right(u))%2)) {
        d=mul(d,right(u));
        if(!number(d)) return 0;
        u=left(u); abs=true;
    }
    QFrac r;
    if(polynomial_order(u,x)!=1 || !qf_read(u,x,&r) || r.p.d!=1 || r.q.d) return 0;
    E l=subst(u,x,lo),h=subst(u,x,hi),m=r.p.c[1];
    if(!number(l) || !number(h)) return 0;
    if(scalar(m)<0) { E t=l; l=h; h=t; m=neg(m); }
    if(scalar(l)>0 || scalar(h)<0) return 0;
    if(!abs && scalar(l)<0) return 0;
    E n=binary(inverse?SUB:ADD,one(),d);
    if(!number(n)) return 0;
    if(scalar(n)<=0) return fail("Pole in interval");
    E y=add(power(neg(l),n),power(h,n));
    return mul(c,divide(y,mul(m,n)));
}
/* If t^m=|a*x+b|, all the radicals in one rational function
   become powers of t.  Reject every unrecognised base or branch
   rather than silently replacing a signed power by its magnitude. */
typedef struct { E u,x,z,back; int sign,n; } Lift;
static E lift(E f,const Lift *v) {
    tick();
    if(f==v->u) return v->sign<0?neg(v->z):v->z;
    if(f==v->x) return v->back;
    int k=op(f);
    if(k==NUM) return f;
    E a=left(f),b=right(f);
    if(k==ABS && a==v->u) return v->z;
    if((k==POW && cas_exact_den(b)>1) || k==SQRT) {
        E d=k==SQRT?rat(1,2):b;
        if(den(d)!=v->n || num(d)>ROOT_DEG || num(d)<-ROOT_DEG) return 0;
        bool flip=false;
        if(a==v->u) {
            if(v->sign<0 && !(v->n%2)) return 0;
            flip=v->sign<0 && num(d)%2;
        } else if(op(a)!=ABS || left(a)!=v->u) return 0;
        E value=power(v->x,integer(num(d)));
        return flip?neg(value):value;
    }
    if(k<ADD || k>NEG || (k==POW && cas_exact_den(b)!=1)) return 0;
    E l=lift(a,v),r=b?lift(b,v):0;
    return l && (!b || r)?node(k,l,r):0;
}
static E anchor(E f,E x,int *n) {
    if(op(f)==SQRT || (op(f)==POW && cas_exact_den(right(f))>1)) {
        E u=left(f);
        if(op(u)==ABS) u=left(u);
        if(polynomial_order(u,x)!=1) return 0;
        *n=op(f)==SQRT?2:den(right(f)); return u;
    }
    if(op(f)!=MUL && op(f)!=DIV) return 0;
    E a=anchor(left(f),x,n);
    return a?a:anchor(right(f),x,n);
}
static E radical(E f,E x,E lo,E hi) {
    if(op(f)!=DIV || op(right(f))!=MUL || op(lo)!=NUM || op(hi)!=NUM) return 0;
    int n;
    E u=anchor(right(f),x,&n);
    QFrac p;
    if(!u || n>16 || !qf_read(u,x,&p) || p.p.d!=1 || p.q.d) return 0;
    E l=subst(u,x,lo),h=subst(u,x,hi),a=p.p.c[1],b=p.p.c[0];
    if(op(l)!=NUM || op(h)!=NUM) return 0;
    if(num(a)<0) { E t=h; h=l; l=t; }
    if(num(l)>0 || num(h)<0) return 0;
    E z=power(x,integer(n)),sum=zero();
    for(int sign=-1;sign<=1;sign+=2) {
        E end=sign<0?neg(l):h;
        if(isint(end,0)) continue;
        Lift v={u,x,z,divide(sub(sign<0?neg(z):z,b),a),sign,n};
        E g=lift(f,&v);
        if(!g || !qf_read(mul(g,power(x,integer(n-1))),x,&p)) return 0;
        if(isint(p.q.c[0],0)) return fail("Pole in interval");
        E top=power(end,rat(1,n));
        /* Use only the local rational solver. The transformed
           integrand contains neither nested roots nor abs. */
        sum=add(sum,cas_interval(qf_expr(&p,x),x,zero(),top));
    }
    return mul(divide(integer(n),unary(ABS,a)),sum);
}

/* Ratios with a simple removable zero. Use stable sinh expressions
   near zero so that subtraction of nearly equal values in exp(t)-1
   and addition in log(1+t) cannot create a spurious pole. */
static E removable(E f,E x,E lo,E hi) {
    if(op(f)!=DIV || left(f)!=x) return 0;
    double l=numeric(lo,0,0),h=numeric(hi,0,0);
    if(l>0 || h<0 || !(l<h)) return 0;
    E a=right(f),b=left(a);
    int k=op(a);
    E u=b;
    if(k==SUB && isint(right(a),1) && op(b)==EXP) u=left(b);
    else if(k==LOG && op(b)==ADD) {
        if(isint(left(b),1)) u=right(b);
        else if(isint(right(b),1)) u=left(b);
        else return 0;
    } else if(k!=SIN && k!=TAN && k!=SINH && k!=TANH) return 0;
    E scale=one();
    if(u!=x) {
        if(op(u)!=MUL || right(u)!=x || !cas_exact_num(left(u))) return 0;
        double r=scalar(left(u));
        l*=r; h*=r;
        if(r<0) { double tmp=l; l=h; h=tmp; }
        scale=mul(left(u),unary(ABS,left(u)));
    }
    if(k==SIN || k==TAN || k==SINH || k==TANH) {
        if((k==SIN || k==TAN) && (l<=-3.141592653589793 || h>=3.141592653589793))
            return fail("Pole in interval");
        f=k==TAN?divide(mul(x,unary(COS,x)),unary(SIN,x)):divide(x,unary(k,x));
    } else {
        E t=divide(x,integer(2)),s=cas_scale(2,unary(SINH,t));
        if(k==SUB) f=divide(mul(x,unary(EXP,neg(t))),s);
        else if(l>-1) {
            f=divide(mul(s,unary(EXP,cas_scale(3,t))),x);
            l=log(1+l); h=log(1+h);
        } else return 0;
    }
    if(l< -100 || h>100 || !(l<h)) return 0;
    return divide(quadrature(f,x,l,h),scale);
}

/* For Q=a*x^2+b*x+c with two simple roots, z=(2ax+b)/sqrt(D)
   gives dz/sqrt(|z^2-1|). Join asin(z) continuously to the two
   exterior logarithms; each incident branch is locally integrable. */
static E arch(E u,E d) {
    E h=sub(mul(u,u),d);
    if(op(h)!=NUM) return 0;
    E r=unary(SQRT,d);
    if(num(h)<0) return unary(ASIN,divide(u,r));
    E y=divide(cas_pi(),integer(2));
    if(num(h)>0) y=add(y,unary(LOG,add(divide(unary(ABS,u),r),divide(unary(SQRT,h),r))));
    return num(u)<0?neg(y):y;
}
static E conic(E f,E x,E lo,E hi) {
    if(op(f)!=DIV || depends(left(f),x) || op(right(f))!=SQRT) return 0;
    E v=left(right(f));
    if(op(v)!=ABS || polynomial_order(left(v),x)!=2) return 0;
    QFrac q;
    if(!qf_read(left(v),x,&q) || q.p.d!=2 || q.q.d) return 0;
    E a=q.p.c[2],b=q.p.c[1],c=q.p.c[0];
    E d=sub(mul(b,b),cas_scale(4,mul(a,c)));
    if(cas_exact_num(d)<=0) return 0;
    E l=add(cas_scale(2,mul(a,lo)),b),h=add(cas_scale(2,mul(a,hi)),b);
    if(op(l)!=NUM || op(h)!=NUM) return 0;
    E u=arch(l,d),w=arch(h,d);
    if(!u || !w) return 0;
    return mul(left(f),divide(num(a)>0?sub(w,u):sub(u,w),unary(SQRT,unary(ABS,a))));
}

/* An isolated essential singularity of x^m exp(c/x^n). Reflect the
   two sides separately. A growing exponential cannot be cancelled
   by the opposite side, even with an odd prefactor. */
static E flat(E f,E x,E lo,E hi) {
    E u=f,v=one();
    int m=0;
    if(op(f)==DIV || op(f)==MUL) {
        u=left(f); v=right(f);
        if(op(f)==MUL && op(v)==EXP) { E tmp=u; u=v; v=tmp; }
        if(v==x) m=1;
        else if(op(v)==POW && left(v)==x && cas_exact_den(right(v))==1) m=num(right(v));
        else return 0;
        if(m< -20 || m>20) return 0;
        if(op(f)==DIV) m=-m;
    }
    if(op(u)!=EXP || op(lo)!=NUM || op(hi)!=NUM || num(lo)>0 || num(hi)<0) return 0;
    QFrac q;
    if(!qf_read(left(u),x,&q) || !q.q.d || q.p.d!=0) return 0;
    E c=q.p.c[0],result=zero();
    int n=q.q.d;
    for(int i=0;i<n;i++) if(!isint(q.q.c[i],0)) return 0;
    if(!num(c)) return 0;
    if((num(hi)>0 && num(c)>0) ||
       (num(lo)<0 && ((num(c)>0) != ((n%2)!=0)))) return fail("Diverges");
    if(num(c)>0) c=neg(c);
    for(int i=0;i<2;i++) {
        E end=i?hi:neg(lo);
        if(isint(end,0)) continue;
        E start=divide(one(),end),part;
        if(m==-n-1)
            part=divide(unary(EXP,mul(c,power(start,integer(n)))),cas_scale(-n,c));
        else {
            E g=mul(power(x,integer(-m-2)),unary(EXP,mul(c,power(x,integer(n)))));
            part=cas_interval(g,x,start,node(INF,0,0));
        }
        result=binary(!i && m%2?SUB:ADD,result,part);
    }
    return result;
}

E cas_improper_finite618(E f,E x,E lo,E hi) {
    if(op(f)<ADD || cas_sum_parameters(f,x) || contains_kind(f,IMAG) || contains_kind(f,INF)) return 0;
    E v=0;
    if(contains_kind(f,LOG)) v=logarithmic(f,x,lo,hi);
    if(!v) v=simple(f,x,lo,hi);
    if(!v) v=radical(f,x,lo,hi);
    if(!v) v=conic(f,x,lo,hi);
    if(!v) v=flat(f,x,lo,hi);
    if(!v) v=removable(f,x,lo,hi);
    extern E cas_removable73(E,E,E,E);
    if(!v) v=cas_removable73(f,x,lo,hi);
    extern E cas_holes77(E,E,E,E);
    return v?v:cas_holes77(f,x,lo,hi);
}

