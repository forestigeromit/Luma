/* Polynomial Risch equation for H=exp(R)*P^c*exp(b atan t).
   Keep H in its input form: converting fractional powers into logs
   would lose real branches.  Coefficients are exact expressions. */
#include "qfield.h"

extern bool risch_candidate617(E,int,int *);
extern bool risch_identity611(E,E);
extern bool risch_irrational69(E);

/* f = h g w, with h retained literally. Its logarithmic derivative
   is the derivative of r + n/d + sum c[i] log p[i] + b atan t +
   l x log x. g is polynomial. w denotes an optional unary weight. */
typedef struct {
    E x,h,g,r,p[2],c[2],t,b,w,n,d,l;
} Hyper;

static E transcendental(E f)
{
    int k=op(f);
    if(k==PI || k==EULER || (k==LOG && cas_exact_num(left(f))>0 && !isint(left(f),1)))
        return f;
    if(k<ADD || k>NEG) return 0;
    E t=transcendental(left(f));
    return t || !right(f)?t:transcendental(right(f));
}

/* A polynomial in a single transcendental cannot vanish unless all
   rational coefficients vanish. Never assume independence of two. */
static bool nonzero(E e)
{
    if(cas_strict_sign(e) || risch_irrational69(e)) return true;
    QFrac r;
    E t=transcendental(e);
    return t && qf_read(e,t,&r) && !qp_zero(&r.p);
}

static bool weight(Hyper *s,E p,E c)
{
    if(op(p)==DIV && isint(left(p),1)) return weight(s,right(p),neg(c));
    int i=s->p[0] && s->p[0]!=p;
    if(s->p[i] && s->p[i]!=p) return false;
    s->p[i]=p;
    s->c[i]=add(s->c[i],c);
    return true;
}

static bool phase(Hyper *s,E f,E scale)
{
    tick();
    E a=left(f),b=right(f),x=s->x;
    int k=op(f);
    if(k==ADD || k==SUB) return phase(s,a,scale) && phase(s,b,k==SUB?neg(scale):scale);
    if(k==NEG) return phase(s,a,neg(scale));
    if(k==MUL && !depends(a,x)) return phase(s,b,mul(scale,a));
    if((k==DIV || k==MUL) && !depends(b,x)) return phase(s,a,binary(k,scale,b));
    if(k==LOG) return weight(s,a,scale);
    if(k==MUL && ((a==x && op(b)==LOG && left(b)==x) ||
                  (b==x && op(a)==LOG && left(a)==x))) {
        s->l=add(s->l,scale);
        return true;
    }
    if(k==DIV && !s->d && polynomial_order(b,x)==1 && polynomial_order(a,x)>=0 &&
       polynomial_order(a,x)<=1) {
        s->n=mul(scale,a);
        s->d=b;
        return true;
    }
    if(k==ATAN) {
        if(s->t && s->t!=a) return false;
        s->t=a;
        s->b=add(s->b,scale);
        return true;
    }
    if(polynomial_order(f,x)<0) return false;
    s->r=cas_add_mul(s->r,f,scale);
    return true;
}

static bool split(Hyper *s,E f,bool inv)
{
    tick();
    E a=left(f),b=right(f),x=s->x,sign=integer(inv?-1:1);
    int k=op(f);
    if(!depends(f,x)) {
        s->g=binary(inv?DIV:MUL,s->g,f);
        return true;
    }
    if(k==MUL || k==DIV) return split(s,a,inv) && split(s,b,inv!=(k==DIV));
    if(k==NEG) { s->g=neg(s->g); return split(s,a,inv); }
    if(!inv && !s->w && k==TAN) { s->w=f; return true; }
    /* sec^2 and 1+tan^2 have the same double pole. */
    if(!s->w && ((inv && k==POW && isint(b,2) && op(a)==COS) ||
                 (!inv && k==ADD && isint(a,1) && op(b)==POW &&
                  isint(right(b),2) && op(left(b))==TAN))) {
        s->w=node(TAN,inv?left(a):left(left(b)),0);
        return true;
    }
    if(!inv) {
        if(polynomial_order(f,x)>=0) { s->g=mul(s->g,f); return true; }
        if((k==ADD || k==SUB) && op(b)==DIV && polynomial_order(a,x)>=0 &&
           polynomial_order(left(b),x)>=0 && polynomial_order(right(b),x)>0) {
            E d=right(b);
            return split(s,binary(k,mul(a,d),left(b)),false) && split(s,d,true);
        }
        if(!s->w && (k==LOG || k==ATAN || k==SIN || k==COS)) {
            s->w=f;
            return true;
        }
    }
    s->h=binary(inv?DIV:MUL,s->h,f);
    if(k==EXP) return phase(s,a,sign);
    if(k==POW && a==x && b==x) { s->l=add(s->l,sign); return true; }
    if(k==POW && cas_exact_num(a)>0)
        return phase(s,b,mul(sign,unary(LOG,a)));
    if(k==POW && !depends(b,x)) return weight(s,a,mul(sign,b));
    if(k==SQRT) return weight(s,a,divide(sign,integer(2)));
    return inv && weight(s,f,sign);
}

/* A rational solution of y'+(H'/H)y=G cannot have a pole at
   a regular point, or at a simple pole with residue outside Z>0.
   At each nonzero residue it must vanish. Write y=B z, where B
   is their squarefree product. Solve B z' + A z=G downwards. */
static E solve(E a,E b,E g,E x,bool *proved)
{
    int m=polynomial_order(a,x),n,d;
    if(m<0 || m>12 || polynomial_order(g,x)>12) return 0;
    E *u=cas_dense_poly(a,x,&m),*v=cas_dense_poly(b,x,&n),*r=cas_dense_poly(g,x,&d);
    if(m<n-1 || !nonzero(u[m])) return 0;
    /* Exclude cancellation of the leading term for every integer
       degree, including degrees above the search bound. */
    if(m==n-1 && !(cas_strict_sign(u[m])*cas_strict_sign(v[n])>0 ||
                   risch_irrational69(divide(u[m],v[n])))) return 0;
    E z=integer(0);
    for(int i=d-m;i>=0;i--) {
        E lead=u[m];
        if(n==m+1) lead=add(lead,cas_scale(i,v[n]));
        E c=divide(r[i+m],lead);
        z=add(mul(z,x),c);
        for(int j=0;j<m;j++) r[i+j]=cas_sub_mul(r[i+j],c,u[j]);
        if(i) for(int j=0;j<=n && j<=m;j++)
            r[i+j-1]=cas_sub_mul(r[i+j-1],cas_scale(i,c),v[j]);
    }
    bool ok=true;
    for(int i=0;i<m && i<=d;i++) {
        if(nonzero(r[i])) { *proved=true; return 0; }
        if(!risch_identity611(r[i],x)) ok=false;
    }
    return ok?z:0;
}

static E product(E f,E x,bool *proved,bool *empty)
{
    int budget=96;
    if(cas_degrees() || !risch_candidate617(f,16,&budget) || cas_sum_parameters(f,x)) return 0;
    E one=integer(1),zero=integer(0);
    Hyper s={.x=x,.h=one,.g=one,.r=zero,.c={zero,zero},.b=zero,.l=zero};
    if(!split(&s,f,false) || polynomial_order(s.r,x)>10 || polynomial_order(s.g,x)<0) return 0;
    E a=diff(s.r,x),b=one,c=s.c[0];
    int m=polynomial_order(a,x);
    if(m<0) return 0;
    E *u=cas_dense_poly(a,x,&m);
    bool trans=cas_strict_sign(u[m])!=0;
    if(!trans && (m || !isint(u[0],0))) return 0;
    /* A simple pole in R contributes a double pole in R'. Every
       rational y must vanish there to order at least two. */
    if(s.d) {
        E h=diff(s.d,x);
        if(!cas_strict_sign(h) || !nonzero(subst(s.n,x,divide(neg(subst(s.d,x,zero)),h)))) return 0;
        b=mul(s.d,s.d);
        a=add(mul(a,b),add(diff(b,x),sub(mul(diff(s.n,x),s.d),mul(s.n,h))));
        trans=true;
    }
    for(int i=0;i<2 && s.p[i];i++) {
        E p=s.p[i],c=s.c[i];
        if(isint(c,0)) continue;
        int d=polynomial_order(p,x);
        if(d<1 || d>2) return 0;
        E *v=cas_dense_poly(p,x,&d);
        if(!d || !cas_strict_sign(v[d])) return 0;
        if(d==2) {
            E disc=sub(mul(v[1],v[1]),cas_scale(4,mul(v[0],v[2])));
            if(!cas_strict_sign(disc)) return 0;
            if(cas_strict_sign(disc)<0 && cas_strict_sign(v[2])<0 &&
               (risch_irrational69(c) || cas_exact_den(c)==2)) { *empty=true; return 0; }
        }
        if(cas_exact_den(c)==1 && num(c)>0) {
            if(num(c)>10) return 0;
            E factor=power(p,c);
            s.h=divide(s.h,factor);
            s.g=mul(s.g,factor);
        } else {
            if(risch_irrational69(c)) trans=true;
            else if(!cas_exact_num(c)) return 0;
            if(b!=one && (d!=1 || !nonzero(subst(b,x,divide(neg(v[0]),v[1]))))) return 0;
            E k=op(c)==ADD && isint(left(c),-1)?right(c):
                op(c)==SUB && isint(right(c),1)?left(c):add(one,c);
            a=cas_add_mul(mul(a,p),mul(b,k),diff(p,x));
            b=mul(b,p);
        }
    }
    if(s.t) {
        if(polynomial_order(s.t,x)!=1 || !cas_strict_sign(s.b)) return 0;
        E slope=diff(s.t,x),q=add(one,cas_pow_int(s.t,2));
        if(!cas_strict_sign(slope)) return 0;
        trans=true;
        E speed=mul(slope,s.b);
        if(!isint(b,1) && risch_identity611(sub(q,b),x)) a=add(a,speed);
        else {
            if(polynomial_order(b,x)>1) return 0;
            a=cas_add_mul(mul(a,q),b,add(diff(q,x),speed));
            b=mul(b,q);
        }
    }
    E w=s.w;
    if(!isint(s.l,0)) {
        /* L=log x has no special polynomial over C(x): 1/x has no
           rational primitive. Y is thus polynomial in L, but H'/H
           raises its degree and G has degree zero in L. */
        if(!w && !depends(s.g,x) && nonzero(s.g) && nonzero(s.l)) *proved=true;
        return 0;
    }
    if(w && op(w)==TAN) {
        /* In T=exp(2 i t), the simple pole at T=-1 obstructs
           integration. For sec^2, subtract D(H tan(t)/t'):
           a simple pole remains if H'/H is nonzero constant. */
        E v=left(w);
        if(trans && !depends(s.g,x) && nonzero(s.g) &&
           ((b==one && !depends(a,x) && polynomial_order(v,x)==1 && nonzero(diff(v,x))) ||
            (b==x && op(v)==LOG && left(v)==x && isint(s.r,0) && !s.d && !s.t)))
            *proved=true;
        return 0;
    }
    if(w && (op(w)==SIN || op(w)==COS)) {
        /* For nonconstant real polynomial t the two modes H exp(±i t)
           are distinct. Their equations have coefficient A ± i B t'.
           The imaginary leading term cannot cancel a real one. */
        int d=polynomial_order(left(w),x);
        if(!s.d && !s.t && d>0 && d<=10 && !depends(s.g,x) && nonzero(s.g)) {
            E *v=cas_dense_poly(left(w),x,&d);
            if(d && nonzero(v[d]) && (d>1 || b!=one || m>0)) *proved=true;
            return 0;
        }
        if(!trans || s.p[1] || s.t || s.d || b!=x || op(left(w))!=LOG ||
           left(left(w))!=x || !isint(s.r,0) || depends(s.g,x)) return 0;
        E t=add(c,one),y=mul(t,w);
        y=op(w)==SIN?sub(y,unary(COS,left(w))):add(y,unary(SIN,left(w)));
        return divide(mul(mul(s.h,x),mul(s.g,y)),add(one,mul(t,t)));
    }
    if(!trans) return 0;
    if(w && (polynomial_order(left(w),x)!=1 || !cas_strict_sign(diff(left(w),x)))) return 0;
    E y=solve(a,b,s.g,x,proved);
    if(!w && y) {
        E h=op(s.h)==DIV && right(s.h)==b?left(s.h):mul(s.h,b);
        if(op(s.h)==MUL && op(left(s.h))==DIV && right(left(s.h))==b)
            h=mul(left(left(s.h)),right(s.h));
        return mul(h,y);
    }
    /* A log or atan weight needs the same equation at its highest
       degree. A simple pole of y B w' at a regular point of H'/H
       obstructs the next equation. */
    if(y && w && op(w)==LOG) {
        E t=left(w),root=divide(neg(subst(t,x,zero)),diff(t,x));
        if(nonzero(subst(b,x,root)) && nonzero(subst(y,x,root))) *proved=true;
    } else if(y && b==one && !depends(y,x) && cas_strict_sign(y)) *proved=true;
    return 0;
}

/* Distribute a short sum only if every mode can be integrated.
   Failure in one mode is inconclusive: modes could cancel. */
static E modes(E h,E g,E x,int *budget)
{
    if(--*budget<0) return 0;
    int k=op(g);
    if(k==ADD || k==SUB) {
        E u=modes(h,left(g),x,budget);
        if(!u) return 0;
        E v=modes(h,right(g),x,budget);
        return v?binary(k,u,v):0;
    }
    bool p=false,e=false;
    int saved=scratch_mark();
    E y=product(node(MUL,h,g),x,&p,&e);
    scratch_release(saved);
    return y;
}

E risch_hyper619(E f,E x,bool *proved,bool *empty)
{
    E y=product(f,x,proved,empty);
    if(!y && !*proved && !*empty && op(f)==MUL) {
        E a=left(f),b=right(f);
        if(op(a)==ADD || op(a)==SUB) { E t=a; a=b; b=t; }
        int budget=9;
        if((op(b)==ADD || op(b)==SUB) && contains_kind(b,EXP)) return modes(a,b,x,&budget);
    }
    return y;
}
