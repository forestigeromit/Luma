/* Real logarithmic primitives of a square-free rational function.
   Use the existing exact factorizer before radical extensions. All
   sums have the same constant as sum r log(t-z), with conjugate
   arguments continued together from the positive real half-line. */
#include "qfield.h"

extern int rational_factor(const E *,int,E *);
extern bool cas_primary_split(QPoly *,QPoly *);
extern E cas_cubic_last621(E *,int);
extern E cas_orbit621(E,E,int,E);
extern E cas_cubic_log620(E,E,E);

#define Z integer(0)
#define O integer(1)
static E sq(E x) { return cas_pow_int(x,2); }
static E half(E x) { return mul(rat(1,2),x); }
static E twice(E x) { return cas_scale(2,x); }
static E root(E x) { return unary(SQRT,x); }
static bool small(E t,int *leftover,int depth) {
    if(!t) return true;
    if(--*leftover<0 || depth>62) return false;
    int k=op(t);
    if(k==REAL || k==IMAG || k==INF || k==ALG_ROOT || k==ROOTSUM) return false;
    return k<ADD || (small(left(t),leftover,depth+1) && small(right(t),leftover,depth+1));
}

static E phase(E d,E w,int sign) {
    E v=root(sign>0?w:neg(w));
    if(isint(v,0)) return 0;
    E f=sign>0?sub(unary(ATAN,divide(d,v)),half(cas_pi())):
           half(cas_log_abs(divide(sub(d,v),add(d,v))));
    return divide(f,v);
}

/* The numerator is l*y+k and the denominator (y-h)^2+w.
   atan(...) - pi/2 is essential even for a single definite value. */
static E quadratic(E y,E h,E w,int sign,E l,E k) {
    if(!sign) return 0;
    E d=sub(y,h),a=cas_add_mul(k,l,h);
    E result=Z;
    if(!isint(l,0)) {
        E f=add(sq(d),w);
        result=mul(half(l),sign>0?unary(LOG,f):cas_log_abs(f));
    }
    if(isint(a,0)) return result;
    E value=phase(d,w,sign);
    return value?cas_add_mul(result,a,value):0;
}

static E resolvent(E p,E q,E r,int count) {
    /* For a depressed biquadratic with real y^2 roots use the
       two orbits instead. For two complex y^2 roots the factors
       have equal constant terms. */
    if(isint(q,0)) {
        if(cas_strict_sign(sub(sq(p),cas_scale(4,r)))!=-1) return 0;
        return sub(twice(root(r)),p);
    }
    E g[]={neg(sq(q)),sub(sq(p),cas_scale(4,r)),twice(p),O},part[3];
    if(op(g[0])!=NUM || op(g[1])!=NUM || op(g[2])!=NUM) return 0;
    if(rational_factor(g,3,part)==1) {
        E m=divide(neg(part[0]),part[1]);
        if(cas_strict_sign(m)>0) return m;
    }
    return cas_cubic_last621(g,count==2?1:3);
}

static E quartic(const QFrac *f,E t) {
    QPoly der;
    int count;
    if(!qp_deriv(&der,&f->q) || !qp_variation(&f->q,&der,&count) ||
       (count!=0 && count!=2 && count!=4)) return 0;
    E h=divide(f->q.c[3],integer(4)),b=f->q.c[2],c=f->q.c[1],d=f->q.c[0],hh=sq(h);
    E p=sub(b,cas_scale(6,hh)),q=cas_sub_mul(c,twice(h),sub(b,cas_scale(4,hh)));
    E r=cas_add_mul(cas_sub_mul(d,h,c),hh,sub(b,cas_scale(3,hh)));
    if(op(p)!=NUM || op(q)!=NUM || op(r)!=NUM) return 0;
    E y=add(t,h);
    /* Expand P(y-h), with coefficients still rational. */
    E a3=qp_at(&f->p,3),a2=qp_at(&f->p,2),a1=qp_at(&f->p,1);
    E H=a3,L=cas_sub_mul(a2,cas_scale(3,h),a3);
    E M=cas_add_mul(cas_sub_mul(a1,twice(h),a2),cas_scale(3,hh),a3);
    E N=qp_expr(&f->p,neg(h));
    if(op(L)!=NUM || op(M)!=NUM || op(N)!=NUM) return 0;
    if(isint(q,0) && cas_strict_sign(sub(sq(p),cas_scale(4,r)))==1) {
        return cas_orbit621(list((E[]){N,M,L,H},4),list((E[]){r,Z,p,Z,O},5),4,y);
    }
    E m=resolvent(p,q,r,count);
    if(!m) return 0;
    double mv=numeric(m,0,0);
    if(!isfinite(mv) || mv<1e-10) return 0;
    /* A=y^2+s*y+u-v and B=y^2-s*y+u+v. For the split P/A B
       write the two linear numerators as (H-/+J)y/2+(K+/-W)/2.
       Matching coefficients leaves a two by two linear system. */
    E s=root(m),u=half(add(p,m)),v=divide(q,twice(s));
    E det=cas_add_mul(sq(v),m,u);
    double dv=numeric(det,0,0);
    if(!isfinite(dv) || fabs(dv)<1e-9*(1+mv*mv+fabs(scalar(r)))) return 0;
    /* Separate the contribution of P proportional to the full
       logarithmic derivative. J is the difference of the leading
       partial numerators. Combining the phases first avoids repeating
       a long resolvent in every residue. */
    E F=sub(mul(H,u),M);
    E J=divide(cas_add_mul(mul(sub(mul(L,u),N),s),v,F),det);
    E center=half(s),w=add(half(p),mul(rat(1,4),m)),logs[2],beta[2];
    for(int j=0;j<2;j++) {
        E width=j?add(w,v):sub(w,v);
        int sign=count==2?(j?1:-1)*cas_strict_sign(q):count?-1:1;
        double width2=numeric(width,0,0);
        if(!sign || !isfinite(width2) || sign*width2<=1e-9*(1+mv+fabs(scalar(p)))) return 0;
        E z=j?sub(y,center):add(y,center);
        logs[j]=add(sq(z),width);
        beta[j]=phase(z,width,sign);
        if(!beta[j]) return 0;
    }
    E ratio=divide(logs[1],logs[0]);
    E log=count?cas_log_abs(ratio):unary(LOG,ratio);
    if(isint(H,0) && isint(L,0) && isint(M,0)) {
        E top=cas_add_mul(neg(mul(s,log)),add(m,twice(v)),beta[0]);
        top=cas_add_mul(top,sub(m,twice(v)),beta[1]);
        return mul(divide(N,cas_scale(4,det)),top);
    }
    E result=mul(J,log);
    if(!isint(H,0)) result=cas_add_mul(result,H,cas_log_abs(qp_expr(&f->q,t)));
    E term=divide(cas_sub_mul(twice(M),p,H),s);
    E common=cas_sub_mul(twice(L),s,J),off=cas_add_mul(term,divide(q,m),J);
    result=cas_add_mul(result,sub(common,off),beta[0]);
    return mul(rat(1,4),cas_add_mul(result,add(common,off),beta[1]));
}

/* Compute P/B modulo A by the extended Euclidean algorithm. Finish by
   checking the actual identity, including all leading coefficients. */
static bool separate(const QPoly *p,QFrac *a,QFrac *b) {
    QPoly f=a->q,g=b->q,u,v,w,j;
    if(!qp_divrem(&g,&f,NULL)) return false;
    qp_set(&u,Z);
    v=*p;
    if(!qp_divrem(&v,&f,NULL)) return false;
    while(g.d>0) {
        if(!qp_divrem(&f,&g,&j) || !qp_mul(&w,&j,&v) ||
           !qp_addmul(&u,&w,0,integer(-1))) return false;
        w=g;g=f;f=w;
        w=v;v=u;u=w;
    }
    if(qp_zero(&g) || !qp_scale(&v,divide(O,g.c[0])) || !qp_divrem(&v,&a->q,NULL))
        return false;
    a->p=v;
    f=*p;
    return qp_mul(&w,&v,&b->q) && qp_addmul(&f,&w,0,integer(-1)) && qp_div(&b->p,&f,&a->q);
}

static E factors(QFrac *f,E t,int depth,bool extended) {
    if(depth>7 || scratch_available()<3500) return 0;
    if(qp_zero(&f->p)) return Z;
    int n=f->q.d;
    if(n==1) return mul(f->p.c[0],cas_log_abs(add(t,f->q.c[0])));
    if(n==2) {
        E center=neg(half(f->q.c[1])),w=sub(f->q.c[0],sq(center));
        return quadratic(t,center,w,cas_strict_sign(w),qp_at(&f->p,1),f->p.c[0]);
    }
    if(depth || n==3) {
        E p=list(f->p.c,f->p.d+1),q=list(f->q.c,n+1);
        E y=cas_orbit621(p,q,n,t);
        if(!y && n==3) y=cas_cubic_log620(p,q,t);
        /* A factor of a mixed denominator may itself be a complete
           orbit or a lower-degree pullback. Its numerator is already
           the exact inverse of the cofactor modulo this factor. */
        if(!y && extended && depth && n>=5) {
            extern E cas_dickson_log71(E,E,E);
            extern E cas_orbit627(E,E,E);
            extern E cas_rad734(const QFrac *,E);
            CasCheckpoint cp=cas_checkpoint();
            y=cas_orbit627(p,q,t);
            if(!y) { cas_rewind(cp.mem,cp.pool); y=cas_dickson_log71(p,q,t); }
            if(!y) { cas_rewind(cp.mem,cp.pool); y=cas_rad734(f,t); }
            scratch_release(cp.mem);
            y=retain_expr(cp.pool,y);
        }
        if(y) return y;
    }
    QFrac *a=scratch(sizeof *a),*b=scratch(sizeof *b);
    extern bool cas_orbit_factor627(const QPoly *,QPoly *,QPoly *);
    if(n>12) {
        if(!cas_orbit_factor627(&f->q,&a->q,&b->q)) return 0;
    } else {
        a->q.d=rational_factor(f->q.c,n,a->q.c);
        if(a->q.d>0 && a->q.d<n) {
            if(!qp_scale(&a->q,divide(O,a->q.c[a->q.d])) || !qp_div(&b->q,&f->q,&a->q)) return 0;
        } else {
            if(n==4) return quartic(f,t);
            if(n<6) return 0;
            b->q=f->q;
            if(!cas_primary_split(&b->q,&a->q)) return 0;
        }
    }
    if(!separate(&f->p,a,b)) return 0;
    E u=factors(a,t,depth+1,extended);
    if(!u) return 0;
    E v=factors(b,t,depth+1,extended);
    return v?add(u,v):0;
}

static bool read(QPoly *f,E a) {
    f->d=length(a)-1;
    if(f->d<0 || f->d>ROOT_DEG) return false;
    for(int i=0;i<=f->d;i++,a=right(a)) {
        if(op(left(a))!=NUM) return false;
        f->c[i]=left(a);
    }
    while(f->d && isint(f->c[f->d],0)) f->d--;
    return true;
}
E cas_split_log621(E p,E q,E t) {
    QFrac f;
    int room=length(q)>13?1800:4500;
    if(!read(&f.p,p) || !read(&f.q,q) || f.p.d>=f.q.d ||
       !qf_reduce(&f) || f.q.d<1 || !cas_squarefree(f.q.c,f.q.d)) return 0;
    CasCheckpoint cp=cas_checkpoint();
    E y=factors(&f,t,0,false);
    if(!y && f.q.d>=6) {
        extern E cas_rad734(const QFrac *,E);
        cas_rewind(cp.mem,cp.pool);
        y=cas_rad734(&f,t);
        if(!y) { cas_rewind(cp.mem,cp.pool); y=factors(&f,t,0,true); }
    }
    return y && small(y,&room,0)?y:0;
}
