/* Exact inverses of translated Dickson polynomials.
   D_n(u+b/u,b) = u^n + b^n/u^n. Recover b after eliminating
   the next-to-leading coefficient, then verify EVERY coefficient
   by the consecutive-term ratio of the Dickson polynomial.
   No test of closeness is used to identify this family. */
#include "integrate.h"
#define Z integer(0)
#define O integer(1)
#define T integer(2)

typedef struct {
    int n,side;   /* side = sign of the selected real nth power */
    E h,b,c,d,amp,width,theta;
} Family;
static E sq(E a) { return mul(a,a); }
static E root(E a) { return unary(SQRT,a); }
static E mod(E a) { return num(a)<0?neg(a):a; }

static bool recognize(Family *v,const E *p,int n,bool monomials) {
    if(n<5 || n>32 || scratch_available()<4000) return false;
    if(isint(p[n-1],0) && isint(p[n-2],0)) return false;
    for(int j=0;j<=n;j++) if(op(p[j])!=NUM) return false;
    if(!cas_exact_num(p[n])) return false;
    E h=Z;
    if(!isint(p[n-1],0)) {
        extern E cas_center71(const E *,int,E **);
        E *shifted;
        h=cas_center71(p,n,&shifted);
        if(!h || op(h)!=NUM) return false;
        p=shifted;
    }
    E lead=p[n],b=divide(neg(divide(p[n-2],lead)),integer(n));
    if(op(b)!=NUM || (!monomials && isint(b,0))) return false;
    E r=lead;
    for(int j=1;j<=n/2;j++) {
        tick();
        int k=n-2*j;
        if(!isint(p[k+1],0)) return false;
        r=mul(mul(r,neg(b)),rat((k+2)*(k+1),j*(n-j)));
        if(op(r)!=NUM || (k && p[k]!=r)) return false;
    }
    E c=divide(sub((n&1)?Z:r,p[0]),lead);
    if(op(c)!=NUM) return false;
    E y=divide(c,T),w=cas_pow_int(b,n),d=sub(sq(y),w);
    if(op(y)!=NUM || op(w)!=NUM || !cas_exact_num(d)) return false;
    *v=(Family){.n=n,.h=h,.b=b,.c=c,.d=root(mod(d)),.side=num(c)<0?-1:1};
    if(!num(b)) {
        v->amp=power(mod(c),rat(1,n));
        v->width=v->amp;
    } else if(num(d)<0) {
        /* All n roots lie on a line. For b<0, n is even and the
           line is imaginary, since D_n(i x,b)=i^n D_n(x,-b). */
        if(num(b)<0 && (n&2)) y=neg(y);
        E arg=divide(y,root(w));
        if(!(fabs(numeric(arg,0,0))<1.-1.e-12)) return false;
        v->theta=unary(ACOS,arg);
        v->amp=cas_scale(2,root(mod(b)));
    } else {
        /* Choose the larger modulus to avoid subtraction inside
           an nth root. The smaller preimage is exactly b/u. */
        E u=power(add(mod(y),v->d),rat(1,n));
        E inverse=divide(b,u);
        v->amp=add(u,inverse);
        v->width=sub(u,inverse);
        double a=numeric(v->amp,0,0),w0=numeric(v->width,0,0);
        if(!(a>0 && w0>0 && a>1.e-9*w0 && w0>1.e-9*a)) return false;
    }
    return !contains_kind(v->amp,REAL) &&
           (!v->width || !contains_kind(v->width,REAL)) &&
           (!v->theta || !contains_kind(v->theta,REAL));
}

/* In the trigonometric case, the kth descending root has angle
   (2 ceil(k/2) pi + (-1)^k theta)/n in [0,pi]. */
static E descending(const Family *v,int k) {
    E a=cas_scale(k+(k&1),cas_pi());
    a=binary(k&1?SUB:ADD,a,v->theta);
    return mul(v->amp,unary(COS,divide(a,integer(v->n))));
}
E cas_dickson_rank71(const E *p,int n,int count,int index) {
    Family v;
    CasCheckpoint cp=cas_checkpoint();
    E y=0;
    if(recognize(&v,p,n,true)) {
        if(v.theta) {
            if(num(v.b)>0 && count==n) y=descending(&v,n-1-index);
        } else if((n&1) && count==1) y=cas_scale(v.side,v.amp);
        else if(!(n&1) && count==2 && v.side>0) y=index?v.amp:neg(v.amp);
        if(y) y=add(v.h,y);
    }
    scratch_release(cp.mem);
    return retain_expr(cp.pool,y);
}
bool cas_dickson_roots71(const E *p,int n,E *out) {
    Family v;
    CasCheckpoint cp=cas_checkpoint();
    bool ok=recognize(&v,p,n,false);
    for(int j=0;ok && j<n;j++) {
        E z;
        if(v.theta) {
            z=descending(&v,j);
            if(num(v.b)<0) z=mul(z,node(IMAG,0,0));
        } else {
            int k=2*j+(v.side<0);
            if(k==0 || k==n) z=k?neg(v.amp):v.amp;
            else {
                E a=mul(rat(k,n),cas_pi());
                E re=mul(v.amp,unary(COS,a));
                E im=mul(v.width,unary(SIN,a));
                z=add(re,mul(im,node(IMAG,0,0)));
            }
        }
        out[j]=add(v.h,z);
        ok=!contains_kind(out[j],REAL);
    }
    scratch_release(cp.mem);
    if(!ok) rewind_pool(cp.pool);
    return ok;
}

/* The derivative at a simple root z=h+u+b/u is
   n(u^n-b^n/u^n)/(u-b/u). Use it to sum the real logarithms in
   one bounded sum without storing a table of n roots. */
static E orbit_index(E t,E p) {
    for(const char *s="jknrstuvabcdfghlmopqwxyz";*s;s++) {
        E x=var(*s);
        if(!depends(t,x) && !depends(p,x) && lookup(*s)==x) return x;
    }
    return 0;
}
/* For z=h+u+b/u, expand P(z) as a symmetric Laurent polynomial.
   Its negative coefficients are determined by the positive ones.
   Multiplication by u-b/u leaves only antisymmetric pairs, so a
   high numerator costs one sine and one cosine per surviving order
   instead of an exponentially repeated complex Horner expression. */
static bool weighted(const Family *v,E p,E theta,E *re,E *im) {
    int m=length(p);
    E a[34];
    a[0]=a[1]=Z;
    for(int i=0;i<m;i++) {
        E old=Z;
        a[i+2]=Z;
        for(int k=0;k<=i;k++) {
            E prev=a[k];
            E c=mul(v->b,a[k+1]);
            c=k?add(old,c):add(nth(p,m-1-i),cas_scale(2,c));
            a[k]=cas_add_mul(c,v->h,prev);
            if(op(a[k])!=NUM) return false;
            old=prev;
        }
    }
    E r=add(divide(mod(v->c),T),v->d),x=Z,y=Z;
    for(int k=1;k<=m;k++) {
        E c=cas_sub_mul(a[k-1],v->b,a[k+1]);
        if(op(c)!=NUM) return false;
        if(isint(c,0)) continue;
        E u=power(r,rat(k,v->n)),w=divide(cas_pow_int(v->b,k),u);
        E h=cas_scale(k,theta);
        x=cas_add_mul(x,mul(c,sub(u,w)),unary(COS,h));
        y=cas_add_mul(y,mul(c,add(u,w)),unary(SIN,h));
    }
    *re=x; *im=y;
    return true;
}
static E orbit(const Family *v,E p,E t,E leading) {
    E i=orbit_index(t,p);
    if(!i) return 0;
    int n=v->n;
    E d=mul(cas_scale(n,leading),v->d);
    if(v->theta) {
        if(num(v->b)<0) return 0;
        E alt=power(integer(-1),i);
        E half=divide(cas_pi(),T);
        E angle=add(mul(cas_pi(),add(i,rat(1,2))),mul(alt,sub(v->theta,half)));
        angle=divide(angle,integer(n));
        E r=add(v->h,mul(v->amp,unary(COS,angle)));
        E a=mul(alt,unary(SIN,angle));
        E y=mul(mul(a,cas_list_poly(p,r)),cas_log_abs(sub(t,r)));
        return mul(divide(root(v->b),d),cas_finite_sum(y,i,Z,integer(n-1)));
    }
    /* In the exterior case the plus and minus radii give the
       real and imaginary semiaxes. Multiply P(z) by u-b/u as
       a complex Horner recurrence. */
    if(length(p)>12) return 0;
    int odd=v->side<0;
    E total=Z;
    for(int j=1;j>=-1;j-=2) {
        if((j>0 || !(n&1))?odd:!odd) continue;
        E r=add(v->h,cas_scale(j,v->amp));
        E a=mul(cas_scale(j,v->width),cas_list_poly(p,r));
        total=add(total,mul(a,cas_log_abs(sub(t,r))));
    }
    E angle=mul(cas_pi(),divide(add(cas_scale(2,i),integer(odd)),integer(n)));
    E co=unary(COS,angle),si=unary(SIN,angle);
    E re=add(v->h,mul(v->amp,co)),im=mul(v->width,si);
    E real,imag,x=sub(t,re);
    if(length(p)>4) {
        if(!weighted(v,p,angle,&real,&imag)) return 0;
    } else {
        E a=Z,b=Z;
        for(int k=length(p);k-->0;) {
            E h=add(nth(p,k),sub(mul(a,re),mul(b,im)));
            b=add(mul(b,re),mul(a,im));
            a=h;
        }
        E s=mul(v->width,co),u=mul(v->amp,si);
        real=sub(mul(a,s),mul(b,u));
        imag=add(mul(b,s),mul(a,u));
    }
    E l=unary(LOG,add(sq(x),sq(im)));
    E arc=sub(divide(cas_pi(),T),unary(ATAN,divide(x,im)));
    E term=add(mul(real,l),mul(cas_scale(2,imag),arc));
    E sum=cas_finite_sum(term,i,integer(!odd),integer((n-1-odd)/2));
    return divide(add(total,sum),cas_scale(2*v->side,d));
}
E cas_dickson_log71(E p,E q,E t) {
    int n=length(q)-1;
    if(n<5 || n>32 || length(p)>n || contains_kind(p,IMAG) ||
       contains_kind(p,REAL) || contains_kind(q,VAR)) return 0;
    E a[33];
    for(int j=0;j<=n;j++,q=right(q)) a[j]=left(q);
    Family v;
    CasCheckpoint cp=cas_checkpoint();
    E y=recognize(&v,a,n,false)?orbit(&v,p,t,a[n]):0;
    scratch_release(cp.mem);
    if(y && contains_kind(y,REAL)) y=0;
    return retain_expr(cp.pool,y);
}

