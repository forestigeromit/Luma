/* Lift real logarithmic residues through y=(t-h)^m. For monic R and
   P(u)=sum u^j P_j(u^m), u=t-h, each real root r contributes
       sum u^j P_j(r) / ((u^m-r) R'(r)).
   At most one irreducible real quadratic may remain. For m=2 split
   the remaining biquadratic over the real numbers. Fix all phases
   at +infinity as in the unexpanded logarithmic trace. */
#include "qfield.h"
extern E cas_center71(const E *,int,E **);
extern E cas_root_explicit620(E);
extern E cas_real_ring71(E,E,int,int,const E *,int,int,E,E);

#define Z integer(0)
#define O integer(1)
static E sq(E x) { return cas_pow_int(x,2); }
static E root(E x) { return unary(SQRT,x); }
static E half(E x) { return mul(rat(1,2),x); }
static E arc(E x,E w) { return sub(unary(ATAN,divide(x,w)),half(cas_pi())); }

static E line(E t,E r,int sign,E a,E b) {
    E value=Z;
    if(!isint(a,0)) {
        E k=root(sign>0?r:neg(r));
        E angle=sign>0?half(cas_log_abs(divide(sub(t,k),add(t,k)))):arc(t,k);
        value=mul(a,divide(angle,k));
    }
    return isint(b,0)?value:cas_add_mul(value,half(b),cas_log_abs(sub(sq(t),r)));
}

/* R has one remaining pair -h +/- i*gamma with modulus rho.
   The two positive numbers u,v satisfy (u+iv)^2=-h+i*gamma.
   For the even numerator L*t^2+M integrate against the two
   quadratics (t +/- u)^2+v^2 separately. The odd part needs only
   the single change of variable y=t^2. */
static E pair(E t,E h,E radius2,E *L,E *M) {
    E rho=root(radius2),u2=half(sub(rho,h)),v2=half(add(rho,h));
    double guard=1e-9*(1+numeric(rho,0,0));
    if(!(numeric(u2,0,0)>guard && numeric(v2,0,0)>guard)) return 0;
    E y=Z;
    if(!isint(L[0],0) || !isint(M[0],0)) {
        E u=root(u2),v=root(v2),p=sub(t,u),q=add(t,u);
        E k=divide(M[0],rho),a=sub(L[0],k),b=add(L[0],k);
        E log=unary(LOG,divide(add(sq(p),v2),add(sq(q),v2)));
        E phase=add(arc(p,v),arc(q,v));
        y=add(mul(divide(a,cas_scale(8,u)),log),mul(divide(b,cas_scale(4,v)),phase));
    }
    if(!isint(L[1],0) || !isint(M[1],0)) {
        E s=add(sq(t),h),d=sub(radius2,sq(h));
        E w=root(d),log=unary(LOG,add(sq(s),d));
        E b=cas_sub_mul(M[1],h,L[1]);
        y=cas_add_mul(y,mul(rat(1,4),L[1]),log);
        y=cas_add_mul(y,divide(half(b),w),arc(s,w));
    }
    return y;
}

/* If r=-h+i*w is the nonreal root of R then the two upper half
   orbits interlace. At angle theta_j=(pi(j+1/2)+(-1)^j atan(h/w))/m
   the m-th power of z is -h+(-1)^j i*w. Twice the residue times m
   is sum_k z^(k+1-m) (L_k-(-1)^j i (M_k-h L_k)/w). */
static E orbit(E t,int m,E h,E radius2,E *L,E *M) {
    E j=0;
    for(const char *s="jknrstuvabcdfghlmopqwxyz";*s;s++) {
        E i=var(*s);
        if(!depends(t,i) && lookup(*s)==i) { j=i; break; }
    }
    if(!j) return 0;
    E w2=sub(radius2,sq(h));
    if(!(numeric(w2,0,0)>1e-9*(1+numeric(radius2,0,0)))) return 0;
    E w=root(w2),alt=power(integer(-1),j),rho=power(radius2,rat(1,2*m));
    E angle=divide(cas_add_mul(mul(cas_pi(),add(j,rat(1,2))),alt,
                              unary(ATAN,divide(h,w))),integer(m));
    E a=Z,b=Z;
    for(int i=0;i<m;i++) {
        if(isint(L[i],0) && isint(M[i],0)) continue;
        int k=i+1-m;
        E phi=cas_scale(k,angle),c=unary(COS,phi),s=unary(SIN,phi);
        E q=divide(mul(alt,cas_sub_mul(M[i],h,L[i])),w);
        E weight=power(radius2,rat(k,2*m));
        a=cas_add_mul(a,weight,cas_add_mul(mul(L[i],c),q,s));
        b=cas_add_mul(b,weight,cas_sub_mul(mul(L[i],s),q,c));
    }
    E x=sub(t,mul(rho,unary(COS,angle))),v=mul(rho,unary(SIN,angle));
    E term=cas_sub_mul(mul(a,unary(LOG,add(sq(x),sq(v)))),cas_scale(2,b),arc(x,v));
    return divide(cas_finite_sum(term,j,Z,integer(m-1)),integer(2*m));
}

/* Reciprocal chart Q=t^d R(t+b/t). At a pole z with z+b/z=r
   the residue numerator is z^(1-d) P(z) modulo z^2-r*z+b.
   Reduce positive and negative powers separately. The logarithms
   use the monic quadratic in t, so no artificial ln|t| appears. */
static E reciprocal(const QPoly *p,int d,E t,E b,E arc_root,E r) {
    extern int risch_cut_compare(E,E);
    int sign=1;
    if(num(b)>0) {
        E w=root(cas_scale(4,b));
        int lo=risch_cut_compare(arc_root,neg(w)),hi=risch_cut_compare(arc_root,w);
        if(!lo || !hi || lo==2 || hi==2) return 0;
        if(lo>0 && hi<0) sign=-1;
    }
    E a=Z,c=Z;
    for(int i=0;i<d-1;i++) {
        E next=divide(neg(add(c,qp_at(p,i))),b);
        c=cas_sub_mul(a,r,next);
        a=next;
    }
    E u=Z,v=Z;
    for(int i=p->d;i>=d-1;i--) {
        E next=cas_add_mul(v,r,u);
        v=cas_sub_mul(p->c[i],b,u);
        u=next;
    }
    a=add(a,u);
    E h=half(r),width=sub(sq(h),b);
    if(!(sign*numeric(width,0,0)>1e-8*(1+fabs(scalar(b))))) return 0;
    return line(sub(t,h),width,sign,cas_add_mul(add(c,v),a,h),a);
}

/* Numerical checks only reject ill-conditioned printed formulas.
   Existence, rank and sign come from the exact isolating intervals. */
static E lift(const QPoly *p,const QPoly *r,E t,int m,E reciprocal_b) {
    QPoly q=*r,d;
    E roots[ROOT_DEG];
    int n=cas_isolate_simple(&q,roots),k=r->d;
    bool has_pair=k-n==2;
    if(n<1 || (n!=k && !(m>=2 && has_pair)) || !qp_deriv(&d,r)) return 0;
    E common=O,y=Z,h=r->c[k-1],radius2=k%2?neg(r->c[0]):r->c[0];
    /* In the y variable, start from the 1/y and 1/y^2 coefficients
       of P_i/R at infinity. Remove each real partial fraction. The
       remaining coefficients determine (L_i*y+M_i)/(y^2+2h*y+rho^2).
       Keep a common R'(r) outside when only one real root occurs. */
    E L[ROOT_DEG/3],M[ROOT_DEG/3];
    if(has_pair) for(int i=0;i<m;i++) {
        L[i]=qp_at(p,m*(k-1)+i);
        M[i]=cas_sub_mul(qp_at(p,m*(k-2)+i),h,L[i]);
    }
    for(int j=0;j<n;j++) {
        tick();
        E isolated=roots[j];
        int sign=op(isolated)==ALG_ROOT?cas_root_order(isolated,Z):cas_strict_sign(isolated);
        if(!reciprocal_b && sign!=1 && sign!=-1) return 0;
        E z=op(isolated)==ALG_ROOT?cas_root_explicit620(isolated):isolated;
        if(!z || op(z)==ALG_ROOT) return 0;
        double x=numeric(z,0,0);
        if(!isfinite(x) || (!reciprocal_b && sign*x<=1e-9)) return 0;
        E slope=qp_expr(&d,z);
        double w=fabs(numeric(slope,0,0)),b=0;
        for(int i=d.d;i>=0;i--) b=b*fabs(x)+fabs(scalar(d.c[i]));
        if(!(w>1e-8*(1+b))) return 0;
        E value;
        if(reciprocal_b) {
            value=reciprocal(p,k,t,reciprocal_b,isolated,z);
            if(!value) return 0;
            value=divide(value,slope);
        } else {
            E a[ROOT_DEG/3];
            for(int i=0;i<m;i++) a[i]=Z;
            for(int i=p->d;i>=0;i--)
                a[i%m]=cas_add_mul(p->c[i],z,a[i%m]);
            value=m==2?line(t,z,sign,a[0],a[1]):cas_real_ring71(t,z,sign,m,a,m,0,0,0);
            if(!value) return 0;
            if(has_pair && n==1) common=slope;
            else value=divide(value,slope);
            if(has_pair) {
                h=add(h,z);
                radius2=divide(radius2,z);
                for(int i=0;i<m;i++) {
                    E residue=n==1?a[i]:divide(a[i],slope);
                    if(n==1) { L[i]=mul(slope,L[i]); M[i]=mul(slope,M[i]); }
                    L[i]=sub(L[i],residue);
                    M[i]=cas_sub_mul(M[i],z,residue);
                }
            }
        }
        y=add(y,value);
    }
    if(has_pair) {
        for(int i=0;i<m;i++) M[i]=cas_add_mul(M[i],h,L[i]);
        E v=m==2?pair(t,half(h),radius2,L,M):orbit(t,m,half(h),radius2,L,M);
        if(!v) return 0;
        y=divide(add(y,v),common);
    }
    return y;
}

/* Translation may be necessary before the involution
   t -> b/t becomes visible. The outer trace uses a monic shift,
   so it introduces neither a pole nor a logarithmic constant. */
static E reciprocal_lift(const QPoly *p,const E *c,int n,E t) {
    QPoly r;
    if(n%2==0 && n<=12) {
        extern E cas_reciprocal730(const E *,int,E *);
        CasCheckpoint cp=cas_checkpoint();
        r.d=n/2;
        E b=cas_reciprocal730(c,r.d,r.c);
        if(cas_exact_num(b)) {
            bool exact=true;
            for(int i=0;i<=r.d;i++) if(op(r.c[i])!=NUM) exact=false;
            E u=exact?lift(p,&r,t,0,b):0;
            if(u) return u;
        }
        cas_rewind(cp.mem,cp.pool);
    }
    return 0;
}

E cas_rad734(const QFrac *f,E t) {
    int n=f->q.d;
    if(n<6 || n>ROOT_DEG || !isint(f->q.c[n],1) || scratch_available()<7200) return 0;
    QPoly p=f->p,r;
    const E *c=f->q.c;
    E y=reciprocal_lift(&p,c,n,t);
    if(y) return y;
    if(!isint(c[n-1],0)) {
        E *v,h=cas_center71(c,n,&v);
        if(!h || op(h)!=NUM) return 0;
        c=v; t=sub(t,h);
        for(int i=1;i<=p.d;i++) for(int j=p.d-1;j>=i-1;j--)
            if(op(p.c[j]=cas_add_mul(p.c[j],h,p.c[j+1]))!=NUM) return 0;
        y=reciprocal_lift(&p,c,n,t);
        if(y) return y;
    }
    if(!cas_exact_num(c[0])) return 0;
    for(int d=3;d<=4;d++) {
        if(n%d) continue;
        int m=n/d;
        r.d=d;
        bool ok=true;
        for(int i=0;i<=n;i++) {
            if(i%m) {
                if(!isint(c[i],0)) { ok=false; break; }
            } else if(op(r.c[i/m]=c[i])!=NUM) return 0;
        }
        if(ok) return lift(&p,&r,t,m,0);
    }
    return 0;
}
