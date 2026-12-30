/* Two local reductions for algebraic differentials. */
#include "qfield.h"
#define Z integer(0)
#define O integer(1)

static E exponent(E f) {
    if(op(f)==SQRT) return rat(1,2);
    return op(f)==POW && cas_exact_den(right(f))>1?right(f):0;
}
static E unscale(E f) {
    while(op(f)==NEG || (op(f)==MUL && cas_exact_num(left(f))) ||
          ((op(f)==MUL || op(f)==DIV) && cas_exact_num(right(f))))
        f=op(f)==MUL && cas_exact_num(left(f))?right(f):left(f);
    return f;
}
static E affine(E f,E x,QPoly *l) {
    f=unscale(f);
    E e=exponent(f);
    if(!e || den(e)>512 || polynomial_order(left(f),x)!=1) return 0;
    QFrac v;
    if(!qf_read(left(f),x,&v) || v.p.d!=1 || v.q.d || !isint(v.q.c[0],1)) return 0;
    *l=v.p;
    return e;
}
static int gcd(int a,int b) {
    while(b) { int t=a%b; a=b; b=t; }
    return a;
}
/* Distinct affine factors have disjoint simple zeros. Rotating either
   radical independently projects an elementary differential onto each
   character. For (a U^p + b V^q)^k, the j-th term has a unique character
   if neither j nor k-j reaches lcm(den(p),den(q)). The substitution z=U
   then gives a binomial differential, non-elementary by Chebyshev iff
   jp, (k-j)q, and their sum are all nonintegral. */
static bool projected(E f,E x) {
    f=unscale(f);
    int k=2;
    if(op(f)==POW && cas_exact_den(right(f))==1) {
        k=num(right(f)); f=left(f);
        if(k<2 || k>512 || (op(f)!=ADD && op(f)!=SUB)) return false;
    } else if(op(f)!=MUL) return false;
    QPoly u,v;
    E a=affine(left(f),x,&u),b=affine(right(f),x,&v);
    if(!a || !b || !cas_exact_num(sub(mul(u.c[0],v.c[1]),mul(u.c[1],v.c[0]))))
        return false;
    int m=den(a),n=den(b);
    const QPoly *q[2];
    int count=0;
    if(!(m&1)) q[count++]=&u;
    if(!(n&1)) q[count++]=&v;
    if(count && qp_common_interval(q,count)!=1) return false;
    int period=m/gcd(m,n)*n;
    for(int j=1;j<k && j<period;j++) {
        tick();
        if(k-j>=period || !(j%m) || !((k-j)%n)) continue;
        int64_t t=(int64_t)j*num(a)*n+(int64_t)(k-j)*num(b)*m;
        if(t%(m*n)) return true;
    }
    return false;
}

/* Only polynomial dependence on the real parameters is admitted.
   Dynamic coefficient vectors are independent of QPoly's fixed width. */
typedef struct { E p[QF_DIM]; int n,budget; } Params;
static bool allowed(E f,E x,Params *t) {
    if(--t->budget<0) return false;
    if(f==x || op(f)==NUM) return true;
    if(op(f)==VAR || op(f)==PI || op(f)==EULER) {
        for(int i=0;i<t->n;i++) if(t->p[i]==f) return true;
        if(t->n==QF_DIM) return false;
        t->p[t->n++]=f;
        return true;
    }
    if(op(f)<ADD || op(f)>NEG) return false;
    if(op(f)==POW && (cas_exact_den(right(f))!=1 || num(right(f))<1 ||
       (left(f)!=x && num(right(f))>ROOT_DEG))) return false;
    if(op(f)==DIV && !cas_exact_num(right(f))) return false;
    return allowed(left(f),x,t) && (op(f)==NEG || allowed(right(f),x,t));
}
static E exact_div(E a,E b,const Params *t) {
    if(!a || !b || isint(b,0)) return 0;
    if(op(a)==NUM && op(b)==NUM) {
        E y=divide(a,b);
        return op(y)==NUM?y:0;
    }
    if(!t->n || scratch_available()<3600) return 0;
    return qf_param_div626(a,b,t->p,t->n);
}
static E reduce(E a,const Params *t) {
    if(op(a)==NUM) return a;
    return exact_div(a,O,t);
}
static bool squarefree(E *p,int d) {
    if(d>ROOT_DEG) return false;
    /* A real cubic with strictly monotone, nowhere stationary graph
       has no repeated real zero. A repeated conjugate pair needs degree
       at least four. The constant term is completely unrestricted. */
    if(d==3 && op(p[1])==NUM && op(p[2])==NUM &&
       cas_exact_num(sub(cas_scale(3,mul(p[1],p[3])),mul(p[2],p[2])))>0)
        return true;
    QPoly u,v,g;
    u.d=d;
    for(int i=0;i<=d;i++) if(op(u.c[i]=p[i])!=NUM) return false;
    return qp_deriv(&v,&u) && qp_gcd(&g,&u,&v) && !g.d;
}
static E difference(E b,E a) {
    if(op(b)==DIV && op(a)==DIV && right(b)==right(a))
        return divide(sub(left(b),left(a)),right(b));
    return sub(b,a);
}

/* G P^s is a local primitive. To use it at finite endpoints, find a
   common minimum of the nonconstant monomials of P. If P touches zero
   there, integrate the two arcs separately. In particular x/sqrt(x^2)
   has a jump of 2 even though it has a finite limit on either side. */
typedef struct {
    E u,s,g,*p,*b;
    int d,n;
} Domain;

static E edge_value(const Domain *z,E x,E at,E lo,E hi,E f,int m) {
    E c,leading;
    int k=0;
    if(isint(at,0)) {
        while(k<=z->n && isint(z->b[k],0)) k++;
        if(k>z->n) return Z;
        c=z->b[k];
        leading=z->p[m];
        if(isint(hi,0) && (m&1))
            leading=neg(leading);
    } else {
        if(m!=1) return 0;
        c=subst(z->g,x,at);
        if(isint(c,0)) {
            if(num(z->s)<=-den(z->s)) return 0;
            k=1;
        }
        leading=0;
    }
    int order=k*den(z->s)+m*num(z->s);
    if(order<0) return cas_strict_sign(c)?node(DIVERGES,0,0):0;
    E l=Z,r=Z;
    if(!order) {
        if(!leading || cas_strict_sign(leading)!=1) return 0;
        r=divide(c,power(leading,neg(z->s)));
        l=(k&1)?neg(r):r;
    }
    if(at==lo) return difference(subst(f,x,hi),r);
    if(at==hi) return difference(l,subst(f,x,lo));
    return sub(difference(subst(f,x,hi),subst(f,x,lo)),difference(r,l));
}

static E between(const Domain *z,E f,E x,E lo,E hi) {
    E s=z->s;
    bool even=!(den(s)&1);
    if(!even && num(s)>0) return difference(subst(f,x,hi),subst(f,x,lo));
    /* An odd root with a negative total exponent requires a separate
       analysis of interior poles when the minimum can be negative. */
    bool crosses=num(lo)<0 && num(hi)>0;
    int direction=0,m=0;
    for(int i=1;i<=z->d;i++) if(!isint(z->p[i],0)) {
        int sign=cas_strict_sign(z->p[i]);
        if(!sign) return 0;
        if(crosses && ((i&1) || sign<0)) return 0;
        if(num(hi)<=0 && !(i&1)) sign=-sign;
        if(direction && direction!=sign) return 0;
        direction=sign;
        if(!m) m=i;
    }
    if(!direction) return 0;
    E at=crosses?Z:direction>0?lo:hi;
    E min=subst(z->u,x,at);
    if(contains_kind(min,REAL)) return 0;
    int sign=cas_strict_sign(min);
    if(!even && sign!=1 && !isint(min,0)) return 0;
    if(sign<0) return node(NO_REAL,0,0);
    E no=node(NO_REAL,0,0);
    if(num(s)<0 && sign!=1) {
        E special=edge_value(z,x,at,lo,hi,f,isint(at,0)?m:1);
        if(!special || isint(min,0)) return special;
        E regular=difference(subst(f,x,hi),subst(f,x,lo));
        return piece(node(LT,min,Z),no,piece(node(EQ,min,Z),special,regular));
    }
    E regular=difference(subst(f,x,hi),subst(f,x,lo));
    return sign==1 || !even || isint(min,0)?regular:piece(node(LT,min,Z),no,regular);
}

/* Solve P G' + s P' G = R for a polynomial G. Column i has top
   coefficient (i+d*s) P_d in row i+d-1. If that vanishes, use one
   extra column v for the undetermined coefficient of x^(-d*s).
   Thus the answer may have higher degree than deg(R)-d+1.
   Store solved coefficients in the dead rows. A product of powers
   is never split, preserving the real branch of the original P. */
static bool eliminate(E *b,int n,const E *p,int d,E s,const Params *t,
                      int h,bool *obstructed) {
    E *v=h<0?NULL:scratch_try((n+1)*sizeof(E));
    if(h>=0 && !v) return false;
    if(v) for(int i=0;i<=n;i++) v[i]=Z;
    for(int j=n;j>=d-1;j--) {
        tick();
        int i=j-d+1;
        if(i==h) {
            /* No polynomial derivative can remove this term. A
               logarithm might do so, hence no obstruction here. */
            if(!isint(b[j],0)) return false;
            v[j]=O;
        } else {
            if(isint(b[j],0) && (!v || isint(v[j],0))) continue;
            E lead=mul(p[d],add(integer(i),cas_scale(d,s)));
            if(!(b[j]=exact_div(b[j],lead,t))) return false;
            if(v && !(v[j]=exact_div(v[j],lead,t))) return false;
        }
        for(int l=0;l<d;l++) if((i || l) && !isint(p[l],0)) {
            int pos=i+l-1;
            if(scratch_available()<2700) return false;
            int save=mark();
            E weight=mul(p[l],add(integer(i),cas_scale(l,s)));
            if(!isint(b[j],0)) {
                E c=reduce(cas_sub_mul(b[pos],weight,b[j]),t);
                if(!c) return false;
                b[pos]=c;
            }
            if(v && !isint(v[j],0)) {
                E c=reduce(cas_sub_mul(v[pos],weight,v[j]),t);
                if(!c) return false;
                v[pos]=c;
            }
            if(!v) b[pos]=retain_expr(save,b[pos]);
        }
    }
    E k=0;
    for(int i=0;i<d-1 && i<=n;i++) {
        if(v && !isint(v[i],0)) {
            if(!k) k=exact_div(neg(b[i]),v[i],t);
            if(!k) return false;
            E c=reduce(cas_add_mul(b[i],k,v[i]),t);
            if(!c || !isint(c,0)) return false;
        } else if(!isint(b[i],0)) {
            if(h<0 && cas_exact_num(b[i])) *obstructed=true;
            if(!v) continue;
            return false;
        }
    }
    if(k && !isint(k,0)) {
        for(int j=d-1;j<=n;j++) if(!isint(v[j],0)) {
            E c=reduce(cas_add_mul(b[j],k,v[j]),t);
            if(!c) return false;
            b[j]=c;
        }
    }
    for(int i=0;i<d-1 && i<=n;i++)
        if(!isint(b[i],0) && (!v || isint(v[i],0))) return false;
    return true;
}

/* Use a shallow addition tree even for a dense polynomial. */
static E polynomial(const E *a,int i,int n,E x) {
    tick();
    if(n-i>12) {
        int m=i+(n-i)/2;
        E l=polynomial(a,i,m,x);
        return add(l,polynomial(a,m,n,x));
    }
    E r=Z;
    for(;i<n;i++) if(!isint(a[i],0)) r=cas_add_mul(r,a[i],cas_pow_int(x,i));
    return r;
}

/* For P square-free and deg(P)*a nonintegral, R P^a dx has no
   residues. At a simple root the local powers in the differential
   are num(a)-1 mod den(a), even for a < -1. At infinity the same
   argument uses -deg(P)*a. By Liouville and trace all logarithmic
   terms can then be eliminated. A primitive in the corresponding
   character is B P^a. A pole of B away from P is impossible and at
   a simple root ord(B)+a cannot vanish. Hence ord(B)>=1 there and
   G=B/P is polynomial. Only a nonzero rational residual at every
   parameter value can certify obstruction. */
static E differential(E f,E x,bool *proved,Domain *out) {
    E h=f,r=O;
    if(op(f)==DIV) { h=right(f);r=left(f); }
    if(op(f)==MUL) {
        h=left(f);r=right(f);
        if(!exponent(h)) { h=right(f); r=left(f); }
    }
    E a=exponent(h);
    if(!a || den(a)>512 || num(a)<-10000 || num(a)>10000) return 0;
    if(op(f)==DIV) a=neg(a);
    E u=left(h),s=add(a,O);
    int d=polynomial_order(u,x),n=polynomial_order(r,x);
    Params t={.budget=144};
    size_t limit=scratch_available()/32;
    if(d<2 || n<0 || (size_t)d+n>limit || !allowed(u,x,&t) || !allowed(r,x,&t))
        return 0;
    E *p=cas_dense_poly(u,x,&d),*b=cas_dense_poly(r,x,&n);
    if(d<2 || scratch_available()<4300) return 0;
    for(int i=0;i<=d;i++) if(!(p[i]=reduce(p[i],&t))) return 0;
    for(int i=0;i<=n;i++) if(!(b[i]=reduce(b[i],&t))) return 0;
    if(isint(p[d],0) || (!(d&1) && !(den(a)&1) && cas_exact_num(p[d])<0))
        return 0;
    int free_index=-1;
    if(num(s)<0 && !(d%den(s))) {
        free_index=-(d/den(s))*num(s);
        int top=free_index+d-1;
        if((size_t)top>limit) return 0;
        if(top>n) {
            E *w=scratch_try((top+1)*sizeof(E));
            if(!w) return 0;
            memcpy(w,b,(n+1)*sizeof(E));
            for(int i=n+1;i<=top;i++) w[i]=Z;
            n=top;b=w;
        }
    }
    bool obstruction=false;
    if(!eliminate(b,n,p,d,s,&t,free_index,&obstruction)) {
        if(obstruction && d%den(a) && cas_exact_num(p[d]) && squarefree(p,d))
            *proved=true;
        return 0;
    }
    E y=n<d-1?Z:polynomial(b+d-1,0,n-d+2,x);
    if(out && n>=d-1) *out=(Domain){u,s,y,p,b+d-1,d,n-d+1};
    return num(s)>0?mul(y,power(u,s)):divide(y,power(u,neg(s)));
}
E risch_rad625(E f,E x,bool *proved) {
    if(scratch_available()<7200 || op(x)!=VAR ||
       (op(f)!=SQRT && op(f)!=POW && op(f)!=DIV && op(f)!=MUL && op(f)!=NEG)) return 0;
    CasCheckpoint saved=cas_checkpoint();
    bool obstruction=projected(f,x);
    cas_rewind(saved.mem,saved.pool);
    if(obstruction) { *proved=true;return 0; }
    return differential(f,x,proved,NULL);
}

/* Sign certificates used only after checking polynomial syntax. */
static int nonnegative(E f) {
    tick();
    int s=cas_strict_sign(f);
    if(s) return s>0?2:0;
    if(isint(f,0)) return 1;
    if(op(f)==POW && cas_exact_den(right(f))==1 && !(num(right(f))&1)) return 1;
    if(op(f)!=ADD && op(f)!=MUL) return 0;
    int l=nonnegative(left(f)),r=nonnegative(right(f));
    if(!l || !r) return 0;
    return op(f)==ADD?(l>r?l:r):(l<r?l:r);
}
static bool all_real(const Domain *z) {
    if((den(z->s)&1) && num(z->s)>0) return true;
    if(nonnegative(z->p[0])<(num(z->s)>0?1:2)) return false;
    for(int i=1;i<=z->d;i++) if(!isint(z->p[i],0) &&
             ((i&1) || !nonnegative(z->p[i]))) return false;
    return true;
}
E cas_rad_interval626(E f,E x,E lo,E hi) {
    if(op(x)!=VAR || scratch_available()<8300 ||
       (op(f)!=MUL && op(f)!=DIV && op(f)!=SQRT && op(f)!=POW)) return 0;
    Domain z={0};
    bool proved=false;
    E y=differential(f,x,&proved,&z);
    if(!y || z.d<3 || !cas_exact_num(z.p[z.d]) || !z.g || isint(z.g,0)) return 0;
    if(!lo || !hi) {
        int sign=cas_exact_num(z.p[z.d]);
        if(!lo && (z.d&1)) sign=-sign;
        return (den(z.s)&1) || sign>0?y:0;
    }
    if(contains_kind(lo,INF) || contains_kind(hi,INF)) return 0;
    if(all_real(&z)) return difference(subst(y,x,hi),subst(y,x,lo));
    if(op(lo)!=NUM || op(hi)!=NUM) return 0;
    return between(&z,y,x,lo,hi);
}
