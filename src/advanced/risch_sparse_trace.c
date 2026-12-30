/* A sparse polynomial on the conic chart.
   v=t^2, Q=v^2-1, X=b+a v/Q, H=X^n+c X^e+d.
   rootsum(C,[[n,e,c,d],[s,a,b]],t) is the real logarithmic sum
   of residues of C(v)(1+v^2)Q^s /(Q^n H(X)) at its distinct poles.
   With a != 0 the zeros of Q are regular. A simple zero of H can
   give a multiple pole only at a critical point of X. The factors
   v and 1+v^2 cancel the possible extra order at zero and at the
   other critical points. Even if H(b)=0, the denominator loses only
   two degrees at infinity. Reserve these in the properness test. Neither the coefficient tables nor the derivative
   require space proportional to the highest exponent.
   A singleton second row [s] denotes the ordinary rational case
   t^s C(t)/H(t), without a chart or a Jacobian factor. */
#include "qfield.h"

static bool index_ok(E x) {
    return op(x)==WIDE?num64(x)>=0:cas_exact_den(x)==1 && num(x)>=0;
}
static int pw(int a,int64_t n,int p) {
    int y=1;
    while(n) {
        if(n&1) y=y*a%p;
        a=a*a%p;
        n>>=1;
    }
    return (y+p)%p;
}
static int image(E x,int p) {
    return (num(x)%p)*pw(den(x)%p,p-2,p)%p;
}
/* A repeated nonzero root z satisfies
   n z^(n-e)=-ec and (n-e)c z^e=-nd. If their powers disagree
   modulo any good prime then these equations are inconsistent over
   C. Failure to certify is inconclusive, never a negative decision. */
static bool regular(int64_t n,int64_t e,E c,E d) {
    if(isint(d,0)) return e==1 && !isint(c,0);
    if(isint(c,0)) return true;
    /* With d nonzero every zero is away from the branch at zero.
       Substitute Y=X^g first to avoid losing a sign or phase when
       comparing the two powers of a putative repeated root. */
    int64_t g=n;
    for(int64_t i=e;i;) { int64_t r=g%i; g=i; i=r; }
    n/=g; e/=g;
    for(int i=0;i<3;i++) {
        int p=(int[]){8191,10009,10007}[i];
        if(!(den(c)%p) || !(den(d)%p)) continue;
        int v=image(c,p),w=image(d,p);
        int h=(int)(n%p),j=(int)(e%p);
        int l=pw(-j*v%p,e,p),r=pw(-h*w%p,n-e,p);
        if(l*pw((h-j)*v%p,n-e,p)%p!=r*pw(h,e,p)%p) return true;
    }
    return false;
}
E cas_sparse_trace(E p,E q,E t) {
    if(op(t)==LIST || op(p)!=LIST || op(q)!=LIST || length(q)!=2) return 0;
    E h=left(q),r=nth(q,1);
    if(op(h)!=LIST || length(h)!=4 || op(r)!=LIST) return 0;
    bool plain=length(r)==1;
    if(!plain && length(r)!=3) return 0;
    E n=left(h),e=nth(h,1),c=nth(h,2),d=nth(h,3);
    E s=left(r),a=plain?0:nth(r,1),b=plain?0:nth(r,2);
    if(!index_ok(n) || !index_ok(e) || !index_ok(s) || !num64(e) ||
       num64(e)>=num64(n) || op(c)!=NUM || op(d)!=NUM ||
       (!plain && (op(b)!=NUM || op(a)!=NUM || !num(a)))) return 0;
    int l=length(p)-1;
    if(l<0 || l>ROOT_DEG || (plain?l:(l+3)/2)>=num64(n)-num64(s) ||
       (!plain && !isint(left(p),0)) || isint(nth(p,l),0)) return 0;
    for(E z=p;z;z=right(z)) if(op(left(z))!=NUM && op(left(z))!=WIDE) return 0;
    if(!regular(num64(n),num64(e),c,d)) return 0;
    return root_log_sum(p,q,t);
}
E cas_sparse_derivative(E p,E q,E t,E x) {
    E h=left(q),r=nth(q,1);
    E n=left(h),e=nth(h,1),c=nth(h,2),d=nth(h,3);
    E s=left(r);
    if(!right(r)) {
        E A=mul(power(t,s),cas_list_poly(p,t));
        E H=add(power(t,n),add(mul(c,power(t,e)),d));
        return mul(diff(t,x),divide(A,H));
    }
    E a=nth(r,1),b=nth(r,2);
    E v=power(t,integer(2)),u=power(v,integer(2)),w=sub(u,integer(1));
    E X=add(b,divide(mul(a,v),w));
    E H=add(power(X,n),add(mul(c,power(X,e)),d));
    E A=mul(add(integer(1),u),cas_list_poly(p,v));
    return mul(diff(t,x),divide(A,mul(power(w,sub(n,s)),H)));
}

typedef struct { E high,low,first,second,constant; } Sparse;
/* Accumulate signed monomials in any order without expanding X^n. */
static bool terms(E f,E x,E scale,Sparse *v) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==NEG) return terms(a,x,neg(scale),v);
    if(k==ADD || k==SUB)
        return terms(a,x,scale,v) && terms(b,x,k==ADD?scale:neg(scale),v);
    if(k==MUL && op(a)==NUM) {
        E y=mul(scale,a);
        return op(y)==NUM && terms(b,x,y,v);
    }
    if(k==NUM) {
        E y=mul(scale,f);
        return op(y)==NUM && op(v->constant=add(v->constant,y))==NUM;
    }
    E n=f==x?integer(1):k==POW && a==x && index_ok(b)?b:0;
    if(!n || !num64(n)) return false;
    if(!v->high || num64(n)>num64(v->high)) {
        if(v->low) return false;
        v->low=v->high; v->second=v->first;
        v->high=n; v->first=scale;
    } else if(n==v->high) return op(v->first=add(v->first,scale))==NUM;
    else if(!v->low) { v->low=n; v->second=scale; }
    else if(v->low==n) return op(v->second=add(v->second,scale))==NUM;
    else return false;
    return true;
}

E cas_sparse_denominator(E f,E x,E *scale) {
    Sparse v={.constant=integer(0)};
    if(!terms(f,x,integer(1),&v) || !v.high || isint(v.first,0)) return 0;
    E c=v.low?divide(v.second,v.first):integer(0),d=divide(v.constant,v.first);
    *scale=divide(integer(1),v.first);
    if(op(*scale)!=NUM || op(c)!=NUM || op(d)!=NUM) return 0;
    return list((E[]){v.high,v.low?v.low:integer(1),c,d},4);
}


/* Keep the existing low-degree output and numerical root solver.
   Do not allocate a zero-filled table larger than 1024 coefficients
   just to store a trinomial with two or three nonzero entries. */
E cas_sparse_rational(E f,E x) {
    if(op(f)!=DIV) return 0;
    E den=right(f),scale=integer(1),rows=0;
    E h=(op(den)==ADD || op(den)==SUB)?cas_sparse_denominator(den,x,&scale):0;
    int64_t degree;
    if(h) degree=num64(left(h));
    else {
        rows=cas_gap_factors(den,x,&degree);
        if(!rows) return 0;
        /* Leave pure powers and collections of small bases to the
           existing specialized rational and exponential algorithms. */
        bool high=false;
        for(E r=rows;r;r=right(r)) if(num64(nth(left(r),1))>ROOT_DEG && length(left(r))>3)
            high=true;
        if(!high) return 0;
        scale=integer(1);
    }
    if(degree<=1024) return 0;
    E a=left(f),s=integer(0),n=integer64(degree);
    if(h && a==diff(den,x)) return cas_log_abs(den);
    if(op(a)==NEG) { scale=neg(scale); a=left(a); }
    E u=op(a)==MUL && op(left(a))!=POW?right(a):op(a)==MUL?left(a):a;
    if(op(u)==POW && left(u)==x && index_ok(right(u))) {
        s=right(u);
        a=u==a?integer(1):u==left(a)?right(a):left(a);
    }
    QFrac *w=scratch_try(sizeof *w);
    if(!w || !qf_read(a,x,w) || w->q.d) return 0;
    E C=list(w->p.c,w->p.d+1);
    if(!h) return cas_gap_trace(rows,list((E[]){integer(0),s},2),C,x,x);
    if(!qp_scale(&w->p,scale)) return 0;
    if(!w->p.d && isint(nth(h,2),0) && num64(s)==num64(n)-1) {
        E k=divide(w->p.c[0],n);
        if(op(k)==REAL) k=node(DIV,w->p.c[0],n);
        return mul(k,cas_log_abs(right(f)));
    }
    E q=cons(h,cons(cons(s,0),0));
    E y=cas_sparse_trace(list(w->p.c,w->p.d+1),q,x);
    if(y) return y;
    rows=cas_gap_factors(den,x,&degree);
    return rows?cas_gap_trace(rows,list((E[]){integer(0),s},2),C,x,x):0;
}

/* L(a,z) = integral_0^1 y^(a-1)/(1+zy) dy, 0<=z<=1. Expand
   around y=1 so successive terms are at most half as large. */
static double beta_tail(double a,double z) {
    double h=z/(1+z),u=1,y=1;
    for(int j=1;j<=60;j++) {
        u*=h*j/(j+a);
        y+=u;
        if(u<1e-17) break;
    }
    return y/(a*(1+z));
}

/* For each t^(k-1)/(t^n+d) with 0<k<n the logarithmic sum
   tends to zero at +infinity. Integrate back from that endpoint.
   The substitution t^n/d reduces both tails to L. Compute the
   difference from the complete beta integral without subtracting
   almost equal quantities when k/n is small and t is near 1. */
double cas_sparse_value(E p,E q,double t) {
    extern double cas_sparse_chart_value(E,E,double);
    E h=left(q),r=nth(q,1);
    int64_t n=num64(left(h)),s=num64(left(r));
    if(right(r)) return cas_sparse_chart_value(p,q,t);
    if(!isint(nth(h,2),0) || num(nth(h,3))<=0 ||
       (t<0 && n%2) || n-s<=length(p)) return NAN;
    double u=t?n*log(fabs(t))-log(scalar(nth(h,3))):-INFINITY;
    double z=exp(-fabs(u)),y=0,norm=0;
    for(;p;p=right(p),s++) if(!isint(left(p),0)) {
        tick();
        int64_t k=s+1;
        double a=(double)k/n,b=(double)(n-k)/n;
        double pi=3.14159265358979323846,w=pi*(a<b?a:b);
        double full=pi*a/sin(w),v;
        if(u>=0) v=exp(-b*u)*beta_tail(b,z)/n;
        else {
            double extra=a<1e-4?w*w/6:full-1;
            v=(extra-expm1(a*u)+exp(a*u)*a*z*beta_tail(a+1,z))/k;
        }
        if(t<0 && (k&1)) v=2*full/k-v;
        v*=scalar(left(p))*pow(scalar(nth(h,3)),-b);
        y-=v;
        norm+=fabs(v);
    }
    return isfinite(y) && norm<=1e6*fabs(y)?y:NAN;
}
