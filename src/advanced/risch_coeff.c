/* Parameter-field reductions. A parameter denotes a real constant with
   respect to x. Nonzero leading coefficients are generic assumptions.
   No negative certificate is inferred from specialization. */
#include "integrate.h"
extern E risch_rational_extra(E,E);
static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static E two(void) { return integer(2); }
static E sq(E e) { return power(e,two()); }
static E logabs(E e) { return cas_log_abs(e); }

static bool polynomial(E f,E x) {
    if(f==x || !depends(f,x)) return true;
    int k=op(f);
    if(k==NEG) return polynomial(left(f),x);
    if(k==DIV) return !depends(right(f),x) && polynomial(left(f),x);
    if(k==POW) {
        E p=right(f);
        return cas_exact_den(p)==1 && num(p)>0 && polynomial(left(f),x);
    }
    return (k==ADD || k==SUB || k==MUL) &&
           polynomial(left(f),x) && polynomial(right(f),x);
}
static E assemble(E *p,int n,E x) {
    E r=z();
    for(int j=n;j>=0;j--) if(!isint(p[j],0))
        r=cas_add_mul(r,p[j],cas_pow_int(x,j));
    return r;
}
static E linear_derivative(E f,E x) {
    if(!polynomial(f,x)) return 0;
    int d;
    E *p=cas_dense_poly(f,x,&d);
    return d==1 && !isint(p[1],0)?p[1]:0;
}
static bool rational_number(E f) { return op(f)==NUM || op(f)==WIDE; }
/* A polynomial coefficient RDE y'+H*y=P has no finite poles in y:
   differentiation would raise any pole above the order of the H*y
   term. At infinity deg y = deg P - deg H. Cancel the leading
   coefficient, descending until only a possible obstruction is left.
   This decision applies only to exact Q[x] times exp(Q[x]). */
static E exp_poly(E p,E t,E x,bool *proved) {
    if(op(t)!=EXP || !polynomial(p,x) || !polynomial(left(t),x)) return 0;
    int n,k;
    E *u=cas_dense_poly(left(t),x,&k);
    if(k<1) return 0;
    E *c=cas_dense_poly(p,x,&n);
    for(int i=0;i<=n;i++) if(!rational_number(c[i])) return 0;
    bool single=true;
    for(int i=1;i<=k;i++) {
        if(!rational_number(u[i])) return 0;
        if(i<k && !isint(u[i],0)) single=false;
        u[i-1]=cas_scale(i,u[i]);
        if(!rational_number(u[i-1])) return 0;
    }
    int d=k-1;
    bool monomial=single;
    for(int i=0;i<n;i++) if(!isint(c[i],0)) monomial=false;
    if(monomial && (n+1)%k) { *proved=!isint(c[n],0); return 0; }
    if(n<d) return 0;
    E *r=scratch((n-d+1)*sizeof(E));
    for(int j=n-d;j>=0;j--) {
        E y=divide(c[j+d],u[d]);
        if(!rational_number(y)) return 0;
        r[j]=y;
        if(isint(y,0)) continue;
        if(j) {
            E v=cas_scale(j,y);
            if(!rational_number(v)) return 0;
            c[j-1]=sub(c[j-1],v);
            if(!rational_number(c[j-1])) return 0;
        }
        if(!single) for(int i=0;i<d;i++) if(!isint(u[i],0)) {
            E v=mul(y,u[i]);
            if(!rational_number(v)) return 0;
            c[i+j]=sub(c[i+j],v);
            if(!rational_number(c[i+j])) return 0;
        }
    }
    for(int i=0;i<d;i++) if(!isint(c[i],0)) { *proved=true; return 0; }
    return mul(assemble(r,n-d,x),t);
}
/* If P=x^m and the phase is c*x^k plus a constant, the nonzero
   coefficients are spaced k apart. Keep factorial quotients factored
   once their products no longer fit the integer payload. */
static E exact_monomial(E p,E t,E x) {
    if(op(t)!=EXP) return 0;
    int m=p==x?1:op(p)==POW && left(p)==x && op(right(p))==NUM &&
        den(right(p))==1?num(right(p)):0;
    if(m<1 || !polynomial(left(t),x)) return 0;
    int k;
    E *u=cas_dense_poly(left(t),x,&k);
    if(!k || op(u[k])==REAL || isint(u[k],0) || ((int64_t)m+1)%k) return 0;
    if(k==1 && !rational_number(u[k])) return 0; /* common denominator below */
    for(int j=1;j<k;j++) if(!isint(u[j],0)) return 0;
    int n=(int)(((int64_t)m+1)/k-1);
    if((size_t)n>=scratch_available()/sizeof(E)) return 0;
    E *terms=scratch((n+1)*sizeof(E)),a=one();
    for(int i=0;i<=n;i++) {
        int j=n-i;
        E b=integer(k);
        if(!isint(u[k],1)) {
            E f=i?node(POW,u[k],integer(i+1)):u[k];
            b=k==1?f:node(MUL,b,f);
        }
        E w=isint(b,1)?a:node(DIV,a,b);
        if(rational_number(a) && rational_number(b)) {
            E c=divide(a,b);
            if(rational_number(c)) w=c;
        }
        if(j) {
            E v=power(x,integer(j*k));
            w=isint(w,1)?v:node(MUL,w,v);
        }
        terms[i]=w;
        if(j>1) {
            E v=integer(j);
            E next=rational_number(a)?mul(v,a):0;
            a=next && rational_number(next)?next:node(MUL,v,a);
        }
    }
    int len=n+1;
    while(len>1) {
        int count=0;
        for(int i=0;i<len;i+=2)
            terms[count++]=i+1<len?node(len==n+1?SUB:ADD,terms[i],terms[i+1]):terms[i];
        len=count;
    }
    return node(MUL,terms[0],t);
}
E risch_polynomial_exp(E f,E x,bool *proved) {
    if(op(f)!=MUL) return 0;
    E a=left(f),b=right(f);
    if(op(a)==EXP) { E tmp=a; a=b; b=tmp; }
    if(op(b)!=EXP) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E y=exp_poly(a,b,x,proved);
    if(y || *proved) return y;
    rewind_pool(saved); scratch_release(mem);
    return exact_monomial(a,b,x);
}
/* A quadratic with real constant coefficients. On each discriminant
   branch evaluate only the formulas defined on that branch. */
static E quad_base(E a,E b,E c,E x) {
    if(isint(b,0) && isint(c,1) && numeric(a,0,0)>0) {
        E r=unary(SQRT,a);
        return divide(unary(ATAN,mul(r,x)),r);
    }
    if(isint(a,1) && isint(b,0)) {
        bool minus=op(c)==NEG;
        E w=minus?left(c):c;
        if(op(w)==POW && isint(right(w),2)) {
            E t=left(w);
            if(minus) return divide(logabs(divide(sub(x,t),add(x,t))),mul(two(),t));
            return divide(unary(ATAN,divide(x,t)),t);
        }
    }
    E d=sub(mul(integer(4),mul(a,c)),sq(b)),t=add(mul(mul(two(),a),x),b);
    E repeated=divide(integer(-2),t);
    double s=numeric(d,0,0);
    if(!s) return repeated;
    E plus=0,minus=0;
    if(isnan(s)||s>0) {
        E r=unary(SQRT,d);
        plus=divide(mul(two(),unary(ATAN,divide(t,r))),r);
        if(s>0) return plus;
    }
    if(isnan(s)||s<0) {
        E r=unary(SQRT,neg(d));
        minus=divide(logabs(divide(sub(t,r),add(t,r))),r);
        if(s<0) return minus;
    }
    return piece(node(EQ,d,z()),repeated,piece(node(GT,d,z()),plus,minus));
}
static E quotient(E p,E q,E x);
static E repeated(E p,E q,E x);
static E degree_drop(E y,E p,E *b,int d,int n,E x) {
    if(!isnan(numeric(b[d],0,0))) return y;
    E q=d==1?b[0]:add(mul(b[1],x),b[0]);
    if(isint(q,0)) return y;
    E h=cas_pow_int(q,n),r=0;
    if(!depends(q,x)) r=risch_rational_extra(divide(p,h),x);
    else if(n==1) r=quotient(p,q,x);
    else r=repeated(p,h,x);
    if(!r) r=cas_constant_integral(divide(p,h),x);
    return r?piece(node(EQ,b[d],z()),r,y):y;
}
static E quotient(E p,E q,E x) {
    if(!polynomial(q,x) || !polynomial(p,x)) return 0;
    int n,d;
    E *b=cas_dense_poly(q,x,&d);
    if(d!=1 && d!=2) return 0;
    E *a=cas_dense_poly(p,x,&n);
    E head=z();
    if(n>=d) {
        E *h=scratch((n-d+1)*sizeof *h);
        for(int k=n-d;k>=0;k--) {
            E v=divide(a[k+d],b[d]);
            h[k]=divide(v,integer(k+1));
            for(int j=0;j<d;j++) a[k+j]=cas_sub_mul(a[k+j],v,b[j]);
        }
        head=mul(x,assemble(h,n-d,x));
    }
    if(d==1) return degree_drop(add(head,mul(divide(a[0],b[1]),logabs(q))),p,b,d,1,x);
    E scale=n?divide(a[1],mul(two(),b[2])):z();
    E rem=cas_sub_mul(a[0],scale,b[1]);
    head=add(head,mul(scale,logabs(q)));
    if(!isint(rem,0)) head=add(head,mul(rem,quad_base(b[2],b[1],b[0],x)));
    return degree_drop(head,p,b,d,1,x);
}
/* Hermite recurrence for Q^-n over a real parameter field.
   For a repeated root the discriminant denominator disappears, so
   take that branch directly and never divide by a known zero. */
static E repeated(E p,E denm,E x) {
    if(op(denm)!=POW || cas_exact_den(right(denm))!=1) return 0;
    E q=left(denm);
    int n=num(right(denm)),d,m;
    if(n<2 || !polynomial(q,x) || !polynomial(p,x)) return 0;
    E *b=cas_dense_poly(q,x,&d);
    if(d!=1 && d!=2) return 0;
    E *a=cas_dense_poly(p,x,&m);
    if(m>=d) return 0;
    E scale=integer(1-n);
    if(d==1) return degree_drop(divide(a[0],mul(mul(b[1],scale),
        cas_pow_int(q,n-1))),p,b,d,n,x);
    E lead=m?divide(a[1],mul(two(),b[2])):z(),rest=cas_sub_mul(a[0],lead,b[1]);
    E head=divide(lead,mul(scale,cas_pow_int(q,n-1)));
    if(isint(rest,0)) return degree_drop(head,p,b,d,n,x);
    E t=add(mul(mul(two(),b[2]),x),b[1]);
    E delta=sub(mul(integer(4),mul(b[2],b[0])),sq(b[1]));
    E eq=divide(neg(t),mul(mul(integer64(4LL*n-2),b[2]),denm));
    double sign=numeric(delta,0,0);
    if(!sign) return degree_drop(cas_add_mul(head,rest,eq),p,b,d,n,x);
    E v=quad_base(b[2],b[1],b[0],x);
    for(int j=1;j<n;j++) {
        E h=divide(t,cas_pow_int(q,j));
        E k=mul(integer64(4LL*j-2),b[2]);
        v=divide(cas_add_mul(h,k,v),cas_scale(j,delta));
    }
    if(isnan(sign)) v=piece(node(EQ,delta,z()),eq,v);
    return degree_drop(cas_add_mul(head,rest,v),p,b,d,n,x);
}

/* Descending coefficient solution of Y'+aY=P, and of the coupled pair
   for circular/hyperbolic functions. Input is P(x) times a generator
   with constant logarithmic derivative or constant phase derivative. */
static E field_poly(E p,E t,E x) {
    int k=op(t),n;
    bool exp=k==EXP || k==POW;
    if(!exp && k!=SIN && k!=COS && k!=SINH && k!=COSH) return 0;
    if(!polynomial(p,x)) return 0;
    E a;
    if(k==POW) {
        if(depends(left(t),x) || numeric(left(t),0,0)<=0) return 0;
        a=linear_derivative(right(t),x);
        if(a) a=mul(a,unary(LOG,left(t)));
    } else a=linear_derivative(left(t),x);
    if(!a || isint(a,0)) return 0;
    E *c=cas_dense_poly(p,x,&n);
    /* Common denominator a^(n+1) for an indeterminate slope. This
       avoids repeatedly printing a nested 1/a factor for every term. */
    bool common=op(a)!=NUM && op(a)!=REAL && op(a)!=WIDE;
    E denom=common?cas_pow_int(a,n+1):one();
    if(exp) {
        E y=z();
        for(int j=n;j>=0;j--) {
            E h=common?mul(c[j],cas_pow_int(a,n-j)):c[j];
            y=sub(h,cas_scale(j+1,y));
            if(!common) y=divide(y,a);
            if(op(y)==REAL) return 0;
            c[j]=common?mul(y,cas_pow_int(a,j)):y;
        }
        return mul(divide(assemble(c,n,x),denom),t);
    }
    E *b=scratch((n+1)*sizeof *b),u=z(),v=z();
    bool sine=k==SIN || k==SINH,hyp=k==SINH || k==COSH;
    for(int j=n;j>=0;j--) {
        E m=integer(j+1),d=common?mul(c[j],cas_pow_int(a,n-j)):c[j];
        E r=sub(sine?d:z(),mul(m,u));
        u=sub(sine?z():d,mul(m,v));
        if(!common) { r=divide(r,a); u=divide(u,a); }
        if(op(r)==REAL || op(u)==REAL) return 0;
        v=hyp?r:neg(r);
        E scale=common?cas_pow_int(a,j):one();
        c[j]=mul(u,scale); b[j]=mul(v,scale);
    }
    E s=mul(assemble(c,n,x),unary(hyp?SINH:SIN,left(t)));
    E t2=mul(assemble(b,n,x),unary(hyp?COSH:COS,left(t)));
    return divide(add(s,t2),denom);
}
static E arc(E f,E x) {
    if(!depends(f,x)) return 0;
    int k=op(f);
    if(k==ATAN || k==ASIN || k==ACOS) return f;
    if(k<ADD || k>ABS) return 0;
    E t=arc(left(f),x);
    return t?t:arc(right(f),x);
}
static E base(E f,E x) {
    bool proved=false;
    E r=risch_int(f,x,&proved);
    if(!r && !proved) r=risch_rational_extra(f,x);
    return r;
}
static E inverse_trig(E f,E x) {
    E t=arc(f,x);
    if(!t || !polynomial(left(t),x)) return 0;
    E d=diff(t,x);
    if(isint(d,0)) return 0;
    E y=var('@'),g=subst(divide(f,d),t,y);
    if(!depends(g,x)) {
        E h=base(g,y);
        if(h) return subst(h,y,t);
    }
    /* Primitive extension: remove a linear term in t by parts. */
    E p=divide(f,t);
    if(!polynomial(p,x)) return 0;
    E a=risch_rational_extra(p,x);
    if(!a) return 0;
    E b=base(mul(a,d),x);
    return b?sub(mul(a,t),b):0;
}
E risch_coeff_extra(E f,E x) {
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==DIV) {
        E r=repeated(a,b,x);
        if(!r) r=quotient(a,b,x);
        if(r) return r;
    }
    if(k==POW && !depends(b,x)) {
        E slope=linear_derivative(a,x);
        if(!slope || op(b)==REAL) return 0;
        E v=add(b,one()),log=divide(logabs(a),slope);
        if(isint(v,0)) return log;
        E r=divide(power(a,v),mul(slope,v));
        return op(b)==NUM?r:piece(node(EQ,b,integer(-1)),log,r);
    }
    if(k==LOG) {
        E slope=linear_derivative(a,x);
        if(slope) return divide(mul(a,sub(f,one())),slope);
    }
    E r;
    if(k==MUL) {
        r=field_poly(a,b,x);
        if(!r) r=field_poly(b,a,x);
    } else r=field_poly(one(),f,x);
    return r?r:inverse_trig(f,x);
}
