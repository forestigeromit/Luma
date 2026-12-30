/* Multinomial form of the composition rule. For a polynomial through
   degree five we can display the coefficient as at most four sums.
   Only index 2 has a moving bound. Its parity correction enforces
   integer bounds without rounding; a negative upper bound is empty. */
#include "integrate.h"
#define O integer(1)
#define Z integer(0)
#define N(i) integer(i)

static bool indices(E *v,int count,E f,E x) {
    int n=0;
    for(const char *c="jklmnstuvwabcyzdghprq";*c && n<count;c++) {
        E a=var(*c);
        if(a!=x && lookup(*c)==a && !depends(f,a)) v[n++]=a;
    }
    return n==count;
}
static E choose_power(E base,E e) {
    return isint(base,1)?O:node(POW,base,e);
}
static E fact(E v) { return node(FACT,v,0); }
static E build(int k,E q,E r,E x,int n,int d,const E *idx) {
    E t=q,a=integer(n),m1=Z,m=Z,bottom=O;
    E factors[5];
    int factorial=1;
    for(int j=2;j<=d;j++) {
        E u=idx[j-2];
        m=add(m,cas_scale(j-1,u));
        if(j!=2) m1=add(m1,cas_scale(j,u));
    }
    E rem=sub(a,m1);
    E odd=divide(sub(O,choose_power(N(-1),rem)),N(2));
    E hi=divide(sub(rem,odd),N(2)),order=sub(a,m);
    E l=sub(rem,cas_scale(2,idx[0]));
    for(int j=1;j<=d;j++) {
        tick();
        t=diff(t,x); factorial*=j;
        E u=j==1?l:idx[j-2];
        E c=divide(t,N(factorial));
        factors[j-1]=choose_power(c,u);
        bottom=mul(bottom,fact(u));
    }
    E w=node(DIV,unary(FACT,a),bottom);
    for(int j=0;j<d;j++) if(!isint(factors[j],1))
        w=node(MUL,w,factors[j]);
    if(k==POW) {
        E i=idx[d-1];
        E fall=cas_finite_fold(FINITE_PRODUCT,sub(r,i),i,Z,sub(N(n-1),m));
        w=node(MUL,node(MUL,w,fall),choose_power(q,sub(r,order)));
    } else if(k==LOG) {
        E e=sub(N(n-1),m);
        w=node(MUL,w,choose_power(N(-1),e));
        w=node(DIV,node(MUL,w,fact(e)),choose_power(q,order));
    } else if(k==EXP) w=node(MUL,w,unary(EXP,q));
    else {
        E shift=mul(divide(cas_pi(),N(2)),order);
        w=node(MUL,w,node(k,node(ADD,q,shift),0));
    }
    w=cas_finite_sum(w,idx[0],Z,hi);
    for(int j=3;j<=d;j++)
        w=cas_finite_sum(w,idx[j-2],Z,N(n/j));
    return w;
}

/* Sum the log derivatives in Leibniz's rule, leaving the j=0 term
   separate to avoid a division by a bound variable at zero. */
static E logexp(E f,E x,int n) {
    E a=left(f),b=right(f);
    if(op(a)==LOG) { E t=b;b=a;a=t; }
    if(op(a)!=EXP || op(b)!=LOG || polynomial_order(left(a),x)!=1 ||
       polynomial_order(left(b),x)!=1) return 0;
    E t[2];
    if(!indices(t,2,f,x)) return 0;
    E j=t[0],i=t[1],u=diff(left(a),x),v=divide(diff(left(b),x),left(b));
    E r=cas_finite_fold(FINITE_PRODUCT,neg(sub(N(n+1),i)),i,O,j);
    E term=mul(mul(r,choose_power(u,sub(N(n),j))),choose_power(v,j));
    E sum=cas_finite_sum(node(DIV,term,j),j,O,N(n));
    E c=power(u,N(n));
    if(op(c)==REAL && op(u)!=REAL) c=choose_power(u,N(n));
    return mul(a,sub(mul(c,b),sum));
}

E cas_compose_sum713(E f,E x,int n) {
    if(n<7 || n>192) return 0;
    int k=op(f);
    if(k==MUL) return logexp(f,x,n);
    E q=left(f),r=right(f);
    if(k==DIV && !depends(q,x)) {
        E c=q; q=r; r=N(-1);
        if(op(q)==POW && !depends(right(q),x)) { r=neg(right(q)); q=left(q); }
        else if(op(q)==SQRT) { q=left(q); r=rat(-1,2); }
        E result=cas_compose_sum713(node(POW,q,r),x,n);
        return result?mul(c,result):0;
    }
    if(k==SQRT) { k=POW;r=rat(1,2); }
    if(k!=POW && k!=EXP && k!=LOG &&
       ((k!=SIN && k!=COS) || cas_degrees())) return 0;
    if(k==POW && (depends(r,x) || op(r)==REAL)) return 0;
    int d=polynomial_order(q,x);
    if(d<3 || d>5) return 0;
    if(k==POW && cas_exact_den(r)==1 && num(r)>=0) {
        if(num(r)<(n+d-1)/d) return Z;
        if(num(r)<n) return 0;
    }
    E idx[5];
    if(!indices(idx,k==POW?d:d-1,f,x)) return 0;
    return build(k,q,r,x,n,d,idx);
}

/* Match the entire displayed tree, not a prefix or a list of
   coefficients. Only after validating the bounds, indices and every
   factor can a rational substitution use the small rolling buffer. */
E cas_compose_subst713(E f,E x,E point) {
    E body=f,idx[5]={0};
    int d=1;
    while(op(body)==FINITE_SUM) {
        if(++d>5) return 0;
        body=left(body);
    }
    if(d<3 || (op(body)!=MUL && op(body)!=DIV)) return 0;
    E tail=right(body),t=left(body),q=left(tail),r=0;
    int k=op(tail);
    if(k==POW) {
        if(op(body)==DIV) k=LOG;
        else {
            if(op(right(tail))!=SUB || op(t)!=MUL || op(right(t))!=FINITE_PRODUCT)
                return 0;
            r=left(right(tail));idx[d-1]=left(right(right(t)));
            if(op(r)!=NUM || op(idx[d-1])!=VAR) return 0;
        }
    } else if(k==SIN || k==COS) {
        if(op(q)!=ADD) return 0;
        q=left(q);
    } else if(k!=EXP) return 0;
    if(polynomial_order(q,x)!=d) return 0;
    while(op(t)==MUL) t=left(t);
    if(op(t)!=DIV) return 0;
    E v=left(t);
    int n=0;
    if(op(v)==FACT && cas_exact_den(left(v))==1) n=num(left(v));
    else if(cas_exact_den(v)==1) {
        int c=1;
        for(int i=1;i<=12;i++) {
            c*=i;
            if(num(v)==c) n=i;
        }
    }
    if(n<7 || n>192 || (k==POW && cas_exact_den(r)==1 && num(r)>=0 && num(r)<n))
        return 0;
    t=f;
    for(int i=d;i>=2;i--) {
        idx[i-2]=left(right(t));
        t=left(t);
    }
    for(int i=0;i<(k==POW?d:d-1);i++) {
        if(op(idx[i])!=VAR || idx[i]==x || depends(q,idx[i])) return 0;
        for(int j=0;j<i;j++) if(idx[j]==idx[i]) return 0;
    }
    CasCheckpoint cp=cas_checkpoint();
    E y=0;
    if(build(k,q,r,x,n,d,idx)==f)
        y=cas_polyjet713(node(k,q,r),x,n,point,false);
    scratch_release(cp.mem);
    if(y) return retain_expr(cp.pool,y);
    rewind_pool(cp.pool);
    return 0;
}
