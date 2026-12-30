/* Real algebraic differentials over Q(x), on open intervals where the
   input is defined. Failure is inconclusive, never a Liouville obstruction. */
#include "integrate.h"

typedef struct { E x,u; int n; } Root; /* r^n = u(x) */
typedef struct { E a,b,c,shift,height; } Conic;
static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static E sq(E a) { return power(a,integer(2)); }
static E root(E a) { return unary(SQRT,a); }
static E logabs(E a) { return cas_log_abs(a); }
static bool exact(E a) { return op(a)==NUM; }

/* Use a common root for e.g. x^(1/2) and x^(1/3). The resulting
   rational integrator accepts degrees through eight. */
static bool generator(E f,Root *s,int depth)
{
    tick();
    if(f==s->x || exact(f)) return true;
    if(depth>14) return false;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==SQRT || k==ABS || (k==POW && exact(b) && den(b)>1)) {
        /* The expression simplifier writes sqrt(y^2) as abs(y). */
        if(k==ABS) a=sq(a);
        int n=k==POW ? den(b) : 2;
        if(n>8 || (s->u && a!=s->u)) return false;
        if(k==POW && (num(b)<-15 || num(b)>15)) return false;
        int m=s->n;
        while(m<=8 && m%n) m+=s->n;
        s->n=m; s->u=a;
        return m<=8;
    }
    if(k<ADD || k>NEG) return false;
    if(k==POW && (!exact(b) || num(b)<-8 || num(b)>8)) return false;
    return generator(a,s,depth+1) && (!b || generator(b,s,depth+1));
}

/* Simultaneous replacement of x and r. When exponent is requested,
   separate one monomial P(x)*r^k instead and return its coefficient. */
static E map(E f,const Root *s,E X,E R,int *exponent)
{
    tick();
    if(exponent) *exponent=0;
    if(f==s->x) return X;
    if(exact(f)) return f;
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==SQRT || k==ABS || (k==POW && den(b)>1)) {
        int e=k==POW ? num(b)*(s->n/den(b)) : s->n/2;
        if(exponent) { *exponent=e; return one(); }
        return cas_pow_int(R,e);
    }
    int m=0,n=0;
    E u=map(a,s,X,R,exponent?&m:NULL);
    if(!u) return 0;
    E v=b?map(b,s,X,R,exponent?&n:NULL):0;
    if(b && !v) return 0;
    if(exponent) {
        if((k==ADD || k==SUB) && m!=n) return 0;
        int e=k==MUL ? m+n : k==DIV ? m-n : k==POW ? m*num(b) : m;
        if(e< -15 || e>15) return 0;
        *exponent=e;
    }
    if(k==NEG) return neg(u);
    if((k==DIV && isint(v,0)) || (k==POW && isint(u,0) && num(b)<0)) return 0;
    return binary(k,u,v);
}

static E polynomial(const E *p,int m,E x)
{
    E r=z();
    for(int i=m;i>=0;i--) if(!isint(p[i],0)) {
        E a=p[i];
        bool negative=num(a)<0;
        E t=negative ? neg(a) : a;
        if(i) t=mul(t,cas_pow_int(x,i));
        r=negative ? sub(r,t) : add(r,t);
    }
    return r;
}

static E pullback(E f,const Root *s,E X,E R,E derivative,E t,E back)
{
    E g=map(f,s,X,R,NULL);
    if(!g) return 0;
    /* Cancel before multiplying by dx/dt. Otherwise even a constant
       denominator after substitution can transiently exceed degree 8. */
    E p[9],q[9],a[9],b[9];
    int m,n,i,j;
    if(!rational_parts(g,t,p,&m,q,&n) ||
       !rational_parts(derivative,t,a,&i,b,&j)) return 0;
    rational_cancel(p,&m,q,&n);
    rational_cancel(a,&i,b,&j);
    rational_cancel(p,&m,b,&j);
    rational_cancel(a,&i,q,&n);
    if(m+i>8 || n+j>8) return 0;
    E top=mul(polynomial(p,m,t),polynomial(a,i,t));
    E bottom=mul(polynomial(q,n,t),polynomial(b,j,t));
    E reduced=divide(top,bottom);
    E answer=risch_base(reduced,t);
    return answer ? subst(answer,t,back) : 0;
}

/* t^n=(a*x+b)/(c*x+d), dx/dt=n*(a*d-b*c)*t^(n-1)/(a-c*t^n)^2. */
static E mobius(E f,const Root *s,E a,E b,E c,E d)
{
    E det=sub(mul(a,d),mul(b,c));
    if(!exact(det) || isint(det,0)) return 0;
    /* Avoid an unnecessary high-degree intermediate for a pure affine
       power. Keep the original radicand visible in the final exponent. */
    if(isint(c,0) && (op(f)==SQRT || op(f)==ABS || (op(f)==POW && den(right(f))>1))) {
        E k=op(f)==POW ? add(one(),right(f)) : rat(3,2);
        E coeff=divide(d,mul(a,k));
        return exact(coeff) ? mul(coeff,power(s->u,k)) : 0;
    }
    E t=var('8'), y=power(t,integer(s->n));
    E base=cas_sub_mul(a,c,y);
    E X=divide(sub(mul(d,y),b),base);
    E top=mul(mul(integer(s->n),det),power(t,integer(s->n-1)));
    E back=power(s->u,rat(1,s->n));
    return pullback(f,s,X,t,divide(top,sq(base)),t,back);
}

/* U=a*(x+h)^2+w. Keep the positive real square root on both components
   of a hyperbola. In the double-root case (x+h)/sqrt(U) retains its sign. */
static E inverse_root(const Conic *q,E x,E R)
{
    E y=add(x,q->shift);
    if(num(q->a)<0) {
        E radius=root(divide(q->height,neg(q->a)));
        return divide(unary(ASIN,divide(y,radius)),root(neg(q->a)));
    }
    if(isint(q->height,0)) return mul(divide(y,R),logabs(y));
    E s=root(q->a);
    return divide(logabs(add(y,divide(R,s))),s);
}

/* Divide in place by U. The low two slots hold the remainder and the
   remaining slots hold the quotient in ascending order. */
static void divide_conic(E *p,int m,const Conic *q)
{
    for(int j=m;j>=2;j--) {
        E h=p[j]=divide(p[j],q->a);
        p[j-1]=cas_sub_mul(p[j-1],h,q->b);
        p[j-2]=cas_sub_mul(p[j-2],h,q->c);
    }
}

/* For n>0, reduce P/U^(n+1/2) by dividing P by U. The linear part of
   the remainder integrates against U'. For the constant part use
   (y/U^(n-1/2))'=(2-2n)/U^(n-1/2)+(2n-1)*w/U^(n+1/2). */
static E reduce_poles(E *p,int *degree,int n,const Root *s,const Conic *q)
{
    E ans=z(),y=add(s->x,q->shift);
    while(n>0) {
        int m=*degree;
        divide_conic(p,m,q);
        E slope=m?p[1]:z(),constant=cas_sub_mul(p[0],slope,q->shift);
        E odd=integer(2*n-1),carry=z();
        E term=divide(neg(slope),mul(q->a,odd));
        if(!isint(constant,0)) {
            if(isint(q->height,0)) {
                E c=divide(constant,integer(2*n));
                ans=sub(ans,divide(mul(c,y),power(s->u,rat(2*n+1,2))));
            } else {
                E c=divide(constant,mul(odd,q->height));
                term=cas_add_mul(term,c,y);
                carry=mul(integer(2*n-2),c);
            }
        }
        if(!isint(term,0)) ans=add(ans,divide(term,power(s->u,rat(2*n-1,2))));
        if(m>=2) memmove(p,p+2,(m-1)*sizeof(E));
        else p[0]=z();
        *degree=m>2 ? m-2 : 0;
        p[0]=add(p[0],carry);
        n--;
    }
    return ans;
}

/* For nonnegative powers, first express everything as P/sqrt(U).
   Remove the leading term with the exact identity
   (A*sqrt(U))'=(A'*U+A*U'/2)/sqrt(U), descending in polynomial degree. */
static E recurrence(E f,const Root *s,const Conic *q)
{
    E p[17],d[9];
    int m,n,k;
    E coeff=map(f,s,s->x,one(),&k);
    if(!coeff || !(k%2) || !rational_parts(coeff,s->x,p,&m,d,&n)) return 0;
    rational_cancel(p,&m,d,&n);
    /* Include factored denominators such as U^2*sqrt(U). */
    while(n>=2 && k>=-13) {
        divide_conic(d,n,q);
        if(!isint(d[0],0) || !isint(d[1],0)) return 0;
        n-=2; k-=2;
        memmove(d,d+2,(n+1)*sizeof(E));
    }
    if(n || m+k+1>16) return 0;
    for(int j=0;j<=m;j++) p[j]=divide(p[j],d[0]);
    E ans=reduce_poles(p,&m,(-k-1)/2,s,q);
    for(int j=0;j<(k+1)/2;j++) {
        for(int i=m+2;i>=0;i--) {
            E t=i<=m ? mul(q->c,p[i]) : z();
            if(i>=1 && i<=m+1) t=cas_add_mul(t,q->b,p[i-1]);
            if(i>=2) t=cas_add_mul(t,q->a,p[i-2]);
            p[i]=t;
        }
        m+=2;
    }
    for(int i=m;i>0;i--) {
        E h=divide(p[i],cas_scale(i,q->a));
        if(!exact(h)) return 0;
        p[i-1]=cas_sub_mul(p[i-1],mul(rat(2*i-1,2),q->b),h);
        if(i>=2) p[i-2]=cas_sub_mul(p[i-2],cas_scale(i-1,q->c),h);
        p[i]=h;
    }
    if(!exact(p[0])) return 0;
    E R=root(s->u);
    if(m) ans=add(ans,mul(polynomial(p+1,m-1,s->x),R));
    if(!isint(p[0],0)) ans=add(ans,mul(p[0],inverse_root(q,s->x,R)));
    return ans;
}

/* Exact rational square test, without factoring a possibly large integer. */
static E square_root(E a)
{
    if(!exact(a) || num(a)<0) return 0;
    int p=(int)sqrt(num(a)),q=(int)sqrt(den(a));
    return p*p==num(a) && q*q==den(a) ? rat(p,q) : 0;
}

/* Euler substitutions. With a square leading coefficient use t=R+A*x.
   Otherwise use the line R=C+t*(x-h) through a rational point (h,C).
   Rationalizing (R-C)/(x-h) removes the artificial pole at h for C>0. */
static E euler(E f,const Root *s,const Conic *q)
{
    E a=q->a,b=q->b,c=q->c,t=var('8'),u=sq(t);
    E r=root(s->u),X,R,H,back,A=square_root(a);
    if(A) {
        H=add(mul(mul(integer(2),A),t),b);
        X=divide(sub(u,c),H);
        R=divide(add(mul(A,add(u,c)),mul(b,t)),H);
        back=cas_add_mul(r,A,s->x);
    } else {
        E h=z(),C=square_root(c);
        for(int k=-1;!C && k<=1;k+=2) {
            h=integer(k);
            C=square_root(add(cas_add_mul(a,b,h),c));
        }
        if(!C) {
            E d=square_root(sub(sq(b),mul(integer(4),mul(a,c))));
            if(!d) return 0;
            h=divide(sub(d,b),mul(integer(2),a));
            C=z();
        }
        E B=cas_add_mul(b,integer(2),mul(a,h));
        H=sub(a,u);
        X=add(h,divide(sub(mul(mul(integer(2),C),t),B),H));
        R=divide(sub(mul(C,add(a,u)),mul(B,t)),H);
        E y=sub(s->x,h);
        back=isint(C,0) ? divide(r,y) : divide(add(mul(a,y),B),add(r,C));
    }
    E derivative=divide(mul(integer(2),R),H);
    return pullback(f,s,X,R,derivative,t,back);
}

static E integrate(E f,const Root *s)
{
    E p[9],q[9];
    int m,n;
    if(!rational_parts(s->u,s->x,p,&m,q,&n)) return 0;
    rational_cancel(p,&m,q,&n);
    if(m<=1 && n<=1) return mobius(f,s,m?p[1]:z(),p[0],n?q[1]:z(),q[0]);
    if(m!=2 || n || s->n!=2) return 0;
    Conic u={.a=divide(p[2],q[0]),.b=divide(p[1],q[0]),.c=divide(p[0],q[0])};
    u.shift=divide(u.b,mul(integer(2),u.a));
    u.height=sub(u.c,mul(u.a,sq(u.shift)));
    if(!exact(u.a) || !exact(u.shift) || !exact(u.height) ||
       (num(u.a)<0 && num(u.height)<=0)) return 0;
    int saved=mark();
    E answer=recurrence(f,s,&u);
    if(answer) return answer;
    rewind_pool(saved);
    return isint(u.height,0) ? 0 : euler(f,s,&u);
}

static bool inexact(E f)
{
    tick();
    return op(f)==REAL || (op(f)>=ADD && (inexact(left(f)) || inexact(right(f))));
}

static bool affine(E f,E x,E *slope,E *offset)
{
    E p[9],q[9];
    int m,n;
    if(!rational_parts(f,x,p,&m,q,&n) || m>1 || n) return false;
    *slope=m ? divide(p[1],q[0]) : z();
    *offset=divide(p[0],q[0]);
    return exact(*slope) && exact(*offset) && (m || num(*offset)>0);
}

/* Two opposite slopes have a common positive interval only if the second
   radicand is positive at the zero of the first. This prevents the merge
   of sqrt(x) and sqrt(-1-x) creating a fictitious real branch. */
static bool overlap(E u,E v,E x)
{
    E a,b,c,d;
    if(!affine(u,x,&a,&b) || !affine(v,x,&c,&d)) return false;
    if(!num(a) || !num(c) || (num(a)<0)==(num(c)<0)) return true;
    E y=cas_sub_mul(d,c,divide(b,a));
    return exact(y) && num(y)>0;
}

static E combine(E f,E x)
{
    int k=op(f);
    if(k!=MUL && k!=DIV) return f;
    tick();
    E a=combine(left(f),x),b=combine(right(f),x);
    if(op(a)==SQRT && op(b)==SQRT && overlap(left(a),left(b),x))
        return root(binary(k,left(a),left(b)));
    return a==left(f) && b==right(f) ? f : binary(k,a,b);
}

E radical_int(E f,E x)
{
    Root s={.x=x,.n=1};
    int saved=mark();
    if(!generator(f,&s,0)) {
        s=(Root){.x=x,.n=1};
        E g=combine(f,x);
        if(g!=f && generator(g,&s,0)) f=g;
        else s.u=0;
    }
    E answer=s.u ? integrate(f,&s) : 0;
    if(answer && !inexact(answer)) return answer;
    rewind_pool(saved);
    return 0;
}
