/* Rational functions over Q, ascending coefficients. No expression
   expansion in x: all intermediate polynomials live on the stack. */
#include "integrate.h"

extern int rational_factor(const E *coef,int degree,E *out);
enum { MAXD=8 };
typedef struct { int d; E c[MAXD+1]; } Poly;

static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool zero(E a) { return isint(a,0); }
static void trim(Poly *p) {
    while(p->d && zero(p->c[p->d])) p->d--;
}
static bool exact(const Poly *p) {
    for(int i=0;i<=p->d;i++) if(op(p->c[i])!=NUM) return false;
    return true;
}
static bool product(Poly *p,const Poly *q) {
    int d=p->d+q->d;
    if(d>MAXD) return false;
    if(!q->d && isint(q->c[0],1)) return true;
    for(int i=d;i>=0;i--) {
        E t=z();
        for(int j=0;j<=q->d && j<=i;j++)
            if(i-j<=p->d && !zero(q->c[j]) && !zero(p->c[i-j]))
                t=cas_add_mul(t,p->c[i-j],q->c[j]);
        if(op(t)!=NUM) return false;
        p->c[i]=t;
    }
    p->d=d;
    trim(p);
    return true;
}
static bool accumulate(Poly *p,const Poly *q,int k) {
    for(int i=0;i<=q->d;i++)
        p->c[i]=binary(k,i<=p->d?p->c[i]:z(),q->c[i]);
    if(q->d>p->d) p->d=q->d;
    trim(p);
    return exact(p);
}
static bool expand(E f,E x,Poly *p,Poly *q,int depth) {
    int k=op(f);
    if(f==x || k==NUM) {
        p->d=f==x;
        p->c[0]=f==x?z():f;
        if(p->d) p->c[1]=one();
        q->d=0; q->c[0]=one();
        return true;
    }
    if(depth>15 || k<ADD || k>NEG) return false;
    E b=right(f);
    if(k==POW && (cas_exact_den(b)!=1 || num(b)<-MAXD || num(b)>MAXD))
        return false;
    if(!expand(left(f),x,p,q,depth+1)) return false;
    if(k==NEG) {
        for(int i=0;i<=p->d;i++) p->c[i]=neg(p->c[i]);
        return true;
    }
    Poly a,d;
    if(k==POW) {
        int n=num(b);
        if(n<0) { a=*p; *p=*q; *q=a; n=-n; }
        if(!n) { p->d=q->d=0; p->c[0]=q->c[0]=one(); }
        a=*p; d=*q;
        while(n>1) {
            if(!product(p,&a) || !product(q,&d)) return false;
            n--;
        }
        return !zero(q->c[q->d]);
    }
    if(!expand(b,x,&a,&d,depth+1)) return false;
    if(k==MUL) return product(p,&a) && product(q,&d);
    if(k==DIV) return !zero(a.c[a.d]) && product(p,&d) && product(q,&a);
    if(q->d==d.d && !memcmp(q->c,d.c,(q->d+1)*sizeof(E)))
        return accumulate(p,&a,k);
    return product(p,&d) && product(&a,q) && accumulate(p,&a,k) && product(q,&d);
}

bool rational_parts(E f,E x,E *numer,int *m,E *denom,int *n) {
    int saved=mark();
    Poly p,q;
    if(!expand(f,x,&p,&q,0)) { rewind_pool(saved); return false; }
    *m=p.d; *n=q.d;
    memcpy(numer,p.c,(*m+1)*sizeof(E));
    memcpy(denom,q.c,(*n+1)*sizeof(E));
    return true;
}

/* Replace p by its remainder, optionally saving the quotient. */
static bool divrem(Poly *p,const Poly *f,Poly *quot) {
    int top=p->d-f->d;
    if(quot) { quot->d=top<0?0:top; quot->c[0]=z(); }
    for(int i=top;i>=0;i--) {
        E a=divide(p->c[i+f->d],f->c[f->d]);
        if(op(a)!=NUM) return false;
        if(quot) quot->c[i]=a;
        if(!zero(a)) for(int j=0;j<f->d;j++)
            p->c[i+j]=cas_sub_mul(p->c[i+j],a,f->c[j]);
        p->c[i+f->d]=z();
    }
    trim(p);
    if(quot) trim(quot);
    return exact(p);
}

/* Optional exact cancellation for the RDE denominator bound. */
void rational_cancel(E *p,int *m,E *q,int *n) {
    if(*m>MAXD || *n>MAXD || !*n) return;
    Poly a={.d=*m},b={.d=*n},u,v;
    memcpy(a.c,p,(*m+1)*sizeof(E)); memcpy(b.c,q,(*n+1)*sizeof(E));
    Poly x=a,y=b;
    while(y.d || !zero(y.c[0])) {
        if(!y.d || !divrem(&x,&y,NULL)) return;
        Poly t=x; x=y; y=t;
    }
    E lead=x.c[x.d];
    for(int i=0;i<=x.d;i++) x.c[i]=divide(x.c[i],lead);
    if(!exact(&x) || !divrem(&a,&x,&u) || !divrem(&b,&x,&v) ||
       a.d || b.d || !zero(a.c[0]) || !zero(b.c[0])) return;
    memcpy(p,u.c,(u.d+1)*sizeof(E)); memcpy(q,v.c,(v.d+1)*sizeof(E));
    *m=u.d; *n=v.d;
}

/* Solve A*B = P mod F in the basis 1,x. For F quadratic, reduce
   x^2 = -(f0+f1*x)/f2 before solving the two linear equations. */
static bool residue(Poly p,const Poly *b,const Poly *f,Poly *a) {
    if(!divrem(&p,f,NULL)) return false;
    E c=b->c[0],u=p.c[0];
    if(!b->d) {
        if(zero(c)) return false;
        *a=p;
        for(int i=0;i<=a->d;i++) a->c[i]=divide(a->c[i],c);
    } else {
        E d=b->c[1],v=p.d?p.c[1]:z(),h=divide(d,f->c[2]);
        E g=mul(h,f->c[0]),t=cas_sub_mul(c,h,f->c[1]);
        E det=add(mul(c,t),mul(d,g));
        if(op(det)!=NUM || zero(det)) return false;
        a->d=1;
        a->c[0]=divide(add(mul(u,t),mul(g,v)),det);
        a->c[1]=divide(sub(mul(c,v),mul(d,u)),det);
        trim(a);
    }
    return exact(a);
}

static E logabs(E y) { return cas_log_abs(y); }
/* F=a*x^2+b*x+c, L=F', D=4ac-b^2. Reduce integral(1/F^j)
   to L/((j-1)D F^(j-1)) + 2a(2j-3)/((j-1)D) integral(1/F^(j-1)).
   Carry that last coefficient directly into the next residue. */
static E integrate_factor(Poly *p,const Poly *b,const Poly *f,int m,E x,E ans) {
    Poly rem=*b;
    if(!divrem(&rem,f,NULL)) return 0;
    E a=f->d==2?f->c[2]:z(),c=f->c[0],d=f->c[1],twice=mul(integer(2),a);
    E F=add(add(mul(a,power(x,integer(2))),mul(d,x)),c);
    E D=f->d==1?integer(-1):sub(mul(cas_scale(4,a),c),mul(d,d));
    if(f->d==2 && (op(D)!=NUM || zero(D))) return 0;
    E carry=z();
    for(int j=m;j>=1;j--) {
        Poly A,next;
        if(!residue(*p,&rem,f,&A)) return 0;
        E k=f->d==1?divide(A.c[0],d):divide(A.d?A.c[1]:z(),twice);
        E r=f->d==1?z():add(carry,cas_sub_mul(A.c[0],k,d));
        if(op(k)!=NUM || op(r)!=NUM) return 0;
        if(!product(&A,b) || !accumulate(p,&A,SUB) ||
           !divrem(p,f,&next) || p->d || !zero(p->c[0])) return 0;
        *p=next;
        if(j>1) {
            E h=integer(j-1),w=zero(r)?z():divide(r,D);
            E slope=divide(mul(w,twice),h),offset=divide(sub(mul(w,d),k),h);
            if(op(slope)!=NUM || op(offset)!=NUM) return 0;
            E top=add(mul(slope,x),offset);
            E base=power(F,h);
            if(cas_exact_num(top)<0) ans=sub(ans,divide(neg(top),base));
            else ans=add(ans,divide(top,base));
            carry=mul(mul(w,twice),rat(2*j-3,j-1));
        } else {
            if(!zero(k)) ans=add(ans,mul(k,num(D)>0?unary(LOG,F):logabs(F)));
            if(!zero(r)) {
                E scale=num(d)%2?one():integer(2);
                E h=add(mul(divide(twice,scale),x),divide(d,scale));
                E root=unary(SQRT,divide(unary(ABS,D),mul(scale,scale)));
                E u=num(D)>0?unary(ATAN,divide(h,root))
                            :logabs(divide(sub(h,root),add(h,root)));
                E w=divide(mul(r,num(D)>0?integer(2):one()),scale);
                ans=cas_add_mul(ans,divide(w,root),u);
            }
        }
    }
    return ans;
}

/* A remaining positive biquadratic can split over a real extension:
   x^4+b*x^2+s^2 = (x^2+u*x+s)(x^2-u*x+s), u=sqrt(2s-b).
   Match both linear numerators at once to avoid arithmetic in Q(u). */
static E quartic(const Poly *p,const Poly *q,E x,E ans) {
    if(q->d!=4 || !zero(q->c[1]) || !zero(q->c[3])) return 0;
    E a=q->c[4],b=divide(q->c[2],a),c=divide(q->c[0],a);
    if(op(b)!=NUM || cas_exact_num(c)<=0) return 0;
    E test=sub(cas_scale(4,c),mul(b,b));
    if(cas_exact_num(test)<=0) return 0;
    E two=integer(2),s=unary(SQRT,c);
    E u2=sub(mul(two,s),b),v2=add(mul(two,s),b);
    E u=unary(SQRT,u2),v=unary(SQRT,v2),t[4];
    for(int i=0;i<4;i++) t[i]=i<=p->d?divide(p->c[i],a):z();
    E h=divide(t[0],s),k=divide(sub(t[2],h),u);
    E r=divide(add(t[2],h),two),w=divide(sub(t[1],divide(mul(b,t[3]),two)),u);
    for(int sign=1;sign>=-1;sign-=2) {
        E y=sign>0?u:neg(u);
        E f=add(add(power(x,two),mul(y,x)),s);
        E l=divide(sign>0?sub(t[3],k):add(t[3],k),integer(4));
        E g=divide(sign>0?sub(r,w):add(r,w),v);
        ans=cas_add_mul(ans,l,unary(LOG,f));
        ans=add(ans,mul(g,unary(ATAN,divide(add(mul(two,x),y),v))));
    }
    return ans;
}

static E integrate(Poly *p,Poly *q,E x) {
    Poly t;
    if(!divrem(p,q,&t)) return 0;
    E ans=z();
    for(int i=t.d;i>=0;i--) if(!zero(t.c[i])) {
        E n=integer(i+1),v=divide(t.c[i],n);
        if(op(v)!=NUM) return 0;
        ans=cas_add_mul(ans,v,power(x,n));
    }
    while(q->d && (p->d || !zero(p->c[0]))) {
        Poly f;
        f.d=rational_factor(q->c,q->d,f.c);
        if(!f.d) return quartic(p,q,x,ans);
        int count=0;
        while(q->d>=f.d) {
            Poly rem=*q;
            if(!divrem(&rem,&f,&t)) return 0;
            if(rem.d || !zero(rem.c[0])) break;
            *q=t; count++;
        }
        if(!count) return 0;
        ans=integrate_factor(p,q,&f,count,x,ans);
        if(!ans) return 0;
    }
    return ans;
}

E rational_int(E f,E x) {
    int saved=mark();
    Poly p,q;
    E a=expand(f,x,&p,&q,0)?integrate(&p,&q,x):0;
    if(!a) rewind_pool(saved);
    return a;
}

static int sign_at(const Poly *p,double x) {
    double v=scalar(p->c[p->d]);
    if(isinf(x)) {
        if(x<0 && p->d%2) v=-v;
    } else for(int i=p->d-1;i>=0;i--) v=v*x+scalar(p->c[i]);
    return (v>0)-(v<0);
}
/* Count sign variations in a Sturm chain. This catches even numbers of
   interior roots which endpoint tests alone miss. */
bool polynomial_zero_in(E f,E x,double lo,double hi) {
    Poly a,b;
    if(!expand(f,x,&a,&b,0) || b.d || a.d<3) return false;
    int l=sign_at(&a,lo),r=sign_at(&a,hi),count=0;
    if(!l || !r) return true;
    b.d=a.d-1;
    for(int i=1;i<=a.d;i++) b.c[i-1]=cas_scale(i,a.c[i]);
    if(!exact(&b)) return false;
    while(b.d || !zero(b.c[0])) {
        int p=sign_at(&b,lo),q=sign_at(&b,hi);
        if(p) { count+=p!=l; l=p; }
        if(q) { count-=q!=r; r=q; }
        if(!b.d) break;
        if(!divrem(&a,&b,NULL)) return false;
        for(int i=0;i<=a.d;i++) a.c[i]=neg(a.c[i]);
        Poly t=b; b=a; a=t;
    }
    return count>0;
}
