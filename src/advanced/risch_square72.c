/* A rank-one quadratic in elementary functions can be completed to
   A + B*u^2. Treat identical subexpressions as formal indeterminates:
   the identity is sufficient even when the functions are dependent.
   Only exact rational numbers are used to normalize coefficients. */
#include "integrate.h"

enum { N=5, TERMS=1+N*(N+3)/2 };
typedef struct { E a,b,c; } Term;
typedef struct { Term t[TERMS]; int n; } Sum;
#define Z integer(0)
#define O integer(1)

static E coefficient(const Sum *s,E a,E b) {
    for(int i=0;i<s->n;i++) {
        Term t=s->t[i];
        if((t.a==a && t.b==b) || (t.a==b && t.b==a)) return t.c;
    }
    return Z;
}
static bool factor(Term *t,E f) {
    int k=op(f);
    if(k==MUL) return factor(t,left(f)) && factor(t,right(f));
    if(k==NEG) {
        t->c=neg(t->c);
        return factor(t,left(f));
    }
    if(k==DIV) {
        if(!factor(t,left(f))) return false;
        E d=right(f);
        if(op(d)==NUM) {
            t->c=divide(t->c,d);
            return op(t->c)==NUM;
        }
        f=node(DIV,O,d);
    }
    if(k==NUM) {
        t->c=mul(t->c,f);
        return op(t->c)==NUM;
    }
    if(t->b) return false;
    if(t->a) t->b=f;
    else t->a=f;
    return true;
}
static bool collect(Sum *s,E f,E c) {
    int k=op(f);
    E a=left(f),b=right(f);
    if(op(c)!=NUM) return false;
    if(k==NEG) return collect(s,a,neg(c));
    if(k==ADD || k==SUB) return collect(s,a,c) && collect(s,b,k==ADD?c:neg(c));
    if(k==MUL && op(a)==NUM) return collect(s,b,mul(c,a));
    if(k==DIV && op(b)==NUM) return collect(s,a,divide(c,b));
    Term t={0,0,c};
    if(!factor(&t,f) || op(t.c)!=NUM) return false;
    /* A lone even power may be a diagonal entry. Never split a
       product's factors: x^2*sin(x) must pair x^2 with sin(x). */
    if(!t.b && op(t.a)==POW) {
        E d=right(t.a);
        if(cas_exact_den(d)==1 && num(d)>0 && num(d)<=64 && !(num(d)%2))
            t.a=t.b=cas_pow_int(left(t.a),num(d)/2);
    } else if(!t.b && op(t.a)==EXP) {
        E v=left(t.a);
        if(op(v)==MUL && isint(left(v),2)) t.a=t.b=unary(EXP,right(v));
    }
    if(t.b && t.a>t.b) { E tmp=t.a; t.a=t.b; t.b=tmp; }
    for(int i=0;i<s->n;i++) if(t.a==s->t[i].a && t.b==s->t[i].b) {
        E v=add(t.c,s->t[i].c);
        if(op(v)!=NUM) return false;
        if(isint(v,0)) s->t[i]=s->t[--s->n];
        else s->t[i].c=v;
        return true;
    }
    if(isint(t.c,0)) return true;
    if(s->n==TERMS) return false;
    s->t[s->n++]=t;
    return true;
}
static E scale(Sum *s,E p,E d) {
    s[0].n=s[1].n=0;
    if(!collect(s,p,O) || !collect(s+1,d,O) || s[0].n!=s[1].n) return 0;
    E r=0;
    for(int i=0;i<s[1].n;i++) {
        Term t=s[1].t[i];
        E v=divide(coefficient(s,t.a,t.b),t.c);
        if(op(v)!=NUM || isint(v,0) || (r && r!=v)) return 0;
        r=v;
    }
    return r;
}
static E linear(E *atom,E *c,int n,E h,E x,E k) {
    E u=Z;
    for(int pass=0;pass<3;pass++) for(int i=0;i<n;i++) {
        if((num(c[i])<0?2:atom[i]==x?1:0)==pass)
            u=cas_add_mul(u,mul(k,c[i]),atom[i]);
    }
    return add(u,mul(k,h));
}
static E complete(Sum *s,E p,E x) {
    E atom[N],c[N];
    int n=0;
    bool function=false;
    for(int i=0;i<s->n;i++) {
        Term t=s->t[i];
        E v[]={t.a,t.b};
        for(int k=0;k<2 && v[k];k++) {
            int j=0;
            while(j<n && atom[j]!=v[k]) j++;
            if(j==n) {
                if(n==N) return 0;
                atom[n++]=v[k];
                if(op(v[k])>=SIN && op(v[k])<=LOG) function=true;
            }
        }
    }
    if(n<2 || !function) return 0;
    E z=atom[0],B=coefficient(s,z,z),twice=cas_scale(2,B);
    if(isint(B,0) || op(twice)!=NUM) return 0;
    E h=divide(coefficient(s,z,0),twice);
    if(op(h)!=NUM) return 0;
    for(int i=0;i<n;i++) {
        E a=atom[i];
        c[i]=i?divide(coefficient(s,z,a),twice):O;
        if(op(c[i])!=NUM || isint(c[i],0)) return 0;
        if(coefficient(s,a,0)!=mul(mul(twice,h),c[i])) return 0;
        for(int j=0;j<=i;j++)
            if(coefficient(s,a,atom[j])!=mul(mul(i==j?B:twice,c[j]),c[i])) return 0;
    }
    E A=sub(coefficient(s,0,0),mul(mul(B,h),h));
    if(op(A)!=NUM) return 0;
    E u=linear(atom,c,n,h,x,O);
    if(!depends(u,x)) return 0;
    E r=scale(s,p,diff(u,x));
    if(!r) return 0;
    if(isint(A,0)) return divide(neg(divide(r,B)),u);
    E b=divide(B,A);
    if(op(b)!=NUM) return 0;
    E k=unary(SQRT,num(b)>0?b:neg(b));
    E v=op(k)==NUM?linear(atom,c,n,h,x,k):mul(k,u);
    E m=divide(divide(r,A),k);
    if(num(b)>0) return mul(m,unary(ATAN,v));
    return mul(mul(rat(1,2),m),sub(cas_log_abs(add(O,v)),cas_log_abs(sub(O,v))));
}

E risch_square72(E f,E x) {
    E q=right(f);
    if(op(f)!=DIV || (op(q)!=ADD && op(q)!=SUB)) return 0;
    extern bool risch_candidate617(E,int,int *);
    int budget=110;
    if(!risch_candidate617(f,18,&budget) || !contains_kind(q,POW) ||
       scratch_available()<2048) return 0;
    Sum *s=scratch_try(2*sizeof *s);
    if(!s || !collect(s,q,O)) return 0;
    E y=complete(s,left(f),x);
    return y && !contains_kind(y,REAL)?y:0;
}
