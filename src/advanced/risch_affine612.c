/* Principal parts of P(x) / ((a*x+b)^m (c*x+d)^n). At a collision
   the two principal parts have no independent meaning. Specialize to
   a single pole before forming any inverse powers of the separation. */
#include "integrate.h"

typedef struct { E root,scale; int m; } Pole;
static E z(void) { return integer(0); }
static E ipow(E u,int j) { return power(u,integer(j)); }

static bool pole(Pole *p,E f,E x) {
    p->m=1;
    if(op(f)==POW) {
        E n=right(f);
        if(cas_exact_den(n)!=1 || num(n)<1 || num(n)>ROOT_DEG) return false;
        p->m=num(n);
        f=left(f);
    }
    if(polynomial_order(f,x)!=1) return false;
    int d;
    E *s=cas_dense_poly(f,x,&d);
    if(d!=1 || !cas_strict_sign(s[1])) return false;
    p->root=divide(neg(s[0]),s[1]);
    p->scale=ipow(s[1],p->m);
    return true;
}

/* Compute the first m Taylor coefficients of P(r+u) by repeated
   synthetic division. Multiply by the series of (u+h)^(-n), keeping
   h^(n+j) as a common denominator at order j. When n=0 this same
   formula gives the merged Laurent expansion without a division. */
static E local(const E *p,int d,E x,E r,int m,E h,int n) {
    E a[ROOT_DEG+1],u=sub(x,r),y=z();
    memcpy(a,p,(d+1)*sizeof(E));
    for(int j=0;j<m;j++) {
        tick();
        for(int k=d-1;k>=j;k--) a[k]=cas_add_mul(a[k],r,a[k+1]);
        E c=z();
        int64_t b=1;
        for(int k=j;k>=0;k--) {
            if(k<=d) c=add(c,mul(integer64(b),a[k]));
            if(!n) break;
            b=-b*(n+j-k)/(j-k+1);
            if(k) c=mul(c,h);
        }
        if(n) c=divide(c,ipow(h,n+j));
        int l=j+1-m;
        if(l) y=divide(add(y,divide(c,integer(l))),u);
        else y=cas_add_mul(y,c,cas_log_abs(u));
    }
    return y;
}

static E pair(E p,E q,E x) {
    Pole a,b;
    int d=polynomial_order(p,x);
    if(d<0 || d>ROOT_DEG || !pole(&a,left(q),x) || !pole(&b,right(q),x) ||
       a.m+b.m>ROOT_DEG) return 0;
    E *v=cas_dense_poly(p,x,&d);
    E h=sub(a.root,b.root);
    E y=0;
    if(!cas_strict_sign(h)) y=local(v,d,x,a.root,a.m+b.m,0,0);
    if(!isint(h,0)) {
        E l=local(v,d,x,a.root,a.m,h,b.m);
        E r=local(v,d,x,b.root,b.m,neg(h),a.m);
        E f=add(l,r);
        y=y?piece(node(EQ,h,z()),y,f):f;
    }
    /* Divide by each monic factor in turn to obtain the polynomial
       part. Discarded remainders do not affect subsequent quotients. */
    if(d>=a.m+b.m) {
        for(int j=0;j<a.m+b.m;j++,d--,v++) {
            E t=j<a.m?a.root:b.root;
            for(int k=d-1;k>0;k--) v[k]=cas_add_mul(v[k],t,v[k+1]);
        }
        E g=z();
        for(int i=d;i>=0;i--) g=mul(x,add(g,divide(v[i],integer(i+1))));
        y=add(g,y);
    }
    return divide(y,mul(a.scale,b.scale));
}

extern E risch_cancel_factor_product(E,E);
extern E risch_coeff_extra(E,E);

/* Polynomial division by Q at each step yields remainders of degree
   below deg Q, the input to the existing Hermite recurrence. Rebuild
   the degree-drop branch from P before dividing by a symbolic lead. */
static E repeated(E p,E q,E x,int m) {
    int n=polynomial_order(q,x),d=polynomial_order(p,x);
    if(n<0 || n>2 || d<0 || d>ROOT_DEG) return 0;
    E *b=cas_dense_poly(q,x,&n),*v=cas_dense_poly(p,x,&d);
    /* Avoid the nonzero-radius shortcut when a square parameter in
       x^2 +/- r^2 can specialize to zero. Scaling Q and P together
       selects the general discriminant formula. */
    E radius=op(b[0])==NEG?left(b[0]):b[0];
    if(n==2 && isint(b[2],1) && isint(b[1],0) && op(radius)==POW &&
       isint(right(radius),2) && contains_kind(radius,VAR)) {
        E two=integer(2);
        return repeated(mul(p,ipow(two,m)),mul(two,q),x,m);
    }
    E drop=0,y=z();
    if(!n && isint(b[0],0)) return node(NO_REAL,0,0);
    if(n && !cas_strict_sign(b[n])) {
        E h=n==1?b[0]:cas_add_mul(b[0],b[1],x);
        drop=repeated(p,h,x,m);
        if(!drop) return 0;
    }
    for(int i=m;n && i>=1 && d>=0;i--) {
        tick();
        for(int j=d;j>=n;j--) {
            E c=v[j]=divide(v[j],b[n]);
            for(int k=0;k<n;k++) v[j-n+k]=cas_sub_mul(v[j-n+k],c,b[k]);
        }
        E r=v[0];
        if(n==2 && d>0) r=cas_add_mul(r,v[1],x);
        if(!isint(r,0)) {
            E f=risch_coeff_extra(node(DIV,r,ipow(q,i)),x);
            if(!f) return 0;
            y=add(y,f);
        }
        if(d<n) { d=-1; break; }
        d-=n;
        v+=n;
    }
    E h=z();
    for(int j=d;j>=0;j--) h=mul(x,add(h,divide(v[j],integer(j+1))));
    if(!n) return piece(node(EQ,b[0],z()),node(NO_REAL,0,0),divide(h,ipow(b[0],m)));
    y=add(y,h);
    return drop?piece(node(EQ,b[n],z()),drop,y):y;
}

/* A polynomial power t=x^k may have been folded into x^(2k).
   Prefer the lower degree of the two occurrences. */
static E axis(E f,E x) {
    tick();
    if(!f || !depends(f,x)) return 0;
    int k=op(f);
    if(k>=SIN && k<=LOG) return f;
    if(k<ADD || k>NEG) return 0;
    E a=left(f),b=right(f);
    if(k==POW && a==x && cas_exact_den(b)==1 && num(b)>1) return f;
    E s=axis(a,x),t=axis(b,x);
    if(!s || !t) return s?s:t;
    if(op(s)==POW && op(t)==POW && num(right(t))<num(right(s))) return t;
    return s;
}

/* The complete residual after dividing by dt/dx must be constant.
   An unknown frequency may vanish, giving a constant integrand in t. */
static E pull(E kernel,E factor,E x,bool inverse) {
    int k=op(kernel);
    if(!inverse && k!=EXP && k!=SIN && k!=COS && k!=SINH && k!=COSH) return 0;
    E u=axis(inverse?kernel:left(kernel),x);
    E t=var('~');
    if(!u || x==t || depends(kernel,t)) return 0;
    E du=diff(u,x);
    if(isint(du,0)) return 0;
    E c=risch_cancel_factor_product(factor,du);
    if(!c || depends(c,x)) return 0;
    if(op(u)==POW) kernel=subst(kernel,ipow(u,2),ipow(t,2));
    E g=subst(kernel,u,t);
    if(depends(g,x)) return 0;
    E y;
    if(inverse) {
        E q=g;
        if(op(g)==POW) {
            E n=right(g);
            if(cas_exact_den(n)!=1 || num(n)<1 || num(n)>ROOT_DEG) return 0;
            q=left(g);
        }
        if(polynomial_order(q,t)!=2) return 0;
        y=repeated(integer(1),q,t,op(g)==POW?num(right(g)):1);
    } else {
        if(op(g)!=k || polynomial_order(left(g),t)!=1) return 0;
        E r=diff(left(g),t);
        y=risch_coeff_extra(g,t);
        if(y && !cas_strict_sign(r))
            y=piece(node(EQ,r,z()),mul(t,subst(g,t,z())),y);
    }
    return y?mul(c,subst(y,t,u)):0;
}

E risch_affine612(E f,E x) {
    if((op(f)!=DIV && op(f)!=MUL) || !cas_sum_parameters(f,x) ||
       contains_kind(f,REAL) || contains_kind(f,IMAG) ||
       contains_kind(f,LIST) || contains_kind(f,INF) || contains_kind(f,PIECE)) return 0;
    E q=right(f),p=left(f);
    E y=op(f)==DIV && op(q)==MUL?pair(p,q,x):0;
    if(!y && op(f)==DIV && op(q)==POW && op(right(q))==NUM &&
       den(right(q))==1 && num(right(q))>=2 && num(right(q))<=ROOT_DEG &&
       polynomial_order(p,x)>=2) y=repeated(p,left(q),x,num(right(q)));
    if(!y) y=pull(q,p,x,op(f)==DIV);
    if(!y && op(f)==MUL) y=pull(p,q,x,false);
    return y && !contains_kind(y,REAL)?y:0;
}
