/* Differential binomials in a quadratic extension. Put
   R^2=c^2+B*u^n, t=R+c, q=(k+1)/n and H=u^(k+1)*t^p.
   Relative to u^k*t^p du/R, (2/n) D(H R^j) has coordinates
   (2q+p+j) R^(j+1) - cp R^j - j c^2 R^(j-1).
   The reduced differential is a binomial in t because
   t(t-2c)=B*u^n. Keep u outside the rationalizing roots to
   preserve the correct real sheet on negative intervals. */
#include "qfield.h"

extern E binomial_rational(E,E,E,E,E,E,E,E);

typedef struct { E r,t,c,b,u,n,p,k; int j; } Quad;
static E one(void) { return integer(1); }
static E two(void) { return integer(2); }
static bool exact(E v) { return op(v)==NUM; }
static bool whole(E v) { return exact(v) && den(v)==1; }

static bool split(E f,E *expr,E *constant) {
    int k=op(f);
    if(k!=ADD && k!=SUB) return false;
    if(exact(right(f))) {
        *expr=left(f);
        *constant=k==SUB?neg(right(f)):right(f);
    } else if(exact(left(f))) {
        *constant=left(f);
        *expr=k==SUB?neg(right(f)):right(f);
    } else return false;
    return exact(*constant) && num(*constant);
}

static bool locate(Quad *s,E f,E x,int depth) {
    if(!depth) return false;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==NEG || k==MUL || k==DIV)
        return locate(s,a,x,depth-1) || (k!=NEG && locate(s,b,x,depth-1));
    if(k!=SQRT && (k!=POW || !exact(b))) return false;
    E r,c,u,h;
    if(!split(a,&r,&c) || op(r)!=SQRT || !split(left(r),&u,&h) || mul(c,c)!=h)
        return false;
    E v=one();
    while(1) {
        if(op(u)==NEG) { v=neg(v); u=left(u); }
        else if(op(u)==MUL && exact(left(u))) { v=mul(v,left(u)); u=right(u); }
        else if(op(u)==DIV && exact(right(u))) { v=divide(v,right(u)); u=left(u); }
        else break;
    }
    E n=one();
    if(op(u)==POW) { n=right(u); u=left(u); }
    if(!exact(n) || !num(n) || !exact(v) || !num(v) || !depends(u,x)) return false;
    *s=(Quad){r,a,c,v,u,n,integer(0),integer(0),1};
    return true;
}

/* Only separate exact occurrences along multiplicative paths. Check
   the residual against du/dx before drawing any conclusion. */
static E strip(Quad *s,E f,int sign,int depth) {
    if(!depth) return 0;
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==NEG || k==MUL || k==DIV) {
        E v=strip(s,a,sign,depth-1);
        if(!v || k==NEG) return v?neg(v):0;
        E w=strip(s,b,k==DIV?-sign:sign,depth-1);
        return w && !(k==DIV && isint(w,0))?binary(k,v,w):0;
    }
    E base=k==POW || k==SQRT?a:f;
    E e=k==POW?b:k==SQRT?rat(1,2):one();
    if(f==s->r) { base=f; e=one(); }
    if(base==s->t) {
        if(!exact(e)) return 0;
        s->p=sign>0?add(s->p,e):sub(s->p,e);
        return exact(s->p)?one():0;
    }
    if(base==s->r || base==left(s->r)) {
        if(base!=s->r) e=mul(two(),e);
        if(!whole(e) || num(e)<-32 || num(e)>32) return 0;
        s->j+=sign*num(e);
        return one();
    }
    return f;
}
static E monomial(E f,E t,E *k,int sign,int depth) {
    if(!depth) return 0;
    if(!depends(f,t)) return f;
    E a=left(f),b=right(f);
    int opf=op(f);
    if(opf==NEG || opf==DIV || opf==MUL) {
        E c=monomial(a,t,k,sign,depth-1);
        if(!c || opf==NEG) return c?neg(c):0;
        E d=monomial(b,t,k,opf==DIV?-sign:sign,depth-1);
        return d && !(opf==DIV && isint(d,0))?binary(opf,c,d):0;
    }
    if(f!=t && (a!=t || (opf!=SQRT && (opf!=POW || !exact(b))))) return 0;
    E e=f==t?one():opf==SQRT?rat(1,2):b;
    *k=sign>0?add(*k,e):sub(*k,e);
    return exact(*k)?one():0;
}

/* When q is integral take W=t^(1/d). Otherwise choose lambda=1
   or 2 with p+lambda*q integral. Then W=u^(n/d)/t^(lambda/d)
   and W^d=(t-2c)/(B*t^(lambda-1)). Each chart uses only one
   binomial V=a+b*W^d. Reduce the remaining c+V, V-c or 2c/V-c
   factor explicitly only at a resonance of the recurrence. */
static E primitive(const Quad *s,E q,E h,int j) {
    E c=s->c,d,w,v,a,b,i,m,scale;
    E sum=add(q,s->p),twoc=mul(two(),c);
    int l=whole(q)?0:whole(sum)?1:2;
    E offset=l?neg(c):c;
    if(!l) {
        if(num(q)<-16 || num(q)>16) return 0;
        d=integer(den(s->p));
        w=power(s->t,divide(one(),d));
        v=sub(s->r,c); a=neg(twoc); b=one();
        i=sub(mul(d,sum),one()); m=sub(q,one());
        scale=divide(mul(two(),d),mul(s->n,power(s->b,q)));
    } else {
        d=integer(den(q));
        w=divide(power(s->u,divide(s->n,d)),power(s->t,divide(integer(l),d)));
        i=sub(integer(num(q)),one());
        if(l==1) {
            v=s->t; a=twoc; b=s->b;
            m=sub(sum,one()); scale=divide(mul(two(),d),s->n);
        } else {
            v=divide(twoc,s->t); a=one(); b=neg(s->b);
            m=neg(h); scale=divide(mul(d,power(twoc,h)),mul(s->n,c));
        }
    }
    if(!exact(scale) || !exact(a) || !exact(b) || !exact(m) || !whole(i)) return 0;
    E y=integer(0),z=mul(scale,cas_pow_int(offset,j));
    for(int k=0;k<=j;k++) {
        E term=binomial_rational(w,v,z,i,a,b,d,m);
        if(!term) return 0;
        y=add(y,term);
        if(k<j) {
            z=mul(mul(z,rat(j-k,k+1)),l==2?integer(-2):divide(one(),offset));
            m=l==2?sub(m,one()):add(m,one());
        }
    }
    return y;
}

E risch_binomial611(E f,E x,bool *proved) {
    Quad s;
    if(!locate(&s,f,x,20) || contains_kind(f,REAL)) return 0;
    E g=strip(&s,f,1,20);
    if(!g || s.j<0 || s.j>12 || !num(s.p)) return 0;
    E t=x,scale=one();
    if(s.u!=x) {
        t=var('%');
        if(depends(f,t) || t==x) return 0;
        g=cas_pull_factor(g,x,s.u,t,&scale,NULL);
        if(!g || depends(g,x)) return 0;
    }
    E factor=monomial(g,t,&s.k,1,20);
    if(!factor) return 0;
    scale=mul(scale,factor);
    /* If R+c vanishes at u=0, switch to its nonzero conjugate
       before creating a quotient. For even roots never replace an
       absolute power of u by a signed one. */
    if(num(s.c)<0) {
        E e=mul(s.n,s.p);
        if(den(s.p)%2==0 && num(s.b)<0 && num(s.n)%2==0)
            return fail("No real interval");
        if(exact(e) && (den(s.p)%2 || (num(s.b)>0 && num(e)%2==0))) {
            s.k=add(s.k,e);
            s.t=sub(s.r,s.c);
            s.c=neg(s.c);
            scale=mul(scale,power(s.b,s.p));
            s.p=neg(s.p);
            if(!exact(s.k) || !exact(s.p)) return 0;
        }
    }
    E k1=add(s.k,one()),q=divide(k1,s.n),h=add(s.p,mul(two(),q));
    if(!exact(k1) || !exact(q) || !exact(h) || !exact(add(s.p,q))) return 0;
    E cp=mul(s.c,s.p),cc=mul(s.c,s.c);
    int j=s.j;
    E a=one(),b=integer(0),out=b;
    E H=mul(power(s.u,k1),power(s.t,s.p));
    while(j>0) {
        E root=add(h,integer(j-1));
        if(isint(root,0)) break;
        E step=divide(a,root);
        if(!exact(step)) return 0;
        E r=mul(divide(mul(two(),step),s.n),cas_pow_int(s.r,j-1));
        out=cas_add_mul(out,H,r);
        a=cas_add_mul(b,cp,step);
        b=mul(mul(integer(--j),cc),step);
        if(!exact(a) || !exact(b)) return 0;
    }
    if(!isint(a,0) || !isint(b,0)) {
        if(!whole(q) && !whole(h) && !whole(add(s.p,q))) {
            /* Chebyshev obstruction only on an affine coordinate
               with a definite nonzero multiplier and an open real ray. */
            QFrac u;
            if(num(s.c)>0 && exact(scale) && num(scale) && qf_read(s.u,x,&u) &&
               u.p.d==1 && u.q.d==0) *proved=true;
            return 0;
        }
        if(den(q)>ROOT_DEG || (whole(q) && den(s.p)>ROOT_DEG)) return 0;
        for(int i=0;i<2;i++) if(!isint(i?b:a,0)) {
            E v=primitive(&s,q,h,j-i);
            if(!v) return 0;
            out=cas_add_mul(out,i?b:a,v);
        }
    }
    out=mul(scale,out);
    return contains_kind(out,REAL)?0:out;
}

