/* Real pullbacks of Si, Ci, Ei and Gaussian moments. An elementary
   obstruction is claimed only for an invertible change of variable
   and a certified nonzero residue. Ordinary quadrature can still use
   the special function when no elementary primitive exists. */
#include "qfield.h"
static E z(void) { return integer(0); }
static E o(void) { return integer(1); }
static E two(void) { return integer(2); }
static E sq(E t) { return cas_pow_int(t,2); }
static E root(E t) { return unary(SQRT,t); }
static E slope(E f,E x) {
    if(polynomial_order(f,x)!=1) return 0;
    E m=diff(f,x);
    return cas_strict_sign(m)?m:0;
}
static E exponent(E f) {
    if(op(f)==EXP) return left(f);
    if(op(f)==POW && cas_exact_num(left(f))>0) return mul(unary(LOG,left(f)),right(f));
    return 0;
}
static int integral_kind(int k) {
    return k==EXP?EINT:k==SIN?SINT:k==COS?CINT:0;
}
static E rate(E u,E x,int *sign) {
    E c=o();
    if(op(u)==NEG) { c=integer(-1); u=left(u); }
    if(op(u)==MUL) {
        if(depends(left(u),x)) { c=mul(c,right(u)); u=left(u); }
        else { c=mul(c,left(u)); u=right(u); }
    }
    if(depends(c,x) || !(*sign=cas_strict_sign(c))) return 0;
    E p=exponent(u);
    return p?slope(p,x):0;
}
static bool unbounded(E t) {
    return op(t)==INF || (op(t)==NEG && op(left(t))==INF);
}
static E boundary(int k,E u,E x,E t,int s,int sign) {
    if(!unbounded(t)) return unary(k,subst(u,x,t));
    bool large=(op(t)==INF)==(s>0);
    if(!large) return k==SINT?z():fail("Diverges");
    if(k==EINT && sign>0) return fail("Diverges");
    return k==SINT?mul(rat(sign,2),cas_pi()):z();
}
/* u=C exp(rx+b) has constant logarithmic derivative r. A vanishing
   argument contributes a logarithmic divergence for Ci and Ei. */
static E nested(E f,E x,E l,E h,bool *proved) {
    int k=integral_kind(op(f)),sign;
    if(!k) return 0;
    E u=left(f),m=rate(u,x,&sign);
    if(!m) return 0;
    if(l && !isfinite(numeric(u,x,0))) return 0;
    if(proved) { *proved=true; return 0; }
    if(!l) return divide(unary(k,u),m);
    int s=cas_strict_sign(m);
    E a=boundary(k,u,x,l,s,sign),b=boundary(k,u,x,h,s,sign);
    return divide(sub(b,a),m);
}

/* The positive exponential coordinate also turns a logistic tail into
   an elementary logarithm, evaluated without subtracting infinities. */
static E logistic(E f,E x,E l,E h) {
    if(op(f)!=DIV || depends(left(f),x) || op(right(f))!=ADD) return 0;
    E d=right(f),c=left(d),u=right(d);
    if(depends(c,x)) { E tmp=u; u=c; c=tmp; }
    if(depends(c,x) || cas_strict_sign(c)<=0) return 0;
    int sign;
    E m=rate(u,x,&sign);
    if(!m || sign<0) return 0;
    if(l) {
        if(!isfinite(numeric(u,x,0)) || !isfinite(numeric(left(f),0,0))) return 0;
        bool right=cas_strict_sign(m)>0;
        if(unbounded(right?l:h)) {
            E n=left(f);
            if(!cas_strict_sign(n)) {
                /* The height of the constant tail may vanish exactly. */
                if(isint(n,0) || risch_const_zero68(n)) return z();
                E g=risch_log_product(n,1);
                QFrac c;
                if(g && isfinite(numeric(n,0,0)) && qf_read(g,x,&c) &&
                   !c.p.d && !c.q.d && isint(c.p.c[0],1)) return z();
                return 0;
            }
            return fail("Diverges");
        }
        u=subst(u,x,right?l:h);
        if(!right) m=neg(m);
    }
    E v=unary(LOG,add(o(),divide(c,u)));
    if(!l) v=neg(v);
    return divide(mul(left(f),v),mul(c,m));
}

/* Affine pole times an exponential. F_n=(r F_(n-1)-exp(q)/d^(n-1))
   /((n-1)d'). A finite endpoint is required strictly beyond the pole. */
static E pole(E p,E q,E x,E l,E h,bool *proved) {
    E m=slope(q,x);
    if(!m || op(p)!=DIV || depends(left(p),x)) return 0;
    E d=right(p);
    int n=1;
    if(op(d)==POW && cas_exact_den(right(d))==1) {
        n=num(right(d)); d=left(d);
        if(n<1 || n>8) return 0;
    }
    E a=slope(d,x);
    if(!a) return 0;
    if(proved) { *proved=cas_strict_sign(left(p))!=0; return 0; }
    E t=x;
    if(l) {
        if(!isfinite(numeric(q,x,0))) return 0;
        bool far=unbounded(h);
        t=far?l:h;
        if(unbounded(t)) return fail("Pole in interval");
        E v=subst(d,x,t);
        int s=cas_strict_sign(v);
        if(!s && !isint(v,0)) return 0;
        if(!s || (s==cas_strict_sign(a))!=far) return fail("Pole in interval");
        if((cas_strict_sign(m)>0)==far) return fail("Diverges");
    }
    E b=divide(neg(subst(d,x,z())),a),w=subst(d,x,t);
    E y=mul(unary(EXP,subst(q,x,b)),unary(EINT,divide(mul(m,w),a)));
    y=divide(y,a);
    for(int i=1;i<n;i++) {
        tick();
        y=divide(sub(mul(m,y),divide(unary(EXP,subst(q,x,t)),cas_pow_int(w,i))),cas_scale(i,a));
    }
    return mul(left(p),l && unbounded(h)?neg(y):y);
}

E cas_ray619(E f,E x,E l,E h) {
    if(cas_sum_parameters(f,x)) return 0;
    if(contains_kind(f,IMAG) || contains_kind(f,INF)) return 0;
    E y=nested(f,x,l,h,NULL);
    if(y) return y;
    y=logistic(f,x,l,h);
    if(y) return y;
    if(op(f)==DIV) {
        E q=exponent(left(f));
        if(q) return pole(divide(o(),right(f)),q,x,l,h,NULL);
    }
    return 0;
}

/* In the affine coordinate d=A*x+B, integration by parts gives
   d F(c/d) - c J(c/d), where J'=F'/u. A separate branch handles
   the logarithmic differential dd/d. */
static E reciprocal(E f,E x,bool *proved) {
    E d=0;
    if(op(f)==DIV) { d=right(f); f=left(f); }
    int k=op(f),j=integral_kind(k);
    if(!j) return 0;
    E v=left(f);
    if(d && op(v)==POW && left(v)==d && !depends(right(v),x)) {
        E m=slope(d,x),n=right(v);
        if(!m || !cas_strict_sign(n)) return 0;
        if(proved) { *proved=true; return 0; }
        return divide(unary(j,v),mul(m,n));
    }
    if(op(v)!=DIV || polynomial_order(left(v),x)>1 ||
       polynomial_order(left(v),x)<0 || (d && right(v)!=d)) return 0;
    E u=right(v),a=slope(u,x);
    if(!a) return 0;
    E b=divide(diff(left(v),x),a);
    if((d || k!=EXP) && !isint(b,0)) return 0;
    E c=subst(left(v),x,divide(neg(subst(u,x,z())),a));
    if(!cas_strict_sign(c)) return 0;
    if(proved) { *proved=true; return 0; }
    if(d) return neg(divide(unary(j,v),a));
    E y=unary(k==SIN?CINT:k==COS?SINT:EINT,divide(c,u));
    if(k==EXP) y=mul(unary(EXP,b),y);
    return divide(cas_add_mul(mul(u,f),k==COS?c:neg(c),y),a);
}

/* d=A*x+B, ln(k d) with k>0. The exceptional exponent -1
   must be selected before evaluating Ei(0). */
static E logpower(E f,E x,bool *proved) {
    if(op(f)!=DIV || op(right(f))!=LOG) return 0;
    E p=left(f),u=left(right(f)),m=slope(u,x);
    if(!m) return 0;
    E n=o(),c=o(),r=o();
    if(!depends(p,x)) c=p;
    else {
        if(op(p)==POW && !depends(right(p),x)) { n=add(right(p),o()); p=left(p); }
        else n=two();
        if(p!=u) {
            E a=slope(p,x);
            if(!a) return 0;
            r=divide(a,m);
            if(cas_strict_sign(r)<=0 ||
               !isint(sub(subst(p,x,z()),mul(r,subst(u,x,z()))),0)) return 0;
        }
        c=power(r,sub(n,o()));
    }
    E t=right(f);
    if(isint(n,0)) return divide(mul(c,cas_log_abs(t)),m);
    if(proved) { *proved=cas_strict_sign(n) && cas_strict_sign(c); return 0; }
    E y=divide(mul(c,unary(EINT,mul(n,t))),m);
    if(!cas_strict_sign(n)) {
        if(op(left(f))!=POW || op(right(left(f)))!=VAR) return 0;
        y=piece(node(EQ,right(left(f)),integer(-1)),divide(cas_log_abs(t),mul(m,r)),y);
    }
    return y;
}

/* Solve P=Y'+q'Y+R for a polynomial P and a quadratic q.
   The constant remainder R integrates to erf/erfi. */
static E gaussian(E p,E q,E x,int sign) {
    int n=polynomial_order(p,x);
    if(n<0 || n>12) return 0;
    E v=diff(q,x),a=diff(v,x),b=subst(v,x,z());
    if(!sign) sign=cas_strict_sign(a);
    if(!sign) return 0;
    E *r=cas_dense_poly(p,x,&n),y=z();
    for(int j=n;j>=1;j--) {
        tick();
        E t=divide(r[j],a);
        y=cas_add_mul(t,y,x);
        r[j-1]=cas_sub_mul(r[j-1],t,b);
        if(j>1) r[j-2]=sub(r[j-2],cas_scale(j-1,t));
    }
    y=mul(y,unary(EXP,q));
    if(isint(r[0],0)) return y;
    E h=divide(neg(b),a),w=root(divide(sign<0?neg(a):a,two()));
    E g=unary(sign<0?ERF_FN:ERFI_FN,mul(w,sub(x,h)));
    E c=divide(mul(root(cas_pi()),unary(EXP,subst(q,x,h))),cas_scale(2,w));
    return cas_add_mul(y,mul(c,r[0]),g);
}
static E strip(E f,E x,E *q,bool inv) {
    tick();
    int k=op(f);
    if(k==MUL || k==DIV) {
        E a=strip(left(f),x,q,inv);
        E b=strip(right(f),x,q,inv!=(k==DIV));
        return binary(k,a,b);
    }
    if(k==NEG) return neg(strip(left(f),x,q,inv));
    E t=exponent(f);
    if(!t || !depends(t,x)) return f;
    *q=inv?sub(*q,t):add(*q,t);
    return o();
}
static E exponential(E f,E x) {
    E q=z(),p=strip(f,x,&q,false);
    if(isint(q,0)) return 0;
    int n=polynomial_order(q,x);
    if(n==2) return gaussian(p,q,x,0);
    if(n!=1) return 0;
    E m=slope(q,x);
    if(!m) return 0;
    if(op(p)==LOG) {
        E a=slope(left(p),x);
        if(!a) return 0;
        E y=pole(divide(a,left(p)),q,x,0,0,NULL);
        return y?divide(sub(mul(unary(EXP,q),p),y),m):0;
    }
    bool inv=op(p)==DIV && !depends(left(p),x);
    E r=inv?right(p):p;
    if(op(r)==SQRT) {
        E u=left(r),a=slope(u,x);
        E t=var('|');
        if(!a || t==x || depends(f,t)) return 0;
        E X=divide(sub(sq(t),subst(u,x,z())),a);
        E v=cas_scale(2,divide(inv?left(p):sq(t),a));
        E y=gaussian(v,subst(q,x,X),t,0);
        return y?subst(y,t,r):0;
    }
    return pole(p,q,x,0,0,NULL);
}

static E extra(E f,E x,bool *proved) {
    E y=nested(f,x,0,0,proved);
    if(y || (proved && *proved)) return y;
    y=reciprocal(f,x,proved);
    if(y || (proved && *proved)) return y;
    y=logpower(f,x,proved);
    if(y || (proved && *proved)) return y;
    return logistic(f,x,0,0);
}
E risch_extra619(E f,E x,bool *proved) {
    if(op(f)==DIV && op(right(f))==POW && isint(right(right(f)),2)
       && op(left(right(f)))==COSH && polynomial_order(left(f),x)==1) {
        E u=left(left(right(f))),m=slope(u,x);
        if(m) {
            E v=mul(left(f),unary(TANH,u));
            E b=divide(diff(left(f),x),m);
            return divide(cas_sub_mul(v,b,unary(LOG,unary(COSH,u))),m);
        }
    }
    return extra(f,x,proved);
}
static E primitive(E f,E x,int depth) {
    tick();
    int k=op(f);
    if(depth>5) return 0;
    E a=left(f),b=right(f);
    if(k==NEG) {
        E y=primitive(a,x,depth+1);
        return y?neg(y):0;
    }
    if(k==MUL && (!depends(a,x) || !depends(b,x))) {
        if(depends(a,x)) { E t=a; a=b; b=t; }
        E y=primitive(b,x,depth+1);
        return y?mul(a,y):0;
    }
    if(k==ADD || k==SUB) {
        E y=primitive(a,x,depth+1);
        if(!y) return 0;
        E w=primitive(b,x,depth+1);
        return w?binary(k,y,w):0;
    }
    E y=extra(f,x,NULL);
    if(y) return y;
    if(!contains_kind(f,EXP) && !contains_kind(f,POW)) return 0;
    return exponential(f,x);
}
E cas_special619(E f,E x) {
    CasCheckpoint frame=cas_checkpoint();
    E y=primitive(f,x,0);
    if(!y) { cas_rewind(frame.mem,frame.pool); y=cas_fresnel620(f,x,0,0); }
    if(!y) {
        extern E cas_wave622(E,E);
        cas_rewind(frame.mem,frame.pool);
        y=cas_wave622(f,x);
    }
    if(!y) {
        extern E cas_log_special623(E,E);
        cas_rewind(frame.mem,frame.pool);
        y=cas_log_special623(f,x);
    }
    if(!y && (contains_kind(f,LOG) || contains_kind(f,EXP))) {
        extern E cas_rate623(E,E,bool,bool *);
        bool ignored=false;
        cas_rewind(frame.mem,frame.pool);
        y=cas_rate623(f,x,false,&ignored);
    }
    if(y && contains_kind(y,REAL) && !contains_kind(f,REAL)) y=0;
    scratch_release(frame.mem);
    return retain_expr(frame.pool,y);
}

/* The leading parameter is allowed to change sign. Keep all three
   branches for substitution, including the polynomial at zero. */
E cas_param619(E f,E x) {
    if(((op(f)==POW && isint(right(f),2) && (op(left(f))==SIN || op(left(f))==COS)) ||
        (op(f)==MUL && (op(left(f))==SIN || op(left(f))==COS) &&
                        (op(right(f))==SIN || op(right(f))==COS))) && cas_sum_parameters(f,x)) {
        extern E cas_wave622(E,E);
        return cas_wave622(f,x);
    }
    if((op(f)==SIN || op(f)==COS) && cas_sum_parameters(f,x))
        return cas_fresnel620(f,x,0,0);
    int n=0;
    if(op(f)==MUL) {
        E r=left(f);
        if(op(r)==EXP) { r=right(f); f=left(f); }
        else f=right(f);
        if(op(r)!=POW || left(r)!=x || cas_exact_den(right(r))!=1) return 0;
        n=num(right(r));
        if(n<2 || n>8 || n%2) return 0;
    }
    if(op(f)!=EXP) return 0;
    E q=left(f);
    if(!n && (op(q)==ADD || op(q)==SUB) && polynomial_order(q,x)==2) {
        E d=diff(q,x),a=diff(d,x),b=subst(d,x,z()),c=subst(q,x,z());
        if(!contains_kind(a,VAR)) return 0;
        E flat=mul(x,unary(EXP,c));
        if(!isint(b,0))
            flat=piece(node(EQ,b,z()),flat,divide(unary(EXP,cas_add_mul(c,b,x)),b));
        E r=gaussian(o(),q,x,1),s=gaussian(o(),q,x,-1);
        return piece(node(EQ,a,z()),flat,piece(node(GT,a,z()),r,s));
    }
    bool flip=op(q)==NEG;
    if(flip) q=left(q);
    if(op(q)!=MUL) return 0;
    E a=left(q),p=right(q);
    if(op(a)==POW) { E tmp=p; p=a; a=tmp; }
    if(op(a)==NEG) { a=left(a); flip=!flip; }
    if(op(a)!=VAR || a==x || op(p)!=POW || !isint(right(p),2)) return 0;
    E u=left(p);
    if(n && u!=x) return 0;
    E b=slope(u,x);
    if(!b) return 0;
    E v=flip?neg(a):a;
    E pos=root(v),minus=root(neg(v));
    E g=divide(unary(ERFI_FN,mul(pos,u)),pos);
    E h=divide(unary(ERF_FN,mul(minus,u)),minus);
    E c=divide(root(cas_pi()),cas_scale(2,b));
    g=mul(c,g); h=mul(c,h);
    for(int i=2;i<=n;i+=2) {
        E t=mul(cas_pow_int(x,i-1),f),d=cas_scale(2,v);
        g=divide(sub(t,cas_scale(i-1,g)),d);
        h=divide(sub(t,cas_scale(i-1,h)),d);
    }
    E flat=divide(cas_pow_int(x,n+1),integer(n+1));
    return piece(node(EQ,a,z()),flat,piece(node(flip?LT:GT,a,z()),g,h));
}
