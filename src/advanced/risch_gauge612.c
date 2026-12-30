/* Hyperexponential gauge W = product a_j^b_j exp(h). Over the
   lower differential field seek D(W R) = W U. Test low-degree
   numerators and adjacent pole orders by the exact equation
      U = D R + R (D h + sum b_j D a_j/a_j + D b_j log a_j).
   No independence of radicals is needed. Failure is inconclusive. */
#include "qfield.h"
#include "wave.h"
extern bool risch_identity611(E,E);
enum { WIDTH=6 };
typedef struct {
    E x,w,rate,L,base[WIDTH];
    int n,budget;
} Gauge;

/* Bound non-polynomial quotient-rule expansion before taking another
   derivative. A large tree can consist of very few shared nodes. */
static bool bounded(E f,int *leftover) {
    if(!f) return true;
    int k=op(f);
    if(--*leftover<0 || (k>NEG && k<SIN) || k>ABS || k==REAL || k==IMAG || k==INF) return false;
    return bounded(left(f),leftover) && bounded(right(f),leftover);
}

static E one(void) { return integer(1); }
static E split(Gauge *g,E f,bool inverted) {
    if(--g->budget<0) return 0;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==NEG || k==MUL || k==DIV) {
        E u=split(g,a,inverted);
        if(!u || k==NEG) return u?neg(u):0;
        E v=split(g,b,inverted!=(k==DIV));
        return v?binary(k,u,v):0;
    }
    if((k!=EXP && k!=SQRT && k!=POW) ||
       (k==POW && cas_exact_den(b)==1) || !depends(f,g->x)) return f;
    E r=diff(a,g->x);
    if(k!=EXP) {
        if(k==SQRT) b=rat(1,2);
        if(isint(a,0)) return 0;
        r=divide(mul(b,r),a);
        if(depends(b,g->x)) {
            if(!depends(a,g->x) && cas_strict_sign(a)!=1) return 0;
            E l=unary(LOG,a);
            if(op(a)==NUM && !isint(a,1)) g->L=l;
            r=add(r,mul(diff(b,g->x),l));
        }
        if(depends(a,g->x)) {
            if(g->n==WIDTH) return 0;
            g->base[g->n++]=a;
        }
    }
    g->rate=inverted?sub(g->rate,r):add(g->rate,r);
    g->w=binary(inverted?DIV:MUL,g->w,f);
    return one();
}

/* For W=b^q, D=(1/q') d/dx, A=U/q', solve (D+L)R=A,
   L=log b. A cycle D^k A = c D^j A closes the integration by
   parts recurrence exactly, including the polynomial case c=0.
   b is a positive rational unequal to 1; L is transcendental,
   so the denominator cannot vanish for rational c. */
extern E risch_cancel_factor_product(E,E);
static E normalize(E y,E d,E x) {
    E h=risch_cancel_factor_product(y,d);
    if(h) return h;
    h=qf_proportion(y,d,x);
    if(h) return h;
    if(op(d)==DIV) {
        h=qf_proportion(y,left(d),x);
        if(h) return mul(h,right(d));
    }
    return divide(y,d);
}
static E cycle(E u,E w,E x) {
    E b=left(w),q=right(w);
    if(op(w)!=POW || cas_exact_num(b)<=0 || isint(b,1)) return 0;
    E l=unary(LOG,b),d=diff(q,x);
    if(isint(d,0) || contains_kind(d,REAL)) return 0;
    E r[7]={normalize(u,d,x)};
    for(int i=0;i<6;i++) {
        tick();
        int saved=mark();
        QFrac p;
        if(qf_read(r[i],x,&p)) r[i]=qf_expr(&p,x);
        if(contains_kind(r[i],REAL)) return 0;
        r[i]=retain_expr(saved,r[i]);
        int room=96;
        if(!bounded(r[i],&room)) return 0;
        E y=diff(r[i],x);
        if(contains_kind(y,REAL)) return 0;
        r[i+1]=normalize(y,d,x);
        room=224;
        if(!bounded(r[i+1],&room)) return 0;
        int j=i;
        E c=integer(0);
        if(!risch_identity611(r[i+1],x)) {
            for(;j>=0;j--) if((c=qf_proportion(r[i+1],r[j],x))) break;
            if(j<0) continue;
        }
        /* Fold the cycle backwards, then the preperiod. */
        E v=r[i],m=l;
        for(int k=i-1;k>=j;k--) {
            v=sub(mul(m,r[k]),v);
            m=mul(m,l);
        }
        v=divide(v,(i-j)%2?sub(m,c):add(m,c));
        while(j) v=divide(sub(r[--j],v),l);
        return mul(w,v);
    }
    return 0;
}

/* Write f=W(S sin(u)+C cos(u)). For the primitive with amplitudes A,B
       S=A'+r A-d B, C=B'+r B+d A,  r=W'/W, d=u'.
   When both rates are rational use the coupled polynomial solver. In
   general, project these equations onto a coefficient outside Q(x).
   The derivative terms drop out for rational amplitudes, leaving a 2x2
   algebraic system. Its solution is only a candidate: check *both*
   identities before accepting it. This needs no independence hypothesis
   about the radical or elementary generators. */
extern E risch_wave_rates(E,Wave,E,const QPoly *,bool *);

static E letter_of(E f,E x) {
    int k=op(f);
    if(f==x || k==NUM) return 0;
    if(k<ADD || k>NEG || (k==POW && (cas_exact_den(right(f))!=1))) return f;
    E t=letter_of(left(f),x);
    return t || !right(f)?t:letter_of(right(f),x);
}

/* Two formal specializations define a Q(x)-linear difference map on
   expressions regular at both. Use raw nodes; qf_read rejects a zero
   denominator, inexact arithmetic or excessive degree at either end. */
static E image(E f,E x,E t,E value) {
    int k=op(f);
    if(f==x || k==NUM) return f;
    E b=right(f);
    if(k<ADD || k>NEG || (k==POW && (cas_exact_den(b)!=1)))
        return f==t?value:one();
    return node(k,image(left(f),x,t,value),b?image(b,x,t,value):0);
}

static E rational(E f,E x) {
    int saved=mark();
    QFrac p;
    return retain_expr(saved,qf_read(f,x,&p)?qf_expr(&p,x):0);
}

static E project(E f,E x,E t) {
    E a=image(f,x,t,one()),b=image(f,x,t,integer(-1));
    return a==b?integer(0):rational(node(SUB,a,b),x);
}

static bool check(E a,E b,E r,E d,E s,E x) {
    int saved=mark();
    E z=sub(add(diff(a,x),mul(r,a)),mul(d,b));
    bool ok=!contains_kind(z,REAL) && risch_identity611(sub(z,s),x);
    rewind_pool(saved);
    return ok;
}

static E constant_form(E a) {
    E b=risch_const68(a);
    return b?b:a;
}

/* Avoid introducing a squared denominator for c/H^n. */
static E slope(E f,E x) {
    E q=right(f),n=right(q);
    if(op(f)==DIV && !depends(left(f),x) && op(q)==POW &&
       cas_exact_den(n)==1 && num(n)>1 && num(n)<255)
        return divide(mul(mul(neg(n),left(f)),diff(left(q),x)),power(left(q),add(n,one())));
    return diff(f,x);
}

/* Strip only multiplicative constants; qf_read checks the rest. */
static E strip(E f,E x,E *c,bool inv) {
    int k=op(f);
    if(!depends(f,x)) {
        if(inv && isint(f,0)) return 0;
        *c=binary(inv?DIV:MUL,*c,f);
        return one();
    }
    if(k!=NEG && k!=MUL && k!=DIV) return f;
    E p=strip(left(f),x,c,inv);
    if(!p || k==NEG) return p?neg(p):0;
    E q=strip(right(f),x,c,inv!=(k==DIV));
    return q?node(k,p,q):0;
}

static bool nonzero(E c) {
    if(op(c)==MUL) return nonzero(left(c)) && nonzero(right(c));
    if(op(c)==POW && op(right(c))==NUM && cas_strict_sign(left(c))==1) return true;
    return cas_strict_sign(c)!=0;
}

/* If r+i*d=(alpha+i*beta)*h, h in Q(x), try the finite series
     sum (-1)^j (alpha+i*beta)^(-1-j) D^j ((S+i*C)/h)
   where D=(1/h)d/dx. Exact termination certifies the two equations.
   Only rational quotients in x survive in the iterates; in particular
   avoid poles at zeros of h that cancel from the expression. */
static E finite_mode(Wave w,E r,E d,E x) {
    E beta=one(),alpha=one();
    E h=strip(d,x,&beta,false),k=strip(r,x,&alpha,false);
    if(!h || !k || !(h=rational(h,x)) || isint(h,0)) return 0;
    if(!isint(alpha,0)) {
        E q=qf_proportion(k,h,x);
        if(!q) return 0;
        alpha=mul(alpha,q);
    }
    E det=add(mul(alpha,alpha),mul(beta,beta));
    if(isint(det,0) || contains_kind(det,REAL) ||
       (!nonzero(alpha) && !nonzero(beta))) return 0;
    E p=rational(node(DIV,w.s,h),x),q=rational(node(DIV,w.c,h),x);
    E a=integer(0),b=a,m=one(),n=a;
    for(int j=0;j<4 && p && q;j++) {
        E u=constant_form(divide(add(mul(alpha,m),mul(beta,n)),det));
        E v=constant_form(divide(sub(mul(alpha,n),mul(beta,m)),det));
        if(contains_kind(u,REAL) || contains_kind(v,REAL)) return 0;
        a=add(a,sub(mul(u,p),mul(v,q)));
        b=add(b,add(mul(v,p),mul(u,q)));
        m=neg(u); n=neg(v);
        if(!depends(p,x) && !depends(q,x))
            return add(mul(a,unary(SIN,w.u)),mul(b,unary(COS,w.u)));
        p=rational(node(DIV,diff(p,x),h),x);
        q=rational(node(DIV,diff(q,x),h),x);
    }
    return 0;
}

static E amplitudes(E f,const Gauge *g) {
    Wave w;
    E x=g->x,r=g->rate;
    if(!wave_collect(f,x,&w,true) || !w.u || !depends(w.u,x)) return 0;
    E d=slope(w.u,x);
    int room=160;
    if(!bounded(d,&room) || !bounded(r,&room) ||
       contains_kind(w.s,REAL) || contains_kind(w.c,REAL)) return 0;
    d=constant_form(d);
    r=constant_form(r);
    w.s=constant_form(w.s);
    w.c=constant_form(w.c);
    E t=letter_of(d,x);
    if(!t) t=letter_of(r,x);
    if(!t) {
        bool ignored=false;
        QPoly h;
        qp_set(&h,one());
        E v=risch_wave_rates(r,w,x,&h,&ignored);
        return v?mul(v,g->w):0;
    }
    if(!letter_of(w.s,x) && !letter_of(w.c,x)) {
        E y=finite_mode(w,r,d,x);
        return y && !contains_kind(y,REAL)?mul(y,g->w):0;
    }
    E u=project(r,x,t),v=project(d,x,t);
    if(!u || !v || (isint(u,0) && isint(v,0))) return 0;
    E p=project(w.s,x,t),q=project(w.c,x,t);
    if(!p || !q) return 0;
    E a,b;
    if(isint(u,0)) {
        a=divide(q,v);
        b=neg(divide(p,v));
    } else if(isint(v,0)) {
        a=divide(p,u);
        b=divide(q,u);
    } else {
        E det=add(mul(u,u),mul(v,v));
        if(isint(det,0)) return 0;
        a=divide(add(mul(p,u),mul(q,v)),det);
        b=divide(sub(mul(q,u),mul(p,v)),det);
    }
    a=rational(a,x);
    b=rational(b,x);
    if(!a || !b || !check(a,b,r,d,w.s,x) || !check(b,a,r,neg(d),w.c,x)) return 0;
    return mul(add(mul(a,unary(SIN,w.u)),mul(b,unary(COS,w.u))),g->w);
}

/* On each open component q=1+e*v(theta)>0, the principal real root
   W=sqrt(q) and H=e*v_theta/W satisfy W'=theta'/2 H, H'=-theta'/2 W.
   Keep the original root: the sign of the half-angle changes between
   components. The integration constants must not be shared across zeros. */
E risch_half614(E input,E x) {
    int room=160;
    if(scratch_available()<8200 || !bounded(input,&room) || !contains_kind(input,SQRT) ||
       (!contains_kind(input,SIN) && !contains_kind(input,COS)))
        return 0;
    Gauge g={.x=x,.w=one(),.rate=integer(0),.budget=48};
    E f=split(&g,input,false),w=g.w;
    if(!f || g.n!=1 || contains_kind(f,REAL)) return 0;
    bool inverse=op(w)==DIV && isint(left(w),1);
    if(inverse) w=right(w);
    if(op(w)!=SQRT) return 0;
    E q=left(w),v=right(q);
    bool minus=op(q)==SUB;
    if(op(q)==ADD && isint(v,1)) v=left(q);
    else if((!minus && op(q)!=ADD) || !isint(left(q),1)) return 0;
    if(op(v)!=SIN && op(v)!=COS) return 0;
    E u=left(v),a,b,y;
    E h=unary(op(v)==SIN?COS:SIN,u);
    if(minus!=(op(v)==COS)) h=neg(h);
    if(inverse) {
        /* W^2+H^2=2, so D log((sqrt(2)+H)/W)=-theta'/(sqrt(2) W). */
        E c=qf_proportion(f,diff(u,x),x),z=unary(SQRT,integer(2));
        if(!c) return 0;
        y=mul(neg(mul(c,z)),unary(LOG,divide(add(mul(z,w),h),q)));
    } else {
        bool ignored=false;
        if(!wave_pair(divide(u,integer(2)),f,integer(0),x,&a,&b,&ignored)) return 0;
        y=add(mul(a,w),divide(mul(b,h),w));
    }
    if(contains_kind(y,REAL)) return 0;
    return piece(node(GT,q,integer(0)),y,node(NO_REAL,0,0));
}

E risch_gauge612(E f,E x) {
    if(op(f)==NEG) {
        E y=risch_gauge612(left(f),x);
        return y?neg(y):0;
    }
    int room=160;
    bool sum=op(f)==ADD || op(f)==SUB;
    if((!sum && op(f)!=MUL && op(f)!=DIV) || scratch_available()<8200 ||
       !bounded(f,&room)) return 0;
    if(sum && !contains_kind(f,SIN) && !contains_kind(f,COS)) return 0;
    Gauge g={.x=x,.w=one(),.rate=integer(0),.budget=48};
    E u=split(&g,sum?left(f):f,false);
    if(sum) {
        Gauge h={.x=x,.w=one(),.rate=integer(0),.budget=48};
        E v=split(&h,right(f),false);
        if(!v || !u || h.w!=g.w) return 0;
        u=binary(op(f),u,v);
    }
    if(!u || contains_kind(g.rate,REAL) || contains_kind(u,REAL)) return 0;
    int saved=mark();
    if(!sum && !g.n && g.L) {
        E y=cycle(u,g.w,x);
        if(y) return y;
        rewind_pool(saved);
    }
    if(!sum && g.n) for(int j=-2;j<2*g.n;j++) {
        E t=j==-2?one():j==-1?x:g.base[j/2];
        if(j>=0 && j%2) t=mul(x,t);
        E test=add(diff(t,x),mul(t,g.rate));
        if(!contains_kind(test,REAL)) {
            E c=0;
            if(risch_identity611(sub(test,u),x)) c=one();
            else if(g.L && risch_identity611(cas_sub_mul(test,g.L,u),x)) c=divide(one(),g.L);
            else c=qf_proportion(u,test,x);
            if(c) {
                E y=mul(c,mul(t,g.w));
                if(!contains_kind(y,REAL)) return y;
            }
        }
        rewind_pool(saved);
    }
    return contains_kind(u,SIN) || contains_kind(u,COS)?amplitudes(u,&g):0;
}
