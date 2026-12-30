/* Pullback of a Dirac distribution under a periodic real phase.
   Write u=sin(a*x+b) with a>0, reversing the phase if necessary.
   Differentiating twice and using u delta^(j)(u)=-j delta^(j-1)(u)
   gives the exact recurrence
      delta^(n+2)(u)=(D_x^2/a^2 + (n+1)^2) delta^(n)(u).
   At x_k=(k*pi-b)/a the two initial distributions are delta(x-x_k)/a
   and (-1)^k delta'(x-x_k)/a^2. No zero search or period grid is used. */
#include "impulse.h"
#ifdef CAS_GIII
typedef struct { E a,b,turn,pi,unit; } Wave;
typedef struct { int k; bool hit; } Cut;
static E sq(E v) { return mul(v,v); }

/* Extract exact rational multiples of pi, keeping phases at the
   endpoints symbolic. Floating-point equality is not a boundary test. */
E cas_pi_turns(E v) {
    tick();
    int k=op(v);
    if(k==PI) return integer(1);
    if(isint(v,0)) return v;
    if(k==NEG || k==DIV || k==MUL || k==ADD || k==SUB) {
        E a=left(v),b=right(v),y;
        if(k==MUL && op(a)==NUM) { y=cas_pi_turns(b); return y?mul(a,y):0; }
        y=cas_pi_turns(a);
        if(!y) return 0;
        if(k==NEG) return neg(y);
        if(k==DIV && op(b)==NUM) return divide(y,b);
        if(k==ADD || k==SUB) {
            E z=cas_pi_turns(b);
            if(z) return binary(k,y,z);
        }
    }
    return 0;
}
static E root(const Wave *p,int k) {
    if(p->turn) {
        E v=sub(integer(k),p->turn);
        if(p->unit) return divide(v,p->unit);
        if(op(p->a)==NUM) return mul(divide(v,p->a),p->pi);
        return divide(mul(v,p->pi),p->a);
    }
    return divide(sub(cas_scale(k,p->pi),p->b),p->a);
}
/* The floating estimate chooses a neighbouring index. Compare the
   endpoint to that root before rounding up to the first included index. */
static Cut cut(const Wave *p,E end) {
    double a=numeric(p->a,0,0)*numeric(end,0,0),b=numeric(p->b,0,0);
    if(!(fabs(a)+fabs(b)<1.6e9)) fail("Need finite phase");
    int k=(int)floor((a+b)/3.14159265358979323846+.5);
    if(p->turn) {
        E t=cas_pi_turns(mul(p->a,end));
        if(t) {
            E h=add(t,p->turn);
            if(op(h)==NUM) {
                int i=num(h)/den(h),m=num(h)%den(h);
                return (Cut){i+(m>0),m==0};
            }
        }
    }
    E r=root(p,k);
    E d=sub(end,r);
    if(isint(d,0) || (op(d)==REAL && !scalar(d))) return (Cut){k,true};
    E side=cas_signal(STEP,d,0);
    if(!isint(side,1) && !isint(side,0)) fail("Delta sign unclear");
    return (Cut){k+isint(side,1),false};
}
/* Multiplier for a test function satisfying g''/a^2=z*g. */
static E factor(int n,E z) {
    E y=integer(1);
    for(int j=n-1;j>0;j-=2) {
        tick();
        y=mul(y,add(z,sq(integer(j))));
    }
    return y;
}
/* The unilateral transform includes the whole pulse at the origin.
   Successive impulses have opposite signs precisely for odd n. */
static E train(const Wave *p,E s,int n) {
    int k=cut(p,integer(0)).k;
    E r=root(p,k),z=divide(s,p->a);
    E h=unary(EXP,neg(mul(z,p->pi))),one=integer(1);
    E y=factor(n,sq(z));
    if(n&1) y=mul(k%2?neg(z):z,y);
    if(!isint(r,0)) y=mul(y,unary(EXP,neg(mul(r,s))));
    return divide(y,mul(p->a,(n&1)?add(one,h):sub(one,h)));
}
/* Multiplication by x acts by -d/ds or i*d/dw, including when
   differentiating a frequency-domain impulse. */
static E moments(const Domain *d,E weight,E y) {
    E x=d->x,s=d->w;
    if(!depends(weight,x)) y=mul(y,weight);
    else {
        int depth=scratch_mark(),m;
        if(polynomial_order(weight,x)<0) return fail("Delta weight");
        E *c=cas_dense_poly(weight,x,&m);
        E sum=integer(0);
        for(int j=0;j<=m;j++) {
            tick();
            sum=cas_add_mul(sum,c[j],y);
            if(j<m) y=d->laplace?neg(diff(y,s)):mul(node(IMAG,0,0),diff(y,s));
        }
        y=sum;
        scratch_release(depth);
    }
    return y;
}
static E laplace(const Wave *p,const Domain *d,int n,E weight) {
    E shift=integer(0),x=d->x,s=d->w;
    E a=op(weight)==MUL?left(weight):weight;
    if(op(weight)==MUL && op(right(weight))==EXP) a=right(weight);
    if(op(a)==EXP) {
        shift=diff(left(a),x);
        if(depends(shift,x)) return fail("Delta weight");
        E y=unary(EXP,subst(left(a),x,integer(0)));
        weight=a==weight?y:mul(y,a==left(weight)?right(weight):left(weight));
    }
    E y=moments(d,weight,train(p,s,n));
    return isint(shift,0)?y:subst(y,s,sub(s,shift));
}
/* With F(f)(w)=int f(x) exp(-i*w*x) dx, put z=w/a and p=n%2.
   For sin(a*x+b) the two roots per period give frequency masses
      2 exp(i*b*z) (i*z)^p product(j^2-z^2), z=2k+p,
   with j=n-1,n-3,...>0.  The compact form pi/|a| times delta of
   sin(pi*z/2) or cos(pi*z/2) has mass 2 at each required harmonic.
   It can be differentiated and integrated without truncating a sum. */
static E spectrum(const Wave *p,const Domain *d,E u,int n,E weight) {
    E w=d->w,x=d->x,im=node(IMAG,0,0);
    if(polynomial_order(weight,x)<0)
        return cas_modulated_train(node(DIRAC,u,integer(n)),weight,x,w);
    E z=divide(w,p->a);
    E rate=p->unit?divide(integer(1),p->unit):divide(p->pi,p->a);
    E h=divide(mul(rate,w),integer(2));
    E y=node(DIRAC,unary(n&1?COS:SIN,h),integer(0));
    E scale=p->unit?unary(ABS,rate):divide(p->pi,unary(ABS,p->a));
    E v=factor(n,neg(sq(z)));
    if(n&1) v=mul(z,v);
    /* On z=2k+p a quarter-turn phase has just one real or imaginary
       component. In particular the cosine comb has alternating signs. */
    E t=p->turn;
    if(op(t)==NUM && den(t)<=2) {
        int q=((num(t)%4)*(2/den(t))+8)%4;
        if(q&1) v=mul(v,unary(n&1?SIN:COS,h));
        else if(n&1) v=mul(im,v);
        if((n&1) && (q==1 || q==2)) v=neg(v);
    } else {
        if(n&1) v=mul(im,v);
        E phase=t && p->unit?mul(divide(t,p->unit),w):mul(p->b,z);
        v=mul(v,unary(EXP,mul(im,phase)));
    }
    return moments(d,weight,mul(scale,mul(v,y)));
}
static E interval(const Domain *d,const Wave *p,E weight,int n) {
    E x=d->x,lo=d->lo,hi=d->hi;
    bool rev=numeric(lo,0,0)>numeric(hi,0,0);
    Cut l=cut(p,rev?hi:lo),h=cut(p,rev?lo:hi);
    int count=h.k-l.k;
    E scale=n&1?sq(p->a):p->a;
    if(rev) scale=neg(scale);
    if(!count && l.hit==h.hit) return integer(0);

    /* A Fourier coefficient over a complete period identifies its two
       ends. The geometric sum vanishes except at a matching harmonic.
       A plain interval has no such identification for derivatives. */
    bool constant=!depends(weight,x);
    if(d->series && l.hit && h.hit && (!(n&1) || !(count%2))) {
        E w=constant?integer(0):(op(weight)==COS || op(weight)==SIN)?
            diff(left(weight),x):0;
        if(w && !depends(w,x)) {
            E ratio=divide(w,p->a),period=mul(rat(count,2),ratio);
            if(op(period)==NUM && den(period)==1 && op(ratio)==NUM) {
                if(den(ratio)!=1 || (num(ratio)%2!=0)!=(n%2!=0)) return integer(0);
                E f=n&1?neg(diff(weight,x)):weight;
                E y=mul(integer(count),subst(f,x,root(p,l.k)));
                if((n&1) && l.k%2) y=neg(y);
                return divide(mul(factor(n,neg(sq(ratio))),y),scale);
            }
        }
    }
    if(n && (l.hit || h.hit)) return fail("Delta boundary");
    if(constant) {
        if(n&1) return integer(0);
        E total=rat(2*count+h.hit-l.hit,2);
        return divide(mul(total,mul(weight,factor(n,integer(0)))),scale);
    }
    /* Build the compact polynomial in D_x^2 once. Each root uses the
       same coefficients, with just an alternating overall sign. */
    int mem=scratch_mark(),m=n/2;
    E *c=scratch(((size_t)m+1)*sizeof(E));
    E z=integer(0),y=z;
    c[0]=integer(1);
    for(int i=0;i<m;i++) {
        E f=sq(integer(n-1-2*i));
        c[i+1]=z;
        for(int j=i+1;j>=0;j--)
            c[j]=add(mul(f,c[j]),j?divide(c[j-1],sq(p->a)):z);
    }
    Domain all={.x=x,.lo=neg(node(INF,0,0)),.hi=node(INF,0,0)};
    int saved=mark();
    for(int k=l.k;k<h.k+h.hit;k++) {
        tick();
        E r=root(p,k),v=z;
        for(int j=m;j>=0;j--)
            v=add(v,mul(c[j],impulse_at(&all,r,2*j+(n&1),weight)));
        if((k==l.k && l.hit) || k==h.k) v=divide(v,integer(2));
        y=add(y,(n&1) && k%2?neg(v):v);
        if(mark()-saved>256) y=retain_expr(saved,y);
    }
    scratch_release(mem);
    return divide(y,scale);
}

E impulse_period(const Domain *d,E u,int n,E weight) {
    tick();
    bool ft=d->w && !d->laplace && !d->lo && !d->hi;
    if(op(u)==NEG) {
        E y=impulse_period(d,left(u),n,weight);
        return y && (n&1)?neg(y):y;
    }
    if(op(u)==MUL || op(u)==DIV) {
        E f=left(u),c=right(u);
        if(depends(c,d->x)) {
            if(op(u)==DIV || depends(f,d->x)) return 0;
            c=f; f=right(u);
        }
        E y=impulse_period(d,f,n,weight);
        if(!y) return 0;
        double gain=numeric(c,0,0);
        if(!gain || (!isfinite(gain) && !(ft && contains_kind(c,VAR))))
            return fail("Need real gain");
        E s=mul(unary(ABS,c),cas_pow_int(c,n));
        return op(u)==MUL?divide(y,s):mul(y,s);
    }
    if(op(u)!=SIN && op(u)!=COS) return 0;
    E phase=left(u),a=diff(phase,d->x);
    if(depends(a,d->x) || isint(a,0)) return 0;
    E pi=cas_pi(),b=subst(phase,d->x,integer(0));
    if(op(u)==COS) b=add(b,divide(pi,integer(2)));
    double slope=numeric(a,0,0);
    if(ft) {
        if(!slope || (!isfinite(slope) && !contains_kind(a,VAR)) ||
           (!isfinite(numeric(b,0,0)) && !contains_kind(b,VAR)) ||
           polynomial_order(phase,d->x)!=1) return fail("Need real phase");
        Wave p={a,b,cas_pi_turns(b),pi,cas_pi_turns(a)};
        return spectrum(&p,d,u,n,weight);
    }
    if(!isfinite(slope) || !slope) return fail("Need real phase");
    if(slope<0) { a=neg(a); b=neg(b); }
    if(!d->w && !d->lo) {
        E du=diff(u,d->x);
        if(du==weight || neg(du)==weight) {
            E v=n?node(DIRAC,u,integer(n-1)):node(STEP,u,0);
            return du==weight?v:neg(v);
        }
        /* D(u' delta^(n-1)(u))/a^2 = delta^(n)(u)
           - (n-1)^2 delta^(n-2)(u), terminating exactly at odd n. */
        if(!(n&1) || depends(weight,d->x)) return fail("Need finite interval");
        E z=node(DIRAC,u,integer(0));
        for(int64_t j=2;j<n;j+=2) {
            tick();
            z=add(node(DIRAC,u,integer(j)),mul(sq(integer(j)),z));
        }
        return divide(mul(weight,mul(du,z)),sq(a));
    }
    Wave p={a,b,cas_pi_turns(b),pi,cas_pi_turns(a)};
    E y;
    if(d->w) {
        if(!d->laplace) return fail("Use Fourier series");
        y=laplace(&p,d,n,weight);
    } else if(d->lo && d->hi) y=interval(d,&p,weight,n);
    else return fail("Need finite interval");
    return (n&1) && slope<0?neg(y):y;
}
#endif
