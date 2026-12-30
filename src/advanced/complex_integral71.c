/* Integrate with a real independent variable. For an explicit complex
   integrand split into real components before invoking any real-axis
   rule. In particular ln|Q| is not an antiderivative of Q'/Q when
   Q travels in the complex plane. Both components use the same limits. */
#include "integrate.h"
#define Z integer(0)
#define O integer(1)
typedef struct { E r,i; } Pair;
static E square(E x) { return cas_pow_int(x,2); }
static E norm2(Pair z) { return add(square(z.r),square(z.i)); }
static Pair product(Pair a,Pair b) {
    return (Pair){sub(mul(a.r,b.r),mul(a.i,b.i)),add(mul(a.r,b.i),mul(a.i,b.r))};
}
static Pair quotient(Pair z,Pair w) {
    if(isint(w.i,0)) return (Pair){divide(z.r,w.r),divide(z.i,w.r)};
    if(isint(w.r,0)) return (Pair){divide(z.i,w.i),neg(divide(z.r,w.i))};
    E d=norm2(w);
    Pair a=product(z,(Pair){w.r,neg(w.i)});
    return (Pair){divide(a.r,d),divide(a.i,d)};
}
static __attribute__((noinline)) Pair circular(int k,Pair z) {
    bool hyp=k>=SINH;
    E x=hyp?z.i:z.r,y=hyp?z.r:z.i;
    E c=unary(COS,x),s=unary(SIN,x);
    E u=unary(COSH,y),v=unary(SINH,y);
    if(k==SIN) return (Pair){mul(s,u),mul(c,v)};
    if(k==COS) return (Pair){mul(c,u),neg(mul(s,v))};
    if(k==SINH) return (Pair){mul(v,c),mul(u,s)};
    if(k==COSH) return (Pair){mul(u,c),mul(v,s)};
    E d=add(square(c),square(v));
    E re=divide(mul(s,c),d),im=divide(mul(u,v),d);
    return hyp?(Pair){im,re}:(Pair){re,im};
}
static __attribute__((noinline)) bool split(E f,Pair *out,int depth,int *fuel) {
    tick();
    if(!contains_kind(f,IMAG)) { *out=(Pair){f,Z};return true; }
    if(depth>24 || --*fuel<0) return false;
    int k=op(f);
    if(k==IMAG) { *out=(Pair){Z,O};return true; }
    if(k<ADD || k>ABS) return false;
    E a=left(f),b=right(f);
    Pair v,w;
    if(!split(a,&v,depth+1,fuel)) return false;
    if(k>=ADD && k<=DIV) {
        if(!split(b,&w,depth+1,fuel)) return false;
        if(k==MUL) *out=product(v,w);
        else if(k==DIV) *out=quotient(v,w);
        else *out=(Pair){binary(k,v.r,w.r),binary(k,v.i,w.i)};
    } else if(k==POW && cas_exact_den(b)==1 && num(b)>=-16 && num(b)<=16) {
        int n=num(b);
        Pair p={O,Z};
        for(int j=n<0?-n:n;j;j>>=1) {
            if(j&1) p=product(p,v);
            if(j>1) v=product(v,v);
        }
        *out=n<0?quotient((Pair){O,Z},p):p;
    } else if(k==NEG) *out=(Pair){neg(v.r),neg(v.i)};
    else if(k==ABS) *out=(Pair){unary(SQRT,norm2(v)),Z};
    else if(k==EXP) {
        E r=unary(EXP,v.r);
        *out=(Pair){mul(r,unary(COS,v.i)),mul(r,unary(SIN,v.i))};
    } else if((k>=SIN && k<=TAN) || (k>=SINH && k<=TANH)) *out=circular(k,v);
    else if(k==LOG) {
        int s=cas_strict_sign(v.i);
        E arg;
        if(s) {
            E t=unary(ATAN,divide(v.r,cas_scale(s,v.i)));
            arg=cas_scale(s,sub(divide(cas_pi(),integer(2)),t));
        } else if(cas_strict_sign(v.r)>0) arg=unary(ATAN,divide(v.i,v.r));
        else return false;
        *out=(Pair){divide(unary(LOG,norm2(v)),integer(2)),arg};
    } else return false;
    return true;
}
/* Factor A x+B = A (x+u+i v). On a horizontal line with v!=0
   the change of argument is the difference of two arctangents,
   with no jump at x=-u. With v=0 check the entire segment. */
static bool affine(E f,E x,E *m,E *c) {
    if(!depends(f,x)) { *m=Z; *c=f; return true; }
    if(polynomial_order(f,x)!=1) return false;
    int n;
    E *a=cas_dense_poly(f,x,&n);
    if(n!=1 || op(a[1])!=NUM) return false;
    *m=a[1];*c=a[0];
    return true;
}
static E join(Pair z) { return add(z.r,mul(z.i,node(IMAG,0,0))); }
static Pair primitive(E x,E v) {
    return (Pair){mul(rat(1,2),unary(LOG,add(square(x),square(v)))),
                  neg(unary(ATAN,divide(x,v)))};
}
/* Use a single change of angle, and log1p for a segment far from
   the origin. Evaluate the endpoint nearest zero on the unevaluated
   affine expression: e.g. (1+i)(x-1)+i*eps must retain eps at x=1. */
static __attribute__((noinline)) E stable(E bottom,Pair m,Pair w,E x,E lo,E hi) {
    double a=numeric(lo,0,0),b=numeric(hi,0,0),d=b-a;
    Pair low,high;
    int fuel=72;
    if(!split(subst(bottom,x,lo),&low,0,&fuel) ||
       !split(subst(bottom,x,hi),&high,0,&fuel)) return 0;
    double u=numeric(low.r,0,0),v=numeric(low.i,0,0);
    double s=numeric(high.r,0,0),t=numeric(high.i,0,0);
    double r=hypot(u,v),h=hypot(s,t),sign=1;
    if(!d || !isfinite(d) || !isfinite(r) || !isfinite(h) || r==0 || h==0) return 0;
    if(r>h) {
        double x0=u,y0=v;u=s;v=t;s=x0;t=y0;
        double tmp=r;r=h;h=tmp;d=-d;sign=-1;
    }
    double dx=scalar(m.r),dy=scalar(m.i);
    u/=r;v/=r;s/=h;t/=h;
    double cross=(d/h)*(dy*u-dx*v),dot=u*s+v*t;
    if(!isfinite(cross) || (!cross && dot<=0)) return 0;
    double delta;
    if(h>r*2) delta=log(h)-log(r);
    else {
        double z=(d/r)*(dx*(u+s*(h/r))+dy*(v+t*(h/r)));
        if(!isfinite(z) || z<=-1) return 0;
        delta=0.5*log1p(z);
    }
    Pair y={real(sign*delta),real(sign*atan2(cross,dot))};
    return join(product(w,y));
}
static E line(E *args,int n) {
    E f=args[0],x=args[1];
    if(n==3) return 0;
    E top,bottom;
    if(op(f)==DIV) { top=left(f);bottom=right(f); }
    else if(op(f)==POW && isint(right(f),-1)) { top=O;bottom=left(f); }
    else return 0;
    if(depends(top,x) || !contains_kind(bottom,IMAG)) return 0;
    if(n==4) for(int i=2;i<4;i++)
        if(depends(args[i],x) || contains_kind(args[i],IMAG) ||
           contains_kind(args[i],INF) || !isfinite(numeric(args[i],0,0))) return 0;
    Pair p,q,m,c;
    int fuel=30;
    if(!split(bottom,&q,0,&fuel) || !split(top,&p,0,&fuel) ||
       !affine(q.r,x,&m.r,&c.r) || !affine(q.i,x,&m.i,&c.i) ||
       (isint(m.r,0) && isint(m.i,0))) return 0;
    Pair z=quotient(c,m),w=quotient(p,m);
    E v=z.i;
    if(isint(v,0)) return 0;
    if(n==4 && args[2]==args[3]) return Z;
    if(n==4 && !contains_kind(top,VAR) && !contains_kind(c.r,VAR) && !contains_kind(c.i,VAR) &&
       (contains_kind(bottom,REAL) || contains_kind(bottom,WIDE) ||
        op(v)==REAL || op(args[2])==REAL || op(args[3])==REAL ||
        (op(z.r)==NUM && op(v)==NUM &&
         hypot(scalar(z.r),scalar(v))>1.e4*fabs(numeric(args[3],0,0)-numeric(args[2],0,0))))) {
        E y=stable(bottom,m,w,x,args[2],args[3]);
        if(y) return y;
    }
    E a=add(n==4?args[3]:x,z.r),b=n==4?add(args[2],z.r):0;
    Pair u=primitive(a,v);
    if(n==4) {
        Pair t=primitive(b,v);
        u.r=sub(u.r,t.r);
        u.i=sub(u.i,t.i);
    }
    E regular=join(product(w,u));
    if(cas_strict_sign(v) || (op(v)==REAL && scalar(v)!=0) || op(v)==WIDE) return regular;
    if(!contains_kind(v,VAR)) return 0;
    E other;
    if(n==2) other=mul(join(w),cas_log_abs(a));
    else {
        E side=mul(a,b);
        if(isint(side,0) || cas_strict_sign(side)<0) other=node(DIVERGES,0,0);
        else {
            other=mul(join(w),sub(cas_log_abs(a),cas_log_abs(b)));
            if(!cas_strict_sign(side))
                other=piece(node(LE,side,Z),node(DIVERGES,0,0),other);
        }
    }
    if(contains_kind(top,VAR)) {
        E norm=norm2(p);
        if(op(v)==VAR && depends(norm,v)) norm=subst(norm,v,Z);
        if(isint(norm,0)) other=Z;
        else if(!cas_strict_sign(norm)) other=piece(node(EQ,norm,Z),Z,other);
    }
    return piece(node(EQ,v,Z),other,regular);
}
/* Definite integrals of functions with principal-value cuts.
   Evaluate primitive limits on each side of the cut. At the endpoint
   of a segment the sign is determined by its INTERIOR. For atan use
   the two translated logs; their singular endpoints have finite
   primitive limits. The argument is affine in the real variable. */
static int direction(E a) {
    if(isint(a,0) || (op(a)==REAL && scalar(a)==0)) return 0;
    if(op(a)==NUM || op(a)==REAL || op(a)==WIDE) return scalar(a)<0?-1:1;
    int s=cas_strict_sign(a);
    return s?s:2;
}
static E const_i(void) { return node(IMAG,0,0); }
static E edge(int k,E e,Pair w,int side) {
    E x=w.r,z=join(w);
    int a=direction(x),b=direction(w.i);
    if(b==2 || (!b && a==2)) return 0;
    if(!a && !b && (k==LOG || k==POW)) {
        if(k==POW && num(e)<0) return fail("Diverges");
        return Z;
    }
    E hp=divide(cas_pi(),integer(2));
    if(k==LOG) {
        E v;
        if(!b && a<0) v=add(unary(LOG,neg(x)),mul(cas_scale(side,cas_pi()),const_i()));
        else v=unary(LOG,z);
        return mul(z,sub(v,O));
    }
    if(k==POW) {
        E v;
        if(!b && a<0) {
            E u=mul(e,cas_pi());
            v=mul(power(neg(x),e),add(unary(COS,u),mul(cas_scale(side,unary(SIN,u)),const_i())));
        } else v=power(z,e);
        return divide(v,e);
    }
    E v;
    if(!b && fabs(numeric(x,0,0))>1) {
        E r=cas_scale(a,x),d=unary(SQRT,sub(square(r),O));
        E l=unary(LOG,add(r,d));
        v=add(mul(r,hp),mul(cas_scale(side,sub(mul(x,l),cas_scale(a,d))),const_i()));
    } else v=add(mul(z,unary(ASIN,z)),unary(SQRT,sub(O,square(z))));
    return k==ACOS?sub(mul(hp,z),v):v;
}
static E crossing(int k,E e,Pair m,Pair c,E lo,E hi) {
    Pair a={cas_add_mul(c.r,m.r,lo),cas_add_mul(c.i,m.i,lo)};
    Pair b={cas_add_mul(c.r,m.r,hi),cas_add_mul(c.i,m.i,hi)};
    int l=direction(a.i),r=direction(b.i);
    if(l==2 || r==2 || (!l && !r)) return 0;
    E start=edge(k,e,a,l?l:r),end=edge(k,e,b,r?r:l);
    if(!start || !end) return 0;
    E y=sub(end,start);
    if(l*r<0) {
        E x=sub(c.r,mul(m.r,divide(c.i,m.i)));
        if(direction(x)==2) return 0;
        Pair cut={x,Z};
        E before=edge(k,e,cut,l),after=edge(k,e,cut,r);
        if(!before || !after) return 0;
        y=add(y,sub(before,after));
    }
    return y;
}
static E path(E *args) {
    E f=args[0],x=args[1],lo=args[2],hi=args[3],e=0;
    int k=op(f);
    E arg=left(f);
    if(k==DIV && isint(arg,1) && op(right(f))==SQRT) {
        k=POW;e=rat(1,2);arg=left(right(f));
    } else if(k==SQRT) { k=POW;e=rat(3,2); }
    else if(k==POW && op(right(f))==NUM && den(right(f))>1) {
        e=add(O,right(f));
        if(op(e)!=NUM) return 0;
    } else if(k!=LOG && k!=ASIN && k!=ACOS && k!=ATAN) return 0;
    if(contains_kind(lo,IMAG) || contains_kind(hi,IMAG) ||
       !isfinite(numeric(lo,0,0)) || !isfinite(numeric(hi,0,0))) return 0;
    Pair w,m,c;
    int fuel=24;
    if(!split(arg,&w,0,&fuel) || !affine(w.r,x,&m.r,&c.r) ||
       !affine(w.i,x,&m.i,&c.i) || contains_kind(c.r,VAR) || contains_kind(c.i,VAR) ||
       (isint(m.r,0) && isint(m.i,0))) return 0;
    if(lo==hi) return Z;
    E y;
    if(k==ATAN) {
        E a=crossing(LOG,0,(Pair){neg(m.i),m.r},(Pair){sub(O,c.i),c.r},lo,hi);
        E b=crossing(LOG,0,(Pair){m.i,neg(m.r)},(Pair){add(O,c.i),neg(c.r)},lo,hi);
        y=a&&b?mul(rat(-1,2),add(a,b)):0;
    } else y=crossing(k,e,m,c,lo,hi);
    return y?divide(y,join(m)):0;
}
static E component(const char *method,E f,const E *args,int count) {
    if(isint(f,0)) return Z;
    E p[4]={f,args[1]};
    for(int j=2;j<count;j++) p[j]=args[j];
    CasCheckpoint cp=cas_checkpoint();
    E result=analysis(method,p,count);
    scratch_release(cp.mem);
    return retain_expr(cp.pool,result);
}
E cas_complex_integral71(const char *method,E *args,int count) {
    CasCheckpoint cp=cas_checkpoint();
    if(count==4) for(int j=2;j<4;j++) {
        if(depends(args[j],args[1])) return fail("Bound uses variable");
        if(contains_kind(args[j],IMAG)) return fail("Need real bounds");
    }
    E y=line(args,count);
    if(!y && count==4) {
        E f=args[0],scale=O;
        for(int j=0;j<6;j++) {
            if(op(f)==MUL && !depends(left(f),args[1])) { scale=mul(scale,left(f));f=right(f); }
            else if(op(f)==MUL && !depends(right(f),args[1])) { scale=mul(scale,right(f));f=left(f); }
            else if(op(f)==DIV && !depends(right(f),args[1])) { scale=divide(scale,right(f));f=left(f); }
            else if(op(f)==NEG) {scale=neg(scale);f=left(f);}
            else break;
        }
        E a[4]={f,args[1],args[2],args[3]};
        y=path(a);
        if(y && !isint(scale,1)) y=mul(y,scale);
    }
    scratch_release(cp.mem);
    if(y) return retain_expr(cp.pool,y);
    rewind_pool(cp.pool);
    Pair z;
    int fuel=64;
    if(!split(args[0],&z,0,&fuel)) {
        cas_rewind(cp.mem,cp.pool);
        return 0;
    }
    E u=component(method,z.r,args,count);
    E v=component(method,z.i,args,count);
    if(!u || !v) return fail("Complex integral");
    y=add(u,mul(v,node(IMAG,0,0)));
    scratch_release(cp.mem);
    return retain_expr(cp.pool,y);
}

