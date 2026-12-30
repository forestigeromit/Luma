/* Integrate an affine harmonic through an absolute value. The phase
   is in radians, including when the input angle was in degrees.
   Exact turn counts keep endpoint contacts independent of rounding. */
#include "integrate.h"
#ifdef CAS_GIII
extern bool cas_collect_wave73(E,E,E *);
#define Z integer(0)
#define O integer(1)
static E sq(E u) { return cas_pow_int(u,2); }
static E twice(E v) { return cas_scale(2,v); }
static E test(int k,E a,E b,E y,E n) { return piece(node(k,a,b),y,n); }
static E magnitude(E a) {
    int s=cas_strict_sign(a);
    return s>0?a:s<0?neg(a):unary(ABS,a);
}
/* Do not remove a parameter domain restriction when dropping a phase
   or cancelling terms over a complete period. */
static bool safe(E f) {
    tick();
    int k=op(f);
    if(k<ADD) return k==NUM || k==VAR || k==PI || k==EULER;
    E a=left(f),b=right(f);
    if(k==ABS || k==NEG || k==SIN || k==COS || k==EXP) return safe(a);
    if(k==SQRT) return safe(a) && cas_strict_sign(a)>0;
    if(k==POW) return cas_exact_den(b)==1 && num(b)>0 && safe(a);
    if(k==DIV) return safe(a) && safe(b) && cas_strict_sign(b)!=0;
    return (k==ADD || k==SUB || k==MUL) && safe(a) && safe(b);
}
/* On a monotone half turn the only cut has cosine t/r. The signed
   endpoint integrals give pi*|t| for |t|>=r. Inside the range, the
   area is 2(sqrt(r^2-t^2)+t asin(t/r)). */
static E interior(E t,E r,E rr) {
    if(op(t)==NEG) t=left(t);
    E s=unary(SQRT,sub(rr,sq(t)));
    return twice(cas_add_mul(s,t,unary(ASIN,divide(t,r))));
}
static E balanced(E t,E r,E rr,int count) {
    E h=magnitude(t),outer=mul(cas_pi(),h);
    if(isint(r,0)) return cas_scale(count,outer);
    if(isint(t,0)) return cas_scale(count,twice(r));
    E turn=test(GE,h,r,outer,interior(t,r,rr));
    return cas_scale(count,turn);
}
/* p positive and n negative sine quadrants. Each opposite pair is
   a monotone half turn in distribution. For a surplus quadrant the
   wave has one sign, so only the opposite offset can have a cut. */
static E quadrants(E a,E b,int p,int n) {
    if(p<n) { int tmp=p;p=n;n=tmp; b=neg(b); }
    E pi=cas_pi(),r=magnitude(b),rr=sq(b);
    if(p==n) return balanced(a,r,rr,p);
    if(isint(a,0)) return cas_scale(p+n,r);
    if(isint(r,0)) return mul(rat(p+n,2),mul(pi,magnitude(a)));
    int sign=cas_strict_sign(b);
    if(!n && sign) {
        E t=sign>0?neg(a):a;
        E peak=cas_scale(p,r),offset=mul(mul(rat(p,2),pi),t);
        E area=sub(unary(SQRT,sub(rr,sq(t))),mul(t,unary(ACOS,divide(t,r))));
        E upper=sub(offset,peak);
        return test(LE,t,Z,sub(peak,offset),test(GE,t,r,upper,add(upper,twice(cas_scale(p,area)))));
    }
    E u=magnitude(a),h=mul(pi,u),d=mul(rat(1,2),h);
    E q=add(d,r),turn=interior(a,r,rr);
    E both=mul(a,b);
    if(!n) return cas_scale(p,test(GE,both,Z,q,test(GE,u,r,sub(d,r),sub(turn,q))));
    E outside=mul(rat(p+n,2),h),delta=cas_scale(p-n,r);
    E same=add(cas_scale(n,turn),cas_scale(p-n,q));
    E opposite=sub(cas_scale(p,turn),cas_scale(p-n,q));
    return test(GE,both,Z,test(GE,u,r,add(outside,delta),same),
                test(GE,u,r,sub(outside,delta),opposite));
}
/* An odd half turn can start away from a zero or extremum.
   Reflect its midpoint to make the cosine coefficient d nonnegative
   and negate the whole operand to make the sine coefficient e positive.
   Its arch peaks at delta=acos(d/r). The two endpoint values before
   subtracting t are d and -d. The middle case crosses just once. */
static E tilted(E t,E d,E e,E r,E rr,int pairs) {
    E pi=cas_pi(),base=sub(twice(e),mul(pi,t));
    E s=unary(SQRT,sub(rr,sq(t))),angle=unary(ACOS,divide(t,r));
    E cap=twice(sub(s,mul(t,angle))),delta=unary(ACOS,divide(d,r));
    E once=cas_add_mul(cap,t,sub(pi,twice(delta)));
    E y=test(LE,t,neg(d),base,test(GE,t,r,neg(base),
             test(LT,t,d,once,sub(twice(cap),base))));
    return pairs?add(balanced(t,r,rr,pairs),y):y;
}
static E turns(E a,E b,E c,E start,int q) {
    bool sine=isint(b,0),cosine=isint(c,0);
    E v=sine?c:b,rr=sine || cosine?sq(v):add(sq(b),sq(c));
    E r=sine || cosine?magnitude(v):unary(SQRT,rr);
    if(!(q%4) || (!(q%2) && isint(a,0))) return balanced(a,r,rr,q/2);
    E l=cas_pi_turns(start);
    if((sine || cosine) && op(l)==NUM && den(l)<=2) {
        int j=(num(l)%4)*(2/den(l))+(cosine?1:0);
        int p=2*(q/4);
        for(int i=0;i<q%4;i++) if((j+8+i)%4<2) p++;
        return quadrants(a,v,p,q-p);
    }
    if(q%2) return 0;
    E sn=unary(SIN,start),cs=unary(COS,start);
    E d=add(mul(b,cs),mul(c,sn)),e=sub(mul(c,cs),mul(b,sn));
    if(isint(e,0)) return balanced(a,r,rr,q/2);
    if(isint(d,0)) return quadrants(a,e,q/2+1,q/2-1);
    int s=cas_strict_sign(e);
    if(!s) {
        E m=magnitude(d);
        E positive=tilted(neg(a),m,e,r,rr,q/2-1);
        E negative=tilted(a,m,neg(e),r,rr,q/2-1);
        return test(GE,e,Z,positive,negative);
    }
    return tilted(s>0?neg(a):a,magnitude(d),magnitude(e),r,rr,q/2-1);
}
static E rate(E u,E x) {
    if(polynomial_order(u,x)!=1) return 0;
    int d;
    E *p=cas_dense_poly(u,x,&d);
    return d==1?p[1]:0;
}
/* Integral of an unclipped branch for min/max. */
static E wave_sum(E f,E x,E lo,E hi) {
    E v[4];
    if(!cas_collect_wave73(f,x,v)) return 0;
    E y=mul(v[0],sub(hi,lo));
    if(!v[3]) return y;
    E k=rate(v[3],x);
    if(!k || !cas_strict_sign(k)) return 0;
    E l=subst(v[3],x,lo),h=subst(v[3],x,hi);
    E b=mul(v[1],sub(unary(SIN,h),unary(SIN,l)));
    E c=mul(v[2],sub(unary(COS,l),unary(COS,h)));
    return add(y,divide(add(b,c),k));
}
/* A single increasing or decreasing branch needs one inverse only
   at an interior level. The other two cases use its signed integral.
   The endpoint integral of log at zero is understood as its limit. */
static E atom(E f,E x) {
    tick();
    if(!depends(f,x)) return 0;
    int k=op(f);
    if(k==EXP || k==LOG || k==SQRT || k==SINH || k==SIN || k==COS) return f;
    if(k<ADD || k>NEG) return 0;
    E v=atom(left(f),x);
    return v || !right(f)?v:atom(right(f),x);
}
static E primitive(int k,E v,E y) {
    switch(k) {
        case EXP:return y;
        case LOG:return isint(v,0)?Z:mul(v,sub(y,O));
        case SQRT:return mul(rat(2,3),mul(v,y));
        case SINH:return unary(COSH,v);
        case SIN:return neg(unary(COS,v));
        default:return unary(SIN,v);
    }
}
static E contact(int k,E t) {
    switch(k) {
        case EXP:return isint(t,0)?Z:sub(t,mul(t,unary(LOG,t)));
        case LOG:return neg(unary(EXP,t));
        case SQRT:return mul(rat(-1,3),cas_pow_int(t,3));
        case SINH: {
            E r=unary(SQRT,add(O,sq(t)));
            return sub(r,mul(t,unary(LOG,add(t,r))));
        }
        case SIN:return sub(neg(unary(SQRT,sub(O,sq(t)))),mul(t,unary(ASIN,t)));
        default:return sub(unary(SQRT,sub(O,sq(t))),mul(t,unary(ACOS,t)));
    }
}
static bool between(E x,int l,int h) {
    E t=cas_pi_turns(x);
    if(op(t)==NUM) return 2*(int64_t)num(t)>=(int64_t)l*den(t) &&
        2*(int64_t)num(t)<=(int64_t)h*den(t);
    if(op(x)!=NUM) return false;
    /* A certified inner bound for pi, sufficient at 0, 1, 2, 3. */
    int64_t y=212*(int64_t)num(x);
    return y>=333*(int64_t)l*den(x) && y<=333*(int64_t)h*den(x);
}
static E monotone(E g,E x,E lo,E hi) {
    E f=atom(g,x);
    if(!f || polynomial_order(g,f)!=1) return 0;
    int d;
    E *p=cas_dense_poly(g,f,&d);
    if(d!=1 || depends(p[0],x) || depends(p[1],x) || isint(p[1],0) ||
       !safe(p[0]) || !safe(p[1]) || !safe(left(f))) return 0;
    E k=rate(left(f),x);
    int sign=k?cas_strict_sign(k):0;
    if(!sign || contains_kind(lo,VAR) || contains_kind(hi,VAR)) return 0;
    E l=subst(left(f),x,sign>0?lo:hi),h=subst(left(f),x,sign>0?hi:lo);
    int kind=op(f);
    if((kind==SQRT || kind==LOG) && ((!isint(l,0) && cas_strict_sign(l)<=0) ||
       cas_strict_sign(h)<=0)) return 0;
    if(kind==SIN && (!between(l,-1,1) || !between(h,-1,1))) return 0;
    if(kind==COS && (!between(l,0,2) || !between(h,0,2))) return 0;
    E a=kind==LOG && isint(l,0)?0:unary(kind,l),b=unary(kind,h);
    E t=divide(neg(p[0]),p[1]);
    E left_value=sub(primitive(kind,l,a),mul(t,l));
    E right_value=sub(primitive(kind,h,b),mul(t,h));
    E base=sub(right_value,left_value);
    E mid=sub(add(left_value,right_value),twice(contact(kind,t)));
    E y=kind==COS?test(LE,t,b,base,test(GE,t,a,neg(base),neg(mid))):
        test(GE,t,b,neg(base),a?test(LE,t,a,base,mid):mid);
    y=mul(divide(magnitude(p[1]),magnitude(k)),y);
    if(!cas_strict_sign(p[1])) y=test(EQ,p[1],Z,mul(magnitude(p[0]),sub(hi,lo)),y);
    return y;
}
/* For non-aligned rational endpoints use the odd primitive of
   |cos(u)-t|. Fold to [-pi,pi], retaining the signed number of
   complete half turns separately, then subtract the two endpoints. */
typedef struct { E angle,value; int sign; } Tail;
static int64_t tail(E w,E t,int sign,Tail *out) {
    int64_t a=num(w),b=den(w),r=a%(2*b);
    if(r>b) r-=2*b;
    if(r< -b) r+=2*b;
    int64_t count=(a-r)/b;
    if(!r || r==b || r== -b) {
        *out=(Tail){Z,Z,0};
        return count+r/b;
    }
    E angle=rat((int)(r<0?-r:r),(int)b),u=mul(angle,cas_pi());
    if(r<0) sign=-sign;
    *out=(Tail){angle,cas_scale(sign,sub(unary(SIN,u),mul(t,u))),sign};
    return count;
}
static E partial(E g,E x,E lo,E hi,E *v,E k) {
    E y=monotone(g,x,lo,hi);
    if(y) return y;
    bool sine=isint(v[1],0);
    if(!sine && !isint(v[2],0)) return 0;
    E b=sine?v[2]:v[1];
    if(isint(b,0)) return mul(magnitude(v[0]),sub(hi,lo));
    E l=cas_pi_turns(subst(v[3],x,lo)),h=cas_pi_turns(subst(v[3],x,hi));
    if(!l || !h) return 0;
    if(sine) { l=sub(l,rat(1,2)); h=sub(h,rat(1,2)); }
    if(op(l)!=NUM || op(h)!=NUM) return 0;
    E t=divide(neg(v[0]),b);
    Tail q[2];
    int64_t i=tail(l,t,-1,q),j=tail(h,t,1,q+1);
    if(j-i>INT32_MAX-2 || j-i<2-INT32_MAX) return 0;
    /* Each tail switches from S to 2*contact-S at its threshold.
       Sort by decreasing angle so the cases form a single chain. */
    extern int risch_cut_compare(E,E);
    if(risch_cut_compare(q[0].angle,q[1].angle)<0) {
        Tail tmp=q[0]; q[0]=q[1]; q[1]=tmp;
    }
    int count=(int)(j-i);
    E sum=add(q[0].value,q[1].value),period=mul(cas_scale(count,cas_pi()),t);
    E base=sub(sum,period),cut=twice(contact(COS,t));
    sum=add(sum,period);
    y=add(sum,cas_scale(count,cut));
    for(int m=0;m<2 && q[m].sign;m++) {
        sum=sub(sum,twice(q[m].value));
        count+=q[m].sign;
        E threshold=unary(COS,mul(q[m].angle,cas_pi()));
        y=test(GT,t,threshold,add(sum,cas_scale(count,cut)),y);
    }
    y=test(LE,t,integer(-1),base,test(GE,t,O,neg(base),y));
    y=mul(divide(magnitude(b),k),y);
    if(!cas_strict_sign(b)) y=test(EQ,b,Z,mul(magnitude(v[0]),sub(hi,lo)),y);
    return y;
}
E cas_abs_wave73(E f,E cut,E x,E lo,E hi) {
    int kind=op(cut);
    E a=left(cut),b=right(cut);
    if(!safe(lo) || !safe(hi)) return 0;
    if(kind==ABS && f==cut && !contains_kind(a,SIN) && !contains_kind(a,COS))
        return monotone(a,x,lo,hi);
    if(!safe(a) || (b && !safe(b))) return 0;
    E v[4],g=kind==ABS?a:sub(a,b);
    if(!cas_collect_wave73(g,x,v) || !v[3]) return 0;
    E k=rate(v[3],x);
    if(!k || !cas_strict_sign(k)) return 0;
    E span=sub(hi,lo),unit=cas_pi_turns(k);
    E u=unit?mul(unit,span):cas_pi_turns(mul(k,span));
    E y=0;
    if(op(u)==NUM && den(u)<=2 && num(u)) {
        int64_t q=(int64_t)num(u)*(2/den(u));
        if(q<0) q=-q;
        if(q>INT32_MAX/2) return 0;
        E start=subst(v[3],x,num(u)<0?hi:lo);
        y=turns(v[0],v[1],v[2],start,(int)q);
        if(y) y=divide(y,num(u)<0?neg(k):k);
    }
    if(!y) y=partial(g,x,lo,hi,v,k);
    if(!y) return 0;
    if(kind!=ABS) {
        E s=wave_sum(add(a,b),x,lo,hi);
        if(!s) return 0;
        y=mul(rat(1,2),kind==MAX_FN?add(s,y):sub(s,y));
    }
    if(f==cut) return y;
    if(polynomial_order(f,cut)!=1) return 0;
    int d;
    E *p=cas_dense_poly(f,cut,&d);
    if(d!=1 || depends(p[0],x) || depends(p[1],x)) return 0;
    return add(mul(p[0],span),mul(p[1],y));
}
#endif
