/* Real elementary form of logarithmic traces with a compositional
   denominator k t^n+c or k t^(2m)+h t^m+c. For each pole u+iv in
   the upper half-plane and its residue A+iB use
       A ln((t-u)^2+v^2)+2B (pi/2-atan((t-u)/v)).
   This keeps the constant chosen by the trace evaluator. The bound
   variable enumerates whole conjugate pairs, not individual roots. */
#include "integrate.h"

#define Z integer(0)
#define O integer(1)
typedef struct { int e; E w; } Term;
typedef struct { int n,size,sign; E rho,phi,t;Term *p; E gap,centre; } Orbit;
static E sq(E x) { return cas_pow_int(x,2); }
static E half_pi(void) { return mul(rat(1,2),cas_pi()); }
static bool zero(E a) { return isint(a,0); }
static int gcd(int a,int b) {
    while(b) { int c=a%b; a=b; b=c; }
    return a;
}
static E index_for(const Orbit *v) {
    for(const char *p="jknrstuvabcdfghlmopqwxyz"; *p; p++) {
        E idx=var(*p);
        if(depends(v->t,idx) || lookup(*p)!=idx) continue;
        int l=0;
        while(l<v->size && !depends(v->p[l].w,idx)) l++;
        if(l==v->size) return idx;
    }
    return 0;
}
static E circular(int kind,E theta,int e) {
    if(!e) return kind==COS?O:Z;
    return unary(kind,cas_scale(e,theta));
}
static E pair(const Orbit *v,E angle) {
    E a=Z,b=Z;
    for(int l=0;l<v->size;l++) {
        E w=v->p[l].w;
        int e=v->p[l].e;
        a=cas_add_mul(a,w,circular(COS,angle,e));
        b=cas_add_mul(b,w,circular(SIN,angle,e));
    }
    if(v->phi) { E w=a; a=b; b=neg(w); }
    E u=mul(v->rho,unary(COS,angle)),h=mul(v->rho,unary(SIN,angle));
    if(zero(h)) return 0;
    if(v->gap) {
        /* Map the upper pole z back by gap/(1-z)-centre. A
           positive gap preserves the half-plane and the log phase. */
        E a=sub(O,u),q=divide(v->gap,add(sq(a),sq(h)));
        u=sub(mul(a,q),v->centre);
        h=mul(h,q);
    }
    E x=sub(v->t,u),y=Z;
    if(!zero(a)) y=mul(a,unary(LOG,add(sq(x),sq(h))));
    if(!zero(b)) {
        E arc=sub(half_pi(),unary(ATAN,divide(x,h)));
        y=cas_add_mul(y,cas_scale(2,b),arc);
    }
    return y;
}

/* With D^2=4kc-h^2>0, the m upper roots have angle
   ((j+1/2) pi + (-1)^j atan(sign(k) h/D))/m. At each,
   2 k t^m+h = sign(k) (-1)^j i D, so t^l/Q'(t) is
   sign(k) (-1)^j t^(l+1-m)/(m i D). */
static E coupled(Orbit *v,E h,E delta,E d) {
    E r=divide(delta,sq(h));
    int p=isint(r,1)?4:isint(r,3)?6:r==rat(1,3)?3:0;
    h=v->sign>0?h:neg(h);
    v->phi=p?rat(num(h)>0?1:-1,p):unary(ATAN,divide(h,d));
    E idx=v->n>=3?index_for(v):0;
    E acc=Z;
    if(!idx && v->n>12) return 0;
    for(int j=0;j<v->n;j++) {
        tick();
        E i=idx?idx:integer(j),alt=power(integer(-1),i),a=add(i,rat(1,2));
        E angle=p?mul(cas_pi(),cas_add_mul(a,v->phi,alt)):
                  cas_add_mul(mul(cas_pi(),a),v->phi,alt);
        E value=pair(v,divide(angle,integer(v->n)));
        if(!value) return 0;
        if(idx) return cas_finite_sum(mul(alt,value),idx,Z,integer(v->n-1));
        acc=cas_add_mul(acc,alt,value);
    }
    return acc;
}

/* k t^n+c has real poles only at +rho or -rho. For the remaining
   pairs j runs over positive angles strictly below pi. */
static E simple(Orbit *v) {
    int odd=v->sign<0,last=(v->n-1-odd)/2;
    E sum=Z;
    for(int s=1;s>=-1;s-=2) {
        if((s>0 || !(v->n&1))?odd:!odd) continue;
        E a=Z;
        for(int i=0;i<v->size;i++) {
            Term w=v->p[i];
            a=(s<0 && (w.e&1))?sub(a,w.w):add(a,w.w);
        }
        if(!zero(a)) {
            E u=cas_scale(s,v->rho);
            if(v->gap) u=sub(divide(v->gap,sub(O,u)),v->centre);
            sum=cas_add_mul(sum,a,cas_log_abs(sub(v->t,u)));
        }
    }
    if(v->n==1 || (v->n==2 && !odd)) return sum;
    if(v->n==2) return pair(v,half_pi());
    E idx=index_for(v);
    if(!idx) return 0;
    E angle=mul(cas_pi(),divide(add(cas_scale(2,idx),integer(odd)),integer(v->n)));
    E y=pair(v,angle);
    if(!y) return 0;
    return add(sum,cas_finite_sum(y,idx,integer(!odd),integer(last)));
}
static E project(Orbit *v,E c,E h,E k) {
    if(!cas_exact_num(c) || !cas_exact_num(k) || op(h)!=NUM || !v->size) return 0;
    bool two=!zero(h);
    E delta=two?sub(cas_scale(4,mul(k,c)),sq(h)):Z;
    if(two && cas_exact_num(delta)<=0) return 0;
    E d=two?unary(SQRT,delta):O;
    int g=v->n;
    for(int l=0;l<v->size;l++) g=gcd(g,v->p[l].e);
    /* If all l+1 share a common divisor with n, substitute z=t^g.
       Grouping each orbit's lifts preserves the real log constants. */
    v->n/=g;
    /* The sparse evaluator above degree 1024 has its own fast path.
       Keep it available to the parser when copying a displayed answer. */
    if(v->n>(two?512:1024)) return 0;
    v->t=cas_pow_int(v->t,g);
    v->sign=two?(num(k)>0?1:-1):((num(c)>0)==(num(k)>0)?-1:1);
    E radius=divide(unary(ABS,c),unary(ABS,k));
    if(cas_exact_num(radius)<=0) return 0;
    int n=two?2*v->n:v->n;
    v->rho=power(radius,rat(1,n));
    E common=O;
    for(int l=0;l<v->size;l++) {
        Term *w=v->p+l;
        w->e=w->e/g-(two?v->n:0);
        if(w->e) w->w=mul(w->w,power(radius,rat(w->e,n)));
        if(v->size==1) { common=w->w;w->w=O; }
    }
    E y=two?coupled(v,h,delta,d):simple(v);
    if(!y) return 0;
    E divisor=cas_scale(v->n*g,two?cas_scale(v->sign,d):neg(c));
    return mul(divide(common,divisor),y);
}

/* Only the nonzero coefficients of P need storage. The second row
   [s] denotes t^s P(t). A conic chart [s,a,b] has a different
   Jacobian and must never be interpreted as ordinary powers. */
E cas_orbit627(E p,E q,E t) {
    if(scratch_available()<4000 || contains_kind(p,IMAG) || contains_kind(p,REAL)) return 0;
    int n=length(q)-1,shift=0;
    E k=O,h=Z,c=Z;
    if(op(left(q))==LIST) {
        E row=left(q),s=nth(q,1);
        if(n!=1 || length(row)!=4 || length(s)!=1) return 0;
        int64_t degree=num64(left(row)),e=num64(nth(row,1)),z=num64(left(s));
        if(degree<6 || degree>INT32_MAX || z<0 || z>=degree) return 0;
        n=(int)degree; shift=(int)z;
        h=nth(row,2); c=nth(row,3);
        if(!zero(h) && (n%2 || e!=n/2)) return 0;
    } else {
        if(n<6) return 0;
        c=left(q);
        for(int i=1;i<=n;i++) {
            if(!(i&63)) tick();
            q=right(q);
            E b=left(q);
            if(i==n) k=b;
            else if(2*i==n) h=b;
            else if(!zero(b)) return 0;
        }
    }
    if(zero(h) && n<20) return 0;
    if(length(p)>n-shift) return 0;
    int count=0;
    for(E u=p;u;u=right(u)) if(!zero(left(u))) count++;
    if(!count || count>32 || scratch_available()<3200u+count*165u) return 0;
    Orbit v={.n=zero(h)?n:n/2,.t=t,.p=scratch(count*sizeof(Term))};
    for(;p;p=right(p)) {
        shift++;
        if(!zero(left(p))) v.p[v.size++]=(Term){shift,left(p)};
    }
    E y=project(&v,c,h,k);
    return y && !contains_kind(y,REAL)?y:0;
}

/* Reuse the conjugate-pair enumeration for t^n=lambda when lambda
   is an exact real quadratic irrational. The sign is certified by
   the caller. P may contain powers above n, since only P(z) at the
   poles is needed for the logarithmic trace. */
E cas_real_ring71(E t,E lambda,int sign,int n,const E *p,int count,int shift,E gap,E centre) {
    if(!sign || n<1 || count<1 || count>ROOT_DEG+1 || shift<0) return 0;
    int g=n;
    for(int j=0;j<count;j++) if(!zero(p[j])) g=gcd(g,shift+j+1);
    if(gap) g=1;
    if(n/g>1024) return 0;
    E a=sign<0?neg(lambda):lambda;
    Orbit v={.n=n/g,.sign=sign,.t=cas_pow_int(t,g),.rho=power(a,rat(g,n))};
    v.gap=gap; v.centre=centre;
    v.p=scratch_try(count*sizeof(Term));
    if(!v.p) return 0;
    for(int j=0;j<count;j++) if(!zero(p[j])) {
        int k=shift+j+1;
        v.p[v.size++]=(Term){k/g,mul(p[j],power(a,rat(k,n)))};
    }
    if(!v.size) return Z;
    E c=O;
    if(v.size==1) { c=v.p[0].w; v.p[0].w=O; }
    E y=simple(&v);
    return y?mul(divide(c,cas_scale(n,lambda)),y):0;
}
