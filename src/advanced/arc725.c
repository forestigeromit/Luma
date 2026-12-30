/* Finite real integrals with the arcsine measure.
   x=m+h cos(theta), dx/sqrt((x-l)(r-x))=+-dtheta.
   Work on the whole half-circle. Check both endpoints of a
   linear factor, or the center and endpoints of an even quadratic. */
#include "integrate.h"
#include <stdlib.h>
#ifdef CAS_GIII
#define Z integer(0)
#define O integer(1)
#define BAD node(NO_REAL,0,0)
#define POLE node(DIVERGES,0,0)
enum { DEG=16 };
typedef struct {
    E x,l,r,m,h,p,rad,gate,scale,w,area;
    int roots,k;  /* k=0, 1..8 for reciprocal powers, -1,-2 for log, log abs */
} Arc;
static E half(E x) { return mul(rat(1,2),x); }
static E sq(E x) { return cas_pow_int(x,2); }
static E root(E a) { return unary(SQRT,a); }
static E mag(E a) { return unary(ABS,a); }
static bool zero(E a) { return isint(a,0) || (op(a)==REAL && scalar(a)==0); }
static E test(E a,int k,E yes,E no) { return piece(node(k,a,Z),yes,no); }
static bool has(E a) { return contains_kind(a,VAR); }
extern E cas_simple_terms710(E);
static E simple(E a) {
    return (op(a)==ADD || op(a)==SUB)?cas_simple_terms710(a):a;
}
static E at(E f,E x,E a) { return simple(subst(f,x,a)); }
static bool radical(Arc *s,E a,bool inv) {
    int deg=polynomial_order(a,s->x);
    if(deg<1 || deg>2 || deg+s->roots>2) return false;
    E u=at(a,s->x,s->l),v=at(a,s->x,s->r);
    if(deg==2) {
        if(!zero(u) || !zero(v)) return false;
    } else {
        if(zero(u)==zero(v)) return false;
        E t=zero(u)?v:u;
        if(!s->roots) s->gate=t;
        else if(!zero(at(s->rad,s->x,zero(u)?s->r:s->l))) return false;
    }
    s->rad=mul(s->rad,a);
    if(!inv) s->p=mul(s->p,a);
    s->roots+=deg;
    return true;
}
static bool read_arc(Arc *s,E f,bool inv) {
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    if(!depends(f,s->x)) {
        s->scale=binary(inv?DIV:MUL,s->scale,f);
        return true;
    }
    if(k==NEG) { s->scale=neg(s->scale); return read_arc(s,a,inv); }
    if(k==MUL || k==DIV) return read_arc(s,a,inv) && read_arc(s,b,inv!=(k==DIV));
    if(k==SQRT || (k==POW && cas_exact_den(b)==2 && abs(num(b))==1)) {
        if(k==POW && num(b)<0) inv=!inv;
        if(op(a)==DIV && !s->roots && polynomial_order(left(a),s->x)==1 &&
           polynomial_order(right(a),s->x)==1) {
            if(!radical(s,left(a),inv) || !radical(s,right(a),!inv)) return false;
            /* sqrt(u/v)=|u|/sqrt(uv) if the two linear factors
               have the same sign. Preserve that sign on reversal. */
            s->scale=test(s->gate,GT,s->scale,neg(s->scale));
            s->gate=0;
            return true;
        }
        return radical(s,a,inv);
    }
    if(!inv && k==LOG && !s->w) {
        s->k=op(a)==ABS?-2:-1;
        s->w=s->k==-2?left(a):a;
        return true;
    }
    if(k==POW && cas_exact_den(b)==1 && num(b)<0 && num(b)>=-8) {
        inv=!inv;
        b=neg(b); f=power(a,b);
    }
    if(!inv && polynomial_order(f,s->x)>=0) {
        s->p=mul(s->p,f);
        return true;
    }
    if(!inv || s->w) return false;
    s->w=f; s->k=1;
    if(k==POW && cas_exact_den(b)==1 && num(b)>0 && num(b)<=8) {
        s->k=num(b);
        s->w=a;
    }
    return true;
}
/* Expand P(m+h cos theta) directly into cosine coefficients. A
   multiplication by cos theta maps cos(j theta) to two neighbors,
   except at j=0. The constant coefficient is the unweighted mean. */
static E *series(const Arc *s,const E *p,int d) {
    E *v=scratch_try((d+2)*sizeof(E));
    if(!v) return NULL;
    v[0]=p[d];v[1]=Z;
    E hh=half(s->h);
    for(int i=d-1;i>=0;i--) {
        tick();
        int n=d-i;
        v[n+1]=Z;
        E above=Z;
        for(int j=n;j>=0;j--) {
            E y=cas_add_mul(mul(s->m,v[j]),hh,above);
            above=v[j];
            if(j) y=cas_add_mul(y,j==1?s->h:hh,v[j-1]);
            else y=add(y,p[i]);
            v[j]=simple(y);
        }
    }
    return v;
}
/* Average cos(j theta) D^(-k), with D=A+B cos(theta).
   For k=1 it is q^j/R with R^2=A^2-B^2, q=-B/(A+R).
   The derivative in A generates the higher powers. Factor out
   q^j/R^k and use the three-term recurrence in k. Unlike polynomial
   division by B, this stays regular when the slope vanishes. */
static E associated(int k,int j,E t) {
    E a=O,b=add(integer(j),t);
    for(int i=2;i<k;i++) {
        E u=cas_scale(2*i-1,mul(t,b));
        E v=mul(rat(j*j-(i-1)*(i-1),i-1),a);
        a=b; b=divide(add(u,v),integer(i));
    }
    return k==1?a:b;
}
static E regular(const Arc *s,E *v,int d,int n,E a,E b,E det) {
    E r=root(det),amp=add(a,r);
    if(zero(amp)) return s->k>0?POLE:BAD;
    /* The two leading Fourier coefficients can cancel to many
       places when a pole approaches an endpoint. Keep sin^2 as a
       unit and use 1-q^2=2R/(A+R) before numerical evaluation. */
    if(s->area && n==1 && (s->k==1 || s->k==2))
        return divide(s->area,s->k==1?amp:mul(amp,r));
    if(s->k==1 && d==1 && n==1) {
        if(zero(simple(sub(v[0],v[1]))))
            return divide(cas_scale(2,v[0]),add(add(a,b),r));
        if(zero(simple(add(v[0],v[1]))))
            return divide(cas_scale(2,v[0]),add(sub(a,b),r));
    }
    E t=s->k>1?divide(a,r):Z;
    E q=divide(neg(b),amp),y=Z;
    for(int j=d/n;j>=0;j--) {
        tick();
        y=mul(y,q);
        if(zero(v[j*n])) continue;
        E w=s->k>0?associated(s->k,j,t):
            j?rat(-1,j):unary(LOG,half(amp));
        y=cas_add_mul(y,v[j*n],w);
    }
    return s->k>0?divide(y,cas_pow_int(r,s->k)):y;
}
/* When the log argument changes sign, the two zeros of the
   corresponding Laurent polynomial lie on the unit circle. */
static E crossing(E *v,int d,int n,E a,E b) {
    if(zero(b)) return BAD;
    E u=divide(neg(a),b),t=O,h=u;
    E y=mul(v[0],unary(LOG,half(mag(b))));
    for(int j=1;j<=d/n;j++) {
        y=sub(y,divide(mul(v[j*n],h),integer(j)));
        E w=sub(cas_scale(2,mul(u,h)),t);
        t=h;h=w;
    }
    return y;
}
/* An ordinary integral cannot discard an odd pole by symmetry.
   Allow a zero of D only after exact division by every copy of D.
   A centered quadratic vanishes at a pair of points or has a double
   zero at the midpoint, so the full polynomial must divide P. */
static E exceptional(const Arc *s,E *p,int d,E *divisor,int n) {
    if(zero(divisor[n])) return POLE;
    if(d<n*s->k) {
        E y=Z;
        for(int i=0;i<=d;i++) y=test(p[i],EQ,y,POLE);
        return test(divisor[n],EQ,POLE,y);
    }
    E *q=scratch_try((d+1)*sizeof(E));
    if(!q) return 0;
    memcpy(q,p,(d+1)*sizeof(E));
    E conditions[DEG];
    int count=0;
    for(int k=0;k<s->k;k++) {
        for(int j=d;j>=n;j--) {
            E u=divide(q[j],divisor[n]);
            q[j]=u;
            for(int i=0;i<n;i++) q[j-n+i]=simple(cas_sub_mul(q[j-n+i],u,divisor[i]));
        }
        for(int i=0;i<n;i++) if(!zero(q[i])) {
            if(!has(q[i])) return POLE;
            conditions[count++]=q[i];
        }
        d-=n;
        q+=n;
    }
    E *v=series(s,q,d);
    if(!v) return 0;
    E y=v[0];
    while(count) y=test(conditions[--count],EQ,y,POLE);
    return test(divisor[n],EQ,POLE,y);
}
/* Small endpoint denominator. Consecutive angular moments can
   cancel to *all* available precision. Start at the smaller end,
   write D=L+(H-L)t, and keep the positive powers t^j in the
   numerator.  I(j,k)=(I(j-1,k-1)-L I(j-1,k))/(H-L).
   For a centered quadratic, use the even part and t=cos^2(theta)
   or 1-cos^2(theta); both have the same arcsine distribution. */
static E near_end(const Arc *s,int n,E l,E h) {
    double a=numeric(l,0,0),b=numeric(h,0,0);
    if(!(a*b>0) || !isfinite(a) || !isfinite(b) ||
       fmin(fabs(a),fabs(b))>.15*fmax(fabs(a),fabs(b))) return 0;
    bool flip=fabs(a)>fabs(b);
    if(flip) { E t=l; l=h; h=t; }
    int d;
    E t=s->x,base=n==2?s->m:flip?s->r:s->l;
    E width=n==2?s->h:cas_scale(flip?-2:2,s->h);
    E v=add(base,mul(width,t));
    E *p=cas_dense_poly(subst(s->p,t,v),t,&d);
    if(n==2) {
        d/=2;
        for(int j=1;j<=d;j++) p[j]=p[2*j];
        if(flip) {
            for(int j=d-1;j>=0;j--)
                for(int i=j;i<d;i++) p[i]=add(p[i],p[i+1]);
            for(int j=1;j<=d;j+=2) p[j]=neg(p[j]);
        }
    }
    E g=root(mul(l,h));
    if((flip?b:a)<0) g=neg(g);
    E u=divide(half(add(l,h)),g),row[9];
    row[0]=O;
    for(int k=1;k<=s->k;k++)
        row[k]=divide(associated(k,0,u),cas_pow_int(g,k));
    E y=mul(p[0],row[s->k]);
    for(int j=1;j<=d;j++) {
        tick();
        for(int k=s->k;k>0;k--)
            row[k]=divide(cas_sub_mul(row[k-1],l,row[k]),sub(h,l));
        row[0]=mul(row[0],rat(2*j-1,2*j));
        y=cas_add_mul(y,p[j],row[s->k]);
    }
    return y;
}
static E average(const Arc *s,E *p,int d) {
    E *v;
    if(d>1 && !zero(s->m) && !has(s->m)) {
        Arc shifted=*s;
        shifted.m=Z;
        int n;
        E *q=cas_dense_poly(subst(s->p,s->x,add(s->x,s->m)),s->x,&n);
        if(n!=d) return 0;
        v=series(&shifted,q,n);
    } else v=series(s,p,d);
    if(!v) return 0;
    if(s->area) {
        v[0]=half(s->area);
        v[1]=Z;
        v[2]=neg(v[0]);
    }
    if(!s->w) return v[0];
    int n=polynomial_order(s->w,s->x);
    if(n<1 || n>2 || (d+1)*s->k>48) return 0;
    E *divisor=cas_dense_poly(s->w,s->x,&n);
    if(!n || (n==2 && !zero(simple(add(divisor[1],mul(cas_scale(2,s->m),divisor[2]))))))
        return 0;
    E l=at(s->w,s->x,n==1?s->l:s->m),h=at(s->w,s->x,s->r);
    if(d>0 && s->k>0 && !has(l) && !has(h) && !cas_sum_parameters(s->p,s->x)) {
        E near=near_end(s,n,l,h);
        if(near) return near;
    }
    E a=half(simple(add(l,h))),b=half(simple(sub(h,l))),det=mul(l,h);
    int sign=cas_strict_sign(det),sa=cas_strict_sign(a);
    /* In the same-sign branch a known endpoint fixes the sign. */
    if(!sa) sa=cas_strict_sign(l);
    if(!sa) sa=cas_strict_sign(h);
    if(s->k==-1) {
        if(sa<0 || sign<0 || zero(a)) return BAD;
        E y=regular(s,v,d,n,a,b,det);
        return test(det,LT,BAD,sa>0?y:test(a,GT,y,BAD));
    }
    E pole=0;
    if(sign<=0) {
        if(s->area && s->k==1 && n==1) {
            /* A zero at either endpoint is now integrable. */
            if(sign<0 || zero(a)) return POLE;
            pole=POLE;
        } else if(s->k>0) pole=exceptional(s,p,d,divisor,n);
        else pole=crossing(v,d,n,a,b);
        if(!pole || sign<0 || (s->k>0 && zero(det) &&
            !(s->area && s->k==1 && n==1))) return pole;
    }
    if(zero(a)) return s->k==-2?test(b,EQ,BAD,pole):pole;
    E pos=0,negated=0;
    if(sa>=0) pos=regular(s,v,d,n,a,b,det);
    if(sa<=0) {
        negated=regular(s,v,d,n,neg(a),neg(b),det);
        if(s->k>0 && (s->k&1)) negated=neg(negated);
    }
    E y=sa>0?pos:sa<0?negated:test(a,GT,pos,negated);
    if(!pole) return y;
    if(s->area && s->k==1 && n==1)
        return test(det,LT,POLE,sa?y:test(a,EQ,POLE,y));
    if(s->k<0) return test(det,LT,pole,test(a,EQ,BAD,y));
    return test(det,GT,y,pole);
}
static E signed_area(E y,E scale,E l,E h,E gate) {
    if(op(y)==DIVERGES || op(y)==NO_REAL) {
        if(gate) y=test(gate,GT,y,BAD);
        return piece(node(EQ,l,h),Z,y);
    }
    y=mul(scale,y);
    if(gate) y=test(gate,GT,y,BAD);
    if(!has(l) && !has(h)) return y;
    return piece(node(EQ,l,h),Z,piece(node(LT,l,h),y,neg(y)));
}
/* Q=k (x-l)(r-x) and R=Q((l+r)/2). Decompose the polynomial
   weight into U(Q)+(x-m)V(Q). Odd terms integrate to zero only
   after checking both ends. Each common factor Q improves the
   threshold by one, also when a coefficient vanishes after at(). */
typedef struct { E x,base,p,poly; int logs; } Bell;
static bool read_bell(Bell *b,E f,bool inv) {
    tick();
    int k=op(f);
    E a=left(f),t=right(f);
    if(k==NEG) { b->poly=neg(b->poly); return read_bell(b,a,inv); }
    if(k==MUL || k==DIV)
        return read_bell(b,a,inv) && read_bell(b,t,inv!=(k==DIV));
    if(!depends(f,b->x)) {
        b->poly=binary(inv?DIV:MUL,b->poly,f);
        return true;
    }
    E arg=0;
    if(!inv && (k==LOG || (k==POW && op(a)==LOG))) {
        if(k==POW && (cas_exact_den(t)!=1 || num(t)<1 || num(t)>8)) return false;
        arg=k==LOG?a:left(a);
        b->logs+=k==LOG?1:num(t);
        if(b->logs>8) return false;
    } else if((k==POW || k==SQRT) && !depends(t,b->x) && polynomial_order(a,b->x)==2 &&
            (!b->base || b->base==a)) {
        arg=a;
        b->p=binary(inv?SUB:ADD,b->p,k==POW?t:rat(1,2));
    } else {
        if(inv || polynomial_order(f,b->x)<0) return false;
        b->poly=mul(b->poly,f);
        return true;
    }
    if(b->base && b->base!=arg) return false;
    b->base=arg;
    return true;
}
static E combine_gate(E c,E y) {
    if(zero(c)) return y;
    if(has(c)) y=test(c,EQ,y,POLE); else y=POLE;
    return y;
}
extern E cas_beta_inside725(E,int,E);
/* Large powers concentrate at the middle. In the half-interval
   put u=-s log(Q/R). The remaining factor after the Gamma density
   is ((1-exp(-v))/v)^(t-1), v=u/s. Generate its Taylor coefficients
   by logarithmic differentiation, then integrate the terms exactly.
   No subtraction of shifted high moments or overflowing Gamma ratio. */
static double concentrated(double s,int j,int k,double shift) {
    enum { N=32 };
    int mark=scratch_mark();
    double *g=scratch(2*(N+1)*sizeof(double)),*f=g+N+1;
    double t=j+.5,a=1,z=0;
    g[0]=f[0]=1;
    for(int n=0;n<=N;n++) {
        tick();
        if(n) {
            g[n]=-g[n-1]/(n+1);
            f[n]=0;
            for(int i=1;i<=n;i++) f[n]+=(t*i/n-1)*g[i]*f[n-i];
            a*=(t+n-1)/s;
        }
        double b=1,v=1;
        for(int i=1;i<=k;i++) {
            b*=-((k-i+1)*(t+n+i-1))/(i*s);
            v=v*shift+b;
        }
        z+=a*f[n]*v;
    }
    scratch_release(mark);
    return z*tgamma(t)/pow(s,t);
}
static E central(Bell *b,E m,E h,E r,int d) {
    double s=numeric(b->p,0,0)+1,radius=numeric(h,0,0),top=numeric(r,0,0);
    if(!(s>=20 && top>0) || !isfinite(s) || !isfinite(top) || !isfinite(radius) ||
       cas_sum_parameters(b->poly,b->x) || has(m)) return 0;
    E shifted=subst(b->poly,b->x,add(m,b->x));
    E *p=cas_dense_poly(shifted,b->x,&d);
    double sum=0,shift=log(top);
    for(int j=d/2;j>=0;j--) {
        sum*=radius*radius;
        if(!zero(p[2*j]))
            sum+=numeric(p[2*j],0,0)*concentrated(s,j,b->logs,shift);
    }
    double y=radius*sum;
    if(y && top!=1) y=copysign(exp(log(fabs(y))+(s-1)*shift),y);
    if(!isfinite(y)) return fail("Not finite");
    return real(y);
}
static E bell_area(E f,E x,E lo,E hi,bool replay) {
    Bell b={.x=x,.p=Z,.poly=O};
    if(!read_bell(&b,f,false) || !b.base ||
       (!b.logs && ((cas_exact_den(b.p)==1 && num(b.p)<10) || (cas_exact_den(b.p)==2 &&
           (num(b.p)==1 || num(b.p)==-1)))) ||
       polynomial_order(b.base,x)!=2 || !zero(at(b.base,x,lo)) ||
       !zero(at(b.base,x,hi))) return 0;
    int d=polynomial_order(b.poly,x),n;
    if(d<0 || d>12 || (d+1)*(1+b.logs)>36) return 0;
    E *q=cas_dense_poly(b.base,x,&n);
    if(n!=2 || cas_exact_num(q[2])>=0) return 0;
    E m=half(add(lo,hi)),h=half(sub(hi,lo)),r=mul(neg(q[2]),sq(h));
    E w=central(&b,m,h,r,d);
    if(w || replay) return w;
    /* Keep the existing equivalent closed form for simple exact
       unweighted, numerical powers on a fixed interval. */
    if(!b.logs && !d && !has(lo) && !has(hi) && cas_exact_den(b.p)>1) return 0;
    E *p=cas_dense_poly(b.poly,x,&d);
    /* Horner in z=Q/R, using (x-m)^2=h^2(1-z). */
    E c[14];
    for(int i=0;i<=d+1;i++) c[i]=Z;
    c[0]=p[d];
    for(int i=d-1;i>=0;i--) {
        tick();
        E above=Z;
        for(int j=d-i;j>=0;j--) {
            E a=mul(m,c[j]);
            if(j%2) a=add(a,c[j-1]);
            else a=cas_add_mul(a,sq(h),sub(above,j?c[j-1]:Z));
            above=c[j];
            c[j]=simple(j?a:add(a,p[i]));
        }
    }
    E y=Z;
    E shift=b.logs?unary(LOG,r):Z;
    for(int j=d/2;j>=0;j--) {
        E u=c[2*j],v=c[2*j+1];
        if(zero(u) && zero(v)) continue;
        E s=add(b.p,integer(j+1)),a=y;
        double ds=numeric(s,0,0);
        if(!zero(u) && !(ds<=0)) {
            E beta=cas_beta_inside725(s,b.logs,shift);
            if(!beta) return 0;
            a=cas_add_mul(y,u,beta);
        }
        E bad=combine_gate(u,combine_gate(v,y));
        y=test(s,GT,a,bad);
    }
    if(op(y)!=DIVERGES) y=mul(mul(h,power(r,b.p)),y);
    return has(h)?test(h,EQ,Z,y):y;
}
E cas_arc725(E f,E x,E lo,E hi) {
    if(contains_kind(f,INF) || contains_kind(f,IMAG) || contains_kind(f,PIECE) ||
       contains_kind(lo,INF) || contains_kind(hi,INF) || contains_kind(lo,IMAG) ||
       contains_kind(hi,IMAG) || contains_kind(lo,REAL) ||
       contains_kind(hi,REAL)) return 0;
    if(contains_kind(f,LOG) || contains_kind(f,POW)) {
        CasCheckpoint start=cas_checkpoint();
        E z=bell_area(f,x,lo,hi,false);
        if(z) return z;
        cas_rewind(start.mem,start.pool);
    }
    Arc s={.x=x,.l=lo,.r=hi,.p=O,.rad=O,.scale=O};
    if(!read_arc(&s,f,false) || s.roots!=2) return 0;
    int d=polynomial_order(s.p,x);
    if(d<0 || d>DEG) return 0;
    /* Existing unweighted semicircles already have a compact form. */
    if(!s.w && !has(lo) && !has(hi) && !cas_sum_parameters(f,x) && (!d || s.p==s.rad))
        return 0;
    int n;
    E *q=cas_dense_poly(s.rad,x,&n);
    if(n!=2 || cas_exact_num(q[2])>=0) return 0;
    s.m=half(add(lo,hi));
    s.h=half(sub(hi,lo));
    if(s.p==s.rad) s.area=mul(neg(q[2]),sq(s.h));
    E *p=cas_dense_poly(s.p,x,&d);
    E y=average(&s,p,d);
    if(y && s.k>0 && has(s.scale)) y=test(s.scale,EQ,Z,y);
    if(!y) return 0;
    E scale=divide(mul(cas_pi(),s.scale),root(neg(q[2])));
    if(s.gate && cas_strict_sign(s.gate)>0) s.gate=0;
    return signed_area(y,scale,lo,hi,s.gate);
}
/* Only these definite integrals need their unexpanded polynomial
   preserved across substitutions. Avoid reinterpreting arbitrary
   old radicals as a moving endpoint problem. */
bool cas_arc_guard725(E f,E x,E lo,E hi) {
    if(!(contains_kind(f,SQRT) || contains_kind(f,POW)) ||
       contains_kind(lo,INF) || contains_kind(hi,INF)) return false;
    CasCheckpoint mark=cas_checkpoint();
    Arc s={.x=x,.l=lo,.r=hi,.p=O,.rad=O,.scale=O};
    bool ok=contains_kind(f,DIV) && read_arc(&s,f,false) && s.roots==2 &&
            s.k>0 && depends(s.p,x);
    if(!ok && contains_kind(f,POW)) {
        Bell b={.x=x,.p=Z,.poly=O};
        ok=read_bell(&b,f,false) && b.base && (has(b.p) || numeric(b.p,0,0)>=19) &&
           polynomial_order(b.base,x)==2 && zero(at(b.base,x,lo)) && zero(at(b.base,x,hi));
    }
    cas_rewind(mark.mem,mark.pool);
    return ok;
}
E cas_arc_numeric725(E f,E x,E lo,E hi) {
    if(!cas_arc_guard725(f,x,lo,hi)) return 0;
    CasCheckpoint mark=cas_checkpoint();
    Arc s={.x=x,.l=lo,.r=hi,.p=O,.rad=O,.scale=O};
    E y=0;
    if(lo==hi) return Z;
    if(contains_kind(f,POW)) y=bell_area(f,x,lo,hi,true);
    if(!y && read_arc(&s,f,false) && s.k>0 && (!s.gate || numeric(s.gate,0,0)>0)) {
        int n=polynomial_order(s.w,x),d;
        s.h=half(sub(hi,lo));s.m=half(add(lo,hi));
        if(n==1 || (n==2 && zero(at(diff(s.w,x),x,s.m)))) {
            E *q=cas_dense_poly(s.rad,x,&d);
            if(d==2 && cas_exact_num(q[2])<0) {
                E l=at(s.w,x,n==1?lo:s.m),h=at(s.w,x,hi);
                E z=near_end(&s,n,l,h);
                if(z) {
                    E c=divide(mul(cas_pi(),s.scale),root(neg(q[2])));
                    y=mul(c,z);
                    if(numeric(hi,0,0)<numeric(lo,0,0)) y=neg(y);
                }
            }
        }
    }
    scratch_release(mark.mem);
    return retain_expr(mark.pool,y);
}
#endif
