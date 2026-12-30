/* One complex indeterminate. Keep every original divisor separately:
   clearing a fraction, including a reciprocal of a fraction, must not
   make a forbidden value admissible. */
#include "integrate.h"
#include <float.h>

extern bool cas_solve_value(E,CasRoot *);
extern E cas_exact_cx629(E);
#define O integer(1)
#define Z integer(0)
#define IUNIT node(IMAG,0,0)
enum { DEG=48, HOLES=20 };
typedef CasRoot C;
typedef struct { E p,q; } Fraction;
typedef struct { int d; E *a; bool gaussian; } Poly;
typedef struct {
    E x,*out,divisor[HOLES];
    Poly *bad;
    C *value;
    int n,holes,budget;
    bool all;
} State;

static C plus(C a,C b) { return (C){a.x+b.x,a.y+b.y}; }
static C minus(C a,C b) { return (C){a.x-b.x,a.y-b.y}; }
static C prod(C a,C b) { return (C){a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x}; }
static C scale(C a,double s) { return (C){a.x*s,a.y*s}; }
static double mag(C a) { return hypot(a.x,a.y); }
static bool finite_pair(C a) { return isfinite(a.x) && isfinite(a.y); }
static C ratio(C a,C b) {
    double k=fmax(fabs(b.x),fabs(b.y));
    if(!k || !isfinite(k)) return (C){NAN,NAN};
    C u={b.x/k,-b.y/k};
    return scale(prod((C){a.x/k,a.y/k},u),1/(u.x*u.x+u.y*u.y));
}
static E cx(E f) { return cas_exact_cx629(f); }
static E plus_i(E a,E b) { return add(a,mul(b,IUNIT)); }
static E times(E a,E b) {
    return isint(a,1)?b:isint(b,1)?a:isint(a,0)||isint(b,0)?Z:node(MUL,a,b);
}
static bool forbid(State *s,E f) {
    if(op(f)==NEG || (op(f)==POW && cas_exact_num(right(f))>0))
        return forbid(s,left(f));
    if(op(f)==MUL) return forbid(s,left(f)) && forbid(s,right(f));
    if(op(s->x)==LIST) {
        if(isint(f,0)) fail("No solution");
        if(op(f)==NUM || op(f)==WIDE) return true;
    } else if(!depends(f,s->x)) {
        C z;
        return cas_solve_value(f,&z) && mag(z)>0;
    }
    for(int i=0;i<s->holes;i++) if(s->divisor[i]==f) return true;
    if(s->holes==HOLES) return false;
    s->divisor[s->holes++]=f;
    return true;
}
static bool fraction(State *s,E f,Fraction *v) {
    if(--s->budget<0) return false;
    tick();
    bool system=op(s->x)==LIST;
    if(system?(op(f)!=EQ && (op(f)<ADD || !contains_kind(f,VAR))):
              (f==s->x || (op(f)!=EQ && !depends(f,s->x)))) {
        if(!system && f!=s->x && contains_kind(f,VAR)) return false;
        *v=(Fraction){f,O}; return true;
    }
    int k=op(f);
    /* Keep function values as coefficients after clearing the outer
       fractions. Never hide a denominator inside the function. */
    extern bool cas_total724(int);
    if(system && cas_total724(k) && !cas_solve_poles719(f,false)) {
        *v=(Fraction){f,O}; return true;
    }
    if((k<ADD || k>NEG) && k!=EQ) return false;
    E a=left(f),b=right(f);
    if(!fraction(s,a,v)) return false;
    if(k==NEG) { v->p=node(NEG,v->p,0);return true; }
    if(k==POW) {
        if(cas_exact_den(b)!=1 || num(b)<-65535 || num(b)>65535) return false;
        if(num(b)<0) {
            if(!forbid(s,v->p)) return false;
            *v=(Fraction){v->q,v->p};
            b=neg(b);
        }
        if(isint(b,0)) {
            if(system && !forbid(s,v->p)) return false;
            *v=(Fraction){O,O};
            return true;
        }
        if(!isint(v->p,1)) v->p=node(POW,v->p,b);
        if(!isint(v->q,1)) v->q=node(POW,v->q,b);
        return true;
    }
    Fraction w;
    if(!fraction(s,b,&w)) return false;
    if(k==DIV) {
        if(!forbid(s,w.p)) return false;
        w=(Fraction){w.q,w.p};
    }
    if(k==MUL || k==DIV) v->p=times(v->p,w.p);
    else if(system && v->q==w.q) {
        v->p=k==ADD?add(v->p,w.p):sub(v->p,w.p);
        return true;
    } else {
        E l=times(v->p,w.q),r=times(w.p,v->q);
        v->p=isint(r,0)?l:isint(l,0)?(k==ADD?r:node(NEG,r,0)):node(k==ADD?ADD:SUB,l,r);
    }
    v->q=times(v->q,w.q);
    return true;
}
/* For a system collect the original nonzero conditions across ALL
   rows, including inner divisions and terms that simplify to zero.
   No polynomial simplification is performed until their domain is known. */
static E strip(State *s,E f) {
    tick();
    while(op(f)==NEG || (op(f)==POW && cas_exact_num(right(f))>0)) f=left(f);
    for(int j=0;j<s->holes;j++) if(s->divisor[j]==f) return O;
    if(op(f)==MUL) return times(strip(s,left(f)),strip(s,right(f)));
    return f;
}
E cas_csolve_clear718(E eq,E vars,E *holes) {
    int mem=scratch_mark(),n=length(eq);
    E *p=scratch(n*sizeof(E));
    State s={.x=vars,.budget=1400};
    for(int i=0;i<n;i++,eq=right(eq)) {
        Fraction v;
        if(!fraction(&s,left(eq),&v)) fail("Not polynomial");
        p[i]=v.p;
    }
    for(int i=0;i<n;i++) {
        /* A factor known nonzero on the original domain can be removed
           before elimination. This prevents spurious free components. */
        E f=strip(&s,p[i]);
        if(op(f)==NUM && !isint(f,0)) fail("No solution");
        p[i]=f;
    }
    *holes=list(s.divisor,s.holes);
    E out=list(p,n);
    scratch_release(mem);
    return out;
}
/* Only exact arithmetic in Q(i) can certify common factors. */
static bool gaussian(E f,int depth) {
    if(depth<0) return false;
    int k=op(f);
    if(k==NUM || k==IMAG) return true;
    if(k==NEG) return gaussian(left(f),depth-1);
    return k>=ADD && k<=DIV && gaussian(left(f),depth-1) && gaussian(right(f),depth-1);
}
static void trim(Poly *p) { while(p->d && isint(p->a[p->d],0)) p->d--; }
/* Recover short decimal input only on an exact double round trip.
   This avoids splitting (for example) a repeated 1.25i into two
   roots as a consequence of evaluating its derivative in doubles. */
static E literal(E f) {
    int k=op(f);
    if(k==REAL) {
        double v=scalar(f);
        for(int d=1;d<=1000000;d*=10) {
            double n=round(v*d);
            if(fabs(n)>2147483647.) break;
            /* Also round-trip the parser's left-to-right digit sum. */
            int m=(int)fabs(n);
            double read=m/d,power=1.;
            for(int k=d/10;k;k/=10) { power*=.1; read+=(m/k%10)*power; }
            if(n/d==v || copysign(read,v)==v) return rat((int)n,d);
        }
        return f;
    }
    if(k<ADD || k>NEG) return f;
    E a=literal(left(f)),b=right(f)?literal(right(f)):0;
    return a==left(f) && b==right(f)?f:node(k,a,b);
}
static bool polynomial(E f,E x,Poly *p) {
    int d=polynomial_order(f,x);
    if(d<0 || d>DEG || scratch_available()<2800+80u*d) return false;
    int saved=mark();
    if(contains_kind(f,REAL)) f=literal(f);
    p->a=cas_dense_poly(f,x,&p->d);
    p->gaussian=true;
    for(int i=0;i<=p->d;i++) {
        E a=p->a[i]=cx(p->a[i]);
        C z;
        if(!cas_solve_value(a,&z) || !finite_pair(z)) return false;
        if(!gaussian(a,7)) p->gaussian=false;
        if(!z.x && !z.y && !isint(a,0)) return false;
    }
    trim(p);
    cas_retain_many(saved,p->a,p->d+1);
    return true;
}
/* Descending Euclidean division. No rounded coefficient is accepted. */
static bool divide_poly(Poly *a,const Poly *b,E *quotient) {
    C lead;
    if(!cas_solve_value(b->a[b->d],&lead) || !mag(lead)) return false;
    for(int i=a->d;i>=b->d;i--) {
        tick();
        if(scratch_available()<2200) return false;
        E c=cx(divide(a->a[i],b->a[b->d]));
        if(!gaussian(c,7)) return false;
        if(quotient) quotient[i-b->d]=c;
        for(int j=0;j<b->d;j++) {
            int t=i-b->d+j;
            E h=cx(sub(a->a[t],cx(mul(c,b->a[j]))));
            if(!gaussian(h,7)) return false;
            a->a[t]=h;
        }
        a->a[i]=Z;
    }
    trim(a);
    return true;
}
static bool cheap(const Poly *p) {
    if(p->d<=16) return true;
    int terms=0;
    for(int j=0;j<=p->d;j++) if(!isint(p->a[j],0) && ++terms>8) return false;
    return true;
}
static E close_rational(double v);
/* A monic remainder keeps Gaussian norm squares small. If forming
   the conjugate product overflows, try a short rational quotient and
   certify the original coefficient identity exactly. */
static bool monic(Poly *p) {
    E b=p->a[p->d];
    if(isint(b,1)) return true;
    C d;
    if(!cas_solve_value(b,&d) || !mag(d)) return false;
    for(int j=0;j<p->d;j++) {
        E a=p->a[j],c=cx(divide(a,b));
        if(!gaussian(c,4)) {
            C u;
            if(!cas_solve_value(a,&u)) return false;
            u=ratio(u,d);
            E x=close_rational(u.x),y=close_rational(u.y);
            if(!x || !y) return false;
            c=cx(plus_i(x,y));
            if(!isint(cx(sub(a,cx(mul(b,c)))),0)) return false;
        }
        p->a[j]=c;
    }
    p->a[p->d]=O;
    return true;
}
static int remove_common(Poly *p,const Poly *q) {
    if(!p->gaussian || !q->gaussian || !p->d || !q->d ||
       scratch_available()<5600 || !cheap(p) || !cheap(q)) return 0;
    CasCheckpoint save=cas_checkpoint();
    Poly a=*p,b=*q;
    a.a=scratch((a.d+1)*sizeof(E));
    b.a=scratch((b.d+1)*sizeof(E));
    memcpy(a.a,p->a,(a.d+1)*sizeof(E));
    memcpy(b.a,q->a,(b.d+1)*sizeof(E));
    while(b.d) {
        if(scratch_available()<3100 || !monic(&b) || !divide_poly(&a,&b,NULL)) goto stop;
        if(!a.d && isint(a.a[0],0)) {
            a=*p;
            a.a=scratch((a.d+1)*sizeof(E));
            memcpy(a.a,p->a,(a.d+1)*sizeof(E));
            E *v=scratch((a.d+1)*sizeof(E));
            if(!divide_poly(&a,&b,v) || a.d || !isint(a.a[0],0)) goto stop;
            p->d-=b.d;
            memcpy(p->a,v,(p->d+1)*sizeof(E));
            cas_retain_many(save.pool,p->a,p->d+1);
            scratch_release(save.mem);
            return 1;
        }
        Poly t=a; a=b; b=t;
        CasRange live[]={{a.a,a.d+1},{b.a,b.d+1}};
        cas_retain_ranges(save.pool,live,2);
    }
stop:
    cas_rewind(save.mem,save.pool);
    return 0;
}
static void squarefree(Poly *p) {
    if(!p->gaussian || p->d<2 || !cheap(p) || scratch_available()<6200) return;
    int saved=mark();
    E d[DEG];
    for(int i=1;i<=p->d;i++) {
        d[i-1]=cx(cas_scale(i,p->a[i]));
        if(!gaussian(d[i-1],7)) { rewind_pool(saved);return; }
    }
    remove_common(p,&(Poly){p->d-1,d,true});
    cas_retain_many(saved,p->a,p->d+1);
}

/* Evaluate P and its Newton step by Horner on the unit disk. Outside
   it use Q(w)=w^n P(1/w) and P/P'=z Q/(n Q-w Q') to avoid overflow. */
static double assess(const C *a,int n,C z,C *step,double *noise) {
    bool reverse=mag(z)>1;
    C w=reverse?ratio((C){1,0},z):z;
    C f=a[reverse?0:n],d={0,0};
    double sum=mag(f),r=mag(w);
    for(int j=1;j<=n;j++) {
        C c=a[reverse?j:n-j];
        d=plus(prod(d,w),f);
        f=plus(prod(f,w),c);
        sum=sum*r+mag(c);
    }
    if(noise) {
        double der=reverse?mag(minus(scale(f,n),prod(w,d)))/mag(z):mag(d);
        *noise=der?16*(n+1)*DBL_EPSILON*sum/der:INFINITY;
    }
    if(step) {
        if(!f.x && !f.y) *step=(C){0,0};
        else if(reverse) *step=prod(z,ratio(f,minus(scale(f,n),prod(w,d))));
        else *step=ratio(f,d);
    }
    return sum?mag(f)/sum:(!z.x && !z.y && !mag(a[0])?0:INFINITY);
}
static bool coefficients(const Poly *p,C *a) {
    double m=0;
    for(int i=0;i<=p->d;i++) {
        if(!cas_solve_value(p->a[i],a+i)) return false;
        double v=mag(a[i]);
        if(!isfinite(v)) return false;
        if(v>m) m=v;
    }
    if(!m) return false;
    for(int i=0;i<=p->d;i++) {
        C z=a[i];
        a[i]=(C){z.x/m,z.y/m};
        if((z.x && !a[i].x) || (z.y && !a[i].y)) return false;
    }
    return true;
}
static double evaluate(const C *a,int n,C z,C *step) {
    return assess(a,n,z,step,NULL);
}
/* Slopes of the upper hull of log |a_j| seed one circle per root
   scale. Aberth repulsion avoids deflating by unverified approximations. */
static bool iterate(const C *a,int n,C *roots) {
    int hull[DEG+1],k=0;
    for(int i=0;i<=n;i++) if(mag(a[i])) {
        while(k>1) {
            int l=hull[k-2],j=hull[k-1];
            double t=log(mag(a[j]));
            if((t-log(mag(a[l])))*(i-j)>(log(mag(a[i]))-t)*(j-l)) break;
            k--;
        }
        hull[k++]=i;
    }
    if(k<2 || hull[0] || hull[k-1]!=n) return false;
    for(int i=1;i<k;i++) {
        int lo=hull[i-1],hi=hull[i];
        double r=exp((log(mag(a[lo]))-log(mag(a[hi])))/(hi-lo));
        if(!isfinite(r) || r<=0) return false;
        for(int j=lo;j<hi;j++) {
            double theta=6.283185307179586*(j-lo+.213+i*.117)/(hi-lo);
            roots[j]=(C){r*cos(theta),r*sin(theta)};
        }
    }
    for(int pass=0;pass<96;pass++) {
        bool done=true;
        for(int i=0;i<n;i++) {
            tick();
            C z=roots[i],u;
            double err=evaluate(a,n,z,&u),tol=64*DBL_EPSILON*mag(z);
            if(!finite_pair(u) || !isfinite(err)) return false;
            if(mag(u)<=tol && err<2e-13) continue;
            C den={1,0};
            for(int j=0;j<n;j++) if(j!=i) den=minus(den,ratio(u,minus(z,roots[j])));
            C dx=ratio(u,den);
            if(!finite_pair(dx)) return false;
            roots[i]=minus(z,dx);
            if(mag(dx)>tol || err>1e-12) done=false;
        }
        if(done) break;
    }
    for(int i=0;i<n;i++) {
        C u;
        for(int j=0;j<3;j++) {
            double old=evaluate(a,n,roots[i],&u);
            C t=minus(roots[i],u);
            if(!finite_pair(t) || evaluate(a,n,t,NULL)>old) break;
            roots[i]=t;
        }
        double r=mag(roots[i]),noise,error=assess(a,n,roots[i],&u,&noise);
        if(!(error<2e-12) || !finite_pair(u) || mag(u)>1e-10*r || !r) return false;
        /* A tiny residual alone does not separate a pair of roots
           near a repeated zero. Refuse overlapping uncertainty disks. */
        if(!(noise<1e-6*r)) return false;
        double radius=n*mag(u)+noise;
        for(int j=0;j<n;j++) if(j!=i && mag(minus(roots[i],roots[j]))<=2*radius) return false;
    }
    return true;
}
static E value_at(const Poly *p,E z) {
    E f=p->a[p->d];
    for(int j=p->d-1;j>=0;j--) {
        f=cx(add(cx(mul(f,z)),p->a[j]));
        if(!gaussian(f,7)) return 0;
    }
    return f;
}
static E close_rational(double v) {
    if(!isfinite(v) || fabs(v)>1e7) return 0;
    for(int d=1;d<=32;d++) {
        double n=round(v*d);
        if(fabs(v*d-n)<=1e-10*fmax(1.,fabs(n))) return rat((int)n,d);
    }
    return 0;
}
/* Rational reconstruction only supplies a candidate. Zero remainder
   over Q(i), never proximity alone, permits an exact linear factor. */
static E recover(const Poly *p,C z) {
    if(!p->gaussian || p->d>20 || scratch_available()<3700) return 0;
    int saved=mark();
    E a=close_rational(z.x),b=close_rational(z.y);
    E y=0;
    if(a && b) {
        E t=cx(plus_i(a,b));
        if(isint(value_at(p,t),0)) y=t;
    }
    return retain_expr(saved,y);
}
static E decimal(C z) {
    if(!z.x) return mul(real(z.y),IUNIT);
    if(!z.y) return real(z.x);
    return plus_i(real(z.x),real(z.y));
}
static bool closed(const Poly *p,C z,E y,const C *a) {
    C u;
    if(!cas_solve_value(y,&u) || !finite_pair(u)) return false;
    return mag(minus(u,z))<=1e-9*fmax(mag(z),1e-30) &&
           evaluate(a,p->d,u,NULL)<2e-11;
}
/* Test the original domain even after exact polynomial cancellation.
   A near-zero divisor without proof of a common root is inconclusive. */
static bool accept(State *s,E y,C z) {
    for(int j=0;j<s->holes;j++) {
        Poly *h=s->bad+j;
        int mem=scratch_mark();
        C *a=scratch_try((h->d+1)*sizeof(C));
        if(!a || !coefficients(h,a)) return false;
        double error=evaluate(a,h->d,z,NULL);
        scratch_release(mem);
        if(!(error>2e-11)) {
            if(h->gaussian && gaussian(y,7)) {
                E f=value_at(h,y);
                if(isint(f,0)) return true;
                if(f && gaussian(f,7) && error>0) continue;
            }
            return false;
        }
    }
    for(int j=0;j<s->n;j++) {
        if(s->out[j]==y) return true;
        C v=s->value[j];
        double d=mag(minus(v,z));
        if(d>1e-12*fmax(mag(v),mag(z))) continue;
        if(gaussian(y,7) && gaussian(s->out[j],7)) {
            if(isint(cx(sub(y,s->out[j])),0)) return true;
            continue;
        }
        if(!d) return true;
        return false;
    }
    if(s->n==DEG) return false;
    int j=s->n++;
    while(j>0 && (z.x<s->value[j-1].x ||
           (z.x==s->value[j-1].x && z.y<s->value[j-1].y))) {
        s->value[j]=s->value[j-1];
        s->out[j]=s->out[j-1]; j--;
    }
    s->out[j]=y; s->value[j]=z;
    return true;
}
static E exact_root(E a) {
    return cx(unary(SQRT,a));
}
static void quadratic(E b,E c,E *y) {
    E d=exact_root(cx(sub(cx(mul(b,b)),cx(cas_scale(4,c)))));
    y[0]=cx(divide(sub(neg(b),d),integer(2)));
    y[1]=cx(divide(sub(d,b),integer(2)));
}
/* For X^3+3p X-2q take just one cube root and impose uv=-p.
   This is independent of the chosen branch of the first cube root. */
static bool formula(const Poly *p,E *y) {
    int n=p->d;
    if(!n || n>4 || scratch_available()<5300) return false;
    E a[4];
    for(int i=0;i<n;i++) {
        a[i]=cx(divide(p->a[i],p->a[n]));
        if(contains_kind(a[i],REAL) || contains_kind(a[i],WIDE)) return false;
    }
    if(n==1) { y[0]=cx(neg(a[0])); return true; }
    if(n==2) { quadratic(a[1],a[0],y); return true; }
    if(n==4) {
        if(!isint(a[1],0) || !isint(a[3],0)) return false;
        E t[2];
        quadratic(a[2],a[0],t);
        for(int i=0;i<2;i++) { y[2*i]=exact_root(t[i]); y[2*i+1]=cx(neg(y[2*i])); }
        return true;
    }
    E h=cx(divide(a[2],integer(3))),h2=cx(mul(h,h));
    E u=cx(sub(cx(divide(a[1],integer(3))),h2));
    E v=cx(sub(divide(sub(mul(h,a[1]),a[0]),integer(2)),mul(h,h2)));
    E d=exact_root(cx(add(cx(mul(v,v)),cx(mul(u,cx(mul(u,u)))))));
    E l=cx(add(v,d)),r=cx(sub(v,d));
    C w,z;
    if(!cas_solve_value(l,&w) || !cas_solve_value(r,&z) || (!mag(w) && !mag(z))) return false;
    E root=power(mag(w)>=mag(z)?l:r,rat(1,3));
    E im=divide(mul(IUNIT,unary(SQRT,integer(3))),integer(2));
    for(int j=0;j<3;j++) {
        E t=j?mul(root,add(rat(-1,2),j==1?im:neg(im))):root;
        y[j]=cx(sub(sub(t,divide(u,t)),h));
    }
    return true;
}
static void match_exact(const Poly *p,const C *a,const C *z,E *candidate) {
    Poly h=*p;
    E part[DEG+1];
    h.a=part;
    memcpy(part,p->a,(p->d+1)*sizeof(E));
    for(int i=0;i<p->d;i++) if(candidate[i]) {
        E root=candidate[i];
        for(int j=h.d-1;j>0;j--) h.a[j]=cx(add(h.a[j],cx(mul(root,h.a[j+1]))));
        h.a++; h.d--;
    }
    E answer[4];
    if(!formula(&h,answer)) return;
    for(int j=0;j<h.d;j++) {
        C u;
        if(!cas_solve_value(answer[j],&u)) continue;
        int best=-1;
        for(int i=0;i<p->d;i++) if(!candidate[i] &&
           (best<0 || mag(minus(z[i],u))<mag(minus(z[best],u)))) best=i;
        if(best>=0 && closed(p,z[best],answer[j],a)) candidate[best]=answer[j];
    }
}
/* With repeated roots the Euclidean sequence can exceed rational
   storage and the numerical disks can overlap. The approximations
   may still suggest a Gaussian rational root. Strip only factors
   whose exact synthetic division has zero remainder. */
static E guess(double v) {
    if(!isfinite(v) || fabs(v)>1e7) return 0;
    double best=.02;
    E y=0;
    for(int d=1;d<=16;d++) {
        double n=round(v*d),err=fabs(n/d-v);
        if(err<best) { best=err; y=rat((int)n,d); }
    }
    return y;
}
static bool deflate(State *s,Poly *p,const C *z) {
    if(!p->gaussian || p->d>20 || scratch_available()<4300) return false;
    for(int j=0;j<p->d;j++) {
        int saved=mark();
        E a=guess(z[j].x),b=guess(z[j].y);
        if(a && b) {
            E y=cx(plus_i(a,b));
            if(isint(value_at(p,y),0)) {
                C t;
                if(!cas_solve_value(y,&t) || !accept(s,y,t)) return false;
                do {
                    E factor[]={cx(neg(y)),O},q[20];
                    int d=p->d;
                    if(!divide_poly(p,&(Poly){1,factor,true},q) || p->d ||
                       !isint(p->a[0],0)) return false;
                    p->d=d-1;
                    memcpy(p->a,q,d*sizeof(E));
                } while(p->d && isint(value_at(p,y),0));
                CasRange live[]={{p->a,p->d+1},{s->out,s->n}};
                cas_retain_ranges(saved,live,2);
                return true;
            }
        }
        rewind_pool(saved);
    }
    return false;
}
static bool solve_part(State *s,E f);
/* Do not expand a high translated power. Solve y^n=t, y=a*x+b,
   then check that each transformed root maps back to its own y. */
static int translated(State *s,E f) {
    int k=op(f);
    if(k!=ADD && k!=SUB) return -1;
    E a=left(f),b=right(f);
    if(!depends(a,s->x)) { E t=a;a=b;b=t; }
    if(op(a)!=POW || left(a)==s->x || cas_exact_den(right(a))!=1 ||
       num(right(a))<2 || num(right(a))>DEG || depends(b,s->x) ||
       polynomial_order(left(a),s->x)!=1) return -1;
    Poly base;
    if(!polynomial(left(a),s->x,&base) || base.d!=1) return 0;
    C m,c;
    if(!cas_solve_value(base.a[1],&m) || !cas_solve_value(base.a[0],&c)) return 0;
    State t={.x=s->x,.budget=100};
    int n=num(right(a));
    t.out=scratch_try(n*sizeof(E)); t.value=scratch_try(n*sizeof(C));
    E g=node(k,node(POW,t.x,right(a)),b);
    if(!t.out || !t.value || !solve_part(&t,g) || t.all) return 0;
    for(int j=0;j<t.n;j++) {
        E y=cx(divide(sub(t.out[j],base.a[0]),base.a[1]));
        C z;
        if(!cas_solve_value(y,&z) || !finite_pair(z)) return 0;
        if(contains_kind(y,REAL)) y=decimal(z);
        C v=plus(prod(m,z),c);
        if(mag(minus(v,t.value[j]))>2e-11*mag(t.value[j]) || !accept(s,y,z)) return 0;
    }
    return 1;
}
static bool solve_part(State *s,E f) {
    int pass=translated(s,f);
    if(pass>=0) return pass;
    Poly p;
    if(!polynomial(f,s->x,&p)) return false;
    if(!p.d) { if(isint(p.a[0],0)) s->all=true; return true; }
    squarefree(&p);
    for(int j=0;j<s->holes;j++) while(remove_common(&p,s->bad+j)) tick();
    if(!p.d) return true;
    if(isint(p.a[0],0)) {
        if(!accept(s,Z,(C){0,0})) return false;
        do { p.a++; p.d--; } while(p.d && isint(p.a[0],0));
        if(!p.d) return true;
    }
    int mem=scratch_mark(),n;
retry:
    n=p.d;
    C *a=scratch_try((n+1)*sizeof(C)),*z=scratch_try(n*sizeof(C));
    E *candidate=scratch_try(n*sizeof(E));
    if(!a || !z || !candidate || !coefficients(&p,a)) return false;
    if(n==1) z[0]=ratio(scale(a[0],-1),a[1]);
    else if(!iterate(a,n,z)) {
        if(!deflate(s,&p,z)) return false;
        if(!p.d) return true;
        scratch_release(mem);
        goto retry;
    }
    for(int j=0;j<n;j++) {
        E y=recover(&p,z[j]);
        candidate[j]=y && closed(&p,z[j],y,a)?y:0;
    }
    match_exact(&p,a,z,candidate);
    for(int j=0;j<n;j++) {
        E y=candidate[j];
        C u=z[j];
        if(y) {
            if(!cas_solve_value(y,&u)) return false;
        } else {
            if(fabs(u.x)<64*DBL_EPSILON*fabs(u.y) && evaluate(a,n,(C){0,u.y},NULL)<=evaluate(a,n,u,NULL)) u.x=0;
            if(fabs(u.y)<64*DBL_EPSILON*fabs(u.x) && evaluate(a,n,(C){u.x,0},NULL)<=evaluate(a,n,u,NULL)) u.y=0;
            y=decimal(u);
        }
        if(!(evaluate(a,n,u,NULL)<2e-11) || !accept(s,y,u)) return false;
    }
    return true;
}
static bool factors(State *s,E f) {
    if(--s->budget<0) return false;
    int k=op(f);
    if(k==NEG || (k==POW && cas_exact_den(right(f))==1 && num(right(f))>0))
        return factors(s,left(f));
    if(k==MUL) return factors(s,left(f)) && factors(s,right(f));
    CasCheckpoint save=cas_checkpoint();
    if(!solve_part(s,f)) return false;
    scratch_release(save.mem);
    cas_retain_many(save.pool,s->out,s->n);
    return true;
}
static E solve(State *s,E f) {
    Fraction v;
    if(!fraction(s,f,&v)) return 0;
    s->bad=scratch_try(s->holes*sizeof(Poly)+1);
    s->out=scratch_try(DEG*sizeof(E));
    s->value=scratch_try(DEG*sizeof(C));
    if(!s->bad || !s->out || !s->value) return 0;
    for(int j=0;j<s->holes;j++) {
        if(!polynomial(s->divisor[j],s->x,s->bad+j)) return 0;
        if(!s->bad[j].d && isint(s->bad[j].a[0],0)) return fail("No solution");
    }
    if(!factors(s,v.p)) return 0;
    if(s->all) return s->holes?fail("Infinite solutions"):list(&s->x,1);
    return s->n?list(s->out,s->n):fail("No solution");
}
E cas_csolve_poly79(E f,E x) {
    if(op(x)!=VAR || scratch_available()<5800) return 0;
    CasCheckpoint save=cas_checkpoint();
    State state={.x=x,.budget=700};
    E y=solve(&state,f);
    scratch_release(save.mem);
    return retain_expr(save.pool,y);
}
