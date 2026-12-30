/* High derivatives of products of inverse angles, or an inverse angle
   times its quadratic weight. All angles in an input tree are radians:
   degree-mode scale factors are ordinary x-independent factors. */
#include "integrate.h"
#define O integer(1)
#define Z integer(0)
enum { MIXED=-1 };
#include "jet_ratio713.h"

typedef struct {
    E arg,q,scale;
    int kind,count,weight;
} Form;

static bool angle(E f)
{
    return contains_kind(f,ASIN) || contains_kind(f,ACOS) || contains_kind(f,ATAN);
}

/* Store the weight as twice its exponent. Do not match a denominator
   merely because it looks quadratic: compare every coefficient below. */
static bool match(Form *s,E f,E x,int e,int depth)
{
    if(depth>10) return false;
    int k=op(f);
    E a=left(f),b=right(f);
    if(!depends(f,x)) {
        s->scale=mul(s->scale,e==1?f:cas_pow_int(f,e));
        return true;
    }
    if(k>=ASIN && k<=ATAN) {
        if(e<1 || s->count+e>2) return false;
        if(!s->count) {
            s->arg=a;
            s->kind=k;
        } else if(s->arg!=a) return false;
        else if(s->kind!=k) {
            if(s->kind==ATAN || k==ATAN) return false;
            s->kind=MIXED;
        }
        s->count+=e;
        return true;
    }
    if(k==NEG) {
        if(e%2) s->scale=neg(s->scale);
        return match(s,a,x,e,depth+1);
    }
    if((k==MUL || k==DIV) && angle(f))
        return match(s,a,x,e,depth+1) && match(s,b,x,k==DIV?-e:e,depth+1);
    if(k==POW && e==1 && isint(b,2) && angle(a)) return match(s,a,x,2,depth+1);
    if(s->q || e==2 || e==-2) return false;
    s->q=f;
    s->weight=2*e;
    if(k==SQRT) { s->q=a;s->weight=e; }
    if(k==POW && (isint(b,-1) || (cas_exact_den(b)==2 && (num(b)==1 || num(b)==-1)))) {
        s->q=a;
        s->weight=s->weight*num(b)/den(b);
    }
    return true;
}
static bool weight(const Form *s,E x)
{
    if(!s->q) return s->count==2;
    bool tan=s->kind==ATAN;
    if(s->count!=1 || (tan?s->weight!=-2:(s->weight!=1 && s->weight!=-1))) return false;
    E u=cas_pow_int(s->arg,2);
    E q=tan?add(O,u):sub(O,u);
    if(q==s->q) return true;
    if(polynomial_order(s->q,x)!=2) return false;
    int d;
    E *p=cas_dense_poly(sub(s->q,q),x,&d);
    return d==0 && isint(p[0],0);
}

/* y=asin(t)^2, acos(t)^2, asin(t)acos(t):
      (1-t^2)y'' - t y' = 2 sign, sign=-1 for the product.
   y=atan(t)^2:
      (1+t^2)y'' + 2t y' = 2 atan'(t).
   At t=a/b write T=b^2 +/- a^2. Scale away the rational denominator:
      y^(i) = (b/T)^i (A_i U + B_i), U = T y'/b.
   The homogeneous solution A_1=1, A_0=0 yields the higher derivatives
   of atan itself, so the second forcing term needs no separate table.
   Each step keeps only two adjacent pairs plus one temporary integer. */
typedef struct { Big A,B; } Pair;
static bool step(Big *prev,const Big *cur,int i,int a,int T,bool tan,Big *tmp)
{
    *tmp=*cur;
    return scale_by(tmp,a) && scale_by(tmp,tan?-2*(i+1):2*i+1)
        && scale_by(prev,i) && scale_by(prev,tan?-(i+1):i)
        && scale_by(prev,T) && plus(prev,tmp,false);
}
static bool radical(Big *v,Big *prev,int n,int a,int T)
{
    /* D^n(angle sqrt(1-t^2)) =
       -(t y^(n)+(n-1)y^(n-1))/(2 sign) for n>=2. */
    return scale_by(v,-a) && scale_by(prev,1-n) && scale_by(prev,T)
        && plus(v,prev,false);
}
static E coefficient(Big *v,Big *d,int b,int T,int N,int n,int divisor,E c,E factor)
{
    if(!v->n) return Z;
    set(d,1);
    int a=num(c),h=den(c);
    /* Cancel common factors in (b c/T)^n before row multiplication. */
    int g=gcdsmall(b,T);
    b/=g;T/=g;
    int u=gcdsmall(a<0?-a:a,T),w=gcdsmall(b,h);
    if(!over(v,d,h/w,n) || !over(v,d,T/u,n)
        || !over(v,d,T,N-n) || (divisor>1 && !over(v,d,2,1))
        || (divisor>2 && !over(v,d,divisor/2,1))) return 0;
    if(!times(v,a/u,n) || !times(v,b/w,n) || !times(v,b,N-n)) return 0;
    /* Pull the user's constant into the fraction while it is still
       exact. In particular 180^2 from degree mode needs two factors. */
    if(!isint(factor,1)) {
        int m=num(factor);
        if(m<0) { v->n=-v->n;m=-m; }
        if(m==32400) { if(!over(d,v,180,1)) return 0;m=180; }
        if(!over(d,v,m,1) || !over(v,d,den(factor),1)) return 0;
    }
    bool negative=v->n<0;
    if(negative) v->n=-v->n;
    E r=ratio(v,d);
    return negative?neg(r):r;
}

static E exact(const Form *s,E t,E c,int n,E factor)
{
    int b=1,h=1;
    if(!lcm(t,&b) || !lcm(c,&h)) return 0;
    int k=s->kind,a=scaled(t,b),N=n+(s->weight<0);
    bool tan=k==ATAN;
    int T=b*b+(tan?a*a:-a*a);
    if(T<=0 || T>=BASE) return 0;
    Pair *prev=scratch_try(2*sizeof(Pair));
    Big *tmp=scratch_try(sizeof(Big));
    if(!prev || !tmp) return 0;
    Pair *cur=prev+1;
    set(&prev->A,0);set(&prev->B,0);
    set(&cur->A,1);set(&cur->B,0);
    for(int i=0;i<N-1;i++) {
        tick();
        if(!step(&prev->A,&cur->A,i,a,T,tan,tmp) ||
           !step(&prev->B,&cur->B,i,a,T,tan,tmp)) return 0;
        if(tan) {
            *tmp=cur->A;
            if(!scale_by(tmp,b) || !scale_by(tmp,b) || !scale_by(tmp,2) ||
               !plus(&prev->B,tmp,false)) return 0;
        } else if(!i) {
            set(&prev->B,T);
            if(!scale_by(&prev->B,k==MIXED?-2:2)) return 0;
        }
        Pair *swap=cur;cur=prev;prev=swap;
    }
    if(s->weight>0 && (!radical(&cur->A,&prev->A,n,a,T) ||
                       !radical(&cur->B,&prev->B,n,a,T))) return 0;
    int divisor=s->weight>0?2*b:s->weight?2:1;
    if(s->weight && k==ACOS) {
        cur->A.n=-cur->A.n;
        cur->B.n=-cur->B.n;
    }
    E theta=k==MIXED?sub(unary(ACOS,t),unary(ASIN,t)):unary(k,t);
    if(isint(theta,0)) set(&cur->A,0);
    if(!scale_by(&cur->A,k==MIXED?1:k==ACOS?-2:2)) return 0;
    E root=tan?integer(b):unary(SQRT,integer(T));
    /* Fold the square factor into A. Printing k*P/Q instead would
       multiply k*P before dividing on re-entry, even for |P|>DBL_MAX. */
    if(op(root)==MUL && cas_exact_den(left(root))==1) {
        if(!scale_by(&cur->A,num(left(root)))) return 0;
        root=right(root);
    }
    if(op(root)==NUM) {
        if(!scale_by(&cur->A,num(root))) return 0;
    } else theta=mul(root,theta);
    *prev=*cur;
    E A=coefficient(&cur->A,tmp,b,T,N,n,divisor,c,factor);
    E B=coefficient(&cur->B,tmp,b,T,N,n,divisor,c,factor);
    if(A && B) return add(mul(A,theta),B);
    /* If the common power alone would push an otherwise exact row
       beyond the integer buffer, keep it as an explicit factor. Divide
       each coefficient before multiplying by that factor, so that the
       two large operands of a finite quotient are scaled together. */
    int base=b*num(c);
    if(!base || n*log(fabs((double)base))>705) return 0;
    E unit=rat(1,den(c));
    A=coefficient(&prev->A,tmp,1,T,N,n,divisor,unit,factor);
    B=coefficient(&prev->B,tmp,1,T,N,n,divisor,unit,factor);
    if(!A || !B) return 0;
    E common=node(POW,integer(base),integer(n));
    if(N>n) common=cas_scale(b,common);
    return mul(common,add(mul(A,theta),B));
}

/* For t>0 the two terms of the acos-square recurrence cancel with
   condition number of order ((1+t)/(1-t))^n. Around t=1 instead use
   F(h)=acos(1-h)^2=2 sum (2h)^k/(k^2 binom(2k,k)), h=1-t.
   The weights are F'/2 and h(2-h)F'/2. All terms in a given derivative
   have the same sign for n>=2. */
static double near_one(double t,double c,int n,int w)
{
    int N=n+(w<0);
    double term=1,sum=1,h=1-t;
    for(int j=0;j<1024;j++) {
        if(!(j%16)) tick();
        int k=N+j;
        term*=h*(w>0?k*k-1:k*k)/((2*k+1.)*(j+1));
        sum+=term;
        if(term<1e-17*sum) break;
        if(j==1023) return NAN;
    }
    sum*=w>0?-n/(n-1.):w<0?1:2;
    for(int i=1;i<N;i++) sum*=-c*i*i/(2*i+1.);
    return N>n?sum:-c*sum;
}
static double approx(const Form *s,double t,double c,int n)
{
    int k=s->kind,N=n+(s->weight<0);
    bool tan=k==ATAN;
    double q=1+(tan?t*t:-t*t);
    double d0=0,d=1/q,p0=0;
    double p=tan?2*atan(t)*d:(k==MIXED?acos(t)-asin(t):
             k==ACOS?-2*acos(t):2*asin(t))/sqrt(q);
    for(int i=0;i<N-1;i++) {
        tick();
        double u=t*(tan?-2*(i+1):2*i+1),v=c*i*(tan?-(i+1):i);
        double r=tan?2*d:i?0:k==MIXED?-2:2;
        double y=c*(u*p+v*p0+r)/q;
        if(tan) {
            double v1=c*(u*d+v*d0)/q;
            d0=d;d=v1;
        }
        p0=p;p=y;
    }
    if(s->weight>0) p=-c*(t*p+c*(n-1)*p0);
    return s->weight?p/(k==ACOS?-2:2):c*p;
}
static E value(Form *s,E x,E p,int n)
{
    if(polynomial_order(s->arg,x)!=1 || !weight(s,x)) return 0;
    E t=subst(s->arg,x,p),c=diff(s->arg,x);
    if((op(t)!=NUM && op(t)!=REAL) || depends(c,x) || isint(c,0)) return 0;
    double z=scalar(t);
    if(!isfinite(z) || (s->kind!=ATAN && fabs(z)>=1)) return 0;
    if(z==0 && (s->kind==ATAN || s->kind==ASIN) &&
        ((n+(s->weight!=0))&1)) return Z;
    bool outer=op(c)!=NUM && op(c)!=REAL;
    if(outer) s->scale=mul(s->scale,node(POW,c,integer(n)));
    E r=0;
    bool stable=s->kind==ACOS && z*n>3;
    if(!stable && op(t)==NUM && op(c)!=REAL) {
        E a=op(s->scale)==MUL?left(s->scale):s->scale;
        int m=cas_exact_num(a);
        if(!m || den(a)>=BASE || ((m<=-BASE || m>=BASE) && m!=32400 && m!=-32400)) a=O;
        r=exact(s,t,outer?O:c,n,a);
        if(r && !isint(a,1)) s->scale=op(s->scale)==MUL?right(s->scale):O;
    }
    if(!r) {
        double m=outer?1:scalar(c);
        double v=stable?near_one(z,m,n,s->weight):approx(s,z,m,n);
        if(!isfinite(v)) return 0;
        r=real(v);
    }
    E v=mul(r,s->scale);
    if(contains_kind(v,REAL) && !contains_kind(r,REAL) && !contains_kind(s->scale,REAL))
        return node(MUL,s->scale,r);
    return v;
}

E cas_high_inverse713(E f,E x,int n,E p)
{
    if(n<5 || n>192 || !p || op(x)!=VAR || op(f)<MUL || op(f)>NEG ||
       !angle(f) || contains_kind(f,IMAG) || contains_kind(f,PIECE)) return 0;
    CasCheckpoint cp=cas_checkpoint();
    Form s={.scale=O};
    E y=match(&s,f,x,1,0)?value(&s,x,p,n):0;
    scratch_release(cp.mem);
    if(!y) { rewind_pool(cp.pool); return 0; }
    return retain_expr(cp.pool,y);
}
