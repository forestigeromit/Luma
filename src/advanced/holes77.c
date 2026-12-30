/* Normalized analytic tails for regularized finite integrals
   and high-order cancellation. T(k,n,z) = (F(z)-sum_{i<n} c_i z^i)/z^n.
   At zero return c_n, including parity-induced zeros. */
#include "integrate.h"
#include "literal733.h"

static E z(void){return integer(0);}
static E one(void){return integer(1);}
static bool zero(E f){return isint(f,0);}

/* Rational Maclaurin coefficients through order 9. LOG and SQRT
   denote log(1+z) and sqrt(1+z). */
static E coef(int k,int j){
    if(k==LOG) return j?rat(j%2?1:-1,j):z();
    if(k==ATAN) return j%2?rat(j&2?-1:1,j):z();
    if(k==SQRT){
        E q=one();
        for(int i=1;i<=j;i++) q=mul(q,rat(3-2*i,2*i));
        return q;
    }
    if(k==ASIN){
        if(!(j%2)) return z();
        E q=rat(1,j);
        for(int i=2;i<j;i+=2) q=mul(q,rat(i-1,i));
        return q;
    }
    if(k==TAN || k==TANH){
        static const int a[]={1,1,2,17,62},b[]={1,3,15,315,2835};
        return j%2?rat(a[j/2]*(k==TANH && (j&2)?-1:1),b[j/2]):z();
    }
    if(k!=EXP && (j%2)!=((k==SIN || k==SINH)?1:0)) return z();
    int f=1;
    for(int i=2;i<=j;i++) f*=i;
    return rat((k==COS || k==SIN) && (j&2)?-1:1,f);
}

/* Verify a Taylor subtraction term by term. A small floating result
   only triggers this check. It is never evidence of equal coefficients.
   The sign of the return value is the sign of the leading function. */
int cas_match742(E f,E *arg,E *exponent){
    /* Temporary linked terms preserve the signs of nested polynomials.
       They are released by analytic_gap742 after this one evaluation. */
    E terms=0;
    int sign=1;
    while(op(f)==ADD || op(f)==SUB){
        E a=left(f),b=right(f);
        bool subtr=op(f)==SUB;
        if((op(b)>=SIN && op(b)<=SQRT) || (op(b)==POW &&
           (op(left(b))==ADD || op(left(b))==SUB ||
            (op(left(b))==DIV && fabs(lit_gap740(left(b),one(),false))<.125)) && cas_exact_den(right(b)))){
            if(subtr)sign=-1;
            terms=node(ADD,a,terms);
            f=b;
            break;
        }
        terms=node(op(f),b,terms);
        f=a;
    }
    int k=op(f);
    E q=k==POW && op(right(f))==NUM?right(f):k==SQRT?rat(1,2):0;
    if(!q && (k<SIN || k>SQRT || k==ACOS)) return 0;
    E t=left(f);
    if(k==LOG || q){
        if(op(t)==ADD && isint(right(t),1)) t=left(t);
        else if((op(t)==ADD || op(t)==SUB) && isint(left(t),1))
            t=op(t)==SUB?neg(right(t)):right(t);
        else if(op(t)==NUM) t=sub(t,one());
        else if(op(t)==DIV) { E h=lit_combine733(SUB,t,one()); t=h?h:node(SUB,t,one()); }
        else return 0;
    }
    *arg=t;
    if(op(t)==NEG) t=left(t);
    int j=0;
    E bin=one();
    while(terms){
        if(!q && j>=10) return 0;
        E c=q?bin:coef(k,j);
        if(!zero(c)){
            int side=op(terms);
            E w=left(terms);
            terms=right(terms);
            bool flip=(side==SUB)==(sign<0);
            if((*arg!=t) && (j&1)) flip=!flip;
            if(flip)c=q?lit_combine733(SUB,z(),c):neg(c);
            if(!c) return 0;
            E p=j==0?one():j==1?t:q?cas_pow_int(t,j):node(POW,t,integer(j));
            E want=j==0?c:q?mul(c,p):isint(c,1)?p:node(MUL,c,p);
            if(op(c)==DIV && op(w)==DIV && op(left(w))==MUL && right(left(w))==p &&
               left(left(w))==left(c) && right(w)==right(c)) want=w;
            if(op(want)==REAL || (w!=want && !(op(w)==DIV && left(w)==p &&
                   cas_exact_num(c)==1 && isint(right(w),den(c))) && lit_order739(w,want))){
                if(op(w)==ADD || op(w)==SUB){
                    terms=node(op(w)==SUB?(side==ADD?SUB:ADD):side,right(w),terms);
                    terms=node(side,left(w),terms);
                    continue;
                }
                /* approx() can fold a whole prefix into one exact ratio.
                   Peel it only with exact arithmetic. A near match may
                   not consume an unbounded series of inferred terms. */
                if(!q || op(w)!=DIV || op(t)!=DIV || j>=24) return 0;
                E v=lit_combine733(MUL,c,p);
                E rest=v?lit_combine733(SUB,w,v):0;
                if(!rest || rest==w) return 0;
                terms=node(side,rest,terms);
            }
        } else if(q) return 0;
        if(q && terms){
            bin=lit_combine733(MUL,bin,sub(q,integer(j)));
            if(!bin || !(bin=lit_combine733(DIV,bin,integer(j+1)))) return 0;
        }
        j++;
    }
    if(q){ *exponent=q; return sign*j; }
    /* Skip the zero coefficient of the opposite parity so that a
       matching denominator can be removed before either power underflows. */
    if(k!=LOG && k!=SQRT && k!=EXP && (j%2)==(k!=COS && k!=COSH?0:1)) j++;
    return sign*(16*k+j);
}

static double sequence(int k,int j,double prev){
    if(!j) return k==COS || k==COSH || k==SQRT || k==EXP?1:0;
    if(k==LOG) return (j%2?1.:-1.)/j;
    if(k==SQRT) return prev*(3-2*j)/(2*j);
    if(k==ATAN) return j%2?(j&2?-1.:1.)/j:0;
    if(k==ASIN) return j==1?1:prev*(j-2)*(j-2)/(j*(j-1));
    if(k==TAN || k==TANH){
        static const double a[]={1.,1./3,2./15,17./315,62./2835};
        return j%2?a[j/2]*(k==TANH && (j&2)?-1:1):0;
    }
    if(k==EXP) return prev/j;
    if(j==1) return k==SIN || k==SINH?1:0;
    return prev*(k==COS || k==SIN?-1:1)/(j*(j-1));
}
static double tail(int k,int n,double v){
    double a[2]={0,0},s=0;
    bool tangent=k==TAN || k==TANH;
    bool entire=k==SIN || k==COS || k==SINH || k==COSH || k==EXP;
    bool step=k!=LOG && k!=SQRT && k!=EXP;
    double t=fabs(v);
    /* Division by cos recovers the tangent after the low-order
       polynomial has been removed in BOTH products. */
    if(tangent && t<=1){
        int c=k==TAN?COS:COSH;
        s=tail(k==TAN?SIN:SINH,n,v);
        for(int i=1;i<n;i+=2) s-=sequence(k,i,0)*tail(c,n-i,v);
        return s/(k==TAN?cos(v):cosh(v));
    }
    if(t<=(entire?3:.68)){
        double u=1,err=0;
        for(int i=0;i<n+124;i++){
            int b=step?i%2:0;
            double d=a[b]=sequence(k,i,a[b]);
            if(i<n) continue;
            double w=u*d-err,next=s+w;
            err=(next-s)-w;
            s=next;
            if((d && fabs(u*d)<1.e-18*fabs(s) && i>=n+3) || !v) break;
            u*=v;
        }
        return s;
    }
    double p=1;
    for(int i=0;i<n;i++){
        int b=step?i%2:0;
        double d=a[b]=sequence(k,i,a[b]);
        s+=d*p;p*=v;
    }
    double y;
    switch(k){
    case LOG:y=log1p(v);break;
    case SQRT:y=sqrt(1+v);break;
    default:y=apply_real(k,v,0);
    }
    return (y-s)/p;
}
double cas_tail77(int code,double u){
    return isfinite(u)?tail(code/16,code%16,u):NAN;
}

/* A conservative interval extension. It is used to certify the
   real branch and to rule out any other zero of a reciprocal. */
typedef struct {double a,b;} Band;
static bool band(E f,E x,Band box,Band *w,int depth){
    if(depth>22) return false;
    tick();
    if(f==x){*w=box;return true;}
    int k=op(f);
    if(!depends(f,x)){
        w->a=w->b=numeric(f,0,0);
        return isfinite(w->a);
    }
    Band a,b;
    E p=left(f),q=right(f);
    if(!band(p,x,box,&a,depth+1)) return false;
    if(k==NEG){w->a=-a.b;w->b=-a.a;return true;}
    if(k==POW){
        if(cas_exact_den(q)!=1 || num(q)<1 || num(q)>24) return false;
        double u=pow(a.a,num(q)),v=pow(a.b,num(q));
        w->a=(!(num(q)&1) && a.a<=0 && a.b>=0)?0:fmin(u,v);
        w->b=fmax(u,v);
    }else if(k>=ADD && k<=DIV){
        if(!band(q,x,box,&b,depth+1)) return false;
        if(k==ADD){w->a=a.a+b.a;w->b=a.b+b.b;}
        else if(k==SUB){w->a=a.a-b.b;w->b=a.b-b.a;}
        else{
            if(k==DIV){
                if(!(b.a==b.b && b.a)) return false;
                b.a=b.b=1/b.a;
            }
            double c=a.a*b.a,d=a.a*b.b,e=a.b*b.a,g=a.b*b.b;
            w->a=fmin(fmin(c,d),fmin(e,g));w->b=fmax(fmax(c,d),fmax(e,g));
        }
    }else if(k==SIN && a.a>=-1.57 && a.b<=1.57){
        w->a=sin(a.a);w->b=sin(a.b);
    }else if(k==SIN || k==COS){w->a=-1;w->b=1;}
    else if(k==COSH){w->a=1;w->b=cosh(fmax(fabs(a.a),fabs(a.b)));}
    else{
        if(k<SIN || k>SQRT || k==ACOS ||
           (k==TAN && (a.a<=-1.57079632679489 || a.b>=1.57079632679489)) ||
           (k==ASIN && (a.a< -1 || a.b>1)) ||
           (k==LOG && a.a<=1.e-12) || (k==SQRT && a.a<0)) return false;
        w->a=apply_real(k,a.a,0);w->b=apply_real(k,a.b,0);
    }
    return isfinite(w->a) && isfinite(w->b);
}

/* Split f = c + v*next. Constants required to vanish are checked
   with exact arithmetic. A sum may cancel even when its individual
   terms have a nonzero value or slope. */
typedef struct { E x,v; int fuel; } Split;
typedef struct {E c,rest;} Row;
static bool peel(Split *s,E f,Row *r){
    tick();
    if(--s->fuel<0) return false;
    if(f==s->v){*r=(Row){z(),one()};return true;}
    if(!depends(f,s->x)){
        if(op(f)!=NUM) return false;
        *r=(Row){f,z()};return true;
    }
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==REM77 || (k>=SIN && k<=SQRT && k!=ACOS)){
        int n=0;
        if(k==REM77){k=num(b)/16;n=num(b)%16;}
        else if(k==LOG || k==SQRT) a=sub(a,one());
        Row u;
        if(n>=10 || !peel(s,a,&u) || !zero(u.c)) return false;
        r->c=coef(k,n);
        r->rest=mul(u.rest,node(REM77,a,integer(k*16+n+1)));
        return true;
    }
    if(k<ADD || k>NEG) return false;
    Row l,h;
    if(!peel(s,a,&l)) return false;
    if(k==NEG){*r=(Row){neg(l.c),neg(l.rest)};return true;}
    if(k==POW && cas_exact_den(b)==1 && num(b)>0 && num(b)<=16){
        int n=num(b);
        E w=one(),t=one();
        if(zero(l.c)) w=power(a,integer(n-1));
        else for(int i=1;i<n;i++){t=mul(t,l.c);w=add(mul(a,w),t);}
        *r=(Row){power(l.c,b),mul(l.rest,w)};
    }else if(k==DIV && cas_exact_num(b)){
        *r=(Row){divide(l.c,b),divide(l.rest,b)};
    }else{
        if(k>MUL || !peel(s,b,&h)) return false;
        r->c=binary(k,l.c,h.c);
        r->rest=k==MUL?add(mul(l.rest,b),mul(l.c,h.rest)):binary(k,l.rest,h.rest);
    }
    return op(r->c)==NUM;
}
static bool entire_quotient(E a,E x){
    if(!depends(a,x)) return false;
    for(int k=SIN;k<=SQRT;k++) if(contains_kind(a,k)) return true;
    return false;
}
/* Integrate the Taylor remainder of atan(m*x)/x^n by parts.
   The derivative after subtraction is a single geometric remainder. */
static E arc(E a,E x,int n,E lo,E hi){
    if(n<2 || op(a)!=SUB || op(left(a))!=ATAN || polynomial_order(right(a),x)>=n ||
       polynomial_order(right(a),x)<0) return 0;
    E t=left(left(a));
    if(polynomial_order(t,x)!=1 || !zero(subst(t,x,z()))) return 0;
    E m=diff(t,x);
    if(!cas_exact_num(m)) return 0;
    E y=z();
    bool mirror=zero(add(lo,hi));
    if(mirror && n%2==0) return z();
    for(int k=mirror?1:0;k<2;k++){
        E u=k?hi:lo;
        if(zero(u)) continue;
        E v=mul(m,u);
        if(fabs(numeric(v,0,0))<.1) return 0;
        E r=n%2?unary(ATAN,v):mul(rat(1,2),unary(LOG,add(one(),mul(v,v))));
        E c=cas_scale((n/2)%2?-1:1,power(m,integer(n-1)));
        E t=power(u,integer(1-n));
        E p=mul(t,subst(right(a),x,u)),g;
        if(n%2){
            c=sub(c,t);
            if(op(r)==DIV && op(right(r))==NUM && op(c)==NUM){
                c=divide(c,right(r));r=left(r);
            }
            g=add(p,mul(c,r));
        }else g=sub(add(p,mul(c,r)),mul(t,unary(ATAN,v)));
        y=k?add(y,g):neg(g);
    }
    return divide(y,integer(mirror?(n-1)/2:n-1));
}

/* Showing that an interval enclosure has positive width is not a
   proof that the original expression varies. Polynomial identities
   can make a quotient undefined on its whole integration interval. */
static bool varies(E f,E x){
    tick();
    if(f==x) return true;
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==NEG || (k>=SIN && k<=SQRT) || k==POW) return varies(a,x);
    if(k>=ADD && k<=DIV){
        if(!depends(b,x) && (k<=SUB || cas_strict_sign(b))) return varies(a,x);
        if(!depends(a,x) && (k<=SUB || cas_strict_sign(a))) return varies(b,x);
        int d=polynomial_order(f,x);
        if(d>=1 && d<=ROOT_DEG){
            E *c=cas_dense_poly(f,x,&d);
            return d>0 && cas_exact_num(c[d]);
        }
    }
    return false;
}

static E attempt(E a,E d,E x,Band box,int n,E lo,E hi){
    Band u;
    if(!band(d,x,box,&u,0) || u.a>0 || u.b<0 || !(u.a<u.b) ||
       !band(a,x,box,&u,0)) return 0;
    if(!varies(d,x)) return 0;
    E v=d;
    for(int mode=0;mode<=1;mode++) {
        CasCheckpoint cp=cas_checkpoint();
        E den=one();
        if(mode){
            int k=op(d);
            if(k==SUB && isint(right(d),1) && op(left(d))==EXP) v=left(left(d));
            else if(k==LOG) v=sub(left(d),one());
            else if(k==SIN || k==SINH || k==TAN || k==TANH || k==ATAN || k==ASIN) v=left(d);
            else return 0;
            if(!band(v,x,box,&u,0) || u.a>0 || u.b<0 || !(u.a<u.b) ||
               (k==SIN && (u.a<=-3.14159265358979 || u.b>=3.14159265358979))) return 0;
            if(op(v)==NEG && left(v)==x) v=x;
            if(op(v)==MUL && cas_exact_num(left(v)) && right(v)==x) v=x;
            Split t={x,v,48}; Row r;
            if(!peel(&t,d,&r) || !zero(r.c)) return 0;
            den=power(r.rest,integer(n));
        }
        Split s={x,v,256};
        E y=a;
        for(int i=0;i<n;i++){
            Row r;
            if(!peel(&s,y,&r) || !zero(r.c)){y=0;break;}
            y=r.rest;
        }
        if(y){
            if(zero(y)) return z();
            if(!mode && d==x){
                E out=arc(a,x,n,lo,hi);
                if(out) return out;
            }
            return quadrature(divide(y,den),x,box.a,box.b);
        }
        cas_rewind(cp.mem,cp.pool);
    }
    return 0;
}
static E regular(E f,E x,Band box,E lo,E hi){
    if(op(f)!=DIV || !(box.a<box.b) || cas_degrees() ||
       !depends(right(f),x) || !entire_quotient(f,x) || contains_kind(f,REAL)) return 0;
    E a=left(f),d=right(f);
    int n=1;
    if(op(d)==POW && cas_exact_den(right(d))==1 && num(right(d))>0 && num(right(d))<=10){
        n=num(right(d));d=left(d);
    }
    return attempt(a,d,x,box,n,lo,hi);
}
E cas_holes77(E f,E x,E lo,E hi){
    if(!contains_kind(f,DIV) || cas_sum_parameters(f,x)) return 0;
    Band box={numeric(lo,0,0),numeric(hi,0,0)};
    if(!isfinite(box.a) || !isfinite(box.b) || box.b-box.a>4000) return 0;
    CasCheckpoint cp=cas_checkpoint();
    /* Keep existing exact Fourier moments unless a small argument
       would make individual pole terms ill-conditioned. */
    E y=0;
    if(op(f)==DIV && (right(f)==x || (op(right(f))==POW && left(right(f))==x)) &&
       (contains_kind(f,SIN) || contains_kind(f,COS)) &&
       (!box.a || fabs(box.a)>.05) && (!box.b || fabs(box.b)>.05) &&
       box.a<=0 && box.b>=0){
        extern E cas_bound_moment(E,E,E,E);
        y=cas_bound_moment(f,x,lo,hi);
        if(!y) cas_rewind(cp.mem,cp.pool);
    }
    if(!y) y=regular(f,x,box,lo,hi);
    scratch_release(cp.mem);
    return retain_expr(cp.pool,y);
}


/* The same tails can reappear after specializing a symbolic result.
   Match the actual subtracted polynomial, never a small float gap. */
double cas_diff77(E a,E b,double t){
    if(!t || !(fabs(t)<.5)) return NAN;
    if(op(a)==SIN && left(a)==b) return t*t*t*tail(SIN,3,t);
    if(op(a)==EXP){
        E u=left(a);
        if((op(b)==ADD && ((isint(left(b),1) && right(b)==u) ||
                           (isint(right(b),1) && left(b)==u))) ||
           (op(u)==NUM && op(b)==NUM && den(u)==den(b) &&
            (int64_t)den(u)+num(u)==num(b))) return t*t*tail(EXP,2,t);
        return NAN;
    }
    if(op(b)!=EULERG || op(a)!=SUB || op(right(a))!=LOG) return NAN;
    E f=left(a),u=left(f),v=left(right(a));
    bool cos=op(f)==CINT;
    if(!cos && op(f)!=EINT) return NAN;
    if(!((u==v && t>0) || (op(v)==ABS && left(v)==u) ||
         (op(u)==NUM && op(v)==NUM && den(u)==den(v) && -(int64_t)num(u)==num(v) && num(v)>0))) return NAN;
    double r=0,m=1;
    for(int j=1;j<=20;j++){
        m*=t/j;
        if(!cos || !(j%2)) r+=(cos && (j&2)?-m:m)/j;
    }
    return r;
}
