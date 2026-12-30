/* Rational functions of several real roots y_i^p=P_i(x), p=2 or 3.
   Use formal products first. A nonzero norm makes division valid even
   if the generators turn out to be dependent. A negative certificate
   requires a separate check that a character actually occurs alone. */
#include "qfield.h"

enum { ROOTS=4, WIDTH=16 };
typedef struct {
    E x,base[ROOTS],tag[ROOTS];
    QFrac d[ROOTS],work;
    int n,p,width;
    bool merged,diagnose;
} Field;
typedef struct { unsigned mask; QFrac c[]; } Element;

static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool exact(E a) { return op(a)==NUM; }
static int bytes(const Field *s) { return sizeof(Element)+s->width*sizeof(QFrac); }
static Element *alloc(const Field *s) { return scratch_try(bytes(s)); }

/* When P=c^p Q, use the same generator. The candidate is checked over
   Q, and c must be positive for an even root. */
static E proportional(const QPoly *a,const QPoly *b,int p)
{
    if(a->d!=b->d) return 0;
    E v=divide(a->c[a->d],b->c[b->d]);
    if(!exact(v) || (p==2 && num(v)<0)) return 0;
    E c;
    if(p==2) c=unary(SQRT,v);
    else {
        int u=(int)(pow(fabs((double)num(v)),1.0/3)+0.5);
        int w=(int)(pow(den(v),1.0/3)+0.5);
        c=rat(num(v)<0?-u:u,w);
    }
    if(!exact(c) || cas_pow_int(c,p)!=v) return 0;
    for(int j=0;j<a->d;j++) if(a->c[j]!=mul(v,b->c[j])) return 0;
    return c;
}

/* Keep products under a single principal square root; extracting a
   square here could incorrectly replace |x-c| by x-c. */
static E identify(E f,Field *s,int depth)
{
    tick();
    if(f==s->x || exact(f)) return f;
    if(depth>16) return 0;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==SQRT || k==ABS || (k==POW && exact(b) && den(b)>1)) {
        if(k==ABS) a=power(a,integer(2));
        int p=k==POW?den(b):2,e=k==POW?num(b):1;
        if(p>3 || (s->p && p!=s->p) || e>ROOT_DEG || e< -ROOT_DEG) return 0;
        int i=0;
        while(i<s->n && s->base[i]!=a) i++;
        if(i==s->n) {
            if(i>=ROOTS || s->width*p>WIDTH) return 0;
            QFrac *r=&s->d[i];
            if(!qf_read(a,s->x,r) || r->q.d || qp_zero(&r->p)) return 0;
            for(int j=0;j<i;j++) {
                E c=proportional(&r->p,&s->d[j].p,p);
                if(c) {
                    s->merged=true;
                    return power(mul(c,s->tag[j]),integer(e));
                }
            }
            s->base[i]=a; s->tag[i]=var('0'+i);
            s->n++; s->p=p; s->width*=p;
        }
        return cas_pow_int(s->tag[i],e);
    }
    if(k<ADD || k>NEG || (k==POW && (!exact(b) || num(b)<-15 || num(b)>15))) return 0;
    E u=identify(a,s,depth+1);
    if(!u || (b && !(b=identify(b,s,depth+1)))) return 0;
    return node(k,u,b);
}

static bool positive(const Field *s,E v)
{
    if(!exact(v)) return false;
    for(int i=0;i<s->n;i++) {
        const QPoly *p=&s->d[i].p;
        E y=p->c[p->d];
        for(int k=p->d-1;k>=0;k--) {
            E t=mul(y,v);
            if(!exact(t) || !exact(y=add(t,p->c[k]))) return false;
        }
        if(num(y)<=0) return false;
    }
    return true;
}

/* A strict rational witness, or a common positive ray, certifies a
   nonempty open real domain. Failure to find one is inconclusive. */
static bool domain(const Field *s)
{
    if(s->p==3) return true;
    bool left=true,right=true;
    E cut[ROOTS];
    int n=0;
    for(int i=0;i<s->n;i++) {
        const QPoly *p=&s->d[i].p;
        bool pos=num(p->c[p->d])>0;
        right&=pos;
        left&=pos!=((p->d&1)!=0);
        if(p->d==1 || p->d==2) {
            E v=divide(neg(p->c[p->d-1]),mul(integer(p->d),p->c[p->d]));
            if(exact(v)) cut[n++]=v;
        }
    }
    if(left || right || positive(s,z())) return true;
    for(int i=0;i<n;i++) {
        if(positive(s,cut[i])) return true;
        for(int j=0;j<i;j++)
            if(positive(s,divide(add(cut[i],cut[j]),integer(2)))) return true;
    }
    for(int i=1;i<=8;i*=2)
        if(positive(s,integer(i)) || positive(s,integer(-i)) ||
           positive(s,rat(1,i)) || positive(s,rat(-1,i))) return true;
    const QPoly *p[ROOTS];
    for(int i=0;i<s->n;i++) p[i]=&s->d[i].p;
    return qp_common_interval(p,s->n)==1;
}

static void unit(Element *a,int i)
{
    a->mask=1u<<i;
    qp_set(&a->c[i].p,one()); qp_set(&a->c[i].q,one());
}

/* The summands are reduced, so only factors of gcd(q1,q2) can cancel
   after adding over the least common denominator. Avoid a high-degree
   GCD whose intermediate coefficients can overflow even on small data. */
static bool sum(QFrac *r,const QFrac *v,int sign)
{
    QPoly g,a,b,t;
    if(!qp_gcd(&g,&r->q,&v->q) || !qp_div(&a,&r->q,&g) ||
       !qp_div(&b,&v->q,&g) || !qp_mul(&r->p,&r->p,&b) ||
       !qp_mul(&t,&v->p,&a) || !qp_addmul(&r->p,&t,0,integer(sign)) ||
       !qp_mul(&r->q,&a,&v->q)) return false;
    if(!g.d || qp_zero(&r->p)) return true;
    return qp_gcd(&t,&r->p,&g) && qp_div(&r->p,&r->p,&t) && qp_div(&r->q,&r->q,&t);
}

static bool accumulate(Element *a,int i,const QFrac *v,int sign)
{
    unsigned flag=1u<<i;
    QFrac *r=&a->c[i];
    if(!(a->mask&flag)) {
        *r=*v;
        if(sign<0 && !qp_scale(&r->p,integer(-1))) return false;
    } else if(!sum(r,v,sign)) return false;
    if(qp_zero(&r->p)) a->mask&=~flag;
    else a->mask|=flag;
    return true;
}

/* The index stores base-p exponents. Crossing p replaces y_i^p by
   P_i. For a cubic adjugate multiply the two conjugates together:
   equal digits get coefficient 1, unequal digits get omega+omega^2=-1. */
static bool product(Field *s,Element *out,const Element *a,const Element *b,int adj)
{
    int mem=scratch_mark();
    Element *r=alloc(s);
    if(!r) return false;
    QFrac *v=&s->work;
    for(int i=0;i<s->width;i++) if(a->mask&(1u<<i))
    for(int j=adj?i:0;j<s->width;j++) if(b->mask&(1u<<j)) {
        tick();
        if(!qf_op(v,MUL,&a->c[i],&b->c[j])) return false;
        int index=0,sign=1;
        for(int k=0,m=1;k<s->n;k++,m*=s->p) {
            int h=i/m%s->p+j/m%s->p;
            if(h>=s->p && !qf_op(v,MUL,v,&s->d[k])) return false;
            index+=h%s->p*m;
        }
        if(adj && i!=j) {
            if(i/adj%3!=j/adj%3) sign=-1;
            else if(!qp_scale(&v->p,integer(2))) return false;
        }
        if(!accumulate(r,index,v,sign)) return false;
    }
    memcpy(out,r,bytes(s));
    scratch_release(mem);
    return true;
}

static bool quotient(Field *s,Element *a,Element *b)
{
    int mem=scratch_mark();
    Element *c=alloc(s);
    if(!c) return false;
    for(int m=s->width/s->p;m && b->mask!=1;m/=s->p) {
        if(!b->mask) return false;
        if(!(b->mask&(b->mask-1))) {
            /* A single monomial only needs the complementary powers. */
            int i=0,j=0;
            while(!(b->mask&(1u<<i))) i++;
            for(int k=1;k<s->width;k*=s->p)
                j+=(s->p-i/k%s->p)%s->p*k;
            unit(c,j);
        } else {
            if(b->mask<(1u<<m)) continue;
            if(s->p==3) {
                if(!product(s,c,b,b,m)) return false;
            } else {
                memcpy(c,b,bytes(s));
                for(int i=m;i<2*m;i++) if(c->mask&(1u<<i))
                    if(!qp_scale(&c->c[i].p,integer(-1))) return false;
            }
        }
        if(!product(s,a,a,c,0) || !product(s,b,b,c,0) || b->mask>=(1u<<m)) return false;
    }
    if(b->mask!=1) return false;
    for(int i=0;i<s->width;i++) if(a->mask&(1u<<i))
        if(!qf_op(&a->c[i],DIV,&a->c[i],&b->c[0])) return false;
    scratch_release(mem);
    return true;
}

static bool expand(E f,Field *s,Element *a)
{
    tick();
    bool scalar=true;
    for(int i=0,m=1;i<s->n;i++,m*=s->p) {
        if(f==s->tag[i]) { unit(a,m); return true; }
        if(depends(f,s->tag[i])) scalar=false;
    }
    if(scalar) {
        if(!qf_read(f,s->x,&a->c[0])) return false;
        a->mask=!qp_zero(&a->c[0].p);
        return true;
    }
    if(!expand(left(f),s,a)) return false;
    int k=op(f);
    if(k==NEG) {
        for(int i=0;i<s->width;i++) if(a->mask&(1u<<i))
            if(!qp_scale(&a->c[i].p,integer(-1))) return false;
        return true;
    }
    int mem=scratch_mark();
    Element *b=alloc(s);
    if(!b) return false;
    if(k==POW) {
        int n=num(right(f));
        memcpy(b,a,bytes(s)); unit(a,0);
        if(n<0) {
            if(!quotient(s,a,b)) return false;
            memcpy(b,a,bytes(s)); unit(a,0); n=-n;
        }
        while(n) {
            if((n&1) && !product(s,a,a,b,0)) return false;
            if((n>>=1) && !product(s,b,b,b,0)) return false;
        }
    } else {
        if(!expand(right(f),s,b)) return false;
        if(k==MUL || k==DIV) {
            if(!(k==MUL?product(s,a,a,b,0):quotient(s,a,b))) return false;
        } else for(int i=0;i<s->width;i++) if(b->mask&(1u<<i))
            if(!accumulate(a,i,&b->c[i],k==ADD?1:-1)) return false;
    }
    scratch_release(mem);
    return true;
}

static bool radicand(QPoly *p,const Field *s,int index)
{
    qp_set(p,one());
    for(int k=0;index;k++,index/=s->p)
        for(int j=index%s->p;j;j--)
            if(!qp_mul(p,p,&s->d[k].p)) return false;
    return true;
}

/* Two modes have the same character exactly if their ratio is rational
   over C(x). Test whether the exponent difference gives a p-th power up
   to a constant. A failed exact operation never proves independence. */
static bool distinct(const Field *s,int i,int j)
{
    int index=0,degree=0;
    for(int k=0,m=1;k<s->n;k++,m*=s->p) {
        int e=(s->p+i/m%s->p-j/m%s->p)%s->p;
        index+=e*m;
        degree+=e*s->d[k].p.d;
    }
    if(degree%s->p) return true;
    QPoly a,b,c;
    if(!degree || !radicand(&a,s,index)) return false;
    while(a.d) {
        if(squarefree_mod(a.c,a.d)) return true;
        if(!qp_deriv(&b,&a) || !qp_gcd(&c,&a,&b) || !qp_div(&b,&a,&c) || !b.d) return false;
        for(int k=0;k<s->p;k++) {
            if(!qp_divrem(&a,&b,&c)) return false;
            if(!qp_zero(&a)) return true;
            a=c;
        }
    }
    return false;
}

static bool isolated(const Field *s,const Element *a,int i)
{
    if(!i || !distinct(s,i,0)) return false;
    for(int j=1;j<s->width;j++) if(j!=i && (a->mask&(1u<<j)))
        if(!distinct(s,i,j)) return false;
    return true;
}

static E component(const Field *s,const QFrac *c,int i,bool *proved)
{
    E x=s->x,f=qf_expr(c,x),y;
    if(!i) {
        y=risch_base(f,x);
        return y ? y : tower_search(f,x);
    }
    QPoly p;
    if(!radicand(&p,s,i)) return 0;
    E R=power(qp_expr(&p,x),rat(1,s->p));
    if(!p.d) {
        y=risch_base(f,x);
        return y ? mul(R,y) : 0;
    }
    QPoly q;
    if(c->q.d && qp_div(&q,&p,&c->q))
        f=divide(mul(qp_expr(&c->p,x),qp_expr(&q,x)),
                 s->p==2?R:power(qp_expr(&p,x),rat(2,3)));
    else if(qp_div(&q,&c->q,&p))
        f=divide(divide(qp_expr(&c->p,x),qp_expr(&q,x)),
                 s->p==2?R:power(qp_expr(&p,x),rat(2,3)));
    else f=mul(f,R);
    if(p.d<=2 && (y=radical_int(f,x))) return y;
    if(p.d==1 && (y=puiseux_int(f,x))) return y;
    if(p.d>=3 && s->p==2) {
        y=algebraic_int(f,x,proved);
        if(y || *proved) return y;
    }
    y=kummer_int(f,x,proved);
    if(y || *proved) return y;
    return binomial_int(f,x,proved);
}

/* Two quadratic components may have opposite poles introduced solely
   by conjugation. At a common point r, write P=A*y^2+B*y+C, y=x-r.
   For C>0, d log|(C+B*y/2+sqrt(C)*sqrt(P))/y|=-sqrt(C) dx/(y*sqrt(P)).
   Combine the logarithms before evaluating at y=0. */
static E at_pole(const Field *s,E r,bool twice)
{
    if(!exact(r)) return 0;
    E x=s->x,y=sub(x,r),R[2],L[2],F[2],A[2],B[2],w=0;
    for(int i=0;i<2;i++) {
        const QPoly *p=&s->d[i].p;
        A[i]=qp_at(p,2);
        E t=mul(A[i],r),b=qp_at(p,1),C=cas_add_mul(p->c[0],r,add(t,b));
        B[i]=cas_add_mul(t,rat(1,2),b);
        if(!exact(C) || num(C)<=0 || !exact(B[i]) ||
           mul(B[i],B[i])==mul(A[i],C)) return 0;
        w=unary(SQRT,C);
        R[i]=unary(SQRT,s->base[i]);
        L[i]=add(cas_add_mul(C,B[i],y),mul(w,R[i]));
        F[i]=radical_int(divide(one(),R[i]),x);
        if(!F[i]) return 0;
    }
    E log=cas_log_abs(divide(L[1],L[0]));
    if(!twice) return add(add(sub(R[0],R[1]),sub(mul(B[0],F[0]),mul(B[1],F[1]))),mul(w,log));
    E pole=divide(mul(sub(A[1],A[0]),y),add(R[0],R[1]));
    return add(add(pole,sub(mul(A[0],F[0]),mul(A[1],F[1]))),mul(divide(B[0],w),log));
}

static E paired(const Field *s,const Element *a)
{
    if(s->p!=2 || s->n!=2 || a->mask!=6 || s->d[0].p.d>2 || s->d[1].p.d>2) return 0;
    const QFrac *u=&a->c[1],*v=&a->c[2];
    const QPoly *q=&u->q;
    if(u->p.d || v->p.d || !q->d || q->d>2 || q->d!=v->q.d ||
       neg(u->p.c[0])!=v->p.c[0] || memcmp(q->c,v->q.c,(q->d+1)*sizeof(E))) return 0;
    QPoly diff=s->d[0].p;
    if(!qp_addmul(&diff,&s->d[1].p,0,integer(-1)) || !qp_div(&diff,&diff,q)) return 0;
    E center=neg(q->c[0]),delta=z(),ans;
    if(q->d==2) {
        center=mul(rat(-1,2),q->c[1]);
        E d=sub(mul(center,center),q->c[0]);
        if(!exact(d) || num(d)<0 || !exact(delta=unary(SQRT,d))) return 0;
    }
    if(isint(delta,0)) ans=at_pole(s,center,q->d==2);
    else {
        E l=at_pole(s,sub(center,delta),false),h=at_pole(s,add(center,delta),false);
        if(!l || !h) return 0;
        ans=divide(sub(h,l),mul(integer(2),delta));
    }
    return ans ? mul(u->p.c[0],ans) : 0;
}

static E append(E a,E b)
{
    if(op(b)==ADD || op(b)==SUB)
        return binary(op(b),append(a,left(b)),right(b));
    return add(a,b);
}

static bool inexact(E f)
{
    tick();
    return op(f)==REAL || (op(f)>=ADD && (inexact(left(f)) || inexact(right(f))));
}

/* Compute the square root from the leading terms, then check all
   coefficients by multiplying back. The leading sign is positive. */
static bool square_root(QPoly *a)
{
    int n=a->d/2;
    if(a->d%2 || num(a->c[a->d])<=0) return false;
    QPoly b,t;
    b.d=n;
    E c=b.c[n]=unary(SQRT,a->c[2*n]);
    if(!exact(c) || !exact(c=add(c,c))) return false;
    for(int i=n-1;i>=0;i--) {
        E v=a->c[n+i];
        for(int j=i+1;j<n;j++) {
            E m=mul(b.c[j],b.c[n+i-j]);
            if(!exact(m) || !exact(v=sub(v,m))) return false;
        }
        if(!exact(b.c[i]=divide(v,c))) return false;
    }
    if(!qp_mul(&t,&b,&b) || memcmp(t.c,a->c,(a->d+1)*sizeof(E))) return false;
    *a=b;
    return true;
}

/* If a line v is positive for x=c+/-t, t>0, nonpositive
   coefficients of P(c+/-t) exclude that ray without large polynomial remainders. */
static bool excludes_ray(const QPoly *p,const QPoly *v)
{
    if(v->d!=1) return false;
    QPoly line,t;
    line.d=1;
    line.c[0]=divide(neg(v->c[0]),v->c[1]);
    if(!exact(line.c[0])) return false;
    line.c[1]=integer(num(v->c[1])>0?1:-1);
    qp_set(&t,p->c[p->d]);
    for(int k=p->d-1;k>=0;k--) {
        if(!qp_mul(&t,&t,&line) || !exact(t.c[0]=add(t.c[0],p->c[k]))) return false;
    }
    for(int k=0;k<=t.d;k++) if(num(t.c[k])>0) return false;
    return true;
}

/* If two modes satisfy A/B=(U/V)^2, then sqrt(A)=|U/V| sqrt(B).
   The sign of U/V is the sign of U*V on open cells. Dropping a
   condition only enlarges the set: an empty cell is still conclusive. */
static int signs(const Field *s,const QFrac *ratio,int i,E *condition)
{
    QPoly v;
    if(!qp_mul(&v,&ratio->p,&ratio->q)) return 3;
    /* Every original radicand is positive on the open cells.
       Removing these factors can reveal a single affine cut. */
    for(int j=0;j<s->n;j++) {
        const QPoly *p=&s->d[j].p;
        if(p->d) while(v.d>=p->d && qp_div(&v,&v,p)) {}
    }
    if(!v.d) return num(v.c[0])>0?1:2;
    if(v.d==1) {
        E c=divide(neg(v.c[0]),v.c[1]);
        if(exact(c)) *condition=node(num(v.c[1])>0?LT:GT,s->x,c);
    }
    const QPoly *p[ROOTS+1]={&v};
    int n=1;
    for(int k=0;k<s->n;k++) if(i!=(1<<k)) p[n++]=&s->d[k].p;
    int flags=0;
    for(int side=1;side<=2;side++) {
        if(side==2 && !qp_scale(&v,integer(-1))) return 3;
        int state=qp_common_interval(p,n);
        for(int j=1;state<0 && j<n;j++) {
            const QPoly *pair[]={&v,p[j]};
            if(excludes_ray(p[j],&v) || !qp_common_interval(pair,2)) state=0;
        }
        if(state!=0) flags|=side; /* Unknown remains possible. */
    }
    return flags;
}

/* For B exp(U) with U reduced to Q(x), a constant phase simply
   scales the rational primitive. A nonconstant phase requires a
   rational solution of Y'+U'Y=B. */
static E exponential(Field *s,const Element *a,E body,bool *proved)
{
    if(!qf_read(body,s->x,&s->work)) return 0;
    if(a->mask>1) {
        if(!s->diagnose || s->p!=2) return 0;
        unsigned mask=a->mask&~1u;
        if(mask&(mask-1)) return 0;
        int i=1;
        while(!(mask&(1u<<i))) i++;
        QPoly p;
        if(!radicand(&p,s,i)) return 0;
        E u=mul(qf_expr(&a->c[i],s->x),unary(SQRT,qp_expr(&p,s->x)));
        if(a->mask&1) u=add(u,qf_expr(a->c,s->x));
        return expcurve_int(mul(body,unary(EXP,u)),s->x,proved);
    }
    E x=s->x,y=0,u=a->mask?qf_expr(a->c,x):z();
    if(!depends(u,x)) y=isint(body,1)?x:risch_base(body,x);
    else {
        if(!qf_deriv(&s->work,a->c)) return 0;
        int status=rational_rde(qf_expr(&s->work,x),body,x,&y);
        if(status!=1) { *proved=status==2; return 0; }
    }
    return y?mul(y,unary(EXP,u)):0;
}

/* Projection onto a character is a constant linear combination of
   conjugates, and commutes with d/dx. If the original differential
   were elementary, so would every isolated component be. */
static E components(Field *s,const Element *a,bool *proved)
{
    int saved=mark();
    E finite=paired(s,a);
    if(finite) return finite;
    rewind_pool(saved);
    E sum=z();
    bool failed=false;
    for(int i=s->width-1;i>=0;i--) if(a->mask&(1u<<i)) {
        CasCheckpoint check_pos=cas_checkpoint();
        int pos=check_pos.pool,mem=check_pos.mem;
        bool obstruction=false;
        E y=component(s,&a->c[i],i,&obstruction);
        scratch_release(mem);
        if(obstruction && isolated(s,a,i)) { *proved=true; return 0; }
        if(!y) failed=true;
        if(failed) rewind_pool(pos);
        else sum=retain_expr(pos,append(y,sum));
    }
    return failed ? 0 : sum;
}

/* Try each possible sign separately. A branch where the coefficient
   cancels must not inherit an obstruction from the opposite branch. */
static E related(Field *s,Element *a,E body,bool *proved)
{
    if(s->p!=2) return 0;
    Element *b=alloc(s);
    if(!b) return 0;
    int base;
again:
    base=mark();
    for(int hi=s->width-1;hi>0;hi--) if(a->mask&(1u<<hi))
    for(int lo=0;lo<hi;lo++) if(!lo || (a->mask&(1u<<lo))) {
        rewind_pool(base);
        int i=hi,j=lo;
        QFrac q;
        if(!radicand(&q.p,s,i) || !radicand(&q.q,s,j) || (q.p.d+q.q.d)%2) continue;
        if(q.p.d<q.q.d) {
            QPoly p=q.p; q.p=q.q; q.q=p;
            i=lo; j=hi;
        }
        if(!qf_reduce(&q) || !square_root(&q.p) || !square_root(&q.q)) continue;
        E condition=0;
        int flags=signs(s,&q,i,&condition);
        if(!flags || !qf_op(&q,MUL,&q,&a->c[i])) continue;
        if(flags!=3) {
            if(!accumulate(a,j,&q,flags==1?1:-1)) return 0;
            a->mask&=~(1u<<i);
            int mark0=mark();
            E y=body?exponential(s,a,body,proved):components(s,a,proved);
            if(y || *proved) return y;
            rewind_pool(mark0);
            /* Each certain merge eliminates a non-rational mode. */
            goto again;
        }
        E pos=0;
        bool plus_proved=false;
        for(int side=1;side<=2;side++) {
            memcpy(b,a,bytes(s));
            b->mask&=~(1u<<i);
            if(!accumulate(b,j,&q,side==1?1:-1)) break;
            bool no=false;
            E y=body?exponential(s,b,body,&no):components(s,b,&no);
            if(!y && !no) break;
            if(side==1) { pos=y; plus_proved=no; continue; }
            if(no && plus_proved) { *proved=true; return 0; }
            if(s->diagnose && condition && ((no && pos) || (plus_proved && y))) {
                /* This is called only for the complete, still undecided
                   input. Do not propagate a conditional result through
                   a sum or another change of variable. */
                if(plus_proved) condition=node(op(condition)==LT?GT:LT,s->x,right(condition));
                return cas_non_elementary_if(condition);
            }
            if(!pos || !y || !condition) break;
            /* On a single affine sign cut, match finite endpoint
               values so the primitive is continuous at the join. */
            E cut=right(condition);
            double v=numeric(cut,0,0);
            if(!isfinite(numeric(pos,s->x,v)) || !isfinite(numeric(y,s->x,v))) break;
            E shift=sub(subst(pos,s->x,cut),subst(y,s->x,cut));
            return piece(condition,add(y,shift),pos);
        }
    }
    return 0;
}

static E integrate(E f,Field *s,bool *proved)
{
    E body=0;
    if(op(f)==DIV && op(left(f))==EXP) {
        body=node(DIV,one(),right(f));
        f=left(f);
    } else if(op(f)==MUL && (op(left(f))==EXP || op(right(f))==EXP)) {
        body=op(left(f))==EXP?right(f):left(f);
        f=op(left(f))==EXP?left(f):right(f);
    }
    if(op(f)==EXP) {
        if(!body) body=one();
        f=left(f);
    }
    E g=identify(f,s,0);
    if(!g || !s->n) return 0;
    bool single=s->n==1 && !s->merged;
    if(single && (body || s->d[0].p.d<3)) return 0;
    int saved=mark();
    if(!domain(s)) return 0;
    rewind_pool(saved);
    Element *a=alloc(s);
    if(!a || !expand(g,s,a)) return 0;
    if(single && !(a->mask&(a->mask-1))) return 0;
    saved=mark();
    E y=body?exponential(s,a,body,proved):components(s,a,proved);
    if(single) {
        /* Conjugation can introduce cancelling poles. A negative
           certificate still transfers by character projection, but
           avoid emitting separate primitives with artificial cuts. */
        if(y) for(int i=0;i<s->width;i++) if(a->mask&(1u<<i)) {
            QPoly *q=&a->c[i].q,d;
            int roots;
            if(q->d && (!qp_deriv(&d,q) || !qp_variation(q,&d,&roots) || roots))
                return 0;
        }
        return y;
    }
    if(y || *proved) return y;
    rewind_pool(saved);
    return related(s,a,body,proved);
}

static E composite(E f,E x,bool *proved,bool diagnose)
{
    *proved=false;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Field *s=scratch_try(sizeof *s);
    if(!s) return 0;
    s->x=x; s->width=1; s->diagnose=diagnose;
    E y=integrate(f,s,proved);
    scratch_release(mem);
    if(!y || inexact(y)) { rewind_pool(saved); return 0; }
    return y;
}
E radcomposite_int(E f,E x,bool *proved) { return composite(f,x,proved,false); }
E cas_radical_branches(E f,E x,bool *proved) { return composite(f,x,proved,true); }
