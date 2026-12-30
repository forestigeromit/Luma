/* Composite limits of real polylogarithmic tails, sum(q^k/k^p,k,m,inf).
   At zero expand directly. At either edge put x=sign*exp(-t), t -> 0+.
   Retain ratios of sparse series in t and L=-ln(t), so no division by
   a truncated or potentially zero series is needed during cancellation. */
#include "qfield.h"

extern E cas_even_bern629(int);
extern E cas_simple_terms710(E);
extern bool limit_compare613(int,int);

typedef struct { E degree,c; int logs; } Term;
typedef struct { int n; E cut; Term t[]; } Poly;
typedef struct { Poly *a,*b; } Ratio; /* a/b; a null denominator means one */
typedef struct {
    E x;
    int edge,sign,order,budget;
    bool used,failed,domain,retry;
} Local;

static E zero(void){return integer(0);}
static E one(void){return integer(1);}
static bool whole(E v){return cas_exact_den(v)==1;}
static int cmp(E a,E b)
{
    int64_t u=(int64_t)num(a)*den(b),v=(int64_t)num(b)*den(a);
    return (u>v)-(u<v);
}
static Poly *poly(Local *s)
{
    Poly *u=scratch_try(sizeof(Poly)+(s->order+2)*sizeof(Term));
    if(!u) s->failed=true;
    return u;
}
static Ratio bad(Local *s){s->failed=true;return (Ratio){0};}

/* A cutoff means that all coefficients at and above this degree are
   unknown, even after an exact cancellation of the visible terms. */
static void cut(Poly *a,E n)
{
    if(!n || (a->cut && cmp(n,a->cut)>=0)) return;
    a->cut=n;
    while(a->n && cmp(a->t[a->n-1].degree,n)>=0) a->n--;
}
static E order(const Poly *p){return p->n?p->t[0].degree:p->cut;}
static void put(Local *s,Poly *a,E n,int logs,E c)
{
    if(s->failed || isint(c,0)) return;
    if(op(n)!=NUM || op(c)==REAL || logs>256){s->failed=true;return;}
    if(a->cut && cmp(n,a->cut)>=0) return;
    int j=0;
    while(j<a->n){
        Term *q=a->t+j;
        int d=cmp(n,q->degree);
        if(d<0 || (!d && logs>q->logs)) break;
        if(!d && logs==q->logs){
            E h=add(q->c,c);
            if(op(h)==SUB || op(h)==ADD) h=cas_simple_terms710(h);
            if(op(h)==REAL){s->failed=true;return;}
            if(isint(h,0)) memmove(q,q+1,(--a->n-j)*sizeof(Term));
            else q->c=h;
            return;
        }
        j++;
    }
    if(a->n==s->order+2){
        if(j==a->n){cut(a,n);return;}
        cut(a,a->t[a->n-1].degree);
        if(cmp(n,a->cut)>=0) return;
    }
    memmove(a->t+j+1,a->t+j,(a->n-j)*sizeof(Term));
    a->t[j]=(Term){n,c,logs};a->n++;
}
static Poly *constant(Local *s,E v)
{
    Poly *a=poly(s);
    if(a) put(s,a,zero(),0,v);
    return a;
}
static Poly *product(Local *s,Poly *a,Poly *b)
{
    if(!a || !b || s->failed) return a?a:b;
    Poly *r=poly(s);
    if(!r || !order(a) || !order(b)) return r;
    if(a->cut){
        E n=add(a->cut,order(b));
        if(op(n)!=NUM){s->failed=true;return r;}
        cut(r,n);
    }
    if(b->cut){
        E n=add(b->cut,order(a));
        if(op(n)!=NUM){s->failed=true;return r;}
        cut(r,n);
    }
    for(int i=0;i<a->n;i++){
        Term u=a->t[i];
        for(int j=0;j<b->n;j++){
            tick();
            Term v=b->t[j];
            E n=add(u.degree,v.degree);
            if(op(n)!=NUM){s->failed=true;return r;}
            if(r->cut && cmp(n,r->cut)>=0) break;
            put(s,r,n,u.logs+v.logs,mul(u.c,v.c));
            if(s->failed) return r;
        }
    }
    return r;
}

static int sign(E a)
{
    int r=cas_strict_sign(a);
    if(r) return r;
    if(op(a)==POW && op(left(a))==NUM && num(left(a))>0 && op(right(a))==VAR) return 1;
    if(op(a)==DIV || op(a)==MUL) return sign(left(a))*sign(right(a));
    if(op(a)==NEG) return -sign(left(a));
    if(contains_kind(a,VAR)) return 0;
    double d=numeric(a,0,0);
    return isfinite(d) && fabs(d)>1e-10?(d>0?1:-1):0;
}

static Ratio combine(Local *s,Ratio a,Ratio b,int k)
{
    if(s->failed) return bad(s);
    if(k==DIV){
        if(!b.a->n && b.a->cut) s->retry=true;
        if(!b.a->n || !sign(b.a->t[0].c)) return bad(s);
        /* Scale coefficients directly by an exact monomial. This
           preserves matching symbolic factors e.g. 1/k^p in a prefix. */
        if(!b.b && b.a->n==1 && !b.a->cut && !b.a->t[0].logs){
            Term w=b.a->t[0];
            for(int i=0;i<a.a->n;i++){
                Term *t=a.a->t+i;
                t->degree=sub(t->degree,w.degree);
                if(op(t->degree)!=NUM) return bad(s);
                t->c=op(t->c)==NUM && num(t->c)<0?neg(divide(neg(t->c),w.c)):divide(t->c,w.c);
                if(op(t->c)==REAL) return bad(s);
            }
            if(a.a->cut){
                a.a->cut=sub(a.a->cut,w.degree);
                if(op(a.a->cut)!=NUM) return bad(s);
            }
            return a;
        }
        return (Ratio){product(s,a.a,b.b),product(s,a.b,b.a)};
    }
    if(k==MUL) return (Ratio){product(s,a.a,b.a),product(s,a.b,b.b)};
    Poly *u=product(s,a.a,b.b),*v=product(s,b.a,a.b);
    if(s->failed || u==v) return bad(s);
    cut(u,v->cut);
    for(int i=0;i<v->n;i++)
        put(s,u,v->t[i].degree,v->t[i].logs,k==SUB?neg(v->t[i].c):v->t[i].c);
    return (Ratio){u,product(s,a.b,b.b)};
}

/* q=c*x^d, d>0. The guard is checked from inside the disk, before
   the individual series are expanded. */
static bool ratio(E q,E x,E *scale,int *degree)
{
    E c=one();
    if(op(q)==NEG){q=left(q);c=integer(-1);}
    if(op(q)==MUL && op(left(q))==NUM){c=mul(c,left(q));q=right(q);}
    if(op(q)==DIV && op(right(q))==NUM){c=divide(c,right(q));q=left(q);}
    int d=1;
    if(op(q)==POW && whole(right(q))){d=num(right(q));q=left(q);}
    if(q!=x || d<1 || d>256 || op(c)!=NUM || isint(c,0)) return false;
    *scale=c;*degree=d;return true;
}
/* Along x = side*h, h -> 0+, recognize exp(-a*h^d). The sign of a
   decides whether this ray stays inside the convergence disk. */
static E decay(Local *s,E q,int *d)
{
    E c;
    if(s->edge || op(q)!=EXP || !ratio(left(q),s->x,&c,d)) return 0;
    return s->sign<0 && *d%2?c:neg(c);
}
static E choose(Local *s,E f)
{
    E cond=left(f),q=left(cond),v=right(cond);
    if(op(v)!=NUM || op(cond)<EQ || op(cond)>NE) return 0;
    bool absq=op(q)==ABS;
    if(absq) q=left(q);
    E c; int d;
    bool negative=op(q)==NEG;
    E rate=decay(s,negative?left(q):q,&d);
    if(rate){
        int sg=negative && !absq?-1:1;
        int test=cmp(integer(sg),v);
        bool yes=limit_compare613(op(cond),test?test:-sg*sign(rate));
        return yes?left(right(f)):right(right(f));
    }
    if(!ratio(q,s->x,&c,&d)) return 0;
    if((s->edge?s->edge:s->sign)<0 && d%2) c=neg(c);
    if(absq && num(c)<0) c=neg(c);
    int test=cmp(s->edge?c:zero(),v);
    if(!test) test=(num(c)>0?1:-1)*(s->edge?s->edge*s->sign:1);
    int k=op(cond);
    bool yes=k==NE || ((k==LT || k==LE) && test<0) || ((k==GT || k==GE) && test>0);
    return yes?left(right(f)):right(right(f));
}

/* At a positive integer n the singular gamma term and the zeta
   pole combine into (-d*t)^(n-1)*(H_(n-1)+L-ln(d))/(n-1)!.
   At the negative endpoint the corresponding factor is -eta(n-j).
   Nonpositive zeta values here are coefficients of the *interior*
   expansion; they are never assigned to the original series. */
static E zeta(E p)
{
    if(num(p)>0) return unary(ZETA_FN,p);
    if(!whole(p)) return 0;
    if(!num(p)) return rat(-1,2);
    if(!(num(p)%2)) return zero();
    if(num(p)<-25) return 0;
    int n=1-num(p);
    return divide(neg(cas_even_bern629(n)),integer(n));
}
/* Substitute t = d*h^stride into the interior expansion. A logarithm
   becomes stride*(-ln h)-ln d. Thus a pole of zeta does not turn
   into a spurious moment obtained by interchanging sum and limit. */
static void endpoint(Local *s,Poly *a,E p,int m,E d,int stride,bool alt)
{
    if(op(p)!=NUM || num(p)<=0 || scalar(p)>64){s->failed=true;return;}
    if(!alt && !whole(p)){
        E r=sub(p,one());
        E c=mul(unary(GAMMA_FN,neg(r)),power(d,r));
        put(s,a,mul(r,integer(stride)),0,c);
    }
    E scale=one(),harm=zero();
    for(int j=0;j<s->order;j++){
        tick();
        E n=integer(j*stride),r=sub(p,integer(j)),c;
        if(op(r)!=NUM){cut(a,n);return;}
        if(isint(r,1)){
            if(alt) c=neg(unary(LOG,integer(2)));
            else {
                put(s,a,n,1,mul(scale,integer(stride)));
                c=sub(harm,unary(LOG,d));
            }
        } else {
            c=zeta(r);
            if(!c){cut(a,n);return;}
            if(alt) c=mul(sub(power(integer(2),sub(one(),r)),one()),c);
        }
        for(int k=1;k<m;k++){
            E term=divide(integer(alt && k%2?-1:1),power(integer(k),r));
            c=sub(c,term);
        }
        E v=mul(scale,c);
        if(op(v)==REAL){cut(a,n);return;}
        put(s,a,n,0,v);
        harm=add(harm,rat(1,j+1));
        scale=mul(scale,divide(neg(d),integer(j+1)));
        if(op(scale)!=NUM || op(harm)!=NUM){cut(a,integer((j+1)*stride));return;}
    }
    cut(a,integer(s->order*stride));
}

/* Transfer the interior expansion to a composite positive coordinate
   t=-ln|q|. At most eight regular terms plus the exceptional (fractional
   or logarithmic) term occur. The cutoff is independent of the saved
   terms, so zero coefficients never imply exact termination. */
E cas_abel_terms733(E p,int m,bool alt,E v[][3])
{
    int mem=scratch_mark();
    Local s={.order=8};
    Poly *a=poly(&s);
    if(!a) return 0;
    endpoint(&s,a,p,m,one(),1,alt);
    E stop=s.failed || !whole(a->cut) || a->n>9?0:a->cut;
    if(stop) {
        for(int j=0;j<a->n;j++) {
            v[j][0]=a->t[j].degree;
            v[j][1]=a->t[j].c;
            v[j][2]=a->t[j].logs;
        }
        v[a->n][0]=0;
    }
    scratch_release(mem);
    return stop;
}
static Ratio series(Local *s,E q,E p,int m)
{
    E c;int d;
    bool negative=op(q)==NEG;
    E rate=decay(s,negative?left(q):q,&d);
    if((!rate && !ratio(q,s->x,&c,&d)) || m<1 || m>64 || depends(p,s->x) ||
       contains_kind(p,IMAG) || contains_kind(p,INF) ||
       (!contains_kind(p,VAR) && !isfinite(numeric(p,0,0)))) return bad(s);
    Poly *a=poly(s);
    if(!a) return bad(s);
    if(rate){
        if(num(rate)<0){s->domain=true;return bad(s);}
        endpoint(s,a,p,m,rate,d,negative);
    } else if(s->edge){
        if(!isint(c,1) && !isint(c,-1)) return bad(s);
        if(s->edge==s->sign){s->domain=true;return bad(s);}
        endpoint(s,a,p,m,integer(d),1,(num(c)<0)!=(s->edge<0 && d%2));
    } else {
        if(s->sign<0 && d%2) c=neg(c);
        for(int k=m;k<m+s->order;k++){
            tick();
            E coeff=divide(power(num(c)<0?neg(c):c,integer(k)),power(integer(k),p));
            if(num(c)<0 && k%2) coeff=neg(coeff);
            if(op(coeff)==REAL){cut(a,integer(d*k));return (Ratio){a,0};}
            put(s,a,integer(d*k),0,coeff);
        }
        cut(a,integer(d*(m+s->order)));
    }
    return (Ratio){a,0};
}
static Ratio held(Local *s,E f)
{
    E body=left(f),args=right(f),k=left(args),bounds=right(args);
    E m=left(bounds),u=left(body),v=right(body);
    if(op(right(bounds))!=INF || !whole(m) || op(body)!=DIV || op(u)!=POW ||
       right(u)!=k || op(v)!=POW || left(v)!=k || depends(right(v),k)) return bad(s);
    s->used=true;
    return series(s,left(u),right(v),num(m));
}

static Ratio integer_power(Local *s,Ratio a,int n)
{
    if(!n || n < -256 || n>256) return bad(s);
    if(n<0){
        if(!a.a->n || !sign(a.a->t[0].c)) return bad(s);
        Poly *t=a.a;a.a=a.b?a.b:constant(s,one());a.b=t;
        n=-n;
    }
    Ratio b={0};
    while(n && !s->failed){
        if(n%2) b=b.a?combine(s,b,a,MUL):a;
        if((n/=2)) a=combine(s,a,a,MUL);
    }
    return b;
}

/* For a fractional power only the positive initial monomial is
   expanded. Keep its first unknown term, so cancellation cannot
   promote the approximation to an exact identity. */
static Ratio fractional(Local *s,Ratio u,E p)
{
    if(!u.a->n || op(p)!=NUM) return bad(s);
    if(u.b){
        /* In a quotient of two eventually positive series the
           fractional power distributes without crossing a cut. */
        Ratio v=fractional(s,(Ratio){u.b,0},p);
        if(s->failed) return bad(s);
        u.b=v.a;
    }
    Poly *a=u.a;
    Term q=a->t[0];
    if(q.logs || sign(q.c)!=1) return bad(s);
    E n=mul(q.degree,p);
    if(op(n)!=NUM) return bad(s);
    E next=a->n>1?a->t[1].degree:a->cut;
    if(next && cmp(next,q.degree)<=0) return bad(s);
    a->n=0;a->cut=0;
    put(s,a,n,0,power(q.c,p));
    if(next) {
        E h=add(n,sub(next,q.degree));
        if(op(h)!=NUM) return bad(s);
        cut(a,h);
    }
    return u;
}

/* z=exp(-t) at the positive edge. Keep ln(a+b*z) through the
   requested order via W*(ln W)'=W'. Stop before any rounded term. */
static __attribute__((noinline)) Ratio regular_log(Local *s,E w)
{
    QFrac v;
    if(!qf_read(w,s->x,&v) || v.p.d!=1 || v.q.d) return bad(s);
    E b=v.p.c[1],c=add(v.p.c[0],b);
    if(op(c)!=NUM || num(c)<=0) return bad(s);
    Poly *p=constant(s,unary(LOG,c));
    E *a=scratch_try(2*s->order*sizeof(E));
    if(!a || !p) return bad(s);
    E *r=a+s->order;
    a[0]=b;
    for(int n=1;n<s->order;n++) {
        tick();
        a[n]=divide(neg(a[n-1]),integer(n));
        E u=mul(integer(n),a[n]);
        for(int j=1;j<n;j++) u=cas_sub_mul(u,a[n-j],r[j]);
        r[n]=divide(u,c);
        E h=divide(r[n],integer(n));
        if(op(h)!=NUM || op(r[n])!=NUM || op(a[n])!=NUM) {
            cut(p,integer(n));return (Ratio){p,0};
        }
        put(s,p,integer(n),0,h);
    }
    cut(p,integer(s->order));
    return (Ratio){p,0};
}
static Ratio read(Local *s,E f,int depth)
{
    tick();
    if(depth>32 || --s->budget<0 || scratch_available()<1280) return bad(s);
    while(op(f)==PIECE){
        f=choose(s,f);
        if(!f) return bad(s);
    }
    if(op(f)==DIVERGES){s->domain=true;return bad(s);}
    if(f==s->x){
        Poly *a=poly(s);
        if(!a) return bad(s);
        if(s->edge){
            E c=integer(s->edge);
            for(int j=0;j<s->order;j++){
                put(s,a,integer(j),0,c);
                c=divide(neg(c),integer(j+1));
                if(op(c)!=NUM){cut(a,integer(j+1));return (Ratio){a,0};}
            }
            cut(a,integer(s->order));
        } else put(s,a,one(),0,integer(s->sign));
        return (Ratio){a,0};
    }
    int k=op(f);
    if(k==FINITE_SUM) return held(s,f);
    if(!depends(f,s->x)){
        if(contains_kind(f,DIVERGES) || contains_kind(f,INF)) return bad(s);
        return (Ratio){constant(s,f),0};
    }
    E a=left(f),b=right(f);
    if(k==POW && !s->edge && a==s->x && whole(b)){
        Poly *v=poly(s);
        if(!v) return bad(s);
        put(s,v,b,0,integer(s->sign<0 && num(b)%2?-1:1));
        return (Ratio){v,0};
    }
    if(k==LOG && s->edge==1 && a==s->x){
        Poly *v=poly(s);
        if(v) put(s,v,one(),0,integer(-1));
        return (Ratio){v,0};
    }
    if(k==LOG && s->edge==1 && (op(a)!=SUB || !isint(left(a),1) ||
       op(right(a))==MUL || op(right(a))==DIV)) return regular_log(s,a);
    if(k==LOG && !s->edge){
        E c;int d;
        if(ratio(op(a)==ABS?left(a):a,s->x,&c,&d)){
            if(s->sign<0 && d%2) c=neg(c);
            if(op(a)==ABS && num(c)<0) c=neg(c);
            if(num(c)<0){s->domain=true;return bad(s);}
            Poly *v=constant(s,unary(LOG,c));
            if(v) put(s,v,zero(),1,integer(-d));
            return (Ratio){v,0};
        }
    }
    if(k==LOG && op(a)==SUB && isint(left(a),1)){
        Ratio u=series(s,right(a),one(),1);
        if(s->failed) return bad(s);
        for(int j=0;j<u.a->n;j++) u.a->t[j].c=neg(u.a->t[j].c);
        return u;
    }
    if((k<ADD || k>NEG) && k!=SQRT && k!=ABS) return bad(s);
    Ratio u=read(s,a,depth+1);
    if(s->failed) return bad(s);
    if(k==POW && whole(b)) return integer_power(s,u,num(b));
    if(k==POW || k==SQRT) return fractional(s,u,k==SQRT?rat(1,2):b);
    if(k==ABS || k==NEG){
        if(k==ABS){
            int m=u.a->n?sign(u.a->t[0].c):0;
            if(u.b) m*=u.b->n?sign(u.b->t[0].c):0;
            if(!m) return bad(s);
            if(m>0) return u;
        }
        for(int j=0;j<u.a->n;j++) u.a->t[j].c=neg(u.a->t[j].c);
        return u;
    }
    int mem=scratch_mark();
    Ratio v=read(s,b,depth+1);
    Ratio r=combine(s,u,v,k);
    /* Prefix cancellation usually updates the left polynomial in
       place. Its terms own all coefficient handles, so no scratch
       space allocated for a right summand remains live. */
    if(!s->failed && r.a==u.a && !r.b) scratch_release(mem);
    return r;
}
static E value(Local *s,Ratio r)
{
    if(s->failed || !s->used) return 0;
    Term den={zero(),one(),0};
    if(r.b){
        if(!r.b->n || !sign(r.b->t[0].c)) return 0;
        den=r.b->t[0];
    }
    if(!r.a->n) return !r.a->cut || cmp(r.a->cut,den.degree)>0 ?zero():0;
    Term num=r.a->t[0];
    int d=cmp(num.degree,den.degree);
    if(!d) d=den.logs-num.logs;
    if(d>0) return zero();
    if(!d) return divide(num.c,den.c);
    int sg=sign(num.c)*sign(den.c);
    if(!sg) return 0;
    E inf=node(INF,0,0);
    return sg<0?neg(inf):inf;
}
/* A variable order needs the full partition at p=1,2,... . Normalize
   one common exponential scale exactly via x=sign*h^(1/d), h -> 0+.
   Keep the original guards and binders; an outer guard may invalidate
   a ray independently of the sum. */
static int damping_degree(Local *s,E f)
{
    if(op(f)<ADD) return 0;
    tick();
    if(op(f)==FINITE_SUM){
        E q=left(left(left(f)));
        int d;
        return decay(s,op(q)==NEG?left(q):q,&d)?d:0;
    }
    int n=damping_degree(s,left(f));
    return n || !right(f)?n:damping_degree(s,right(f));
}
static E change(Local *s,E f,int d)
{
    tick();
    int k=op(f);
    E x=s->x,a=left(f),b=right(f);
    if(f==x || (k==POW && a==x && whole(b))){
        int n=f==x?1:num(b);
        E v=power(x,rat(n,d));
        return s->sign<0 && n%2?neg(v):v;
    }
    if(k<ADD || !depends(f,x)) return f;
    if(k==FINITE_SUM && left(b)==x) return f;
    int n;
    E r=decay(s,f,&n);
    if(r && n==d) return node(EXP,mul(neg(r),x),0);
    if(k==LOG && (a==x || (op(a)==NEG && left(a)==x) || (op(a)==ABS && left(a)==x)) &&
       (op(a)==ABS || (s->sign<0)==(op(a)==NEG)))
        return divide(node(LOG,x,0),integer(d));
    E l=change(s,a,d),h=b?change(s,b,d):0;
    return l==a && h==b?f:node(k,l,h);
}
static E ordered(E f,E x,int side)
{
    Local s={.x=x,.sign=side};
    int d=damping_degree(&s,f);
    if(!d || (d==1 && side>0)) return 0;
    int saved=mark();
    extern E cas_limit_order711(E,E,E,int);
    E y=cas_limit_order711(change(&s,f,d),x,zero(),1);
    return retain_expr(saved,y);
}
static E directed(E f,E x,int edge,int side)
{
    CasCheckpoint base=cas_checkpoint();
    for(int order=4;order<=64;order*=2){
        Local s={.x=x,.edge=edge,.sign=side,.order=order,.budget=160};
        Ratio r=read(&s,f,0);
        E y=value(&s,r);
        scratch_release(base.mem);
        if(y) return retain_expr(base.pool,y);
        rewind_pool(base.pool);
        if(s.domain) return fail("Limit domain");
        if(!s.used || (s.failed && !s.retry))
            return !edge && contains_kind(f,EXP)?ordered(f,x,side):0;
    }
    return 0;
}

/* A free decay coefficient can vanish. Then q=1 on the entire
   punctured ray and the original series must converge there. For
   positive decay use monotone convergence, including an infinite
   limit when p<=1. Do this only for the canonical guarded sum. */
static E parameter(E f,E x,int side)
{
    if(op(f)!=PIECE || op(left(f))!=LT) return 0;
    E q=left(left(f)),tail=left(right(f));
    if(op(q)!=EXP || op(tail)!=FINITE_SUM) return 0;
    E h=left(q);
    bool negated=op(h)==NEG;
    if(negated) h=left(h);
    if(op(h)!=MUL) return 0;
    E a=left(h),b=right(h);
    if(depends(a,x)){E t=a;a=b;b=t;}
    E c;int d;
    if(op(a)!=VAR || a==x || !ratio(b,x,&c,&d)) return 0;
    E args=right(tail),k=left(args),m=left(right(args)),body=left(tail);
    if(op(body)!=DIV || op(left(body))!=POW || left(left(body))!=q ||
       right(left(body))!=k || op(right(body))!=POW || left(right(body))!=k ||
       op(right(right(args)))!=INF) return 0;
    E p=right(right(body));
    if((op(p)!=NUM && op(p)!=VAR) || p==x || p==k || k==x || k==a ||
       !whole(m) || num(m)<1 || num(m)>64 || (op(p)==NUM && num(p)<=0)) return 0;
    extern E cas_p_tail73(E,E,E,E,E,E);
    if(cas_p_tail73(k,k,m,p,q,one())!=f) return 0;
    E closed=cas_guarded_subst(right(right(f)),q,one());
    E outside=node(DIVERGES,0,0);
    E edge=piece(node(EQ,a,zero()),closed,outside);
    if(!side && d%2) return edge;
    E inf=node(INF,0,0),inside=inf;
    if(op(p)==VAR){
        if(op(closed)!=PIECE || op(left(closed))!=GT) return 0;
        inside=piece(left(closed),left(right(closed)),inf);
    } else if(cmp(p,one())>0) inside=closed;
    bool positive=negated!=(num(c)<0);
    if(side<0 && d%2) positive=!positive;
    return piece(node(positive?GT:LT,a,zero()),inside,edge);
}
/* At either infinite end use t=exp(-|x|^d), retaining the entire
   expression, including the support of each sum. Reject any occurrence
   of x outside a matching exponential, including a varying order. */
static E remote(Local *s,E f,int d)
{
    tick();
    if(!depends(f,s->x)) return f;
    int k=op(f),n;
    if(k<ADD || (k==FINITE_SUM && left(right(f))==s->x)) return 0;
    E r=decay(s,f,&n);
    if(r) return n==d && whole(r) && num(r)>=-256 && num(r)<=256?
        power(s->x,r):0;
    E a=remote(s,left(f),d),b=right(f);
    if(!a) return 0;
    if(b){
        b=remote(s,b,d);
        if(!b) return 0;
    }
    return node(k,a,b);
}
/* Use one exact local coordinate for the series and its counterterms.
   Let h = |x-at|, or 1/|x| at an infinite end. For a rational disk
   parameter q = e*(1-a*h^d)/(1+b*h^d), e = +/-1, the inward ray
   has a+b>0. Choose z=e*q. Then h^d=(1-z)/(a+b*z) exactly. This
   preserves terms lost by substituting only 1-z ~ (a+b)*h^d. */
typedef struct { E x,q,z,v,logh,at,hpow; int side,d; } Chart;

static E anchor(E f,E x)
{
    tick();
    int k=op(f);
    if(k==FINITE_SUM){
        E y=left(f),i=left(right(f));
        if(i==x || op(y)!=DIV || op(left(y))!=POW || right(left(y))!=i) return 0;
        E q=left(left(y));
        if(!depends(q,x) || depends(q,i)) return 0;
        return op(q)==NEG?left(q):q;
    }
    if(k<ADD) return 0;
    E a=anchor(left(f),x);
    return a || !right(f)?a:anchor(right(f),x);
}
/* Sign of an exact +/- (x-at) or +/- x, not of an approximation. */
static int distance_sign(const Chart *c,E f)
{
    int k=op(f);
    if(k==NEG || k==ABS){
        int s=distance_sign(c,left(f));
        return k==NEG?-s:s!=0;
    }
    if(!c->at || isint(c->at,0)) return f==c->x?c->side:0;
    if(k!=SUB) return 0;
    if(left(f)==c->at && right(f)==c->x) return -c->side;
    return left(f)==c->x && right(f)==c->at?c->side:0;
}
static E ray_abs(const Chart *c,E f)
{
    if((!c->at || isint(c->at,0)) && contains_kind(f,ABS))
        return subst(f,unary(ABS,c->x),c->side<0?neg(c->x):c->x);
    return f;
}
static E pull(const Chart *c,E f)
{
    tick();
    if(f==c->q) return c->z;
    if(f==c->x) return c->v;
    if(!depends(f,c->x)) return f;
    int k=op(f);
    E a=left(f),b=right(f);
    if(!c->v && k==EXP){
        E n=qf_proportion(ray_abs(c,a),ray_abs(c,left(c->q)),c->x);
        return whole(n) && num(n)>=-256 && num(n)<=256?power(c->x,n):0;
    }
    if(c->v && k==POW && whole(b) && num(b)>=-256 && num(b)<=256){
        bool inv=op(a)==DIV && (isint(left(a),1) || isint(left(a),-1));
        int s=inv?num(left(a))*distance_sign(c,right(a)):distance_sign(c,a);
        if(s){
            E v=power(c->hpow,rat(inv?-num(b):num(b),c->d));
            return s<0 && num(b)%2?neg(v):v;
        }
    }
    if(c->v && k==LOG){
        if(distance_sign(c,a)>0) return c->logh;
        if(op(a)==POW && whole(right(a))){
            int s=distance_sign(c,left(a));
            if(s>0 || (s && !(num(right(a))%2))) return mul(right(a),c->logh);
        }
    }
    if(k<ADD || (k>ABS && k!=FINITE_SUM && k!=PIECE && k!=PAIR && k!=LIST) ||
       (k==FINITE_SUM && left(b)==c->x)) return 0;
    E l=pull(c,a),r=b?pull(c,b):0;
    if(!l || (b && !r)) return 0;
    if(k==NEG) return neg(l);
    if(k==MUL && cas_exact_num(l) && op(r)==NEG) return node(MUL,neg(l),left(r));
    return node(k,l,r);
}
static __attribute__((noinline)) E transferred(E f,E x,E at,int side)
{
    E q=anchor(f,x);
    if(!q || !side || (at && op(at)!=NUM)) return 0;
    int saved=mark();
    Chart c={.x=x,.q=q,.at=at,.side=side};
    E y=side<0?neg(x):x;
    E v=at?add(at,y):divide(one(),y);
    bool exponential=op(q)==EXP;
    E base=exponential?left(q):q;
    int mult=1;
    if(!exponential){
        bool inv=op(q)==DIV && isint(left(q),1);
        E p=inv?right(q):q;
        if(op(p)==POW && whole(right(p)) && num(right(p)) &&
           num(right(p))>=-256 && num(right(p))<=256){
            mult=num(right(p));
            if(inv) mult=-mult;
            base=left(p);
            if(mult<0){base=node(DIV,one(),base);mult=-mult;}
        }
    }
    base=ray_abs(&c,base);
    QFrac p;
    if(!qf_read(subst(base,x,v),x,&p)) return 0;
    if(isint(p.q.c[0],0)){
        /* A negative pole in the exponential puts q at zero. Only
           accept an exact common exponential coordinate in this case. */
        if(!exponential || !p.q.d || !num(p.p.c[0])) return 0;
        int j=1;
        while(j<p.q.d && isint(p.q.c[j],0)) j++;
        if((num(p.p.c[0])>0)==(num(p.q.c[j])>0)) return 0;
        c.z=x;
        E g=pull(&c,f);
        return g?directed(g,x,0,1):0;
    }
    int d=p.p.d>p.q.d?p.p.d:p.q.d;
    if(!d) return 0;
    for(int i=1;i<d;i++)
        if(!isint(qp_at(&p.p,i),0) || !isint(qp_at(&p.q,i),0)) return 0;
    E r=p.q.c[0],e=divide(p.p.c[0],r);
    E a=divide(qp_at(&p.p,d),r),b=divide(qp_at(&p.q,d),r);
    if(op(a)!=NUM || op(b)!=NUM) return 0;
    E h,logh;
    if(exponential){
        if(!isint(e,0) || !isint(b,0)) return 0;
        if(num(a)>=0) return 0;
        c.z=node(EXP,mul(a,power(x,integer(d))),0);
        h=x;logh=unary(LOG,x);
        c.hpow=x;c.d=1;
    } else {
        if(!isint(e,1) && !isint(e,-1)) return 0;
        a=isint(e,1)?neg(a):a;
        if(cmp(a,neg(b))<=0) return 0;
        c.z=power(x,integer(mult));
        if(num(e)<0 && mult%2) c.z=neg(c.z);
        E u=sub(one(),x),w=add(a,mul(b,x));
        c.hpow=divide(u,w);c.d=d;
        h=power(c.hpow,rat(1,d));
        logh=divide(sub(unary(LOG,u),unary(LOG,w)),integer(d));
    }
    c.logh=at?logh:neg(logh);
    if(!at) c.hpow=divide(one(),c.hpow);
    if(side<0) h=neg(h);
    c.v=at?add(at,h):divide(one(),h);
    E g=pull(&c,f),z=0;
    if(g){
        z=directed(g,x,!exponential,exponential?1:-1);
        if(!z) {
            extern E cas_limit_order711(E,E,E,int);
            z=cas_limit_order711(g,x,integer(!exponential),exponential?1:-1);
        }
    }
    return retain_expr(saved,z);
}
extern E cas_abel_jet733(E,E,E,int);
static E fallback(E f,E x,E at,int side)
{
    int saved=mark();
    E y=retain_expr(saved,transferred(f,x,at,side));
    return y?y:cas_abel_jet733(f,x,at,side);
}
static E approach(E f,E x,E at,int side)
{
    E y=whole(at) && num(at)>=-1 && num(at)<=1?directed(f,x,num(at),side):0;
    if(y) return y;
    return fallback(f,x,at,side);
}
/* A positive Bertrand tail becomes singular when its first
   non-unit exponent is 1+h, h -> 0+. Passing to the logarithm
   at that level turns the integral test into a Laplace integral
   exp(-h*t)*t^(-q)*log(t)^(-r). Finite prefixes and bounded
   shifts do not affect its divergent leading term. At q=1 the
   mass comes from t up to 1/h and a second logarithm is needed. */
extern bool cas_log_args77(E,E,E *,int *);
extern E advanced_limit(E,E,E,int);
static __attribute__((noinline)) E on_ray741(E f,const Chart *ray)
{
    return advanced_limit(f,ray->x,ray->at,ray->side);
}
/* A direct difference F(a)-F(b) only needs an equivalent of -F'.
   For a positive logarithmic tail the differentiated series has one
   extra log factor. With L=-log(h), -F' is asymptotic to
   Gamma(2-q) h^(q-2) L^(-r) when q<2. Integrating a derivative
   equivalent over [a,b] preserves relative accuracy even if the two
   leading terms agree to arbitrarily many orders. Match the entire
   kernel and the lower bound before applying this comparison. */
typedef struct { E base,first,lo,index,balance; int level; } Difference742;
static E principal742(E h,E q,E r)
{
    E l=neg(unary(LOG,h)),y;
    if(isint(q,1) || isint(q,2)){
        E v=sub(one(),r);
        y=isint(v,0)?unary(LOG,l):divide(power(l,v),v);
        if(isint(q,2)) y=neg(mul(h,y));
    } else {
        E v=sub(one(),q);
        y=divide(unary(GAMMA_FN,v),power(h,v));
        if(!isint(r,0)) y=divide(y,power(l,r));
    }
    return y;
}
static E delta742(Difference742 *d,E lo,E *powers,int *shift,int i,E h,E index,const Chart *ray)
{
    E q=i<2?powers[i+1]:zero(),r=i==0?powers[2]:zero();
    if(op(q)!=NUM || op(r)!=NUM || scalar(q)<-64) return 0;
    if(d->balance && ((cmp(q,one())<0 && !isint(r,0)) ||
       (isint(q,1) && cmp(r,zero())<0))) return 0;
    extern E cas_log_den741(E,const E *,const int *,int);
    powers[i]=one();
    E base=cas_log_den741(d->index?d->index:index,powers,shift,0);
    if(d->base && (base!=d->base || i!=d->level || (!d->balance && lo!=d->lo))) return 0;
    if(!d->base){
        d->base=base;d->lo=lo;d->level=i;d->index=index;
        if(!d->balance){d->first=h;return one();}
    }
    if(cmp(q,integer(2))>0 || (isint(q,2) && cmp(r,one())>0)){
        /* The differentiated tail itself converges. Keep its
           value as an ordinary, numerically usable sum. */
        if(d->balance || i>=2 || shift[i]!=shift[i+1] ||
           ((i==1 || !isint(r,0)) && (int64_t)num(lo)+shift[2]<3)) return 0;
        powers[i+1]=sub(q,one());
        E den=cas_log_den741(index,powers,shift,0);
        E args=node(PAIR,index,node(PAIR,lo,node(INF,0,0)));
        return mul(sub(h,d->first),node(FINITE_SUM,node(DIV,one(),den),args));
    }
    if(!d->balance){
        E a=d->first;
        /* When the arguments coalesce, use the derivative at one
           endpoint and the exact step instead of a small subtraction. */
        if(isint(on_ray741(divide(h,a),ray),1))
            return mul(sub(h,a),principal742(a,sub(q,one()),r));
        return sub(principal742(a,q,r),principal742(h,q,r));
    }
    E y=principal742(h,q,r);
    {
        /* Prefix differences tend to finite endpoint values. This
           replacement is restricted to the additive comparison. */
        int m=num(lo),n=num(d->lo),a=m<n?m:n,b=m<n?n:m;
        if(b-a>8) return 0;
        for(;a<b;a++)
            y=add(y,divide(integer(m<n?1:-1),subst(base,d->index,integer(a))));
        return y;
    }
}

static E density740(E f,E p,E h,const Chart *ray,Difference742 *d)
{
    E args=right(f),index=left(args),row=left(f);
    int shift[3];
    E powers[3];
    if(op(right(right(args)))!=INF || !whole(left(right(args))) ||
       !isint(left(row),1) || !cas_log_args77(row,index,powers,shift)) return 0;
    int i=0;
    while(i<3 && isint(powers[i],1)) i++;
    if(i==3 || powers[i]!=p) return 0;
    /* Verify the side before taking the logarithm of the gap. */
    E v=on_ray741(divide(one(),h),ray);
    if(op(v)!=INF){
        if(isint(v,0)) v=on_ray741(h,ray);
        if(op(v)==INF && !d){
            /* If the exponent grows faster than the resolved Dirichlet
               scale, or belongs to an iterated logarithm, compare every
               term with the first. The remaining ratios tend to zero
               under a summable majorant at a fixed larger-than-one
               order. Require a nonunit moving base for logarithms. */
            E m=left(right(args));
            if((!i && num(m)==1 && !shift[0]) ||
               (!isint(powers[2],0) && (int64_t)num(m)+shift[2]<3)) return 0;
            extern E cas_log_den741(E,const E *,const int *,int);
            extern E cas_log_weight743(E,const E *,const int *);
            E varying[3];
            for(int j=0;j<3;j++){
                varying[j]=zero();
                if(powers[j]==p){powers[j]=zero();varying[j]=one();}
                else if(op(powers[j])!=NUM) return 0;
            }
            E base=cas_log_den741(m,varying,shift,0);
            return divide(cas_log_weight743(m,powers,shift),power(base,p));
        }
        if((op(v)==NEG && op(left(v))==INF) || cas_strict_sign(v)<0)
            return fail("Limit domain");
        return 0;
    }
    if(d) return delta742(d,left(right(args)),powers,shift,i,h,index,ray);
    E log=neg(unary(LOG,h)),alpha=zero(),beta=zero();
    /* With L=-log(h), a varying secondary power contributes
       exp(-(q-q0)*L), which need not tend to one. The tertiary
       power has the slower scale log(L). */
    for(int j=i+1;j<3;j++){
        E w=powers[j];
        if(op(w)==NUM) continue;
        if(w==p) {powers[j]=one();continue;}
        if(!depends(w,ray->x) || contains_kind(w,FINITE_SUM)) return 0;
        /* An oscillating exponent alone does not prove that
           the full weighted expression has no limit. */
        extern bool cas_collect_wave73(E,E,E *);
        E wave[4];
        if(cas_collect_wave73(w,ray->x,wave) && wave[3] &&
           (contains_kind(ray->at,INF) || polynomial_order(wave[3],ray->x)<0)) return 0;
        w=ray_abs(ray,w);
        E y=on_ray741(w,ray);
        if(op(y)!=NUM) return 0;
        powers[j]=y;
        if(cmp(powers[i+1],one())>0) continue;
        E t=j==i+1?log:unary(LOG,log);
        E d=on_ray741(mul(sub(w,y),t),ray);
        if(op(d)!=NUM) return 0;
        if(j==i+1) alpha=d; else beta=d;
    }
    E q=i<2?powers[i+1]:zero(),r=i==0?powers[2]:zero();
    if(scalar(q)<-64) return 0;
    if(cmp(q,one())>0 || (isint(q,1) && cmp(r,one())>0)){
        /* With bounded scaled changes, the boundary integral
           controls the tail uniformly. A relative equivalent
           still requires a strictly positive first term and tail. */
        if(!isint(powers[2],0) && (int64_t)num(left(right(args)))+shift[2]<3) return 0;
        extern E cas_log_den741(E,const E *,const int *,int);
        powers[i]=one();
        E den=cas_log_den741(index,powers,shift,0);
        return node(FINITE_SUM,node(DIV,one(),den),args);
    }
    E y=0;
    if(isint(q,1)){
        /* At a double collision only the innermost scaled change
           affects the leading term. */
        if(isint(r,1)){log=unary(LOG,log);alpha=beta;beta=zero();}
        if(!isint(alpha,0)){
            if(!isint(r,0) && !isint(r,1)) return 0;
            y=mul(log,divide(sub(one(),unary(EXP,neg(alpha))),alpha));
        }
    } else beta=add(alpha,beta);
    if(!y) y=principal742(h,q,r);
    return mul(y,unary(EXP,neg(beta)));
}

/* For convergent alternating tails apply Euler's identity twice.
   The remainder uses second differences of the weights. They are
   uniformly O(k^(-3/2)) for bounded logarithmic powers and a
   nonnegative power of k. Hence powers may be replaced by their
   limits, including subleading orders tending to zero from below.
   If all powers vanish, only half of the first sign remains.
   A null p requests the uniform bound alone after branch selection. */
static E alternating744(E tail,E p,const Chart *ray)
{
    if(op(tail)!=FINITE_SUM) return 0;
    E row=left(tail),args=right(tail),m=left(right(args)),x=left(args);
    E powers[3];int shift[3];
    if(op(right(right(args)))!=INF || !whole(m) || op(left(row))!=POW ||
       !cas_log_args77(row,x,powers,shift) ||
       (!isint(powers[2],0) && (int64_t)num(m)+shift[2]<3)) return 0;
    bool moved=false;
    for(int j=0;j<3;j++){
        bool leading=powers[j]==p;
        E q=ray_abs(ray,powers[j]);
        powers[j]=q;
        if(op(q)!=NUM){
            extern E cas_log_order744(E,E,E,int);
            powers[j]=cas_log_order744(q,ray->x,ray->at,ray->side);
            if((!p || moved) && j && powers[j] && num(powers[j])<0){
                E u=cas_log_order744(neg(q),ray->x,ray->at,ray->side);
                powers[j]=u?neg(u):0;
            }
        }
        if(!powers[j] || (num(powers[j])<0 && (!j || (p && !moved)))) return 0;
        if(leading) moved=isint(powers[j],0);
    }
    if(!p) return one();
    if(!moved) return 0;
    if(isint(powers[0],0) && num(powers[1])<=0){
        if(isint(powers[1],-1) && isint(powers[2],0)){
            /* Wallis product for the limiting alternating log tail:
               (-1)^m log(R(n))/2, R(2)=pi/2 and R(n+1)=n^2/R(n). */
            int64_t n=(int64_t)num(m)+shift[1];
            /* Beyond 16 the reduced quotient can exceed exact integers. */
            if(n<2 || n>16) return 0;
            E t=rat(1,2);
            for(int j=2;j<n;j++) t=divide(integer(j*j),t);
            t=n%2?divide(t,cas_pi()):mul(t,cas_pi());
            return mul(rat(num(m)%2?-1:1,2),unary(LOG,t));
        }
        if(num(powers[1])<0 || num(powers[2])<0) return 0;
    }
    extern E cas_log_den741(E,const E *,const int *,int);
    E den=cas_log_den741(x,powers,shift,0);
    if(isint(den,1)) return rat(num(m)%2?-1:1,2);
    return node(FINITE_SUM,node(DIV,left(row),den),args);
}

static E density_piece742(E f,const Chart *ray,Difference742 *d)
{
    E guard=0;
    if(op(left(f))==EQ && isint(right(left(f)),0) && isint(left(right(f)),0)){
        guard=left(left(f));
        f=right(right(f));
        if(op(f)!=PIECE) return 0;
    }
    E test=left(f),p=left(test),arms=right(f),tail=left(arms);
    E no=right(arms);
    if(op(test)!=GT || !depends(p,ray->x) ||
       contains_kind(p,FINITE_SUM)) return 0;
    E weight=one();
    if(op(tail)==NEG){weight=integer(-1);tail=left(tail);}
    if(op(tail)==MUL){weight=mul(weight,left(tail));tail=right(tail);}
    if(op(tail)!=FINITE_SUM || contains_kind(weight,FINITE_SUM)) return 0;
    if(isint(right(test),0)){
        if(d || guard) return 0;
        E z=alternating744(tail,p,ray);
        return z?mul(weight,z):0;
    }
    if(!isint(right(test),1)) return 0;
    if(op(no)!=DIVERGES && !(op(no)==PIECE && op(left(no))==EQ &&
       left(left(no))==p && isint(right(left(no)),1) && op(right(right(no)))==DIVERGES)) return 0;
    E h=sub(p,one());
    if(guard && (weight!=guard || !(weight==h || (op(weight)==POW && left(weight)==h &&
       op(right(weight))==NUM)))) return 0;
    if(d && !isint(weight,1)) return 0;
    E g=density740(tail,p,h,ray,d);
    return g?mul(weight,g):0;
}

static __attribute__((noinline)) E arm747(E f,const Chart *ray)
{
    extern E cas_sum_arm745(E,E,E,int,bool);
    return cas_sum_arm745(f,ray->x,ray->at,ray->side,contains_kind(ray->at,INF));
}

/* Differentiate an alternating logarithmic tail in its moving
   exponent. At order zero the derivative is continuous by Euler's
   twice-differenced formula; the resulting tail decreases strictly
   to zero or has the nonzero half-sign value. The mean value theorem
   therefore resolves even exponentially small steps. */
static __attribute__((noinline)) E slope747(E f,const Chart *ray)
{
    E args=0,row=0,m=0,p[2][3];
    int s[2][3];
    for(int n=0;n<2;n++){
        E u=n?right(f):left(f);
        if(op(u)==PIECE) u=arm747(u,ray);
        if(!u || op(u)!=FINITE_SUM) return 0;
        args=right(u);row=left(u);
        E lo=left(right(args));
        if(op(left(row))!=POW || op(right(right(args)))!=INF ||
           (n?lo!=m:!whole(lo)) || left(args)==ray->x ||
           !cas_log_args77(row,left(args),p[n],s[n])) return 0;
        m=lo;
    }
    int j=p[0][0]==p[1][0];
    E a=p[0][j],b=p[1][j],q=p[0][j+1];
    if(a==b || op(q)!=NUM || num(q)<den(q) || s[0][j]!=s[0][j+1]) return 0;
    for(int i=0;i<3;i++){
        if(s[0][i]!=s[1][i]) return 0;
        if(i!=j && (op(p[0][i])!=NUM || p[0][i]!=p[1][i] || num(p[0][i])<0)) return 0;
    }
    if(!isint(p[0][2],0) && num(m)<3-s[0][2]) return 0;
    for(int n=0;n<2;n++){
        E h=ray_abs(ray,p[n][j]);
        if(op(h)!=NUM){
            extern E cas_log_order744(E,E,E,int);
            h=cas_log_order744(h,ray->x,ray->at,ray->side);
        }
        if(!h || num(h)<0) return 0;
        p[n][j]=h;
    }
    if(p[0][j]!=p[1][j]) return 0;
    p[0][j+1]=sub(q,one());
    extern E cas_log_den741(E,const E *,const int *,int);
    E den=cas_log_den741(left(args),p[0],s[0],0);
    E y=isint(den,1)?rat(num(m)%2?-1:1,2):
        node(FINITE_SUM,node(DIV,left(row),den),args);
    return mul(sub(b,a),y);
}

/* Only compose relative equivalents through products, quotients
   and fixed powers. Subtraction could erase the leading term. */
static E density_product740(E f,const Chart *ray)
{
    tick();
    if(!contains_kind(f,FINITE_SUM)) return f;
    int k=op(f);
    if(k==LOG && op(left(f))==PIECE && op(left(right(left(f))))==FINITE_SUM){
        /* A diverging positive tail has a diverging logarithm.
           A quotient tending to one would not have this property. */
        E a=density_product740(left(f),ray);
        return a && !contains_kind(a,FINITE_SUM)?unary(LOG,a):0;
    }
    if(k==PIECE){
        E z=density_piece742(f,ray,0);
        if(z) return z;
        E a=arm747(f,ray);
        return a?density_product740(a,ray):0;
    }
    if(k==SUB && op(left(f))==PIECE && op(right(f))==PIECE){
        Difference742 d={0};
        if(density_piece742(left(f),ray,&d)) return density_piece742(right(f),ray,&d);
    }
    if(k==SUB) return slope747(f,ray);
    if(k!=MUL && k!=DIV && k!=NEG && k!=SQRT && k!=ABS && !(k==POW && op(right(f))==NUM)) return 0;
    E a=density_product740(left(f),ray);
    if(!a) return 0;
    if(k==NEG || k==SQRT || k==ABS) return unary(k,a);
    E b=density_product740(right(f),ray);
    return b?binary(k,a,b):0;
}

/* At fixed secondary powers the sum minus the integrated
   principal part has a finite constant term when q<1,r=0
   or q=1,r>=0. For q>1 the principal part vanishes. Cancel
   that unknown constant only in balanced linear combinations. */
static E balanced742(E f,const Chart *ray,Difference742 *d,E weight)
{
    tick();
    if(!contains_kind(f,FINITE_SUM)) return f;
    int k=op(f);
    if(k==PIECE){
        d->balance=add(d->balance,weight);
        return density_piece742(f,ray,d);
    }
    E a=left(f),b=right(f);
    if(k==MUL && op(a)==NUM){
        E g=balanced742(b,ray,d,mul(weight,a));
        return g?mul(a,g):0;
    }
    if(k!=ADD && k!=SUB && k!=NEG) return 0;
    E u=balanced742(a,ray,d,k==NEG?neg(weight):weight);
    if(!u || k==NEG) return u?neg(u):0;
    E v=balanced742(b,ray,d,k==SUB?neg(weight):weight);
    return v?binary(k,u,v):0;
}

/* A uniformly bounded tail may be multiplied by a vanishing factor
   even if its limiting series diverges. Check all weights together
   and only at the root, outside all quotients and cancellations. */
static int band746(E f,const Chart *ray)
{
    extern int limit_band746(E,E,E,int);
    return limit_band746(f,ray->x,ray->at,ray->side);
}
static E vanishing746(E f,const Chart *ray)
{
    E a=one();
    for(;;){
        int k=op(f);
        if(k==PIECE){
            f=arm747(f,ray);
            if(!f) return 0;
        } else if(k==NEG){a=neg(a);f=left(f);}
        else if(k==MUL){
            E u=left(f),v=right(f);
            if(contains_kind(u,FINITE_SUM)){
                if(contains_kind(v,FINITE_SUM)) return 0;
                E t=u;u=v;v=t;
            }
            a=mul(a,u);f=v;
        } else break;
    }
    if(op(f)==ADD || op(f)==SUB){
        /* Bounded relative equivalents have o(1) additive errors.
           Keep both phases in the same expression until the last limit. */
        E u=density_product740(left(f),ray),v=density_product740(right(f),ray);
        if(u && v && band746(a,ray) && band746(u,ray) && band746(v,ray))
            return mul(a,binary(op(f),u,v));
        return 0;
    }
    if(!depends(a,ray->x) || !alternating744(f,0,ray)) return 0;
    int d=band746(a,ray);
    if(d) return d==2?zero():0;
    extern E cas_log_order744(E,E,E,int);
    return isint(cas_log_order744(power(a,integer(2)),ray->x,ray->at,ray->side),0)?zero():0;
}

static E active748(E f,const Chart *ray)
{
    while(f && op(f)==PIECE) f=arm747(f,ray);
    return f;
}
/* If two convergent tails are identical beyond a finite prefix,
   cancel them *before* taking any equivalents. This preserves high
   orders of the prefix after subtraction of its own Taylor terms. */
static E prefix748(E f,const Chart *ray)
{
    tick();
    f=active748(f,ray);
    if(!f || !contains_kind(f,FINITE_SUM)) return f;
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==SUB){
        a=active748(a,ray); b=active748(b,ray);
        if(!a || !b) return 0;
        CasView A=cas_view(a),B=cas_view(b);
        if(A.kind==NEG && B.kind==NEG) return prefix748(node(SUB,B.x,A.x),ray);
        if(A.kind==MUL && B.kind==MUL && A.x==B.x && !contains_kind(A.x,FINITE_SUM)){
            E t=prefix748(node(SUB,A.y,B.y),ray);
            return t?mul(A.x,t):0;
        }
        if(A.kind==FINITE_SUM && B.kind==FINITE_SUM){
            E v=A.x,w=B.x,i=left(A.y),j=left(B.y);
            E p=right(A.y),q=right(B.y);
            if(i==ray->x || j==ray->x || op(right(p))!=INF || op(right(q))!=INF ||
               !whole(left(p)) || !whole(left(q))) return 0;
            if(i!=j){
                if(depends(w,i)) return 0;
                w=subst(w,j,i);
            }
            if(!same(v,w)) return 0;
            int m=num(left(p)),n=num(left(q)),l=m<n?m:n,h=m<n?n:m;
            if((unsigned)h-(unsigned)l>8) return 0;
            E t=zero();
            for(;l<h;l++) t=add(t,subst(v,i,integer(l)));
            return m<n?t:neg(t);
        }
    }
    if(k<ADD || k>ABS) return 0;
    E u=prefix748(a,ray),v=u && b?prefix748(b,ray):0;
    if(!u || (b && !v)) return 0;
    return b?binary(k,u,v):unary(k,u);
}

static E density_ray741(E f,const Chart *ray)
{
    int saved=mark();
    E g=density_product740(f,ray);
    if(!g && (op(f)==SUB || op(f)==ADD)){
        rewind_pool(saved);
        Difference742 d={.balance=zero()};
        g=balanced742(f,ray,&d,one());
        if(!isint(d.balance,0)) g=0;
    }
    if(!g){
        rewind_pool(saved);
        g=vanishing746(f,ray);
    }
    if(!g){
        rewind_pool(saved);
        g=prefix748(f,ray);
    }
    return retain_expr(saved,g?on_ray741(g,ray):0);
}

E cas_limit_sum710(E f,E x,E at,int side)
{
    if(!contains_kind(f,FINITE_SUM) || contains_kind(f,IMAG)) return 0;
    int saved=mark();
    if(contains_kind(f,LOG)){
        /* Compare limits of the complete expression, not of
           moving exponents whose left and right values may differ. */
        Chart ray={.x=x,.at=at,.side=side?side:-1};
        E z=density_ray741(f,&ray);
        if(z && !side && !contains_kind(at,INF)){
            extern E cas_limit_join710(E,E);
            ray.side=1;
            E t=density_ray741(f,&ray);
            z=t?cas_limit_join710(z,t):0;
        }
        if(z) return retain_expr(saved,z);
        rewind_pool(saved);
    }
    if(op(at)==INF || (op(at)==NEG && op(left(at))==INF)){
        if(!contains_kind(f,EXP)) return fallback(f,x,0,op(at)==INF?1:-1);
        Local s={.x=x,.sign=op(at)==INF?1:-1};
        int d=damping_degree(&s,f);
        E g=d?remote(&s,f,d):0;
        E y=g?directed(g,x,0,1):0;
        if(!y) {rewind_pool(saved);y=fallback(f,x,0,s.sign);}
        return retain_expr(saved,y);
    }
    if(op(at)!=NUM) return 0;
    if(isint(at,0) && op(f)==PIECE){
        E q=parameter(f,x,side);
        if(q) return retain_expr(saved,q);
        rewind_pool(saved);
    }
    E y=approach(f,x,at,side?side:-1);
    if(y && !side){
        E r=approach(f,x,at,1);
        if(!r) y=0;
        else if(r!=y){
            if(contains_kind(y,INF) || contains_kind(r,INF)) return fail("Unequal limits");
            E d=cas_simple_terms710(sub(y,r));
            if(cas_strict_sign(d)) return fail("Unequal limits");
            if(!isint(d,0)) y=0;
        }
    }
    if(y) return retain_expr(saved,y);
    rewind_pool(saved);return 0;
}
