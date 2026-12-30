/* Descent through a product of real radicals. Put Y_i^n_i = P_i,
   t = product(Y_i^r_i)/V. Addition in a rational function of t can
   change the power vector only along (r_1,...,r_s,-1). Recover this
   direction from the input, then prove the scalar Jacobian identity
   separately. No independence hypothesis on the Y_i is needed. */
#include "qfield.h"

#define O integer(1)
enum { ROOTS=3, TRIALS=6 };
typedef struct {
    E x,t,v,p[ROOTS],trial[TRIALS];
    int n[ROOTS],r[ROOTS],size,count,room;
} Chart;
typedef struct { int d[ROOTS+1]; E h; } Term;

static bool scan(Chart *g,E f,int depth,bool lower) {
    tick();
    if(!depth || --g->room<0) return false;
    if(f==g->x || op(f)==NUM) return true;
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==SQRT || k==POW) {
        if(k==POW && (!cas_exact_den(b) || num(b)<-31 || num(b)>31)) return false;
        int n=k==SQRT?2:den(b);
        if(n>1) {
            if(lower || n>ROOT_DEG || !depends(a,g->x)) return false;
            int i=0;
            while(i<g->size && a!=g->p[i]) i++;
            if(i==ROOTS) return false;
            if(i==g->size) { g->p[i]=a;g->n[i]=1;g->size++; }
            int u=n,v=g->n[i];
            while(v) { int r=u%v;u=v;v=r; }
            g->n[i]*=n/u;
            if(g->n[i]>ROOT_DEG) return false;
            lower=true;
        }
        return scan(g,a,depth-1,lower);
    }
    if(k==LOG || k==ATAN || k==EXP || k==SIN || k==COS)
        return scan(g,a,depth-1,true);
    return k>=ADD && k<=NEG && scan(g,a,depth-1,lower) &&
           (!b || scan(g,b,depth-1,lower));
}

/* Use only explicit factors of the original denominator. Thus a
   chart cannot open a new cut by dividing through a zero of V. */
static void propose(Chart *g,E f) {
    if(g->count==TRIALS) return;
    if(op(f)==MUL) { propose(g,left(f)); propose(g,right(f)); return; }
    if(op(f)==POW && cas_exact_den(right(f))==1) f=left(f);
    if(!depends(f,g->x) || (op(f)!=LOG && op(f)!=EXP && op(f)!=ATAN &&
            polynomial_order(f,g->x)!=1)) return;
    for(int i=0;i<g->count;i++) if(g->trial[i]==f) return;
    g->trial[g->count++]=f;
}

/* A successful term equals h(t) V^d[0] product Y_i^d[i+1]. */
static bool read_term(Chart *g,E f,Term *a) {
    tick();
    *a=(Term){.h=O};
    int k=op(f);
    if(k==NUM) { a->h=f;return true; }
    if(f==g->v) { a->d[0]=1;return true; }
    E l=left(f),b=right(f);
    bool root=k==SQRT || (k==POW && den(b)>1);
    for(int i=0;i<g->size;i++) {
        if(f==g->p[i]) { a->d[i+1]=g->n[i];return true; }
        if(root && l==g->p[i]) {
            a->d[i+1]=k==SQRT?g->n[i]/2:g->n[i]/den(b)*num(b);
            return true;
        }
    }
    if(root || k<ADD || k>NEG || !read_term(g,l,a)) return false;
    if(k==NEG) { a->h=neg(a->h);return true; }
    if(k==POW) {
        for(int i=0;i<=g->size;i++) {
            int d=a->d[i]*num(b);
            if(d>255 || d< -255) return false;
            a->d[i]=d;
        }
        a->h=node(POW,a->h,b);
        return true;
    }
    Term v;
    if(!read_term(g,b,&v)) return false;
    if(k==MUL || k==DIV) {
        for(int i=0;i<=g->size;i++) a->d[i]+=k==MUL?v.d[i]:-v.d[i];
    } else {
        int m=g->v?a->d[0]-v.d[0]:v.d[1]-a->d[1];
        if(m>ROOT_DEG || m< -ROOT_DEG) return false;
        for(int i=0;i<g->size;i++) {
            int d=v.d[i+1]-a->d[i+1];
            if(!m) { if(d) return false; continue; }
            int r=d/m;
            if(r<=0 || r>ROOT_DEG || d!=r*m || (g->r[i] && g->r[i]!=r)) return false;
            g->r[i]=r;
        }
        if(m>0) v.h=mul(v.h,cas_pow_int(g->t,m));
        if(m<0) {
            a->h=mul(a->h,cas_pow_int(g->t,-m));
            memcpy(a->d,v.d,sizeof a->d);
        }
    }
    a->h=node(k,a->h,v.h);
    return true;
}

static void factors(Chart *g,Term *value,E *lower,E f,int sign) {
    int k=op(f);
    if(k==MUL || k==DIV) {
        factors(g,value,lower,left(f),sign);
        factors(g,value,lower,right(f),k==MUL?sign:-sign);
        return;
    }
    Term a;
    int saved=mark();
    if(!read_term(g,f,&a)) {
        rewind_pool(saved);
        *lower=node(sign>0?MUL:DIV,*lower,f);
        return;
    }
    for(int i=0;i<=g->size;i++) value->d[i]+=sign*a.d[i];
    if(a.h!=O) value->h=node(sign>0?MUL:DIV,value->h,a.h);
}

/* f = C H(t) t^k with C in the lower field. The logarithmic
   derivative J=t'/t must satisfy C=c J for a nonzero rational c. */
static E reduce(Chart *g,E f) {
    Term a={.h=O};
    E c=O;
    memset(g->r,0,sizeof g->r);
    factors(g,&a,&c,f,1);
    if(!depends(a.h,g->t)) return 0;
    int k=0;
    for(int j=0;j<=2*ROOT_DEG;j++) {
        k=(j&1)?(j+1)/2:-j/2;
        int i=0;
        while(i<g->size && g->r[i] && (a.d[i+1]-k*g->r[i])%g->n[i]==0) i++;
        if(i==g->size) break;
        if(j==2*ROOT_DEG) return 0;
    }
    E jac=integer(0),u=O;
    for(int i=0;i<g->size;i++) {
        E p=g->p[i],e=rat(g->r[i],g->n[i]);
        int d=(a.d[i+1]-k*g->r[i])/g->n[i];
        if(d>ROOT_DEG || d< -ROOT_DEG) return 0;
        if(d) c=node(MUL,c,node(POW,p,integer(d)));
        jac=cas_add_mul(jac,e,divide(diff(p,g->x),p));
        u=mul(u,power(p,e));
    }
    if(g->v) {
        int d=a.d[0]+k;
        if(d>ROOT_DEG || d< -ROOT_DEG) return 0;
        if(d) c=node(MUL,c,node(POW,g->v,integer(d)));
        jac=sub(jac,divide(diff(g->v,g->x),g->v));
        u=divide(u,g->v);
    }
    E scale=qf_proportion(c,jac,g->x);
    if(!scale || isint(scale,0)) return 0;
    QFrac h;
    if(!qf_read(node(MUL,a.h,node(POW,g->t,integer(k-1))),g->t,&h) ||
       !qf_reduce(&h) || qp_zero(&h.p) || h.q.d>10 || h.p.d>10) return 0;
    if(!qp_scale(&h.p,scale)) return 0;
    E y=risch_base(qf_expr(&h,g->t),g->t);
    return y?subst(y,g->t,u):0;
}

E risch_tr625(E f,E x) {
    if(op(f)!=DIV || op(x)!=VAR || scratch_available()<9000) return 0;
    Chart g={.x=x,.t=var('~'),.room=140};
    if(g.t==x || !scan(&g,f,15,false) || g.size<2) return 0;
    propose(&g,right(f));
    CasCheckpoint saved=cas_checkpoint();
    for(int i=0;i<=g.count;i++) {
        g.v=i<g.count?g.trial[i]:0;
        E y=reduce(&g,f);
        scratch_release(saved.mem);
        if(y) return retain_expr(saved.pool,y);
        rewind_pool(saved.pool);
    }
    return 0;
}

/* L=ln(x) or atan(x), P,Q in Q[x]. For sqrt(L+P)/(L+Q),
   the divisor L=-Q is normal. If P!=Q it is unramified in the
   quadratic extension and has residue sqrt(P-Q)/(L'+Q').
   Its square cannot be constant: the numerator after clearing
   denominators vanishes at a complex pole of L', the denominator
   does not. Simple logarithmic residues would have to be constant.

   If P=Q or the numerator is polynomial, write t=sqrt(L+P),
   Dt=h/(2t), h=L'+P'. In C(x,t) all finite t-divisors except zero
   are normal (an algebraic primitive of h is impossible at a simple
   pole). In Liouville's decomposition of A(x)/t, a rational pole
   would differentiate to a higher order than any logarithm.
   Nonzero normal factors must cancel in the logs, and the remaining
   logs are even in t. The odd part is therefore a polynomial in t.
   Its highest coefficient is constant. Degree >=3 would require
   a rational primitive of h one step below. Degree 1 gives
   A=constant*h, impossible for a nonzero polynomial. */
static E shifted(E f,E x,E *generator) {
    if(op(f)==LOG || op(f)==ATAN) {
        if(left(f)!=x) return 0;
        *generator=f;
        return integer(0);
    }
    if(op(f)!=ADD && op(f)!=SUB) return 0;
    E a=left(f),b=right(f);
    if(op(f)==ADD && (op(b)==LOG || op(b)==ATAN)) {
        E u=a;a=b;b=u;
    }
    if((op(a)!=LOG && op(a)!=ATAN) || left(a)!=x) return 0;
    *generator=a;
    return op(f)==ADD?b:neg(b);
}
static bool polynomial(E f,E x,QPoly *p) {
    QFrac r;
    int d=f?polynomial_order(f,x):-1;
    if(d<0 || d>ROOT_DEG || !qf_read(f,x,&r) || r.q.d ||
       !isint(r.q.c[0],1)) return false;
    *p=r.p;
    return true;
}
static bool primitive(E f,E x) {
    E a=left(f),b=right(f),l=0,m=0;
    bool upper=op(a)==SQRT;
    if(!upper && op(b)!=SQRT) return false;
    QPoly p,q;
    if(!polynomial(shifted(left(upper?a:b),x,&l),x,&p) ||
       !p.d || num(p.c[p.d])<=0) return false; /* real at +infinity */
    if(!upper) return polynomial(a,x,&q) && !qp_zero(&q);
    return polynomial(shifted(b,x,&m),x,&q) && l==m;
}

/* For sin/cos factors with nonzero rational slopes the largest
   positive frequency occurs once in their product. Its coefficient
   is nonzero for every finite real phase shift, even an approximate
   constant. The forced mode with square-free amplitude sqrt(P)
   requires R'+(lambda+P'/(2P)) R=1 in C(x), lambda!=0. There can
   be no finite poles of R since all residues are 0 or 1/2. Degree
   at infinity forces R constant, impossible for nonconstant P. */
static bool wave(E f,E x,E *root,int *n) {
    if(op(f)==MUL) return wave(left(f),x,root,n) && wave(right(f),x,root,n);
    if(op(f)==SQRT && !*root) { *root=left(f);return true; }
    if(op(f)!=SIN && op(f)!=COS) return false;
    E a=left(f);
    if(op(a)==ADD || op(a)==SUB) {
        E b=right(a);
        if(op(b)!=NUM && (op(b)!=REAL || !isfinite(scalar(b)))) return false;
        a=left(a);
    }
    if(op(a)==NEG) a=left(a);
    if(op(a)==MUL && cas_exact_num(left(a))) a=right(a);
    return a==x && ++*n<=4;
}
bool risch_obstruction625(E f,E x) {
    if(scratch_available()<5200 || op(x)!=VAR || !contains_kind(f,SQRT)) return false;
    if(op(f)==DIV) return primitive(f,x);
    E root=0;
    int n=0;
    if(op(f)!=MUL || !wave(f,x,&root,&n) || !root || !n) return false;
    QPoly p,d,g;
    return polynomial(root,x,&p) && p.d && num(p.c[p.d])>0 &&
           qp_deriv(&d,&p) && qp_gcd(&g,&p,&d) && !g.d;
}

