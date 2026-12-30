/* Rational differentials in two real square roots. Taking u=sqrt(a*x+b)
   first also allows nested roots when the other square is quadratic in u.
   All field operations use exact rational coefficients. */
#include "qfield.h"

typedef struct {
    E base[2],rad[2],tag[2];
    int count;
} Roots;

static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static E two(void) { return integer(2); }
static E sq(E a) { return power(a,two()); }
static E root(E a) { return unary(SQRT,a); }
static bool exact(E a) { return op(a)==NUM; }
static bool zero(E a) { return isint(a,0); }

/* Replace each root by its own indeterminate, inner roots first. Use raw
   arithmetic nodes until denominator identities have been checked. */
static E identify(E f,E x,Roots *r,int depth)
{
    tick();
    if(f==x || exact(f)) return f;
    if(depth>14) return 0;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==SQRT || k==ABS || (k==POW && exact(b) && den(b)==2)) {
        if(k==ABS) a=sq(a);
        int e=k==POW ? num(b) : 1;
        if(e< -15 || e>15) return 0;
        for(int i=0;i<r->count;i++)
            if(r->base[i]==a) return cas_pow_int(r->tag[i],e);
        E D=identify(a,x,r,depth+1);
        if(!D || r->count==2) return 0;
        int i=r->count++;
        r->base[i]=a; r->rad[i]=D; r->tag[i]=var('4'+i);
        return cas_pow_int(r->tag[i],e);
    }
    if(k<ADD || k>NEG) return 0;
    if(k==POW && (!exact(b) || den(b)!=1 || num(b)<-12 || num(b)>12)) return 0;
    E l=identify(a,x,r,depth+1);
    if(!l) return 0;
    E h=b ? identify(b,x,r,depth+1) : 0;
    if(b && !h) return 0;
    return l==a && h==b ? f : node(k,l,h);
}

static E replace(E f,E u,E U,E v,E V)
{
    tick();
    if(f==u) return U;
    if(f==v) return V;
    if(op(f)<ADD) return f;
    E a=replace(left(f),u,U,v,V),b=right(f);
    if(b) b=replace(b,u,U,v,V);
    return a==left(f) && b==right(f) ? f : node(op(f),a,b);
}

/* Integrate a rational differential after cancellation, and replace the
   dummy variable only after the rational primitive has been obtained. */
static E rational(E f,E t,E back)
{
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    QFrac p;
    E ans=0;
    if(qf_read(f,t,&p)) {
        E g=qf_expr(&p,t);
        if(p.p.d<=8 && p.q.d<=8) ans=risch_base(g,t);
        if(!ans) ans=tower_search(g,t);
    } else if(qf_sparse(f,t,&p) && p.q.d<=12 && p.p.d<=12) {
        /* Intermediate GCD coefficients can overflow even for small
           inputs. Hermite reduction can use the uncancelled fraction. */
        ans=tower_search(f,t);
    }
    scratch_release(mem);
    if(!ans) { rewind_pool(saved); return 0; }
    return subst(ans,t,back);
}

static E square_root(E a)
{
    if(!exact(a) || num(a)<0) return 0;
    int p=(int)sqrt(num(a)),q=(int)sqrt(den(a));
    return p*p==num(a) && q*q==den(a) ? rat(p,q) : 0;
}

/* Arithmetic with h+j*y in Q(t)[y]/(y^2-D). The same code will split
   the even and odd parts by using y^2=t. */
typedef struct { QFrac h,j; } Pair;
typedef struct { E t,y; QFrac D,w[4]; } Extension;

static void scalar_pair(Pair *p,E h,E j)
{
    qp_set(&p->h.p,h); qp_set(&p->j.p,j);
    qp_set(&p->h.q,one()); qp_set(&p->j.q,one());
}

static bool combine(Pair *a,int k,const Pair *b,Extension *e)
{
    if(k==ADD || k==SUB)
        return qf_op(&a->h,k,&a->h,&b->h) && qf_op(&a->j,k,&a->j,&b->j);
    if(qp_zero(&b->j.p))
        return qf_op(&a->h,k,&a->h,&b->h) && qf_op(&a->j,k,&a->j,&b->h);
    /* For division multiply by the conjugate and divide by the norm. */
    QFrac *h=e->w,*j=h+1,*w=j+1,*norm=w+1;
    int sign=k==DIV ? SUB : ADD;
    if(!qf_op(h,MUL,&a->h,&b->h) || !qf_op(w,MUL,&a->j,&b->j) ||
       !qf_op(w,MUL,w,&e->D) || !qf_op(h,sign,h,w) ||
       !qf_op(j,MUL,&a->j,&b->h) || !qf_op(w,MUL,&a->h,&b->j) ||
       !qf_op(j,sign,j,w)) return false;
    if(k==DIV) {
        if(!qf_op(norm,MUL,&b->h,&b->h) || !qf_op(w,MUL,&b->j,&b->j) ||
           !qf_op(w,MUL,w,&e->D) || !qf_op(norm,SUB,norm,w) ||
           !qf_op(h,DIV,h,norm) || !qf_op(j,DIV,j,norm)) return false;
    }
    a->h=*h; a->j=*j;
    return true;
}

static bool expand(E f,Extension *e,Pair *p,int depth)
{
    if(depth>20) return false;
    tick();
    if(f==e->y) { scalar_pair(p,z(),one()); return true; }
    if(!depends(f,e->y)) {
        scalar_pair(p,z(),z());
        return qf_read(f,e->t,&p->h);
    }
    int k=op(f);
    E b=right(f);
    if(k<ADD || k>NEG || !expand(left(f),e,p,depth+1)) return false;
    if(k==NEG) return qp_scale(&p->h.p,integer(-1)) && qp_scale(&p->j.p,integer(-1));
    int mem=scratch_mark();
    Pair *q=scratch_try(sizeof *q);
    if(!q) return false;
    bool ok;
    if(k==POW) {
        int n=num(b);
        if(!exact(b) || den(b)!=1 || n< -ROOT_DEG || n>ROOT_DEG) return false;
        *q=*p;
        scalar_pair(p,one(),z());
        ok=true;
        int mode=n<0 ? DIV : MUL;
        for(int i=n<0?-n:n;i>0 && ok;i--) ok=combine(p,mode,q,e);
    } else ok=expand(b,e,q,depth+1) && combine(p,k,q,e);
    scratch_release(mem);
    return ok;
}

static bool split(E f,E t,E y,E D,Pair *p)
{
    int mem=scratch_mark();
    Extension *e=scratch_try(sizeof *e);
    if(!e) return false;
    e->t=t; e->y=y;
    bool ok=qf_read(D,t,&e->D) && expand(f,e,p,0);
    scratch_release(mem);
    return ok;
}

/* Reuse the same checked field arithmetic in the nested Risch equation. */
bool qf_pair67(E f,E x,E y,E D,QFrac *h,QFrac *j)
{
    int mem=scratch_mark();
    Pair *p=scratch_try(sizeof *p);
    bool ok=p && split(f,x,y,D,p);
    if(ok) { *h=p->h; *j=p->j; }
    scratch_release(mem);
    return ok;
}

typedef struct {
    E g,u,v,U,V;       /* differential g(u,v) du and original roots U,V */
    E A,h,C;           /* v^2=A*(u+h)^2+C */
} Curve;

/* If both roots generate the same quadratic field, identify their
   positive ratio first. A nonsquare ratio extends only the constants. */
static E proportional(const Curve *q,E L,E ratio)
{
    E c=square_root(ratio);
    if(c) return rational(replace(q->g,q->v,mul(c,L),0,0),q->u,q->U);
    int mem=scratch_mark();
    Pair *p=scratch_try(sizeof *p);
    E g=replace(q->g,q->v,mul(q->v,L),0,0);
    E back=q->U;
    if(isint(L,1)) {
        /* Scale u by the constant root before taking a conjugate. For
           1/(u+sqrt(c)) this prevents a removable pole at u=sqrt(c). */
        g=node(MUL,replace(g,q->u,mul(q->v,q->u),0,0),q->v);
        back=divide(q->U,root(ratio));
    }
    if(!p || !split(g,q->u,q->v,ratio,p)) return 0;
    E h=qf_expr(&p->h,q->u),j=qf_expr(&p->j,q->u);
    scratch_release(mem);
    E a=rational(h,q->u,back),b=rational(j,q->u,back);
    return a && b ? add(a,mul(root(ratio),b)) : 0;
}

/* At a double zero the principal root is sqrt(A)*|u+h|. If the vertex
   lies inside u>0, match the two primitives at the kink when finite. */
static E double_root(const Curve *q)
{
    E y=add(q->u,q->h);
    if(num(q->A)<=0) return 0;
    if(num(q->h)>=0) return proportional(q,y,q->A);
    Curve local=*q;
    local.U=q->u;
    E lo=proportional(&local,neg(y),q->A);
    if(!lo) return 0;
    E hi=proportional(&local,y,q->A);
    if(!hi) return 0;
    E cut=neg(q->h);
    if(!isfinite(numeric(lo,q->u,scalar(cut))) ||
       !isfinite(numeric(hi,q->u,scalar(cut)))) return 0;
    E shift=sub(subst(lo,q->u,cut),subst(hi,q->u,cut));
    E g=piece(node(LT,q->u,cut),lo,add(hi,shift));
    return subst(g,q->u,q->U);
}

/* Use a single rational parameter when possible. The selected sum has
   no zero inside the real branch of a nondegenerate conic. */
static E parameter(const Curve *q)
{
    E t=var('6'),Y=add(q->U,q->h),U,V,J,T;
    E c=square_root(q->A);
    if(c) {
        T=cas_add_mul(q->V,c,Y);
        U=divide(sub(sq(t),q->C),mul(mul(two(),c),t));
        V=divide(add(sq(t),q->C),mul(two(),t));
        J=divide(V,mul(c,t));
    } else {
        /* An exact point (p,c) gives t=(y+p)/(v+c). The denominator
           stays positive throughout the principal real sheet. */
        E p=z();
        c=square_root(q->C);
        for(int j=1;!c && j<=4;j++) {
            p=integer(j);
            c=square_root(add(q->C,mul(q->A,sq(p))));
            if(c && zero(c)) c=0;
        }
        if(!c) return 0;
        T=divide(add(Y,p),add(q->V,c));
        E w=mul(q->A,sq(t)),H=sub(one(),w);
        U=divide(sub(mul(mul(two(),c),t),mul(p,add(one(),w))),H);
        V=divide(sub(mul(c,add(one(),w)),mul(mul(mul(two(),q->A),p),t)),H);
        J=divide(mul(two(),V),H);
    }
    E f=replace(q->g,q->u,sub(U,q->h),q->v,V);
    return rational(node(MUL,f,J),t,T);
}

static E append(E a,E b)
{
    if(op(b)==ADD || op(b)==SUB)
        return binary(op(b),append(a,left(b)),right(b));
    return add(a,b);
}

/* A conjugate can vanish where the given denominator is nonzero. For
   g=(a*u^2+b+c*u*v)/(u^2-R), R>0, put S=A*R+C. At the intersection
   u=sqrt(R), v=sqrt(S), the pole is removable if a*R+b=-c*sqrt(R*S).
   Combine logarithms using v^2-S=A*(u^2-R) before substitution. */
static E removable(const Curve *q,const Pair *p)
{
    const QFrac *h=&p->h,*j=&p->j;
    if(!zero(q->h) || h->q.d!=2 || j->q.d!=2 || h->p.d>2 || j->p.d!=1 ||
       !zero(h->q.c[1]) || !zero(j->q.c[1]) || h->q.c[0]!=j->q.c[0] ||
       !zero(qp_at(&h->p,1)) || !zero(j->p.c[0])) return 0;
    E R=neg(h->q.c[0]),S=cas_add_mul(q->C,q->A,R);
    if(!exact(S) || num(R)<=0 || num(S)<=0) return 0;
    E a=qp_at(&h->p,2),b=h->p.c[0],c=j->p.c[1];
    E d=add(mul(a,R),b),k=divide(d,c),product=mul(R,S);
    if(!exact(k) || num(k)>=0 || !exact(product) || !same(sq(k),product)) return 0;
    E ratio=divide(add(q->V,root(S)),add(q->U,root(R)));
    return add(add(mul(a,q->U),mul(c,q->V)),mul(mul(divide(d,R),root(R)),unary(LOG,ratio)));
}

/* A conic need not have a rational point. Write g=H(u)+v*K(u),
   then K(u)=E(y^2)+y*O(y^2), y=u+h. The odd differential uses t=v,
   y*v dy=t^2 dt/A. For the even one take t=y/v; v dy=C dt/(1-A*t^2)^2.
   Thus all three primitives still lie in rational parameter fields. */
static E conjugates(const Curve *q,E D)
{
    int mem=scratch_mark();
    Pair *p=scratch_try(sizeof *p);
    if(!p || !split(q->g,q->u,q->v,D,p)) return 0;
    E finite=removable(q,p);
    if(finite) return finite;
    E H=qf_expr(&p->h,q->u),K=qf_expr(&p->j,q->u);
    E t=var('6'),y=var('7');
    K=replace(K,q->u,sub(y,q->h),0,0);
    if(!split(K,t,y,t,p)) return 0;
    E even=qf_expr(&p->h,t),odd=qf_expr(&p->j,t);
    scratch_release(mem);
    E ans=rational(H,q->u,q->U);
    if(!ans) return 0;
    if(!zero(odd)) {
        E arg=divide(sub(sq(t),q->C),q->A);
        E g=replace(odd,t,arg,0,0);
        E part=rational(node(MUL,g,divide(sq(t),q->A)),t,q->V);
        if(!part) return 0;
        ans=append(ans,part);
    }
    if(!zero(even)) {
        E base=sub(one(),mul(q->A,sq(t)));
        E g=replace(even,t,divide(mul(q->C,sq(t)),base),0,0);
        E T=divide(add(q->U,q->h),q->V);
        E part=rational(node(MUL,g,divide(q->C,sq(base))),t,T);
        if(!part) return 0;
        ans=append(ans,part);
    }
    return ans;
}

static E integrate(E f,E x,const Roots *r)
{
    QFrac p;
    int i=0;
    if(!qf_read(r->rad[i],x,&p) || p.q.d || p.p.d!=1) {
        i=1;
        if(!qf_read(r->rad[i],x,&p) || p.q.d || p.p.d!=1) return 0;
    }
    E a=p.p.c[1],b=p.p.c[0];
    Curve q={.u=r->tag[i],.v=r->tag[1-i],.U=root(r->base[i]),.V=root(r->base[1-i])};
    E X=divide(sub(sq(q.u),b),a);
    E D=replace(r->rad[1-i],x,X,0,0);
    if(!qf_read(D,q.u,&p) || p.q.d || p.p.d>2) return 0;
    D=qp_expr(&p.p,q.u);
    q.g=node(MUL,replace(f,x,X,0,0),mul(divide(two(),a),q.u));
    E B=qp_at(&p.p,1),C=p.p.c[0];
    if(!p.p.d) return num(C)>0 ? proportional(&q,one(),C) : 0;
    if(p.p.d==1) {
        if(num(B)<0 && num(C)<=0) return 0;
        E U=divide(sub(sq(q.v),C),B);
        E g=replace(q.g,q.u,U,0,0);
        return rational(node(MUL,g,mul(divide(two(),B),q.v)),q.v,q.V);
    }
    q.A=p.p.c[2];
    q.h=divide(B,mul(two(),q.A));
    q.C=sub(C,mul(q.A,sq(q.h)));
    if(!exact(q.h) || !exact(q.C)) return 0;
    if(num(q.A)<0 && (num(q.C)<=0 || (num(q.h)>=0 && num(C)<=0))) return 0;
    if(zero(q.C)) return double_root(&q);
    int saved=mark();
    E ans=parameter(&q);
    if(ans) return ans;
    rewind_pool(saved);
    return conjugates(&q,D);
}

static bool approximate(E f)
{
    tick();
    return op(f)==REAL || (op(f)>=ADD && (approximate(left(f)) || approximate(right(f))));
}

E biquad_int(E f,E x)
{
    if(op(f)==ADD || op(f)==SUB) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Roots r={0};
    E g=identify(f,x,&r,0);
    E ans=g && r.count==2 ? integrate(g,x,&r) : 0;
    scratch_release(mem);
    if(!ans || approximate(ans)) { rewind_pool(saved); return 0; }
    return ans;
}
