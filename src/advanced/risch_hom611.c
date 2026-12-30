/* Rational differentials on a cyclic extension Y^n=P.
   For t=V/Y, dt = (n P V' - V P') dx/(n Y^(n+1)).
   Grade products in V,Y and descend every homogeneous factor to
   Q(t). The remaining coefficient in the lower tower must be exactly
   proportional to the Jacobian, checked by polynomial arithmetic. */
#include "qfield.h"

enum { PROPOSALS=10 };
typedef struct {
    E x,t,p,v,dp,c,h,trial[PROPOSALS];
    int n,d,count;
} Grade;

static E one(void) { return integer(1); }

static bool scan(Grade *g,E f,int *room) {
    tick();
    if(--*room<0) return false;
    int k=op(f);
    if(k==VAR || k==NUM) return true;
    E a=left(f),b=right(f);
    if(k==SQRT || (k==POW && cas_exact_den(b)>1)) {
        int n=k==SQRT?2:den(b);
        if(n>ROOT_DEG || (g->p && g->p!=a)) return false;
        g->p=a;
        int h=g->n,s=n;
        while(s) { int r=h%s;h=s;s=r; }
        g->n*=n/h;
        if(g->n>ROOT_DEG) return false;
    } else if(k==POW) {
        if(op(b)!=NUM || num(b)<-ROOT_DEG || num(b)>ROOT_DEG) return false;
    } else if((k<ADD || k>NEG) && (k<SIN || k>LOG)) return false;
    return scan(g,a,room) && (!b || k==POW || scan(g,b,room));
}
static void candidate(Grade *g,E v) {
    if(v==g->p || g->count==PROPOSALS || !depends(v,g->x)) return;
    for(int i=0;i<g->count;i++) if(g->trial[i]==v) return;
    g->trial[g->count++]=v;
}
static void collect(Grade *g,E f) {
    int k=op(f);
    if(k<ADD || g->count>=PROPOSALS || f==g->p) return;
    E a=left(f),b=right(f);
    if(k==SQRT || (k==POW && den(b)>1)) return;
    if(k==POW) candidate(g,a);
    if(k>=SIN) candidate(g,f);
    if(k==MUL || k==DIV) {
        candidate(g,a);
        candidate(g,b);
    }
    collect(g,a);
    if(b && k!=POW) collect(g,b);
}

/* Return h(t) and d with f=Y^d h(V/Y). Never expand the lower
   field. A term may include P^(a/b) even when b is a proper divisor
   of n; retaining the original real root fixes its sign. */
static E grade(Grade *g,E f,int *d) {
    tick();
    *d=0;
    if(f==g->v) { *d=1; return g->t; }
    int k=op(f);
    if(k==NUM) return f;
    E a=left(f),b=right(f);
    if(f==g->p) { *d=g->n; return g->v?one():node(POW,g->t,integer(*d)); }
    if(k==SQRT || (k==POW && den(b)>1)) {
        if(a!=g->p || (k==POW && (num(b)<-255 || num(b)>255))) return 0;
        *d=k==SQRT?g->n/2:num(b)*(g->n/den(b));
        return g->v?one():node(POW,g->t,integer(*d));
    }
    if(k<ADD || k>NEG) return 0;
    int u,v;
    E l=grade(g,a,&u);
    if(!l || u<-255 || u>255) return 0;
    if(k==NEG) { *d=u; return node(NEG,l,0); }
    if(k==POW) {
        *d=u*num(b);
        return node(POW,l,b);
    }
    E r=grade(g,b,&v);
    if(!r || v<-255 || v>255) return 0;
    if(k==MUL) *d=u+v;
    else if(k==DIV) *d=u-v;
    else if(g->v && u!=v) return 0;
    else *d=u;
    return node(k,l,r);
}
static void factors(Grade *g,E f,int sign) {
    int k=op(f);
    if((k==MUL || k==DIV) && f!=g->v && f!=g->p) {
        factors(g,left(f),sign);
        factors(g,right(f),k==MUL?sign:-sign);
        return;
    }
    if(k==NEG) {
        g->c=node(NEG,g->c,0);
        factors(g,left(f),sign);
        return;
    }
    int d;
    E h=grade(g,f,&d);
    E *field=h?&g->h:&g->c;
    if(h) g->d+=sign*d;
    E term=h?h:f;
    if(term==one()) return;
    *field=sign>0 && *field==one()?term:node(sign>0?MUL:DIV,*field,term);
}

static E root(Grade *g) {
    return g->n==2?unary(SQRT,g->p):power(g->p,rat(1,g->n));
}
static E reduce(Grade *g,E f,bool split) {
    g->d=g->n+1;
    g->c=integer(g->n);
    /* v=0 selects the direct chart t=Y, where mixed degrees are allowed. */
    g->h=g->v?one():node(POW,g->t,integer(g->n-1));
    if(split) factors(g,f,1);
    else {
        g->c=node(MUL,g->c,left(f));
        factors(g,right(f),-1);
    }
    if(!g->v) g->d=0;
    if(g->d%g->n || g->d/g->n>ROOT_DEG || g->d/g->n < -ROOT_DEG) return 0;
    if(!depends(g->h,g->t)) return 0;
    E j=g->dp;
    if(g->v) {
        E a=mul(integer(g->n),mul(g->p,diff(g->v,g->x)));
        j=cas_sub_mul(a,g->v,g->dp);
    }
    if(isint(j,0)) return 0;
    if(g->d) g->c=node(MUL,g->c,node(POW,g->p,integer(g->d/g->n)));
    E c=qf_proportion(g->c,j,g->x);
    if(!c) return 0;
    QFrac r;
    if(!qf_read(g->h,g->t,&r) || qp_zero(&r.p)) return 0;
    E h=qf_expr(&r,g->t);
    E y=risch_base(h,g->t);
    if(!y) y=tower_search(h,g->t);
    return y?mul(c,subst(y,g->t,g->v?divide(g->v,root(g)):root(g))):0;
}
/* Split off an exact derivative of Y*B before descent. If D is
   the denominator after removing Y^(n-1), then we require
   n (N-C) = D (P' B + n P B'). Recover trial B from the P' term,
   then prove the full identity in the lower field. Finally C/(D P)
   must give a rational differential when multiplied by Y. */
extern E risch_curve_pull(E,E,const E *,const E *,int,bool);
extern E risch_cancel_factor_product(E,E);

static E strip(E a,E b) {
    if(op(a)==NEG) {
        E c=strip(left(a),b);
        return c?neg(c):0;
    }
    if(op(a)==DIV) {
        E c=strip(left(a),b);
        return c?divide(c,right(a)):0;
    }
    return risch_cancel_factor_product(a,b);
}

typedef struct { E term[6]; int count; } Sum;
static bool terms(Sum *s,E f,bool minus) {
    if(op(f)==NEG) return terms(s,left(f),!minus);
    if(op(f)==ADD || op(f)==SUB)
        return terms(s,left(f),minus) && terms(s,right(f),minus!=(op(f)==SUB));
    if(s->count==6) return false;
    s->term[s->count++]=minus?neg(f):f;
    return true;
}

static E exact_part(Grade *g,E d,const Sum *s,int residual) {
    int saved=mark();
    E n=integer(g->n);
    E rem=integer(0);
    for(int j=0;j<s->count;j++) if(j!=residual) rem=add(rem,s->term[j]);
    for(int i=0;i<s->count;i++) {
        if(i==residual) continue;
        int temp=mark();
        E h=strip(s->term[i],g->dp);
        if(h) {
            E u=qf_remove68(d,n);
            E b,c;
            if(u && op(u)==POW && left(u)==h && cas_exact_den(right(u))==1) {
                /* D=n H^k. Clear the known common power before expansion. */
                E m=sub(right(u),one());
                b=divide(one(),power(h,m));
                E dz=mul(mul(mul(n,m),g->p),diff(h,g->x));
                c=qf_proportion(rem,sub(mul(g->dp,h),dz),g->x);
            } else {
                b=u?divide(h,u):divide(mul(n,h),d);
                /* The selected summand is exactly P' h, with B=nh/D.
                   Check the other summands against D P B' on their
                   own first. Multiplying by the denominators of P'B
                   again can exhaust the sparse basis for no gain. */
                E r=integer(0),db=diff(b,g->x);
                for(int j=0;j<s->count;j++)
                    if(j!=i && j!=residual) r=add(r,s->term[j]);
                c=qf_proportion(r,mul(mul(d,g->p),db),g->x);
                if(!isint(c,1)) {
                    E z=add(mul(g->dp,b),mul(mul(n,g->p),db));
                    c=qf_proportion(mul(n,rem),mul(d,z),g->x);
                }
            }
            if(c) return retain_expr(saved,mul(mul(c,b),root(g)));
        }
        rewind_pool(temp);
    }
    return 0;
}

static E descent(Grade *g,E f) {
    E rad=g->n==2?root(g):power(g->p,rat(g->n-1,g->n));
    E d=qf_remove68(right(f),rad);
    Sum s={0};
    if(!d || !terms(&s,left(f),false) || s.count<2) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    for(int i=s.count-1;i>=0;i--) {
        rewind_pool(saved);
        E c=strip(s.term[i],d);
        if(!c) continue;
        QFrac a;
        if(!qf_read(c,g->x,&a) || qp_zero(&a.p)) continue;
        E v=exact_part(g,d,&s,i);
        if(!v) continue;
        E e=rat(1,g->n);
        E part=risch_curve_pull(divide(c,g->p),g->x,&g->p,&e,1,true);
        scratch_release(mem);
        if(part) return add(v,part);
    }
    rewind_pool(saved);
    return exact_part(g,d,&s,-1);
}

E risch_hom611(E f,E x) {
    if(op(f)!=DIV || scratch_available()<5120) return 0;
    Grade g={.x=x,.t=var('~'),.n=1};
    int room=160;
    if(g.t==x || depends(f,g.t) || !scan(&g,f,&room) || !g.p || !depends(g.p,x)) return 0;
    g.dp=diff(g.p,x);
    if(isint(g.dp,0)) return 0;
    candidate(&g,x);
    collect(&g,right(f));
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    for(int i=0;i<=g.count;i++) {
        g.v=i==g.count?0:g.trial[i];
        for(int split=0;split<2;split++) {
            E y=reduce(&g,f,split!=0);
            scratch_release(mem);
            if(y) return y;
            rewind_pool(saved);
            if(op(left(f))!=MUL) break;
        }
    }
    return descent(&g,f);
}
