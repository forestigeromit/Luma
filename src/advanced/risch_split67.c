/* Exact differentials over a quadratic function field.
   y^2=D(x), w in Q(x,y), a rational.  To integrate w^a (h+j y)
   seek w^a (F+G y).  With H+J y = a w'/w the two equations are
       F' + H F + D J G           = h
       G' + J F + (H+D'/(2D)) G = j.
   Polynomial solutions give a bounded constructive step. No conclusion
   about elementarity follows from missing a solution in this subspace. */
#include "qfield.h"
extern int curve_linear(const E *,int,int,E *);

static E radical(E f) {
    tick();
    if(op(f)==SQRT) return f;
    if(op(f)<ADD || op(f)>NEG) return 0;
    E y=radical(left(f));
    return !y && right(f)?radical(right(f)):y;
}

/* Peel a single outer generator while preserving its original branch. */
typedef struct { E w,y,a; } Cover;
static E strip(E f,Cover *c,bool inv) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E u=view_f.x,v=view_f.y;
    if(k==MUL || k==DIV || k==NEG) {
        E p=strip(u,c,inv),q=v?strip(v,c,inv^(k==DIV)):0;
        if(!p || (v && !q)) return 0;
        if(p==u && q==v) return f;
        if(k!=NEG && isint(q,1)) return p;
        if(k==MUL && isint(p,1)) return q;
        return node(k,p,q);
    }
    if(k!=SQRT && !(k==POW && cas_exact_den(v)>1)) return f;
    E y=radical(u);
    if(!y) return f;
    if(c->w) return 0;
    c->w=u; c->y=y;
    c->a=k==SQRT?rat(1,2):v;
    if(inv) c->a=neg(c->a);
    return op(c->a)==NUM?integer(1):0;
}

typedef struct { QFrac l[2],b; QPoly d; } Row;
static bool clear(Row *r) {
    QPoly g,t;
    QFrac *f[3]={r->l,r->l+1,&r->b};
    qp_set(&r->d,integer(1));
    for(int i=0;i<3;i++) {
        const QPoly *q=&f[i]->q;
        if(!qp_gcd(&g,&r->d,q) || !qp_div(&t,q,&g) ||
           !qp_mul(&r->d,&r->d,&t)) return false;
    }
    for(int i=0;i<3;i++)
        if(!qp_div(&t,&r->d,&f[i]->q) ||
           !qp_mul(&f[i]->p,&f[i]->p,&t)) return false;
    return true;
}

static E solve(Row *r,E x,E y) {
    int degree=2,high=0;
    for(int k=0;k<2;k++) {
        if(!clear(r+k)) return 0;
        int d=r[k].d.d,n=r[k].b.p.d-d+1;
        if(degree<n) degree=n;
        if(high<d) high=d;
        for(int j=0;j<2;j++) if(high<r[k].l[j].p.d) high=r[k].l[j].p.d;
    }
    if(degree>ROOT_DEG) return 0;
    int m=degree+1,cols=2*m,rows=2*(high+m);
    E *a=scratch_try((rows*(cols+1)+cols)*sizeof(E));
    if(!a) return 0;
    for(int k=0;k<2;k++) for(int i=0;i<high+m;i++) {
        E *row=a+(2*i+k)*(cols+1);
        for(int j=0;j<2;j++) for(int n=0;n<m;n++) {
            E v=qp_at(&r[k].l[j].p,i-n);
            if(k==j && n) {
                E d=mul(integer(n),qp_at(&r[k].d,i-n+1));
                if(op(d)!=NUM || op(v=add(v,d))!=NUM) return 0;
            }
            row[j*m+n]=v;
        }
        row[cols]=qp_at(&r[k].b.p,i);
    }
    /* curve_linear checks every row over Q after reconstruction. */
    E *out=a+rows*(cols+1);
    if(curve_linear(a,rows,cols,out)!=1) return 0;
    QPoly c={.d=degree};
    memcpy(c.c,out,m*sizeof(E));
    E F=qp_expr(&c,x);
    memcpy(c.c,out+m,m*sizeof(E));
    return add(F,mul(y,qp_expr(&c,x)));
}

static E value(const QPoly *p,E t) {
    E a=p->c[p->d];
    for(int i=p->d-1;i>=0;i--) {
        a=mul(t,a);
        if(op(a)!=NUM || op(a=add(a,p->c[i]))!=NUM) return 0;
    }
    return a;
}
static E at(const QFrac *q,E t) {
    E a=value(&q->p,t),b=value(&q->q,t);
    if(!a || !b || isint(b,0)) return 0;
    E v=divide(a,b);
    return op(v)==NUM?v:0;
}

/* Sign on a sufficiently distant real half-line, using exact leading
   coefficients. A zero polynomial contributes neither sign. */
static int tail_sign(const QFrac *r,int negative) {
    int a=num(r->p.c[r->p.d]), b=num(r->q.c[r->q.d]);
    if(!a || !b) return 0;
    bool flip=negative && ((r->p.d^r->q.d)&1);
    return ((a<0)^(b<0)^flip)?-1:1;
}

static bool open_branch(E D,E w,E x,E y,E a,QFrac *p) {
    QFrac *u=p+1,*v=u+1;
    if(!qf_pair67(w,x,y,D,u,v)) return false;
    for(int side=0;side<2;side++) {
        if(tail_sign(p,side)<=0) continue;
        int h=tail_sign(u,side),j=tail_sign(v,side);
        if(h>=0 && j>=0 && (h || j)) return true;
        if((den(a)&1) && h<=0 && j<=0 && (h || j)) return true;
    }
    for(int i=0;i<=6;i++) {
        E t=integer(i%2?-(i+1)/2:i/2);
        E d=at(p,t),h=at(u,t),j=at(v,t);
        if(!d || num(d)<=0 || !h || !j) continue;
        if((num(h)>0 && num(j)>=0) || (num(h)>=0 && num(j)>0)) return true;
        E b=mul(j,j),c=mul(h,h);
        if(op(b)!=NUM || op(c)!=NUM || op(b=mul(b,d))!=NUM) continue;
        E diff=sub(c,b);
        if(op(diff)==NUM && num(diff) &&
           ((den(a)&1) || (num(diff)>0?num(h):num(j))>0)) return true;
    }
    return false;
}

/* Peel a single rational character. Keep the original root node, and
   require an exact witness for an open real branch of both extensions. */
E qf_cover68(E f,E x,E *w,E *y,E *s) {
    Cover c={0};
    E g=strip(f,&c,false);
    if(!g || !c.w || !c.y || den(c.a)<2 || den(c.a)>ROOT_DEG ||
       num(c.a)<-255 || num(c.a)>255) return 0;
    CasCheckpoint check_save=cas_checkpoint();
    int save=check_save.pool,mem=check_save.mem;
    E d=left(c.y);
    QFrac *p=scratch_try(3*sizeof *p);
    bool ok=p && qf_read(d,x,p) && open_branch(d,c.w,x,c.y,c.a,p);
    cas_rewind(mem,save);
    *w=c.w; *y=c.y; *s=c.a;
    return ok?g:0;
}

/* At a pole of the inhomogeneous coefficient of order m>1,
   try allowing order m-1 in both components of the primitive. */
static E denominator(Row *r,QFrac *p,E x) {
    QPoly *t=&p[2].p,*s=&p[2].q,*d=&p[0].p;
    QPoly *u=&r[0].b.q,*v=&r[1].b.q;
    if(!qp_gcd(t,u,v) || !qp_div(t,u,t) || !qp_mul(s,t,v) ||
       !s->d || squarefree_mod(s->c,s->d) || !qp_deriv(t,s) ||
       !qp_gcd(d,s,t) || !d->d) return integer(1);
    qp_set(&p[0].q,integer(1));
    if(!qp_deriv(&p[1].p,d)) return 0;
    p[1].q=*d;
    for(int i=0;i<2;i++) {
        QFrac *l=r[i].l+i;
        if(!qf_op(l,SUB,l,p+1) || !qf_op(&r[i].b,MUL,&r[i].b,p)) return 0;
    }
    return qp_expr(d,x);
}

E risch_split67(E f,E x) {
    Cover c={0};
    E g=strip(f,&c,false);
    if(!g || !c.w) return 0;
    E y=c.y,D=left(y),w=c.w,a=c.a;
    Row *r=scratch_try(2*sizeof *r);
    int temp=scratch_mark();
    QFrac *p=scratch_try(3*sizeof *p);
    if(!r || !p || !qf_read(D,x,p) || !p->p.d || p->q.d) return 0;
    /* Keep coefficient and derivative computations in Q(x), with no
       expansion of w^a. Shift by one to allow a denominator w^(1-a). */
    if(num(a)<0) {
        a=add(a,integer(1));
        if(op(a)!=NUM) return 0;
        g=node(DIV,g,w);
    }
    E rate=node(DIV,node(MUL,a,diff(w,x)),w);
    if(!qf_pair67(g,x,y,D,&r[0].b,&r[1].b) ||
       !qf_pair67(rate,x,y,D,r[0].l,r[1].l) ||
       !qf_op(r[0].l+1,MUL,p,r[1].l) ||
       !qf_deriv(p+1,p) || !qf_op(p+1,DIV,p+1,p) ||
       !qp_scale(&p[1].p,rat(1,2)) ||
       !qf_op(r[1].l+1,ADD,r[0].l,p+1)) return 0;
    if(!open_branch(D,w,x,y,a,p)) return 0;
    E den=denominator(r,p,x);
    scratch_release(temp);
    E v=den?solve(r,x,y):0;
    return v?divide(mul(v,power(w,a)),den):0;
}

