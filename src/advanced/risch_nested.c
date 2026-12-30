/* Cyclic extension of a hyperelliptic function field.
   y^2=P(x), G=A+B*y, Y^m=G. Represent one character as
   (a+b*y)*Y^e with a,b in Q(x), leaving e signed until addition.
   Only permit a negative certificate on a checked smooth cover.
   Overflow or a failed field conversion is always inconclusive. */
#include "qfield.h"
#include <stdlib.h>

typedef struct { QFrac a,b; int e; } Pair;
typedef struct { E x,y,g; int m; QFrac p; Pair base; } Cover;
/* Each coefficient vector owns only its occupied prefix. Constant
   handles from the enclosing field precede the collection mark. */
static CasRange entries(QPoly *p) { return (CasRange){p->c,p->d+1}; }
static void keep_pair(int saved,Pair *u) {
    CasRange r[]={entries(&u->a.p),entries(&u->a.q),entries(&u->b.p),entries(&u->b.q)};
    cas_retain_ranges(saved,r,4);
}
static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static int maximum(int a,int b) { return a>b?a:b; }
static void constant(QFrac *f,int c) {
    qp_set(&f->p,integer(c)); qp_set(&f->q,one());
}
static E inner(E u) {
    tick();
    int k=op(u);
    if(k==SQRT) return u;
    if(k<ADD || k>NEG) return 0;
    E a=inner(left(u));
    return a || !right(u)?a:inner(right(u));
}
static bool select_cover(Cover *c,E f) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==SQRT || (k==POW && cas_exact_den(b)>1)) {
        E y=inner(a);
        if(!y) return false;
        c->g=a; c->y=y; c->m=k==SQRT?2:den(b);
        return c->m<=ROOT_DEG && qf_read(left(y),c->x,&c->p) &&
               !c->p.q.d && c->p.p.d>0;
    }
    return k>=ADD && k<=NEG && (select_cover(c,a) || (b && select_cover(c,b)));
}
static bool times(const Cover *c,Pair *u,const Pair *v) {
    QFrac t,s;
    if(!qf_op(&t,MUL,&u->a,&v->a) || !qf_op(&s,MUL,&u->b,&v->b) ||
       !qf_op(&s,MUL,&s,&c->p) || !qf_op(&t,ADD,&t,&s) ||
       !qf_op(&s,MUL,&u->b,&v->a) || !qf_op(&u->b,MUL,&u->a,&v->b) ||
       !qf_op(&u->b,ADD,&s,&u->b)) return false;
    u->a=t; u->e+=v->e;
    return u->e>=-ROOT_DEG*ROOT_DEG && u->e<=ROOT_DEG*ROOT_DEG;
}
static bool invert(const Cover *c,Pair *u) {
    QFrac t,s;
    if(!qf_op(&t,MUL,&u->a,&u->a) || !qf_op(&s,MUL,&u->b,&u->b) ||
       !qf_op(&s,MUL,&s,&c->p) || !qf_op(&t,SUB,&t,&s) ||
       !qf_op(&u->a,DIV,&u->a,&t) || !qf_op(&u->b,DIV,&u->b,&t) ||
       !qp_scale(&u->b.p,integer(-1))) return false;
    u->e=-u->e;
    return true;
}
static bool shift(const Cover *c,Pair *u,int e) {
    int delta=u->e-e;
    if(!delta) return true;
    if(delta%c->m || abs(delta/c->m)>ROOT_DEG) return false;
    int mem=scratch_mark();
    Pair *p=scratch(sizeof *p);
    *p=c->base;
    if(delta<0 && !invert(c,p)) return false;
    for(int i=abs(delta/c->m);i;i--) if(!times(c,u,p)) return false;
    u->e=e;
    scratch_release(mem);
    return true;
}
static bool read_pair(const Cover *,E,Pair *);
static bool read_pair_work(const Cover *c,E f,Pair *u) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    u->e=0;
    if(f==c->y) { constant(&u->a,0); constant(&u->b,1); return true; }
    if(a==left(c->y) && k==POW && cas_exact_den(b)==2 &&
       num(b)>=-ROOT_DEG && num(b)<=ROOT_DEG) {
        constant(&u->a,0);
        return qf_read(power(a,integer((num(b)-1)/2)),c->x,&u->b);
    }
    if(a==c->g && (k==SQRT || (k==POW && cas_exact_den(b)>1))) {
        int m=k==SQRT?2:den(b),n=k==SQRT?1:num(b);
        if(c->m%m || n < -ROOT_DEG || n>ROOT_DEG) return false;
        constant(&u->a,1); constant(&u->b,0);
        u->e=(c->m/m)*n;
        return true;
    }
    if(!depends(f,c->y)) {
        constant(&u->b,0);
        return qf_read(f,c->x,&u->a);
    }
    if(k<ADD || k>NEG || !read_pair(c,a,u)) return false;
    if(k==NEG) return qp_scale(&u->a.p,integer(-1)) && qp_scale(&u->b.p,integer(-1));
    int mem=scratch_mark();
    Pair *v=scratch(sizeof *v);
    if(k==POW) {
        if(cas_exact_den(b)!=1 || num(b)>ROOT_DEG || num(b)<-ROOT_DEG ||
           !num(b) || (num(b)<0 && !invert(c,u))) return false;
        *v=*u;
        for(int i=1;i<abs(num(b));i++) if(!times(c,u,v)) return false;
    } else {
        if(!read_pair(c,b,v)) return false;
        if(k==ADD || k==SUB) {
            int e=u->e<v->e?u->e:v->e;
            if(!shift(c,u,e) || !shift(c,v,e) ||
               !qf_op(&u->a,k,&u->a,&v->a) || !qf_op(&u->b,k,&u->b,&v->b)) return false;
        } else if((k==DIV && !invert(c,v)) || !times(c,u,v)) return false;
    }
    scratch_release(mem);
    return true;
}

static bool read_pair(const Cover *c,E f,Pair *u) {
    int saved=mark();
    if(!read_pair_work(c,f,u)) return false;
    if(mark()-saved>48) keep_pair(saved,u);
    return true;
}

/* T=C+D*y = y*Y^(m-j)*f. If P and N=A^2-B^2*P are square-free
   and nonconstant, G has only simple finite zeros, so the cover
   is irreducible and the affine model smooth. T polynomial implies
   f dx regular at finite points: dx/y is regular below and gains
   order m-1 above a zero of G. Give x weight 2 and y weight p=deg P.
   If d=deg N=max(2 deg A,2 deg B+p), G has this weight on both
   branches at infinity. Its pole order there is d (p odd), or d/2.
   Unless m divides j times this order the inertia group acts on the
   differential by a nontrivial character, so all residues vanish.

   In this case Liouville and trace imply exactness: grouping log
   coefficients over Q gives functions of divisor zero. Project an
   exact primitive to the j-th character. It is regular on the affine
   model and hence Y^j*(U+V*y) with U,V polynomials. Matching poles at
   infinity bounds wt(U+V*y) by wt(T)+2-p-d. Cancellation of top terms
   on one of two branches cannot also occur on the other. */
static int wt(const QPoly *p) { return qp_zero(p)?-200:2*p->d; }
static bool real_branch(const Cover *c,QPoly *n) {
    const QPoly *p=&c->p.p,*a=&c->base.a.p,*b=&c->base.b.p;
    const QPoly *v[]={p,a,b};
    if(c->m%2) return qp_common_interval(v,1)==1;
    if(num(p->c[0])>0 && ((num(a->c[0])>0 && num(n->c[0])>0) ||
       (num(b->c[0])>0 && num(n->c[0])<0))) return true;
    if(qp_common_interval(v,3)==1) return true;
    v[2]=n;
    if(qp_common_interval(v,3)==1) return true;
    v[1]=b;
    return qp_scale(n,integer(-1)) && qp_common_interval(v,3)==1;
}
static bool smooth(const Cover *c,int d,int j,int order) {
    const QPoly *p=&c->p.p,*a=&c->base.a.p,*b=&c->base.b.p;
    QPoly n,t;
    return (order<0 || (j*(p->d%2?d:d/2))%c->m) && squarefree_mod(p->c,p->d) &&
        qp_mul(&n,a,a) && qp_mul(&t,b,b) && qp_mul(&t,&t,p) &&
        qp_addmul(&n,&t,0,integer(-1)) && n.d==d && squarefree_mod(n.c,n.d) &&
        real_branch(c,&n);
}
/* For a basis element x^i or x^i*y the two coefficient columns are
   i*x^(i-1)*H + x^i*K, where H=y*G, K=(j/m)*y*G' for the first
   basis, and H=y^2*G, K=(j/m)*y^2*G' + P'*G/2 for the second. */
typedef struct { QPoly h[2],k[2]; } Columns;
static bool operators(const Cover *c,Columns *v,int j) {
    const QPoly *p=&c->p.p,*a=&c->base.a.p,*b=&c->base.b.p;
    E r=rat(j,c->m),half=rat(1,2);
    QPoly t,dp;
    QPoly *h=v[0].h,*k=v[0].k;
    h[1]=*a;
    if(!qp_mul(h,b,p) || !qp_deriv(&dp,p) || !qp_mul(&t,&dp,b) ||
       !qp_deriv(k,b) || !qp_mul(k,k,p) || !qp_addmul(k,&t,0,half) ||
       !qp_scale(k,r) || !qp_deriv(k+1,a) || !qp_scale(k+1,r)) return false;
    v[1].h[1]=*h; v[1].k[1]=*k;
    return qp_mul(v[1].h,a,p) && qp_mul(v[1].k,k+1,p) &&
        qp_addmul(&v[1].k[1],&t,0,half) && qp_mul(&t,&dp,a) &&
        qp_addmul(v[1].k,&t,0,half);
}
/* A finite rational denominator L permits an exact ansatz
   Y^j*(U+V*y)/L. Clear the resulting -L'/L in the operator.
   Do not infer nonexistence when a finite log residue is possible. */
static bool clear_poles(Columns *v,QPoly *t,const QPoly *l) {
    QPoly dl,r;
    if(!qp_deriv(&dl,l)) return false;
    for(int i=0;i<2;i++) {
        if(!qp_mul(t+i,t+i,l)) return false;
        for(int s=0;s<2;s++) {
            QPoly *h=v[s].h+i,*k=v[s].k+i;
            if(!qp_mul(&r,h,&dl) || !qp_mul(h,h,l) || !qp_mul(k,k,l) ||
               !qp_addmul(k,&r,0,integer(-1))) return false;
        }
    }
    return true;
}
static E solve(const Cover *c,QPoly *t,int j,const QPoly *l,bool *proved,bool checked) {
    if(qp_zero(t) && qp_zero(t+1)) return z();
    int p=c->p.p.d,d=maximum(wt(&c->base.a.p),p+wt(&c->base.b.p));
    if(d<0 || (!d && j)) return 0;
    int bound=maximum(wt(t),p+wt(t+1))+2-p-d;
    int order=(bound-2*l->d)*c->m+j*d;
    /* If the derivative kills a leading constant at infinity, its
       degree still cannot exceed the bound for a bounded primitive. */
    if(order<0 && !(j*d%c->m)) bound=2*l->d-j*d/c->m;
    int count[]={bound<0?0:1+bound/2,bound<p?0:1+(bound-p)/2};
    int n=count[0]+count[1];
    if(!n) { *proved=(checked || (!l->d && smooth(c,d,j,order))); return 0; }
    if(n>ROOT_DEG+1) return 0;
    CasCheckpoint columns=cas_checkpoint();
    Columns *v=scratch(2*sizeof *v);
    if(!operators(c,v,j) || (l->d && !clear_poles(v,t,l))) return 0;
    int length=maximum(t[0].d,t[1].d)+1;
    for(int s=0;s<2;s++) if(count[s]) for(int l=0;l<2;l++) {
        int top=maximum(v[s].h[l].d-1,v[s].k[l].d);
        length=maximum(length,top+count[s]);
    }
    E (*a)[n+1]=scratch_try(2*length*(n+1)*sizeof(E));
    if(!a) return 0;
    for(int i=0;i<length;i++) for(int l=0;l<2;l++) {
        tick();
        E *row=a[2*i+l];
        row[n]=qp_at(t+l,i);
        for(int s=0,col=0;s<2;s++) for(int k=0;k<count[s];k++) {
            E h=qp_at(&v[s].h[l],i-k+1);
            E u=add(cas_scale(k,h),qp_at(&v[s].k[l],i-k));
            if(op(u)!=NUM) return 0;
            row[col++]=u;
        }
    }
    /* From here on the columns and their construction intermediates
       are dead. Keep only entries of the augmented system. */
    cas_retain_many(columns.pool,&a[0][0],2*length*(n+1));
    E y[ROOT_DEG+1];
    int status=exact_solve(&a[0][0],2*length,n,y);
    scratch_release(columns.mem);
    if(status==1) cas_retain_many(columns.pool,y,n);
    else rewind_pool(columns.pool);
    if(status!=1) { *proved=status==2 && (checked || (!l->d && smooth(c,d,j,order))); return 0; }
    for(int s=0,col=0;s<2;s++) {
        qp_set(t+s,z());
        for(int i=0;i<count[s];i++) {
            t[s].c[i]=y[col++];
            if(!isint(t[s].c[i],0)) t[s].d=i;
        }
    }
    QPoly common,g,q;
    if(l->d && qp_gcd(&g,l,t) && g.d && qp_gcd(&common,&g,t+1) && common.d) {
        if(!qp_div(&q,l,&common) || !qp_div(t,t,&common) ||
           !qp_div(t+1,t+1,&common)) return 0;
        l=&q;
    }
    E ans=add(qp_expr(t,c->x),mul(qp_expr(t+1,c->x),c->y));
    E denom=qp_expr(l,c->x);
    if(!j) return divide(ans,denom);
    E yj=power(c->g,rat(abs(j),c->m));
    return j>0?divide(mul(ans,yj),denom):divide(ans,mul(denom,yj));
}
extern bool risch_nested_cartier(const QPoly *,const QPoly *,const QPoly *,
    const QPoly *,const QPoly *,const QPoly *,int,int,int,int,bool,const QPoly *);

/* Polynomials in y with y^2=P.  Pull back t^(j-1) dt/(a*t^m+b)
   under t=Y*U/V for U,V in Q[x,y]. After multiplying by y*Y^(m-j)
   its numerator and denominator become
      U^(j-1) V^(m-j-1) [UV yG'/m + G(V yU'-U yV')]
      a G U^m + b V^m.
   Compare both components exactly. Candidates from the input guide
   construction only; failure cannot prove non-elementarity. */
typedef struct { QPoly a,b; } Quad;
static bool qmul(const Cover *c,Quad *out,const Quad *u,const Quad *v) {
    Quad r;
    QPoly t;
    if(!qp_mul(&r.a,&u->a,&v->a) || !qp_mul(&t,&u->b,&v->b) ||
       !qp_mul(&t,&t,&c->p.p) || !qp_addmul(&r.a,&t,0,one()) ||
       !qp_mul(&r.b,&u->a,&v->b) || !qp_mul(&t,&u->b,&v->a) ||
       !qp_addmul(&r.b,&t,0,one())) return false;
    *out=r;
    return true;
}
static bool ydiff(const Cover *c,Quad *out,const Quad *u) {
    QPoly p;
    return qp_deriv(&out->b,&u->a) && qp_deriv(&out->a,&u->b) &&
        qp_mul(&out->a,&out->a,&c->p.p) && qp_deriv(&p,&c->p.p) &&
        qp_mul(&p,&p,&u->b) && qp_addmul(&out->a,&p,0,rat(1,2));
}
static bool qacc(Quad *u,const Quad *v,E k) {
    return qp_addmul(&u->a,&v->a,0,k) && qp_addmul(&u->b,&v->b,0,k);
}
static bool repeat(const Cover *c,Quad *u,const Quad *v,int n) {
    if(!v->a.d && isint(v->a.c[0],1) && qp_zero(&v->b)) return true;
    int base=mark();
    while(n-->0) {
        tick();
        if(!qmul(c,u,u,v)) return false;
        /* Previous powers need not survive the next convolution. */
        if(mark()-base>48) {
            CasRange r[]={entries(&u->a),entries(&u->b)};
            cas_retain_ranges(base,r,2);
        }
    }
    return true;
}
static E from_ratio(const Cover *c,int j,const QPoly *s,const Quad *w,
                    const Quad *g,const Quad *gw,const Quad *u,const Quad *v,E r,int extent) {
    /* Character j may also come from the projection of t^(J-1)
       over a denominator of degree 2m, J=j or j+m. */
    int m=extent?2*c->m:c->m;
    if(extent==2) j+=c->m;
    CasCheckpoint trial=cas_checkpoint();
    Quad da,db,h;
    if(!ydiff(c,&da,u) || !ydiff(c,&db,v) || !qmul(c,&da,&da,v) ||
       !qmul(c,&db,&db,u) || !qacc(&da,&db,integer(-1)) ||
       !qmul(c,&da,&da,g) || !ydiff(c,&db,g) || !qmul(c,&db,&db,u) ||
       !qmul(c,&db,&db,v) || !qacc(&da,&db,rat(1,c->m))) return 0;
    h=da;
    if(extent==2 && !qmul(c,&h,&h,g)) return 0;
    if(!qp_mul(&h.a,&h.a,s) || !qp_mul(&h.b,&h.b,s) ||
       !repeat(c,&h,u,j-1) || !repeat(c,&h,v,m-j-1)) return 0;
    CasRange target[]={entries(&h.a),entries(&h.b)};
    cas_retain_ranges(trial.pool,target,2);
    da=*gw; db=*w;
    if(extent && !qmul(c,&da,&da,g)) return 0;
    if(!repeat(c,&da,u,m) || !repeat(c,&db,v,m)) return 0;
    int rows=2+maximum(da.a.d,maximum(db.a.d,h.a.d))+
               maximum(da.b.d,maximum(db.b.d,h.b.d));
    E (*mat)[3]=scratch_try(rows*3*sizeof(E));
    if(!mat) return 0;
    int n=0;
    for(int i=0;i<2;i++) {
        const QPoly *a=i?&da.b:&da.a,*b=i?&db.b:&db.a,*d=i?&h.b:&h.a;
        int end=maximum(a->d,maximum(b->d,d->d));
        for(int k=0;k<=end;k++) {
            mat[n][0]=qp_at(a,k); mat[n][1]=qp_at(b,k);
            mat[n++][2]=qp_at(d,k);
        }
    }
    E ab[2];
    cas_retain_many(trial.pool,&mat[0][0],n*3);
    if(exact_solve(&mat[0][0],n,2,ab)!=1 || isint(ab[0],0) || isint(ab[1],0)) return 0;
    scratch_release(trial.mem);
    cas_retain_many(trial.pool,ab,2);
    E t0=var('#'),u0=cas_pow_int(t0,j-1);
    E q=add(mul(ab[0],cas_pow_int(t0,m)),ab[1]);
    E y=risch_base(divide(u0,q),t0);
    return y?subst(y,t0,r):0;
}
static void choices(const Cover *c,E f,E *r,int *n) {
    if(*n>=12 || op(f)<ADD) return;
    tick();
    if(op(f)==POW || op(f)==DIV || op(f)==MUL || op(f)==SQRT) {
        E u=op(f)==DIV || (op(f)==MUL && depends(left(f),c->g))?right(f):left(f);
        if(depends(u,c->x) && (u==c->g || !depends(u,c->g))) {
            int i=0;
            while(i<*n && r[i]!=u) i++;
            if(i==*n) r[(*n)++]=u;
        }
    }
    choices(c,left(f),r,n);
    if(right(f)) choices(c,right(f),r,n);
}
static E residual(const Cover *c,int j,E f,const QPoly *s,const QPoly *w) {
    Quad g={c->base.a.p,c->base.b.p},rhs={w[0],w[1]},gw;
    if(!qmul(c,&gw,&g,&rhs)) return 0;
    E r[12]={one(),c->x,c->y};
    int count=3;
    choices(c,f,r,&count);
    CasCheckpoint check_base=cas_checkpoint();
    int base=check_base.pool,mem=check_base.mem;
    for(int i=0;i<count;i++) {
        tick();
        Pair q;
        Quad a,b;
        if(read_pair(c,r[i],&q) && !q.e &&
           qp_mul(&a.a,&q.a.p,&q.b.q) && qp_mul(&a.b,&q.b.p,&q.a.q) &&
           qp_mul(&b.a,&q.a.q,&q.b.q) && invert(c,&q)) {
            qp_set(&b.b,z());
            E y=power(c->g,rat(1,c->m));
            CasCheckpoint check_saved=cas_checkpoint();
            int saved=check_saved.pool,space=check_saved.mem;
            int extra=c->m%2 && c->m<=5 && s->d>0?2:0;
            for(int e=0;e<=extra;e++) for(int k=0;k<=!!i;k++) {
                E t=k?mul(y,r[i]):divide(y,r[i]);
                E ans=from_ratio(c,j,s,&rhs,&g,&gw,k?&a:&b,k?&b:&a,t,e);
                if(ans) return ans;
                rewind_pool(saved); scratch_release(space);
            }
        }
        rewind_pool(base);
        scratch_release(mem);
    }
    return 0;
}

/* Remove all poles of order >=2 before testing the logarithmic part.
   L=H*S with S square-free. Seek an exact part Y^j*(U+V*y)/H and a
   remainder (W0+W1*y)/(S*y*Y^(m-j)). The latter can have at most
   simple poles at infinity precisely within the weight bound below.
   Clearing denominators gives the old operator multiplied by S,
   with the correction -S*H'/H= S'-L'/H. On a smooth cover unramified
   above S, this is necessary by Liouville: the exact part can have
   poles of order at most ord(L)-1 there. Projection to character j
   introduces no new poles. Dividing by Y^j leaves the quotient
   regular at G=0, and multiplying by S*y*Y^(m-j) makes the residual
   numerator regular on the affine curve. The two infinity bounds
   allow a constant leading term of the primitive and any simple pole
   of the residual. If consistent, test that residual by Cartier. */
static bool logarithmic(const Cover *c,const QPoly *t,int j,const QPoly *l,E f,E *out) {
    if(j<=0 || j>=c->m) return false;
    const QPoly *p=&c->p.p,*a=&c->base.a.p,*b=&c->base.b.p;
    int d=maximum(wt(a),p->d+wt(b));
    QPoly norm,tmp,s,h,rate;
    if(d<1 || d>ROOT_DEG || !qp_mul(&norm,a,a) || !qp_mul(&tmp,b,b) ||
       !qp_mul(&tmp,&tmp,p) || !qp_addmul(&norm,&tmp,0,integer(-1)) ||
       norm.d!=d || !real_branch(c,&norm)) return false;
    if(!qp_deriv(&tmp,l) || !qp_gcd(&h,l,&tmp) || !qp_div(&s,l,&h) ||
       !qp_div(&rate,&tmp,&h) || !qp_deriv(&tmp,&s) ||
       !qp_addmul(&rate,&tmp,0,integer(-1))) return false;
    int pole=(j*d+c->m-1)/c->m;
    int bound=maximum(wt(t),p->d+wt(t+1))+2-p->d-d-2*s.d;
    bound=maximum(bound,2*h.d-pole);
    int rem=p->d+d-2+2*s.d-pole;
    if(rem<0) return false;
    int nc[]={bound<0?0:1+bound/2,bound<p->d?0:1+(bound-p->d)/2};
    int nw[]={1+rem/2,rem<p->d?0:1+(rem-p->d)/2};
    int n=nc[0]+nc[1]+nw[0]+nw[1];
    if(n>ROOT_DEG+1) return false;
    CasCheckpoint columns=cas_checkpoint();
    Columns *v=scratch(2*sizeof *v);
    if(!operators(c,v,j)) return false;
    int length=maximum(t[0].d,t[1].d)+1;
    for(int u=0;u<2;u++) {
        if(nw[u]) length=maximum(length,nw[u]+h.d);
        if(nc[u]) for(int z=0;z<2;z++) {
            QPoly *g=v[u].h+z,*k=v[u].k+z;
            if(!qp_mul(&tmp,g,&rate) || !qp_mul(g,g,&s) ||
               !qp_mul(k,k,&s) || !qp_addmul(k,&tmp,0,integer(-1))) return false;
            length=maximum(length,nc[u]+maximum(g->d-1,k->d));
        }
    }
    E (*matrix)[n+1]=scratch_try(2*length*(n+1)*sizeof(E));
    if(!matrix) return false;
    for(int i=0;i<length;i++) for(int z=0;z<2;z++) {
        tick();
        E *row=matrix[2*i+z];
        int col=0;
        for(int u=0;u<2;u++) for(int k=0;k<nc[u];k++) {
            E m=mul(integer(k),qp_at(&v[u].h[z],i-k+1));
            E value=add(m,qp_at(&v[u].k[z],i-k));
            if(op(value)!=NUM) return false;
            row[col++]=value;
        }
        if(z) col+=nw[0];
        for(int k=0;k<nw[z];k++) row[col++]=qp_at(&h,i-k);
        row[n]=qp_at(t+z,i);
    }
    cas_retain_many(columns.pool,&matrix[0][0],2*length*(n+1));
    E result[ROOT_DEG+1];
    int status=exact_solve(&matrix[0][0],2*length,n,result);
    scratch_release(columns.mem);
    if(status==1) cas_retain_many(columns.pool,result,n);
    else rewind_pool(columns.pool);
    if(status==2) {
        return squarefree_mod(p->c,p->d) && squarefree_mod(norm.c,norm.d) &&
            (!s.d || (squarefree_mod(s.c,s.d) && qp_gcd(&tmp,&s,p) && !tmp.d &&
                      qp_gcd(&tmp,&s,&norm) && !tmp.d));
    }
    if(status!=1) return false;
    QPoly w[2];
    int col=nc[0]+nc[1];
    for(int u=0;u<2;u++) {
        qp_set(w+u,z());
        for(int i=0;i<nw[u];i++) {
            w[u].c[i]=result[col++];
            if(!isint(w[u].c[i],0)) w[u].d=i;
        }
    }
    E y=qp_zero(w) && qp_zero(w+1)?z():residual(c,j,f,&s,w);
    if(y) {
        E u=z();
        for(int k=0,i=0;k<2;k++) {
            QPoly coeff;
            qp_set(&coeff,z());
            for(int h=0;h<nc[k];h++) {
                coeff.c[h]=result[i++];
                if(!isint(coeff.c[h],0)) coeff.d=h;
            }
            E t=qp_expr(&coeff,c->x);
            u=add(u,k?mul(t,c->y):t);
        }
        *out=add(divide(mul(u,power(c->g,rat(j,c->m))),qp_expr(&h,c->x)),y);
        return false;
    }
    return risch_nested_cartier(p,a,b,&norm,&s,w,c->m,j,nw[0],nw[1],false,NULL);
}


/* The coordinate ring may omit regular functions at multiple zeros
   of G. On the smooth base let r=ord(G)>0 and h be the ramification
   index upstairs. With L=1, w=T dx/(y Y^(m-j)) has order at least
   h-1-h*r+j*h*r/m. An exact primitive has order at least the minimum
   of zero and this bound plus one. Dividing by Y^j leaves a function
   on the base with pole order <= max(floor(j*r/m),r-1)=r-1 since j<m.
   D=gcd(N,N') absorbs every such pole (also when j<0). Thus solving
   with denominator D is exhaustive when there are no residues.
   At a zero of N with B nonzero only one point downstairs is a zero
   of G, of the same order r. Its inertia kills residues if m does
   not divide j*r. At infinity use the previous weight test. */
extern bool risch_nested_orders(const QPoly *n,int m,int j);
static E singular(const Cover *c,const QPoly *t,int j,const QPoly *l,
                  const QPoly *norm,int d,bool *proved) {
    QPoly D,h,u[2];
    if(!qp_deriv(&D,norm) || !qp_gcd(&D,norm,&D) || !D.d ||
       !qp_mul(&h,t,&D) || !qp_mul(u+1,t+1,&D)) return 0;
    *u=h;
    int p=c->p.p.d;
    int order=(maximum(wt(t),p+wt(t+1))+2-p-d)*c->m+j*d;
    bool checked=!l->d && norm->d==d && (order<0 || (j*(p%2?d:d/2))%c->m) &&
        squarefree_mod(c->p.p.c,p) && qp_gcd(&h,norm,&c->base.b.p) && !h.d &&
        risch_nested_orders(norm,c->m,j);
    if(!qp_mul(&h,l,&D)) return 0;
    return solve(c,u,j,&h,proved,checked);
}

/* For a numerator of weight h=max(2 deg C, 2 deg D + deg P),
   Cartier has weight <= floor((h+(p-1)*b)/p), where
   b=2 deg L+deg P-2+(m-j)*wt(G)/m. This follows by clearing the
   denominator to a p-th power, then selecting exponents p*i+p-1.
   Taking max(h,floor(b)) closes the finite matrix even at infinity. */
static bool marked(const Cover *c,const QPoly *t,int j,const QPoly *l,E *result) {
    if(!j || c->m<2) return false;
    const QPoly *p=&c->p.p,*a=&c->base.a.p,*b=&c->base.b.p;
    int d=maximum(wt(a),p->d+wt(b));
    QPoly norm,s;
    if(!qp_mul(&norm,a,a) || !qp_mul(&s,b,b) || !qp_mul(&s,&s,p) ||
       !qp_addmul(&norm,&s,0,integer(-1)) || !norm.d) return false;
    QPoly branch=norm;
    if(!real_branch(c,&branch)) return false;
    if(!squarefree_mod(norm.c,norm.d)) {
        CasCheckpoint check_base=cas_checkpoint();
        int base=check_base.pool,mem=check_base.mem;
        bool proved=false;
        *result=singular(c,t,j,l,&norm,d,&proved);
        if(*result || proved) return proved;
        cas_rewind(mem,base);
    }
    Quad u={t[0],t[1]},conj={*a,*b};
    s=*l;
    if(j<0) {
        if(!qp_scale(&conj.b,integer(-1))) return false;
        for(;j<0;j+=c->m)
            if(!qmul(c,&u,&u,&conj) || !qp_mul(&s,&s,&norm)) return false;
    }
    int bound=2*s.d+p->d-2+(c->m-j)*d/c->m;
    bound=maximum(bound,maximum(wt(&u.a),p->d+wt(&u.b)));
    if(bound<0) return false;
    QPoly w[2]={u.a,u.b};
    return risch_nested_cartier(p,a,b,&norm,&s,w,c->m,j,1+bound/2,
                                bound<p->d?0:1+(bound-p->d)/2,true,NULL);
}

/* Mixed characters on the same cover. Index i stores the coefficient
   of Y^i in Q(x,y). A crossing of m contributes a factor A+B*y.
   Never invert a denominator before checking its norm. */
static Pair *vector(const Cover *c) {
    Pair *p=scratch_try(c->m*sizeof *p);
    if(p) for(int i=0;i<c->m;i++) {
        constant(&p[i].a,0); constant(&p[i].b,0);
    }
    return p;
}
static bool empty(const Pair *p) { return qp_zero(&p->a.p) && qp_zero(&p->b.p); }
static bool combine(Pair *u,int op,const Pair *v) {
    return qf_op(&u->a,op,&u->a,&v->a) && qf_op(&u->b,op,&u->b,&v->b);
}
static bool product(const Cover *c,Pair *u,const Pair *v,bool cubic_adj) {
    int mem=scratch_mark(),m=c->m;
    Pair *out=vector(c),*tmp=scratch_try(sizeof *tmp);
    if(!out || !tmp) return false;
    for(int i=0;i<m;i++) if(!empty(u+i))
        for(int j=cubic_adj?i:0;j<m;j++) if(!empty(v+j)) {
            tick();
            *tmp=u[i];
            if(!times(c,tmp,v+j) || (i+j>=m && !times(c,tmp,&c->base)) ||
               !combine(out+(i+j)%m,cubic_adj && i!=j?SUB:ADD,tmp)) return false;
        }
    memcpy(u,out,m*sizeof *out);
    scratch_release(mem);
    return true;
}
static bool minus(Pair *u) {
    return qp_scale(&u->a.p,integer(-1)) && qp_scale(&u->b.p,integer(-1));
}
static bool reciprocal(const Cover *c,Pair *v) {
    int mem=scratch_mark();
    Pair *norm=vector(c);
    if(!norm) return false;
    memcpy(norm,v,c->m*sizeof *v);
    if(c->m==2) { if(!minus(v+1)) return false; }
    else if(c->m==3) { if(!product(c,v,v,true)) return false; }
    else {
        /* Faddeev--LeVerrier in Q(x,y)[Y]/(Y^m-G). Multiplication
           by w has trace m*w[0], so adjugates need only one vector. */
        for(int k=1;k<c->m;k++) {
            if(k>1 && !product(c,v,norm,false)) return false;
            E t=rat(k-c->m,k);
            if(!qp_scale(&v->a.p,t) || !qp_scale(&v->b.p,t)) return false;
        }
    }
    if(!product(c,norm,v,false)) return false;
    for(int i=1;i<c->m;i++) if(!empty(norm+i)) return false;
    if(!invert(c,norm)) return false;
    for(int i=0;i<c->m;i++) if(!empty(v+i) && !times(c,v+i,norm)) return false;
    scratch_release(mem);
    return true;
}
static bool separate(const Cover *c,E f,Pair *v) {
    tick();
    int k=op(f),m=c->m;
    E a=left(f),b=right(f);
    if(f==c->g || !depends(f,c->g) || (a==c->g && (k==SQRT || k==POW))) {
        if(!read_pair(c,f,v)) return false;
        int j=(v->e%m+m)%m;
        if(!shift(c,v,j)) return false;
        v->e=0;
        if(j) {
            v[j]=*v;
            constant(&v->a,0); constant(&v->b,0);
        }
        return true;
    }
    if(k<ADD || k>NEG || !separate(c,a,v)) return false;
    if(k==NEG) {
        for(int i=0;i<m;i++) if(!minus(v+i)) return false;
        return true;
    }
    int mem=scratch_mark();
    Pair *u=vector(c);
    if(!u) return false;
    if(k==POW) {
        if(op(b)!=NUM || den(b)!=1 || !num(b) || num(b)<-ROOT_DEG ||
           num(b)>ROOT_DEG || (num(b)<0 && !reciprocal(c,v))) return false;
        memcpy(u,v,m*sizeof *u);
        for(int i=1;i<abs(num(b));i++) if(!product(c,v,u,false)) return false;
    } else {
        if(!separate(c,b,u)) return false;
        if(k==ADD || k==SUB) {
            for(int i=0;i<m;i++) if(!combine(v+i,k,u+i)) return false;
        } else if((k==DIV && !reciprocal(c,u)) || !product(c,v,u,false)) return false;
    }
    scratch_release(mem);
    return true;
}
extern E risch_plain(E,E,bool *);
static E component(const Cover *,Pair *,E,bool *);
/* On an irreducible cyclic cover, the projection onto character j
   is a constant linear combination of the conjugates Y -> zeta*Y.
   Thus an obstruction in one nontrivial component cannot cancel
   another. Only component() can certify it, after checking the
   geometry. Positive expressions require only the norm checks. */
static E project(const Cover *c,E f,bool *proved) {
    if(c->m<2 || c->m>6) return 0;
    Pair *v=vector(c);
    if(!v || !separate(c,f,v)) return 0;
    E out=z();
    bool missing=false;
    for(int i=c->m-1;i>=0;i--) if(!empty(v+i)) {
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        E y;
        if(i) {
            v[i].e=i;
            y=component(c,v+i,f,proved);
        } else {
            bool ignored=false;
            E g=add(qf_expr(&v->a,c->x),mul(c->y,qf_expr(&v->b,c->x)));
            y=risch_plain(g,c->x,&ignored);
        }
        scratch_release(mem);
        if(*proved) return 0;
        if(!y) { missing=true; rewind_pool(saved); }
        else out=add(out,retain_expr(saved,y));
    }
    return missing?0:out;
}

/* A rational pullback R(u)du may mix all m characters, yet have a
   tiny primitive. Before expanding a reciprocal in the extension,
   remove an actual derivative factor and require exact elimination
   of x. No cancellation is inferred from a numerical comparison. */
static E remove_derivative(E f,E d) {
    tick();
    if(f==d) return one();
    int k=op(f);
    if(k!=MUL && k!=DIV && k!=NEG) return 0;
    E q=remove_derivative(left(f),d);
    if(q) return k==NEG?neg(q):binary(k,q,right(f));
    if(k==MUL && (q=remove_derivative(right(f),d))) return mul(left(f),q);
    return 0;
}
static E pull(const Cover *c,E f,E v) {
    tick();
    int k=op(v);
    if(k<ADD || k>NEG || v==c->g) return 0;
    E a=left(v),b=right(v);
    if((k==POW && cas_exact_den(b)==1) || k==DIV) {
        E u=k==DIV?b:a;
        if(u!=c->g && depends(u,c->g)) {
            CasCheckpoint check_base=cas_checkpoint();
            int base=check_base.pool,mem=check_base.mem;
            E d=diff(u,c->x),q=isint(d,0)?0:remove_derivative(f,d);
            if(q) {
                E t=var('#'),r=subst(q,u,t);
                QFrac test;
                if(!depends(r,c->x) && qf_read(r,t,&test)) {
                    E y=risch_base(r,t);
                    if(y) return subst(y,t,u);
                }
            }
            rewind_pool(base);
            scratch_release(mem);
        }
    }
    E y=pull(c,f,a);
    return y || !b?y:pull(c,f,b);
}
/* Re-express powers of the base in t=G^(1/m), on its actual real
   branch. m odd implies odd denominators; even m implies t>=0. */
static E in_root(const Cover *c,E v,E t) {
    tick();
    if(v==c->g) return power(t,integer(c->m));
    if(!depends(v,c->x)) return v;
    CasView view_v=cas_view(v);
    int k=view_v.kind;
    E a=view_v.x,b=view_v.y;
    if(a==c->g && k==SQRT && !(c->m%2)) return power(t,integer(c->m/2));
    if(a==c->g && k==POW && op(b)==NUM && !(c->m%den(b)) &&
       num(b)>=-ROOT_DEG && num(b)<=ROOT_DEG)
        return power(t,integer((c->m/den(b))*num(b)));
    if(k<ADD || k>NEG || !(a=in_root(c,a,t))) return 0;
    if(k==NEG) return neg(a);
    b=in_root(c,b,t);
    return b?binary(k,a,b):0;
}
static E pull_root(const Cover *c,E f) {
    E d=diff(c->g,c->x);
    E q=isint(d,0)?0:remove_derivative(f,d);
    if(!q) return 0;
    E t=var('#'),r=in_root(c,q,t);
    if(!r) return 0;
    QFrac test;
    r=mul(mul(integer(c->m),power(t,integer(c->m-1))),r);
    if(!qf_read(r,t,&test)) return 0;
    E y=risch_base(r,t);
    return y?subst(y,t,power(c->g,rat(1,c->m))):0;
}
/* Exact rationalization for Y^m=A+B*y, y^2=(A/B)^2+K*X^n,
   X=x+s, with nonzero constants A,B,K. Write U=Y^m and C=B^2*K.
   From C*X^n=U(U-2A) take z=X^(n/g)/Y^(h*m/g), g=gcd(n,h*m).
   For h=1, U=2A+C z^g; for h=2, U=2A/(1-C z^g). Consequently
   z'/z=n*((2-h)*U+2*(h-1)*A)/(2*g*X*B*y). A monomial
   X^k Y^j dx (optionally divided by y) is rational in z when
   r=(k+1)*g/n and d=j/m+h*(k+1)/n are integers. Integer powers
   in the inverse substitution preserve the sign of X, also for
   even n. Neither a failed test nor a failed integral is a proof. */
static bool centered(const QPoly *q,E s) {
    for(int i=q->d-1;i>=0;i--) {
        E a=mul(integer(q->d-i),q->c[i]),b=mul(integer(i+1),mul(s,q->c[i+1]));
        if(op(a)!=NUM || op(b)!=NUM || a!=b) return false;
    }
    return true;
}
static E binomial(const Cover *c,const Pair *u,bool *proved) {
    int n=c->p.p.d,m=c->m;
    const QPoly *a=&c->base.a.p,*b=&c->base.b.p;
    if(m<2 || n<2 || a->d || b->d || qp_zero(a) || qp_zero(b)) return 0;
    bool over_y=qp_zero(&u->a.p);
    QFrac f=u->a;
    if(over_y) {
        if(!qf_op(&f,MUL,&u->b,&c->p)) return 0;
    } else if(!qp_zero(&u->b.p)) return 0;
    QPoly p=c->p.p;
    E A=a->c[0],B=b->c[0],K=p.c[n],s=divide(p.c[n-1],mul(K,integer(n)));
    E D=divide(A,B),C=mul(K,mul(B,B));
    p.c[0]=cas_sub_mul(p.c[0],D,D);
    if(op(s)!=NUM || op(C)!=NUM || op(p.c[0])!=NUM || !centered(&p,s) ||
       !centered(&f.p,s) || !centered(&f.q,s)) return 0;
    int k=f.p.d-f.q.d+1;
    /* The remaining binomial criterion, including reducible covers.
       Write b=k/n, a=b+j/m, W=U^a*(U-2A)^b. Up to a nonzero
       constant the integral with 1/y is W dU/(U*(U-2A)). Without
       1/y integrate by parts against X^k/k to obtain W dU/U plus
       an exact term. This substitution is algebraic in both directions.
       If a,b,a+b are nonintegral, inertia at 0,2A,infinity annihilates
       all residues. An elementary primitive must be exact. Project to
       the character of W on its minimal cyclic cover: it is W*R(U).
       R'+(a/U+b/(U-2A))*R has simple poles at worst, so R has no
       finite pole. At infinity its left side has degree deg(R)-1.
       Neither right side permits a polynomial R (a constant would
       leave a pole at 2A in the second case). */
    int j=u->e;
    if(j%m && k%n && (j*n+k*m)%(m*n) && (j*n+2*k*m)%(m*n) &&
       !qp_zero(&f.p) && qp_scale(&p,neg(mul(B,B)))) {
        *proved=real_branch(c,&p);
        return 0;
    }
    E scale=divide(f.p.c[f.p.d],f.q.c[f.q.d]),t=var('#'),two=mul(integer(2),A);
    for(int h=1;h<=2;h++) {
        int g=n,l=h*m;
        while(l) { int rem=g%l; g=l; l=rem; }
        int r=k*g,d=u->e*n+h*k*m;
        if(r%n || d%(m*n)) continue;
        r/=n; d/=m*n;
        if(abs(r-1)+g*(abs(d)+1)>ROOT_DEG) continue;
        E b=mul(C,cas_pow_int(t,g));
        E U=h==1?add(two,b):divide(two,sub(one(),b));
        E v=mul(cas_pow_int(t,r-1),power(U,integer(d-(h==1))));
        v=mul(v,over_y?B:sub(U,A));
        E z=risch_base(v,t);
        if(!z) return 0;
        E back=divide(power(add(c->x,s),integer(n/g)),power(c->g,rat(h,g)));
        E coeff=mul(rat(2*g,n),scale);
        return mul(h==1?coeff:divide(coeff,two),subst(z,t,back));
    }
    return 0;
}
static bool common(const Pair *u,QPoly *t,QPoly *den) {
    QPoly l,g,r;
    if(!qp_gcd(&g,&u->a.q,&u->b.q) || !qp_div(&r,&u->b.q,&g) ||
       !qp_mul(&l,&u->a.q,&r) || !qp_mul(t,&r,&u->a.p) ||
       !qp_div(&r,&u->a.q,&g) || !qp_mul(t+1,&r,&u->b.p)) return 0;
    *den=l;
    return true;
}

/* Rational radicand Y^m=(A+B*y)/D=G/D, y^2=P. Project a single
   character as W dx/(S*y*Z), Z=G/Y^j, 0<j<m. This keeps the two
   coefficient polynomials small even for large radical indices.
   Weight(Z) <= ((m-j)*wt(G)+2*j*deg(D))/m at both infinities. */
static bool quotient(Cover *c,E f) {
    int saved=mark();
    Pair u;
    int m=c->m;
    if(!read_pair(c,f,&u)) return false;
    int j=(u.e%m+m)%m;
    if(!j || !shift(c,&u,j-m)) return false;
    QPoly g[2],d,n,t,s,w[2];
    const QPoly *p=&c->p.p;
    if(!common(&c->base,g,&d) || !d.d ||
       !qp_mul(&n,g,g) || !qp_mul(&t,g+1,g+1) || !qp_mul(&t,&t,p) ||
       !qp_addmul(&n,&t,0,integer(-1)) || !n.d) return false;
    /* A positive branch near +infinity suffices. D is monic. */
    int a=wt(g),b=wt(g+1)+p->d;
    if(num(p->c[p->d])<=0 || (!(m%2) &&
       (a==b || (a>b?num(g->c[g->d]):num(g[1].c[g[1].d]))<=0))) return false;
    QFrac scale;
    scale.p=d;
    qp_set(&scale.q,one());
    /* Multiply Y^(j-m) by Z, giving D. Absorb y by swapping
       the two components and using y^2=P. */
    if(!qf_op(&u.a,MUL,&u.a,&scale) || !qf_op(&u.b,MUL,&u.b,&scale) ||
       !qf_op(&u.b,MUL,&u.b,&c->p)) return false;
    QFrac swap=u.a; u.a=u.b; u.b=swap;
    if(!common(&u,w,&s)) return false;
    CasRange r[]={entries(g),entries(g+1),entries(&n),entries(&s),
                  entries(w),entries(w+1),entries(&d)};
    cas_retain_ranges(saved,r,7);
    int bound=p->d-2+2*s.d+((m-j)*maximum(a,b)+2*j*d.d)/m;
    bound=maximum(bound,maximum(wt(w),p->d+wt(w+1)));
    return bound>=0 && risch_nested_cartier(p,g,g+1,&n,&s,w,m,j,
        1+bound/2,bound<p->d?0:1+(bound-p->d)/2,true,&d);
}
static E quadratic_base(E f,E x,bool *proved) {
    Cover *c=scratch(sizeof *c);
    c->x=x;
    if(select_cover(c,f)) {
        if(!read_pair(c,c->g,&c->base) || c->base.e || qp_zero(&c->base.b.p)) return 0;
        if(c->base.a.q.d || c->base.b.q.d) {
            *proved=quotient(c,f);
            return 0;
        }
    } else {
        /* An integer power of G needs only the quadratic field.
           Reuse the same operator with G=1, j=0 and y^2=P. */
        c->y=inner(f);
        if(!c->y || !qf_read(left(c->y),x,&c->p) || c->p.q.d ||
           !c->p.p.d) return 0;
        c->m=1; c->g=one();
        constant(&c->base.a,1); constant(&c->base.b,0);
    }
    CasCheckpoint check_base=cas_checkpoint();
    int base=check_base.pool,space=check_base.mem;
    Pair *u=scratch(sizeof *u);
    if(read_pair(c,f,u)) {
        Pair original=*u;
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        E answer=component(c,u,f,proved);
        if(answer || *proved) return answer;
        rewind_pool(saved);
        scratch_release(mem);
        return binomial(c,&original,proved);
    }
    cas_rewind(space,base);
    if(c->m>=3) {
        E compact=pull_root(c,f);
        if(!compact) compact=pull(c,f,f);
        if(compact) return compact;
        cas_rewind(space,base);
    }
    return project(c,f,proved);
}
static E component(const Cover *c,Pair *u,E f,bool *proved) {
    CasCheckpoint start=cas_checkpoint();
    int j=(u->e%c->m+c->m)%c->m;
    /* Keep an already exposed pole in the ramified coordinate. */
    if(j && u->e<j-c->m) j=u->e+c->m;
    if((!j && c->m!=1) || !shift(c,u,j?j-c->m:0) ||
       !qf_op(&u->b,MUL,&u->b,&c->p)) return 0;
    QFrac swap=u->a;
    u->a=u->b; u->b=swap;
    /* A pole supported on G=0 can be absorbed by allowing j<0.
       At that fibre f dx now has order >=j-1, and any logarithmic
       residue still vanishes by the nontrivial character. After
       projecting and dividing by Y^j a primitive remains regular. */
    if(j && (u->a.q.d || u->b.q.d)) {
        Pair *r=scratch(sizeof *r);
        *r=*u;
        int saved=mark();
        for(int k=1;k<=ROOT_DEG;k++) {
            int prev=r->a.q.d+r->b.q.d;
            if(!times(c,r,&c->base) || r->a.q.d+r->b.q.d>=prev) break;
            if(!r->a.q.d && !r->b.q.d) { *u=*r; j-=k*c->m; break; }
        }
        if(u->a.q.d || u->b.q.d) rewind_pool(saved);
    }
    scratch_release(start.mem);
    QPoly t[2],l;
    if(!common(u,t,&l)) return 0;
    /* The caller keeps its own original pair. Only T and L are
       needed from the shifts, norm tests and denominator merging. */
    CasRange r[]={entries(t),entries(t+1),entries(&l)};
    cas_retain_ranges(start.pool,r,3);
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    QPoly copy[2]={t[0],t[1]};
    E y=solve(c,copy,j,&l,proved,false);
    if(y || *proved) return y;
    cas_rewind(mem,saved);
    *proved=logarithmic(c,t,j,&l,f,&y);
    if(!*proved && !y) {
        cas_rewind(mem,saved);
        *proved=marked(c,t,j,&l,&y);
    }
    return y;
}
extern E risch_radical_tower(E,E,bool *);
static E nested(E f,E x,bool *proved) {
    CasCheckpoint check_base=cas_checkpoint();
    int base=check_base.pool,mem=check_base.mem;
    E y=quadratic_base(f,x,proved);
    if(y || *proved) return y;
    cas_rewind(mem,base);
    return risch_radical_tower(f,x,proved);
}
E risch_nested(E f,E x,bool *proved) {
    if(!inner(f)) return risch_radical_tower(f,x,proved);
    CasCheckpoint check_base=cas_checkpoint();
    int base=check_base.pool,mem=check_base.mem;
    E y=nested(f,x,proved);
    if(y || *proved || (op(f)!=ADD && op(f)!=SUB)) return y;
    cas_rewind(mem,base);
    /* Adding a known elementary term preserves an obstruction.
       Do not combine two failed searches into a certificate. */
    for(int i=0;i<2;i++) {
        E a=i?right(f):left(f),b=i?left(f):right(f);
        if(!inner(b)) continue;
        bool ignored=false;
        E u=risch_plain(a,x,&ignored);
        if(!u && !ignored && inner(a)) u=nested(a,x,&ignored);
        if(!u) { cas_rewind(mem,base); continue; }
        u=retain_expr(base,u);
        scratch_release(mem);
        E v=nested(b,x,proved);
        if(v) return i?binary(op(f),v,u):binary(op(f),u,v);
        if(*proved) return 0;
        cas_rewind(mem,base);
    }
    return 0;
}
