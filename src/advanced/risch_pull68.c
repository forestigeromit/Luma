/* Recover rational pullbacks f dx = R(u) du. A univariate
   specialization in a free generator only proposes R. Acceptance
   requires a polynomial identity in the full differential tower. */
#include "qfield.h"

enum { CANDIDATES=16, ATOMS=8 };
typedef struct {
    E x,t,f,d,trial[CANDIDATES],root[4],atom[ATOMS],active;
    int power[4];
    int count,nroot,natom;
} Search;
static E one(void) { return integer(1); }
static bool exact(E a) { return op(a)==NUM; }
static bool integer_power(E a) {
    return exact(a) && den(a)==1 && num(a)>=-ROOT_DEG && num(a)<=ROOT_DEG;
}
static E power_int(E b,int d) { return power(b,integer(d)); }
static bool generator(E f) {
    int k=op(f);
    return k==SQRT || (k==POW && cas_exact_den(right(f))>1) ||
           k==SIN || k==COS || k==TAN || k==ATAN ||
           k==SINH || k==COSH || k==TANH || k==LOG || k==EXP;
}
static bool supported(E f,E x,int *budget) {
    tick();
    if(--*budget<0) return false;
    if(f==x || exact(f)) return true;
    int k=op(f);
    if(generator(f)) {
        if(k==POW && (num(right(f)) < -30 || num(right(f)) > 30)) return false;
        return supported(left(f),x,budget);
    }
    return k>=ADD && k<=NEG && supported(left(f),x,budget) &&
           (k==NEG || (k==POW?integer_power(right(f)):supported(right(f),x,budget)));
}
static E atom(E a) {
    if(generator(a)) return a;
    if(op(a)<ADD) return 0;
    E u=atom(left(a));
    return u?u:atom(right(a));
}
/* Normalize all rational powers of a base with the same root order to
   powers of one formal generator. This proof does not require that the
   generators be algebraically independent. Keep function arguments
   opaque: the derivative is taken in the original variable. */
typedef struct { E a[QF_DIM]; int n; } Names;
static E formal(E f,Names *v) {
    tick();
    if(op(f)==NUM || v->n>QF_DIM) return f;
    E a=left(f),b=right(f);
    int k=op(f),n=1;
    if(k==EXP && op(a)==MUL && integer_power(left(a)))
        return node(POW,formal(unary(EXP,right(a)),v),left(a));
    if(f==v->a[0] || generator(f)) {
        if(k==POW) {
            n=num(b);
            f=den(b)==2?node(SQRT,a,0):node(POW,a,rat(1,den(b)));
        }
        int i=0;
        while(i<v->n && v->a[i]!=f) i++;
        if(i>=QF_DIM) { v->n=QF_DIM+1;return f; }
        if(i==v->n) v->a[v->n++]=f;
        return n==1?f:node(POW,f,integer(n));
    }
    if(k<ADD || k>NEG || (k==POW && !integer_power(b))) { v->n=QF_DIM+1; return f; }
    a=formal(a,v);
    if(b && k!=POW && v->n<=QF_DIM) b=formal(b,v);
    return node(k,a,b);
}
static bool identity(E f,E x) {
    Names v={.a={x},.n=1};
    E g=formal(f,&v);
    return v.n<=QF_DIM && qf_multivariate(g,v.a,v.n)==1;
}
bool cas_formal_equal621(E f,E x) { return identity(f,x); }
static void propose(Search *s,E u) {
    if(s->count>=CANDIDATES || !u || op(u)<ADD || op(u)>NEG ||
       !atom(u) || !depends(u,s->x)) return;
    for(int i=0;i<s->count;i++) if(s->trial[i]==u) return;
    s->trial[s->count++]=u;
}
static int gcd(int a,int b) {
    while(b) { int t=a%b; a=b; b=t; }
    return a;
}
/* Treat exp(k v) as exp(v)^k. Remove an integral power from an
   entire product or quotient, ignoring its rational scalar. */
static int degree(E f) {
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==NEG) return degree(a);
    if(k==POW && !integer_power(b)) return 1;
    if(k==NUM) return 0;
    if(k==MUL || k==DIV) return gcd(degree(a),degree(b));
    if(k==EXP && op(a)==MUL && integer_power(left(a))) b=left(a);
    else if(k!=POW) return 1;
    return num(b)<0?-num(b):num(b);
}
static E reduce_power(E f,int d) {
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==NUM) return one();
    if(k==NEG) return reduce_power(a,d);
    if(k==MUL || k==DIV)
        return binary(k,reduce_power(a,d),reduce_power(b,d));
    if(k==EXP && op(a)==MUL && integer_power(left(a)))
        return unary(EXP,mul(integer(num(left(a))/d),right(a)));
    return k==POW && integer_power(b)?power_int(a,num(b)/d):f;
}
static void candidates(Search *s,E f) {
    tick();
    int k=op(f);
    if(k<ADD || s->count==CANDIDATES) return;
    if(generator(f) && k!=EXP) {
        E a=left(f);
        if(op(a)==ADD || op(a)==SUB) propose(s,a);
        if(k==SQRT || k==POW) candidates(s,a);
        return;
    }
    if(k==POW && !integer_power(right(f))) return;
    int d=degree(f);
    if(d>1) {
        E u=reduce_power(f,d);
        propose(s,u);
        int i=0;
        while(i<s->nroot && s->root[i]!=u) i++;
        if(i<s->nroot && s->power[i]<d) s->power[i]=d;
        else if(i==s->nroot && i<4 && depends(u,s->x)) {
            s->power[i]=d; s->root[s->nroot++]=u;
        }
    }
    if(k==EXP) return;
    if(k==MUL || k==DIV) propose(s,reduce_power(f,1));
    candidates(s,left(f));
    if(k!=NEG && k!=POW) candidates(s,right(f));
}
/* Send one atom to t and the others to small rational constants.
   A zero denominator makes this projection unusable. Raw nodes avoid
   evaluating such a quotient before checking its denominator. */
static E project(Search *s,E f) {
    int k=op(f);
    if(k==NUM) return f;
    E a=left(f),b=right(f);
    if(k==EXP && op(a)==MUL && integer_power(left(a))) {
        E p=project(s,unary(EXP,right(a)));
        return p?node(POW,p,left(a)):0;
    }
    if(f==s->active) return s->t;
    if(k==POW && !integer_power(b) && cas_exact_den(b)>1 && num(b)!=1) {
        E root=den(b)==2?node(SQRT,a,0):node(POW,a,rat(1,den(b)));
        E u=project(s,root);
        return u?node(POW,u,integer(num(b))):0;
    }
    if(f==s->x || generator(f)) {
        int i=0;
        while(i<s->natom && s->atom[i]!=f) i++;
        if(i==ATOMS) return 0;
        if(i==s->natom) s->atom[s->natom++]=f;
        return integer(i+1);
    }
    if(k<ADD || k>NEG) return 0;
    a=project(s,a);
    if(!a || (b && !(b=project(s,b)))) return 0;
    return node(k,a,b);
}
static int height(const QFrac *p) { return p->p.d>p->q.d?p->p.d:p->q.d; }
/* For nonconstant u=p/q and reduced A/B of degree m,
   A(u)/B(u) has degree m deg(u). Its reduced numerator and
   denominator are in the span of p^j q^(m-j), with a common
   constant scale. Recover both coefficient arrays over Q. */
static bool decompose(const QFrac *u,QFrac *r) {
    int d=height(u),n=height(r);
    if(!d || n%d) return false;
    int m=n/d;
    if(!m) return true;
    QPoly v;
    qp_set(&v,one());
    for(int i=0;i<m;i++) if(!qp_mul(&v,&v,&u->q)) return false;
    size_t bytes=(size_t)(n+1)*(m+2)*sizeof(E);
    if(2*bytes+512>scratch_available()) return false;
    E (*a)[m+2]=scratch_try(bytes);
    if(!a) return false;
    for(int j=0;j<=m;j++) {
        for(int i=0;i<=v.d;i++) a[i][j]=v.c[i];
        if(j<m && (!qp_div(&v,&v,&u->q) || !qp_mul(&v,&v,&u->p))) return false;
    }
    for(int k=0;k<2;k++) {
        QPoly *p=k?&r->q:&r->p;
        for(int i=0;i<=n;i++) a[i][m+1]=qp_at(p,i);
        if(exact_solve(&a[0][0],n+1,m+1,p->c)!=1) return false;
        p->d=m;
        while(p->d && isint(p->c[p->d],0)) p->d--;
    }
    return qf_reduce(r);
}
/* A cross product alone would be vacuous if a new denominator
   vanished identically after substituting related generators. Accept
   a definite even polynomial, or prove the denominator occurs in
   the original input up to a scalar and homogenizing powers. */
static bool denominator(Search *s,E u,E q,const QPoly *b,const QFrac *image) {
    if(isint(q,0)) return false;
    bool definite=num(b->c[0])>0;
    for(int i=1;i<=b->d && definite;i++)
        if(num(b->c[i])<0 || ((i&1) && !isint(b->c[i],0))) definite=false;
    if(definite) return true;
    for(int j=0;j<2;j++) {
        if(j) {
            if(op(u)!=DIV) break;
            q=mul(q,power_int(right(u),b->d));
        }
        if(identity(sub(s->d,q),s->x)) return true;
        E ratio=project(s,node(DIV,s->d,q));
        QFrac r;
        if(!ratio || !qf_read(ratio,s->t,&r) || qp_zero(&r.p)) continue;
        /* Cancellation in the recovered kernel can leave a polynomial
           cofactor in the original denominator. Prove that factor too. */
        int mem=scratch_mark();
        bool ok=decompose(image,&r);
        scratch_release(mem);
        if(ok && !r.q.d && identity(sub(s->d,mul(qp_expr(&r.p,u),q)),s->x))
            return true;
    }
    return false;
}
/* For u=a/b clear b^m on both sides before the multivariate check.
   Expanding separate fractions would replicate all the powers of b. */
static E homogeneous(const QPoly *p,E u,int m) {
    if(op(u)!=DIV) return qp_expr(p,u);
    E y=integer(0);
    for(int i=0;i<=p->d;i++) if(!isint(p->c[i],0)) {
        E a=power_int(left(u),i),b=power_int(right(u),m-i);
        y=cas_add_mul(y,p->c[i],mul(a,b));
    }
    return y;
}
/* When numerator and derivative have high degree, their product with
   the opposite denominator may exceed the polynomial buffer even
   though the reduced quotient fits. Cancel common factors first. */
static bool cancel(QPoly *a,QPoly *b) {
    if(!a->d || !b->d) return true;
    QPoly g;
    return qp_gcd(&g,a,b) && (!g.d || (qp_div(a,a,&g) && qp_div(b,b,&g)));
}
static __attribute__((noinline)) bool ratio(E h,E t,QFrac *r) {
    if(qf_read(h,t,r)) return true;
    QFrac d;
    return qf_sparse(left(h),t,r) && qf_sparse(right(h),t,&d) && !qp_zero(&d.p) &&
           cancel(&r->p,&d.p) && cancel(&r->q,&d.q) && qf_op(r,DIV,r,&d);
}
static E attempt(Search *s,E u,E du) {
    s->natom=0;
    E g=project(s,u),h=project(s,node(DIV,s->f,du));
    QFrac v,r;
    if(!g || !h || !qf_read(g,s->t,&v) || !height(&v) ||
       !ratio(h,s->t,&r) || qp_zero(&r.p)) return 0;
    int mem=scratch_mark();
    bool ok=decompose(&v,&r);
    scratch_release(mem);
    if(!ok) return 0;
    if(!denominator(s,u,qp_expr(&r.q,u),&r.q,&v)) return 0;
    E p=homogeneous(&r.p,u,height(&r)),q=homogeneous(&r.q,u,height(&r));
    if(isint(q,0) ||
       !identity(sub(node(MUL,s->f,q),node(MUL,du,p)),s->x)) return 0;
    E kernel=qf_expr(&r,s->t),y=0;
    if(height(&r)<=8) y=risch_base(kernel,s->t);
    if(!y) y=tower_search(kernel,s->t);
    return y?subst(y,s->t,u):0;
}
/* Ratios of distinct powers can introduce a divisor not present
   syntactically in the input. Only use nonzero functions: powers of
   x, exponentials, or elementary functions of nonconstant rationals. */
static bool divisor(E a,E x) {
    if(a==x || op(a)==EXP) return true;
    if(op(a)==POW && integer_power(right(a))) return divisor(left(a),x);
    if(!generator(a)) return false;
    QFrac r;
    return qf_read(left(a),x,&r) && height(&r);
}
/* Separate literal H(u) factors before projection. This also permits
   non-rational H when the remaining product equals Du. Only introduce a
   lower field when every factor of H has lost the original variable. */
static E separate(Search *s,E f,E u,E *r,bool inverse) {
    bool found=depends(f,u);
    if(found) {
        E g=subst(f,u,s->t);
        if(!depends(g,s->x)) {
            if(inverse && isint(g,0)) return 0;
            *r=node(inverse?DIV:MUL,*r,g);
            return one();
        }
    }
    int k=op(f);
    if(!found || (k!=MUL && k!=DIV)) return f;
    E a=separate(s,left(f),u,r,inverse);
    E b=separate(s,right(f),u,r,inverse^(k==DIV));
    return a && b?node(k,a,b):0;
}
static E direct(Search *s,E u,E du) {
    E h=one(),r=separate(s,s->f,u,&h,false);
    if(!r || h==one() || !identity(node(SUB,r,du),s->x)) return 0;
    bool ignored=false;
    E t=var(':');
    if(depends(s->f,t)) return 0;
    h=subst(h,s->t,t);
    E y=risch_int(h,t,&ignored);
    return y?subst(y,t,u):0;
}
static E try_argument(Search *s,E u) {
    int saved=mark();
    if(scratch_available()<4096) return 0;
    E du=diff(u,s->x);
    if(!isint(du,0) && depends(s->f,u)) {
        CasCheckpoint check_nodes=cas_checkpoint();
        int nodes=check_nodes.pool,mem=check_nodes.mem;
        E y=direct(s,u,du);
        scratch_release(mem);
        if(y) return y;
        rewind_pool(nodes);
    }
    if(s->d && !isint(du,0)) for(int j=0;j<3;j++) {
        s->active=!j?u:j==1?s->x:atom(u);
        if(!s->active) continue;
        E a=left(s->active);
        if(op(s->active)==EXP && op(a)==MUL && integer_power(left(a)))
            s->active=unary(EXP,right(a));
        CasCheckpoint check_nodes=cas_checkpoint();
        int nodes=check_nodes.pool,mem=check_nodes.mem;
        E y=attempt(s,u,du);
        scratch_release(mem);
        if(y) return y;
        rewind_pool(nodes);
    }
    rewind_pool(saved);
    return 0;
}
static E solve(Search *s) {
    int budget=scratch_available()<24576?56:82;
    if(!supported(s->f,s->x,&budget) || !atom(s->f)) return 0;
    E f=s->f;
    while(op(f)==MUL || op(f)==NEG) {
        if(op(f)==MUL && op(left(f))!=DIV) f=right(f);
        else f=left(f);
    }
    if(op(f)!=DIV) {
        if(op(s->f)!=MUL) return 0;
        candidates(s,s->f);
    } else {
        s->d=right(f);
        candidates(s,s->d);
    }
    for(int i=0;i<s->nroot;i++) for(int j=0;j<i;j++) {
        int n=gcd(s->power[j],s->power[i]);
        for(int d=2;d<=n && s->count<CANDIDATES;d++) if(!(n%d)) {
            E a=power_int(s->root[j],s->power[j]/d);
            E b=power_int(s->root[i],s->power[i]/d);
            if(d==n) {
                if(divisor(a,s->x)) propose(s,divide(b,a));
                else if(divisor(b,s->x)) propose(s,divide(a,b));
            }
            propose(s,add(a,b));
            propose(s,sub(a,b));
        }
    }
    for(int i=0;i<s->count;i++) {
        E y=try_argument(s,s->trial[i]);
        if(y) return y;
    }
    /* Expansion may hide even the relative coefficients of a sum.
       If the numerator alone is an exact derivative, try its primitive
       as another argument. tower_search does not call this module. */
    E p=left(f);
    if(s->d && s->nroot>=2 && (op(p)==ADD || op(p)==SUB) && scratch_available()>24576) {
        CasCheckpoint check_nodes=cas_checkpoint();
        int nodes=check_nodes.pool,mem=check_nodes.mem;
        E u=tower_search(p,s->x);
        scratch_release(mem);
        u=retain_expr(nodes,u);
        if(u && supported(u,s->x,&budget) && atom(u)) return try_argument(s,u);
    }
    return 0;
}
E risch_pull68(E f,E x) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Search s={.x=x,.f=f,.t=var('~')};
    E y=s.t==x || depends(f,s.t)?0:solve(&s);
    scratch_release(mem);
    return retain_expr(saved,y);
}
