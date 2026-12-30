/* Descent through an innermost real conic. With D=M^2+h, h!=0,
   t=sqrt(D)+M is never zero and gives
       2 sqrt(D)=t+h/t, 2 M=t-h/t.
   This also rationalizes a radical below other roots, logs or waves.
   Only an actual primitive is transferred from a chart whose real
   image is restricted; do not infer a global negative result from it. */
#include "qfield.h"
extern E risch_plain(E,E,bool *);
extern E risch_parts(E,E,bool *);

static E one(void) { return integer(1); }
static E two(void) { return integer(2); }
static E find(E f,E x,QFrac *q) {
    int k=op(f);
    if(k<ADD || k>ABS) return 0;
    tick();
    E a=left(f),b=right(f);
    if(k==SQRT && qf_read(a,x,q) && !q->q.d && (q->p.d==1 || q->p.d==2))
        return f;
    E y=find(a,x,q);
    return y || !b?y:find(b,x,q);
}

/* Simplify rational arguments separately. Expanding the entire
   expression before isolating its outer root loses the new generator. */
static E rewrite(E f,E t,QFrac *q) {
    int k=op(f);
    if(k<ADD || k>ABS) return f;
    tick();
    if(qf_read(f,t,q)) return qf_expr(q,t);
    E a=rewrite(left(f),t,q);
    if(!a) return 0;
    if(!right(f)) {
        if((k==SQRT || k==LOG) && op(a)==NUM && num(a)<=0) return 0;
        return unary(k,a);
    }
    E b=rewrite(right(f),t,q);
    if(!b || (k==DIV && isint(b,0)) ||
       (k==POW && isint(a,0) && op(b)==NUM && num(b)<=0)) return 0;
    return binary(k,a,b);
}
static E chart(E f,E x,E r,E t,QFrac *q,E A,E B,E H,int sign) {
    E back=r,X,Y=t,dX;
    if(!A) {
        X=divide(sub(power(t,two()),H),B);
        dX=divide(mul(two(),t),B);
    } else {
        E a=sign>0?A:neg(A),b=sign>0?B:neg(B);
        E w=divide(H,t);
        back=add(r,add(mul(a,x),b));
        X=divide(sub(sub(t,w),mul(two(),b)),mul(two(),a));
        Y=divide(add(t,w),two());
        dX=divide(add(one(),divide(H,power(t,two()))),mul(two(),a));
    }
    E g=rewrite(subst(subst(f,r,Y),x,X),t,q);
    if(!g) return 0;
    E h=mul(g,dX);
    if(!cas_branch_input(h,t,!A || num(H)>0?integer(0):0,0)) return 0;
    bool negative=false;
    E y=risch_plain(h,t,&negative);
    if(!y && !negative) y=risch_parts(h,t,&negative);
    return y?subst(y,t,back):0;
}
E risch_conic(E f,E x) {
    QFrac *q=scratch(sizeof *q);
    E r=find(f,x,q);
    if(!r) return 0;
    E t=var('%'),a=qp_at(&q->p,2),b=q->p.c[1],c=q->p.c[0];
    if(isint(a,0)) return chart(f,x,r,t,q,0,b,c,1);
    if(num(a)<0) return 0;
    E A=unary(SQRT,a);
    if(op(A)!=NUM) return 0;
    E B=divide(b,mul(two(),A)),h=cas_sub_mul(c,B,B);
    if(op(B)!=NUM || op(h)!=NUM || isint(h,0)) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E y=chart(f,x,r,t,q,A,B,h,1);
    if(y) return y;
    cas_rewind(mem,saved);
    return chart(f,x,r,t,q,A,B,h,-1);
}

/* Over a real conic Y^2=(Ax+B)^2+H, H>0, the coordinate
   t=Y+(Ax+B) is positive and tends to +infinity on the chosen ray
   (choose the sign of A accordingly). Replace x,Y simultaneously.
   Keep every denominator until its nonvanishing in Q(t) is checked. */
static E over_conic(E f,E x,E y,E X,E Y) {
    tick();
    if(f==x) return X;
    if(f==y) return Y;
    int k=op(f);
    if(k==NUM) return f;
    if(k<ADD || k>NEG) return 0;
    E a=over_conic(left(f),x,y,X,Y),b=right(f);
    if(!a || (b && !(b=over_conic(b,x,y,X,Y)))) return 0;
    return node(k,a,b);
}

static bool exact_poly(const QPoly *p) {
    for(int i=0;i<=p->d;i++) if(op(p->c[i])!=NUM) return false;
    return true;
}

static bool positive_poly(const QPoly *p) {
    if(!exact_poly(p) || qp_zero(p)) return false;
    for(int i=0;i<=p->d;i++) if(num(p->c[i])<0) return false;
    return true;
}

/* For a Laurent weight and W=sqrt(t^2-c), c>0, t>sqrt(c),
       d(t^j W) = ((j+1)t^(j+1)-jc t^(j-1)) dt/W.
   Reduce independently from zero and infinity. Only dt/W and
   dt/(t W) remain, avoiding a second expanded Euler substitution. */
static __attribute__((noinline)) E laurent(E f,E t,const QPoly *d,QFrac *q) {
    if(d->d!=2 || !isint(d->c[1],0) || num(d->c[0])>=0) return 0;
    E a=unary(SQRT,d->c[2]),c=divide(neg(d->c[0]),d->c[2]);
    if(op(a)!=NUM || op(c)!=NUM || !qf_read(f,t,q) ||
       !exact_poly(&q->p) || !exact_poly(&q->q)) return 0;
    E b=unary(SQRT,c);
    if(op(b)!=NUM) return 0;
    int m=q->q.d;
    for(int j=0;j<m;j++) if(!isint(q->q.c[j],0)) return 0;
    QPoly *p=&q->p;
    if(!qp_mul(p,p,d) || !qp_scale(p,divide(one(),a))) return 0;
    while(p->d<m) p->c[++p->d]=integer(0);
    E v=integer(0);
    for(int i=p->d;i>m;i--) {
        int j=i-m-1;
        E k=divide(p->c[i],integer(j+1));
        if(op(k)!=NUM) return 0;
        v=cas_add_mul(v,k,cas_pow_int(t,j));
        if(j) {
            E u=mul(mul(k,integer(j)),c);
            if(op(u)!=NUM || op(p->c[i-2]=add(p->c[i-2],u))!=NUM) return 0;
        }
    }
    for(int i=0;i<m-1;i++) {
        int j=m-i-1;
        E u=mul(c,integer(j));
        if(op(u)!=NUM) return 0;
        E k=divide(p->c[i],u);
        if(op(k)!=NUM) return 0;
        E e=cas_pow_int(t,j);
        v=num(k)<0?sub(v,divide(neg(k),e)):add(v,divide(k,e));
        u=mul(k,integer(j-1));
        if(op(u)!=NUM || op(p->c[i+2]=add(p->c[i+2],u))!=NUM) return 0;
    }
    E w=unary(SQRT,sub(power(t,two()),c));
    E r=add(mul(v,w),mul(p->c[m],unary(LOG,add(t,w))));
    if(!m) return r;
    E k=divide(p->c[m-1],b);
    return op(k)==NUM?cas_add_mul(r,k,unary(ATAN,divide(w,b))):0;
}

/* Homogenize after composing both inverse charts. The variable length
   arrays hold the actual coefficients in v, not a tree of powers and
   products. Check every operation, including terms that cancel later. */
static bool integral_or_rational(E a) { return op(a)==NUM || op(a)==WIDE; }

static bool dense_mul(E *a,int *n,const QPoly *p) {
    for(int i=*n+p->d;i>=0;i--) {
        tick();
        E v=integer(0);
        for(int j=i>*n?i-*n:0;j<=i && j<=p->d;j++) {
            if(isint(p->c[j],0) || isint(a[i-j],0)) continue;
            E t=mul(p->c[j],a[i-j]);
            if(!integral_or_rational(t) || !integral_or_rational(v=add(v,t))) return false;
        }
        a[i]=v;
    }
    *n+=p->d;
    return true;
}

/* Evaluate f(P/Q)*Q^(deg f+extra)*g by homogeneous Horner. */
static E *wide_poly(const E *fc,int fd,const QFrac *r,const QPoly *g,int extra,int *m) {
    int d=r->p.d>r->q.d?r->p.d:r->q.d;
    int size=fd*d+extra*r->q.d+g->d+1;
    E *a=scratch_try(size*sizeof(E));
    int mem=scratch_mark(),n=0;
    E *h=scratch_try((fd*r->q.d+1)*sizeof(E));
    if(!a || !h) return NULL;
    *m=0; a[0]=fc[fd]; h[0]=one();
    for(int i=fd-1;i>=0;i--) {
        if(!dense_mul(a,m,&r->p) || !dense_mul(h,&n,&r->q)) return NULL;
        if(isint(fc[i],0)) continue;
        while(*m<n) a[++*m]=integer(0);
        for(int j=0;j<=n;j++) {
            E t=mul(fc[i],h[j]);
            if(!integral_or_rational(t) || !integral_or_rational(a[j]=add(a[j],t))) return NULL;
        }
    }
    scratch_release(mem);
    while(extra--) if(!dense_mul(a,m,&r->q)) return NULL;
    if(!dense_mul(a,m,g)) return NULL;
    while(*m && isint(a[*m],0)) --*m;
    return a;
}

/* A branch point of x=P/Q can double a simple pole of H. Try dividing
   the transformed denominator by the non-monomial part of G's numerator
   (which contains the chart Jacobian). Only exact zero remainder permits
   cancellation. At v=0 remove common monomials separately. */
static E *cancel_chart(E *b,int *n,QPoly *a) {
    while(*n && a->d && isint(b[0],0) && isint(a->c[0],0)) {
        b++; (*n)--; a->d--;
        memmove(a->c,a->c+1,(a->d+1)*sizeof(E));
    }
    int k=0;
    while(k<a->d && isint(a->c[k],0)) k++;
    int d=a->d-k,m=*n;
    if(!d || d>m) return b;
    E *v=scratch_try((m+1)*sizeof(E));
    if(!v) return b;
    memcpy(v,b,(m+1)*sizeof(E));
    E c=a->c[a->d];
    bool monic=m>2*ROOT_DEG;
    for(int i=m-d;i>=0;i--) {
        E w=monic?v[i+d]:divide(v[i+d],c);
        if(!integral_or_rational(w)) return b;
        v[i+d]=w;
        for(int j=0;j<d;j++) if(!isint(a->c[k+j],0)) {
            E coeff=monic?divide(a->c[k+j],c):a->c[k+j];
            E z=mul(w,coeff);
            if(!integral_or_rational(z) || !integral_or_rational(v[i+j]=sub(v[i+j],z))) return b;
        }
    }
    for(int j=0;j<d;j++) if(!isint(v[j],0)) return b;
    a->d=k; a->c[k]=monic?c:one();
    *n=m-d;
    return v+d;
}

static E even_list(const E *a,int n) {
    E t=cons(a[n],0),z=integer(0);
    while(n) t=cons(a[--n],cons(z,t));
    return t;
}

/* A single high-order pole becomes a power of a low-degree
   polynomial in the composed chart, not a general polynomial of
   degree 4n. Verify (x+c)^n by (x+c)D'=nD coefficient-wise. */
static E powered_angle(const QFrac *w,const QFrac *r,const QFrac *g,int k,E u,E back) {
    int n=w->q.d,m;
    if(n<2 || g->q.d || !isint(g->q.c[0],1) || !isint(w->q.c[n],1)) return 0;
    E c=divide(w->q.c[n-1],integer(n));
    if(op(c)!=NUM) return 0;
    for(int i=n;i>=1;i--) {
        E a=mul(mul(c,integer(i)),w->q.c[i]);
        if(!integral_or_rational(a) || a!=cas_scale(n+1-i,w->q.c[i-1])) return 0;
    }
    QPoly h=r->p;
    if(!qp_addmul(&h,&r->q,0,c) || !h.d) return 0;
    E *a=wide_poly(w->p.c,w->p.d,r,&g->p,k,&m);
    if(!a || m>=n*h.d) return 0;
    if(h.d>ROOT_DEG/2 || isint(h.c[0],0) || !cas_squarefree(h.c,h.d)) return 0;
    return cas_poly_trace(even_list(h.c,h.d),back,integer(n),even_list(a,m),u);
}


/* Homogenize one base at a time. Track powers of Q separately,
   for both the numerator and denominator. The bound also protects
   the degree calculation after replacing v by u^2. */
static E chart_factors(E b,E x,const QFrac *r,QFrac *w,int64_t *total) {
    E poles=0;
    int d=r->p.d>r->q.d?r->p.d:r->q.d;
    QPoly unit;
    qp_set(&unit,one());
    /* cas_split_product builds a left-associated product. */
    while(b) {
        E h=op(b)==MUL?right(b):b,m=one();
        b=op(b)==MUL?left(b):0;
        if(op(h)==POW) { m=right(h); h=left(h); }
        if((op(m)!=WIDE && (cas_exact_den(m)!=1)) ||
           num64(m)<1 || !qf_read(h,x,w) || w->q.d || !w->p.d ||
           !exact_poly(&w->p) || w->p.d*d>ROOT_DEG/2 ||
           num64(m)>(INT64_MAX/(2*d)-*total)/w->p.d) return 0;
        *total+=num64(m)*w->p.d;
        int degree;
        E *H=wide_poly(w->p.c,w->p.d,r,&unit,0,&degree);
        if(!H || !degree) return 0;
        poles=cons(cons(m,even_list(H,degree)),poles);
    }
    return poles;
}

/* For N(x)/product H_i(x)^n_i, x=P(v)/Q(v), v=u^2,
   pull back each base once. Never expand a high power. */
static __attribute__((noinline)) E factored_angle(E weight,E x,E back,
                             const QFrac *r,QFrac *g,QFrac *w) {
    E a=one(),b=one(),rows=0;
    cas_split_product(weight,&a,&b);
    if(!r->q.d || (op(b)!=MUL && op(b)!=POW)) return 0;
    E odd=cas_odd_pole(r,g,a,b,x);
    if(odd) return odd;
    int64_t k=0,t=0;
    E poles=chart_factors(b,x,r,w,&k);
    if(!poles) return 0;
    if(!qf_read(a,x,w) || w->q.d || !exact_poly(&w->p) ||
       w->p.d*(r->p.d>r->q.d?r->p.d:r->q.d)+g->p.d>ROOT_DEG/2) {
        rows=chart_factors(a,x,r,w,&t);
        if(!rows) return 0;
        qp_set(&w->p,one());
    } else t=w->p.d;
    if(qp_zero(&w->p)) return 0;
    k-=t;
    while(k>0 && g->q.d && qp_div(&g->q,&g->q,&r->q)) --k;
    if(g->q.d) poles=cons(cons(one(),even_list(g->q.c,g->q.d)),poles);
    else if(!isint(g->q.c[0],1)) return 0;
    if(k<0) poles=cons(cons(integer64(-k),even_list(r->q.c,r->q.d)),poles);
    if(k>0) rows=cons(cons(integer64(k),even_list(r->q.c,r->q.d)),rows);
    int l;
    E *A=wide_poly(w->p.c,w->p.d,r,&g->p,0,&l);
    if(!A || !l || l>ROOT_DEG/2) return 0;
    rows=cons(cons(one(),even_list(A,l)),rows);
    return cas_grouped_trace(poles,back,rows,x);
}

/* G(v) du is the unweighted differential, v=u^2. Compose x=P(v)/Q(v)
   on the chart already certified below. For weight N(x)/H(x) cancel
   Q^(deg H-deg N) against G before expansion. A proper quotient with
   squarefree denominator has the exact partial-fraction logarithm.
   No obstruction is inferred from a failed test or an unsupported pole. */
static __attribute__((noinline)) E dense_angle(E weight,E x,E back,
                                const QFrac *r,QFrac *g,QFrac *w) {
    const E *denom=w->q.c;
    int degree;
    if(!qf_read(weight,x,w) || !exact_poly(&w->p) || !exact_poly(&w->q)) {
        if(op(weight)!=DIV || op(right(weight))==POW) return 0;
        E b=right(weight);
        degree=polynomial_order(b,x);
        /* A higher order is attempted only if the homogeneous
           coefficient tables fit. Integer arithmetic remains checked. */
        if(degree<=ROOT_DEG || degree>2*ROOT_DEG ||
           !qf_read(left(weight),x,w) || w->q.d || !exact_poly(&w->p)) return 0;
        denom=cas_dense_poly(b,x,&degree);
        for(int i=0;i<=degree;i++) if(op(denom[i])!=NUM) return 0;
    } else degree=w->q.d;
    int k=degree-w->p.d;
    if(k<0) return 0;
    while(k && r->q.d && g->q.d>=r->q.d && qp_div(&g->q,&g->q,&r->q)) k--;
    E y=denom==w->q.c?powered_angle(w,r,g,k,x,back):0;
    if(y) return y;
    int m,n;
    E *B=wide_poly(denom,degree,r,&g->q,0,&n);
    if(!B) return 0;
    /* An integral power of two at a high degree may exceed the small
       coefficient range. Rescale both sides together, exactly. */
    for(int i=0;degree<=ROOT_DEG && i<=n;i++) {
        while(op(B[i])==WIDE) {
            if(num64(B[i])%2 || !qp_scale(&g->p,rat(1,2))) return 0;
            for(int j=0;j<=n;j++) {
                B[j]=divide(B[j],two());
                if(op(B[j])!=NUM && op(B[j])!=WIDE) return 0;
            }
        }
        if(op(B[i])!=NUM) return 0;
    }
    B=cancel_chart(B,&n,&g->p);
    /* B(u^2) is squarefree iff B is squarefree and B(0) != 0. */
    if(!n || isint(B[0],0) || !cas_squarefree(B,n)) return 0;
    E *A=wide_poly(w->p.c,w->p.d,r,&g->p,k,&m);
    if(!A || n<=m) return 0;
    for(int i=0;i<=m;i++) if(!integral_or_rational(A[i])) return 0;
    return root_log_sum(even_list(A,m),even_list(B,n),back);
}

typedef struct { E weight,x,X,y,Y; } Pullback;

/* If a dense table would overflow, keep the trinomial and its
   composed chart. Remove the known Jacobian factor exactly. */
static __attribute__((noinline)) E sparse_angle(QFrac *g,const QFrac *r,
                                      QFrac *w,const Pullback *map,E back) {
    E weight=map->weight,x=map->x;
    if(op(weight)!=DIV || r->q.d!=2 || !isint(r->q.c[0],-1) ||
       !isint(r->q.c[1],0) || !isint(r->q.c[2],1) || r->p.d<1 || r->p.d>2)
        return 0;
    E a=r->p.c[1],b=r->p.d==2?r->p.c[2]:integer(0),scale;
    if(!isint(add(b,r->p.c[0]),0)) return 0;
    E den=right(weight),rows=0,h=cas_sparse_denominator(den,x,&scale);
    int64_t degree;
    E c=0;
    if(h) degree=num64(left(h));
    else if(!(rows=cas_gap_factors(den,x,&degree))) {
        /* Require the very same root and certify its image on the
           already oriented chart, including the sign of Y. */
        if(!map->Y) return 0;
        rows=cas_gap_mixed(den,x,map->y,&degree);
        if(!rows || !qf_read(map->Y,var('%'),w) ||
           w->p.d!=2 || w->q.d!=2 || !isint(w->p.c[1],0) ||
           w->p.c[0]!=w->p.c[2] || op(w->p.c[0])!=NUM ||
           memcmp(w->q.c,r->q.c,3*sizeof(E))) return 0;
        c=w->p.c[0];
    }
    E top=left(weight);
    bool pulled=!qf_read(top,x,w) || w->q.d || !exact_poly(&w->p);
    int64_t k=degree;
    if(!pulled) k-=w->p.d;
    else {
        /* A low-degree numerator may involve the same radical.
           Compose it in v and remove only certified powers of Q. */
        if(!map->Y || !contains_kind(top,SQRT)) return 0;
        E u=var('%'),f=over_conic(top,x,map->y,qf_expr(r,u),map->Y);
        if(!f || !qf_read(f,u,w) || !exact_poly(&w->p) || !exact_poly(&w->q)) return 0;
        while(w->q.d) {
            if(!qp_div(&w->q,&w->q,&r->q)) return 0;
            --k;
        }
        if(!isint(w->q.c[0],1)) return 0;
    }
    while(k>0 && g->q.d && qp_div(&g->q,&g->q,&r->q)) --k;
    if(k<0 || g->q.d || !isint(g->q.c[0],1)) return 0;
    w->q=(QPoly){.d=2,.c={one(),integer(0),one()}};
    if(!qp_div(&g->p,&g->p,&w->q)) return 0;
    if(h && !qp_scale(&g->p,scale)) return 0;
    int l;
    E *C;
    if(pulled) {
        if(!qp_mul(&w->p,&w->p,&g->p)) return 0;
        C=w->p.c; l=w->p.d;
    } else C=wide_poly(w->p.c,w->p.d,r,&g->p,0,&l);
    if(!C || l>ROOT_DEG) return 0;
    E chart=list((E[]){integer64(k),a,b,c},c?4:3);
    E P=list(C,l+1);
    if(h) {
        E y=cas_sparse_trace(P,cons(h,cons(chart,0)),back);
        if(y) return y;
        /* With C already normalized, use the matching monic H. */
        rows=cas_gap_factors(den,x,&degree);
        if(!rows) return 0;
        if(!isint(scale,1)) {
            for(int i=0;i<=l;i++) C[i]=divide(C[i],scale);
            P=list(C,l+1);
        }
    }
    return cas_gap_trace(rows,cons(integer(0),chart),P,back,x);
}

static __attribute__((noinline)) E wide_angle(QFrac *g,E z,E b,const Pullback *pull) {
    E weight=pull->weight,x=pull->x,X=pull->X;
    E u=var('%'),map=divide(mul(b,add(one(),u)),sub(one(),u));
    QFrac *r=scratch_try(2*sizeof *r);
    if(!r) return 0;
    QFrac *w=r+1;
    if(!qf_read(subst(X,z,map),u,r) || !exact_poly(&r->p) || !exact_poly(&r->q)) return 0;
    Pullback data=*pull;
    data.Y=contains_kind(weight,SQRT)?subst(data.Y,z,map):0;
    E back=unary(SQRT,divide(sub(z,b),add(z,b)));
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,base=check_saved.mem;
    QFrac *copy=scratch_try(sizeof *copy);
    if(!copy) return 0;
    *copy=*g;
    E y=dense_angle(weight,x,back,r,copy,w);
    if(y) return y;
    cas_rewind(base,saved);
    if(op(weight)==DIV && (op(right(weight))==ADD || op(right(weight))==SUB))
        return sparse_angle(g,r,w,&data,back);
    base=scratch_mark(); saved=mark();
    copy=scratch_try(sizeof *copy);
    if(!copy) return 0;
    *copy=*g;
    y=factored_angle(weight,x,back,r,copy,w);
    if(y) return y;
    cas_rewind(base,saved);
    return sparse_angle(g,r,w,&data,back);
}

/* On the already certified ray z>0 with D=a^2(z^2-b^2)>0,
   u=sqrt((z-b)/(z+b)) lies in (0,1). Unlike z+sqrt(z^2-b^2)
   this parameter is dimensionless. It has no poles on the ray,
   extends to zero at z=b and keeps the transformed weight even.
   z=b(1+u^2)/(1-u^2), sqrt(D) dz=8 a b^2 u^2 du/(1-u^2)^3.
   Reduce before integration so only genuine poles survive. */
static __attribute__((noinline)) E half_angle(E f,E z,const QPoly *d,QFrac *q,const Pullback *pull) {
    if(d->d!=2 || !isint(d->c[1],0) || num(d->c[0])>=0) return 0;
    E a=unary(SQRT,d->c[2]),c=divide(neg(d->c[0]),d->c[2]);
    if(op(a)!=NUM || op(c)!=NUM) return 0;
    E b=unary(SQRT,c);
    if(op(b)!=NUM) return 0;
    /* Write v=u^2. For each degree-k polynomial N evaluate w^k N(p/w)
       by descending homogeneous Horner. Expanding every rational
       term separately can overflow the degree table before reduction. */
    if(!qf_read(f,z,q)) return 0;
    int base=scratch_mark();
    QPoly *p=scratch_try(4*sizeof *p);
    if(!p) return 0;
    QPoly *w=p+1,*h=w+1,*r=h+1;
    *w=(QPoly){.d=1,.c={one(),integer(-1)}};
    *p=(QPoly){.d=1,.c={b,b}};
    /* Tally (1-v) powers symbolically, including the differential,
       before multiplying. A pole of the differential can be removed
       by a zero of the weight at infinity. */
    int exponent=q->q.d-q->p.d-3;
    for(int j=0;j<2;j++) {
        QPoly *v=j?&q->q:&q->p;
        qp_set(h,one()); qp_set(r,v->c[v->d]);
        for(int i=v->d-1;i>=0;i--)
            if(!qp_mul(r,r,p) || !qp_mul(h,h,w) || !qp_addmul(r,h,0,v->c[i])) return 0;
        *v=*r;
    }
    for(int i=0;i<exponent;i++) if(!qp_mul(&q->p,&q->p,w)) return 0;
    for(int i=0;i< -exponent;i++) if(!qp_mul(&q->q,&q->q,w)) return 0;
    qp_set(r,integer(0));
    if(!qp_addmul(r,&q->p,1,mul(integer(8),mul(a,c)))) return 0;
    q->p=*r;
    scratch_release(base);
    if(!qf_reduce(q)) return 0;
    if(pull) return wide_angle(q,z,b,pull);
    /* All powers are even in u. Keep v=u^2 throughout and integrate
       R(v) dv/(2 sqrt(v)) on 0<v<1 using the existing cyclic Hermite
       reduction. This halves the matrix dimension and avoids the
       large Euclidean remainders from treating R(u^2) as dense. */
    E v=var('%'),ex=rat(-1,2),back=divide(sub(z,b),add(z,b));
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    extern E risch_curve_pull(E,E,const E *,const E *,int,bool);
    E y=risch_curve_pull(divide(qf_expr(q,v),two()),v,&v,&ex,1,true);
    scratch_release(mem);
    if(y) return cas_guarded_subst(y,v,back);
    rewind_pool(saved);
    if(q->q.d>ROOT_DEG/2 || q->p.d>ROOT_DEG/2) return 0;
    extern E risch_rational_extra(E,E);
    y=risch_rational_extra(qf_expr(q,power(v,two())),v);
    return y?cas_guarded_subst(y,v,unary(SQRT,back)):0;
}

/* Isolate F(x,Y)*sqrt(G(x,Y)), Y a quadratic radical. Do not
   decompose sqrt(AB) into sqrt(A)*sqrt(B): both factors may be
   negative. Keep the multiplier rational in (x,Y), including
   1/sqrt(G)=sqrt(G)/G and general odd half-integral powers. */
static E outer(E f,E x,QFrac *q,E *g,E *factor) {
    tick();
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==SQRT || k==POW) {
        int n=1;
        if(k==POW) {
            if(op(b)!=NUM || !(num(b)%2)) return 0;
            n=num(b);
            if(den(b)==1 && op(a)==SQRT) a=left(a);
            else if(den(b)!=2) return 0;
        }
        E y=find(a,x,q);
        if(!y || q->p.d!=2) return 0;
        *g=a;
        *factor=n==1?one():node(POW,a,integer((n-1)/2));
        return y;
    }
    if(k!=MUL && k!=DIV && k!=NEG) return 0;
    E y=outer(a,x,q,g,factor);
    if(y) *factor=node(k,*factor,b);
    else if(b && (y=outer(b,x,q,g,factor))) {
        if(k==DIV) *factor=node(MUL,*factor,*g);
        *factor=node(k,a,*factor);
    }
    return y;
}

/* Weak positivity suffices for extracting |R/Q| from a square root
   on regular intervals. Exclude a sign change throughout t>0,D>0,
   not merely in the orientation near infinity. */
static bool on_ray(QPoly *p,const QPoly *d,const QPoly *ray) {
    /* Both tests imply t>a. Nonnegative Taylor coefficients at a suffice. */
    E a=ray && num(ray->c[1])<0?neg(ray->c[1]):integer(0);
    if(d->d==2 && isint(d->c[1],0) && num(d->c[0])<0) {
        E ratio=divide(neg(d->c[0]),d->c[2]);
        E b=op(ratio)==NUM?unary(SQRT,ratio):0;
        if(op(b)==NUM && (int64_t)num(b)*den(a)>(int64_t)num(a)*den(b)) a=b;
    }
    if(isint(a,0)) return false;
    while(p->d) {
        E y=p->c[p->d];
        for(int i=p->d-1;i>=0;i--) {
            y=add(mul(y,a),p->c[i]);
            if(op(y)!=NUM) return false;
        }
        if(num(y)<0 || !qp_deriv(p,p)) return false;
    }
    return num(p->c[0])>0;
}

static int chart_sign(const QPoly *p,const QPoly *d,const QPoly *bound,const QPoly *ray) {
    if(positive_poly(p)) return 1;
    if(qp_zero(p) || !exact_poly(p)) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    QPoly *a=scratch_try(2*sizeof *a);
    int ok=0;
    if(a) {
        a[0]=(QPoly){.d=1,.c={integer(0),one()}};
        a[1]=*p;
        const QPoly *v[]={bound?bound:a,a+1,d,ray};
        /* A rational endpoint may become a common polynomial factor.
           It is strictly positive in the selected half-line. */
        if(ray) while(a[1].d>=ray->d && qp_div(a+1,a+1,ray)) tick();
        if(!bound && (positive_poly(a+1) || on_ray(a+1,d,ray))) ok=1;
        else {
            a[1]=*p;
            if(bound && qp_common_interval(v,3)==0) ok=-1;
            else if(qp_scale(a+1,integer(-1)) && qp_common_interval(v,ray?4:3)==0) ok=1;
        }
    }
    cas_rewind(mem,saved);
    return ok;
}

static E oriented(E f,E x,bool reverse,E cut,bool against,bool *proved) {
    QFrac *q=scratch_try(sizeof *q);
    if(!q) return 0;
    E g,factor,r=outer(f,x,q,&g,&factor);
    if(!r || !exact_poly(&q->p) || !exact_poly(&q->q)) return 0;
    E a=num(q->p.c[2])>0?unary(SQRT,q->p.c[2]):0;
    E t=var('#'),X,Y,dx,back;
    QPoly *bound=NULL,*ray=NULL;
    E edge=0;
    if(op(a)==NUM) {
        if(reverse) a=neg(a);
        E b=divide(q->p.c[1],mul(two(),a)),h=cas_sub_mul(q->p.c[0],b,b);
        if(op(b)!=NUM || cas_exact_num(h)<=0) return 0;
        /* For rational weights, t=(Y+M)/sqrt(h) avoids large
           powers of h in intermediate Laurent coefficients. */
        E unit=unary(SQRT,h);
        if(isint(factor,1) || op(unit)!=NUM) unit=one();
        else h=one();
        E w=divide(h,t);
        Y=divide(mul(unit,add(t,w)),two());
        X=divide(sub(mul(unit,sub(t,w)),mul(two(),b)),mul(two(),a));
        dx=divide(mul(unit,add(one(),divide(h,power(t,two())))),mul(two(),a));
        back=reverse?sub(r,add(mul(neg(a),x),neg(b))):add(r,add(mul(a,x),b));
        back=divide(back,unit);
        if(against) {
            /* The opposite ray cuts the chart off at a finite t.
               In this attempt require the real sheet to begin at
               M=0 (t^2=h) and prove M(cut)>0 exactly. */
            if(op(cut)!=NUM) return 0;
            E end=add(mul(a,cut),b);
            if(cas_exact_num(end)<=0) return 0;
            edge=h;
        } else if(op(cut)==NUM) {
            /* M(x)>M(cut) since orientation follows the ray. */
            E mid=divide(mul(integer(-2),add(mul(a,cut),b)),unit);
            if(op(mid)==NUM && (ray=scratch_try(sizeof *ray)))
                *ray=(QPoly){.d=2,.c={neg(h),mid,one()}};
        }
    } else {
        /* Y^2=a(x-c)^2+b^2. A rational point (c,b) gives the
           second Euler chart t=+/- (x-c)/(Y+b), valid also for
           nonsquare or negative a. Its real image has |a|t^2<1.
           Accept only a linear last square root; no obstruction is
           inferred from the bounded chart. */
        if(against) return 0;
        a=q->p.c[2];
        E c=divide(neg(q->p.c[1]),mul(two(),a));
        E h=cas_sub_mul(q->p.c[0],a,mul(c,c));
        if(op(c)!=NUM || cas_exact_num(h)<=0) return 0;
        E b=unary(SQRT,h);
        if(op(b)!=NUM || !(bound=scratch_try(sizeof *bound))) return 0;
        *bound=(QPoly){.d=2,.c={one(),integer(0),neg(unary(ABS,a))}};
        E p=mul(a,power(t,two())),den=sub(one(),p),num=add(one(),p);
        E k=mul(integer(reverse?-2:2),b);
        X=add(c,divide(mul(k,t),den));
        Y=divide(mul(b,num),den);
        dx=divide(mul(k,num),power(den,two()));
        back=divide(reverse?sub(c,x):sub(x,c),add(r,b));
    }
    E u=over_conic(g,x,r,X,Y);
    if(!u || !qf_read(u,t,q) || !exact_poly(&q->p) || !exact_poly(&q->q)) return 0;
    QPoly R,D;
    /* sqrt(P/Q)=|R/Q| sqrt(D), P Q=R^2 D. Fix both signs
       on every regular interval in the chart with t>0,D>0. A
       positive leading coefficient gives an open real interval on
       the unbounded chart. Only that chart can return an obstruction. */
    if(!qp_mul(&D,&q->p,&q->q) || !exact_poly(&D) || num(D.c[D.d])<=0 ||
       !qp_desquare(&D,&R) || !exact_poly(&D)) return 0;
    if(edge && (D.d!=2 || !isint(D.c[1],0) ||
       !isint(cas_add_mul(D.c[0],edge,D.c[2]),0))) return 0;
    if(bound && (D.d!=1 || !isint(D.c[0],0))) return 0;
    int sign=chart_sign(&R,&D,bound,ray);
    if(sign) sign*=chart_sign(&q->q,&D,bound,ray);
    if(!sign || (sign<0 && !qp_scale(&R,integer(-1)))) return 0;
    q->p=R;
    if(!qf_reduce(q) || !exact_poly(&q->p) || !exact_poly(&q->q)) return 0;
    E coeff=mul(dx,qf_expr(q,t));
    E base=coeff;
    Pullback data={factor,x,X,r,Y};
    if(!isint(factor,1)) {
        E w=over_conic(factor,x,r,X,Y);
        if(!w || !qf_read(node(MUL,coeff,w),t,q) || !exact_poly(&q->p) ||
           !exact_poly(&q->q)) {
            if(bound || D.d!=2) return 0;
            E y=half_angle(base,t,&D,q,&data);
            return y?cas_guarded_subst(y,t,back):0;
        }
        coeff=qf_expr(q,t);
    }
    E scale=one();
    if(bound || (D.d<=2 && op(unary(SQRT,D.c[D.d]))!=NUM)) {
        scale=unary(SQRT,D.c[D.d]);
        if(!qp_scale(&D,divide(one(),D.c[D.d]))) return 0;
    }
    E v=mul(coeff,unary(SQRT,qp_expr(&D,t)));
    E y=laurent(coeff,t,&D,q);
    if(!y && D.d==2 && !bound) {
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        /* Prefer the compressed route for larger weights. Recursively
           rewriting every power of an Euler fraction can exhaust the
           SH stack long before the degree bound of either polynomial. */
        bool deep=q->p.d>6 || q->q.d>6;
        y=deep?half_angle(coeff,t,&D,q,NULL):risch_conic(v,t);
        scratch_release(mem);
        if(!y && deep && !isint(factor,1)) {
            rewind_pool(saved);
            y=half_angle(base,t,&D,q,&data);
            scratch_release(mem);
        }
        if(!y) {
            rewind_pool(saved);
            y=deep?risch_conic(v,t):half_angle(coeff,t,&D,q,NULL);
        }
        if(!y && !deep && !isint(factor,1)) y=half_angle(base,t,&D,q,&data);
    } else if(!y) y=!D.d?rational_int(v,t):D.d<=2?risch_conic(v,t):algebraic_int(v,t,proved);
    if(!y) return 0;
    y=cas_guarded_subst(y,t,back);
    return y?mul(scale,y):0;
}

E risch_conic_branch(E f,E x,E lo,E hi,bool *proved) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    if(lo && hi) return 0;
    E y=oriented(f,x,hi!=0,hi?hi:lo,false,proved);
    if(y || *proved) return y;
    cas_rewind(mem,saved);
    return oriented(f,x,!hi,hi?hi:lo,lo || hi,proved);
}
