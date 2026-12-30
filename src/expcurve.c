/* B exp(U) dx on Z^n=P(x)/Q(x), with B,U in Q(x,Z), P Q square-free.
   A simple zero or pole gives the basis 1,...,Z^(n-1)
   even over C(x). A nonconstant U has a pole, so exp(U) is
   transcendental. Trace Liouville's decomposition down to this field
   and take its exp(U) coefficient at exponential infinity. Logarithmic
   derivatives contribute nothing, hence an elementary primitive exists
   precisely when dY + Y dU = B dx has a solution in C(x,Z). */
#include "expcurve.h"
#include "wave.h"
#include "phase_bound.h"
static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool zero(E a) { return isint(a,0); }
static bool exact(E a) { return op(a)==NUM; }

/* Factor out one exponential, including a common mode in a sum.
   Keep products and divisions in the coefficient unevaluated until
   denominators have been checked on the curve. */
static E extract(E f,E *u) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    *u=z();
    if(k==EXP) { *u=a; return one(); }
    if(k<ADD || k>NEG || (k==POW && (!exact(b) || den(b)>1))) return f;
    E v,r=extract(a,u);
    if(!r) return 0;
    if(k==NEG) return node(k,r,0);
    if(k==POW) {
        *u=mul(*u,b);
        return node(k,r,b);
    }
    E s=extract(b,&v);
    if(!s) return 0;
    if(k==ADD || k==SUB) {
        if(*u!=v) return 0;
    } else *u=binary(k==DIV?SUB:ADD,*u,v);
    if(k==MUL && isint(r,1)) return s;
    if((k==MUL || k==DIV) && isint(s,1)) return r;
    return node(k,r,s);
}
static E exponent(E f) {
    if(op(f)==SQRT) return rat(1,2);
    return op(f)==POW && exact(right(f)) && den(right(f))>1?right(f):0;
}
/* The same curve may be written as x^3+1 or 1+x^3. Identify its
   polynomial before checking independence or taking the root-order lcm. */
static __attribute__((noinline)) CurveRoot *find_root(Curve *s,E rad,bool create) {
    for(int i=0;i<s->count;i++) if(s->root[i].rad==rad) return s->root+i;
    QFrac r;
    if(!qf_read(rad,s->base.x,&r) || (!r.q.d && !r.p.d)) return NULL;
    for(int i=0;i<s->count;i++) {
        const QFrac *a=s->root[i].ratio;
        if(a) {
            if(a->q.d!=r.q.d || memcmp(a->q.c,r.q.c,(r.q.d+1)*sizeof(E))) continue;
        } else if(r.q.d) continue;
        const QPoly *p=a?&a->p:&s->root[i].p;
        if(p->d==r.p.d && !memcmp(p->c,r.p.c,(p->d+1)*sizeof(E))) return s->root+i;
    }
    if(!create || s->count==(s->ops?CURVE_ROOTS:1)) return NULL;
    CurveRoot *v=s->root+s->count++;
    v->rad=rad; v->p=r.p; v->order=1;
    if(r.q.d) {
        if(!qp_mul(&v->p,&r.p,&r.q)) return NULL;
        v->ratio=scratch_try(sizeof *v->ratio);
        if(!v->ratio) return NULL;
        *v->ratio=r;
    }
    return v;
}
static bool scan(Curve *s,E f) {
    tick();
    if(f==s->base.x || exact(f)) return true;
    E r=exponent(f);
    if(r) {
        if(den(r)>ROOT_DEG) return false;
        CurveRoot *p=find_root(s,left(f),true);
        if(!p) return false;
        int a=p->order,b=den(r);
        while(b) { int d=a%b; a=b; b=d; }
        p->order=p->order/a*den(r);
        return p->order<=ROOT_DEG;
    }
    int k=op(f);
    return k>=ADD && k<=NEG && scan(s,left(f)) && (k==NEG || scan(s,right(f)));
}
static void trim(Poly *p) {
    while(p->d && zero(p->c[p->d])) p->d--;
}
int curve_product(Curve *s,int i,int j,E *coefficient) {
    int l=i+j;
    for(int t=0;t<s->count;t++) {
        CurveRoot *r=s->root+t;
        if(curve_digit(r,i)+curve_digit(r,j)>=r->order) {
            l-=r->order*r->stride;
            *coefficient=field_calc(&s->base,MUL,*coefficient,r->rad);
        }
    }
    return l;
}
static __attribute__((noinline)) bool product(Curve *s,Poly *p,const Poly *q) {
    Poly r;
    Field *k=&s->base;
    r.d=s->n-1;
    for(int i=0;i<s->n;i++) r.c[i]=z();
    for(int i=0;i<=p->d;i++) if(!zero(p->c[i]))
        for(int j=0;j<=q->d;j++) if(!zero(q->c[j])) {
            E c=field_calc(k,MUL,p->c[i],q->c[j]);
            int l=curve_product(s,i,j,&c);
            r.c[l]=field_calc(k,ADD,r.c[l],c);
        }
    trim(&r);
    *p=r;
    return !k->bad;
}
static bool quotient(Curve *s,Poly *out,const Poly *a,const Poly *b) {
    if(!s->count) {
        if(a->d || b->d || zero(b->c[0])) return false;
        out->d=0;
        out->c[0]=field_calc(&s->base,DIV,a->c[0],b->c[0]);
        return !s->base.bad;
    }
    if(!s->ops) return field_modular(&s->base,out,a,b,&s->modulus);
    int mem=scratch_mark();
    bool ok=s->ops->divide(s,out,a,b);
    scratch_release(mem);
    return ok;
}
/* Reduce at each operation. This avoids taking a single inverse of
   a large product of unrelated denominators. */
static bool value(Curve *s,E f,Poly *p) {
    tick();
    Field *k=&s->base;
    if(exact(f) || f==k->x) { p->d=0; p->c[0]=f; return true; }
    E r=exponent(f);
    if(r) {
        CurveRoot *v=find_root(s,left(f),false);
        if(!v) return false;
        int64_t m=(int64_t)num(r)*(v->order/den(r));
        if(m< -DF_MAX || m>DF_MAX) return false;
        int i=(m%v->order+v->order)%v->order;
        p->d=i*v->stride;
        for(int j=0;j<p->d;j++) p->c[j]=z();
        p->c[p->d]=field_value(k,power(v->rad,integer((m-i)/v->order)));
        return !k->bad;
    }
    int opn=op(f);
    if(!value(s,left(f),p)) return false;
    if(opn==NEG) {
        for(int i=0;i<=p->d;i++) p->c[i]=neg(p->c[i]);
        return true;
    }
    int mem=scratch_mark();
    Poly *q=scratch_try(sizeof *q);
    if(!q) return false;
    bool ok=true;
    if(opn==POW) {
        E e=right(f);
        if(!exact(e) || num(e)<-DF_MAX || num(e)>DF_MAX) return false;
        int n=num(e);
        *q=*p; p->d=0; p->c[0]=one();
        if(n<0) {
            ok=quotient(s,q,p,q);
            n=-n;
        }
        for(int i=0;i<n && ok;i++) ok=product(s,p,q);
    } else {
        E b=right(f),e=right(b);
        int count=1;
        /* A sparse divisor often becomes dense after squaring. Keep
           a power of a divisor as repeated division by its base. */
        if(s->ops && opn==DIV && op(b)==POW && exact(e) && den(e)==1 &&
           num(e)>1 && num(e)<=DF_MAX) { count=num(e); b=left(b); }
        if(!value(s,b,q)) ok=false;
        else if(opn==DIV) {
            while(count-- && ok) ok=quotient(s,p,p,q);
        } else if(opn==MUL) ok=product(s,p,q);
        else {
            while(p->d<q->d) p->c[++p->d]=z();
            for(int i=0;i<=q->d;i++) p->c[i]=field_calc(k,opn,p->c[i],q->c[i]);
            trim(p);
        }
    }
    scratch_release(mem);
    return ok && !k->bad;
}
/* A negative conclusion for an even root needs a real open interval.
   A positive leading coefficient, odd degree, or an exact positive
   sample gives a witness. Failure to find one proves nothing. */
static bool branch(const QPoly *p) {
    if(p->d%2 || num(p->c[p->d])>0) return true;
    for(int i=-4;i<=4;i++) {
        E c=z(),x=rat(i,2);
        for(int j=p->d;j>=0;j--) c=add(mul(c,x),p->c[j]);
        if(exact(c) && num(c)>0) return true;
    }
    return false;
}
/* (P Q) dlog(P/Q)=(P Q)'-2P Q'. The sign of P Q matches
   that of the radicand on every interval where it is defined. */
static bool log_num(QPoly *d,const CurveRoot *r) {
    if(!qp_deriv(d,&r->p)) return false;
    if(!r->ratio) return true;
    QPoly t;
    return qp_deriv(&t,&r->ratio->q) && qp_mul(&t,&t,&r->ratio->p) &&
           qp_addmul(d,&t,0,integer(-2));
}
static bool setup(Curve *s) {
    QPoly d,g;
    s->n=1;
    for(int i=0;i<s->count;i++) {
        CurveRoot *p=s->root+i;
        p->stride=s->n;
        s->n*=p->order;
        if(s->n>ROOT_DEG || !log_num(&d,p)) return false;
        if(!squarefree_mod(p->p.c,p->p.d) &&
           (!qp_gcd(&g,&p->p,&d) || g.d)) return false;
        E h=field_calc(&s->base,DIV,qp_expr(&d,s->base.x),qp_expr(&p->p,s->base.x));
        p->rate=field_calc(&s->base,DIV,h,integer(p->order));
        if(s->base.bad) return false;
    }
    if(!s->count) return !s->ops;
    if(s->ops) {
        if(!s->ops->check(s)) return false;
    } else {
        if(!(s->n%2) && !branch(&s->root->p)) return false;
        Poly *v=&s->modulus;
        v->d=s->n;
        v->c[0]=neg(s->root->ratio?qf_expr(s->root->ratio,s->base.x):
                    qp_expr(&s->root->p,s->base.x));
        for(int i=1;i<s->n;i++) v->c[i]=z();
        v->c[s->n]=one();
    }
    return true;
}
static bool lcm(QPoly *m,const QPoly *q) {
    if(!q->d) return true;
    QPoly g;
    return qp_gcd(&g,m,q) && qp_div(&g,q,&g) && qp_mul(m,m,&g);
}
/* At a branch point where C, the common denominator of U, has
   multiplicity t>0, ord(U)<=-n(t-1)-1. The different Z^i have
   distinct orders modulo n, so the pole cannot cancel. The bound
   for ord(Y) improves by at least n(t-1). Remove only factors at
   such branch points, which are precisely the roots of P. */
static void tighten(Curve *s,const QPoly *C) {
    QPoly t,g;
    if(!C->d || !s->H.d || !qp_deriv(&t,C) || !qp_gcd(&t,C,&t) ||
       !qp_gcd(&t,&s->H,&t)) return;
    while(t.d && qp_gcd(&g,&s->root->p,&t) && g.d) {
        if(!qp_div(&s->H,&s->H,&g) || !qp_div(&t,&t,&g)) return;
    }
}
static int weight(const Curve *s,int i) {
    int w=0;
    for(int j=0;j<s->count;j++) {
        const CurveRoot *v=s->root+j;
        int degree=v->p.d-(v->ratio?2*v->ratio->q.d:0);
        w+=curve_digit(v,i)*(s->n/v->order)*degree;
    }
    return w;
}
/* With D the common denominator of B, the denominator of Y divides
   H=gcd(D,D'). At a finite point of ramification index e above a
   zero of D of order s, ord(B dx)>=-es+e-1. At a pole of Y, dY
   dominates if U is regular and Y dU dominates otherwise, so
   ord(Y)>=-e(s-1). Project to each character by averaging over
   Z -> zeta Z. At a branch point ord(Z^i)=i<n=e, hence none of
   the rational coefficients needs more than s-1 powers either.
   At a pole of P/Q, the order of Z^i is -i instead. In either
   direction the spread of the orders is n-1, strictly less than n.
   With intersecting branch loci add floor(sum(1-1/n_j)) to s-1.

   At infinity use weights w(x)=n, w(Z)=deg P. Projection as above
   gives w(B)=max_i(n deg b_i+i deg P), the worst pole over infinity
   in these units. The same valuation argument bounds w(Y) by
   max(0,w(B)+n). If U has a unique leading term of positive weight,
   it has a pole of that weight at EVERY point over infinity, and
   Y dU dominates even for regular Y. Then w(Y)<=w(B)+n-w(U). */
static int bounds(Curve *s,const Poly *u,const Poly *b,int split,const Poly *rate,
                  int rhs) {
    int n=s->n,wu=0,wb=-(ROOT_DEG+1)*n;
    bool unique=false,nonconstant=false;
    Field *k=&s->base;
    QPoly D,t,C;
    qp_set(&D,one()); qp_set(&C,one());
    for(int i=0;i<n;i++) {
        QFrac *a=s->h+i,*v=s->b+i;
        int w;
        /* A linear combination cannot acquire a larger pole or
           denominator than the union of its formal components. */
        for(int j=0;j<rhs;j++) {
            if(!qf_read(i<=b[j].d?b[j].c[i]:z(),k->x,v) || !lcm(&D,&v->q)) return 0;
            w=(v->p.d-v->q.d)*n+weight(s,i);
            if(!qp_zero(&v->p) && w>wb) wb=w;
        }
        E c=i<=u->d?u->c[i]:z();
        if(!qf_read(c,k->x,a)) return 0;
        if(!split && !s->ops && !lcm(&C,&a->q)) qp_set(&C,one()); /* optional bound */
        w=(a->p.d-a->q.d)*n+weight(s,i);
        if(!qp_zero(&a->p) && w>=wu) { unique=w>wu; wu=w; }
        E h=field_diff(k,c);
        if(i && !zero(c)) {
            E r=z();
            for(int j=0;j<s->count;j++) {
                CurveRoot *v=s->root+j;
                E t=field_calc(k,MUL,integer(curve_digit(v,i)),v->rate);
                r=field_calc(k,ADD,r,t);
            }
            h=field_calc(k,ADD,h,field_calc(k,MUL,r,c));
        }
        if(rate && i>=split && i<=split+rate->d)
            h=field_calc(k,ADD,h,rate->c[i-split]);
        if(k->bad || !qf_read(h,k->x,a)) return 0;
        /* Two conjugate modes can only be separated if the argument
           of sin/cos is nonconstant on the curve. */
        if(i>=split && !qp_zero(&a->p)) nonconstant=true;
    }
    if(!nonconstant || !qp_deriv(&t,&D) || !qp_gcd(&s->H,&D,&t)) return 0;
    if(!s->ops) { if(!split && s->count) tighten(s,&C); }
    else if(!qp_mul(&s->H,&s->H,&s->extra)) return 0;
    int max=wb+n;
    if(unique && wu>0) max-=wu;
    else if(max<0) max=0;
    for(int i=0;i<n;i++) {
        int deg=max+n*s->H.d-weight(s,i);
        if(deg>=n*(ROOT_DEG+1)) return 0;
        s->col[i+1]=s->col[i]+(deg<0?0:1+deg/n);
    }
    s->M=D;
    if(!s->col[n]) return 2;
    if(s->ops && s->extra.d && !lcm(&s->M,&s->H)) return 0;
    for(int j=0;j<s->count;j++) if(!lcm(&s->M,&s->root[j].p)) return 0;
    for(int i=0;i<n;i++) if(!lcm(&s->M,&s->h[i].q)) return 0;
    /* Each off-diagonal product wraps a given digit at most once. */
    for(int j=0;j<s->count;j++) if(s->root[j].ratio &&
        !qp_mul(&s->M,&s->M,&s->root[j].ratio->q)) return 0;
    return 1;
}

/* Write Y=sum A_i Z^i/H with multi-indices i and h_j=[Z^j]U'.
   Column i contributes M A_i' + M (h_0+(Z^i)'/Z^i-H'/H) A_i to
   component i and M h_j A_i to i+j (multiply by P_k on wrapping).
   The right hand side is M H b_i. Reuse the fraction buffers. */
static bool coefficients(Curve *s) {
    QPoly c,t;
    QPoly *rate=scratch_try(s->count*sizeof *rate);
    if(!rate) return false;
    for(int j=0;j<s->count;j++) {
        CurveRoot *v=s->root+j;
        if(!qp_div(&t,&s->M,&v->p) || !log_num(rate+j,v) ||
           !qp_mul(rate+j,rate+j,&t) || !qp_scale(rate+j,rat(1,v->order)))
            return false;
    }
    if(!qp_div(&t,&s->M,&s->H) || !qp_deriv(&c,&s->H) ||
       !qp_mul(&c,&c,&t)) return false;
    for(int i=0;i<s->n;i++) {
        QFrac *b=s->b+i,*h=s->h+i;
        if(!qp_div(&t,&s->M,&h->q) || !qp_mul(&h->p,&h->p,&t) ||
           !qp_div(&t,&s->M,&b->q) || !qp_mul(&b->p,&b->p,&t) ||
           !qp_mul(&b->p,&b->p,&s->H)) return false;
        b->q=s->h[0].p;
        for(int j=0;j<s->count;j++)
            if(!qp_addmul(&b->q,rate+j,0,integer(curve_digit(s->root+j,i))))
                return false;
        if(!qp_addmul(&b->q,&c,0,integer(-1))) return false;
    }
    return true;
}
static const QPoly *entry(const Curve *s,int row,int col,QPoly *out) {
    if(row==col) return &s->b[row].q;
    int idx=row-col,wrap=0;
    for(int j=0;j<s->count;j++) {
        const CurveRoot *v=s->root+j;
        if(curve_digit(v,row)<curve_digit(v,col)) {
            idx+=v->stride*v->order;
            wrap|=1<<j;
        }
    }
    const QPoly *p=&s->h[idx].p;
    if(wrap && !qp_zero(p)) for(int j=0;j<s->count;j++) if(wrap&(1<<j)) {
        const QFrac *r=s->root[j].ratio;
        if(r) {
            if(!qp_div(out,p,&r->q) || !qp_mul(out,out,&r->p)) return NULL;
        } else if(!qp_mul(out,p,&s->root[j].p)) return NULL;
        p=out;
    }
    return p;
}
/* A leading or trailing equation often fixes one coefficient outright.
   Substitute it before elimination to avoid filling an almost triangular
   matrix with large fractions. Solve only the remaining columns. */
int curve_match(E *data,int rows,int cols,E *y) {
    if(cols<12) return exact_solve(data,rows,cols,y);
    bool changed=true;
    int remaining=cols;
    while(changed) {
        changed=false;
        for(int i=0;i<rows;i++) {
            E *row=data+i*(cols+1);
            int j=-1;
            for(int r=0;r<cols;r++) if(row[r] && !zero(row[r])) {
                if(j>=0) { j=-2; break; }
                j=r;
            }
            E rhs=row[cols]?row[cols]:z();
            if(j==-1 && !zero(rhs)) return 2;
            if(j<0 || y[j]) continue;
            tick();
            E t=divide(rhs,row[j]);
            if(!exact(t)) return 0;
            y[j]=t;
            remaining--; changed=true;
            for(int k=0;k<rows;k++) if(k!=i) {
                E *p=data+k*(cols+1);
                if(!p[j] || zero(p[j])) continue;
                E a=mul(t,p[j]);
                if(!exact(a) || !exact(p[cols]=sub(p[cols]?p[cols]:z(),a))) return 0;
                p[j]=0;
            }
        }
    }
    if(!remaining) return 1;
    int count=0;
    for(int i=0;i<rows;i++) {
        E *src=data+i*(cols+1),*dst=data+count*(remaining+1);
        int d=0;
        bool active=false;
        for(int j=0;j<cols;j++) if(!y[j]) {
            E a=dst[d++]=src[j];
            if(a && !zero(a)) active=true;
        }
        if(active) { dst[d]=src[cols]; count++; }
    }
    extern int curve_linear(const E *,int,int,E *);
    E *tmp=scratch_try(remaining*sizeof(E));
    if(!tmp) return 0;
    int status=remaining<=34 && scratch_available()>=32768?
               bigsolve(data,count,remaining,tmp):0;
    if(!status) status=curve_linear(data,count,remaining,tmp);
    if(status==1) {
        int k=0;
        for(int i=0;i<cols;i++) if(!y[i]) y[i]=tmp[k++];
    }
    return status;
}
/* Remove a whole P_j from a denominator when the numerator contains
   Z_j^r, leaving only Z_j^(n_j-r) in the denominator. */
static E curve_term(const Curve *s,int i,QFrac *v) {
    E a=qp_expr(&v->p,s->base.x),b=one();
    for(int j=0;j<s->count;j++) {
        const CurveRoot *u=s->root+j;
        int r=curve_digit(u,i);
        if(!r) continue;
        if(!u->ratio && qp_div(&v->q,&v->q,&u->p)) b=mul(b,power(u->rad,rat(u->order-r,u->order)));
        else a=mul(a,power(u->rad,rat(r,u->order)));
    }
    b=mul(qp_expr(&v->q,s->base.x),b);
    return divide(a,b);
}
typedef struct {
    int count;
    Poly *rhs;
    PhaseShift *shift;
} Batch;
/* Multiply each formal part of the right side by the same M H.
   This is also needed if the a priori bound permits no unknowns:
   only a provably nonzero combined right side gives a contradiction. */
static QPoly *right_parts(Curve *s,const Batch *b) {
    int n=s->n;
    QPoly *out=scratch_try(2*b->count*n*sizeof *out);
    if(!out) return NULL;
    QPoly t;
    QFrac f;
    for(int j=0;j<2*b->count;j++) {
        const Poly *p=b->rhs+j;
        for(int i=0;i<n;i++) {
            QPoly *q=out+i*2*b->count+j;
            if(i>p->d || zero(p->c[i])) { qp_set(q,z()); continue; }
            if(!qf_read(p->c[i],s->base.x,&f) || !qp_div(&t,&s->M,&f.q) ||
               !qp_mul(q,&f.p,&t) || !qp_mul(q,q,&s->H)) return NULL;
        }
    }
    return out;
}
static E system_solve(Curve *s,bool *proved,E angle,const Batch *batch) {
    int n=s->n,*c=s->col,cols=c[n],rows=0,start[ROOT_DEG];
    QPoly tmp;
    QPoly *parts=batch?right_parts(s,batch):NULL;
    int tail=batch?2*batch->count:1;
    if(batch && !parts) return 0;
    int mem=scratch_mark();
    if(cols && !coefficients(s)) return 0;
    scratch_release(mem);
    for(int i=0;i<n;i++) {
        start[i]=rows;
        int d=0;
        if(!batch) d=s->b[i].p.d;
        else for(int k=0;k<tail;k++) {
            int m=parts[i*tail+k].d;
            if(m>d) d=m;
        }
        for(int j=0;j<n;j++) if(c[j+1]>c[j]) {
            const QPoly *p=entry(s,i,j,&tmp);
            if(!p) return 0;
            int m=c[j+1]-c[j]-1;
            if(!qp_zero(p) && m+p->d>d) d=m+p->d;
            if(i==j && m && m-1+s->M.d>d) d=m-1+s->M.d;
        }
        rows+=d+1;
    }
    size_t bytes=(size_t)rows*(cols+tail)*sizeof(E);
    bool small=bytes*2+cols*12+256>scratch_available();
    if(small && (batch || rows<=cols)) return 0;
    uint8_t (*image)[cols+tail]=small?scratch_try(bytes/sizeof(E)):NULL;
    E (*a)[cols+tail]=small?NULL:scratch_try(bytes);
    E *y=batch || small?NULL:scratch_try(cols*sizeof(E));
    if(small?!image:(!a || (!batch && !y))) return 0;
    for(int i=0;i<n;i++) {
        for(int k=0;k<tail;k++) {
            QPoly *rhs=batch?parts+i*tail+k:&s->b[i].p;
            for(int j=0;j<=rhs->d;j++) {
                if(!small) a[start[i]+j][cols+k]=rhs->c[j];
                else if(!curve_residue(&image[start[i]+j][cols+k],rhs->c[j])) return 0;
            }
        }
        for(int j=0;j<n;j++) if(c[j]<c[j+1]) {
            const QPoly *p=entry(s,i,j,&tmp);
            if(!p) return 0;
            for(int r=c[j];r<c[j+1];r++) {
                int m=r-c[j],base=start[i]+m;
                if(!qp_zero(p)) for(int l=0;l<=p->d;l++) {
                    if(!small) a[base+l][r]=p->c[l];
                    else if(!curve_residue(&image[base+l][r],p->c[l])) return 0;
                }
                if(i==j && m) for(int l=0;l<=s->M.d;l++) {
                    if(small) {
                        E v=add(qp_at(p,l-1),cas_scale(m,s->M.c[l]));
                        if(!curve_residue(&image[base+l-1][r],v)) return 0;
                        continue;
                    }
                    E *v=&a[base+l-1][r],u=cas_scale(m,s->M.c[l]);
                    if(!exact(u) || !exact(*v=*v?add(*v,u):u)) return 0;
                }
            }
        }
    }
    if(small) {
        *proved=curve_full(&image[0][0],rows,cols+1);
        return 0;
    }
    if(batch) {
        *proved=phase_obstruction(&a[0][0],rows,cols,batch->count,batch->shift);
        return 0;
    }
    int status=curve_match(&a[0][0],rows,cols,y);
    if(status!=1) { *proved=status==2; return 0; }
    E ans=z(),imag=z();
    for(int i=0;i<n;i++) if(c[i+1]>c[i]) {
        QFrac *v=s->b+i;
        v->p.d=c[i+1]-c[i]-1;
        memcpy(v->p.c,y+c[i],(v->p.d+1)*sizeof(E));
        while(v->p.d && zero(v->p.c[v->p.d])) v->p.d--;
        if(qp_zero(&v->p)) continue;
        v->q=s->H;
        if(!qf_reduce(v)) return 0;
        if(angle && i>=n/2) imag=add(imag,curve_term(s,i-n/2,v));
        else ans=add(ans,curve_term(s,i,v));
    }
    return angle?add(mul(ans,unary(SIN,angle)),mul(imag,unary(COS,angle))):ans;
}

/* Take Im((P+i Q) exp(U+i V)) over the same real curve. Distinct
   exponentials of algebraic functions (modulo additive constants)
   are independent as Laurent characters: any nonconstant algebraic
   exponent has a pole, hence its exponential cannot be algebraic.
   When dV!=0 the two conjugate characters are distinct. Projecting
   Liouville's equation onto either one requires
         Y' + (U'+i V') Y = P+i Q.
   A solution over C descends to Q(i) by linear consistency. Append
   i as a constant digit only AFTER all real field and domain checks.
   It has zero weight, no branch points and i^2=-1. Pole bounds apply
   simultaneously to Y and its conjugate, hence to both components.
   No expression containing this artificial digit reaches the user. */
static bool join_imaginary(Curve *s,Poly *v,E imag) {
    Poly w;
    if(!value(s,imag,&w)) return false;
    for(int j=v->d+1;j<s->n;j++) v->c[j]=z();
    memcpy(v->c+s->n,w.c,(w.d+1)*sizeof(E));
    v->d=s->n+w.d;
    trim(v);
    return true;
}
/* Beyond the doubled basis limit, test the pole orders before adjoining
   i. A single dominant digit gives the same order at every infinity.
   If B is regular at all finite places, Y is too. Strict dominance by
   more than one x-power forces Y to vanish at every infinity. */
static bool high_order(Curve *s,const Wave *w,const Poly *u,const Poly *b,
                       const Poly *rate) {
    Poly v,c;
    if(!value(s,w->u,&v) || !value(s,w->c,&c)) return false;
    const Poly *p[]={u,&v,b,&c};
    bool lead=false,angle=rate && (rate->d || !zero(rate->c[0]));
    int wu=0,wb=-1;
    for(int j=0;j<4;j++) for(int i=0;i<=p[j]->d;i++) {
        QFrac r;
        if(!qf_read(p[j]->c[i],s->base.x,&r)) return false;
        if(qp_zero(&r.p)) continue;
        int d=(r.p.d-r.q.d)*s->n+weight(s,i);
        if(j==1 && (i || r.p.d || r.q.d)) angle=true;
        if(j<2) {
            if(d>=wu) { lead=d>wu; wu=d; }
        } else {
            if(r.q.d) return false;
            for(int k=0;k<s->count;k++)
                if(s->root[k].ratio && curve_digit(s->root+k,i)) return false;
            if(d>wb) wb=d;
        }
    }
    return lead && angle && wb>=0 && wu>wb+s->n;
}
static E solve_mode(Curve *s,E phase,const Wave *w,E angle,const Poly *rate,bool *proved) {
    Poly a,v;
    int split=0;
    if(!value(s,phase,&a) || !value(s,w->s,&v)) return 0;
    if(w->u) {
        if(s->n>ROOT_DEG/2) {
            *proved=high_order(s,w,&a,&v,rate);
            return 0;
        }
        if(!join_imaginary(s,&a,w->u) ||
           !join_imaginary(s,&v,w->c)) return 0;
        split=s->n;
        CurveRoot *t=s->root+s->count++;
        t->stride=split; t->order=2; t->rad=integer(-1); t->rate=z();
        qp_set(&t->p,t->rad);
        s->n*=2;
    }
    if(!v.d && zero(v.c[0])) return z();
    s->b=scratch_try(2*s->n*sizeof(QFrac));
    if(!s->b) return 0;
    s->h=s->b+s->n;
    int status=bounds(s,&a,&v,split,rate,1);
    if(status!=1) { *proved=status==2; return 0; }
    E y=system_solve(s,proved,angle,NULL);
    return y?mul(y,unary(EXP,phase)):0;
}
static E solve(Curve *s,E phase,const Wave *w,bool *proved) {
    return solve_mode(s,phase,w,w->u,NULL,proved);
}

/* All powers use one validated compositum. Distinct positive
   harmonics of a nonconstant algebraic angle cannot cancel in
   Liouville's equation. Recycle the whole matrix after each solve. */
static E modes(Curve *s,E phase,Wave *w,const E *a,int degree,bool *proved) {
    if(!scan(s,phase) || (w->u && !scan(s,w->u))) return 0;
    if(a) {
        for(int i=0;i<=2*degree;i++) if(!scan(s,a[i])) return 0;
    } else if(!scan(s,w->s) || (w->u && !scan(s,w->c))) return 0;
    if(s->count<(s->ops?2:1) || !setup(s)) return 0;
    if(!a) return solve(s,phase,w,proved);
    int count=s->count,n=s->n,mem=scratch_mark();
    E total=z(),angle=w->u;
    bool missing=false;
    for(int k=1;k<=degree;k++) {
        w->s=a[2*k-1]; w->c=a[2*k];
        if(zero(w->s) && zero(w->c)) continue;
        int saved=mark();
        w->u=cas_scale(k,angle);
        E term=solve(s,phase,w,proved);
        s->count=count; s->n=n;
        scratch_release(mem);
        if(*proved || s->base.bad) return 0;
        term=retain_expr(saved,term);
        if(term) total=add(total,term);
        else missing=true;
    }
    if(missing) return 0;
    if(!zero(a[0])) {
        E term;
        if(zero(phase)) {
            term=rational_int(a[0],s->base.x);
            if(!term) term=algebraic_int(a[0],s->base.x,proved);
            if(!term && !*proved) term=kummer_int(a[0],s->base.x,proved);
        } else {
            w->u=0;
            w->s=a[0];
            term=solve(s,phase,w,proved);
        }
        if(!term) return 0;
        total=add(total,term);
    }
    return total;
}

/* Split a circular phase on a radical curve into V + sum q_j log|L_j|.
   Only dV and the logarithmic differential enter the coefficient equation.
   Exact differentials have zero residues. The residues of i*q*dlog L
   are purely imaginary, so they cannot cancel a pole of positive integer
   order in dY, even after ramification. They do not change the bounds
   at infinity either. A nonzero sum of rational logarithmic differentials
   has a nonzero residue (clear denominators and take the product). */
typedef struct { E v,logs,rate; } Angle;
typedef struct { int n; E arg[5]; } Signs;
static E log_scale(E b,E *base) {
    E q=exact(b)?one():exponent(b);
    *base=exact(b)?b:left(b);
    return q && exact(*base) && num(*base)>0?q:0;
}
static bool split_angle(Curve *s,E f,E c,Angle *a,Signs *d) {
    tick();
    if(!exact(c)) return false;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E l=view_f.x,r=view_f.y;
    if(k==NEG) return split_angle(s,l,neg(c),a,d);
    if(k==ADD || k==SUB)
        return split_angle(s,l,c,a,d) && split_angle(s,r,k==ADD?c:neg(c),a,d);
    if(k==MUL && exact(l)) return split_angle(s,r,mul(c,l),a,d);
    if((k==MUL || k==DIV) && exact(r) && !zero(r))
        return split_angle(s,l,binary(k,c,r),a,d);
    if(k!=LOG) {
        if(!scan(s,f)) return false;
        a->v=cas_add_mul(a->v,c,f);
        return true;
    }
    /* Peel rational powers of positive rational constants before
       adjoining roots. This handles log(sqrt(K)*F) without adding
       an algebraic constant to a geometric Kummer basis. It preserves
       signs even in a quotient. Never split two variable factors. */
    bool absolute=op(l)==ABS;
    if(absolute) l=left(l);
    for(;;) {
        int h=op(l);
        E base,rest=0,q;
        bool divisor=false;
        if(h==MUL || h==DIV) {
            q=log_scale(left(l),&base); rest=right(l);
            if(!q) {
                q=log_scale(right(l),&base); rest=left(l);
                divisor=h==DIV;
            }
        } else q=log_scale(l,&base);
        if(!q) break;
        E weight=mul(c,divisor?neg(q):q);
        if(!exact(weight)) return false;
        if(!isint(base,1)) a->logs=cas_add_mul(a->logs,weight,node(LOG,base,0));
        if(!rest) return true;
        if(h==DIV && !divisor) c=neg(c);
        l=rest;
        f=node(LOG,absolute?node(ABS,l,0):l,0);
    }
    if(!absolute && op(l)!=SQRT) {
        int j=0;
        while(j<d->n && d->arg[j]!=l) j++;
        if(j==5) return false;
        if(j==d->n) d->arg[d->n++]=l;
    }
    if(!exact(c) || !scan(s,l)) return false;
    a->logs=cas_add_mul(a->logs,c,f);
    a->rate=add(a->rate,mul(c,node(DIV,diff(l,s->base.x),l)));
    return true;
}
/* Check signs on one common open real cell. Absolute logs need only
   a nonzero field element, which is checked by division in value(). */
static bool positive_logs(const Curve *s,Signs *d) {
    if(!d->n) return true;
    int n=0;
    const QPoly *q[5];
    for(int i=0;i<s->count;i++) if(!(s->root[i].order%2)) q[n++]=&s->root[i].p;
    for(int j=0;j<d->n;j++) {
        QFrac f;
        QPoly *p=scratch_try(sizeof *p);
        if(!p || n>=5 || !qf_read(d->arg[j],s->base.x,&f) ||
           !qp_mul(p,&f.p,&f.q)) return false;
        q[n++]=p;
    }
    return qp_common_interval(q,n)==1;
}

/* Only a rational scalar (basis digit 0) can be a constant in this
   full Kummer basis. Subtract its coefficient of x^deg(denominator)
   before interning each normalized vector. Keep the removed scalar
   separately. This also identifies (x+1)^2 and x^2+2*x modulo constants. */
typedef struct { E key,opposite,shift; } Key;
static bool identify(Curve *s,E f,Key *out,bool strip) {
    Poly v;
    if(!value(s,f,&v)) return false;
    out->shift=z();
    int first=mark();
    E direct=0,opposite=0;
    for(int i=v.d;i>=0;i--) {
        QFrac t;
        if(!qf_read(v.c[i],s->base.x,&t)) return false;
        if(strip && !i && t.p.d>=t.q.d) {
            out->shift=t.p.c[t.q.d];
            if(!qp_addmul(&t.p,&t.q,0,neg(out->shift))) return false;
        }
        if(qp_zero(&t.p) && !direct) continue;
        direct=node(LIST,qf_expr(&t,s->base.x),direct);
        if(!qp_scale(&t.p,integer(-1))) return false;
        opposite=node(LIST,qf_expr(&t,s->base.x),opposite);
    }
    out->key=direct; out->opposite=opposite;
    if(!direct && out->shift<=first) rewind_pool(first);
    return true;
}
typedef struct {
    Mode m;
    Angle a;
    Key v,u,h;
    bool ambiguous;
    uint8_t group;
} Term;
/* On a common real cell exp(k*(a-b)) is the absolute value of
   a product in the curve field after clearing rational log weights.
   Keep its positive rational value (or reciprocal), >=1. The exact
   scale and orientation do not affect multiplicative dependence.
   A zero handle means that no relation was certified. */
static E log_value(Curve *s,E a,E b,int *scale) {
    *scale=1;
    if(a==b) return one();
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E delta=sub(a,b),p=0,r=zero(delta)?one():0;
    int base=mark();
    for(int k=1;!r && !p && k<=ROOT_DEG;k++) {
        p=risch_log_product(delta,k);
        if(p) *scale=k;
        if(!p) rewind_pool(base);
    }
    if(p) {
        Poly v;
        if(value(s,p,&v) && !v.d && exact(v.c[0]) && !zero(v.c[0])) {
            E c=unary(ABS,v.c[0]);
            if(exact(c)) r=c;
        }
    }
    s->base.bad=false;
    scratch_release(mem);
    return retain_expr(saved,r);
}
static E log_ratio(Curve *s,E a,E b) {
    int scale;
    E r=log_value(s,a,b,&scale);
    return r && num(r)<den(r)?rat(den(r),num(r)):r;
}
static bool aligned(const Term *p,const Term *t,int sign) {
    return p->v.key==t->v.key && p->u.key==(sign>0?t->u.key:t->u.opposite)
        && p->h.key==(sign>0?t->h.key:t->h.opposite);
}
static bool same_offset(const Term *p,const Term *t,int sign) {
    return p->v.shift==t->v.shift && p->u.shift==(sign>0?t->u.shift:neg(t->u.shift));
}
/* Combine equal characters first, including reversed sine signs.
   Distinct constant translates have the same differential equation;
   remember this equivalence class even after a coefficient vanishes. */
static bool combine(Curve *s,Term *all,int *n,Mode m,Angle a) {
    Term t={.m=m,.a=a,.group=*n};
    if(!identify(s,m.v,&t.v,true) || !identify(s,a.v,&t.u,true) ||
       !identify(s,a.rate,&t.h,false)) return false;
    if(!t.u.key && !t.h.key && zero(t.u.shift) &&
       isint(log_ratio(s,a.logs,z()),1)) t.m.u=z();
    for(int i=0;i<*n;i++) {
        Term *p=all+i;
        for(int sign=1;sign>=-1;sign-=2) {
            if(!aligned(p,&t,sign)) continue;
            t.group=p->group;
            int first=mark();
            bool equal=same_offset(p,&t,sign) &&
                       isint(log_ratio(s,p->a.logs,sign>0?a.logs:neg(a.logs)),1);
            rewind_pool(first);
            if(equal) {
                p->m.a=add(p->m.a,m.a);
                p->m.b=binary(sign>0?ADD:SUB,p->m.b,m.b);
                return true;
            }
        }
    }
    all[(*n)++]=t;
    return true;
}
/* Subtractive Euclid on logarithms, carried out by exact division.
   Two dependent reduced rationals >1 are positive integer powers of
   one rational >1 (compare prime valuations). The exponents are <=30
   for signed 31-bit numerators. No integer factorization is needed.
   1 designates the separate, purely algebraic offset case. */
static bool common_base(E a,E b) {
    if(isint(a,1) || isint(b,1)) return a==b;
    for(int i=0;i<31;i++) {
        if(a==b) return true;
        if((int64_t)num(a)*den(b)<(int64_t)num(b)*den(a)) {
            E t=a; a=b; b=t;
        }
        a=divide(a,b);
        if(!exact(a)) break;
    }
    return false;
}
/* Each coefficient RDE is linear over the algebraic numbers. If the
   distinct constant multipliers are linearly independent over that
   field, consistency for their sum implies consistency for each term.
   The bounds can be enlarged to their union before row reduction.

   Either all relative shifts are algebraic (Lindemann-Weierstrass),
   or they are i times rational multiples of log K, K>1 rational.
   In the second case all multipliers relative to one reference are
   distinct integer powers of K^(i/N) for a common denominator N.
   Gelfond-Schneider makes this number transcendental. Pairwise
   transcendence alone would NOT suffice: test one common base for
   the entire class. Never mix these two certificates.

   For a constant angle include its own conjugate and BOTH signs of
   every other angle, including any ordinary real exponential term.
   Check every pair after exact cancellation. An unknown comparison
   disables negative conclusions for the entire class. */
static bool inactive(const Term *p) {
    return zero(p->m.a) && (zero(p->m.b) || zero(p->m.u));
}
static void check_shifts(Curve *s,Term *all,int n) {
    E base[MODES]={0};
    int saved=mark();
    for(int i=0;i<n;i++) {
        Term *t=all+i,*leader=all+t->group;
        if(inactive(t)) continue;
        E *family=base+t->group;
        for(int j=0;j<=i && !leader->ambiguous;j++) {
            Term *p=all+j;
            if(t->group!=p->group || inactive(p)) continue;
            for(int sign=1;sign>=-1;sign-=2) {
                if((j==i && (sign>0 || zero(t->m.u))) || !aligned(p,t,sign)) continue;
                int first=mark();
                bool same=same_offset(p,t,sign);
                E r=log_ratio(s,p->a.logs,j==i?z():sign>0?t->a.logs:neg(t->a.logs));
                /* Exactly one of the log and algebraic offsets must
                   differ. Keep the new log certificate confined to
                   groups with a nontrivial exponential RDE. */
                bool mode=t->v.key || t->u.key || t->h.key;
                if(!r || same==isint(r,1) || (same && !mode) ||
                   (*family && !common_base(*family,r))) {
                    leader->ambiguous=true;
                    break;
                }
                if(!*family) *family=retain_expr(first,r);
                else rewind_pool(first);
            }
        }
    }
    for(int i=0;i<n;i++) all[i].ambiguous=all[all[i].group].ambiguous;
    rewind_pool(saved);
}

static E real_term(Curve *s,const Term *t,E c,bool *proved) {
    if(zero(c)) return z();
    if(t->v.key) {
        Wave w={0,c,0};
        return solve(s,t->m.v,&w,proved);
    }
    E x=s->base.x,y=rational_int(c,x);
    if(!y) y=algebraic_int(c,x,proved);
    if(!y && !*proved) y=kummer_int(c,x,proved);
    return y?mul(y,unary(EXP,t->m.v)):0;
}
static E mixed_term(Curve *s,const Term *t,bool *proved) {
    Mode m=t->m;
    if(!t->u.key && !t->h.key) {
        if(zero(m.u)) return real_term(s,t,m.a,proved);
        /* A constant angle can arise from the difference of two
           nonconstant ones. Use its two real factors constructively. */
        E u=zero(t->a.logs)?t->u.shift:m.u;
        int mem=scratch_mark();
        bool bad=false;
        E a=real_term(s,t,m.a,&bad);
        scratch_release(mem);
        if(!a) { *proved=bad && t->v.key; return 0; }
        E b=real_term(s,t,m.b,&bad);
        if(!b) *proved=bad && t->v.key;
        return b?sub(mul(a,unary(COS,u)),mul(b,unary(SIN,u))):0;
    }
    Poly rate;
    if(!value(s,t->a.rate,&rate)) return 0;
    Wave w={t->a.v,neg(m.b),m.a};
    return solve_mode(s,m.v,&w,m.u,&rate,proved);
}
/* If independence of the constant translates is unknown, retain all
   cosine and sine weights as separate real columns of the same RDE.
   Relative phase is measured from a nonconstant angle, or from zero
   when only the real part is present. Reversing an angle conjugates
   its amplitude. A common positive exp(max gain) can be factored out. */
static bool shifted_group(Curve *s,const Term *terms,int n,const Term *ref) {
    int base=s->n;
    bool circular=ref->u.key || ref->h.key;
    if((!circular && !ref->v.key) || (circular && base>ROOT_DEG/2)) return false;
    int count=0;
    for(int i=0;i<n;i++) if(terms[i].group==ref->group && !inactive(terms+i)) {
        count++;
    }
    if(!count) return false;
    Batch b={.count=count};
    b.rhs=scratch_try(2*count*sizeof *b.rhs);
    b.shift=scratch_try(count*sizeof *b.shift);
    if(!b.rhs || !b.shift) return false;
    for(int i=0,j=0;i<n;i++) {
        const Term *t=terms+i;
        if(t->group!=ref->group || inactive(t)) continue;
        bool reverse=!aligned(ref,t,1);
        if(reverse && !aligned(ref,t,-1)) return false;
        PhaseShift *d=b.shift+j;
        d->gain=t->v.shift;
        d->angle=sub(reverse?neg(t->u.shift):t->u.shift,circular?ref->u.shift:z());
        d->ratio=log_value(s,reverse?neg(t->a.logs):t->a.logs,
                           circular?ref->a.logs:z(),&d->scale);
        if(!d->ratio || !exact(d->gain) || !exact(d->angle)) return false;
        E a=t->m.a,h=reverse?neg(t->m.b):t->m.b;
        Poly *c=b.rhs+2*j++,*q=c+1;
        if(!value(s,a,c) || !value(s,neg(h),q)) return false;
        if(circular && (!join_imaginary(s,c,h) || !join_imaginary(s,q,a))) return false;
    }
    if(!phase_normalize(b.shift,count)) return false;
    Poly u,l;
    if(!value(s,ref->m.v,&u)) return false;
    if(circular) {
        if(!value(s,ref->a.rate,&l) || !join_imaginary(s,&u,ref->a.v)) return false;
        CurveRoot *t=s->root+s->count++;
        t->stride=base; t->order=2; t->rad=integer(-1); t->rate=z();
        qp_set(&t->p,t->rad);
        s->n*=2;
    }
    s->b=scratch_try(2*s->n*sizeof(QFrac));
    if(!s->b) return false;
    s->h=s->b+s->n;
    if(!bounds(s,&u,b.rhs,circular?base:0,circular?&l:NULL,2*count)) return false;
    bool proved=false;
    system_solve(s,&proved,0,&b);
    return proved;
}
static E mixed_curves(E f,E x,const CurveOps *ops,bool *proved) {
    Series *p=curve_expand(f);
    if(!p || !p->n) return 0;
    CasCheckpoint check_pool=cas_checkpoint();
    int pool=check_pool.pool,base=check_pool.mem;
    Curve *s=scratch_try(sizeof *s+(ops?CURVE_ROOTS+1:2)*sizeof(CurveRoot));
    Angle *u=scratch_try(p->n*sizeof *u);
    Term *t=scratch_try(p->n*sizeof *t);
    if(!s || !t || !u) return 0;
    s->root=(CurveRoot *)(s+1);
    s->base.x=x;
    s->ops=ops;
    Signs d={0};
    for(int i=0;i<p->n;i++) {
        Mode m=p->t[i];
        u[i]=(Angle){z(),z(),z()};
        if(!scan(s,m.v) || !scan(s,m.a) || !scan(s,m.b) ||
           !split_angle(s,m.u,one(),u+i,&d) || !scan(s,u[i].rate)) {
            cas_rewind(base,pool);
            return ops?nested_series(x,p,proved):0;
        }
    }
    if((ops && s->count<2) || !setup(s) || !positive_logs(s,&d)) return 0;
    int k=0;
    for(int i=0;i<p->n;i++) if(!combine(s,t,&k,p->t[i],u[i])) return 0;
    check_shifts(s,t,k);
    int count=s->count,n=s->n,mem=scratch_mark();
    uint32_t tried=0;
    bool incomplete=false;
    E total=z();
    for(int j=0;j<k;j++) {
        int saved=mark();
        bool bad=false;
        E v=mixed_term(s,t+j,&bad);
        s->count=count; s->n=n;
        scratch_release(mem);
        if(s->base.bad) return 0;
        if(bad && !t[j].ambiguous) { *proved=true; return 0; }
        if(bad && !(tried&(UINT32_C(1)<<t[j].group))) {
            tried|=UINT32_C(1)<<t[j].group;
            rewind_pool(saved);
            if(shifted_group(s,t,k,t+j)) { *proved=true; return 0; }
            s->count=count; s->n=n;
            scratch_release(mem);
            if(s->base.bad) return 0;
        }
        v=retain_expr(saved,v);
        if(v) total=add(total,v);
        else incomplete=true;
    }
    return incomplete?0:total;
}
/* Rational trigonometric arguments with logarithms can also require
   the coefficient equation, even without a radical extension. */
static int features(E f) {
    tick();
    int k=op(f);
    if(k<ADD || k>ABS) return 0;
    int v=exponent(f)?1:k==EXP?2:k==COS || k==SIN || k==COSH || k==SINH?4:k==LOG?8:0;
    return v|features(left(f))|(right(f)?features(right(f)):0);
}

E curve_exp(E f,E x,bool *proved,const CurveOps *ops) {
    *proved=false;
    CasCheckpoint check_nodes=cas_checkpoint();
    int nodes=check_nodes.pool,mem=check_nodes.mem;
    E phase,b=extract(f,&phase);
    Wave w={0};
    int degree=0;
    const E *a=NULL;
    E y=0;
    if(!b) goto done;
    if(!wave_collect(b,x,&w,true)) {
        a=risch_curve_spectrum(b,&w.u,&degree);
        if(!a) goto done;
    }
    if(!w.u && zero(phase)) goto done;
    if(!w.u) w.s=b;
    Wave input=w;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,work=check_saved.mem;
    int count=(ops?CURVE_ROOTS:1)+(w.u!=0);
    Curve *s=scratch_try(sizeof *s+count*sizeof(CurveRoot));
    if(!s) goto done;
    s->base.x=x;
    s->root=(CurveRoot *)(s+1);
    s->ops=ops;
    y=modes(s,phase,&w,a,degree,proved);
    if(ops && !y && !*proved) {
        cas_rewind(work,saved);
        y=nested_mode(x,phase,&input,a,degree,proved);
    }
done:
    scratch_release(mem);
    if(!y && !*proved) {
        rewind_pool(nodes);
        int flags=features(f);
        if((flags&1) && ((flags&4) || (!b && (flags&2))))
            y=mixed_curves(f,x,ops,proved);
        scratch_release(mem);
    }
    return retain_expr(nodes,y);
}
E expcurve_int(E f,E x,bool *proved) {
    return curve_exp(f,x,proved,NULL);
}
/* Leave the shorter rational and scaled primitives to the ordinary
   tower first. This path is for logarithmic angles left over. */
E curve_log_modes(E f,E x,bool *proved) {
    int flags=features(f);
    if((flags&13)!=12) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E y=mixed_curves(f,x,NULL,proved);
    scratch_release(mem);
    return retain_expr(saved,y);
}
