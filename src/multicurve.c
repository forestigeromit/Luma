/* Kummer composita C(x,Z_1,...,Z_r), Z_i^n_i=P_i(x). The P_i may
   intersect. Accept only a full product basis, so projection onto
   its characters and the valuation bounds in expcurve.c remain valid. */
#include "expcurve.h"

typedef struct { QPoly p; unsigned mask; } Branch;
static E z(void) { return integer(0); }
static bool zero(E a) { return isint(a,0); }

/* A positive value at an exact rational point certifies strict signs
   on an open cell. Do not use rounded evaluations for this decision. */
static bool positive_at(const Curve *s,E x) {
    if(op(x)!=NUM) return false;
    for(int j=0;j<s->count;j++) if(!(s->root[j].order%2)) {
        const QPoly *p=&s->root[j].p;
        E a=p->c[p->d];
        for(int k=p->d-1;k>=0;k--) {
            a=add(mul(a,x),p->c[k]);
            if(op(a)!=NUM && op(a)!=WIDE) return false;
        }
        if(num64(a)<=0) return false;
    }
    return true;
}

/* Share exact rational-cell and Sturm-Tarski tests with risch_domain.c. */
static bool common_interval(const Curve *s) {
    const QPoly *polys[CURVE_ROOTS];
    int n=0;
    for(int j=0;j<s->count;j++) if(!(s->root[j].order%2))
        polys[n++]=&s->root[j].p;
    int status=qp_common_interval(polys,n);
    if(status>=0) return status==1;
    int saved=mark();
    n=0;
    E center[CURVE_ROOTS];
    bool good=positive_at(s,z());
    /* The mean of the roots follows translations, even for intervals
       far from zero. Pairwise midpoints cover many overlapping bounds. */
    for(int i=0;i<s->count && !good;i++) if(!(s->root[i].order%2)) {
        const QPoly *p=&s->root[i].p;
        E u=divide(neg(p->c[p->d-1]),mul(integer(p->d),p->c[p->d]));
        if(op(u)!=NUM) continue;
        good=positive_at(s,u);
        for(int j=0;j<n && !good;j++) good=positive_at(s,divide(add(u,center[j]),integer(2)));
        center[n++]=u;
    }
    rewind_pool(saved);
    for(int i=-8;i<=8 && !good;i++) {
        if(i) good=positive_at(s,rat(i,2));
        rewind_pool(saved);
    }
    return good;
}

/* A callback can record a branch identity for the next, smaller field.
   Only original handles and ordinary integers survive curve_exp's rewind. */
typedef struct {
    int saved,order,num,den,count,offset,unit;
    E target,rad[CURVE_ROOTS];
    bool obstruction;
} Hint;
typedef struct { CurveOps ops; E f; Hint *hint; } Trial;

/* If P_j=c^m * product(P_i), their real m-th roots multiply on the
   common domain. Never replace sqrt(Q^2) by Q or divide out a common
   polynomial square: either would require an extra sign partition. */
static bool reduce_root(const Curve *s,Hint *hint) {
    for(int j=0;j<s->count;j++) {
        const CurveRoot *r=s->root+j;
        if(r->rad>hint->saved) continue;
        for(unsigned m=1;m<(1u<<s->count);m++) {
            if(m&(1u<<j)) continue;
            QPoly a;
            qp_set(&a,integer(1));
            bool ok=true;
            int k=0;
            for(int i=0;i<s->count && ok;i++) if(m&(1u<<i)) {
                const CurveRoot *v=s->root+i;
                ok=v->order==r->order && v->rad<=hint->saved &&
                    qp_mul(&a,&a,&v->p);
                hint->rad[k++]=v->rad;
            }
            if(!ok || a.d!=r->p.d) continue;
            E q=divide(r->p.c[a.d],a.c[a.d]);
            if(op(q)!=NUM || (!(r->order%2) && num(q)<0) ||
               !qp_scale(&a,q) || memcmp(r->p.c,a.c,(a.d+1)*sizeof(E))) continue;
            E c=power(q,rat(1,r->order));
            if(op(c)!=NUM || power(c,integer(r->order))!=q) continue;
            hint->target=r->rad;
            hint->order=r->order;
            hint->num=num(c); hint->den=den(c);
            hint->count=k;
            return true;
        }
    }
    return false;
}

typedef struct { E c[CURVE_ROOTS]; int rational_degree; } Phase;
static __attribute__((noinline)) bool polynomial_term(E f,E x,Phase *u) {
    QFrac p;
    if(!qf_read(f,x,&p) || p.q.d) return false;
    if(p.p.d>u->rational_degree) u->rational_degree=p.p.d;
    return true;
}
static bool read_phase(const Curve *s,Phase *u,E f,E scale) {
    tick();
    if(op(scale)!=NUM) return false;
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==ADD || k==SUB)
        return read_phase(s,u,a,scale) && read_phase(s,u,b,k==SUB?neg(scale):scale);
    if(k==NEG) return read_phase(s,u,a,neg(scale));
    if(k==MUL && op(a)==NUM) return read_phase(s,u,b,mul(scale,a));
    if(k==DIV && op(b)==NUM && !zero(b)) return read_phase(s,u,a,divide(scale,b));
    if(k==SQRT || (k==POW && cas_exact_den(b)>1 && num(b)==1)) {
        for(int i=0;i<s->count;i++) if(s->root[i].rad==a &&
              s->root[i].order==(k==SQRT?2:den(b))) {
            u->c[i]=u->c[i]?add(u->c[i],scale):scale;
            return op(u->c[i])==NUM;
        }
        return false;
    }
    return polynomial_term(f,s->base.x,u);
}

/* For polynomial B and U=sum c_i*P_i^(1/m_i) plus lower polynomial
   terms, neither B nor U has finite poles. An elementary primitive
   forces dY + Y dU = B dx, so Y has no finite poles either.
   If U has order w >= deg(B)+1 at EVERY infinity, then ord(Y)>=0
   there. Hence Y is constant. But U cannot be polynomial: its radical
   part is nonzero and has trace zero (each P_i is square-free).
   This obstruction works for dependent radicals, even over constants. */
static bool dominant(const Curve *s,E f) {
    int bound=1;
    if(op(f)==MUL) {
        E b=left(f);
        if(op(b)==EXP) { b=right(f); f=left(f); } else f=right(f);
        QFrac v;
        if(op(f)!=EXP || !qf_read(b,s->base.x,&v) || v.q.d || qp_zero(&v.p)) return false;
        bound+=v.p.d;
    }
    Phase u={0};
    if(op(f)!=EXP || !read_phase(s,&u,left(f),integer(1))) return false;
    int w=0,count=0;
    for(int i=0;i<s->count;i++) if(u.c[i] && !zero(u.c[i])) {
        const CurveRoot *r=s->root+i;
        int d=r->p.d*(s->n/r->order);
        if(d>w) { w=d; count=1; }
        else if(d==w) count++;
    }
    if(w<bound*s->n || w<=u.rational_degree*s->n) return false;
    if(count==1) return true;
    /* At tied orders compare leading magnitudes exactly. Since P_i
       is square-free, tied simple radicals may share a square class.
       Holder gives (sum of r other magnitudes)^m <= r^(m-1)*sum a_i^m. */
    E total=z(),largest=z();
    int m=s->n;
    for(int i=0;i<s->count;i++) if(u.c[i] && !zero(u.c[i])) {
        const CurveRoot *r=s->root+i;
        if(r->p.d*(m/r->order)!=w) continue;
        E c=power(unary(ABS,u.c[i]),integer(m));
        E b=power(unary(ABS,r->p.c[r->p.d]),integer(m/r->order));
        E a=mul(b,c),diff=sub(a,largest);
        total=add(total,a);
        if(op(a)!=NUM || op(total)!=NUM || op(diff)!=NUM) return false;
        if(num(diff)>0) largest=a;
    }
    E rest=mul(sub(total,largest),power(integer(count-1),integer(m-1)));
    E d=sub(largest,rest);
    return cas_exact_num(d)>0;
}

/* Separate branch points by membership in square-free P_i and Q_i.
   Numerator and denominator membership carry opposite monodromy.
   No factorization over the algebraic closure is needed. Each nonempty
   intersection class occurs at most once. */
static int partition(const Curve *s,Branch *b) {
    int n=0;
    for(int i=0;i<s->count;i++) for(int pole=0;pole<=!!s->root[i].ratio;pole++) {
        const QFrac *v=s->root[i].ratio;
        QPoly p=v?(pole?v->q:v->p):s->root[i].p,g;
        int old=n;
        unsigned bit=1u<<(i+pole*CURVE_ROOTS);
        for(int j=0;j<old && p.d;j++) {
            if(!qp_gcd(&g,&b[j].p,&p)) return 0;
            if(!g.d) continue;
            if(!qp_div(&p,&p,&g)) return 0;
            if(g.d==b[j].p.d) b[j].mask|=bit;
            else {
                if(!qp_div(&b[j].p,&b[j].p,&g)) return 0;
                b[n++]=(Branch){g,b[j].mask|bit};
            }
        }
        if(p.d) b[n++]=(Branch){p,bit};
    }
    return n;
}

/* Monodromy around a branch point multiplies a monomial by
   exp(2 pi i sum e_j/n_j) over the incident generators. If no
   nontrivial monomial is fixed by all these loops, their common
   annihilator is trivial. Thus they generate the entire product
   group. This rules out dependent radicals even up to constants. */
static bool independent(Curve *s) {
    const Trial *trial=(const Trial *)s->ops;
    int saved=mark();
    /* On a failed attempt, recenter the first translated polynomial.
       This may avoid coefficient overflow both in Sturm queries and
       in the linear system. The translation is exact and invertible. */
    for(int i=0;i<s->count;i++) {
        const QPoly *p=&s->root[i].p;
        E c=divide(neg(p->c[p->d-1]),mul(integer(p->d),p->c[p->d]));
        if(op(c)!=NUM || zero(c)) continue;
        trial->hint->offset=num(c);
        trial->hint->unit=den(c);
        break;
    }
    rewind_pool(saved);
    if(!common_interval(s)) return false;
    int classes=1,sum=0;
    bool polynomial=true;
    for(int j=0;j<s->count;j++) {
        bool ratio=s->root[j].ratio!=NULL;
        polynomial&=!ratio;
        classes*=ratio?3:2;
        sum+=s->root[j].p.d;
    }
    trial->hint->obstruction=polynomial && dominant(s,trial->f);
    rewind_pool(saved);
    if(trial->hint->obstruction) return false;
    int mem=scratch_mark();
    /* At most one class per distinct sign vector, and one root per
       nonempty class. P_i and Q_i are coprime by construction. */
    Branch *b=scratch_try((sum<classes?sum:classes-1)*sizeof *b);
    int d=b?partition(s,b):0;
    if(!d) return false;
    qp_set(&s->extra,integer(1));
    for(int j=0;j<d;j++) {
        /* A basis monomial may have normalized order >=1 where
           several generators vanish. If its largest possible order
           is L, projection permits an extra floor(L) denominator
           powers, even where the differential has no pole. */
        int weight=0;
        unsigned incident=b[j].mask|(b[j].mask>>CURVE_ROOTS);
        for(int k=0;k<s->count;k++) if(incident&(1u<<k))
            weight+=s->n-s->n/s->root[k].order;
        for(;weight>=s->n;weight-=s->n)
            if(!qp_mul(&s->extra,&s->extra,&b[j].p)) return false;
    }
    for(int i=1;i<s->n;i++) {
        bool distinct=false;
        for(int j=0;j<d && !distinct;j++) {
            int residue=0;
            for(int k=0;k<s->count;k++) {
                const CurveRoot *v=s->root+k;
                int r=curve_digit(v,i)*(s->n/v->order);
                if(b[j].mask&(1u<<k)) residue+=r;
                if(b[j].mask&(1u<<(k+CURVE_ROOTS))) residue-=r;
            }
            distinct=residue%s->n!=0;
        }
        if(!distinct) {
            if(polynomial) reduce_root(s,trial->hint);
            return false;
        }
    }
    scratch_release(mem);
    return true;
}

/* Division in the compositum. Multiplication by a nonzero b permutes
   the basis for a monomial; otherwise solve b*out=a over Q(x).
   The output may alias either input, including a negative power. */
static bool quotient(Curve *s,Poly *out,const Poly *a,const Poly *b) {
    int n=s->n,terms=0,last=0;
    Field *k=&s->base;
    for(int i=0;i<=b->d;i++) if(!zero(b->c[i])) { last=i; terms++; }
    if(!terms) return false;
    E t[ROOT_DEG];
    if(terms==1) {
        for(int i=0;i<n;i++) {
            E c=b->c[last];
            int j=curve_product(s,i,last,&c);
            t[i]=j>a->d?z():field_calc(k,DIV,a->c[j],c);
        }
    } else {
        E (*m)[n+1]=scratch_try((size_t)n*(n+1)*sizeof(E));
        if(!m) return false;
        for(int j=0;j<n;j++) {
            for(int i=0;i<n;i++) {
                E c=i<=b->d?b->c[i]:z();
                int l=curve_product(s,i,j,&c);
                m[l][j]=c;
            }
            m[j][n]=j<=a->d?a->c[j]:z();
        }
        for(int j=0;j<n;j++) {
            tick();
            int pivot=j;
            while(pivot<n && zero(m[pivot][j])) pivot++;
            if(k->bad || pivot==n) return false;
            if(pivot!=j) for(int l=j;l<=n;l++) {
                E c=m[j][l]; m[j][l]=m[pivot][l]; m[pivot][l]=c;
            }
            for(int i=j+1;i<n;i++) if(!zero(m[i][j])) {
                E c=field_calc(k,DIV,m[i][j],m[j][j]);
                for(int l=j+1;l<=n;l++) if(!zero(m[j][l])) {
                    E v=field_calc(k,MUL,c,m[j][l]);
                    m[i][l]=field_calc(k,SUB,m[i][l],v);
                }
            }
        }
        for(int j=n-1;j>=0;j--) {
            E c=m[j][n];
            for(int i=j+1;i<n;i++) if(!zero(m[j][i]))
                c=field_calc(k,SUB,c,field_calc(k,MUL,m[j][i],t[i]));
            t[j]=field_calc(k,DIV,c,m[j][j]);
        }
    }
    if(k->bad) return false;
    while(n>1 && zero(t[n-1])) n--;
    out->d=n-1;
    memcpy(out->c,t,n*sizeof(E));
    return true;
}
static E rewrite(E f,const Hint *h,E replacement) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(!h->order && f==h->target) return replacement;
    if(h->order && a==h->target && (k==SQRT || (k==POW && cas_exact_den(b)>1))) {
        int d=k==SQRT?2:den(b);
        if(h->order%d==0) {
            int64_t e=(int64_t)(k==SQRT?1:num(b))*(h->order/d);
            if(e>=-DF_MAX && e<=DF_MAX) return cas_pow_int(replacement,e);
        }
    }
    if(k<ADD || k>ABS) return f;
    E x=rewrite(a,h,replacement),y=b?rewrite(b,h,replacement):0;
    return x==a && y==b?f:node(k,x,y);
}
E multicurve_exp(E f,E x,bool *proved) {
    int saved=mark();
    E y=0,back=0;
    for(int step=0;step<=CURVE_ROOTS;step++) {
        Hint h={.saved=mark()};
        const Trial trial={{independent,quotient},f,&h};
        y=curve_exp(f,x,proved,&trial.ops);
        if(y || *proved) break;
        if(h.obstruction) { *proved=true; break; }
        if(!h.target) {
            if(back || !h.offset) break;
            E c=rat(h.offset,h.unit);
            back=sub(x,c);
            /* Preserve operators so no domain constraint is simplified
               away before the next scan of the translated integrand. */
            h.target=x;
            f=rewrite(f,&h,add(x,c));
            continue;
        }
        E t=rat(h.num,h.den);
        for(int i=0;i<h.count;i++) t=mul(t,power(h.rad[i],rat(1,h.order)));
        E g=rewrite(f,&h,t);
        if(g==f) break;
        f=g;
        y=expcurve_int(f,x,proved);
        if(y || *proved) break;
    }
    if(y && back) y=subst(y,x,back);
    return retain_expr(saved,y);
}

