/* Zero-dimensional systems over Q. Build a sparse lexicographic Groebner
   basis, project one coordinate at a time, then check every original row.
   A failed fibre invalidates the *whole* candidate, never just that point. */
#include "qfield.h"

enum { VARIABLES=6, BASIS=64, SUPPORT=192 };
typedef struct { uint32_t k; E c; } Term;
typedef struct { int n; Term *t; } Sparse;
typedef struct { E root[ROOT_DEG]; int i,n; } Fibre;
typedef struct { QPoly c[3]; } Linear;
typedef struct { QPoly h; int zeros; } ChartPart;
typedef struct {
    Linear cofactors;
    union { Linear tables[7]; ChartPart parts[8]; };
} Projection;
typedef struct {
    int n,m,count,work,bits;
    uint32_t mask;
    Sparse *original;
    /* The last projection attempt needs the original rows but
       never the lexicographic pivots or their temporary remainder. */
    union {
        struct { Sparse b[BASIS]; Term tmp[SUPPORT]; };
        Projection chart;
    };
    Fibre layer[VARIABLES];
    E x[VARIABLES],row[VARIABLES];
    /* Basis reduction and root validation never overlap. */
    union { CasRoot z[ROOT_DEG]; E live[SUPPORT]; };
} Lex;
extern bool cas_power_fibre(E value,int n,E *out);
extern bool cas_solve_value(E f,CasRoot *out);

/* Pack exponents into 30 bits. The leftmost variable is the most significant. */
static int shift(Lex *s,int j) { return s->bits*(s->n-1-j); }
static bool divides(Lex *s,uint32_t a,uint32_t b) {
    for(;a;a>>=s->bits,b>>=s->bits) if((a&s->mask)>(b&s->mask)) return false;
    return true;
}
static bool insert(Sparse *p,uint32_t k,E c) {
    if(op(c)!=NUM) return false;
    if(!num(c)) return true;
    int i=0;
    while(i<p->n && p->t[i].k>k) i++;
    Term *t=p->t+i;
    if(i<p->n && t->k==k) {
        t->c=add(t->c,c);
        if(op(t->c)!=NUM) return false;
        if(!num(t->c)) memmove(t,t+1,(--p->n-i)*sizeof *t);
    } else {
        if(p->n==SUPPORT) return false;
        memmove(t+1,t,(p->n++-i)*sizeof *t);
        *t=(Term){k,c};
    }
    return true;
}
static bool expand(Lex *s,Sparse *p,E f,int j,uint32_t k) {
    if(j==s->n) return insert(p,k,f);
    if(!depends(f,s->x[j])) return expand(s,p,f,j+1,k);
    int d=polynomial_order(f,s->x[j]),mem=scratch_mark();
    if(d<0 || d>31) return false;
    E *a=cas_dense_poly(f,s->x[j],&d);
    if(d>31) return false;
    for(int i=0;i<=d;i++) if(!isint(a[i],0) &&
        !expand(s,p,a[i],j+1,k|((uint32_t)i<<shift(s,j)))) return false;
    scratch_release(mem);
    return true;
}
static bool copy(Sparse *q,const Sparse *p) {
    q->n=p->n;
    if(!p->n) return true;
    size_t bytes=p->n*sizeof(Term);
    q->t=scratch_try(bytes);
    if(!q->t) return false;
    memcpy(q->t,p->t,bytes);
    return true;
}
static bool accumulate(Lex *s,Sparse *p,const Sparse *q,uint32_t k,E c) {
    tick();
    if((s->work+=q->n)>80000) return false;
    for(int i=0;i<q->n;i++) {
        uint32_t a=q->t[i].k;
        if(!divides(s,a,0x3fffffffu-k) ||
           !insert(p,a+k,mul(c,q->t[i].c))) return false;
    }
    return true;
}
/* Only the current remainder can use handles created during
   division. All pivots and original equations precede saved.
   Reclaim discarded products without narrowing any coefficients. */
static void keep(Lex *s,Sparse *p,int saved) {
    if(mark()-saved<=p->n+64) return;
    for(int j=0;j<p->n;j++) s->live[j]=p->t[j].c;
    cas_retain_many(saved,s->live,p->n);
    for(int j=0;j<p->n;j++) p->t[j].c=s->live[j];
}
/* Full division by monic pivots. Earlier terms cannot be reintroduced. */
static bool normal(Lex *s,Sparse *p,int i,int saved) {
    while(i<p->n) {
        int j=s->count;
        Term t=p->t[i];
        while(j && (!s->b[j-1].n || !divides(s,s->b[j-1].t->k,t.k))) j--;
        if(!j) { i++; continue; }
        Sparse *q=s->b+j-1;
        if(!accumulate(s,p,q,t.k-q->t->k,neg(t.c))) return false;
        keep(s,p,saved);
    }
    return true;
}
static bool reduce(Lex *s,Sparse *p,int saved) {
    if(!normal(s,p,0,saved)) return false;
    if(!p->n) return true;
    if(!p->t->k) return fail("No solution");
    E lead=p->t->c;
    for(int i=0;i<p->n;i++) {
        E c=divide(p->t[i].c,lead);
        if(op(c)!=NUM) return false;
        p->t[i].c=c;
    }
    keep(s,p,saved);
    return s->count<BASIS && copy(&s->b[s->count++],p);
}
static bool basis(Lex *s,E *eq,bool forms) {
    Sparse p={0,s->tmp};
    s->original=scratch_try(s->m*sizeof(Sparse));
    if(!s->original) return false;
    for(int i=0;i<s->m;i++) {
        p.n=0;
        E f=eq[i];
        while(op(f)==POW && cas_exact_den(right(f))==1 &&
              num(right(f))>0) f=left(f);
        if(!expand(s,&p,f,0,0) || !copy(s->original+i,&p) ||
           (!forms && !reduce(s,&p,mark()))) return false;
    }
    if(forms) return true;
    /* Buchberger's product criterion discards relatively prime pivots.
       New remainders append all their pairs to the same loop. */
    for(int j=1;j<s->count;j++) for(int i=0;i<j;i++) {
        Sparse *a=s->b+i,*b=s->b+j;
        uint32_t u=a->t->k,v=b->t->k,k=0;
        bool overlap=false;
        for(int h=0;h<s->bits*s->n;h+=s->bits) {
            uint32_t x=(u>>h)&s->mask,y=(v>>h)&s->mask;
            if(x && y) overlap=true;
            k|=(x>y?x:y)<<h;
        }
        if(!overlap) continue;
        /* Chain criterion. For h<i<j both (h,i) and (h,j) have
           already been reduced, including any new remainder. */
        int h=0;
        while(h<i && !divides(s,s->b[h].t->k,k)) h++;
        if(h<i) continue;
        int save=mark();
        p.n=0;
        if(!accumulate(s,&p,a,k-u,integer(1)) ||
           !accumulate(s,&p,b,k-v,integer(-1)) || !reduce(s,&p,save)) return false;
        if(!p.n) rewind_pool(save);
    }
    /* Remove redundant leading monomials. A pure power of each variable
       in the initial ideal is equivalent to a finite complex variety. */
    unsigned pure=0;
    for(int i=0;i<s->count;i++) {
        uint32_t k=s->b[i].t->k;
        for(int j=0;j<s->count;j++) if(j!=i && divides(s,s->b[j].t->k,k))
            s->b[i].n=0;
        for(int j=0;j<s->n;j++) if(!(k&~(s->mask<<shift(s,j)))) pure|=1u<<j;
    }
    if(pure!=(1u<<s->n)-1) return fail("Free solution branch");
    /* Interreduce tails first to avoid evaluating powers that are
       already determined by the projection, e.g. y^2=1/2. */
    for(int i=s->count-1;i>=0;i--) if(s->b[i].n>1) {
        p.n=s->b[i].n;
        memcpy(p.t,s->b[i].t,p.n*sizeof(Term));
        if(!normal(s,&p,1,mark())) return false;
        if(p.n>s->b[i].n) {
            if(!copy(s->b+i,&p)) return false;
        } else {
            s->b[i].n=p.n;
            memcpy(s->b[i].t,p.t,p.n*sizeof(Term));
        }
    }
    return true;
}
static bool exact(const QPoly *p) {
    for(int i=0;i<=p->d;i++) if(op(p->c[i])!=NUM) return false;
    return true;
}
/* Return a rational square only when certified from the expression.
   This also proves nonvanishing of radical linear coefficients, without
   branching on the floating point value of a nearly zero pivot. */
static E rational_square(E x) {
    int k=op(x);
    if(k==NUM) return mul(x,x);
    if(k==IMAG) return integer(-1);
    if(k==NEG) return rational_square(left(x));
    if(k==SQRT && op(left(x))==NUM) return left(x);
    if(k!=MUL && k!=DIV) return 0;
    E a=rational_square(left(x));
    if(!a || op(a)!=NUM) return 0;
    E b=rational_square(right(x));
    if(!b || op(b)!=NUM || (k==DIV && !num(b))) return 0;
    return k==MUL?mul(a,b):divide(a,b);
}
static E factor_power(E x,int r) {
    if(r==1) return x;
    E a=rational_square(x);
    if(!a || op(a)!=NUM) return cas_pow_int(x,r);
    E b=power(a,integer(r/2));
    return r%2?mul(x,b):b;
}
static bool distinct_roots(Lex *s,const Fibre *f) {
    for(int i=0;i<f->n;i++) {
        CasRoot a;
        if(!cas_solve_value(f->root[i],&a) || !isfinite(a.x) || !isfinite(a.y))
            return false;
        for(int k=0;k<i;k++) {
            CasRoot b=s->z[k];
            if(hypot(a.x-b.x,a.y-b.y)<=1e-10*(hypot(a.x,a.y)+hypot(b.x,b.y)))
                return false;
        }
        s->z[i]=a;
    }
    return true;
}
static bool roots(Lex *s,int j,QPoly *poly) {
    QPoly g=*poly,q;
    if(exact(&g)) {
        if(g.d>1 && !squarefree_mod(g.c,g.d)) {
            QPoly r;
            if(!qp_deriv(&q,&g) || !qp_gcd(&r,&g,&q) || !qp_div(&g,&g,&r))
                return false;
        }
    } else if(!isint(g.c[g.d],1)) return false;
    Fibre *f=s->layer+j;
    if(g.d>2 && !exact(&g)) {
        for(int i=1;i<g.d;i++) if(!isint(g.c[i],0)) return false;
        int space=scratch_mark();
        if(!cas_power_fibre(neg(g.c[0]),g.d,f->root)) return false;
        scratch_release(space);
        f->n=g.d;
    } else f->n=poly_roots(g.c,g.d,f->root);
    if(f->n!=g.d) return false;
    return distinct_roots(s,f);
}
/* Lex elimination gives the ideal of each suffix. Finite projections
   are closed, so each suffix extends. If several equations survive, use
   an exact gcd, never a tolerance to discard approximate common roots. */
static bool fibre(Lex *s,int j) {
    int h=shift(s,j);
    QPoly g,q;
    bool uncertain=false;
    qp_set(&g,integer(0));
    for(int i=0;i<s->count;i++) {
        Sparse p=s->b[i];
        if(!p.n) continue;
        uint32_t d=p.t->k>>h;
        if(!d || d>s->mask) continue;
        if(d>ROOT_DEG) return false;
        q.d=d;
        for(int k=0;k<=q.d;k++) q.c[k]=integer(0);
        for(int k=0;k<p.n;k++) {
            Term t=p.t[k];
            E c=t.c;
            for(int l=j+1;l<s->n;l++) {
                int r=(t.k>>shift(s,l))&s->mask;
                if(r) c=mul(c,factor_power(s->row[l],r));
            }
            int e=t.k>>h;
            q.c[e]=add(q.c[e],c);
        }
        while(q.d && isint(q.c[q.d],0)) q.d--;
        if(qp_zero(&q)) continue;
        if(q.d==1) {
            E a=rational_square(q.c[1]);
            if(a && op(a)==NUM && num(a)) {
                /* The suffix extends, and this equation fixes its only
                   possible extension in the next coordinate. */
                q.c[0]=mul(divide(q.c[0],a),q.c[1]);
                q.c[1]=integer(1);
                g=q;
                uncertain=false;
                break;
            }
        }
        if(qp_zero(&g)) g=q;
        else if(!exact(&g) || !exact(&q) || !qp_gcd(&g,&g,&q)) uncertain=true;
    }
    if(uncertain || !g.d) return false;
    return roots(s,j,&g);
}
static bool residual(Lex *s) {
    for(int i=0;i<s->n;i++)
        if(!cas_solve_value(s->row[i],s->z+i)) return false;
    for(int i=0;i<s->m;i++) {
        Sparse p=s->original[i];
        double x=0,y=0,scale=0;
        for(int k=0;k<p.n;k++) {
            tick();
            Term t=p.t[k];
            double a=scalar(t.c),b=0;
            for(int j=0;j<s->n;j++) {
                CasRoot z=s->z[j];
                int r=(t.k>>shift(s,j))&s->mask;
                while(r--) {
                    double v=a*z.x-b*z.y;
                    b=a*z.y+b*z.x;
                    a=v;
                }
            }
            x+=a; y+=b; scale+=hypot(a,b);
        }
        if(!isfinite(scale) || !(hypot(x,y)<=2e-8*scale)) return false;
    }
    return true;
}
static E points(Lex *s) {
    E rows=0;
    for(int j=s->n-1;j<s->n;) {
        if(j<0) {
            if(!residual(s)) return 0;
            rows=cons(list(s->row,s->n),rows);
            j++;
            continue;
        }
        Fibre *f=s->layer+j;
        if(!f->n && !fibre(s,j)) return 0;
        if(f->i==f->n) { f->i=f->n=0; j++; continue; }
        s->row[j]=f->root[f->i++];
        j--;
    }
    return rows;
}
/* A second exact elimination route for dense systems. Seek invertible
   constant matrices W,V such that (WF)_i = p_i((Vx)_i). The search
   for W is heuristic. Certification of the two matrices and of every
   polynomial identity below is over Q, not a numerical fit. */
static E coefficient(const Sparse *f,uint32_t k) {
    int a=0,b=f->n;
    while(a<b) {
        int m=(a+b)/2;
        if(f->t[m].k>k) a=m+1;
        else b=m;
    }
    return a<f->n && f->t[a].k==k?f->t[a].c:integer(0);
}
static bool direction(Lex *s,const Sparse *f,E *v,QPoly *p) {
    if(!f->n || !f->t[0].k) return false;
    uint32_t u=f->t[0].k;
    int h=0;
    while(u>s->mask) { u>>=s->bits; h+=s->bits; }
    if(u>ROOT_DEG || f->t[0].k!=(u<<h)) return false;
    E lead=mul(f->t[0].c,integer(u));
    if(op(lead)!=NUM) return false;
    p->d=u;
    for(int i=0;i<=p->d;i++) p->c[i]=integer(0);
    int count=0;
    for(int i=0;i<f->n;i++) {
        Term t=f->t[i];
        if(!(t.k&~(s->mask<<h))) p->c[t.k>>h]=t.c;
        if((t.k>>h)&s->mask) count++;
    }
    /* Normalize the first nonzero component of v to one. Then
       d_j f = v_j d_h f for all j iff f is a polynomial in v.x.
       Equal support sizes also check for missing monomials. */
    for(int j=0;j<s->n;j++) {
        int a=shift(s,j);
        v[j]=a==h?integer(1):divide(coefficient(f,((u-1)<<h)+(1u<<a)),lead);
        if(op(v[j])!=NUM) return false;
        int terms=0;
        for(int i=0;i<f->n;i++) {
            Term t=f->t[i];
            int r=(t.k>>a)&s->mask;
            if(!r) continue;
            uint32_t k=t.k-(1u<<a);
            int m=(k>>h)&s->mask;
            if((uint32_t)m==s->mask) return false;
            E left=mul(t.c,integer(r)),right=mul(integer(m+1),coefficient(f,k+(1u<<h)));
            if(op(left)!=NUM || op(right)!=NUM || left!=mul(right,v[j])) return false;
            terms++;
        }
        if(terms!=(num(v[j])?count:0)) return false;
    }
    return true;
}
static bool matrix_product(int n,E *out,const E *a,const E *b) {
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
        E t=integer(0);
        for(int k=0;k<n;k++) {
            E u=mul(a[i*n+k],b[k*n+j]);
            if(op(u)!=NUM || op(t=add(t,u))!=NUM) return false;
        }
        out[i*n+j]=t;
    }
    return true;
}
static E *inverse(int n,const E *a) {
    E *b=scratch(n*n*sizeof(E));
    int space=scratch_mark();
    E *m=scratch(2*n*n*sizeof(E));
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
        m[2*i*n+j]=a[i*n+j];
        m[(2*i+1)*n+j]=integer(i==j);
    }
    if(mat_rref(m,n,2*n)!=n) return NULL;
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
        E t=m[(2*i+1)*n+j];
        if(op(t)!=NUM) return NULL;
        b[i*n+j]=t;
    }
    if(!matrix_product(n,m,b,a)) return NULL;
    for(int i=0;i<n*n;i++) if(!isint(m[i],i/n==i%n)) return NULL;
    scratch_release(space);
    return b;
}
static E separated(Lex *s,const E *w) {
    int n=s->n,total=1;
    E *v=scratch(n*n*sizeof(E));
    if(w && !inverse(n,w)) return 0;
    for(int i=0;i<n;i++) {
        Sparse f={0,s->tmp};
        if(!w) f=s->original[i];
        else for(int j=0;j<n;j++)
            if(!accumulate(s,&f,s->original+j,0,w[i*n+j])) return 0;
        QPoly p;
        if(!direction(s,&f,v+i*n,&p) || !roots(s,i,&p)) return 0;
        if(total>(CAS_OUTPUT-2)/(2*n+2)/s->layer[i].n) return 0;
        total*=s->layer[i].n;
    }
    E *b=inverse(n,v),rows=0;
    if(!b) return 0;
    for(int j=0;j<total;j++) {
        for(int i=0;i<n;i++) {
            E t=integer(0);
            int l=j;
            for(int k=0;k<n;k++) {
                Fibre *f=s->layer+k;
                t=cas_add_mul(t,b[i*n+k],f->root[l%f->n]);
                l/=f->n;
            }
            s->row[i]=t;
        }
        if(!residual(s)) return 0;
        rows=cons(list(s->row,n),rows);
    }
    return rows;
}
/* If WF(x)=p(Vx), the coefficient matrices J_k of the Jacobian are
   W^-1 diag([x^k]p_i'(v_i.x)) V. Thus every pair of linear combinations
   A,B has B A^-1 = W^-1 D W when A is invertible. Distinct rational
   eigenvalues reveal the rows of W. Small deterministic weights keep
   coefficients in range. Degeneracies simply discard this pencil. */
static int weight(uint32_t k,unsigned seed) {
    uint32_t x=(k+seed)*2654435761u;
    return (int)(((x^(x>>16))*2246822519u)>>30)-1;
}
static E *pencil(Lex *s,unsigned seed) {
    int n=s->n,bytes=n*n*sizeof(E);
    E *w=scratch(bytes);
    int space=scratch_mark();
    E *a=scratch(bytes),*b=scratch(bytes),*h=scratch(bytes);
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
        int e=shift(s,j);
        E p=integer(0),q=integer(0);
        Sparse f=s->original[i];
        for(int k=0;k<f.n;k++) {
            Term t=f.t[k];
            int r=(t.k>>e)&s->mask;
            if(!r) continue;
            uint32_t u=t.k-(1u<<e);
            p=add(p,mul(t.c,integer(r*weight(u,seed))));
            q=add(q,mul(t.c,integer(r*weight(u,seed+1))));
        }
        if(op(p)!=NUM || op(q)!=NUM) return NULL;
        a[i*n+j]=p;
        b[i*n+j]=q;
    }
    /* det(B-tA) by expanding successive rows on subsets of columns.
       No inverted matrix powers and no generic algebraic eigenvectors. */
    int width=n+1,last=(1<<n)-1;
    E *det=scratch((last+1)*width*sizeof(E));
    det[0]=integer(1);
    for(int mask=1;mask<=last;mask++) {
        int count=0;
        for(int j=0;j<n;j++) if(mask&(1<<j)) count++;
        E *row=det+mask*width;
        for(int j=0;j<=count;j++) row[j]=integer(0);
        bool minus=false;
        for(int j=n-1;j>=0;j--) if(mask&(1<<j)) {
            E *prev=det+(mask^(1<<j))*width;
            int l=(count-1)*n+j;
            E u=minus?neg(b[l]):b[l],v=minus?a[l]:neg(a[l]);
            minus=!minus;
            for(int k=0;k<count;k++) {
                row[k]=cas_add_mul(row[k],u,prev[k]);
                row[k+1]=cas_add_mul(row[k+1],v,prev[k]);
            }
        }
    }
    E *c=det+last*width,r[VARIABLES];
    if(isint(c[n],0) || (op(c[n])!=NUM && op(c[n])!=WIDE)) return NULL;
    for(int j=0;j<=n;j++)
        if(op(c[j]=divide(c[j],c[n]))!=NUM) return NULL;
    if(!squarefree_mod(c,n) || poly_roots(c,n,r)!=n) return NULL;
    for(int k=0;k<n;k++) {
        if(op(r[k])!=NUM) return NULL;
        for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
            int l=j*n+i;
            h[i*n+j]=sub(mul(b[l],integer(den(r[k]))),mul(a[l],integer(num(r[k]))));
        }
        if(mat_rref(h,n,n)!=n-1) return NULL;
        int freecol=0;
        while(freecol<n-1 && isint(h[freecol*(n+1)],1)) freecol++;
        for(int i=0;i<n;i++) {
            E u=i==freecol?integer(1):neg(h[(i-(i>freecol))*n+freecol]);
            if(op(u)!=NUM) return NULL;
            w[k*n+i]=u;
        }
    }
    scratch_release(space);
    return w;
}
/* Elementary symmetric polynomials e_i plus power sums p_2,p_3.
   Newton's identities replace the power sums. Every solution in the
   e_i is realized over C by all permutations of the roots of its monic
   polynomial, so the transformation preserves finite and free loci. */
static E symmetric_equation(Lex *s,Sparse f) {
    E c[VARIABLES+3]={0};
    int counts[VARIABLES+3]={0};
    for(int k=0;k<f.n;k++) {
        Term t=f.t[k];
        int degree=0,used=0;
        for(int j=0;j<s->n;j++) {
            int e=(t.k>>shift(s,j))&s->mask;
            degree+=e;
            used+=e!=0;
        }
        int h=degree==used?degree:used==1 && degree<=3?VARIABLES+degree-1:-1;
        if(h<0 || (c[h] && c[h]!=t.c)) return 0;
        c[h]=t.c;
        counts[h]++;
    }
    E a=c[0]?c[0]:integer(0),*x=s->x;
    int choose=1;
    for(int i=1;i<=s->n;i++) {
        choose=choose*(s->n-i+1)/i;
        if(!c[i]) continue;
        if(counts[i]!=choose) return 0;
        a=cas_add_mul(a,c[i],x[i-1]);
    }
    for(int j=2;j<=3;j++) {
        int i=VARIABLES+j-1;
        if(!c[i]) continue;
        if(counts[i]!=s->n) return 0;
        E p=j==2?mul(integer(2),x[1]):
            mul(integer(3),sub(mul(x[0],x[1]),x[2]));
        a=cas_add_mul(a,c[i],sub(cas_pow_int(x[0],j),p));
    }
    return a;
}
static E symmetric(Lex *s) {
    int n=s->n;
    if(n>4) return 0;
    E eq[4],rows=0;
    for(int i=0;i<n;i++)
        if(!(eq[i]=symmetric_equation(s,s->original[i]))) return 0;
    int space=scratch_mark();
    Lex *u=scratch_try(sizeof *u);
    if(!u) return 0;
    u->n=u->m=n; u->bits=s->bits; u->mask=s->mask;
    memcpy(u->x,s->x,n*sizeof(E));
    E tuples=basis(u,eq,false)?points(u):0;
    scratch_release(space);
    for(;tuples;tuples=right(tuples)) {
        E c[5],r[4],items=left(tuples);
        c[n]=integer(1);
        int choices=1;
        for(int j=0;j<n;j++,items=right(items)) {
            E t=left(items);
            if(op(t)!=NUM) return 0;
            c[n-1-j]=j%2?t:neg(t);
            choices*=n;
        }
        if(poly_roots(c,n,r)!=n) return 0;
        int distinct=0;
        for(int i=0;i<n;i++) {
            int j=0;
            while(j<i && r[i]!=r[j]) j++;
            if(j==i) distinct++;
            CasRoot a;
            if(!cas_solve_value(r[i],&a)) return 0;
            for(int j=0;j<i;j++) {
                CasRoot b=s->z[j];
                if(r[j]!=r[i] && hypot(a.x-b.x,a.y-b.y)<=
                   1e-10*(hypot(a.x,a.y)+hypot(b.x,b.y))) return 0;
            }
            s->z[i]=a;
        }
        int expected=n;
        if(!squarefree_mod(c,n)) {
            QPoly f={.d=n},d,g;
            memcpy(f.c,c,(n+1)*sizeof(E));
            if(!qp_deriv(&d,&f) || !qp_gcd(&g,&f,&d)) return 0;
            expected-=g.d;
        }
        if(expected!=distinct) return 0;
        /* Equal roots must be consumed in their original order. */
        for(int t=0;t<choices;t++) {
            int seen=0,l=t;
            bool ok=true;
            for(int j=0;j<n && ok;j++) {
                int i=l%n;
                l/=n;
                if(seen&(1<<i)) ok=false;
                for(int k=0;k<i;k++)
                    if(r[k]==r[i] && !(seen&(1<<k))) ok=false;
                seen|=1<<i;
                s->row[j]=r[i];
            }
            if(!ok) continue;
            if(!residual(s)) return 0;
            rows=cons(list(s->row,n),rows);
        }
    }
    return rows;
}
extern int cas_slice_pairs(E *eq,E *vars,E **output,int *zeros);

/* F_i(X)=b_i, each F_i homogeneous quadratic, b_0 nonzero. Write
   X=r*(u,v,1). Directions satisfy b_0 F_i-b_i F_0=0 in the chart;
   once chart completeness and F_0 != 0 are certified, each direction
   lifts to precisely the two distinct roots of r^2=b_0/F_0. */
static E cone_chart(Lex *s,int base,int axis,const E *center,const E *rhs)
{
    /* If each coordinate vanishes on some direction, also try
       X+Y+Z=1. The same horizon test certifies this affine chart. */
    bool sum=axis<0;
    if(sum) axis=2;
    int j=(axis+1)%3,k=(axis+2)%3;
    E vars[]={s->x[j],s->x[k]},one=integer(1),z=integer(0);
    E a[]={vars[0],vars[1],sum?sub(one,add(vars[0],vars[1])):one};
    uint32_t unit[]={1u<<shift(s,j),1u<<shift(s,k),1u<<shift(s,axis)};
    E b[3],eq[3]={z,z,z};
    Sparse *q[3];
    for(int i=0;i<3;i++) {
        q[i]=s->original+(base+1+i)%3;
        b[i]=rhs[(base+1+i)%3];
    }
    for(int l=0;l<3;l++) for(int m=l;m<3;m++) {
        E mon=mul(a[l],a[m]);
        uint32_t key=unit[l]+unit[m];
        E c=coefficient(q[2],key);
        eq[2]=cas_add_mul(eq[2],c,mon);
        for(int i=0;i<2;i++) {
            E d=mul(b[2],coefficient(q[i],key)),e=mul(b[i],c);
            if(op(d)!=NUM || op(e)!=NUM || op(d=sub(d,e))!=NUM) return 0;
            eq[i]=cas_add_mul(eq[i],d,mon);
        }
    }
    E *pairs=NULL,rows=0;
    int n=cas_slice_pairs(eq,vars,&pairs,NULL);
    for(int i=0;i<n;i++) {
        E u=pairs[2*i],v=pairs[2*i+1];
        E haxis=sum?sub(one,add(u,v)):one;
        E den=subst(subst(eq[2],vars[0],u),vars[1],v);
        CasRoot w;
        if(!cas_solve_value(den,&w) || !(hypot(w.x,w.y)>0)) return 0;
        E square=divide(b[2],den);
        /* Approximate negative radii require the complex branch. */
        E r=op(square)==REAL && scalar(square)<0?
            mul(node(IMAG,0,0),unary(SQRT,neg(square))):unary(SQRT,square);
        if(!cas_solve_value(r,&w) || !(hypot(w.x,w.y)>0)) return 0;
        for(int h=0;h<2;h++) {
            s->row[axis]=cas_add_mul(center[axis],haxis,r);
            s->row[j]=cas_add_mul(center[j],u,r);
            s->row[k]=cas_add_mul(center[k],v,r);
            if(!residual(s)) return 0;
            rows=cons(list(s->row,3),rows);
            r=neg(r);
        }
    }
    return rows;
}

/* A common centre C must solve H_i C = -L_i for every Hessian H_i.
   Verify these identities exactly before removing the linear parts.
   At C the equation is K_i+L_i.C/2=0. */
static bool centres(Lex *s,E *center,E *rhs)
{
    E (*a)[4]=scratch(9*sizeof *a);
    E (*m)[4]=scratch(9*sizeof *m);
    bool linear=false;
    for(int i=0;i<3;i++) {
        Sparse *p=s->original+i;
        for(int j=0;j<p->n;j++) {
            uint32_t key=p->t[j].k;
            int d=0;
            for(int k=0;k<3;k++) d+=(key>>shift(s,k))&s->mask;
            if(d>2) return false;
            if(d==1) linear=true;
        }
        center[i]=integer(0);
        rhs[i]=neg(coefficient(p,0));
        for(int j=0;j<3;j++) {
            E *r=a[3*i+j];
            uint32_t u=1u<<shift(s,j);
            r[3]=neg(coefficient(p,u));
            for(int k=0;k<3;k++) {
                r[k]=coefficient(p,u+(1u<<shift(s,k)));
                if(j==k) r[k]=add(r[k],r[k]);
                if(op(r[k])!=NUM) return false;
            }
        }
    }
    if(!linear) return true;
    memcpy(m,a,9*sizeof *m);
    if(mat_rref(&m[0][0],9,4)!=3) return false;
    for(int i=0;i<3;i++) if(op(center[i]=m[i][3])!=NUM) return false;
    for(int i=0;i<9;i++) {
        E d=a[i][3],v=d;
        for(int j=0;j<3;j++) {
            E w=mul(a[i][j],center[j]);
            if(op(w)!=NUM || op(v=sub(v,w))!=NUM) return false;
        }
        if(num(v)) return false;
        E u=mul(d,center[i%3]);
        if(op(u)!=NUM || op(u=divide(u,integer(2)))!=NUM ||
           op(rhs[i/3]=add(rhs[i/3],u))!=NUM) return false;
    }
    return true;
}

static E cone(Lex *s)
{
    if(s->n!=3) return 0;
    E b[3],center[3];
    CasCheckpoint check_save=cas_checkpoint();
    int save=check_save.pool,space=check_save.mem;
    bool ok=centres(s,center,b);
    scratch_release(space);
    if(!ok) { rewind_pool(save); return 0; }
    int base=2;
    while(base>=0 && isint(b[base],0)) base--;
    if(base<0) { rewind_pool(save); return 0; }
    int keep=mark();
    for(int axis=2;axis>=-1;axis--) {
        E rows=cone_chart(s,base,axis,center,b);
        scratch_release(space);
        if(rows) return rows;
        rewind_pool(keep);
    }
    rewind_pool(save);
    return 0;
}

/* Quotient by r^d=H(u,v), or by (r+C(u,v))^2=H(u,v).
   Keep only cases where all other equations have remainders independent
   of r. The projection is then onto: each point lifts to one root when
   H vanishes, and otherwise to d distinct roots. */
static E lift_power(Lex *s,int axis,int row,int d)
{
    int j=(axis+1)%3,k=(axis+2)%3;
    E vars[]={s->x[j],s->x[k]},z=integer(0);
    E eq[3]={z,z,z},center=z,constant=z;
    int h=shift(s,axis);
    E lead=coefficient(s->original+row,(uint32_t)d<<h);
    if(!num(lead)) return 0;
    for(int i=2;i>=0;i--) {
        Sparse f=s->original[(row+1+i)%3];
        for(int l=0;l<f.n;l++) {
            Term t=f.t[l];
            int e=(t.k>>h)&s->mask;
            if(i==2 && e==d) {
                if(t.k!=((uint32_t)d<<h)) return 0;
                continue;
            }
            if(e && (i==2?d!=2 || e!=1:e%d || center!=z)) return 0;
            E a=t.c;
            if(i==2) {
                a=divide(neg(a),lead);
                if(e) a=divide(a,integer(2));
                if(op(a)!=NUM) return 0;
            }
            int u=(t.k>>shift(s,j))&s->mask,v=(t.k>>shift(s,k))&s->mask;
            if(u) a=mul(a,cas_pow_int(vars[0],u));
            if(v) a=mul(a,cas_pow_int(vars[1],v));
            if(i==2 && e) center=add(center,a);
            else {
                if(e) a=mul(a,power(eq[2],integer(e/d)));
                eq[i]=add(eq[i],a);
            }
        }
        if(i==2 && center!=z) {
            constant=eq[2];
            eq[2]=add(eq[2],power(center,integer(2)));
        }
    }
    E *pairs=NULL,rows=0;
    int zeros=0,n=cas_slice_pairs(eq,vars,&pairs,&zeros);
    QPoly q={.d=d};
    for(int l=1;l<d;l++) q.c[l]=z;
    q.c[d]=integer(1);
    Fibre *f=s->layer+axis;
    for(int i=0;i<n;i++) {
        E x=s->row[j]=pairs[2*i],y=s->row[k]=pairs[2*i+1];
        E target=subst(subst(eq[2],vars[0],x),vars[1],y);
        E offset=subst(subst(center,vars[0],x),vars[1],y);
        if(isint(target,0)) {
            if(--zeros<0) return 0;
            f->n=1;
            f->root[0]=z;
        } else if(center!=z && isint(subst(subst(constant,vars[0],x),vars[1],y),0)) {
            /* Exact zero root. Avoid subtracting the same rounded
               radical twice when the other root is algebraic. */
            CasRoot w;
            if(!cas_solve_value(offset,&w) || !(hypot(w.x,w.y)>0)) return 0;
            f->n=2; f->root[0]=neg(offset); f->root[1]=offset;
        } else {
            q.c[0]=neg(target);
            if(!roots(s,axis,&q) || f->n!=d) return 0;
        }
        for(int r=0;r<f->n;r++) {
            s->row[axis]=add(offset,f->root[r]);
            if(!residual(s)) return 0;
            rows=cons(list(s->row,3),rows);
        }
    }
    return zeros?0:rows;
}

static E lift(Lex *s)
{
    if(s->n!=3) return 0;
    CasCheckpoint check_start=cas_checkpoint();
    int start=check_start.pool,space=check_start.mem;
    for(int axis=2;axis>=0;axis--) for(int i=0;i<3;i++) {
        Sparse p=s->original[i];
        int d=0;
        for(int j=0;j<p.n;j++) {
            int e=(p.t[j].k>>shift(s,axis))&s->mask;
            if(e>d) d=e;
        }
        if(d<2 || d>ROOT_DEG) continue;
        E rows=lift_power(s,axis,i,d);
        scratch_release(space);
        if(rows) return rows;
        rewind_pool(start);
    }
    return 0;
}

/* For three quadrics use t as a projection coordinate. Whenever the
   coefficients of X^2,XY,Y^2 are independent, row operations give
     X^2=L0, XY=L1, Y^2=L2
   with each L linear in X,Y over Q[t]. Multiplication by X or Y
   modulo those three identities now acts on triples [X,Y,1]. */
static bool times_axis(const Linear *l,int j,const Linear *v,Linear *r)
{
    QPoly u;
    for(int i=0;i<3;i++) {
        if(!qp_mul(r->c+i,v->c,l[j].c+i) ||
           !qp_mul(&u,v->c+1,l[j+1].c+i) ||
           !qp_addmul(r->c+i,&u,0,integer(1))) return false;
    }
    return qp_addmul(r->c+j,v->c+2,0,integer(1));
}

/* Two necessary linear equations R come from Y*Li-X*L(i+1).
   Let v=(U,V,D) be their cross product. If D != 0, the only possible
   affine point is (U/D,V/D). It is a solution iff X*v and Y*v (using
   the multiplication tables) are in the same one-dimensional kernel:
   their final entries force multipliers U/D and V/D respectively.
   Thus the gcd of the four degree <=8 tests below cuts out the exact
   projection. A vanishing D anywhere on it invalidates this chart. */
static __attribute__((noinline)) bool projection(Linear *l,Linear *v,QPoly *h,
                                                  const E *line,bool direct)
{
    Linear *r=l+3,*p=r+2,*q=r+3;
    E one=integer(1),negone=integer(-1);
    for(int i=(direct && line)?1:0;i<2;i++) {
        if(i==1 && line) {
            for(int j=0;j<3;j++) qp_set(r[i].c+j,line[j==2?9:6+j]);
            if(!qp_addmul(r[i].c+2,r[i].c+1,1,line[8])) return false;
            /* X times a known linear constraint usually has smaller
               coefficients than Y*L0-X*L1 after substitution. */
            if(direct && !times_axis(l,0,r+i,r)) return false;
            continue;
        }
        if(!times_axis(l,1,l+i,r+i) || !times_axis(l,0,l+i+1,p)) return false;
        for(int j=0;j<3;j++)
            if(!qp_addmul(r[i].c+j,p->c+j,0,negone)) return false;
    }
    for(int i=0;i<3;i++) {
        int a=(i+1)%3,b=(i+2)%3;
        if(!qp_mul(v->c+i,r[0].c+a,r[1].c+b) ||
           !qp_mul(p->c,r[0].c+b,r[1].c+a) ||
           !qp_addmul(v->c+i,p->c,0,negone)) return false;
    }
    if(qp_zero(v->c+2)) return false;
    qp_set(h,integer(0));
    for(int i=0;i<2;i++) for(int j=0;j<2;j++) {
        if(!times_axis(l,i,r+j,p)) return false;
        qp_set(q->c,integer(0));
        for(int k=0;k<3;k++)
            if(!qp_mul(q->c+1,p->c+k,v->c+k) ||
               !qp_addmul(q->c,q->c+1,0,one)) return false;
        if(qp_zero(q->c)) continue;
        if(qp_zero(h)) *h=q->c[0];
        else if(!qp_gcd(h,h,q->c)) return false;
    }
    return h->d && h->d<=8 && qp_gcd(q->c,h,v->c+2) && !q->c[0].d;
}

/* Reject a chart as soon as any pivot operation leaves Q. The
   general matrix routine also accepts approximate pivots. */
static bool quad_reduce(E r[3][10],E *line)
{
    for(int i=0;i<3;i++) {
        int k=i;
        while(k<3 && !num(r[k][i])) k++;
        if(k==3) {
            /* Quadratic parts of rank two may leave a linear equation L.
               Use Y*L to complete the table and L itself as one of the
               two kernel equations. This keeps the entire Y=0 fibre. */
            if(i!=2 || num(r[i][3]) || num(r[i][4]) || num(r[i][5]) ||
               !num(r[i][7])) return false;
            for(int j=6;j<10;j++) {
                line[j]=divide(r[i][j],r[i][7]);
                if(op(line[j])!=NUM) return false;
            }
            for(int j=2;j<10;j++) {
                E a=mul(line[6],r[1][j]);
                E b=j==2?integer(1):j==4?line[8]:j==7?line[9]:integer(0);
                if(op(a)!=NUM || op(r[i][j]=sub(b,a))!=NUM) return false;
            }
            k=i;
        }
        E pivot=r[k][i];
        for(int j=i;j<10;j++) {
            E a=r[k][j];
            r[k][j]=r[i][j];
            if(op(r[i][j]=divide(a,pivot))!=NUM) return false;
        }
        for(int j=0;j<3;j++) if(j!=i) {
            E a=r[j][i];
            for(int w=i;w<10;w++) {
                E b=mul(a,r[i][w]);
                if(op(b)!=NUM || op(r[j][w]=sub(r[j][w],b))!=NUM) return false;
            }
        }
    }
    return true;
}

/* An approximate projection root can otherwise be repeated dozens
   of times inside both rational functions. */
static bool approximate_root(E t)
{
    if(!t) return false;
    if(op(t)<ADD) return op(t)==REAL;
    return approximate_root(left(t)) || approximate_root(right(t));
}

/* When a whole equation vanishes term by term the scaled residual test
   can reject a valid point. Never round small coordinates to zero.
   Partition the square-free projection by the exact gcd of each
   numerator with each current factor. The factors remain coprime. */
static __attribute__((noinline)) int chart_split(ChartPart *a,const QPoly *h,
                                                const Linear *z,E p,E q)
{
    QPoly g,r;
    if(!qp_deriv(&r,h) || !qp_gcd(&g,&r,h) || !qp_div(&a[0].h,h,&g)) return 0;
    a[0].zeros=0;
    int n=1;
    /* Coordinates U/D, V/D and (tD+pU+qV)/D, where D is coprime to h. */
    for(int k=0;k<3;k++) {
        const QPoly *f=z->c+k;
        if(k==2) {
            qp_set(&r,integer(0));
            if(!qp_addmul(&r,f,1,integer(1)) || !qp_addmul(&r,z->c,0,p) ||
               !qp_addmul(&r,z->c+1,0,q)) return 0;
            f=&r;
        }
        for(int j=n-1;j>=0;j--) {
            if(!qp_gcd(&g,&a[j].h,f)) return 0;
            if(!g.d) continue;
            if(g.d<a[j].h.d) {
                if(n>=8 || !qp_div(&a[n].h,&a[j].h,&g)) return 0;
                a[n++].zeros=a[j].zeros;
                a[j].h=g;
            }
            a[j].zeros|=1<<k;
        }
    }
    return n==1 && !a[0].zeros?0:n;
}

/* An inexpensive Newton probe for a badly conditioned real root.
   A large coefficientwise condition number predicts loss of digits
   before the univariate solver can certify convergence. Test only near
   a root with small scaled residual. Never use the probe as a solution. */
static bool ill_chart(const QPoly *h)
{
    double x=0;
    if(h->d<=4) return false;
    for(int k=0;k<24;k++) {
        double f=scalar(h->c[h->d]),g=0,n=fabs(f);
        for(int j=h->d-1;j>=0;j--) {
            double a=scalar(h->c[j]);
            g=g*x+f;
            f=f*x+a;
            n=n*fabs(x)+fabs(a);
        }
        if(!isfinite(n) || !g || !n) break;
        /* n/|x H'(x)| > 10^4 could cost four significant digits. */
        if(fabs(f)<=1e-12*n) return fabs(x*g)<1e-4*n;
        x-=f/g;
    }
    return false;
}

/* z=t+u*x+v*y is invertible for any u,v. Retain rational arithmetic
   throughout construction of the multiplication tables and eliminant. */
static __attribute__((noinline)) E quad_chart(Lex *s,int axis,int u,int v,bool retry)
{
    int x=(axis+1)%3,y=(axis+2)%3;
    uint32_t a=1u<<shift(s,x),b=1u<<shift(s,y),c=1u<<shift(s,axis);
    uint32_t keys[]={2*a,a+b,2*b,a+c,b+c,2*c,a,b,c,0};
    E row[3][10],p=integer(u),q=integer(v);
    int start=mark();
    for(int i=0;i<3;i++) {
        E *r=row[i];
        for(int j=0;j<10;j++) r[j]=coefficient(s->original+i,keys[j]);
        E h=mul(p,r[5]),k=mul(q,r[5]);
        r[0]=cas_add_mul(r[0],p,add(r[3],h));
        r[1]=add(r[1],add(mul(p,add(r[4],k)),mul(q,add(r[3],h))));
        r[2]=cas_add_mul(r[2],q,add(r[4],k));
        r[3]=add(r[3],add(h,h));
        r[4]=add(r[4],add(k,k));
        r[6]=cas_add_mul(r[6],p,r[8]);
        r[7]=cas_add_mul(r[7],q,r[8]);
        for(int j=0;j<10;j++) if(op(r[j])!=NUM) return 0;
    }
    E line[10]={0};
    if(!quad_reduce(row,line)) return 0;
    Linear *l=s->chart.tables,*z=&s->chart.cofactors;
    for(int i=0;i<3;i++) {
        E *r=row[i];
        for(int j=0;j<3;j++) {
            QPoly *g=l[i].c+j;
            g->c[0]=neg(r[j==2?9:6+j]);
            g->c[1]=neg(r[j==2?8:3+j]);
            g->c[2]=j==2?neg(r[5]):integer(0);
            g->d=!isint(g->c[2],0)?2:!isint(g->c[1],0);
        }
    }
    QPoly h;
    bool linear=line[7]!=0;
    if(!projection(l,z,&h,linear?line:NULL,retry)) return 0;
    /* Only the eliminant and the three cofactors are live while
       lifting roots. Discard both multiplication tables and the
       cancelled rational coefficients of the projection. */
    CasRange keep[4]={{h.c,h.d+1}};
    for(int i=0;i<3;i++) keep[i+1]=(CasRange){z->c[i].c,z->c[i].d+1};
    cas_retain_ranges(start,keep,4);
    if(ill_chart(&h) && squarefree_mod(h.c,h.d)) return 0;
    Fibre *f=s->layer+axis;
    uint8_t mask[8]={0};
    if(!retry) {
        if(!roots(s,axis,&h)) return 0;
    } else {
        ChartPart *parts=s->chart.parts;
        int n=chart_split(parts,&h,z,p,q);
        if(!n && !linear) return 0;
        /* Layer x is unused during projection. Collect each group there
           before testing separation across the complete fibre. */
        Fibre *group=s->layer+x;
        f->n=0;
        if(!n) parts[n++]=(ChartPart){h,0};
        for(int j=0;j<n;j++) {
            if(!roots(s,x,&parts[j].h) || f->n+group->n>8) return 0;
            for(int i=0;i<group->n;i++) {
                mask[f->n]=parts[j].zeros;
                f->root[f->n++]=group->root[i];
            }
        }
        if(!distinct_roots(s,f)) return 0;
    }
    E rows=0;
    for(int i=0;i<f->n;i++) {
        int saved=mark(),zeros=mask[i];
        E t=f->root[i],d=qp_expr(z->c+2,t);
        CasRoot w;
        if(!cas_solve_value(d,&w) || !(hypot(w.x,w.y)>0)) return 0;
        E X=s->row[x]=zeros&1?integer(0):divide(qp_expr(z->c,t),d);
        E Y=s->row[y]=zeros&2?integer(0):divide(qp_expr(z->c+1,t),d);
        s->row[axis]=zeros&4?integer(0):add(t,add(mul(p,X),mul(q,Y)));
        if(approximate_root(t)) for(int j=0;j<3;j++) {
            if(zeros && isint(s->row[j],0)) continue;
            E a=cas_numeric_scalar(s->row[j]);
            if(!a) return 0;
            s->row[j]=a;
        }
        if(!residual(s)) return 0;
        rows=retain_expr(saved,cons(list(s->row,3),rows));
    }
    return rows;
}

static E project_quadrics(Lex *s)
{
    if(s->n!=3 || s->m!=3) return 0;
    for(int i=0;i<3;i++) for(int j=0;j<s->original[i].n;j++) {
        uint32_t k=s->original[i].t[j].k;
        unsigned d=0;
        for(;k;k>>=s->bits) d+=k&s->mask;
        if(d>2) return 0;
    }
    static const int8_t dir[][2]={{0,0},{1,1},{1,-1},{1,2},{-2,1},{2,1},{-1,2},{2,-1},{2,3}};
    CasCheckpoint check_start=cas_checkpoint();
    int start=check_start.pool,mem=check_start.mem;
    /* Preserve the first successful chart. Only failed families pay
       for the more expensive zero-coordinate factorization. */
    for(int pass=0;pass<2;pass++)
    for(size_t i=0;i<sizeof dir/sizeof *dir;i++) for(int axis=2;axis>=0;axis--) {
        E rows=quad_chart(s,axis,dir[i][0],dir[i][1],pass!=0);
        scratch_release(mem);
        if(rows) return rows;
        rewind_pool(start);
    }
    return 0;
}

static E search_forms(Lex *s) {
    CasCheckpoint check_begin=cas_checkpoint();
    int begin=check_begin.pool,mem=check_begin.mem;
    E special=symmetric(s);
    if(special) return special;
    cas_rewind(mem,begin);
    for(unsigned i=0;i<9;i++) {
        CasCheckpoint check_save=cas_checkpoint();
        int save=check_save.pool,space=check_save.mem;
        E *w=i?pencil(s,2*i):NULL;
        E rows=!i || w?separated(s,w):0;
        scratch_release(space);
        if(rows) return rows;
        rewind_pool(save);
    }
    E rows=cone(s);
    if(!rows) rows=lift(s);
    return rows?rows:project_quadrics(s);
}
/* Polynomial right sides may contain parameters. The nine coefficients
   of x^2,y^2,z^2,xy,yz,zx,x,y,z must still be rational. */
static bool parametric(E f,int depth)
{
    if(depth>16) return false;
    int k=op(f);
    if(k==NUM || k==VAR) return true;
    if(k<ADD || k>NEG) return false;
    if(k==DIV && op(right(f))!=NUM) return false;
    if(k==POW && (cas_exact_den(right(f))!=1 ||
                   num(right(f))<0 || num(right(f))>8)) return false;
    return parametric(left(f),depth+1) && (k==NEG || parametric(right(f),depth+1));
}

static bool quad_coeff(E *row,E f,E *x,int j,int col)
{
    if(j==3) {
        if(col!=9 && op(f)!=NUM) return false;
        row[col]=f;
        return true;
    }
    if(!depends(f,x[j])) return quad_coeff(row,f,x,j+1,col);
    int d=polynomial_order(f,x[j]);
    if(d<0 || d>2) return false;
    int mem=scratch_mark();
    E *a=cas_dense_poly(f,x[j],&d);
    for(int i=0;i<=d;i++) if(!isint(a[i],0)) {
        if(i && (col<6 || (col<9 && i>1))) return false;
        int k=!i?col:i==2?j:col==9?6+j:3+(col==6 && j==2?2:j-1);
        if(!quad_coeff(row,a[i],x,j+1,k)) return false;
    }
    scratch_release(mem);
    return true;
}

/* Eliminate in the space of monomials. Check the row transformation T
   and its inverse over Q. Linear pivots give an affine substitution.
   Complete the construction only if the residual equations separate
   into independent quadratics with constant nonzero leaders. This
   includes three spheres and arbitrary common quadratic parts. */
static E param_quadrics(E *eq,E *x)
{
    E (*a)[10]=scratch(3*sizeof *a),(*m)[12]=scratch(3*sizeof *m);
    E z=integer(0),*t=scratch(9*sizeof(E)),r[3],value[3]={0};
    bool parameter=false;
    for(int i=0;i<3;i++) {
        for(int j=0;j<10;j++) a[i][j]=z;
        if(!parametric(eq[i],0) || !quad_coeff(a[i],eq[i],x,0,9)) return 0;
        if(op(a[i][9])!=NUM) parameter=true;
        for(int j=0;j<12;j++) m[i][j]=j<9?a[i][j]:integer(i==j-9);
    }
    if(!parameter || mat_rref(&m[0][0],3,12)!=3) return 0;
    int free=0;
    for(int i=0;i<3;i++) {
        for(int j=0;j<12;j++) if(op(m[i][j])!=NUM) return 0;
        r[i]=z;
        for(int k=0;k<3;k++) {
            t[3*i+k]=m[i][k+9];
            r[i]=cas_add_mul(r[i],t[3*i+k],a[k][9]);
        }
        for(int j=0;j<9;j++) {
            E v=z;
            for(int k=0;k<3;k++) {
                E u=mul(t[3*i+k],a[k][j]);
                if(op(u)!=NUM || op(v=add(v,u))!=NUM) return 0;
            }
            if(v!=m[i][j]) return 0;
        }
        int p=0;
        while(p<9 && isint(m[i][p],0)) p++;
        if(p==9 || !isint(m[i][p],1)) return 0;
        if(p<6) { free++; continue; }
        E u=neg(r[i]);
        for(int j=p+1;j<9;j++) u=cas_sub_mul(u,m[i][j],x[j-6]);
        value[p-6]=u;
    }
    if(!free || !inverse(3,t)) return 0;
    E root[3][2];
    int count[3]={0},total=1;
    for(int i=0;i<free;i++) {
        E f=r[i];
        for(int j=0;j<3;j++) {
            E u=value[j]?value[j]:x[j];
            int k=(j+1)%3;
            E v=value[k]?value[k]:x[k];
            E y=add(mul(m[i][j],u),mul(m[i][j+3],v));
            f=cas_add_mul(f,u,add(y,m[i][j+6]));
        }
        int p=-1;
        for(int j=0;j<3;j++) if(depends(f,x[j])) {
            if(p>=0 || value[j] || count[j]) return 0;
            p=j;
        }
        if(p<0 || polynomial_order(f,x[p])!=2) return 0;
        int d;
        E *c=cas_dense_poly(f,x[p],&d);
        if(d!=2 || op(c[2])!=NUM || !num(c[2]) || poly_roots(c,d,root[p])!=2) return 0;
        count[p]=root[p][0]==root[p][1]?1:2;
        total*=count[p];
    }
    E rows=0;
    for(int i=total-1;i>=0;i--) {
        E y[3];
        int code=i;
        for(int j=0;j<3;j++) if(count[j]) {
            y[j]=root[j][code%count[j]];
            code/=count[j];
        }
        for(int j=0;j<3;j++) if(!count[j]) {
            if(!value[j]) return 0;
            y[j]=value[j];
            for(int k=0;k<3;k++) if(count[k]) y[j]=subst(y[j],x[k],y[k]);
        }
        rows=cons(list(y,3),rows);
    }
    return rows;
}

int cas_polynomial_multi(E *eq,E *vars,int m,int n,E **output,int stride) {
    if(n<3 || n>VARIABLES) return 0;
    CasCheckpoint check_start=cas_checkpoint();
    int start=check_start.pool,space=check_start.mem;
    for(int a=0;a<n+(m==n);a++) {
        Lex *s=scratch_try(sizeof *s);
        if(!s) return 0;
        s->n=n; s->m=m;
        s->bits=30/n;
        s->mask=(1u<<s->bits)-1;
        for(int j=0;j<n;j++) s->x[j]=vars[(j+a)%n];
        E rows=basis(s,eq,a==n)?(a==n?search_forms(s):points(s)):0;
        scratch_release(space);
        if(!rows && a==n && n==3) {
            rewind_pool(start);
            rows=param_quadrics(eq,vars);
            scratch_release(space);
        }
        if(rows) {
            int count=length(rows);
            if(count>(CAS_OUTPUT-2)/(2*stride+2)) return fail("Output limit");
            E *out=*output=scratch((size_t)count*stride*sizeof(E));
            for(int i=count-1;i>=0;i--,rows=right(rows)) {
                E items=left(rows);
                for(int j=0;j<n;j++,items=right(items))
                    out[i*stride+(j+a)%n]=left(items);
            }
            return count;
        }
        rewind_pool(start);
    }
    return 0;
}
