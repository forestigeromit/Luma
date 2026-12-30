/* Polynomial and logarithmic descent on two real radical levels.
   Adapted from the project's GII Kummer reducer. On GIII the sparse
   blocks and the modular linear solver share the existing field code.
   Only an exactly matched differential can produce a primitive here. */
#include "risch_surd626.h"
extern int curve_linear(const E *,int,int,E *);
static E one(void) { return integer(1); }
static E z(void) { return integer(0); }
static bool zero(E a) { return isint(a,0); }
static bool exact(E a) { return op(a)==NUM; }
static bool is_int_num(E a) { return cas_exact_den(a)==1; }
static E add_product(E a,E b,E c) { return cas_add_mul(a,b,c); }
static E power_int(E a,int k) { return power(a,integer(k)); }
static E mul_int(int k,E a) { return mul(integer(k),a); }
static E rational_polynomial(const E *v,int n,E x) {
    E y=z();
    for(int i=n;i>=0;i--) if(v[i] && !zero(v[i]))
        y=add_product(y,v[i],power_int(x,i));
    return y;
}
static E kummer_pull(E f,E t,E y) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E ans=risch_base(f,t);
    scratch_release(mem);
    if(!ans) {
        rewind_pool(saved);
        ans=tower_search(f,t);
        scratch_release(mem);
    }
    return ans?subst(ans,t,y):0;
}
E qf_remove68(E f,E y) {
    tick();
    if(f==y) return one();
    if(op(f)==NEG) {
        E u=qf_remove68(left(f),y);
        return u?neg(u):0;
    }
    if(op(f)!=MUL) return 0;
    E v=qf_remove68(left(f),y);
    if(v) return mul(v,right(f));
    v=qf_remove68(right(f),y);
    return v?mul(left(f),v):0;
}

static bool quadratic_parts(E f,E x,E y,E *u,E *v) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    QFrac *p=scratch_try(2*sizeof *p);
    bool ok=p && qf_pair67(f,x,y,left(y),p,p+1);
    if(ok) {
        E both=retain_expr(saved,node(PAIR,qf_expr(p,x),qf_expr(p+1,x)));
        *u=left(both); *v=right(both);
    } else rewind_pool(saved);
    scratch_release(mem);
    return ok;
}

static bool accumulate(E *v,E a,E b) {
    if(zero(a) || zero(b)) return true;
    if(!exact(a) || !exact(b)) return false;
    E t=mul(a,b);
    if(!exact(t)) return false;
    *v=*v?add(*v,t):t;
    return exact(*v);
}

static bool matching(E *mat,int rows,int cols,E *y) {
    /* Reconstructed rational coefficients are checked against every
       input row over Q by curve_linear, not just modulo the primes. */
    return curve_linear(mat,rows,cols,y)==1;
}

/* Clear a pair of rational coefficients with their least common
   denominator. S,T and both fractions are temporary. */
static bool clear_pair(E u,E v,E x,QPoly *a,QPoly *b,QPoly *q,
                      QPoly *s,QPoly *t,QFrac *A,QFrac *B) {
    return qf_read(u,x,A) && qf_read(v,x,B) && qp_gcd(s,&A->q,&B->q) &&
           qp_div(t,&B->q,s) && qp_div(s,&A->q,s) && qp_mul(q,&A->q,t) &&
           qp_mul(a,&A->p,t) && qp_mul(b,&B->p,s);
}
static int weight(const QPoly *p,int offset) {
    return qp_zero(p)?-1:2*p->d+offset;
}

/* A whole derivative column usually fits the low block.
   Above that, only visit its nonzero coefficients. */
typedef struct { QBlocks dense; SurdHigh *sparse; } Overflow;
static bool extend(QPoly *p,const Overflow *high,int row,const QPoly *v,int k,E a,QPoly *tmp) {
    if(k+v->d<=ROOT_DEG || (!high->dense.count && !high->sparse)) return qp_addmul(p,v,k,a);
    for(int i=0;i<=v->d;i++) if(!zero(v->c[i])) {
        unsigned d=k+i,b=d/(ROOT_DEG+1);
        if(b && high->sparse) {
            if(!surd_add626(high->sparse,row,d,mul(v->c[i],a))) return false;
            continue;
        }
        if(b>(unsigned)high->dense.count) return false;
        qp_set(tmp,v->c[i]);
        if(!qp_addmul(b?high->dense.p+row+2*(b-1):p,tmp,d%(ROOT_DEG+1),a)) return false;
    }
    return true;
}
static E block_at(const QPoly *p,const Overflow *high,int row,int k) {
    if(k<=ROOT_DEG) return qp_at(p+row,k);
    if(high->sparse) return surd_at626(high->sparse,row,k);
    int block=(unsigned)k/(ROOT_DEG+1)-1;
    if(block>=high->dense.count) return z();
    return qp_at(high->dense.p+2*block+row,(unsigned)k%(ROOT_DEG+1));
}
static int block_weight(const QPoly *p,const Overflow *high,int row,int offset) {
    if(high->sparse) {
        int k=surd_degree626(high->sparse,row);
        if(k>=0) return 2*k+offset;
    }
    for(int j=high->dense.count;j>0;j--) {
        const QPoly *v=high->dense.p+2*(j-1)+row;
        if(!qp_zero(v)) return 2*(j*(ROOT_DEG+1)+v->d)+offset;
    }
    return weight(p+row,offset);
}

/* If the two leading weights tie, or a leading derivative vanishes
   at infinity, determine both numerator polynomials together. Use
   twice the pole orders (x has weight 2). A cancelled leading term
   in W has weight 2*deg Norm(W)-e on the other sheet. Only construct
   a primitive here, never certify a negative result by this solve. */
static bool coupled(QPoly *L,QPoly *R,QPoly *H,int bound,E *result,E x) {
    int n=bound/2+1,rows=1;
    for(int i=0;i<4;i++) {
        int h=R[i].d+n,l=L[i].d+n-1;
        if(rows<h) rows=h;
        if(rows<l) rows=l;
    }
    if(rows<=H[0].d || rows<=H[1].d || n<1) return false;
    int cols=2*n,step=cols+1;
    if(n>ROOT_DEG+1) return false;
    size_t count=2*rows*step;
    if((count*2+cols)*sizeof(E)+cols*sizeof(int)+64>scratch_available()) return false;
    E *m=scratch_try((count+cols)*sizeof(E));
    if(!m) return false;
    E *sol=m+count;
    for(int i=0;i<2;i++) {
        E *a=m+i*rows*step;
        for(int r=0;r<=H[i].d;r++) a[r*step+cols]=H[i].c[r];
        for(int j=0;j<2;j++) for(int k=0;k<n;k++) {
            int h=2*j+i;
            for(int r=k?k-1:k;r<rows;r++) {
                E b=add_product(qp_at(R+h,r-k),integer(k),qp_at(L+h,r-k+1));
                if(!exact(b)) return false;
                a[r*step+j*n+k]=b;
            }
        }
    }
    if(!matching(m,2*rows,cols,sol)) return false;
    for(int j=0;j<2;j++) result[j]=rational_polynomial(sol+j*n,n-1,x);
    return true;
}

/* Accumulate a shifted polynomial in a dense or strided column. */
static bool column(E *v,int stride,const QPoly *p,E a) {
    if(a && !zero(a)) for(int i=0;i<=p->d;i++)
        if(!accumulate(v+i*stride,p->c[i],a)) return false;
    return true;
}

/* A shift contributes to several cells. Move live coefficients only
   after all contributions from a given source have been consumed. */
static void discard_products(int *next,int saved,E *mat,int count) {
    if(mark()<*next) return;
    cas_retain_many(saved,mat,count);
    *next=mark()+64;
}

/* The remainder can come from a rational differential in T=W^(1/m).
   Match H*(W^n - sum b_i W^i)=R*sum a_i W^i in the quadratic
   field, where R=Q*alpha*Y*C^2*W'. Clear all columns by C^n,
   using W^j*C^n=(U+VY)^j*C^(n-j). Compare both components
   of every column, then integrate num(alpha)*T^(num(alpha)-1) A/B.
   For wide products keep Q separate when forming column entries.
   n is only a search bound. Failure says nothing about elementarity. */
static __attribute__((noinline)) E quadratic_pull(const QPoly *const f[],
                                 QPoly *R,QPoly *t,E a,E root) {
    /* The dummy variable is a dynamic handle on GIII. Keep it
       before the compaction mark used for the rational function. */
    E x=var('8');
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    const QPoly *c=f[7];
    int e=f[1]->d;
    if(e<2*c->d) e=2*c->d;
    if(!e || !f[2]->d) return 0;
    int m=den(a),n=(f[2]->d+e-1)/e;
    if(m>ROOT_DEG/n) return 0;
    const QPoly *u=f[3],*v=f[4];
    if(!qp_mul(t,f[0],v)) return 0;
    /* Products can exceed ROOT_DEG even for small n. Bound the two
       powers by their weights (including cancelled leading terms of
       the norm). Use a single pair of working columns, high to low. */
    int d=f[0]->d,h=2*u->d,b=d+2*v->d;
    if(h<b) h=b;
    if(h<2*c->d) h=2*c->d;
    const QPoly *q=f[2],*rem=f[10];
    int top=0;
    for(int r=0;r<2;r++) {
        int k=R[r].d;
        if(k<f[5+r]->d) k=f[5+r]->d;
        if(rem) {
            k+=q->d;
            if(k<rem[r].d) k=rem[r].d;
        }
        if(top<2*k+r*d) top=2*k+r*d;
    }
    int width=(top+n*h)/2+1,rows=2*width,cols=2*n,step=cols+1;
    size_t count=rows*step;
    if((count*2+rows+cols)*sizeof(E)+cols*sizeof(int)+64>scratch_available()) return 0;
    E *mat=scratch_try((count+cols+rows)*sizeof(E));
    if(!mat) return 0;
    E *sol=mat+count,*pair=sol+cols;
    /* The matrix and the moving pair are a single live handle span. */
    int matrix=mark(),next=matrix+64,handles=(int)count+cols+rows;
    for(int i=0;i<2;i++) {
        memset(pair,0,rows*sizeof(E));
        for(int r=0;r<2;r++) {
            E *dst=pair+width*r;
            const QPoly *b=i?R+r:f[5+r];
            if(rem) {
                if(!i && !column(dst,1,rem+r,one())) return 0;
                for(int k=0;k<=q->d;k++) {
                    if(!column(dst+k,1,b,q->c[k])) return 0;
                    discard_products(&next,matrix,mat,handles);
                }
            } else if(!column(dst,1,b,one())) return 0;
        }
        for(int j=0;j<=n-i;j++) {
            if(j) for(int k=width-1;k>=0;k--) {
                E *p=pair+k,*q=p+width;
                E a0=*p,b0=*q;
                *p=*q=0;
                if(!column(p,1,u,a0) || !column(p,1,t,b0) ||
                   !column(q,1,v,a0) || !column(q,1,u,b0)) return 0;
                discard_products(&next,matrix,mat,handles);
            }
            for(int r=0;r<2;r++) {
                E *dst=mat+(r*width*step)+(j==n?cols:i*n+j);
                for(int k=0;k<width;k++) dst[k*step]=pair[r*width+k];
                if(c->d) for(int l=j;l<n;l++) for(int k=width-1;k>=0;k--) {
                    E *p=dst+k*step,a0=*p;
                    *p=0;
                    if(!column(p,step,c,a0)) return 0;
                    discard_products(&next,matrix,mat,handles);
                }
            }
        }
    }
    if(!matching(mat,rows,cols,sol)) return 0;
    E z=power_int(x,m);
    E factor=divide(rational_polynomial(sol+n,n-1,z),sub(power_int(z,n),
                           rational_polynomial(sol,n-1,z)));
    int j=num(a);
    /* Keep just the matched rational function for the next solver. */
    scratch_release(mem);
    factor=retain_expr(saved,factor);
    return kummer_pull(mul_int(j,mul(power_int(x,j-1),factor)),x,root);
}

/* The last pullback only needs the reduced pair, two derivative
   columns and the factors used to rebuild the answer. The high blocks
   and denominator-clearing temporaries are dead at this point. */
static __attribute__((noinline)) void keep_pull(int saved,QPoly *const p[],E roots[6]) {
    CasRange ranges[14]={{roots,6}};
    int n=1;
    for(int i=0;i<13 && p[i];i++) ranges[n++]=(CasRange){p[i]->c,p[i]->d+1};
    cas_retain_ranges(saved,ranges,n);
}

/* Polynomial reduction on Y^2=P, W=(U+VY)/C. Write the
   differential as (A+BY) W^(a-1) dx/(Y Q C^2). After multiplying
   by Y W^(1-a) C^2 the derivatives of W^a F and W^a GY give two
   polynomial columns in the basis (1,Y). */
E risch_cover68(E f,E x) {
    int live=mark();
    E w=0,s=0,y=0,u,v,c=qf_cover68(f,x,&w,&y,&s);
    if(!c || !quadratic_parts(w,x,y,&u,&v) || zero(v)) return 0;
    E p=left(y);
    int power_shift=num(s)/den(s)+(num(s)>0);
    E a=sub(s,integer(power_shift-1));
    if(!exact(a) || num(a)<=0 || num(a)>=den(a)) return 0;
    /* Column-major L=(PV,U,PU,PV), R=(a J,a U',a PU'+UP'/2,
       a J+VP'/2), J=PV'+VP'/2. U occupies its final slot in L. */
    struct Work {
        QPoly p,v,l[4],r[4],h[2],s,t,n,m,q,d,z,c;
        union { QFrac left; QPoly proper[2]; };
        union { QFrac right; QPoly high[2]; };
    } *work=scratch_try(sizeof *work);
    if(!work) return 0;
    QPoly *P=&work->p,*V=&work->v,*L=work->l,*U=L+1,*R=work->r,*H=work->h;
    QPoly *S=&work->s,*T=&work->t,*N=&work->n,*M=&work->m;
    QPoly *Q=&work->q,*D=&work->d,*Z=&work->z;
    QPoly *C=&work->c;
    QFrac *A=&work->left,*B=&work->right;
    /* If y^2=p0/p1, use Y=p1*y, not sqrt(p0*p1), so the sign
       of p1 is preserved even on disconnected real branches. */
    if(!qf_read(p,x,A) || !qp_mul(P,&A->p,&A->q) || !P->d) return 0;
    *Z=A->q;
    E scale=qp_expr(Z,x);
    if(!clear_pair(u,divide(v,scale),x,U,V,C,S,T,A,B)) return 0;
    /* Cancel Y before taking the quadratic norm of a denominator.
       Otherwise P can occur twice before the rational reduction. */
    E factor=op(c)==DIV?qf_remove68(right(c),y):0;
    E g=mul(factor?divide(left(c),factor):mul(c,y),power_int(w,power_shift));
    /* Write w=(A/B)^m * (U+VY)/C. After j-1 gcds, N/gcd(N,N')
       contains precisely the roots of order >=j, once. Take multiples of
       m on the denominator. In the numerator include orders m*j-1
       too, transferring the missing factor to C (simple poles).
       R,M temporarily hold A^(m-r),B^(m-r) for a=r/m. */
    E lift=one();
    int m=den(a);
    for(int h=0;h<2;h++) {
        QPoly *t=h?C:U,*z=h?M:R;
        qp_set(z,one());
        if(h) {
            lift=divide(one(),lift);
            if(C->d<m) continue;
            *N=*C;
        } else {
            if(V->d<m-1 || (U->d<m-1 && !qp_zero(U))) continue;
            if(!qp_gcd(N,U,V)) return 0;
        }
        for(int j=1;N->d;j++) {
            if(!qp_deriv(S,N) || !qp_gcd(T,N,S)) return 0;
            if(!((j+!h)%m)) {
                if(!qp_div(S,N,T)) return 0;
                /* Keep numerator factors primitive over Z to avoid
                   raising an artificial leading denominator to m. */
                if(!h) for(int l=0;l<S->d;l++)
                    if(!qp_scale(S,integer(den(S->c[l])))) return 0;
                lift=mul(lift,qp_expr(S,x));
                for(int k=m;k>0;k--) {
                    if(!h && k==1 && (!qp_gcd(D,S,T) || !qp_scale(D,S->c[S->d]) || !qp_div(Q,S,D) ||
                       !qp_mul(C,C,Q))) return 0;
                    QPoly *b=!h && k==1?D:S;
                    if(!qp_div(t,t,b) || (!h && !qp_div(V,V,b)) ||
                       (k>num(a) && !qp_mul(z,z,b))) return 0;
                }
            }
            *N=*T;
        }
    }
    int d=P->d,i=weight(U,0),j=weight(V,d),e=i>j?i:j;
    if(j<0) return 0;
    /* Divide a factored numerator before expanding the quadratic
       pair. Otherwise two cancelling factors can exceed ROOT_DEG. */
    if(R->d) {
        E b=qp_expr(R,x),t=left(g);
        g=op(g)==DIV && op(t)==MUL?
            divide(mul(left(t),divide(right(t),b)),right(g)):divide(g,b);
    }
    QPoly *wide=NULL;
    Overflow high={0};
    if(quadratic_parts(g,x,y,&u,&v)) {
        if(!clear_pair(mul(u,scale),v,x,H,H+1,Q,S,T,A,B)) return 0;
    } else {
        /* When Y^2 is polynomial, split g into a polynomial pair
           and a proper fraction at infinity. Only the polynomial
           pair is reduced in the leading-term loop. */
        wide=work->proper; high.dense.p=work->high;
        if(Z->d || M->d) return 0;
        CasCheckpoint state=cas_checkpoint();
        if(!qf_split_pair(g,x,y,C,Q,H,wide,&high.dense)) {
            cas_rewind(state.mem,state.pool);
            high.dense.count=0;
            high.sparse=surd_split626(g,x,y,C,Q,H,wide);
            if(!high.sparse) return 0;
        }
    }
    y=mul(y,scale);
    /* Cancel C^2 against the common denominator before multiplying.
       Dense numerators can already fill all 32 coefficient slots. */
    if(!wide && (C->d || M->d) && (!qp_mul(S,C,C) || !qp_mul(S,S,M) || !qp_gcd(T,Q,S) || !qp_div(S,S,T) ||
       !qp_div(Q,Q,T) || !qp_mul(H,H,S) || !qp_mul(H+1,H+1,S))) return 0;

    /* Y=p1*y also changes a possible G*y into (G/p1)*Y.
       Carry this extra denominator through the pole bound, even
       if clearing C^2 already cancelled it in the input. */
    if(Z->d && (!qp_mul(H,H,Z) || !qp_mul(H+1,H+1,Z) || !qp_mul(Q,Q,Z)))
        return 0;
    if(!qp_mul(L,P,V) || !qp_mul(L+2,P,U) || !qp_deriv(S,P) ||
       !qp_scale(S,rat(1,2)) || !qp_mul(T,V,S) || !qp_deriv(R,V) ||
       !qp_mul(R,R,P) || !qp_addmul(R,T,0,one()) || !qp_scale(R,a) ||
       !qp_deriv(R+1,U) || !qp_scale(R+1,a) || !qp_mul(R+2,R+1,P) ||
       !qp_mul(N,U,S) || !qp_addmul(R+2,N,0,one())) return 0;
    L[3]=L[0]; R[3]=R[0];
    if(!qp_addmul(R+3,T,0,one())) return 0;
    bool norm=qp_mul(N,U,U) && qp_mul(M,L,V) && qp_addmul(N,M,0,integer(-1));
    if(norm && qp_zero(N)) return 0;
    *M=*U; /* Save U before scaling the derivative columns by Q. */
    if(C->d) {
        /* C^2 d(W^a) W^(1-a)=a(C d(U+VY)-(U+VY)dC). */
        if(!qp_deriv(S,C) || !qp_scale(S,neg(a))) return 0;
        for(int h=0;h<4;h++)
            if(!qp_mul(T,L+h,S) || !qp_mul(R+h,R+h,C) ||
               !qp_addmul(R+h,T,0,one()) || (!wide && !qp_mul(L+h,L+h,C))) return 0;
    }
    E result[2]={z(),z()},tail=z();
    /* Split even a small numerator if multiplying L by Q would
       overflow. In either split path we keep H+proper/Q and leave
       both derivative columns unscaled until the pullback. */
    /* In a sparse split keep C factored out of L. A derivative
       column is multiplied only when its monomial is needed. */
    int deferred=wide?C->d:0;
    if(!wide && (L->d+Q->d>ROOT_DEG || L[2].d+Q->d>ROOT_DEG)) {
        wide=work->proper;
        for(int h=0;h<2;h++) {
            wide[h]=H[h];
            if(!qp_divrem(wide+h,Q,H+h)) return 0;
        }
    }
    const QPoly *parts[]={P,N,Q,M,V,H,H+1,C,P,N,wide};
    qp_set(D,one());
    if(Q->d && !wide) {
        /* Remove one copy of Q at ordinary poles. At a simple
           branch of Y, dx/Y is regular and H0 divisible by x-c
           leaves at worst a simple pole for a single Q factor.
           At a simple zero of K=U+VY away from P, V is a unit.
           V*H = V*H0-U*H1+H1*K, so vanishing of the difference
           cancels the pole of Z^(-k) on the ramified sheet.
           Keep the old bound when the two branch loci coincide. */
        if(!norm || !qp_deriv(S,Q) || !qp_gcd(T,Q,S) || !qp_div(S,Q,T) ||
           !qp_gcd(T,S,P)) return 0;
        if(T->d && qp_div(Z,H,T) && qp_gcd(Z,N,T) && !Z->d && qp_div(&A->p,P,T))
            parts[8]=&A->p;
        else if(!qp_div(S,S,T)) return 0;
        if(!qp_gcd(T,S,N)) return 0;
        if(T->d && qp_mul(Z,V,H) && qp_mul(&A->q,M,H+1) &&
           qp_addmul(Z,&A->q,0,integer(-1)) && qp_div(Z,Z,T) && qp_div(&A->q,N,T))
            parts[9]=&A->q;
        else if(!qp_div(S,S,T)) return 0;
        if(!qp_gcd(T,S,C) || !qp_div(S,S,T) ||
           !qp_div(D,Q,S) || !qp_deriv(T,D)) return 0;
        if(!qp_mul(Z,S,T)) return 0;
        for(int h=0;h<4;h++)
            if(!qp_mul(T,L+h,Z) || !qp_mul(L+h,L+h,Q) || !qp_mul(R+h,R+h,Q) ||
               !qp_addmul(R+h,T,0,integer(-1))) return 0;
        if(!qp_mul(H,H,D) || !qp_mul(H+1,H+1,D)) return 0;
    }
    /* Weight(x)=2, weight(Y)=d. A unique heavier term in W
       fixes the leading row. A tie with full norm degree still
       has an invertible leading matrix on the two sheets. */
    int growth=e-2*C->d;
    /* Resonance requires a nonnegative monomial weight 2j or
       2j+d in the numerator of the primitive. */
    E shift=mul(a,integer(growth));
    int budget=128;
    int base=is_int_num(shift)?2*D->d-num(shift):-1;
    for(;;) {
        tick();
        if(high.sparse && --budget<0) return 0;
        int l=block_weight(H,&high,0,0),r=block_weight(H,&high,1,d),row=l<r,top=row?r:l;
        if(top<0) {
            if(!wide || (qp_zero(wide) && qp_zero(wide+1))) break;
            goto pull;
        }
        if((i==j && (!norm || e!=N->d)) ||
           ((growth<0 || D->d) && base>=0 &&
            (!(base&1) || ((d&1) && base>=d)))) {
            if(wide) goto pull;
            int gap=i==j && norm?e-N->d:0;
            int bound=top+2-d-e-2*(Q->d+C->d)+2*gap;
            if(bound<2*(D->d+C->d)) bound=2*(D->d+C->d);
            CasCheckpoint check_saved=cas_checkpoint();
            int saved=check_saved.pool,mem=check_saved.mem;
            if(!coupled(L,R,H,bound,result,x)) {
                cas_rewind(mem,saved);
                goto pull;
            }
            break;
        }
        int deg=(top-row*d)/2;
        E target=block_at(H,&high,row,deg);
        int col=row^(i>j);
        if(i==j) {
            /* At equal weight the exponent multiplying both
               leading columns is the same. Project H onto the
               first one with (-V,U)/N. Q and C are monic.
               If this part is zero only the Y column remains. */
            E t=sub(mul(M->c[M->d],block_at(H,&high,1,(top-d)/2)),
                    mul(V->c[V->d],block_at(H,&high,0,top/2)));
            if(!exact(t)) return 0;
            col=zero(t);
            if(!col) target=mul(divide(t,N->c[e]),L[row].c[L[row].d]);
        }
        int at=2*col+row;
        int k=deg-L[at].d+1-deferred;
        /* For W tending to zero, the constant coefficient of
           W^a may belong to a proper rational pullback instead. */
        if(!k && !col && growth<0 && Q->d && !D->d) goto pull;
        if(k<0) {
            /* A leftover need not be non-elementary. Recover a rational
               differential on W^(1/m) before returning undecided. */
pull:
            if((high.dense.count || high.sparse) && (l>2*ROOT_DEG || r>2*ROOT_DEG+d)) return 0;
            if(Q->d && norm && N->d) {
                /* Undo the derivative of 1/D for a pure pullback. */
                if(D->d) {
                    if(!qp_deriv(S,D)) return 0;
                    for(int r=0;r<2;r++)
                        if(!qp_mul(T,L+r,S) || !qp_mul(R+r,R+r,D) ||
                           !qp_addmul(R+r,T,0,one())) return 0;
                }
                if(mark()-live>96) {
                    QPoly *keep[]={P,N,Q,M,V,H,H+1,C,D,R,R+1,wide,wide?wide+1:NULL};
                    E roots[]={a,w,lift,y,result[0],result[1]};
                    keep_pull(live,keep,roots);
                    a=roots[0]; w=roots[1]; lift=roots[2]; y=roots[3];
                    result[0]=roots[4]; result[1]=roots[5];
                }
                if((tail=quadratic_pull(parts,R,L,a,mul(lift,power(w,rat(1,m)))))) break;
            }
            return 0;
        }
        E b=add_product(qp_at(R+at,deg-k),integer(k),L[at].c[L[at].d]);
        if(!exact(b) || zero(b)) goto pull;
        E t=divide(target,b);
        if(!exact(t) || zero(t)) return 0;
        result[col]=add(result[col],mul(t,power_int(x,k)));
        for(int h=0;h<2;h++) {
            int m=2*col+h;
            if(!extend(H+h,&high,h,R+m,k,neg(t),T)) return 0;
            if(k) for(int z=0;z<=deferred;z++) {
                E c=mul_int(-k,t);
                if(deferred) c=mul(c,C->c[z]);
                if(!extend(H+h,&high,h,L+m,k-1+z,c,T)) return 0;
            }
        }
    }
    E body=add_product(result[0],result[1],y);
    E scaled=mul(body,mul(power_int(lift,num(a)),power(w,a)));
    E ans=add(divide(scaled,qp_expr(D,x)),tail);
    return contains_kind(ans,REAL)?0:ans;
}
