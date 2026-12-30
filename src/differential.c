/* Exact coefficient matching for differential equations. Small rationals
   stay in the ordinary CAS pool. Retry from the original matrix with
   multiprecision arithmetic if a pivot or product no longer fits. */
#include "integrate.h"

static bool empty(E a) { return !a || isint(a,0); }

/* A row is either discarded, or contributes a pivot and its trailing
   entries. Keep the pivots indexed by their first nonzero column. Even
   when rows arrive out of order this gives the usual leftmost pivots,
   with the same free variables set to zero. */
static int eliminate(const E *src,int rows,int n,E *y) {
    int rank=rows<n?rows:n;
    size_t cells=(size_t)rank*(2*n+3-rank)/2;
    E **basis=scratch(n*sizeof *basis+(cells+n+1)*sizeof(E));
    E *w=(E *)(basis+n),*next=w+n+1;
    E z=integer(0);
    for(int i=0;i<rows;i++,src+=n+1) {
        tick();
        for(int j=0;j<=n;j++) w[j]=src[j]?src[j]:z;
        int base=mark(),j;
        for(j=0;j<n;j++) if(!empty(w[j])) {
            const E *u=basis[j];
            if(!u) {
#ifdef CAS_GIII
                cas_retain_many(base,w+j,n+1-j);
#endif
                basis[j]=next;
                memcpy(next,w+j,(n+1-j)*sizeof(E));
                next+=n+1-j;
                break;
            }
            tick();
            E c=divide(w[j],u[0]);
            if(op(c)!=NUM) return 0;
            for(int k=j+1;k<=n;k++) if(!empty(u[k-j])) {
                E t=mul(c,u[k-j]);
                if(op(t)!=NUM) return 0;
                w[k]=sub(w[k],t);
                if(op(w[k])!=NUM) return 0;
            }
#ifdef CAS_GIII
            if(mark()>base+48) cas_retain_many(base,w+j+1,n-j);
#endif
        }
        if(j==n) {
            if(!empty(w[n])) return 2;
            rewind_pool(base);
        }
    }
    for(int i=n-1;i>=0;i--) {
        E *u=basis[i];
        if(!u) { y[i]=z; continue; }
        int base=mark();
        E rhs=u[n-i];
        for(int j=i+1;j<n;j++) if(!empty(u[j-i]) && !empty(y[j])) {
            E t=mul(u[j-i],y[j]);
            if(op(t)!=NUM) return 0;
            rhs=sub(rhs,t);
            if(op(rhs)!=NUM) return 0;
        }
        y[i]=divide(rhs,u[0]);
        if(op(y[i])!=NUM) return 0;
        y[i]=retain_expr(base,y[i]);
    }
    return 1;
}
int exact_solve(const E *a,int rows,int n,E *y) {
    if(rows<1 || n<1) return 0;
    /* No contradiction can be reported before all entries are exact. */
    for(int i=0;i<rows*(n+1);i++) if(a[i] && op(a[i])!=NUM) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    int status=0;
#ifdef CAS_GIII
    /* For a tall full-rank system a modular image can prove a nonzero
       augmented minor, or propose a unique solution. curve_linear
       verifies that solution in Q. A rank drop is inconclusive. */
    if(n>=8 && n<=34 && rows>=n) {
        extern int curve_linear(const E *,int,int,E *);
        status=curve_linear(a,rows,n,y);
    }
#endif
    if(!status) status=eliminate(a,rows,n,y);
    scratch_release(mem);
    if(status!=1) rewind_pool(saved);
#ifdef CAS_GIII
    else cas_retain_many(saved,y,n);
#endif
    return status?status:bigsolve(a,rows,n,y);
}
