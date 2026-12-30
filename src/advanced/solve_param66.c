/* Linear equations over a polynomial coefficient ring. Never invert a
   parameter-dependent pivot before separating its zero set. The two
   cases are ordinary piece() expressions, so copying an answer preserves
   the exceptional solutions even after its evaluation history is gone. */
#include "qfield.h"
#ifdef CAS_GIII
typedef struct {
    E *vars,t;
    int rows,cols,*pivots,budget;
} System;
static E none(void) { return node(NO_SOLUTION,0,0); }
static E z(void) { return integer(0); }
static bool fixed(E f) {
    int k=op(f);
    return k==NUM || k==WIDE || k==PI || k==EULER || k==IMAG || k==EULERG;
}

/* Column elimination below only multiplies and subtracts. An opaque
   function or a parameter-dependent divisor may have its own excluded
   inputs; never silently include those in a branch. */
static bool polynomial(E f,E *variable) {
    tick();
    if(fixed(f)) return true;
    int k=op(f);
    if(k==VAR) {
        if(!*variable) *variable=f;
        else if(*variable!=f) *variable=z();
        return true;
    }
    if(k==SIN || k==COS || k==SINH || k==COSH || k==EXP || k==ABS) {
        *variable=z(); /* keep opaque coefficients out of Q(t) */
        return polynomial(left(f),variable);
    }
    if(k==NEG || (k==DIV && fixed(right(f))) ||
       (k==POW && cas_exact_den(right(f))==1 && num(right(f))>0))
        return polynomial(left(f),variable);
    return (k==ADD || k==SUB || k==MUL) &&
        polynomial(left(f),variable) && polynomial(right(f),variable);
}

/* Suppress identically zero residuals such as a*b-b*a. A failed
   identity check leaves the exact condition in place. */
static bool collect(E f,E *x,int *n,int depth) {
    if(depth>6) return false;
    if(op(f)==VAR) {
        for(int i=0;i<*n;i++) if(x[i]==f) return true;
        if(*n==QF_DIM) return false;
        x[(*n)++]=f;
        return true;
    }
    return op(f)<ADD || (collect(left(f),x,n,depth+1) &&
                         collect(right(f),x,n,depth+1));
}

/* On a nonsingular branch, cancellation in Q(t) is valid. It also
   identifies polynomial zero rows, including after fraction-free steps. */
static E normal(E f,E t) {
    if(op(f)==REAL) return fail("Need parameters");
    if(!t && (op(f)==SUB || op(f)==ADD) && scratch_available()>12288) {
        int n=0;
        E x[QF_DIM];
        if(collect(f,x,&n,0) && n && qf_multivariate(f,x,n)==1) return z();
    }
    if(!t || fixed(f) || f==t) return f;
    QFrac q;
    int save=mark();
    if(qf_read(f,t,&q)) return qf_expr(&q,t);
    rewind_pool(save);
    return f;
}
static E test(E a) {
    while(op(a)==NEG || (op(a)==POW && cas_exact_num(right(a))>0)) a=left(a);
    if(op(a)==SUB) return node(EQ,left(a),right(a));
    return node(EQ,a,z());
}

static E answer(System *s,E *a,int r) {
    int n=s->cols-1;
    E *values=memcpy(scratch(n*sizeof(E)),s->vars,n*sizeof(E));
    for(int i=r-1;i>=0;i--) {
        E *p=a+i*s->cols;
        int j=s->pivots[i];
        E y=p[n];
        for(int k=j+1;k<n;k++) if(!isint(p[k],0)) y=cas_sub_mul(y,p[k],values[k]);
        values[j]=normal(divide(y,p[j]),s->t);
    }
    E result=list(values,n);
    for(int i=s->rows-1;i>=r;i--) {
        E b=a[i*s->cols+n];
        if(isint(b,0)) continue;
        if(fixed(b)) return none();
        for(int k=0;k<r;k++) if(b==a[k*s->cols+s->pivots[k]]) return none();
        result=piece(test(b),result,none());
    }
    return result;
}

/* Split simple exceptional parameters into individual rational values.
   Leave higher-degree or irrational zero sets as exact equalities. */
static int rational_zeros(E f,E t,E *roots) {
    if(!t) return 0;
    if(f==t) { roots[0]=z(); return 1; }
    int degree=polynomial_order(f,t);
    if(degree<1 || degree>2) return 0;
    int mem=scratch_mark();
    E *p=cas_dense_poly(f,t,&degree);
    int count=0;
    if(degree==1 && op(p[1])==NUM && op(p[0])==NUM) {
        roots[0]=divide(neg(p[0]),p[1]);
        count=1;
    } else if(degree==2 && op(p[2])==NUM && op(p[1])==NUM && op(p[0])==NUM) {
        E d=sub(mul(p[1],p[1]),mul(integer(4),mul(p[2],p[0])));
        if(op(d)==NUM && num(d)>=0) {
            E h=unary(SQRT,d),w=mul(integer(2),p[2]);
            if(op(h)==NUM) {
                roots[0]=divide(sub(h,p[1]),w);
                roots[1]=divide(neg(add(h,p[1])),w);
                count=roots[1]==roots[0]?1:2;
            }
        }
    }
    scratch_release(mem);
    for(int i=0;i<count;i++) if(!fixed(roots[i])) return 0;
    return count;
}

static E reduce(System *s,E *a,int r,int j,int depth) {
    tick();
    int m=s->rows,n=s->cols;
    int i;
    for(;;j++) {
        if(j==n-1 || r==m) return answer(s,a,r);
        int candidate=-1;
        for(i=r;i<m;i++) {
            E v=a[i*n+j];
            if(isint(v,0)) continue;
            if(candidate<0 || fixed(v)) candidate=i;
            if(fixed(v)) break;
        }
        if(candidate!=-1) { i=candidate; break; }
    }
    E *p=a+r*n;
    if(i!=r) for(int k=j;k<n;k++) {
        E tmp=p[k]; p[k]=a[i*n+k]; a[i*n+k]=tmp;
    }
    E lead=p[j],roots[2]={0},solutions[2];
    bool known=fixed(lead);
    for(int k=0;k<r && !known;k++)
        known=lead==a[k*n+s->pivots[k]];
    E local=s->t;
    int count=0;
    if(!known) {
        if(depth>=16 || --s->budget<0) return fail("Need parameters");
        if(!local) {
            if(!polynomial(lead,&local) || op(local)!=VAR) local=0;
        }
        int nr=rational_zeros(lead,local,roots);
        if(!nr) roots[0]=0;
        count=nr?nr:1;
        for(int h=0;h<count;h++) {
            int mem=scratch_mark();
            E *b=memcpy(scratch(m*n*sizeof(E)),a,m*n*sizeof(E));
            if(nr) {
                /* Specialize every row, including earlier pivot rows.
                   Incompatible zeros are outside this branch. */
                for(int k=0;k<m*n;k++) if(!fixed(b[k]))
                    b[k]=subst(b[k],local,roots[h]);
            }
            b[r*n+j]=z();
            bool possible=true;
            for(int k=0;k<r;k++) if(isint(b[k*n+s->pivots[k]],0)) possible=false;
            solutions[h]=possible?reduce(s,b,r,j,depth+1):none();
            scratch_release(mem);
        }
    }
    s->pivots[r]=j;
    for(i=r+1;i<m;i++) {
        E *b=a+i*n;
        E v=b[j];
        if(isint(v,0)) continue;
        b[j]=z();
        for(int k=j+1;k<n;k++)
            b[k]=normal(sub(mul(lead,b[k]),mul(v,p[k])),s->t);
    }
    E result=reduce(s,a,r+1,j+1,depth+!known);
    for(int h=count-1;h>=0;h--) {
        E c=roots[h]?node(EQ,local,roots[h]):test(lead);
        result=piece(c,solutions[h],result);
    }
    return result;
}

static E affine(E *a,E *vars,int m,int n) {
    E t=0;
    for(int i=0;i<m*(n+1);i++) if(!polynomial(a[i],&t)) return 0;
    if(n>24) return fail("Need parameters");
    int mem=scratch_mark();
    System s={vars,op(t)==VAR?t:0,m,n+1,scratch(n*sizeof(int)),48};
    for(int i=0;i<m*(n+1);i++) a[i]=normal(a[i],s.t);
    E result=reduce(&s,a,0,0,0);
    scratch_release(mem);
    return result;
}

E cas_param_linear(E *a,E *vars,int m,int n) {
    E result=affine(a,vars,m,n);
    if(op(result)==NO_SOLUTION) return fail("No solution");
    return result;
}

/* A polynomial scale can make an entire higher-degree equation
   disappear. Solve the remaining factor without expanding its powers. */
E cas_param_scale(E f,E x) {
    int k=op(f);
    E part=(k==ADD || k==SUB)?left(f):f;
    if(op(part)!=MUL) return 0;
    E c=left(part),body=right(part),t=0;
    if(depends(c,x)) { c=right(part); body=left(part); }
    if(depends(c,x) || !depends(body,x) || !polynomial(c,&t) || !t) return 0;
    if(k==ADD || k==SUB) {
        if(right(f)!=c) return 0;
        body=binary(k,body,integer(1));
    }
    E other=algebra("solve",(E[]){body,x},2);
    return piece(test(c),cons(x,0),other);
}

/* A quadratic can become linear, constant, or the zero polynomial.
   Carry the full lower-degree answer on its exceptional set. */
E cas_param_quadratic(E *p,E x) {
    E t=0;
    for(int i=0;i<=2;i++) if(!polynomial(p[i],&t)) return 0;
    E a=p[2],b=p[1],c=p[0];
    E only=0;
    polynomial(a,&only);
    if(op(only)==VAR) a=normal(a,only);
    if(isint(a,0)) return cas_param_linear((E[]){b,neg(c)},&x,1,1);
    if(fixed(a)) return 0;
    if(op(a)==VAR) {
        b=subst(b,a,z());
        c=subst(c,a,z());
    }
    E lower=affine((E[]){b,neg(c)},&x,1,1);
    E roots[2];
    if(!lower || poly_roots(p,2,roots)!=2) return 0;
    return piece(test(a),lower,list(roots,2));
}
#endif

