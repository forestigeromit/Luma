/* Exact positive-dimensional families. A row of a solution lists
   coordinates in the requested order. Coordinates equal to their own
   label are free. A factor equal to zero is an OR, equations are AND.
   Never return a partial union after an inconclusive branch. */
#include "qfield.h"
#include "literal733.h"
#ifdef CAS_GIII
enum { FAMILIES=64, STEPS=256 };
typedef struct {
    int m,n,work,count;
    E *vars,*rows;
    bool mixed;
} Search;

static bool exact(E f) {
    tick();
    int k=op(f);
    if(k==NUM || k==VAR) return true;
    if(k==NEG || (k==DIV && op(right(f))==NUM)) return exact(left(f));
    if(k==POW) return cas_exact_den(right(f))==1 &&
        num(right(f))>0 && exact(left(f));
    return (k==ADD || k==SUB || k==MUL) && exact(left(f)) && exact(right(f));
}

/* B lies in A if inserting B's coordinates for the free labels of A
   reproduces B exactly. Missing an identity may leave redundant rows,
   but a sampled coincidence can never make a whole component disappear. */
static bool includes(Search *s,const E *a,const E *b) {
    for(int i=0;i<s->n;i++) if(a[i]!=s->vars[i]) {
        E t=a[i];
        for(int j=0;j<s->n;j++)
            if(a[j]==s->vars[j] && b[j]!=a[j] && depends(t,a[j]))
                t=subst(t,a[j],b[j]);
        if(t!=b[i] || contains_kind(t,REAL)) return false;
    }
    return true;
}

static bool record(Search *s,E *row) {
    int n=s->n;
    for(int i=0;i<n;i++) if(contains_kind(row[i],REAL)) return false;
    int save=mark();
    for(int j=0;j<s->count;) {
        E *a=s->rows+n*j;
        if(includes(s,a,row)) { rewind_pool(save); return true; }
        if(includes(s,row,a)) {
            s->count--;
            memmove(a,a+n,(s->count-j)*n*sizeof(E));
        } else j++;
    }
    rewind_pool(save);
    if(s->count==FAMILIES) return false;
    memcpy(s->rows+n*s->count++,row,n*sizeof(E));
    return true;
}

static E *copy(const E *a,int n) {
    return memcpy(scratch(n*sizeof(E)),a,n*sizeof(E));
}

/* If another equation is a polynomial multiple of the pivot it
   vanishes on the entire fibre, even with free parameters. Never
   divide by a coefficient whose nonzero status is undecided. */
static bool consequence(Search *s,E f,E x,const E *p,int d) {
    int m=polynomial_order(f,x);
    if(m<d || m>2*d) return false;
    int mem=scratch_mark();
    E *q=cas_dense_poly(f,x,&m);
    for(int j=m;j>=d;j--) {
        E scale=divide(q[j],p[d]);
        if(contains_kind(scale,REAL)) {scratch_release(mem);return false;}
        for(int k=0;k<d;k++)
            q[j-d+k]=cas_sub_mul(q[j-d+k],scale,p[k]);
    }
    bool ok=true;
    for(int i=0;ok && i<d && i<=m;i++) {
        E a=q[i];
        ok=isint(a,0) || (!contains_kind(a,REAL) && s->n<=QF_DIM &&
                          qf_multivariate(a,s->vars,s->n)==1);
    }
    scratch_release(mem);
    return ok;
}

/* A constant residual is a constraint, not a new unknown. For rational
   arguments use exact parity and injectivity, never a tolerance on the
   difference of two evaluated transcendentals. */
static int residual(E f) {
    int k=op(f);
    if(k==PI || k==EULER || k==IMAG || k==EXP) return 1;
    if(k==NUM) return num(f)?1:-1;
    E u=left(f),v=right(f);
    if(k==NEG || k==ABS || k==SQRT) return residual(u);
    if((k==SIN || k==SINH) && op(u)==NUM) return num(u)?1:-1;
    if((k==COS || k==COSH) && op(u)==NUM) return 1;
    if(k!=SUB && k!=ADD) return 0;
    if(k==SUB && u==v) return -1;
    int t=op(u);
    if(op(v)!=t || (t!=SIN && t!=COS && t!=EXP && t!=SINH && t!=COSH))
        return 0;
    E a=left(u),b=left(v);
    if(op(a)!=NUM || op(b)!=NUM) return 0;
    if(t==COS || t==COSH) return k==SUB && (a==b || a==neg(b))?-1:1;
    if(t==EXP) return k==SUB && a==b?-1:1;
    return a==(k==SUB?b:neg(b))?-1:1;
}
extern bool cas_power_fibre(E,int,E *);
static bool search(Search *s,E *eq,E *row,int depth) {
    tick();
    if(depth>24 || --s->work<0) return false;
    int n=s->n,m=s->m,split=-1,active=0;
    for(int i=0;i<m;i++) {
        E f=eq[i];
        while(op(f)==NEG || (op(f)==POW && cas_exact_num(right(f))>0) ||
            (op(f)==DIV && op(right(f))==NUM)) f=left(f);
        eq[i]=f;
        if(op(f)==NUM) {
            if(num(f)) return true; /* inconsistent */
            continue;
        }
        if(contains_kind(f,REAL)) return false;
        if(s->mixed && !contains_kind(f,VAR)) {
            int test=residual(f);
            if(test>0) return true;
            if(test<0) {eq[i]=integer(0); continue;}
        }
        if(op(f)==MUL) split=i;
        active++;
    }
    if(!active) return record(s,row);
    if(split>=0) {
        E f=eq[split];
        for(int h=0;h<2;h++) {
            int mem=scratch_mark();
            E *next=copy(eq,m);
            next[split]=h?right(f):left(f);
            if(!search(s,next,row,depth+1)) return false;
            scratch_release(mem);
        }
        return true;
    }
    /* Recover a variable occurring in just one row first. Eliminating
       a shared coordinate prematurely can turn an algebraic projection
       into a transcendental equation. */
    for(int degree=1;degree<=(s->mixed?8:4);degree++)
    for(int pass=0;pass<1+(s->mixed && degree==1);pass++)
    for(int j=0;j<n;j++) {
        E x=s->vars[j];
        if(row[j]!=x) continue;
        if(s->mixed && degree==1) {
            int uses=0;
            for(int i=0;i<m;i++) uses+=depends(eq[i],x);
            if((uses>1)!=pass) continue;
        }
        for(int i=0;i<m;i++) {
            if(polynomial_order(eq[i],x)!=degree) continue;
            int mem=scratch_mark(),d;
            E *p=cas_dense_poly(eq[i],x,&d);
            if(!d && p[0]!=eq[i]) {
                eq[i]=p[0];
                scratch_release(mem);
                return search(s,eq,row,depth+1);
            }
            bool ok=d==degree && op(p[d])==NUM && num(p[d]);
            bool drop=d>1,constant=true,pure=true;
            for(int j=0;j<d;j++) {
                if(op(p[j])!=NUM) constant=false;
                if(j && !isint(p[j],0)) pure=false;
            }
            if(d>2 && !(s->mixed && constant) && !pure) ok=false;
            if(!ok) { scratch_release(mem); continue; }
            /* When another row depends on this coordinate, either prove
               that it vanishes identically or substitute EVERY root into
               the remaining rows. A zero leading coefficient can then
               leave a free variable instead of losing the branch. */
            if(drop) for(int k=0;k<m;k++)
                if(k!=i && depends(eq[k],x) && !consequence(s,eq[k],x,p,d)) {
                    drop=false; break;
                }
            if(d>1 && !drop && (!constant || (!s->mixed && d>2))) {
                scratch_release(mem); continue;
            }
            E y[8];
            if(d==1) y[0]=divide(neg(p[0]),p[1]);
            else if(d==2 && pure) {
                E c=p[0];
                E a=op(c)==SUB?sub(right(c),left(c)):neg(c);
                y[1]=unary(SQRT,divide(a,p[2]));
                y[0]=neg(y[1]);
            } else if(d>2 && pure && !constant) {
                if(!cas_power_fibre(divide(neg(p[0]),p[d]),d,y)) return false;
            } else if(poly_roots(p,d,y)!=d) return false;
            scratch_release(mem);
            for(int h=0;h<d;h++) {
                bool seen=false;
                for(int j=0;j<h;j++) if(y[h]==y[j]) seen=true;
                if(seen) continue;
                if(contains_kind(y[h],REAL)) return false;
                E *next=copy(eq,m),*tuple=copy(row,n);
                for(int k=0;k<m;k++) {
                    if(k==i || (drop && depends(eq[k],x))) next[k]=integer(0);
                    else if(depends(eq[k],x)) next[k]=subst(eq[k],x,y[h]);
                }
                for(int k=0;k<n;k++)
                    if(depends(tuple[k],x)) tuple[k]=subst(tuple[k],x,y[h]);
                if(!search(s,next,tuple,depth+1)) return false;
                scratch_release(mem);
            }
            return true;
        }
    }
    return false;
}

static E collect(E *eq,E *vars,int m,int n,bool mixed) {
    CasCheckpoint check_save=cas_checkpoint();
    int save=check_save.pool,mem=check_save.mem;
    Search s={.m=m,.n=n,.work=STEPS,.vars=vars,.mixed=mixed};
    s.rows=scratch_try(n*FAMILIES*sizeof(E));
    E result=0;
    if(s.rows && search(&s,copy(eq,m),vars,0)) {
        if(!s.count && (m<n || mixed)) return fail("No solution");
        bool free=false;
        for(int j=0;j<s.count*n;j++) if(s.rows[j]==vars[j%n]) free=true;
        /* Keep the specialized isolated-root solvers and their ordering. */
        if(free || mixed) for(int j=s.count-1;j>=0;j--)
            result=cons(list(s.rows+j*n,n),result);
    }
    scratch_release(mem);
    if(!result) rewind_pool(save);
    return result;
}

E cas_families(E *eq,E *vars,int m,int n) {
    if(n<2 || m>32 || n>24) return 0;
    for(int i=0;i<m;i++) if(!exact(eq[i])) return 0;
    return collect(eq,vars,m,n,false);
}

/* A positive radical less a positive rational can round to zero
   even when its norm is an exact nonzero rational. Rationalize the
   dangerous difference before selecting linear-system pivots. */
E cas_solve_pivot724(E f) {
    if(op(f)!=SUB) return f;
    E a=left(f),b=right(f);
    Rate r;
    bool reverse=lit_read733(a,&r);
    if(reverse) { E t=a;a=b;b=t; }
    else if(!lit_read733(b,&r)) return f;
    if(r.n<=0) return f;
    E root=a,scale=integer(1);
    if(op(a)==MUL && cas_exact_den(left(a))==1 && num(left(a))>0) {
        scale=left(a); root=right(a);
    }
    if(op(root)!=SQRT || cas_exact_den(left(root))!=1 || num(left(root))<=0 ||
       fabs(numeric(f,0,0))>1.e-8*((double)r.n/r.d)) return f;
    int saved=mark();
    E d=lit_power733(integer64(r.d),2),n=lit_power733(integer64(r.n),2);
    E h=lit_power733(scale,2);
    if(h) h=lit_combine733(MUL,h,left(root));
    if(d && h) h=lit_combine733(MUL,h,d);
    E norm=n && h && d?lit_combine733(SUB,reverse?n:h,reverse?h:n):0;
    if(!norm) { rewind_pool(saved);return f; }
    /* Keep the norm as a quotient. Its denominator can exceed 64 bits. */
    return retain_expr(saved,divide(norm,node(MUL,add(a,b),d)));
}

/* Only operators defined throughout the complex domain may be
   substituted before branch selection. Poles stay with csolve. */
bool cas_total724(int k) {
    return k==SIN || k==COS || k==SINH || k==COSH || k==EXP ||
           k==ABS || k==SQRT || k==RE_FN || k==IM_FN || k==CONJ_FN;
}
static bool admissible(E f,E *vars,int n,bool *mixed) {
    tick();
    int k=op(f);
    if(k<ADD) return k==VAR || k==NUM || k==PI || k==EULER || k==IMAG;
    if(cas_total724(k)) {
        if(!*mixed) for(int j=0;j<n;j++)
            if(depends(left(f),vars[j])) { *mixed=true; break; }
        return admissible(left(f),vars,n,mixed);
    }
    if(k==NEG || (k==DIV && op(right(f))==NUM) ||
       (k==POW && cas_exact_den(right(f))==1 && num(right(f))>0))
        return admissible(left(f),vars,n,mixed);
    return (k==ADD || k==SUB || k==MUL) &&
        admissible(left(f),vars,n,mixed) && admissible(right(f),vars,n,mixed);
}
E cas_triangle724(E *eq,E *vars,int m,int n) {
    if(n<2 || m>32 || n>24) return 0;
    bool mixed=false;
    for(int i=0;i<m;i++) if(!admissible(eq[i],vars,n,&mixed)) return 0;
    return mixed?collect(eq,vars,m,n,true):0;
}
#endif
