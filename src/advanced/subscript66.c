#include "integrate.h"
#ifdef CAS_GIII
/* A subscript references one cons cell, not a copy of the list.
   Unknown indices or unknown containers stay in the expression until
   the corresponding substitution.  Errors in a yet unselected branch
   are likewise checked when the branch becomes active. */
static E pending(E value,E index,bool guarded,const char *error) {
    return guarded?node(SUBSCRIPT,value,index):fail(error);
}
E cas_pick(E value,E index,bool guarded) {
    tick();
    int k=op(value);
    if(k==NO_REAL || k==DIVERGES || k==NO_SOLUTION || k==NO_DIAG)
        return guarded?value:cas_branch_error(k);
    if(k==PIECE) {
        E arms=right(value);
        return piece(left(value),cas_pick(left(arms),index,true),cas_pick(right(arms),index,true));
    }
    if(k!=VAR && k!=LIST && k!=SUBSCRIPT && k!=SOLUTION_TABLE)
        return pending(value,index,guarded,"Need list");
    if(!cas_scalar_input(index) || contains_kind(index,INF) || contains_kind(index,IMAG))
        return pending(value,index,guarded,"Need integer index");
    if(contains_kind(index,VAR)) return node(SUBSCRIPT,value,index);
    double d=numeric(index,0,0);
    if(!isfinite(d) || floor(d)!=d || (op(index)==NUM && den(index)!=1))
        return pending(value,index,guarded,"Need integer index");
    if(k==SOLUTION_TABLE) {
        /* Preserve every bit of a typed integer beyond the double
           significand. An approximate index must be unambiguous. */
        bool exact=op(index)==WIDE || op(index)==NUM;
        if(!exact && (d<1 || d>9007199254740991.))
            return pending(value,index,guarded,"Index out of range");
        E entry=cas_solution_pick(value,exact?num64(index):(int64_t)d);
        return entry?entry:pending(value,index,guarded,"Index out of range");
    }
    if(d<1 || d>UINT16_MAX) return pending(value,index,guarded,"Index out of range");
    if(k!=LIST) return node(SUBSCRIPT,value,integer((int)d));
    E entry=nth(value,(int)d-1);
    return entry?entry:pending(value,index,guarded,"Index out of range");
}
/* A list fixes its own finite range.  For the common a[k] and
   a[k,j] cases consume its spine exactly once.  The recursion groups
   the arithmetic in a balanced tree so both stack depth and the
   expression depth grow logarithmically. */
typedef struct { E f,x,rows,col; int op; } Selection;
static E combine(Selection *s,int64_t first,int count) {
    tick();
    if(count==1) {
        E i=integer64(first);
        if(!s->rows) return subst(s->f,s->x,i);
        E y=left(s->rows);
        s->rows=right(s->rows);
        if(s->col) y=cas_pick(y,subst(s->col,s->x,i),false);
        return depends(y,s->x)?subst(y,s->x,i):y;
    }
    int saved=mark(),half=count/2;
    E a=combine(s,first,half);
    E b=combine(s,first+half,count-half);
    E y=binary(s->op,a,b);
    return mark()-saved>160?retain_expr(saved,y):y;
}
static bool literal(E f) {return op(f)==WIDE || (cas_exact_den(f)==1);}
E cas_index_fold(int kind,E f,E x,E lo,E hi) {
    if(!literal(lo) || !literal(hi) || !contains_kind(f,SUBSCRIPT)) return 0;
    int64_t l=num64(lo),h=num64(hi);
    if(h<l) return integer(kind==FINITE_PRODUCT);
    Selection s={f,x,0,0,kind==FINITE_PRODUCT?MUL:ADD};
    E base=f;
    if(op(base)==SUBSCRIPT && op(left(base))==SUBSCRIPT) {
        s.col=right(base);
        base=left(base);
    }
    if(op(base)==SUBSCRIPT && op(left(base))==LIST && right(base)==x) {
        s.rows=left(base);
        if(l<1 || h>length(s.rows)) return fail("Index out of range");
        for(int j=1;j<l;j++) s.rows=right(s.rows);
    } else {
        /* Leave a long expression without a known container as a sum
           until the data are supplied. Don't materialize arbitrary
           index expansions for an unresolved length or nested binder. */
        if(!depends(f,x) || (uint64_t)h-(uint64_t)l>=1024 ||
           contains_kind(f,FINITE_SUM) || contains_kind(f,FINITE_PRODUCT)) return 0;
        if(!contains_kind(f,LIST) && h-l>=32) return 0;
    }
    int saved=mark();
    E value=combine(&s,l,(int)(h-l+1));
    if(op(value)==REAL && !contains_kind(f,REAL) && kind==FINITE_PRODUCT) {
        rewind_pool(saved);
        return cas_finite_fold(kind,f,x,lo,hi);
    }
    return retain_expr(saved,value);
}
#endif
