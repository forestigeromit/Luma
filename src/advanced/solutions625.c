/* A finite list of roots, or a Cartesian product of such lists.
   The node is self-contained. No free letters in a copied descriptor
   can later capture variables in the user's workspace. A row [n,c,h,z,a]
   represents z copies of h and the n solutions of (a*(u-h))^n=c, a=1 by default.
   Trailing zero fields are optional. A system lists each tuple once. */
#include "integrate.h"
#ifdef CAS_GIII

static bool exact(E a) { return op(a)==NUM || op(a)==WIDE; }
static bool whole(E a) { return cas_exact_den(a)==1 || op(a)==WIDE; }
static int64_t row_size(E row,bool scalar) {
    if(op(row)!=LIST) return 0;
    int len=length(row);
    if(len<2 || len>5) return 0;
    E p=left(row),c=nth(row,1);
    if(cas_exact_den(p)!=1 || num(p)<1 || !exact(c)) return 0;
    if(len>2 && !exact(nth(row,2))) return 0;
    if(len>4 && (!exact(nth(row,4)) || num64(nth(row,4))<=0)) return 0;
    int z=0;
    if(len>3) {
        E zeros=nth(row,3);
        if(cas_exact_den(zeros)!=1 || (z=num(zeros))<0 || (!scalar && z>1)) return 0;
    }
    if(isint(c,0) && (z || (!scalar && !isint(p,1)))) return 0;
    return (int64_t)num(p)+z;
}
E cas_solution_table(E count,E data) {
    if(!whole(count) || num64(count)<=0 || op(data)!=LIST) return fail("Check solutions");
    int64_t size=1;
    if(op(left(data))==LIST) {
        if(length(data)>26) return fail("System size");
        for(E p=data;p;p=right(p)) {
            tick();
            int64_t n=row_size(left(p),false);
            if(!n || size>INT64_MAX/n) return fail("Check solutions");
            size*=n;
        }
    } else size=row_size(data,true);
    if(size!=num64(count)) return fail("Solution count");
    return node(SOLUTION_TABLE,count,data);
}

/* Match the real-first ordering of sparse_roots. After the negative
   real direction, repeated centre and positive direction, enumerate
   the remaining angles in [0,2*pi). Skip those already emitted.
   Do not construct any of the preceding roots. */
static E point(E row,int64_t i) {
    int n=num(left(row)),z=0;
    E c=nth(row,1),h=integer(0),tail=right(right(row));
    if(tail) {
        h=left(tail);
        if(right(tail)) z=num(left(right(tail)));
    }
    if(isint(c,0)) return h;
    int phase=num64(c)<0;
    int64_t negative=(n&1)==phase;
    if(i>=negative && i<negative+z) return h;
    extern E cas_solution_radius(E,int);
    E r=cas_solution_radius(c,n);
    if(tail && right(tail) && right(right(tail))) r=divide(r,nth(tail,2));
    if(i<negative) return sub(h,r);
    i-=negative+z;
    if(!phase && i==0) return add(h,r);
    /* After removal of the real roots the zero-angle skip cancels
       the positive-root correction in i. Use a signed numerator
       near the end of the circle to keep the rational in range. */
    int64_t a=2*i+phase;
    if(negative && a>=n) a+=2;
    if(a>INT32_MAX) a-=2*(int64_t)n;
    E t=mul(rat((int)a,n),cas_pi());
    E v=add(unary(COS,t),mul(unary(SIN,t),node(IMAG,0,0)));
    return add(h,mul(r,v));
}
E cas_solution_pick(E table,int64_t index) {
    int64_t stride=num64(left(table));
    if(index<=0 || index>stride) return 0;
    E data=right(table);
    if(op(left(data))!=LIST) return point(data,index-1);
    E values[26];
    int n=0;
    for(E p=data;p;p=right(p)) {
        tick();
        int64_t size=row_size(left(p),false);
        stride/=size;
        values[n++]=point(left(p),(index-1)/stride%size);
    }
    return list(values,n);
}
#endif
