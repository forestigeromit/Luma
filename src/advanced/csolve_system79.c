/* Complex systems. Eliminate exact affine rows over the existing
   multiquadratic field. Preserve free columns and lift all points of
   the resulting line, or every independent power, in input order. */
#include "integrate.h"

extern bool cas_mq_rref79(E *a,int rows,int cols);
extern E cas_mq_value79(E f,E *imag);
extern int curve_linear(const E *,int,int,E *);
static E exact(E f) { return cas_mq_value79(f,NULL); }
extern E cas_exact_cx629(E f);
extern bool cas_power_fibre(E value,int n,E *out);

typedef struct {
    E *x,*eq,*a,*value,*rest;
    int n,m,rows,remain,last,*power;
} System;
static E zero(void) { return integer(0); }
static E one(void) { return integer(1); }

/* A failed recognition means unknown, never zero. */
static E clean(E f) {
    E a=cas_exact_cx629(f);
    E v=exact(a);
    return v?v:a;
}

/* Read a row in the coordinates x_j, or x_j^d for fixed positive d
   per column. A product involving two unknowns stays in the residual. */
static bool read_row(System *s,E f,E *a,bool powers) {
    for(int j=0;j<s->n;j++) {
        int mem=scratch_mark();
        int d=polynomial_order(f,s->x[j]);
        if(d<0 || d>(powers?ROOT_DEG:1)) return false;
        a[j]=zero();
        if(!d) continue;
        E *c=cas_dense_poly(f,s->x[j],&d);
        for(int k=1;k<=d;k++) {
            if(isint(c[k],0)) continue;
            if(!isint(a[j],0) || contains_kind(c[k],VAR)) return false;
            if(powers) {
                if(s->power[j] && s->power[j]!=k) return false;
                s->power[j]=k;
            }
            a[j]=cas_exact_cx629(c[k]);
        }
        f=c[0];
        scratch_release(mem);
    }
    if(contains_kind(f,VAR)) return false;
    a[s->n]=cas_exact_cx629(neg(f));
    return true;
}

/* For Gaussian rationals the real block [A -B; B A] often avoids
   large intermediate norms in dense matrices. A contradictory extra
   row lets the modular solver certify full column rank before exact_solve
   (whose underdetermined convention would otherwise set free axes to 0). */
static bool gaussian(System *s) {
    int n=s->n,m=s->rows,w=2*n+1;
    if(m<n || n>17) return false;
    E *a=scratch_try(((size_t)(2*m+1)*w+2*n)*sizeof(E));
    if(!a) return false;
    E *y=a+(2*m+1)*w;
    for(int i=0;i<m;i++) for(int j=0;j<=n;j++) {
        E b,r=cas_mq_value79(s->a[i*(n+1)+j],&b);
        if(op(r)!=NUM || op(b)!=NUM) return false;
        E *u=a+2*i*w,*v=u+w;
        if(j==n) { u[2*n]=r; v[2*n]=b; }
        else { u[j]=v[j+n]=r; v[j]=b; u[j+n]=neg(b); }
    }
    a[2*m*w+2*n]=one();
    if(curve_linear(a,2*m+1,2*n,y)!=2) return false;
    int status=exact_solve(a,2*m,2*n,y);
    if(status==2) fail("No solution");
    if(status!=1) return false;
    for(int i=0;i<m;i++) {
        E *row=s->a+i*(n+1);
        for(int j=0;j<n;j++) row[j]=integer(i==j);
        row[n]=i<n?cas_add_mul(y[i],y[i+n],node(IMAG,0,0)):zero();
    }
    return true;
}

/* Extract the affine equations, remembering untouched nonlinear rows. */
static bool split(System *s,bool powers) {
    s->rows=s->remain=0;
    int stride=s->n+1;
    for(int i=0;i<s->m;i++) {
        tick();
        CasCheckpoint cp=cas_checkpoint();
        E *row=s->a+s->rows*stride;
        if(!read_row(s,s->eq[i],row,powers)) {
            cas_rewind(cp.mem,cp.pool);
            if(powers) return false;
            s->rest[s->remain++]=s->eq[i];
        } else {
            scratch_release(cp.mem);
            cas_retain_many(cp.pool,row,stride);
            s->rows++;
        }
    }
    if(!s->rows) return s->n==1 && !powers;
    /* If a single variable carries the largest power, leave it free
       when possible. Translating x^d into (a+b*y)^d would hide a
       binomial and inflate each of the d radical expressions. */
    int end=s->n-1,best=1;
    s->last=end;
    for(int i=0;i<s->remain;i++) for(int j=0;j<s->n;j++) {
        int d=polynomial_order(s->rest[i],s->x[j]);
        if(d>best) { best=d; s->last=j; }
    }
    if(s->last!=end) for(int i=0;i<s->rows;i++) {
        E *row=s->a+i*stride,t=row[end];
        row[end]=row[s->last]; row[s->last]=t;
    }
    CasCheckpoint cp=cas_checkpoint();
    if(gaussian(s)) {
        scratch_release(cp.mem);
        cas_retain_many(cp.pool,s->a,s->rows*stride);
        return true;
    }
    cas_rewind(cp.mem,cp.pool);
    return cas_mq_rref79(s->a,s->rows,stride);
}

static int column(System *s,int j) {
    return j==s->n-1?s->last:j==s->last?s->n-1:j;
}

static int substitute(System *s) {
    int rank=0,n=s->n;
    memcpy(s->value,s->x,n*sizeof(E));
    for(int i=0;i<s->rows;i++) {
        E *a=s->a+i*(n+1);
        int j=0;
        while(j<n && isint(a[j],0)) j++;
        if(j==n) {
            if(!isint(a[n],0)) fail("No solution");
            continue;
        }
        E v=cas_exact_cx629(a[n]);
        for(int k=j+1;k<n;k++) if(!isint(a[k],0))
            v=cas_sub_mul(v,cas_exact_cx629(a[k]),s->x[column(s,k)]);
        s->value[column(s,j)]=v;
        rank++;
    }
    return rank;
}

/* Collect a complete fibre over an exact number, suppressing the
   coincident roots above zero. */
static int fibre(E v,int d,E *out) {
    if(d==1 || isint(v,0)) { out[0]=v;return 1; }
    if(d==2) {
        E r=cas_exact_cx629(unary(SQRT,v));
        out[0]=neg(r); out[1]=r;
        return 2;
    }
    int mem=scratch_mark();
    bool ok=cas_power_fibre(v,d,out);
    scratch_release(mem);
    return ok?d:0;
}

static E product(System *s) {
    int count=1,n=s->n;
    E **axes=scratch(n*sizeof(E *));
    for(int j=0;j<n;j++) {
        int d=s->power[j];
        if(!d) return 0;
        axes[j]=scratch(d*sizeof(E));
        d=s->power[j]=fibre(s->value[j],d,axes[j]);
        if(!d) return 0;
        if(count>(CAS_OUTPUT-2)/(2*n+2)/d) fail("Output limit");
        count*=d;
    }
    E out=0;
    while(count) {
        tick();
        int h=--count;
        for(int j=n-1;j>=0;j--) {
            int d=s->power[j];
            s->value[j]=axes[j][h%d];
            h/=d;
        }
        out=cons(n==1?s->value[0]:list(s->value,n),out);
    }
    return out;
}

/* All gcd steps operate on exact field elements. Degree -1 means
   identically zero on the projected line. */
typedef struct { E *c; int d; } Poly;
static void trim(Poly *a) {
    while(a->d>=0 && isint(a->c[a->d],0)) a->d--;
}
static bool gcd_step(Poly *a,Poly b) {
    while(b.d>=0) {
        if(!b.d) fail("No solution");
        while(a->d>=b.d) {
            tick();
            E q=exact(divide(a->c[a->d],b.c[b.d]));
            if(!q) return false;
            for(int i=0;i<b.d;i++) {
                E *v=a->c+(a->d-b.d+i);
                *v=exact(cas_sub_mul(*v,q,b.c[i]));
                if(!*v) return false;
            }
            a->d--;
            trim(a);
        }
        Poly t=*a; *a=b; b=t;
    }
    return true;
}

static int roots(Poly p,E *out) {
    E *a=p.c;
    int d=p.d;
    bool bin=true,real=true;
    for(int i=0;i<d;i++) {
        a[i]=exact(divide(a[i],a[d]));
        if(!a[i]) return 0;
        if(i && !isint(a[i],0)) bin=false;
        if(op(a[i])!=NUM && op(a[i])!=WIDE) real=false;
    }
    a[d]=one();
    if(bin) return fibre(neg(a[0]),d,out);
    if(d==2) {
        E mid=exact(divide(a[1],integer(-2)));
        if(!mid) return 0;
        E delta=exact(sub(mul(mid,mid),a[0]));
        if(!delta) return 0;
        int n=fibre(delta,2,out);
        for(int j=0;j<n;j++) out[j]=clean(add(mid,out[j]));
        return n;
    }
    if(!real) return 0;
    int count=0;
    if(poly_roots(a,d,out)!=d) return 0;
    for(int j=0;j<d;j++) {
        int i=0;
        while(i<count && !same(out[i],out[j])) i++;
        if(i==count) out[count++]=out[j];
    }
    return count;
}

/* When only one coordinate remains free, substitution is a bijection
   onto the affine subspace. Intersect ALL remaining equations there. */
static E line(System *s,int rank) {
    int n=s->n;
    if(rank+1<n) return 0;
    E x=0;
    for(int j=0;j<n;j++) if(s->value[j]==s->x[j]) x=s->x[j];
    Poly g={NULL,-1};
    int base=mark(),mem=scratch_mark();
    E *work=scratch((ROOT_DEG+1)*sizeof(E));
    int keep=scratch_mark();
    for(int i=0;i<s->remain;i++) {
        E f=s->rest[i];
        for(int j=0;j<n;j++) if(x!=s->x[j]) f=subst(f,s->x[j],s->value[j]);
        int d=x?polynomial_order(f,x):0;
        if(d<0 || d>ROOT_DEG) return 0;
        E *a=d?cas_dense_poly(f,x,&d):&f;
        Poly p={a,d};
        for(int k=0;k<=p.d;k++) {
            p.c[k]=exact(cas_exact_cx629(p.c[k]));
            if(!p.c[k]) return 0;
        }
        trim(&p);
        if(!gcd_step(&g,p)) return 0;
        if(g.d>=0) {
            if(g.c!=work) memcpy(work,g.c,(g.d+1)*sizeof(E));
            g.c=work;
            cas_retain_many(base,work,g.d+1);
        } else rewind_pool(base);
        scratch_release(keep);
    }
    if(g.d<0) {
        E row=list(s->value,n);
        return x||n==1?row:cons(row,0);
    }
    E *out=scratch(g.d*sizeof(E));
    int count=roots(g,out);
    if(!count) return 0;
    E answer=0;
    while(count) {
        E point=out[--count],row=0;
        if(n>1) for(int j=n-1;j>=0;j--)
            row=cons(clean(subst(s->value[j],x,point)),row);
        answer=cons(n==1?point:row,answer);
    }
    scratch_release(mem);
    return answer;
}

static E exact_system(E equations,E variables,int m,int n) {
    System s={.m=m,.n=n};
    s.x=scratch(n*sizeof(E)); s.eq=scratch(m*sizeof(E));
    for(int j=0;j<n;j++,variables=right(variables)) s.x[j]=left(variables);
    for(int i=0;i<m;i++,equations=right(equations)) {
        E e=left(equations);
        s.eq[i]=op(e)==EQ?sub(left(e),right(e)):e;
    }
    s.value=scratch(n*sizeof(E));
    s.rest=scratch(m*sizeof(E));
    s.a=scratch((size_t)m*(n+1)*sizeof(E));
    s.power=scratch(n*sizeof(int));
    CasCheckpoint cp=cas_checkpoint();
    if(split(&s,false)) {
        int rank=substitute(&s);
        if(!s.remain) return list(s.value,n);
        E result=line(&s,rank);
        if(result) return result;
    }
    cas_rewind(cp.mem,cp.pool);
    if(m>=n && split(&s,true) && substitute(&s)==n) return product(&s);
    return 0;
}

/* Even parameter-only divisions require their own excluded set. */
extern E cas_csolve_clear718(E,E,E *);
extern bool cas_solve_value(E,CasRoot *);
/* Substitute a candidate simultaneously, keeping arithmetic intact so
   the exact field conversion sees the original cancellation. */
static E at_row(E f,E labels,E row) {
    tick();
    int k=op(f);
    if(k==VAR) {
        for(E p=labels,q=row;p;p=right(p),q=right(q))
            if(left(p)==f) return left(q);
        return f;
    }
    if(k<ADD || !contains_kind(f,VAR)) return f;
    E a=at_row(left(f),labels,row),b=at_row(right(f),labels,row);
    return node(k,a,b);
}
/* Bound the sum of absolute terms before evaluating a residual.
   A rounded near-zero cannot certify an excluded root. */
static double norm(E f) {
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==REAL) return fmax(1.,fabs(scalar(f)));
    if(k==NEG) return norm(a);
    if(k==ADD || k==SUB) return norm(a)+norm(b);
    if(k==MUL) return norm(a)*norm(b);
    if(k==POW && cas_exact_den(b)==1 && num(b)>0)
        return pow(norm(a),num(b));
    CasRoot z;
    return cas_solve_value(f,&z)?hypot(z.x,z.y):NAN;
}
static bool nonzero(E t) {
    /* The same exact radical on both sides cancels even if the
       field reader cannot represent that extension. */
    if(op(t)==SUB && left(t)==right(t) && !contains_kind(t,REAL)) return false;
    E z=exact(t);
    if(z) return !isint(z,0);
    CasRoot u;
    if(!cas_solve_value(t,&u) || !isfinite(u.x) || !isfinite(u.y) ||
       !(hypot(u.x,u.y)>1.e-9*norm(t))) fail("System unresolved");
    return true;
}
/* An at() replay can turn a symbolic denominator into a constant
   whose value is zero. Visit both sides, even inside a zero product,
   before the ordinary polynomial simplifier can discard either one. */
bool cas_solve_poles719(E f,bool validate) {
    bool found=false;
    while(op(f)==LIST) {
        found|=cas_solve_poles719(left(f),validate);
        if(found && !validate) return true;
        f=right(f);
    }
    int k=op(f);
    if(k<ADD) return found;
    tick();
    E a=left(f),b=right(f);
    E d=k==DIV?b:k==POW && op(b)==NUM && num(b)<=0?a:0;
    if(!validate)
        return (d && contains_kind(d,VAR)) ||
               cas_solve_poles719(a,false) || (b && cas_solve_poles719(b,false));
    found|=cas_solve_poles719(a,true);
    if(b) found|=cas_solve_poles719(b,true);
    if(d) {
        if(contains_kind(d,VAR)) return true;
        int base=mark();
        if(!nonzero(d)) fail("No solution");
        rewind_pool(base);
    }
    return found;
}
static E valid(E holes,E labels,E row) {
    E guard=one();
    for(E p=holes;p;p=right(p)) {
        int base=mark();
        E t=at_row(left(p),labels,row);
        if(contains_kind(t,VAR)) {
            /* Rebuild symbolic sums using the ordinary simplifier. */
            E v=left(p);
            for(E q=labels,r=row;q;q=right(q),r=right(r))
                if(left(q)!=left(r) && depends(v,left(q))) v=subst(v,left(q),left(r));
            if(isint(v,0)) { rewind_pool(base); return zero(); }
            if(contains_kind(v,VAR)) {
                guard=retain_expr(base,mul(guard,v));
                continue;
            }
            t=v;
        }
        bool valid=nonzero(t);
        rewind_pool(base);
        if(!valid) return zero();
    }
    return guard;
}

static E none(void) { return node(NO_SOLUTION,0,0); }
/* The general polynomial solver can leave Gaussian quotients such
   as -1/i in lifted coordinates. Reduce only after testing the domain. */
static E reduced(E y) {
    if(!contains_kind(y,IMAG)) return y;
    if(op(y)!=LIST) return cas_exact_cx629(y);
    int n=length(y),j=0,mem=scratch_mark();
    E *a=scratch(n*sizeof(E));
    for(E q=y;q;q=right(q)) a[j++]=cas_exact_cx629(left(q));
    E v=list(a,n);
    scratch_release(mem);
    return v;
}
static E prepend(E point,E tail,int depth) {
    tick();
    if(op(tail)!=PIECE) return cons(point,op(tail)==NO_SOLUTION?0:tail);
    if(depth>10) return fail("Need parameters");
    E b=right(tail);
    return piece(left(tail),prepend(point,left(b),depth+1),
                 prepend(point,right(b),depth+1));
}
static E select_row(E condition,E yes,E no) {
    return isint(condition,1)?yes:piece(node(NE,condition,zero()),yes,no);
}
/* Affine results are one row. Nonlinear systems return a list of
   rows (scalar roots for a single label). Keep this distinction when
   deleting a point and when a parameter changes the result count. */
static E exclude(E y,E vars,E holes,int n) {
    tick();
    if(op(y)==NO_SOLUTION) return y;
    if(op(y)==PIECE) {
        E c=left(y),b=right(y);
        if((op(c)==EQ || op(c)==NE) && !contains_kind(c,VAR)) {
            E d=exact(sub(left(c),right(c)));
            if(d) return exclude(isint(d,0)==(op(c)==EQ)?left(b):right(b),vars,holes,n);
        }
        return piece(c,exclude(left(b),vars,holes,n),
                     exclude(right(b),vars,holes,n));
    }
    if(op(y)!=LIST) fail("System unresolved");
    if(n>1 && op(left(y))!=LIST) {
        if(length(y)!=n) fail("System unresolved");
        E c=valid(holes,vars,y);
        return isint(c,0)?none():select_row(c,reduced(y),none());
    }
    int size=length(y),count=size;
    E *rows=scratch(count*sizeof(E));
    for(E q=y;q;q=right(q)) rows[--count]=left(q);
    E result=none();
    for(int i=0;i<size;i++) {
        E point=rows[i],row=n==1?cons(point,0):point;
        if(op(row)!=LIST || length(row)!=n) fail("System unresolved");
        E c=valid(holes,vars,row);
        if(!isint(c,0)) result=select_row(c,prepend(reduced(point),result,0),result);
    }
    return result;
}

/* A system linear in 1/(a*x+b) per column should not be expanded
   into high-degree polynomials. The map is bijective away from both
   the original pole and the missing value zero of each new column. */
typedef struct { E x,d,a,b,value; } Column;
static E coordinate(E f,Column *cols,int n) {
    tick();
    if(!contains_kind(f,VAR)) return f;
    int k=op(f);
    E a=left(f),b=right(f);
    bool plain=k==VAR;
    if(plain || (k==DIV && contains_kind(b,VAR)) || (k==POW && isint(b,-1))) {
        if(k==DIV && contains_kind(a,VAR)) return 0;
        E d=plain?f:k==DIV?b:a;
        for(int j=0;j<n;j++) {
            Column *c=cols+j;
            if(!depends(d,c->x)) continue;
            E key=plain?one():d;
            if(c->d && c->d!=key) return 0;
            if(!c->d && !plain) {
                if(cas_solve_poles719(d,true) || polynomial_order(d,c->x)!=1) return 0;
                int deg,mem=scratch_mark();
                E *p=cas_dense_poly(d,c->x,&deg);
                if(deg!=1 || !(c->a=exact(p[1])) || ! (c->b=exact(p[0])) ||
                   isint(c->a,0)) return 0;
                scratch_release(mem);
            }
            c->d=key;
            return k==DIV?mul(a,c->x):c->x;
        }
        return 0;
    }
    if(k==NEG) {
        E v=coordinate(a,cols,n);
        return v?neg(v):0;
    }
    if((k!=EQ && (k<ADD || k>DIV)) ||
       (k==MUL && contains_kind(a,VAR) && contains_kind(b,VAR))) return 0;
    E u=coordinate(a,cols,n),v=coordinate(b,cols,n);
    return u && v?node(k,u,v):0;
}

static E reciprocal(E eq,E vars,int m,int n) {
    Column *cols=scratch(n*sizeof(Column));
    int i=0;
    for(E p=vars;p;p=right(p)) cols[i++]=(Column){.x=left(p)};
    E *rows=scratch(m*sizeof(E));
    for(int j=0;j<m;j++,eq=right(eq))
        if(!(rows[j]=coordinate(left(eq),cols,n))) return 0;
    int inverses=0;
    for(int j=0;j<n;j++) inverses+=cols[j].a!=0;
    if(inverses<2) return 0;
    E y=exact_system(list(rows,m),vars,m,n);
    if(op(y)!=LIST || length(y)!=n || op(left(y))==LIST) return 0;
    E outer=one(),inner=one();
    bool family=false;
    E *out=scratch(n*sizeof(E));
    for(int j=0;j<n;j++,y=right(y)) {
        Column *c=cols+j;
        c->value=left(y);
        if(c->value==c->x) {
            family=true;
            if(c->a) outer=mul(outer,c->d);
        }
    }
    for(int j=0;j<n;j++) {
        Column *c=cols+j;
        E t=c->value;
        if(t!=c->x) {
            for(int h=0;h<n;h++) {
                Column *r=cols+h;
                if(r->a && r->value==r->x && depends(t,r->x))
                    t=subst(t,r->x,divide(one(),r->d));
            }
            if(c->a) {
                if(contains_kind(t,VAR)) inner=mul(inner,t);
                else if(!nonzero(t)) fail("No solution");
                t=clean(divide(sub(divide(one(),t),c->b),c->a));
            }
        }
        out[j]=t;
    }
    E result=list(out,n);
    if(!family) result=cons(result,0);
    return select_row(outer,select_row(inner,result,none()),none());
}

static E polynomial_system(E equations,E variables,int m,int n,bool rational) {
    for(E q=equations;q;q=right(q)) {
        E f=left(q),a=op(f)==EQ?left(f):f,b=op(f)==EQ?right(f):zero();
        for(E p=variables;p;p=right(p))
            if(polynomial_order(a,left(p))<0 || polynomial_order(b,left(p))<0) {
                if(n>1) return algebra("solve",(E[]){equations,variables},2);
                return fail("Not polynomial");
            }
    }
    if(rational || contains_kind(equations,IMAG)) {
        CasCheckpoint cp=cas_checkpoint();
        E v=exact_system(equations,variables,m,n);
        scratch_release(cp.mem);
        if(v) return retain_expr(cp.pool,v);
        rewind_pool(cp.pool);
    }
    E args[]={equations,variables};
    return algebra("solve",args,2);
}

E cas_csolve_system79(E equations,E variables) {
    if(op(equations)!=LIST || op(variables)!=LIST) return fail("Need lists");
    int m=length(equations),n=length(variables);
    if(m<1 || n<1) return fail("System size");
    for(E v=variables;v;v=right(v)) {
        E x=left(v);
        if(op(x)!=VAR) return fail("Need variables");
        for(E p=variables;p!=v;p=right(p))
            if(left(p)==x) return fail("Repeated variable");
    }
    bool rational=false;
    for(E q=equations;q;q=right(q)) {
        E f=left(q),a=op(f)==EQ?left(f):f,b=op(f)==EQ?right(f):zero();
        if(!cas_scalar_input(a) || !cas_scalar_input(b) ||
           contains_kind(f,INF)) return fail("Need equality");
        if(cas_solve_poles719(f,true)) rational=true;
    }
    if(!rational) return polynomial_system(equations,variables,m,n,false);
    if(n>1) {
        CasCheckpoint cp=cas_checkpoint();
        E mapped=reciprocal(equations,variables,m,n);
        scratch_release(cp.mem);
        if(mapped) return retain_expr(cp.pool,mapped);
        rewind_pool(cp.pool);
    }
    E holes=0;
    E polys=cas_csolve_clear718(equations,variables,&holes);
    E y=polynomial_system(polys,variables,m,n,true);
    if(holes) y=exclude(y,variables,holes,n);
    return op(y)==NO_SOLUTION?fail("No solution"):y;
}
