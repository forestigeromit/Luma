/* Triangular decomposition in Q[y][x]. A slice either allows the
   zeros of a square-free polynomial or excludes them. Split the slice
   before pseudo-division: specializing a vanishing leading coefficient
   after division can introduce points or erase a complete fibre. */
#include "qfield.h"

typedef struct { int d; QPoly *c; } Bivariate;
typedef struct { QPoly q; bool finite; } Slice;
typedef struct {
    Bivariate *original;
    int equations,count;
    bool strict;
    E pairs;
} System;
typedef CasRoot Cx;
extern bool cas_power_fibre(E value,int n,E *out);
extern bool cas_solve_value(E f,Cx *out);

static E one(void) { return integer(1); }
static void trim(Bivariate *p) {
    while(p->d && qp_zero(p->c+p->d)) p->d--;
}
static bool square_free(QPoly *out,const QPoly *p) {
    if(p->d<2 || squarefree_mod(p->c,p->d)) { *out=*p; return true; }
    QPoly d,g;
    return qp_deriv(&d,p) && qp_gcd(&g,p,&d) && qp_div(out,p,&g);
}

/* Intersect the current slice with f(y)=0, where f is not identically zero. */
static bool zeros(QPoly *out,const Slice *s,const QPoly *f) {
    if(s->finite) return qp_gcd(out,&s->q,f);
    QPoly g;
    *out=*f;
    while(s->q.d && out->d) {
        if(!qp_gcd(&g,&s->q,out)) return false;
        if(!g.d) break;
        if(!qp_div(out,out,&g)) return false;
    }
    return square_free(out,out);
}

static bool reduced(QPoly *p,const Slice *s) {
    return !s->finite || p->d<s->q.d || qp_divrem(p,&s->q,NULL);
}

/* Replace f by prem(f,g). At every point still allowed, lc(g) is
   nonzero, so together with g=0 this is an equivalence. */
static bool remainder_x(Bivariate *f,const Bivariate *g,const Slice *s) {
    while(f->d>=g->d) {
        int offset=f->d-g->d;
        tick();
        for(int i=0;i<f->d;i++) {
            QPoly u,v;
            if(!qp_mul(&u,g->c+g->d,f->c+i)) return false;
            if(i>=offset && (!qp_mul(&v,f->c+f->d,g->c+i-offset) ||
                !qp_addmul(&u,&v,0,integer(-1)))) return false;
            if(!reduced(&u,s)) return false;
            f->c[i]=u;
        }
        f->d--;
        trim(f);
    }
    return true;
}

static Cx muladd(Cx a,Cx b,Cx c) {
    return (Cx){a.x*b.x-a.y*b.y+c.x,a.x*b.y+a.y*b.x+c.y};
}
static double norm(Cx a) { return hypot(a.x,a.y); }

/* Check each original polynomial using complex arithmetic. A failed
   residual invalidates the entire projection, never just this row. */
static bool verify(const System *sys,Cx x,Cx y) {
    double ax=norm(x),ay=norm(y);
    for(int k=0;k<sys->equations;k++) {
        const Bivariate *p=sys->original+k;
        Cx f={0,0};
        double scale=0;
        for(int i=p->d;i>=0;i--) {
            tick();
            Cx a={0,0};
            double b=0;
            for(int j=p->c[i].d;j>=0;j--) {
                double c=scalar(p->c[i].c[j]);
                a=muladd(a,y,(Cx){c,0});
                b=b*ay+fabs(c);
            }
            f=muladd(f,x,a);
            scale=scale*ax+b;
        }
        double r=norm(f);
        if(!isfinite(scale) || !isfinite(r) || r>2e-8*scale) return false;
    }
    return true;
}

/* The defining polynomials are already square-free. Numerical
   coalescence cannot be treated as evidence of a repeated root. */
static bool values(const E *roots,int n,Cx *v) {
    for(int i=0;i<n;i++) {
        if(!cas_solve_value(roots[i],v+i)) return false;
        for(int j=0;j<i;j++) {
            Cx delta={v[i].x-v[j].x,v[i].y-v[j].y};
            if(norm(delta)<=1e-11*(norm(v[i])+norm(v[j]))) return false;
        }
    }
    return true;
}

/* Common roots for an overdetermined one-variable problem. Reuse
   the same exact intersections and keep distinct roots only. */
E cas_common_roots(E *eq,int n,E x) {
    Slice s={0};
    qp_set(&s.q,one());
    for(int i=0;i<n;i++) {
        int space=scratch_mark(),d=polynomial_order(eq[i],x);
        if(d<0 || d>ROOT_DEG) return fail("System unresolved");
        E *a=cas_dense_poly(eq[i],x,&d);
        QPoly p={.d=d},q;
        for(int j=0;j<=d;j++) {
            if(op(a[j])!=NUM) return fail("System unresolved");
            p.c[j]=a[j];
        }
        scratch_release(space);
        if(qp_zero(&p)) continue;
        if(!zeros(&q,&s,&p)) return fail("System unresolved");
        if(!q.d) return fail("No solution");
        s.q=q; s.finite=true;
    }
    if(!s.finite) return fail("All values");
    E *r=scratch(s.q.d*sizeof(E));
    Cx *v=scratch(s.q.d*sizeof(Cx));
    if(poly_roots(s.q.c,s.q.d,r)!=s.q.d || !values(r,s.q.d,v))
        return fail("System unresolved");
    return list(r,s.q.d);
}

/* The leading coefficient is a unit on q=0. For quadratics, separate
   the double-root locus before evaluating any radical expressions. */
static bool fibres(System *sys,Bivariate *f,const QPoly *q,bool twice) {
    int n=q->d;
    if(!n) return true;
    int space=scratch_mark();
    int d=f->d;
    QPoly *c=scratch((d+1)*sizeof *c);
    for(int j=0;j<=d;j++) {
        c[j]=f->c[j];
        if(!qp_divrem(c+j,q,NULL)) return false;
    }
    QPoly discriminant;
    if(d==2 && !twice) {
        QPoly v,g;
        if(!qp_mul(&v,c,c+2) || !qp_mul(&discriminant,c+1,c+1) ||
           !qp_addmul(&discriminant,&v,0,integer(-4)) ||
           !qp_divrem(&discriminant,q,NULL) ||
           !qp_gcd(&g,q,&discriminant)) return false;
        if(g.d==n) twice=true;
        else if(g.d) {
            if(!qp_div(&v,q,&g)) return false;
            bool ok=fibres(sys,f,&g,true) && fibres(sys,f,&v,false);
            scratch_release(space);
            return ok;
        }
    }
    /* On x^d=A(y), exactly one distinct x survives at a zero of A
       and d survive elsewhere. Split using polynomial gcd, before any
       potentially rounded substitution into A. */
    bool binomial=d>2;
    for(int j=1;j<d;j++) if(!qp_zero(c+j)) binomial=false;
    if(binomial && !qp_zero(c)) {
        QPoly g,v;
        if(!qp_gcd(&g,q,c)) return false;
        if(g.d) {
            if(g.d==q->d || !qp_div(&v,q,&g)) return false;
            bool ok=fibres(sys,f,&g,false) && fibres(sys,f,&v,false);
            scratch_release(space);
            return ok;
        }
    }
    E *ys=scratch(n*sizeof *ys),*xs=scratch(d*sizeof *xs);
    Cx *vy=scratch(n*sizeof *vy),*vx=scratch(d*sizeof *vx);
    if(poly_roots(q->c,n,ys)!=n || !values(ys,n,vy)) return false;
    for(int i=0;i<n;i++) {
        E y=ys[i];
        int count=1;
        if(d==1) xs[0]=divide(neg(qp_expr(c,y)),qp_expr(c+1,y));
        else if(d==2) {
            E b=neg(qp_expr(c+1,y)),a=mul(integer(2),qp_expr(c+2,y));
            if(twice) xs[0]=divide(b,a);
            else {
                E r=unary(SQRT,qp_expr(&discriminant,y));
                xs[0]=divide(sub(b,r),a);
                xs[1]=divide(add(b,r),a);
                count=2;
            }
        } else if(binomial) {
            if(qp_zero(c)) xs[0]=integer(0);
            else {
                int m=scratch_mark();
                E a=divide(neg(qp_expr(c,y)),qp_expr(c+d,y));
                if(!cas_power_fibre(a,d,xs)) return false;
                count=d;
                scratch_release(m);
            }
        } else {
            QPoly a;
            a.d=d;
            for(int j=0;j<=d;j++)
                if(op(a.c[j]=qp_expr(c+j,y))!=NUM) return false;
            if(!square_free(&a,&a)) return false;
            count=poly_roots(a.c,a.d,xs);
            if(count!=a.d) return false;
        }
        if(!values(xs,count,vx)) return false;
        for(int j=0;j<count;j++) {
            if(!verify(sys,vx[j],vy[i])) return false;
            sys->pairs=cons(node(PAIR,xs[j],y),sys->pairs);
            sys->count++;
        }
    }
    scratch_release(space);
    return true;
}

static Bivariate *copy_system(const Bivariate *old,int n) {
    Bivariate *v=scratch(n*sizeof *v);
    for(int i=0;i<n;i++) {
        size_t size=(old[i].d+1)*sizeof(QPoly);
        v[i].d=old[i].d;
        v[i].c=scratch(size);
        memcpy(v[i].c,old[i].c,size);
    }
    return v;
}

/* Every ordinary step drops a degree or removes one equation. Recurse
   only for a genuine split of the parameter set. The exceptional and
   regular slices are disjoint, even when several pivots vanish together. */
static bool solve_slice(System *sys,Bivariate *p,int n,Slice *s) {
    while(n) {
        tick();
        int pivot=0;
        for(int i=1;i<n;i++) {
            if(p[i].d<p[pivot].d || (p[i].d==p[pivot].d &&
               p[i].c[p[i].d].d<p[pivot].c[p[pivot].d].d)) pivot=i;
        }
        Bivariate *f=p+pivot;
        QPoly *lead=f->c+f->d;
        if(!f->d) {
            if(!qp_zero(lead)) {
                QPoly q;
                if(!zeros(&q,s,lead)) return false;
                if(!q.d) return true;
                s->q=q; s->finite=true;
            }
            *f=p[--n];
            continue;
        }
        if(lead->d) {
            int save=scratch_mark();
            Slice *bad=scratch(sizeof *bad);
            bad->finite=true;
            if(!zeros(&bad->q,s,lead)) return false;
            if(bad->q.d) {
                if(s->finite && bad->q.d==s->q.d) {
                    f->d--; trim(f);
                    scratch_release(save);
                    continue;
                }
                Bivariate *copy=copy_system(p,n);
                copy[pivot].d--; trim(copy+pivot);
                Slice *child=scratch(sizeof *child);
                *child=*bad;
                if(!solve_slice(sys,copy,n,child)) return false;
                if(s->finite) {
                    if(!qp_div(&s->q,&s->q,&bad->q)) return false;
                } else if(!qp_mul(&s->q,&s->q,&bad->q)) return false;
            }
            scratch_release(save);
        }
        /* A monomial's leading factor is now a unit. Avoid raising
           it to a large power during the next pseudo-division. */
        if(lead->d) {
            int i=0;
            while(i<f->d && qp_zero(f->c+i)) i++;
            if(i==f->d) qp_set(lead,one());
        }
        if(n==1) {
            if(!s->finite) return fail("Free solution branch");
            return fibres(sys,f,&s->q,false);
        }
        if(!remainder_x(p+(pivot?0:1),f,s)) return false;
    }
    return fail("Free solution branch");
}

static bool read_system(System *sys,E *eq,E x,E y) {
    sys->original=scratch(sys->equations*sizeof(Bivariate));
    for(int i=0;i<sys->equations;i++) {
        Bivariate *p=sys->original+i;
        int d=polynomial_order(eq[i],x);
        if(d<0 || d>ROOT_DEG) return false;
        p->c=scratch((d+1)*sizeof(QPoly));
        int save=scratch_mark();
        E *v=cas_dense_poly(eq[i],x,&d);
        p->d=d;
        for(int k=0;k<=d;k++) {
            int degree=polynomial_order(v[k],y);
            if(degree<0 || degree>ROOT_DEG) return false;
            int temp=scratch_mark();
            E *a=cas_dense_poly(v[k],y,&degree);
            p->c[k].d=degree;
            for(int j=0;j<=degree;j++) {
                E v=a[j];
                if(op(v)==REAL && !sys->strict) {
                    double b=scalar(v);
                    int den=1;
                    while(den<(1<<30) && fabs(b)<2147483647 && b!=trunc(b)) {
                        b*=2; den*=2;
                    }
                    if(fabs(b)>2147483647 || b!=trunc(b)) return false;
                    v=rat((int)b,den);
                }
                if(op(v)!=NUM) return false;
                p->c[k].c[j]=v;
            }
            scratch_release(temp);
        }
        trim(p);
        scratch_release(save);
    }
    return true;
}

/* Keep the existing order by the surviving real coordinate. Restore
   generation order for complex points and ties. */
static int collect(const System *s,int index,E **output,int stride) {
    int count=s->count;
    if(!count) return fail("No solution");
    if(count>(CAS_OUTPUT-2)/(2*stride+2)) return fail("Output limit");
    E *rows=*output=scratch((size_t)stride*count*sizeof(E));
    E tail=s->pairs;
    for(int i=count-1;i>=0;i--,tail=right(tail)) {
        E pair=left(tail);
        rows[i*stride+index]=left(pair);
        rows[i*stride+1-index]=right(pair);
    }
    for(int i=1;i<count;i++) {
        E *r=rows+i*stride;
        E x=r[index],y=r[1-index];
        double v=numeric(y,0,0);
        if(!isfinite(v)) continue;
        int j=i;
        while(j && !(numeric(r[1-index-stride],0,0)<=v)) {
            tick();
            r[0]=r[-stride]; r[1]=r[1-stride];
            r-=stride; j--;
        }
        r[index]=x; r[1-index]=y;
    }
    return count;
}

/* If F_y=a F_x identically then F(x,y)=F(x+a*y,0). Two independent
   forms let us solve two small polynomials instead of one eliminant
   whose degree and coefficients can be much larger. */
static bool form(const Bivariate *p,E *slope,QPoly *q) {
    int d=p->d;
    if(!d || p->c[d].d || p->c[d-1].d>1) return false;
    E a=divide(qp_at(p->c+d-1,1),cas_scale(d,p->c[d].c[0]));
    if(op(a)!=NUM) return false;
    for(int j=0;j<d;j++) {
        QPoly v=p->c[j+1],t;
        if(!qp_deriv(&t,p->c+j) || !qp_scale(&v,cas_scale(j+1,a)) ||
           !qp_addmul(&t,&v,0,integer(-1)) || !qp_zero(&t)) return false;
    }
    *slope=a;
    q->d=d;
    for(int i=0;i<=d;i++) q->c[i]=p->c[i].c[0];
    return square_free(q,q);
}

static bool independent_forms(System *s) {
    E a,b;
    QPoly u,v;
    if(s->equations!=2 || !form(s->original,&a,&u) ||
       !form(s->original+1,&b,&v) || a==b) return false;
    E d=sub(a,b);
    if(op(d)!=NUM || isint(d,0)) return false;
    E *r=scratch(u.d*sizeof(E)),*t=scratch(v.d*sizeof(E));
    Cx *z=scratch((u.d+v.d)*sizeof(Cx));
    if(poly_roots(u.c,u.d,r)!=u.d || !values(r,u.d,z) ||
       poly_roots(v.c,v.d,t)!=v.d || !values(t,v.d,z+u.d)) return false;
    for(int i=0;i<u.d;i++) for(int j=0;j<v.d;j++) {
        E x=divide(sub(mul(a,t[j]),mul(b,r[i])),d);
        E y=divide(sub(r[i],t[j]),d);
        Cx p,q;
        if(!cas_solve_value(x,&p) || !cas_solve_value(y,&q) || !verify(s,p,q))
            return false;
        s->pairs=cons(node(PAIR,x,y),s->pairs);
        s->count++;
    }
    return true;
}

int cas_polynomial_pair(E *eq,E *vars,int m,E **output,int stride) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    bool exact=false;
    for(int i=0;i<2;i++) {
        System s={.equations=m};
        if(read_system(&s,eq,vars[i],vars[1-i])) {
            exact=true;
            if(m==2 && (s.original[0].d>2 || s.original[1].d>2)) {
                CasCheckpoint check_start=cas_checkpoint();
                int start=check_start.pool,space=check_start.mem;
                if(independent_forms(&s)) {
                    scratch_release(mem);
                    return collect(&s,i,output,stride);
                }
                cas_rewind(space,start);
                s.pairs=s.count=0;
            }
            Slice slice={0};
            qp_set(&slice.q,one());
            if(solve_slice(&s,copy_system(s.original,m),m,&slice)) {
                scratch_release(mem);
                return collect(&s,i,output,stride);
            }
        }
        cas_rewind(mem,saved);
    }
    return exact?fail("System unresolved"):0;
}


/* Two quadrics in one affine chart. Check first that their degree-two
   parts share no projective zero: the leading pair covers [1:0], the
   univariate gcd covers [u:1]. Thus no direction is missing and there
   is no common curve. A second exact solve excludes every base point
   at which the third polynomial would vanish as well. */
static bool chart_complete(const Bivariate *p)
{
    QPoly v[2],g;
    for(int j=0;j<2;j++,p++) {
        if(p->d>2) return false;
        v[j].d=2;
        for(int i=0;i<3;i++) {
            if(i<=p->d && p->c[i].d>2-i) return false;
            v[j].c[i]=i>p->d?integer(0):qp_at(p->c+i,2-i);
        }
        while(v[j].d && isint(v[j].c[v[j].d],0)) v[j].d--;
    }
    return (v[0].d==2 || v[1].d==2) && qp_gcd(&g,v,v+1) && !g.d;
}

/* When zeros is requested, the third polynomial is a discriminant
   or the value of a power. Count the exceptional fibres exactly. */
int cas_slice_pairs(E *eq,E *vars,E **output,int *zeros)
{
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    for(int i=0;i<2;i++) {
        System s={.equations=3,.strict=true};
        if(read_system(&s,eq,vars[i],vars[1-i]) &&
           (zeros || chart_complete(s.original))) {
            CasCheckpoint check_save=cas_checkpoint();
            int save=check_save.pool,space=check_save.mem;
            Slice t={0};
            qp_set(&t.q,one());
            bool ok=solve_slice(&s,copy_system(s.original,3),3,&t);
            if(zeros) *zeros=s.count;
            else if(s.count) ok=false;
            cas_rewind(space,save);
            if(ok) {
                s.pairs=s.count=0;
                Slice r={0};
                qp_set(&r.q,one());
                s.equations=2;
                if(solve_slice(&s,copy_system(s.original,2),2,&r) && s.count) {
                    scratch_release(mem);
                    return collect(&s,i,output,2);
                }
            }
        }
        cas_rewind(mem,saved);
    }
    return 0;
}
