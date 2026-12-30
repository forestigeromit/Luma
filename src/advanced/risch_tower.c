/* Eliminate dependent exponential and logarithmic generators before
   Hermite reduction. A failed construction is not a negative decision. */
#include "dfield.h"

enum { PRIVATE_NAMES='Z'-'D' };

typedef struct {
    E original,constant,image,offset;
    E *coordinates;
} Atom;

typedef struct {
    QFrac pivot;
    E *combination;
    E original,constant,back,shift;
    Field field;
    int divisor;
} Generator;

typedef struct {
    E x;
    int count,rank,capacity;
    bool shifted;
    Atom *atoms;
    Generator *basis;
} Tower;

static E zero(void) { return integer(0); }
static E one(void) { return integer(1); }

/* Only Q(x) arguments are admitted here. In particular a symbolic
   parameter may not be mistaken for a rational number. */
static bool rational(E f,E x)
{
    if(f==x || op(f)==NUM) return true;
    if(op(f)<ADD || op(f)>NEG) return false;
    if(op(f)==POW && (cas_exact_den(right(f))!=1)) return false;
    return rational(left(f),x) && (!right(f) || rational(right(f),x));
}

static bool collect(Tower *s,E f,int *size)
{
    tick();
    int k=op(f);
    if(f==s->x || k==NUM) return true;
    if(k==EXP || k==LOG || k==EULER) {
        if(!s->atoms) { (*size)++; return true; }
        for(int i=0;i<s->count;i++) if(s->atoms[i].original==f) return true;
        E arg=k==EULER?one():left(f);
        if(k==LOG && op(arg)==ABS) arg=left(arg);
        if(!rational(arg,s->x)) return false;
        s->atoms[s->count++].original=f;
        return true;
    }
    if(k<ADD || k>NEG) return false;
    if(k==POW && (cas_exact_den(right(f))!=1)) return false;
    return collect(s,left(f),size) && (!right(f) || collect(s,right(f),size));
}

static int lcm(int a,int b)
{
    int u=a,v=b;
    while(v) { int r=u%v; u=v; v=r; }
    return b>DF_MAX/(a/u)?0:(a/u)*b;
}

/* Equal derivatives determine exponent arguments up to an additive
   constant. Their polynomial parts at infinity determine that constant.
   For log|p/q| the offset instead comes from |lc(p)/lc(q)|. Clear the
   rational exponents and compare the resulting positive constants. */
static bool offsets(Tower *s,Atom *a,bool exponential)
{
    E c=a->constant;
    const E *v=a->coordinates;
    if(exponential) {
        for(int i=0;i<s->rank;i++) if(!isint(v[i],0)) {
            E t=mul(v[i],s->basis[i].constant);
            if(op(t)!=NUM || op(c=sub(c,t))!=NUM) return false;
        }
        a->offset=c;
        if(!isint(c,0)) s->shifted=true;
        return true;
    }
    int d=1;
    for(int i=0;i<s->rank;i++) if(!isint(s->basis[i].constant,1)) {
        d=lcm(d,den(v[i]));
        if(!d) return false;
    }
    E target=cas_pow_int(c,d),product=one();
    if(op(target)!=NUM) return false;
    for(int i=0;i<s->rank;i++) {
        E k=s->basis[i].constant;
        if(isint(k,1) || isint(v[i],0)) continue;
        int64_t n=(int64_t)num(v[i])*(d/den(v[i]));
        if(n< -DF_MAX || n>DF_MAX) return false;
        E t=power(k,integer((int)n));
        if(op(t)!=NUM || op(product=mul(product,t))!=NUM) return false;
    }
    return product==target;
}

/* Row reduction over Q on rational functions. The pivot is the leading
   Laurent degree at infinity. Subtract a matching row to lower the degree
   strictly, without constructing a product of all denominators. */
static int degree(const QFrac *v) { return v->p.d-v->q.d; }
static E leading(const QFrac *v) { return v->p.c[v->p.d]; }

static bool adjoin(Tower *s,Atom *a)
{
    bool exponential=op(a->original)!=LOG;
    E arg=op(a->original)==EULER?one():left(a->original);
    a->offset=zero();
    if(!exponential && op(arg)==ABS) arg=left(arg);
    QFrac *v=scratch(3*sizeof *v),*u=v+1,*r=v+2;
    if(!qf_read(arg,s->x,u) || qp_zero(&u->p) || !qf_deriv(v,u)) return false;
    if(exponential) {
        if(!qp_divrem(&u->p,&u->q,&r->p)) return false;
        a->constant=r->p.c[0];
    } else {
        a->constant=unary(ABS,leading(u));
        if(qp_zero(&v->p) || !qf_op(v,DIV,v,u)) return false;
    }
    if(op(a->constant)!=NUM) return false;
    E h=qf_expr(v,s->x);
    E *w=a->coordinates;
    for(int j=0;j<s->capacity;j++) w[j]=zero();
    while(!qp_zero(&v->p)) {
        tick();
        int d=degree(v),j=0;
        while(j<s->rank && (s->basis[j].field.exp!=exponential ||
              degree(&s->basis[j].pivot)!=d)) j++;
        Generator *b=s->basis+j;
        if(j==s->rank) {
            /* Use the same private variable range as the core tower.
               Z is reserved for the root-residue calculation. */
            if(j>=s->capacity) return false;
            b->pivot=*v;
            b->divisor=1;
            b->original=a->original;
            b->constant=a->constant;
            b->field=(Field){.x=s->x,.t=var('D'+j),.h=h,.exp=exponential,
                             .lower=j?&s->basis[j-1].field:NULL};
            for(int k=0;k<j;k++) { b->combination[k]=neg(w[k]); w[k]=zero(); }
            b->combination[j]=w[j]=one();
            s->rank++;
            return true;
        }
        E c=divide(leading(v),leading(&b->pivot));
        if(op(c)!=NUM) return false;
        *r=b->pivot;
        if(!qp_scale(&r->p,c) || !qf_op(v,SUB,v,r) ||
           (!qp_zero(&v->p) && degree(v)>=d)) return false;
        for(int k=0;k<=j;k++) {
            E e=mul(c,b->combination[k]);
            if(op(e)!=NUM || op(w[k]=add(w[k],e))!=NUM) return false;
        }
    }
    return offsets(s,a,exponential);
}

/* exp(u_i) = exp(c_i - sum r_ij s_j) prod T_j^(d_j r_ij), where
   T_j=exp((u_j+s_j)/d_j). Choose the constant shifts s_j by comparing
   the prefactors in every sum. Products simply add the affine forms.
   A surviving common factor is constant and can leave the integral.
   For example exp(x+1)/(1+exp(2x+1)) uses T=exp(x+1/2). */
static bool affine(const Tower *s,E f,E *out,E *eq,int *rows)
{
    tick();
    int k=op(f),n=s->rank;
    if(k==EXP || k==EULER) {
        for(int i=0;i<s->count;i++) if(s->atoms[i].original==f) {
            const Atom *a=s->atoms+i;
            for(int j=0;j<n;j++) out[j]=a->coordinates[j];
            out[n]=a->offset;
            return true;
        }
        return false;
    }
    if(k<ADD || k==LOG) {
        for(int j=0;j<=n;j++) out[j]=zero();
        return true;
    }
    if(!affine(s,left(f),out,eq,rows)) return false;
    if(k==NEG) return true;
    if(k==POW) {
        for(int j=0;j<=n;j++) if(op(out[j]=mul(out[j],right(f)))!=NUM) return false;
        return true;
    }
    int mem=scratch_mark();
    E *other=scratch((n+1)*sizeof *other);
    if(!affine(s,right(f),other,eq,rows)) return false;
    if(k==MUL || k==DIV) {
        for(int j=0;j<=n;j++)
            if(op(out[j]=binary(k==MUL?ADD:SUB,out[j],other[j]))!=NUM) return false;
    } else {
        /* Each nontrivial equation consumes at least one nonzero leaf.
           Prefer a zero representative to avoid duplicating constraints. */
        bool nonzero=false;
        for(int j=0;j<=n;j++) if(!isint(other[j],0)) nonzero=true;
        E *row=eq+(*rows)*(n+1);
        bool different=false;
        for(int j=0;j<=n;j++) {
            if(op(row[j]=sub(out[j],other[j]))!=NUM) return false;
            if(!isint(row[j],0)) different=true;
            if(!nonzero) out[j]=zero();
        }
        if(different) (*rows)++;
    }
    scratch_release(mem);
    return true;
}

static E shifts(Tower *s,E f,int size)
{
    int mem=scratch_mark(),rows=0,n=s->rank;
    E *eq=scratch_try((size_t)(size+1)*(n+1)*sizeof *eq);
    E *form=scratch((n+1)*sizeof *form),*sol=scratch(n*sizeof *sol);
    if(!eq || !affine(s,f,form,eq,&rows)) return 0;
    if(rows && exact_solve(eq,rows,n,sol)!=1) return 0;
    E offset=form[n];
    for(int j=0;j<n;j++) {
        E value=rows?sol[j]:zero();
        if(op(value)!=NUM) return 0;
        E c=mul(value,form[j]);
        if(op(c)!=NUM || op(offset=sub(offset,c))!=NUM) return 0;
        s->basis[j].shift=value;
    }
    scratch_release(mem);
    return unary(EXP,offset);
}

static bool images(Tower *s)
{
    for(int j=0;j<s->rank;j++) {
        Generator *b=s->basis+j;
        b->back=b->original;
        if(!b->field.exp) continue;
        int d=1;
        for(int i=0;i<s->count;i++) {
            d=lcm(d,den(s->atoms[i].coordinates[j]));
            if(!d) return false;
        }
        b->divisor=d;
        if(d>1 || (b->shift && !isint(b->shift,0))) {
            E u=left(b->original);
            if(b->shift) u=add(u,b->shift);
            u=divide(u,integer(d));
            b->field.h=divide(b->field.h,integer(d));
            if(!rational(u,s->x) || !rational(b->field.h,s->x)) return false;
            b->back=unary(EXP,u);
        }
    }
    for(int i=0;i<s->count;i++) {
        Atom *a=s->atoms+i;
        bool exponential=op(a->original)!=LOG;
        E v=exponential?one():zero();
        for(int j=0;j<s->rank;j++) {
            E r=a->coordinates[j];
            if(isint(r,0)) continue;
            Generator *b=s->basis+j;
            if(exponential) {
                int64_t d=(int64_t)num(r)*(b->divisor/den(r));
                if(d< -DF_MAX || d>DF_MAX) return false;
                v=mul(v,power(b->field.t,integer((int)d)));
            } else v=cas_add_mul(v,r,b->field.t);
        }
        a->image=v;
    }
    return true;
}

static E encode(const Tower *s,E f)
{
    tick();
    int k=op(f);
    if(k==EXP || k==LOG || k==EULER) {
        for(int i=0;i<s->count;i++) if(s->atoms[i].original==f) return s->atoms[i].image;
        return 0;
    }
    if(k<ADD) return f;
    E a=encode(s,left(f));
    if(!a || k==NEG) return a?neg(a):0;
    E b=encode(s,right(f));
    if(!b || (k==DIV && isint(b,0)) || (k==POW && isint(a,0) && num(b)<0)) return 0;
    return binary(k,a,b);
}

static E reduce(Tower *s,E f)
{
    E result=zero();
    for(int j=s->rank-1;j>=0;j--) {
        Field *k=&s->basis[j].field;
        if(!depends(f,k->t)) continue;
        int mem=scratch_mark();
        bool ignored=false;
        E tail=0,y=field_integrate(k,f,&tail,&ignored);
        scratch_release(mem);
        if(!y || !tail || k->bad || depends(tail,k->t)) return 0;
        result=add(result,y);
        f=tail;
    }
    if(!isint(f,0)) {
        E y=rational_int(f,s->x);
        if(!y) y=risch_base(f,s->x);
        if(!y) return 0;
        result=add(result,y);
    }
    for(int j=s->rank-1;j>=0;j--)
        result=subst(result,s->basis[j].field.t,s->basis[j].back);
    return result;
}

static E solve(E f,E x,bool residual)
{
    Tower s={.x=x};
    int size=0;
    if(!collect(&s,f,&size) || size<2) return 0;
    s.atoms=scratch_try((size_t)size*sizeof *s.atoms);
    if(!s.atoms || !collect(&s,f,&size) || s.count<2) return 0;
    int n=s.count,m=n<PRIVATE_NAMES?n:PRIVATE_NAMES;
    s.capacity=m;
    s.basis=scratch_try((size_t)m*sizeof *s.basis);
    E *rows=scratch_try((size_t)(n+m)*m*sizeof(E));
    if(!s.basis || !rows) return 0;
    for(int i=0;i<n;i++) {
        s.atoms[i].coordinates=rows+i*m;
        if(i<m) s.basis[i].combination=rows+(n+i)*m;
        int mem=scratch_mark();
        bool ok=adjoin(&s,s.atoms+i);
        scratch_release(mem);
        if(!ok) return 0;
    }
    if(!s.rank || s.rank==n) return 0;
    E factor=s.shifted?shifts(&s,f,size):one();
    if(!factor || !images(&s)) return 0;
    E g=encode(&s,f);
    /* Rank-one exponential towers with constant logarithmic
       derivative are rational after t=exp(h*x+c). Use this only
       once the original field reduction has actually deferred. */
    if(!g) return 0;
    if(!residual) {
        E y=reduce(&s,g);
        return y?mul(factor,y):0;
    }
    Field *k=&s.basis[0].field;
    if(s.rank!=1 || !k->exp || !cas_exact_num(k->h) || depends(g,x)) return 0;
    extern E risch_rational_extra(E,E);
    extern E risch_origin617(E,E);
    E fraction=divide(g,k->t);
    CasCheckpoint frame=cas_checkpoint();
    E v=risch_rational_extra(fraction,k->t);
    if(!v) {
        cas_rewind(frame.mem,frame.pool);
        v=risch_origin617(fraction,k->t);
    }
    return v?mul(factor,divide(subst(v,k->t,s.basis[0].back),k->h)):0;
}

E risch_exponential617(E f,E x) { return solve(f,x,true); }

/* A second layer may be rational over a common lower logarithm or
   exponential u. Try F dx = (F / Du) du. Only accept the pullback when
   the entire residual dependence on x cancels exactly in Q(x). */
static E lower_generator(E f,E x,bool nested)
{
    tick();
    int k=op(f);
    if(k<ADD) return 0;
    if(k==EXP || k==LOG) {
        E u=left(f);
        if(k==LOG && op(u)==ABS) u=left(u);
        if(rational(u,x)) return nested && depends(u,x)?f:0;
        return lower_generator(u,x,true);
    }
    if(k>NEG) return 0;
    E g=lower_generator(left(f),x,nested);
    return g || !right(f)?g:lower_generator(right(f),x,nested);
}

static E separate(E f,E x,E t,E *scale,bool inverse)
{
    tick();
    if(!depends(f,x)) return f;
    if(!depends(f,t)) {
        if(!rational(f,x) || (inverse && isint(f,0))) return 0;
        *scale=binary(inverse?DIV:MUL,*scale,f);
        return one();
    }
    int k=op(f);
    if(k!=MUL && k!=DIV && k!=NEG) return 0;
    E a=separate(left(f),x,t,scale,inverse);
    if(!a || k==NEG) return a?neg(a):0;
    E b=separate(right(f),x,t,scale,inverse!=(k==DIV));
    if(!b || (k==DIV && isint(b,0))) return 0;
    return binary(k,a,b);
}

/* f dx = H(u) a(x) dx. Match the rational multiplier against du
   or dlog(u) before expanding large powers of a translated argument. */
E cas_pull_rational(E f,E x,E u,E t)
{
    if(!rational(u,x) || !depends(u,x)) return 0;
    E a=one(),h=separate(subst(f,u,t),x,t,&a,false);
    if(!h || !depends(h,t)) return 0;
    E v=op(u)==POW?left(u):u,du=diff(v,x);
    if(!du || isint(du,0) || isint(v,0)) return 0;
    E c=qf_proportion(a,node(DIV,du,v),x);
    if(c) {
        if(u!=v) c=divide(c,right(u));
        return op(c)==NUM?mul(c,divide(h,t)):0;
    }
    c=qf_proportion(a,u==v?du:diff(u,x),x);
    return c?mul(c,h):0;
}
E cas_pull_factor(E f,E x,E u,E t,E *constant,int *degree)
{
    E scale=one();
    E du=subst(diff(u,x),u,t);
    if(isint(du,0)) return 0;
    E g=separate(divide(subst(f,u,t),du),x,t,&scale,false);
    QFrac c;
    if(!g || !qf_read(scale,x,&c)) return 0;
    if(c.p.d || c.q.d) {
        if(!degree) return 0;
        for(int i=0;i<c.p.d;i++) if(!isint(c.p.c[i],0)) return 0;
        for(int i=0;i<c.q.d;i++) if(!isint(c.q.c[i],0)) return 0;
        *degree=c.p.d-c.q.d;
    }
    *constant=c.p.c[c.p.d];
    return g;
}

static E direct(E f,E x,E u)
{
    E t=var(x==var('~')?'#':'~'),constant;
    E g=cas_pull_factor(f,x,u,t,&constant,NULL);
    E y=g?solve(g,t,false):0;
    return y?mul(constant,subst(y,t,u)):0;
}

/* The parser has already folded ln(exp(u)) to u and exp(u)^m to
   exp(m*u). Recover a common lower exponential even when those syntactic
   substitutions have removed every literal occurrence except one. */
typedef struct {
    E x,t,phase,inverse;
    const QFrac *base,*rate;
    int divisor;
    bool log;
} Chart;

static __attribute__((noinline)) E multiple(const Chart *c,E a)
{
    if(a==c->phase) return one();
    if(c->log) {
        /* If (Dv/v)/(Du/u)=r is constant, the only possible difference
           between ln|v| and r ln|u| is a constant. The leading terms at
           infinity fix it. Work with positive magnitudes on real domains. */
        int mem=scratch_mark();
        QFrac *v=scratch(3*sizeof *v),*h=v+1,*r=v+2;
        if(!qf_read(a,c->x,v) || qp_zero(&v->p) ||
           !qf_deriv(h,v) || !qf_op(h,DIV,h,v) ||
           !qf_op(r,DIV,h,c->rate) || r->p.d || r->q.d || qp_zero(&r->p))
            return 0;
        E q=r->p.c[0],b=unary(ABS,leading(c->base)),d=unary(ABS,leading(v));
        if(op(q)!=NUM || op(b)!=NUM || op(d)!=NUM) return 0;
        if(!isint(b,1) || !isint(d,1)) {
            if(num(q)< -DF_MAX || num(q)>DF_MAX || den(q)>DF_MAX) return 0;
            E product=power(b,integer(num(q)));
            if(op(product)!=NUM || product!=power(d,integer(den(q)))) return 0;
        }
        scratch_release(mem);
        return q;
    }
    QFrac f;
    if(!qf_read(a,c->x,&f) || !qf_op(&f,DIV,&f,c->base) || f.p.d || f.q.d)
        return 0;
    E r=f.p.c[0];
    return op(r)==NUM?r:0;
}

/* Pass one clears rational multiples. In pass two use t=exp(u/d),
   exp(r*u)=t^(d*r), and u=d*ln(t). All transformations are on t>0. */
static E lift(Chart *c,E f)
{
    tick();
    int k=op(f);
    if(f==c->x) return c->inverse?c->inverse:f;
    if(k==NUM) return f;
    E a=left(f),b=right(f);
    if(c->log && k==LOG) {
        E v=op(a)==ABS?left(a):a;
        if(rational(v,c->x)) {
            E q=multiple(c,v);
            return q?mul(q,c->t):0;
        }
    }
    if(!c->log && k==EXP && rational(a,c->x)) {
        E r=multiple(c,a);
        if(!r) return 0;
        if(!c->t) {
            c->divisor=lcm(c->divisor,den(r));
            return c->divisor?one():0;
        }
        int64_t n=(int64_t)num(r)*(c->divisor/den(r));
        if(n< -DF_MAX || n>DF_MAX) return 0;
        return power(c->t,integer((int)n));
    }
    if(k==POW && (cas_exact_den(b)!=1)) return 0;
    if((k<ADD || k>NEG) && k!=LOG && k!=EXP && k!=ABS) return 0;
    E l=lift(c,a);
    if(!l) return 0;
    if(!b) return c->t?unary(k,l):one();
    E r=lift(c,b);
    if(!r || !c->t) return r;
    if((k==DIV && isint(r,0)) || (k==POW && isint(l,0) && num(r)<0)) return 0;
    return binary(k,l,r);
}

/* Only forward a negative decision on the particularly simple real
   chart with one primitive logarithm and an explicit elementary inverse.
   A polynomial with nonnegative coefficients is positive for t>0 unless
   it is zero. This provides a sufficient, not necessary, domain test. */
static bool safe_log(E f,E t,E *atom)
{
    tick();
    int k=op(f);
    if(f==t || k==NUM) return true;
    if(k==LOG) {
        if(*atom) return f==*atom;
        E a=left(f);
        if(!rational(a,t)) return false;
        QFrac *v=scratch(sizeof *v);
        if(!qf_read(a,t,v) || qp_zero(&v->p)) return false;
        for(int i=0;i<=v->p.d;i++) if(op(v->p.c[i])!=NUM || num(v->p.c[i])<0) return false;
        for(int i=0;i<=v->q.d;i++) if(op(v->q.c[i])!=NUM || num(v->q.c[i])<0) return false;
        *atom=f;
        return true;
    }
    return k>=ADD && k<=NEG && safe_log(left(f),t,atom) &&
           (!right(f) || safe_log(right(f),t,atom));
}

static E change_generator(E f,E x,E u,bool *proved)
{
    QFrac *base=scratch(3*sizeof *base),*rate=base+1,*factor=base+2;
    Chart c={x,0,left(u),0,base,rate,1,op(u)==LOG};
    if(c.log && op(c.phase)==ABS) c.phase=left(c.phase);
    if(!qf_read(c.phase,x,base) || !qf_deriv(rate,base) || qp_zero(&rate->p)) return 0;
    if(c.log) {
        if(!qf_op(rate,DIV,rate,base)) return 0;
    } else if(!lift(&c,f)) return 0;
    E t=c.t=var('&'),d=integer(c.divisor);
    if(!c.log && !base->q.d && base->p.d==1) {
        /* u=a*x+b. The inverse x=(d*ln(t)-b)/a is single-valued. */
        c.inverse=divide(sub(mul(d,unary(LOG,t)),base->p.c[0]),base->p.c[1]);
    }
    E g=lift(&c,f),scale=one();
    if(!g) return 0;
    E v=separate(g,x,t,&scale,false);
    if(!v || !qf_read(scale,x,factor) || !qf_op(factor,DIV,factor,rate) ||
       factor->p.d || factor->q.d) return 0;
    scale=mul(d,factor->p.c[0]);
    if(op(scale)!=NUM || isint(scale,0)) return 0;
    E h=c.log?v:op(v)==DIV?divide(divide(left(v),t),right(v)):divide(v,t);
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E y=solve(h,t,false);
    scratch_release(mem);
    if(!y) {
        rewind_pool(saved);
        bool negative=false;
        /* Use the core only. Calling the extension dispatcher here could
           create an endless sequence of equivalent changes of variable. */
        y=risch_int(h,t,&negative);
        scratch_release(mem);
        if(!y) {
            E atom=0;
            if(negative && c.inverse && safe_log(h,t,&atom) && atom) *proved=true;
            return 0;
        }
    }
    E back=c.log?u:unary(EXP,divide(c.phase,d));
    return mul(scale,subst(y,t,back));
}

E risch_tower_decide(E f,E x,bool *proved)
{
    *proved=false;
    E u=lower_generator(f,x,false);
    if(!u) return solve(f,x,false);
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E y=direct(f,x,u);
    if(y) return y;
    cas_rewind(mem,saved);
    return change_generator(f,x,u,proved);
}

E risch_tower_extra(E f,E x)
{
    bool ignored;
    return risch_tower_decide(f,x,&ignored);
}
