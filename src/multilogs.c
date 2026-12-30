/* Simultaneous polynomial reduction in primitive extensions.
   For log(v) and atan(v), v in Q(x), each derivative h has only
   simple poles and vanishes at infinity. Rational independence of
   these h implies independence over constants modulo derivatives:
   a nonzero proper simple fraction cannot be a rational derivative.
   A logarithmic derivative in Q(x,L) contributes no positive L-degree.
   Compare total degrees descending, including coefficients absent from
   the input. In particular a missing mixed partial cannot be ignored. */
#include "qfield.h"

enum { LOGS=10, TERMS=96, MAX_POWER=30 };
typedef uint32_t Key;   /* Up to 10 exponents, packed to the active rank. */
/* A term represents value * L^key * exp(phase). A null phase denotes
   the constant exponential mode. */
typedef struct { Key key; E value,phase; } Term;
typedef struct { int n; Term t[TERMS]; } Sum;
typedef struct {
    E x, raw[LOGS], base[LOGS], leading[LOGS], image[LOGS][LOGS], h[LOGS];
    E constant,offset[LOGS];
    QPoly common,*scaled;
    int count,rank,bits,mask;
    bool modes;
} Logs;
static E zero(void) { return integer(0); }
static E one(void) { return integer(1); }
static Key unit(const Logs *s,int i) { return 1u<<(s->bits*i); }
static int exponent(const Logs *s,Key k,int i) { return (k>>(s->bits*i))&s->mask; }
static int weight(const Logs *s,Key k) {
    int n=0;
    for(;k;k>>=s->bits) n+=k&s->mask;
    return n;
}
static int index_of(const Logs *s,E f) {
    for(int i=0;i<s->count;i++) if(f==s->raw[i]) return i;
    return -1;
}
static __attribute__((noinline)) E canonical(E u,E x) {
    int saved=mark();
    QFrac r;
    return retain_expr(saved,qf_read(u,x,&r)?qf_expr(&r,x):0);
}
static bool scan(E f,Logs *s) {
    tick();
    if(f==s->x || op(f)==NUM) return true;
    if(op(f)==EXP || op(f)==EULER) {
        s->modes=true;
        return true;  /* Validate and normalize each phase in expand. */
    }
    if(op(f)==LOG || op(f)==ATAN) {
        if(index_of(s,f)>=0) return true;
        if(s->count>=LOGS) return false;
        s->raw[s->count++]=f;
        return true;
    }
    if(op(f)<ADD || op(f)>NEG) return false;
    if(op(f)==POW && (cas_exact_den(right(f))!=1 ||
       num(right(f))< -MAX_POWER || num(right(f))>MAX_POWER)) return false;
    return scan(left(f),s) && (!right(f) || scan(right(f),s));
}
static bool put(Sum *p,Key k,E v,E phase) {
    if(!v || op(v)==REAL || (phase && op(phase)==REAL)) return false;
    if(phase && isint(phase,0)) phase=0;
    if(isint(v,0)) return true;
    for(int i=0;i<p->n;i++) if(p->t[i].key==k && p->t[i].phase==phase) {
        E y=add(p->t[i].value,v);
        if(op(y)==REAL) return false;
        if(isint(y,0)) p->t[i]=p->t[--p->n];
        else p->t[i].value=y;
        return true;
    }
    if(p->n==TERMS) return false;
    p->t[p->n++]=(Term){k,v,phase};
    return true;
}
static bool insert(Sum *p,Key k,E v) { return put(p,k,v,0); }
static E combine_phase(E a,E b,int k) {
    return b?binary(k,a?a:zero(),b):a;
}
/* The key is a packed exponent, never an expression handle. */
static __attribute__((noinline)) void keep_sum(int saved,Sum *a) {
    E live[2*TERMS];
    for(int i=0;i<a->n;i++) {
        live[2*i]=a->t[i].value;
        live[2*i+1]=a->t[i].phase;
    }
    cas_retain_many(saved,live,2*a->n);
    for(int i=0;i<a->n;i++) {
        a->t[i].value=live[2*i];
        a->t[i].phase=live[2*i+1];
    }
}
static bool times(const Logs *s,Sum *a,const Sum *b) {
    int mem=scratch_mark(),saved=mark(),last=saved;
    Sum *r=scratch(sizeof *r);
    bool ok=true;
    for(int i=0;i<a->n && ok;i++) {
        for(int j=0;j<b->n && ok;j++) {
            Key p=a->t[i].key,q=b->t[j].key;
            for(int k=0;k<s->count;k++) if(exponent(s,p,k)+exponent(s,q,k)>=s->mask) ok=false;
            if(ok) ok=put(r,p+q,mul(a->t[i].value,b->t[j].value),
                          combine_phase(a->t[i].phase,b->t[j].phase,ADD));
        }
        if(mark()>last+96) {
            keep_sum(saved,r);
            last=mark();
        }
    }
    if(ok) {
        if(mark()>last+24) keep_sum(saved,r);
        *a=*r;
    }
    scratch_release(mem);
    return ok;
}
/* In a denominator we need one exponential mode. Two expressions
   for its exponent may agree only after expanding their products. */
static bool denominator(Sum *p,E x) {
    E phase=0,c=zero();
    for(int i=0;i<p->n;i++) {
        Term a=p->t[i];
        if(a.key) return false;
        E u=a.phase?canonical(a.phase,x):zero();
        E v=canonical(a.value,x);
        if(!u || !v) return false;
        if(isint(v,0)) continue;
        if(phase && phase!=u) return false;
        phase=u;
        c=add(c,v);
    }
    if(!phase || !(c=canonical(c,x)) || isint(c,0)) return false;
    p->n=0;
    return put(p,0,c,phase);
}
/* An invertible product requires one exponential mode and no logarithm
   in each factor. Test the whole sum before raising it to a nonzero
   power; the extreme terms of a multi-term base cannot both disappear. */
static bool expand(E f,const Logs *s,Sum *a,bool single) {
    tick();
    int k=op(f);
    if(k==EULER) return put(a,0,one(),one());
    if(k==EXP) {
        E phase=canonical(left(f),s->x);
        return phase && put(a,0,one(),phase);
    }
    if(k==LOG || k==ATAN) {
        int i=index_of(s,f);
        if(i<0) return false;
        for(int j=0;j<s->rank;j++) if(s->image[i][j] &&
           !insert(a,unit(s,j),s->image[i][j])) return false;
        if(s->offset[i] && !insert(a,unit(s,s->count?s->count-1:0),s->offset[i])) return false;
        return true;
    }
    if(k==NUM || f==s->x) return insert(a,0,f);
    int saved=mark();
    if(k==DIV) {
        if(!expand(right(f),s,a,true) || (s->modes && !denominator(a,s->x)) ||
           a->n!=1 || a->t[0].key || isint(a->t[0].value,0)) return false;
        Term d=a->t[0];
        a->n=0;
        if(!expand(left(f),s,a,single)) return false;
        for(int i=0;i<a->n;i++) {
            Term *t=a->t+i;
            t->value=divide(t->value,d.value);
            t->phase=combine_phase(t->phase,d.phase,SUB);
            if(op(t->value)==REAL || (t->phase && op(t->phase)==REAL)) return false;
        }
        if(mark()>saved+48) keep_sum(saved,a);
        return true;
    }
    bool factor=single && (k==NEG || k==MUL);
    if(k==POW && num(right(f))) factor=single || num(right(f))<0;
    if(!expand(left(f),s,a,factor)) return false;
    if(k==NEG) {
        for(int i=0;i<a->n;i++) a->t[i].value=neg(a->t[i].value);
        return true;
    }
    if(k==POW && factor) {
        if(s->modes && !denominator(a,s->x)) return false;
        if(a->n!=1 || a->t[0].key) return false;
    }
    if(k==POW && a->n==1 && !a->t[0].key) {
        Term *t=a->t;
        if(t->phase) t->phase=mul(t->phase,right(f));
        if(num(right(f))<0 && isint(t->value,0)) return false;
        t->value=s->modes?power(t->value,right(f)):f;
        return op(t->value)!=REAL && (!t->phase || op(t->phase)!=REAL);
    }
    int mem=scratch_mark();
    Sum *b=scratch(sizeof *b);
    bool ok=true;
    if(k==POW) {
        int n=num(right(f));
        *b=*a; a->n=0;
        insert(a,0,one());
        while(n>0 && ok) {
            if(n&1) ok=times(s,a,b);
            n>>=1;
            if(n && ok) ok=times(s,b,b);
        }
    } else if(!expand(right(f),s,b,factor)) ok=false;
    else if(k==MUL) ok=times(s,a,b);
    else for(int i=0;i<b->n && ok;i++)
        ok=put(a,b->t[i].key,k==ADD?b->t[i].value:neg(b->t[i].value),b->t[i].phase);
    scratch_release(mem);
    if(ok && mark()>saved+48) keep_sum(saved,a);
    return ok;
}

/* Normalize positive rational powers of one logarithmic constant,
   e.g. ln(1/8)=-3 ln(2). Only exact integer roots are accepted. */
static int root_if_exact(int n,int e) {
    if(n==1) return 1;
    int a=2,b=1<<(31/e+1);
    while(a<=b) {
        int r=(a+b)/2,d=1;
        bool larger=false;
        for(int i=0;i<e;i++) {
            if(d>n/r) { larger=true; break; }
            d*=r;
        }
        if(larger) b=r-1;
        else if(d==n) return r;
        else a=r+1;
    }
    return 0;
}
static E constant_log(Logs *s,E c) {
    if(cas_exact_num(c)<=0) return 0;
    if(isint(c,1)) return zero();
    int n=num(c),d=den(c),sign=1;
    if(n<d) { int tmp=n; n=d; d=tmp; sign=-1; }
    int power=1;
    for(int i=30;i>1;i--) {
        if(n<(1<<i)) continue;
        tick();
        int a=root_if_exact(n,i);
        if(!a) continue;
        int b=root_if_exact(d,i);
        if(b) { n=a; d=b; power=i; break; }
    }
    E base=unary(LOG,rat(n,d));
    if(s->constant && s->constant!=base) return 0;
    s->constant=base;
    s->modes=true;
    return integer(sign*power);
}

/* A relation among logarithmic derivatives has a constant of
   integration. Compute it from the ratio of leading coefficients
   after clearing the exponents, on real log and log|.| domains. */
static E log_offset(Logs *s,const E *v,E lead) {
    int d=1;
    for(int i=0;i<s->rank;i++) {
        int k=d;
        while(k%den(v[i]) && k<=30) k+=d;
        if(k>30) return false;
        d=k;
    }
    E c=cas_pow_int(lead,d);
    if(op(c)!=NUM) return false;
    for(int i=0;i<s->rank;i++) if(!isint(s->leading[i],1)) {
        int64_t e=(int64_t)num(v[i])*(d/den(v[i]));
        if(e< -30 || e>30) return false;
        E a=power(s->leading[i],integer((int)e));
        if(op(a)!=NUM || op(c=divide(c,a))!=NUM) return false;
    }
    E a=constant_log(s,c);
    return a?divide(a,integer(d)):0;
}
static bool adjoin(Logs *s,int j) {
    E u=left(s->raw[j]);
    bool angle=op(s->raw[j])==ATAN;
    if(!angle && op(u)==ABS) u=left(u);
    QFrac v,h;
    if(!qf_read(u,s->x,&v) || qp_zero(&v.p)) return false;
    if(!v.p.d && !v.q.d) {
        if(angle) return false;
        E c=v.p.c[0];
        if(op(left(s->raw[j]))==ABS) c=unary(ABS,c);
        s->offset[j]=constant_log(s,c);
        return s->offset[j]!=0;
    }
    if(angle) {
        if(!qf_read(diff(s->raw[j],s->x),s->x,&h) || h.p.d>=h.q.d || qp_zero(&h.p))
            return false;
    } else if(!qf_deriv(&h,&v) || !qf_op(&h,DIV,&h,&v) || qp_zero(&h.p)) return false;
    E lead=unary(ABS,v.p.c[v.p.d]);
    QPoly g,a,d,w;
    if(!qp_gcd(&g,&s->common,&h.q) || !qp_div(&d,&h.q,&g) ||
       !qp_div(&a,&s->common,&g) || !qp_mul(&w,&h.p,&a) ||
       !qp_mul(&s->common,&s->common,&d)) return false;
    for(int i=0;i<s->rank;i++)
        if(!qp_mul(&s->scaled[i],&s->scaled[i],&d)) return false;
    if(s->rank) {
        int n=s->rank,rows=s->common.d,mem=scratch_mark();
        E (*m)[n+1]=scratch(rows*(n+1)*sizeof(E));
        for(int i=0;i<rows;i++) {
            for(int b=0;b<n;b++) m[i][b]=qp_at(&s->scaled[b],i);
            m[i][n]=qp_at(&w,i);
        }
        E y[LOGS];
        int status=exact_solve(&m[0][0],rows,n,y);
        scratch_release(mem);
        if(!status) return false;
        if(status==1) {
            /* A dependent angle can differ by a branch-dependent
               multiple of pi. Do not use the logarithm offset here. */
            if(angle) return false;
            for(int b=0;b<n;b++)
                if(op(s->base[b])==ATAN && !isint(y[b],0)) return false;
            s->offset[j]=log_offset(s,y,lead);
            if(!s->offset[j]) return false;
            memcpy(s->image[j],y,n*sizeof(E));
            return true;
        }
    }
    int i=s->rank++;
    s->leading[i]=lead; s->image[j][i]=one();
    s->base[i]=s->raw[j]; s->h[i]=qf_expr(&h,s->x);
    s->scaled[i]=w;
    return true;
}

/* G=gcd(D,D'), S=D/G, T=D'/G-S'. Both coefficient equations
   below use G as a denominator bound for the rational primitive. */
static bool pole_bound(const QPoly *d,QPoly *g,QPoly *s,QPoly *t) {
    QPoly w;
    return qp_deriv(&w,d) && qp_gcd(g,d,&w) &&
           qp_div(s,d,g) && qp_div(t,&w,g) &&
           qp_deriv(&w,s) && qp_addmul(t,&w,0,integer(-1));
}

/* For F=C/D and y' + sum b_i h_i = F, y may have denominator at
   most G = gcd(D,D'). Write S=D/G, T=D'/G-S', h_i=B_i/A, y=Y/G.
       A S Y' - A T Y + D sum b_i B_i = A C
   At infinity the logarithmic derivatives decay as O(1/x). */
static int primitive(const Logs *s,E f,E *y,E *constants) {
    QFrac v;
    if(!qf_read(f,s->x,&v)) return 0;
    if(qp_zero(&v.p)) {
        *y=zero();
        for(int i=0;i<s->rank;i++) constants[i]=zero();
        return 1;
    }
    QPoly g,r,u,p,q,w;
    if(!pole_bound(&v.q,&g,&r,&u) ||
       !qp_mul(&p,&s->common,&r) || !qp_mul(&q,&s->common,&u)) return 0;
    int d=g.d+(v.p.d>=v.q.d?v.p.d-v.q.d+1:0);
    if(d>ROOT_DEG) return 0;
    int n=d+1+s->rank,rows=p.d+d+1;
    E (*m)[n+1]=scratch(rows*(n+1)*sizeof(E));
    E *solution=scratch(n*sizeof(E));
    for(int i=0;i<rows;i++) for(int j=0;j<=d;j++) {
        E a=sub(mul(integer(j),qp_at(&p,i-j+1)),qp_at(&q,i-j));
        if(op(a)!=NUM) return 0;
        m[i][j]=a;
    }
    for(int j=0;j<s->rank;j++) {
        if(!qp_mul(&w,&s->scaled[j],&v.q) || w.d>=rows) return 0;
        for(int i=0;i<=w.d;i++) m[i][d+1+j]=w.c[i];
    }
    if(!qp_mul(&w,&s->common,&v.p) || w.d>=rows) return 0;
    for(int i=0;i<=w.d;i++) m[i][n]=w.c[i];
    int status=exact_solve(&m[0][0],rows,n,solution);
    if(status!=1) return status;
    memcpy(constants,solution+d+1,s->rank*sizeof(E));
    while(d && isint(solution[d],0)) d--;
    v.p.d=d;
    memcpy(v.p.c,solution,(d+1)*sizeof(E));
    v.q=g;
    if(!qf_reduce(&v)) return 0;
    *y=qf_expr(&v,s->x);
    return 1;
}
static E term(const Logs *s,E c,Key k) {
    for(int j=0;j<s->rank;j++) if(exponent(s,k,j))
        c=mul(c,power(s->base[j],integer(exponent(s,k,j))));
    return c;
}
static E reduce(const Logs *s,Sum *p,bool *proved) {
    int degree=0;
    for(int i=0;i<p->n;i++) {
        int d=weight(s,p->t[i].key);
        if(d>degree) degree=d;
        /* A contradiction is a certificate only after the whole input
           has been recognized in the same differential field. */
        QFrac r;
        if(!qf_read(p->t[i].value,s->x,&r)) return 0;
    }
    Sum *c=scratch(sizeof *c);
    E ans=zero();
    for(int d=degree;d>=1;d--) {
        c->n=0;
        uint8_t count[TERMS]={0};
        for(int i=0;i<p->n;) {
            Key k=p->t[i].key;
            if(weight(s,k)!=d) { i++; continue; }
            E b[LOGS],y=0;
            int mem=scratch_mark();
            int status=primitive(s,p->t[i].value,&y,b);
            scratch_release(mem);
            if(status==2) *proved=true;
            if(status!=1) return 0;
            p->t[i]=p->t[--p->n];
            if(!isint(y,0)) ans=add(ans,term(s,y,k));
            for(int j=0;j<s->rank;j++) {
                int e=exponent(s,k,j);
                if(e && !isint(y,0)) {
                    E r=mul(integer(-e),mul(y,s->h[j]));
                    if(!insert(p,k-unit(s,j),r)) return 0;
                }
                if(isint(b[j],0)) continue;
                E value=divide(b[j],integer(e+1));
                if(op(value)!=NUM) return 0;
                Key parent=k+unit(s,j);
                int t=0;
                while(t<c->n && c->t[t].key!=parent) t++;
                if(t==c->n) {
                    if(!insert(c,parent,value)) return 0;
                } else if(c->t[t].value!=value) {
                    *proved=true; return 0;
                }
                count[t]++;
            }
            /* Removing a lower-degree zero may move an unprocessed term
               to an earlier position. Re-scan from the beginning. */
            i=0;
        }
        for(int i=0;i<c->n;i++) {
            Key k=c->t[i].key;
            int needed=0;
            for(int j=0;j<s->rank;j++) needed+=exponent(s,k,j)!=0;
            if(count[i]!=needed) { *proved=true; return 0; }
            ans=add(ans,term(s,c->t[i].value,k));
        }
    }
    if(!p->n) return ans;
    if(p->n!=1 || p->t[0].key) return 0;
    E r=risch_base(p->t[0].value,s->x);
    if(!r) r=tower_search(p->t[0].value,s->x);
    return r?add(ans,r):0;
}

/* y' + u'y = C/D, u'=B/A. At every finite pole of y the order
   increases by one under differentiation. Since u' has no simple
   poles, the leading term cannot cancel. Therefore y=Y/G and
       A S Y' + (B S - A T) Y = A C.
   At infinity u' grows with nonnegative degree or is O(x^-2).
   A rational homogeneous solution would make u' a logarithmic
   derivative and is impossible here. */
static __attribute__((noinline)) int weighted(E f,E x,const QFrac *h,E *out) {
    QFrac v;
    if(!qf_read(f,x,&v)) return 0;
    if(qp_zero(&v.p)) { *out=zero(); return 1; }
    QPoly g,s,t,p,q,r;
    if(!pole_bound(&v.q,&g,&s,&t) || !qp_mul(&p,&h->q,&s) ||
       !qp_mul(&q,&h->p,&s) || !qp_mul(&r,&h->q,&t) ||
       !qp_addmul(&q,&r,0,integer(-1)) || !qp_mul(&r,&h->q,&v.p)) return 0;
    int growth=h->p.d-h->q.d;
    int e=v.p.d-v.q.d-(growth>=0?growth:-1);
    int d=g.d+(e>0?e:0);
    if(d>ROOT_DEG) return 0;
    int n=d+1,rows=(p.d>q.d?p.d:q.d)+n;
    if(rows<=r.d) rows=r.d+1;
    E (*m)[n+1]=scratch(rows*(n+1)*sizeof(E));
    for(int i=0;i<rows;i++) {
        for(int j=0;j<n;j++) {
            E a=mul(integer(j),qp_at(&p,i-j+1));
            if(op(a)!=NUM) return 0;
            m[i][j]=add(a,qp_at(&q,i-j));
            if(op(m[i][j])!=NUM) return 0;
        }
        m[i][n]=qp_at(&r,i);
    }
    E *y=scratch(n*sizeof(*y));
    int status=exact_solve(&m[0][0],rows,n,y);
    if(status!=1) return status;
    while(d && isint(y[d],0)) d--;
    v.p.d=d;
    memcpy(v.p.c,y,(d+1)*sizeof(E));
    v.q=g;
    if(!qf_reduce(&v)) return 0;
    *out=qf_expr(&v,x);
    return 1;
}

/* The nonzero exponential mode cannot receive a contribution from a
   logarithmic derivative. Its coefficient is polynomial in the primitive
   logarithms: a nonconstant denominator would create a higher pole, and
   extra top degree would solve the homogeneous rational equation. */
static E reduce_mode(const Logs *s,Sum *p,E h,bool *proved) {
    QFrac slope;
    if(!qf_read(h,s->x,&slope) || qp_zero(&slope.p)) return 0;
    E result=zero();
    while(p->n) {
        tick();
        int j=0;
        for(int i=1;i<p->n;i++)
            if(weight(s,p->t[i].key)>weight(s,p->t[j].key)) j=i;
        Term a=p->t[j];
        p->t[j]=p->t[--p->n];
        E y=0;
        int mem=scratch_mark();
        int status=weighted(a.value,s->x,&slope,&y);
        scratch_release(mem);
        if(status==2) *proved=true;
        if(status!=1) return 0;
        if(isint(y,0)) continue;
        result=add(result,term(s,y,a.key));
        for(int i=0;i<s->rank;i++) {
            int e=exponent(s,a.key,i);
            if(e && !insert(p,a.key-unit(s,i),mul(integer(-e),mul(y,s->h[i]))))
                return 0;
        }
    }
    return result;
}
typedef struct { E phase,slope; int power; } Mode;
static int constant_power(const Logs *s,Key key) {
    /* Any constant or dependent log consumes a raw slot, so the
       last key component is then available for this constant. */
    return s->constant?exponent(s,key,s->count-1):0;
}

/* Distinct rational exponents modulo constants are separate Laurent
   modes, even if they are integer combinations of fewer generators.
   For equal slopes all offsets are rational. Clearing denominators
   makes their exponentials distinct powers of exp(1/N), transcendental
   over Q. The same rational linear systems therefore apply separately
   to each offset. Powers of one nonzero logarithm of a rational are
   independent by Hermite-Lindemann too. Do not assume joint algebraic
   independence of the exponential and the logarithm. */
static E modes(const Logs *s,const Sum *raw,bool *proved) {
    int count=0;
    bool independent=true;
    Mode *m=scratch((raw->n+1)*sizeof *m);
    Sum *all=scratch(sizeof *all),*part=scratch(sizeof *part);
    QFrac r,h;
    for(int i=0;i<raw->n;i++) {
        Term t=raw->t[i];
        if(!qf_read(t.value,s->x,&r)) return 0;
        if(qp_zero(&r.p)) continue;
        E v=qf_expr(&r,s->x),u=0;
        if(t.phase) {
            if(!qf_read(t.phase,s->x,&r)) return 0;
            if(!qp_zero(&r.p)) u=qf_expr(&r,s->x);
        }
        int j=0,power=constant_power(s,t.key);
        while(j<count && (m[j].phase!=u || m[j].power!=power)) j++;
        if(j==count) {
            E slope=0;
            if(u) {
                if(!qf_deriv(&h,&r)) return 0;
                if(!qp_zero(&h.p)) slope=qf_expr(&h,s->x);
            }
            for(int k=0;k<count;k++)
                if(m[k].slope==slope && m[k].phase!=u && m[k].power!=power)
                    independent=false;
            m[count++]=(Mode){u,slope,power};
        }
        if(!put(all,t.key,v,u)) return 0;
    }
    /* Check all combined coefficients before issuing any certificate. */
    for(int i=0;i<all->n;i++)
        if(!qf_read(all->t[i].value,s->x,&r)) return 0;
    E answer=zero();
    for(int i=0;i<count;i++) {
        part->n=0;
        for(int j=0;j<all->n;j++) {
            Term t=all->t[j];
            if(t.phase!=m[i].phase || constant_power(s,t.key)!=m[i].power) continue;
            if(!insert(part,t.key-m[i].power*unit(s,s->count?s->count-1:0),t.value)) return 0;
        }
        if(!part->n) continue;
        int mem=scratch_mark();
        bool obstruction=false;
        E y=m[i].slope ? reduce_mode(s,part,m[i].slope,&obstruction)
                       : reduce(s,part,&obstruction);
        scratch_release(mem);
        if(!y) { *proved=obstruction && independent; return 0; }
        if(m[i].power) y=mul(power(s->constant,integer(m[i].power)),y);
        answer=add(answer,m[i].phase ? mul(y,unary(EXP,m[i].phase)):y);
    }
    return answer;
}
E multilogs_int(E f,E x,bool *proved) {
    int mem=scratch_mark();
    Logs *s=scratch(sizeof *s);
    s->x=x;
    E result=0;
    if(scan(f,s) && (s->count || s->modes)) {
        /* Reserve one additional degree for integrating a power.
           Short towers still use five bits per exponent. */
        s->bits=s->count<=6?5:32/s->count;
        s->mask=(1<<s->bits)-1;
        if(s->count) s->scaled=scratch(s->count*sizeof(QPoly));
        qp_set(&s->common,one());
        bool ok=true;
        for(int j=0;j<s->count && ok;j++) ok=adjoin(s,j);
        Sum *p=scratch(sizeof *p);
        if(ok && expand(f,s,p,false)) result=s->modes?modes(s,p,proved):reduce(s,p,proved);
    }
    scratch_release(mem);
    return result;
}
