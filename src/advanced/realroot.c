/* Descartes isolation on the two real half-lines. For the open arc
   x=(a+b*t)/(c+d*t), 0<t<infinity, count sign changes of
   (c+d*t)^n P(x). Zero variations exclude every root. One variation
   proves a unique simple root. More require exact subdivision.
   The public RootOf index counts distinct real roots from one.
   A double is cached only for approximate evaluation of that symbol. */
#include "qfield.h"

extern bool cas_integer_coeffs(QPoly *);
extern int risch_cut_compare(E,E);
typedef struct {int a,c;} End;
typedef struct {E *out,coeff; int count,mirror;} Scan;
static E edge(End a,int sign) {
    if(a.c) return rat(sign*a.a,a.c);
    E u=node(INF,0,0);
    return sign<0?neg(u):u;
}
static int variation(const int64_t *p,int n) {
    int s=0,v=0;
    for(int i=0;i<=n;i++) if(p[i]) {
        int t=p[i]<0?-1:1;
        if(s && s!=t) v++;
        s=t;
    }
    return v;
}
static bool translate(int64_t *p,int n,int step) {
    for(int j=n;j>0;j--) {
        tick();
        for(int i=j-1;i<n;i++) {
            int64_t m;
            if(__builtin_mul_overflow(p[i+1],(int64_t)step,&m) ||
               __builtin_add_overflow(p[i],m,&p[i])) return false;
        }
    }
    return true;
}
static void reverse(int64_t *p,int n) {
    for(int i=0;i<n-i;i++) {
        int64_t t=p[i];p[i]=p[n-i];p[n-i]=t;
    }
}

/* Evaluate the transformed polynomial rather than P near clusters.
   There is exactly one sign change. If t>1, bisect its reciprocal
   to keep Horner products bounded, even for very large roots. */
static double locate(const int64_t *p,int n,End a,End b) {
    double v=p[n];
    for(int i=n-1;i>=0;i--) v+=p[i];
    bool rev=(v<0)==(p[0]<0);
    if(rev) { End tmp=a;a=b;b=tmp; }
    double l=0,r=1;
    for(int it=0;it<112;it++) {
        if(!(it&7)) tick();
        double m=(l+r)*.5;
        if(m==l || m==r) break;
        v=p[rev?0:n];
        for(int i=n-1;i>=0;i--) v=v*m+p[rev?n-i:i];
        if(!v) { l=r=m;break; }
        if((v<0)==(p[rev?n:0]<0)) l=m;
        else r=m;
    }
    double t=(l+r)*.5;
    return (a.a+b.a*t)/(a.c+b.c*t);
}
/* Accelerate a run of identical continued-fraction steps. Certify
   an entire empty (0,k] by zero variations of (1+t)^n P(k/(1+t))
   and a nonzero constant. No root is jumped on a numeric guess.
   For a cluster near zero apply the same test to the reversal. */
static bool advance(int64_t *p,int64_t *q,int n,End *a,End b) {
    int last=0;
    for(int k=2;k>0 && k<=(1<<29);k*=2) {
        if((int64_t)a->a+(int64_t)k*b.a>INT32_MAX ||
           (int64_t)a->c+(int64_t)k*b.c>INT32_MAX) break;
        int64_t scale=1;
        int i=0;
        for(;i<=n;i++) {
            if(i && __builtin_mul_overflow(scale,(int64_t)k,&scale)) break;
            if(__builtin_mul_overflow(p[i],scale,&q[n-i])) break;
        }
        if(i<=n || !translate(q,n,1) || !q[0] || variation(q,n)) break;
        last=k;
    }
    while(last>=2) {
        memcpy(q,p,(n+1)*sizeof *q);
        if(translate(q,n,last)) {
            memcpy(p,q,(n+1)*sizeof *p);
            a->a+=last*b.a;
            a->c+=last*b.c;
            return true;
        }
        last/=2;
    }
    return false;
}
static bool visit(Scan *s,int64_t *p,int n,End a,End b,int depth) {
    int jumps=0;
again:
    tick();
    while(n && !*p) { p++;n--; }
    while(n && !p[n]) n--;
    int v=variation(p,n);
    if(!v) return true;
    int sign=s->mirror;
    if(v==1) {
        if(s->count>=ROOT_DEG) return false;
        E item;
        if(n==1 && p[0]!=INT64_MIN && p[1]!=INT64_MIN) {
            int64_t u,w;
            if(!__builtin_mul_overflow((int64_t)a.a,p[1],&u) &&
               !__builtin_mul_overflow((int64_t)b.a,p[0],&w) &&
               !__builtin_sub_overflow(u,w,&u) && u!=INT64_MIN) {
                int64_t d;
                if(!__builtin_mul_overflow((int64_t)a.c,p[1],&d) &&
                   !__builtin_mul_overflow((int64_t)b.c,p[0],&w) &&
                   !__builtin_sub_overflow(d,w,&d) && d && d!=INT64_MIN) {
                    item=rational64(sign*u,d);
                    if(op(item)==NUM) { s->out[s->count++]=item; return true; }
                }
            }
        }
        double x=sign*locate(p,n,a,b);
        if(!isfinite(x)) return false;
        E lo=edge(a,sign),hi=edge(b,sign);
        E bounds=sign<0?node(PAIR,hi,lo):node(PAIR,lo,hi);
        int index=(s->count+1)*sign*(p[n]<0?-1:1);
        item=node(ALG_ROOT,s->coeff,node(PAIR,integer(index),node(PAIR,bounds,real(x))));
        s->out[s->count++]=item;
        return true;
    }
    if(depth>=28 || a.a>INT32_MAX-b.a || a.c>INT32_MAX-b.c) return false;
    End h={a.a+b.a,a.c+b.c};
    int mem=scratch_mark();
    int64_t *q=scratch_try((n+1)*sizeof *q);
    if(!q) return false;
    if(jumps<64) {
        bool moved=advance(p,q,n,&a,b);
        if(!moved) {
            reverse(p,n);
            moved=advance(p,q,n,&b,a);
            reverse(p,n);
        }
        if(moved) {
            jumps++;
            scratch_release(mem);
            goto again;
        }
    }
    /* Right child uses t=1+z. The left child uses t=z/(1+z).
       Reversing, translating and reversing computes the latter.
       The shared endpoint t=1 is always checked separately. */
    memcpy(q,p,(n+1)*sizeof *q);
    reverse(q,n);
    if(!translate(q,n,1) || !translate(p,n,1)) return false;
    reverse(q,n);
    bool rational=!p[0];
    if(sign>0?!visit(s,q,n,a,h,depth+1):!visit(s,p,n,h,b,depth+1)) return false;
    if(rational) {
        if(s->count>=ROOT_DEG) return false;
        s->out[s->count++]=edge(h,sign);
    }
    bool ok=sign>0?visit(s,p,n,h,b,depth+1):visit(s,q,n,a,h,depth+1);
    scratch_release(mem);
    return ok;
}
static int scan(QPoly *p,E *out) {
    if(!p->d || !cas_integer_coeffs(p)) return -1;
    int64_t *u=scratch_try((p->d+1)*sizeof *u);
    if(!u) return -1;
    Scan s={out,list(p->c,p->d+1),0,-1};
    for(;s.mirror<=1;s.mirror+=2) {
        if(s.mirror>0 && isint(p->c[0],0)) {
            if(s.count>=ROOT_DEG) return -1;
            out[s.count++]=integer(0);
        }
        for(int i=0;i<=p->d;i++) u[i]=(i%2?s.mirror:1)*(int64_t)num(p->c[i]);
        if(!visit(&s,u,p->d,(End){0,1},(End){1,0},0)) return -1;
    }
    return s.count<=p->d?s.count:-1;
}
int cas_isolate_simple(QPoly *p,E *out) {
    int mem=scratch_mark();
    int n=scan(p,out);
    scratch_release(mem);
    return n;
}
static int rank_of(E a) { return num(left(right(a))); }
static E interval(E a) { return left(right(right(a))); }

E cas_root_edge(E a,bool upper) {
    E p=interval(a);
    return upper?right(p):left(p);
}

/* Exact sign of d^n P(m/d). Each intermediate value is stored in
   signed radix 2^30 digits. Even with two products and a carry the
   sum fits int64_t. The highest nonzero digit dominates all smaller
   ones combined. Use this only when a rational bound falls inside
   the arc, where forming its rational powers can already overflow. */
static int rational_sign(E coefficients,E b) {
    int mem=scratch_mark(),n=length(coefficients)-1;
    int size=2+(31*(n+1)+5)/30;
    int *u=scratch_try(2*size*sizeof *u);
    if(!u) return 2;
    const int64_t base=1LL<<30;
    int *v=u+size;
    int64_t m=num(b),d=den(b);
    v[0]=1;
    for(int j=n;j>=0;j--) {
        tick();
        int64_t c=num(nth(coefficients,j)),carry=0,t=0;
        for(int i=0;i<size;i++) {
            int64_t w=m*u[i]+c*v[i]+carry,r=d*v[i]+t;
            u[i]=(int)(w%base);
            v[i]=(int)(r%base);
            carry=w/base; t=r/base;
        }
        if(carry || t) { scratch_release(mem);return 2; }
    }
    int s=0;
    while(size && !s) { int v0=u[--size]; s=(v0>0)-(v0<0); }
    scratch_release(mem);
    return s;
}

/* Only compare a root with its own family, a rational or a signed
   square root. Inside the isolating arc reduce P(b) to A+B*b
   modulo t^2-b^2. The sign immediately to the right is encoded
   in the hidden sign of the printed (positive) root index. */
int cas_root_order(E a,E b) {
    if(b==a) return 0;
    if(op(b)==ALG_ROOT) {
        if(left(a)!=left(b)) return 2;
        int i=rank_of(a),j=rank_of(b);
        if(i<0) i=-i;
        if(j<0) j=-j;
        return (i>j)-(i<j);
    }
    E l=cas_root_edge(a,false),h=cas_root_edge(a,true);
    if(op(l)==NUM) {
        int u=risch_cut_compare(l,b);
        if(u>=0 && u!=2) return 1;
        if(u==2) return 2;
    }
    if(op(h)==NUM) {
        int u=risch_cut_compare(h,b);
        if(u<=0) return -1;
        if(u==2) return 2;
    }
    if(op(b)==NUM) {
        int s=rational_sign(left(a),b);
        return s==2?2:rank_of(a)>0?-s:s;
    }
    int sign;
    E q=cas_cut_square(b,&sign);
    if(!q) return 2;
    E u=integer(0),v=u,t=integer(1),p=left(a);
    while(p) {
        u=cas_add_mul(u,left(p),t);
        p=right(p);
        if(p) { v=cas_add_mul(v,left(p),t);p=right(p); }
        if(op(u)!=NUM || op(v)!=NUM) return 2;
        if(p && op(t=mul(t,q))!=NUM) return 2;
    }
    int cmp=risch_cut_compare(mul(v,b),neg(u));
    return cmp==2?2:rank_of(a)>0?-cmp:cmp;
}

static int distinct(QPoly *p,E *out) {
    if(!p->d) return -1;
    if(!squarefree_mod(p->c,p->d)) {
        QPoly d;
        if(!qp_deriv(&d,p) || !qp_gcd(&d,p,&d) ||
           (d.d && !qp_div(p,p,&d))) return -1;
    }
    return cas_isolate_simple(p,out);
}

extern int cas_sparse_real625(E,E,E *);
extern E cas_root_radical(E);

/* Discover t=(a*x+b)^step in a first pass, then rewrite in t. Stop
   whenever a different affine argument or a bare x is encountered. */
typedef struct { E x,base; int step; } Stride;
static E compress(E f,Stride *s,bool rewrite) {
    tick();
    if(!depends(f,s->x)) return f;
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==POW && cas_exact_den(b)==1 && num(b)>0 && polynomial_order(a,s->x)==1) {
        if(!s->base) s->base=a;
        if(s->base!=a) return 0;
        if(rewrite) return power(s->x,integer(num(b)/s->step));
        int m=num(b),n=s->step;
        while(n) { int r=m%n; m=n; n=r; }
        s->step=m;
        return f;
    }
    if(k<ADD || k>NEG) return 0;
    a=compress(a,s,rewrite);
    if(!a) return 0;
    if(k!=NEG && !(b=compress(b,s,rewrite))) return 0;
    return rewrite?node(k,a,b):f;
}

/* Even powers have a descending negative half and an ascending
   positive half, joined at zero. Odd powers are increasing throughout.
   The signs are decided before radical conversion using isolating arcs. */
static int lifted(E f,E x,QFrac *z,E *out) {
    int n=cas_sparse_real625(f,x,out);
    if(n>=0) return n;
    Stride s={.x=x};
    if(!compress(f,&s,false) || s.step<=1 || !qf_read(s.base,x,z) ||
       z->q.d || z->p.d!=1) return -1;
    E a=divide(z->p.c[1],z->q.c[0]),b=divide(z->p.c[0],z->q.c[0]);
    if(!cas_exact_num(a) || op(b)!=NUM) return -1;
    E g=compress(f,&s,true);
    if(!g || !qf_read(g,x,z) || !z->p.d || z->q.d) return -1;
    E *small=scratch(ROOT_DEG*sizeof(E));
    n=distinct(&z->p,small);
    if(n<0) return -1;
    int m=0;
    for(int i=0;i<n;i++) {
        E y=small[i];
        int sign=risch_cut_compare(y,integer(0));
        if(sign==2) return -1;
        if(sign<0 && !(s.step&1)) continue;
        y=cas_root_radical(y);
        E v=power(sign<0?neg(y):y,rat(1,s.step));
        out[m++]=sign<0?neg(v):v;
    }
    if(!(s.step&1) && m) {
        int k=m-isint(out[0],0);
        memmove(out+k,out,m*sizeof(E));
        for(int i=0;i<k;i++) out[i]=neg(out[m+k-i-1]);
        m+=k;
    }
    for(int i=0;i<m;i++) {
        out[i]=divide(sub(out[i],b),a);
        if(op(out[i])==REAL) return -1;
    }
    if(num(a)<0) for(int i=0;i<m/2;i++) {
        E t=out[i]; out[i]=out[m-i-1]; out[m-i-1]=t;
    }
    return m;
}

/* Multiplicity at the top of a product has no effect on this
   command. Keep the exponent inside every sum and difference. */
static E deflate(E f) {
    tick();
    int k=op(f);
    if(k==POW && cas_exact_den(right(f))==1 && num(right(f))>0)
        return deflate(left(f));
    if(k==MUL) return node(k,deflate(left(f)),deflate(right(f)));
    if(k==DIV) return node(k,deflate(left(f)),right(f));
    if(k==NEG) return deflate(left(f));
    return f;
}

extern int cas_projective_real732(E *,int,E *);

/* Larger exact families need no general-purpose isolator or stored
   high-degree ALG_ROOT. Leave unrecognized inputs on the usual path. */
static E projective_list(E f,E x,int degree,bool indexed)
{
    if(degree<=ROOT_DEG || degree>63 || scratch_available()<5000) return 0;
    CasCheckpoint cp=cas_checkpoint();
    E *a=0,*out=scratch_try(degree*sizeof(E));
    if(!out) return 0;
    if(indexed) {
        a=scratch_try((degree+1)*sizeof(E));
        if(a) for(int i=0;i<=degree;i++,f=right(f)) a[i]=left(f);
    } else {
        int d;
        a=cas_dense_poly(f,x,&d);
        if(d!=degree) a=0;
    }
    int n=a?cas_projective_real732(a,degree,out):-1;
    E y=0;
    if(n>=0) {
        if(indexed && num(x)>n) return fail("Root index");
        if(!n) return fail("No real roots");
        y=indexed?out[num(x)-1]:list(out,n);
    }
    scratch_release(cp.mem);
    return retain_expr(cp.pool,y);
}

E cas_real_roots(E f,E x,bool indexed) {
    if(indexed && op(f)==LIST && cas_exact_den(x)==1 && num(x)>0) {
        E y=projective_list(f,x,length(f)-1,true);
        if(y) return y;
    }
    CasCheckpoint check_pos=cas_checkpoint();
    int pos=check_pos.pool,mem=check_pos.mem;
    QFrac *z=scratch(sizeof *z);
    QPoly *p=&z->p;
    int degree=!indexed && op(x)==VAR?polynomial_order(f,x):-1;
    if(degree>ROOT_DEG) {
        E *roots=scratch(2*ROOT_DEG*sizeof(E));
        int n=lifted(f,x,z,roots);
        if(n<0) {
            /* Roll back failed charts before trying the smaller product. */
            cas_rewind(mem,pos);
            z=scratch(sizeof *z); p=&z->p;
            E g=deflate(f);
            if(g!=f) {
                f=g;
                degree=polynomial_order(g,x);
                if(degree>ROOT_DEG) {
                    roots=scratch(2*ROOT_DEG*sizeof(E));
                    n=lifted(g,x,z,roots);
                }
            }
        }
        if(n<0 && degree>ROOT_DEG) {
            E y=projective_list(f,x,degree,false);
            if(y) { scratch_release(mem); return retain_expr(pos,y); }
        }
        if(n>=0) {
            if(!n) return fail("No real roots");
            E y=list(roots,n);
            scratch_release(mem);
            return retain_expr(pos,y);
        }
    }
    E *out=scratch(ROOT_DEG*sizeof(E));
    if(indexed) {
        if(cas_exact_den(x)!=1 || num(x)<1 || num(x)>ROOT_DEG || op(f)!=LIST)
            return fail("Root index");
        int n=length(f);
        if(n<2 || n>ROOT_DEG+1) return fail("Degree 1..31");
        p->d=n-1;
        for(int i=0;i<n;i++,f=right(f)) {
            p->c[i]=left(f);
            if(op(p->c[i])!=NUM) return fail("Rational coeffs");
        }
        if(isint(p->c[p->d],0)) return fail("Leading zero");
    } else if(degree<0 || !qf_read(f,x,z) ||
              z->q.d || !p->d) return fail("Rational poly 1..31");
    int n=distinct(p,out);
    if(n<0) {
        n=cas_projective_real732(p->c,p->d,out);
    }
    if(n<0) return fail("Root isolation");
    if(indexed && num(x)>n) return fail("Root index");
    if(!n) return fail("No real roots");
    for(int i=0;i<n;i++) out[i]=cas_root_radical(out[i]);
    E y=indexed?out[num(x)-1]:list(out,n);
    scratch_release(mem);
    return retain_expr(pos,y);
}


/* Test small convergents exactly. A double may propose a candidate
   but only a zero of the integer polynomial in the open arc wins. */
static E as_rational(E a) {
    double x=numeric(a,0,0),u=fabs(x);
    int p=1,q=0,r=0,s=1;
    for(int j=0;j<32 && u<=INT32_MAX;j++) {
        int k=(int)u;
        if((p && k>(INT32_MAX-r)/p) || (q && k>(INT32_MAX-s)/q)) break;
        int h=k*p+r,d=k*q+s;
        if(fabs(fabs(x)*d-h)<1e-7) {
            int saved=mark();
            E b=rat(x<0?-h:h,d);
            if(cas_root_order(a,b)==0) return retain_expr(saved,b);
            rewind_pool(saved);
        }
        r=p;p=h;s=q;q=d;
        u-=k;
        if(!u) break;
        u=1/u;
    }
    return 0;
}

/* Prefer an ordinary real radical for x^j (a*x^n+b). The zero
   at the origin, if present, was already emitted as an integer. */
E cas_root_radical(E a) {
    if(op(a)!=ALG_ROOT) return a;
    E exact=as_rational(a);
    if(exact) return exact;
    E p=left(a);
    while(isint(left(p),0)) p=right(p);
    int d=length(p)-1;
    if(d<1) return a;
    if(d==2) {
        E u=nth(p,2),h=divide(neg(nth(p,1)),mul(integer(2),u));
        E v=sub(mul(h,h),divide(left(p),u));
        if(op(h)==NUM && cas_exact_num(v)>0) {
            E t=unary(SQRT,v);
            int side=cas_root_order(a,h);
            if(side==-1) return sub(h,t);
            if(side==1) return add(h,t);
        }
    }
    E t=right(p);
    while(right(t)) {
        if(!isint(left(t),0)) return a;
        t=right(t);
    }
    E v=divide(neg(left(p)),left(t));
    if(op(v)!=NUM) return a;
    E r=power(v,rat(1,d));
    return d%2==0 && numeric(a,0,0)<0?neg(r):r;
}
