/* Equality of finite real limits. Work in a sparse polynomial tower
   with a nonnegative square root r adjoined by r^2=P at each stage.
   A zero normal form suffices; a nonzero one is inconclusive.
   Domain obligations are collected BEFORE cross multiplication. */
#include "integrate.h"

enum { AXES=6, TERMS=32, GUARDS=12, WIDTH=5, MASK=(1<<WIDTH)-1 };
typedef uint32_t Key;
typedef struct { int n; Key k[TERMS]; E c[TERMS]; } Poly;
typedef struct { Poly p,q; } Ratio;
typedef struct { E atom; bool positive; Poly square; } Axis;
typedef struct { int side; bool nz; Poly p; } Guard;
typedef struct {
    int axes,guards,side,budget;
    bool bad;
    Axis axis[AXES];
    Guard guard[GUARDS];
    Poly tmp;
} Field;

static E one(void) { return integer(1); }
static bool exact(E v) { return op(v)==NUM || op(v)==WIDE; }
static int signum(E v) { return num64(v)<0?-1:1; }
static Key unit(int i) { return 1u<<(i*WIDTH); }
static int exponent(Key k,int j) { return (k>>(j*WIDTH))&MASK; }
static void term(Poly *p,Key k,E v) {
    p->n=!isint(v,0); p->k[0]=k; p->c[0]=v;
}
static bool identical(const Poly *a,const Poly *b) {
    return a->n==b->n && !memcmp(a->k,b->k,a->n*sizeof(Key)) &&
           !memcmp(a->c,b->c,a->n*sizeof(E));
}
static bool insert(Poly *p,Key k,E c) {
    if(!exact(c)) return false;
    if(isint(c,0)) return true;
    int i=0;
    while(i<p->n && p->k[i]>k) i++;
    if(i<p->n && p->k[i]==k) {
        c=add(c,p->c[i]);
        if(!exact(c)) return false;
        if(!isint(c,0)) { p->c[i]=c;return true; }
        p->n--;
        for(;i<p->n;i++) { p->k[i]=p->k[i+1];p->c[i]=p->c[i+1]; }
        return true;
    }
    if(p->n==TERMS) return false;
    for(int j=p->n++;j>i;j--) { p->k[j]=p->k[j-1];p->c[j]=p->c[j-1]; }
    p->k[i]=k;p->c[i]=c;
    return true;
}
static bool combine(Poly *a,const Poly *b,bool minus) {
    for(int i=0;i<b->n;i++)
        if(!insert(a,b->k[i],minus?neg(b->c[i]):b->c[i])) return false;
    return true;
}

/* A square reduces only to earlier generators. Never infer nonzero
   from a basis vector: different roots may be algebraically dependent. */
static bool reduce(Field *f,Key k,E c,int depth) {
    if(depth>10 || !exact(c) || --f->budget<0 || scratch_available()<768) return false;
    tick();
    for(int i=f->axes-1;i>=0;i--) if(f->axis[i].square.n && exponent(k,i)>=2) {
        Poly *p=&f->axis[i].square;
        k-=2*unit(i);
        for(int j=0;j<p->n;j++) {
            for(int h=0;h<i;h++)
                if(exponent(k,h)+exponent(p->k[j],h)>MASK) return false;
            if(!reduce(f,k+p->k[j],mul(c,p->c[j]),depth+1)) return false;
        }
        return true;
    }
    return insert(&f->tmp,k,c);
}
static bool product(Field *f,Poly *p,const Poly *a,const Poly *b) {
    f->tmp.n=0;
    for(int i=0;i<a->n;i++) for(int j=0;j<b->n;j++) {
        for(int h=0;h<f->axes;h++)
            if(exponent(a->k[i],h)+exponent(b->k[j],h)>MASK) return false;
        if(!reduce(f,a->k[i]+b->k[j],mul(a->c[i],b->c[j]),0)) return false;
    }
    *p=f->tmp;
    return true;
}
static E ratio(const Poly *a,const Poly *b) {
    if(!a->n || a->n!=b->n || memcmp(a->k,b->k,a->n*sizeof(Key))) return 0;
    E r=divide(a->c[0],b->c[0]);
    if(!exact(r)) return 0;
    for(int i=0;i<a->n;i++) if(mul(r,b->c[i])!=a->c[i]) return 0;
    return r;
}

/* -2 negative, -1 nonpositive, 0 unknown, 1 nonnegative, 2 positive. */
static int sign(const Field *f,const Poly *p) {
    /* A quadratic in one generator is sign definite on the whole
       real line when the discriminant is negative. */
    if(p->n==3 && !p->k[2] && p->k[0]==2*p->k[1]) {
        int j=0;
        while(j<f->axes && p->k[1]!=unit(j)) j++;
        if(j==f->axes) return 0;
        E d=mul(p->c[1],p->c[1]),t=mul(p->c[0],p->c[2]);
        if(exact(d) && exact(t) && exact(t=cas_scale(4,t)) && exact(d=sub(d,t))) {
            if(isint(d,0)) return signum(p->c[0]);
            if(signum(d)<0) return 2*signum(p->c[0]);
        }
    }
    int s=0;
    bool strict=false;
    if(!p->n) return 1;
    for(int i=0;i<p->n;i++) {
        int c=signum(p->c[i]);
        if(s && s!=c) return 0;
        s=c;
        bool nz=true;
        for(int j=0;j<f->axes;j++) if(exponent(p->k[i],j)) {
            const Axis *a=&f->axis[j];
            if(!a->positive && !a->square.n && (exponent(p->k[i],j)&1)) return 0;
            if(!a->positive) nz=false;
        }
        strict|=nz;
    }
    return strict?2*s:s;
}
static bool strict(int s) { return s==2 || s==-2; }

/* For P=U+V where V contains r, P(U-V)=U^2-V^2. A nonzero
   product proves P nonzero. If U and V have opposite weak signs,
   the zero sets of P and the product coincide, including U=V=0. */
static int conjugate(Field *f,Poly *p,bool nz) {
    int s=sign(f,p);
    if(strict(s) || (!nz && s>0)) return s;
    int j,shared=-1;
    for(j=f->axes-1;j>=0;j--) {
        if(!f->axis[j].square.n) continue;
        int k=0;
        for(int i=0;i<p->n;i++) if(exponent(p->k[i],j)) k++;
        if(k && k<p->n) break;
        if(k) shared=j;
    }
    if(j<0) j=shared;
    if(j<0) return s;
    int mem=scratch_mark();
    Poly *u=scratch_try(2*sizeof(Poly));
    if(!u) { f->bad=true;return 0; }
    Poly *v=u+1;
    for(int i=0;i<p->n;i++) {
        Poly *q=exponent(p->k[i],j)?v:u;
        q->k[q->n]=p->k[i];q->c[q->n++]=p->c[i];
    }
    bool pure=!u->n;
    int a=sign(f,u),b=sign(f,v);
    if(!v->n || !product(f,u,u,u) || !product(f,v,v,v) || !combine(u,v,true))
        f->bad=true;
    else {
        int d=sign(f,u);
        if(strict(d)) {
            if(nz) s=2;
            else if(d>0 && a) s=a>0?2:-2;
            else if(d<0 && b) s=b>0?2:-2;
        } else if(nz && (pure || a*b<0)) *p=*u;
    }
    scratch_release(mem);
    return s;
}
/* P and P^2 exclude the same points. Check proportionality before
   squaring to avoid inflating a common guard. */
static bool same_zeros(Field *f,const Poly *p,const Poly *q) {
    if(ratio(p,q)) return true;
    int mem=scratch_mark();
    Poly *t=scratch_try(sizeof *t);
    bool same=t && ((product(f,t,p,p) && ratio(t,q)) ||
                    (product(f,t,q,q) && ratio(t,p)));
    scratch_release(mem);
    return same;
}
static bool guard(Field *f,const Poly *p,bool nz) {
    if(!p->n) return !nz;
    int mem=scratch_mark();
    Poly *q=scratch_try(sizeof *q);
    if(!q) return false;
    *q=*p;
    int s=conjugate(f,q,nz);
    if(nz && q->n==1) {
        for(int j=0;j<f->axes;j++) {
            int k=exponent(q->k[0],j);
            if(k>1) q->k[0]-=(k-1)*unit(j);
        }
    }
    if(f->bad || (nz && !q->n) || (!nz && s==-2)) return false;
    if((nz && !strict(s)) || (!nz && s<=0)) {
        int i=0;
        while(i<f->guards) {
            Guard *g=&f->guard[i];
            if(g->nz==nz) {
                if(nz && same_zeros(f,q,&g->p)) break;
                E r=!nz?ratio(q,&g->p):0;
                if(r && signum(r)>0) break;
            }
            i++;
        }
        if(i==f->guards) {
            if(i==GUARDS) return false;
            f->guards++;
            f->guard[i].p=*q;
            f->guard[i].nz=nz;
        }
        f->guard[i].side|=f->side;
    }
    scratch_release(mem);
    return true;
}
static bool domains(Field *f,Ratio *w) {
    term(&w->p,0,one());term(&w->q,0,one());
    for(int i=0;i<f->guards;i++) {
        Guard *g=&f->guard[i];
        if(g->side==3) continue;
        if(!g->nz) return false;
        Poly *p=g->side==1?&w->p:&w->q;
        if(!product(f,p,p,&g->p)) return false;
    }
    return same_zeros(f,&w->p,&w->q);
}

/* Adjoin the nonnegative square root. A rational square multiplier
   may be moved outside with its positive root, never its signed base. */
static E rational_root(E a) {
    if(op(a)!=NUM || num(a)<=0) return 0;
    int u=(int)sqrt((double)num(a)),v=(int)sqrt((double)den(a));
    return u*u==num(a) && v*v==den(a)?rat(u,v):0;
}
static bool radical(Field *f,Poly *p) {
    if(!p->n) return true;
    if(p->n==1 && !p->k[0]) {
        E c=rational_root(p->c[0]);
        if(c) { term(p,0,c);return true; }
    }
    for(int i=0;i<f->axes;i++) if(f->axis[i].square.n) {
        E r=rational_root(ratio(p,&f->axis[i].square));
        if(r) { term(p,unit(i),r);return true; }
    }
    /* Constant radicals can share a square class in any order.
       For instance sqrt(3) = sqrt(2)*sqrt(6)/2. */
    if(p->n==1 && !p->k[0]) for(int mask=3;mask<(1<<f->axes);mask++) {
        if(!(mask&(mask-1))) continue;
        E v=p->c[0];
        Key key=0;
        for(int j=0;j<f->axes;j++) if(mask&(1<<j)) {
            Poly *d=&f->axis[j].square;
            if(d->n!=1 || d->k[0] || op(d->c[0])!=NUM ||
               op(v=divide(v,d->c[0]))!=NUM) { v=0;break; }
            key+=unit(j);
        }
        E c=rational_root(v);
        if(c) { term(p,key,c);return true; }
    }
    if(f->axes==AXES) return false;
    int i=f->axes;
    f->axis[i].positive=sign(f,p)==2;
    f->axis[i].square=*p;
    f->axes++;
    term(p,unit(i),one());
    return true;
}
static bool power_poly(Field *f,Poly *p,int n) {
    int mem=scratch_mark();
    Poly *w=scratch_try(sizeof *w);
    if(!w) return false;
    *w=*p;
    term(p,0,one());
    while(n) {
        if((n&1) && !product(f,p,p,w)) return false;
        n/=2;
        if(n && !product(f,w,w,w)) return false;
    }
    scratch_release(mem);
    return true;
}
static bool read_ratio(Field *f,E v,Ratio *r,int depth) {
    if(depth>20 || --f->budget<0 || scratch_available()<1024) return false;
    int k=op(v);
    term(&r->q,0,one());
    if(exact(v)) { term(&r->p,0,v);return true; }
    if(k==VAR || k==PI || k==EULER) {
        int i=0;
        while(i<f->axes && f->axis[i].atom!=v) i++;
        if(i==AXES) return false;
        if(i==f->axes) {
            f->axis[i].atom=v;
            f->axis[i].positive=k!=VAR;
            f->axes++;
        }
        term(&r->p,unit(i),one());
        return true;
    }
    if((k<ADD || k>NEG) && k!=SQRT && k!=ABS) return false;
    E a=left(v),b=right(v);
    if(!read_ratio(f,a,r,depth+1)) return false;
    Poly *p=&r->p,*q=&r->q;
    if(k==NEG) {
        for(int i=0;i<p->n;i++) p->c[i]=neg(p->c[i]);
        return true;
    }
    if(k==ABS || k==SQRT || (k==POW && cas_exact_num(b)==1 && den(b)==2)) {
        /* sqrt(P/Q)=sqrt(PQ)/|Q|, including negative Q. */
        if(!product(f,p,p,k==ABS?p:q) || (k!=ABS && !guard(f,p,false))) return false;
        return radical(f,p) && product(f,q,q,q) && radical(f,q);
    }
    if(k==POW) {
        if(cas_exact_den(b)!=1 || num(b)<-MASK || num(b)>MASK) return false;
        int n=num(b);
        if(n<=0 && !guard(f,p,true)) return false;
        if(n<0) { f->tmp=*p;*p=*q;*q=f->tmp;n=-n; }
        return power_poly(f,p,n) && power_poly(f,q,n);
    }
    int mem=scratch_mark();
    Ratio *s=scratch_try(sizeof *s);
    if(!s || !read_ratio(f,b,s,depth+1)) return false;
    if(k==DIV) {
        if(!guard(f,&s->p,true)) return false;
        f->tmp=s->p;s->p=s->q;s->q=f->tmp;
    }
    if(k==ADD || k==SUB) {
        if(!identical(q,&s->q) &&
           (!product(f,p,p,&s->q) || !product(f,&s->p,&s->p,q) ||
            !product(f,q,q,&s->q))) return false;
        if(!combine(p,&s->p,k==SUB)) return false;
    } else if(!product(f,p,p,&s->p) || !product(f,q,q,&s->q)) return false;
    scratch_release(mem);
    return true;
}
static bool check(E a,E b) {
    Field *f=scratch_try(sizeof *f);
    Ratio *u=scratch_try(3*sizeof *u);
    if(!f || !u) return false;
    Ratio *v=u+1;
    f->budget=8192;
    f->side=1;
    if(!read_ratio(f,a,u,0)) return false;
    f->side=2;
    if(!read_ratio(f,b,v,0) || !domains(f,u+2)) return false;
    if(f->guards && !contains_kind(a,VAR) && !contains_kind(b,VAR)) return false;
    Poly *x=&u->p,*y=&v->p;
    if(!product(f,x,x,&v->q) || !product(f,y,y,&u->q)) return false;
    if(identical(x,y)) return true;
    /* The two cross-products may be squared only on matching
       half-lines. No branch is selected by sampling a parameter. */
    int s=conjugate(f,x,false),t=conjugate(f,y,false);
    return !f->bad && s*t>0 && product(f,x,x,x) && product(f,y,y,y)
        && identical(x,y);
}
bool cas_limit_equal710(E a,E b) {
    if(!a || !b || scratch_available()<sizeof(Field)+4*sizeof(Ratio)+1500) return false;
    CasCheckpoint cp=cas_checkpoint();
    bool ok=check(a,b);
    cas_rewind(cp.mem,cp.pool);
    return ok;
}
