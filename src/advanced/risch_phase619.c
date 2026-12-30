/* Sparse exponential sums over Q. Each term means
   c exp(g(x) + a + i (u(x) + b + pi*t)), g,u with no constant.
   Keep translations separate: the cyclotomic order of the whole
   expression can be enormous even when only a few terms are present. */
#include "qfield.h"
#define Z integer(0)
#define O integer(1)
typedef struct Term { struct Term *next; E c,g,u,a,b,t; bool active; uint8_t degree; } Term;
typedef struct { Term *p,*q; } Fraction;
typedef struct { E x; int budget; bool empty; } Work;

static Term *put(Work *w,Term *head,Term v)
{
    if(--w->budget<0 || op(v.c)!=NUM || op(v.t)!=NUM || op(v.a)!=NUM ||
       contains_kind(v.u,REAL) || contains_kind(v.g,REAL) || contains_kind(v.b,REAL))
        return NULL;
    for(Term *p=head;p;p=p->next)
        if(p->g==v.g && p->u==v.u && p->t==v.t && p->a==v.a && p->b==v.b) {
            p->c=add(p->c,v.c);
            return op(p->c)==NUM?head:NULL;
        }
    Term *p=scratch_try(sizeof *p);
    if(p) { *p=v; p->next=head; }
    return p;
}

static Term *times(Work *w,Term *a,Term *b,Term *head,int sign)
{
    if(!a || !b) return NULL;
    for(;a;a=a->next) for(Term *p=b;p;p=p->next) {
        Term v={NULL,mul(a->c,p->c),add(a->g,p->g),add(a->u,p->u),
                add(a->a,p->a),add(a->b,p->b),add(a->t,p->t),false,0};
        if(sign<0) v.c=neg(v.c);
        head=put(w,head,v);
        if(!head) return NULL;
    }
    return head;
}

/* Project the squared norm onto rational scalars, one row at a time.
   For a primitive m-th root the Galois mean is mu(m)/phi(m).
   In a minimal vanishing sum of n rationally weighted roots every
   ratio has squarefree order with primes <= n (Mann's theorem).
   Thus first split into those cosets, avoiding any common lcm. */
static E trace(E a,E b,int n)
{
    int64_t d=(int64_t)den(a)*den(b);
    int64_t k=(int64_t)num(a)*den(b)-(int64_t)num(b)*den(a);
    if(k<0) k=-k;
    int64_t u=d,v=k;
    while(v) { int64_t r=u%v; u=v; v=r; }
    d=(d/u)*(1+(k/u%2));
    int64_t m=1;
    for(int j=2;j<=n && d>1;j++) if(d%j==0) {
        d/=j;
        if(d%j==0) return Z;
        m*=1-j;
    }
    return d==1?rational64(1,m):Z;
}

/* For algebraic a+i*b the different translations are independent
   over algebraic numbers (Lindemann-Weierstrass). Distinct translations
   need exact separation before a nonzero conclusion. */
static bool group(const Term *a,const Term *b)
{
    return a->g==b->g && a->u==b->u && a->a==b->a && a->b==b->b;
}

/* -1 unknown, 0 identically zero, 1 nonzero constant, 2 varying.
   Record whole nonzero groups. A single zero projection does not
   imply that the coefficient of the corresponding root disappears. */
static int classify(Term *p,E x)
{
    int n=0,kind=0;
    bool certain=true;
    for(Term *a=p;a;a=a->next) {
        if(++n>32) return -1;
        a->active=false;
        if(op(a->b)!=NUM) for(Term *b=p;b;b=b->next)
            if(a->b!=b->b && !cas_strict_sign(sub(a->b,b->b)) &&
               !cas_strict_sign(sub(cas_pow_int(a->b,2),cas_pow_int(b->b,2))))
                certain=false;
        for(int j=0;j<2;j++) {
            E *u=j?&a->g:&a->u;
            if(*u==Z) continue;
            QFrac t;
            if(!qf_read(*u,x,&t) || t.q.d || t.p.c[0]!=Z) certain=false;
            else {
                *u=qp_expr(&t.p,x);
                if(t.p.d>a->degree) a->degree=t.p.d;
            }
        }
    }
    for(Term *a=p;a;a=a->next) {
        tick();
        int saved=mark();
        E s=Z;
        for(Term *b=p;b;b=b->next)
            if(group(a,b)) {
                E t=trace(a->t,b->t,n);
                if(op(t)!=NUM || op(t=mul(t,b->c))!=NUM || op(s=add(s,t))!=NUM) return -1;
            }
        if(s!=Z) {
            for(Term *b=p;b;b=b->next) if(group(a,b)) b->active=true;
            if(!certain) return -1;
            if(a->g!=Z || a->u!=Z) kind=2;
            else if(!kind) kind=1;
        }
        rewind_pool(saved);
    }
    return kind;
}

static bool shift(Work *w,Term *p,E f,int s,bool trig)
{
    int k=op(f);
    if(k==ADD || k==SUB || k==NEG)
        return shift(w,p,left(f),k==NEG?-s:s,trig) &&
               (k==NEG || shift(w,p,right(f),k==SUB?-s:s,trig));
    E r=cas_pi_turns(f);
    if(trig && r) p->t=add(p->t,s<0?neg(r):r);
    else if(trig && k==SQRT && op(left(f))==NUM && num(left(f))>0)
        p->b=add(p->b,s<0?neg(f):f);
    else if(trig && k==LOG && left(f)==w->x)
        p->u=add(p->u,s<0?neg(f):f);
    else {
        E t=O;
        if(k==MUL && op(left(f))==NUM) { t=left(f); f=right(f); }
        if(!trig && op(f)==LOG && op(left(f))==NUM && num(left(f))>0 &&
           cas_exact_den(t)==1 && num(t)>=-8 && num(t)<=8) {
            E v=cas_pow_int(left(f),s*num(t));
            if(op(v)!=NUM) return false;
            p->c=mul(p->c,v);
            return op(p->c)==NUM;
        }
        if(op(f)!=NUM && f!=w->x && !(op(f)==POW && left(f)==w->x &&
           cas_exact_den(right(f))==1 && num(right(f))>0 && num(right(f))<=ROOT_DEG)) return false;
        E *dest=op(f)==NUM?(trig?&p->b:&p->a):(trig?&p->u:&p->g);
        *dest=add(*dest,mul(s<0?neg(t):t,f));
    }
    return true;
}

static Term *wave(Work *w,int k,E f)
{
    Term *head=NULL;
    for(int j=1;j>=-1;j-=2) {
        Term p={NULL,k==EXP?O:rat(1,2),Z,Z,Z,Z,Z,false,0};
        if(k==SIN) p.t=rat(-j,2);
        if(k==SINH && j<0) p.c=neg(p.c);
        if(!shift(w,&p,f,j,k==SIN || k==COS)) return NULL;
        if(!(head=put(w,head,p)) || k==EXP) return head;
    }
    return head;
}

static Term *constant(Work *w,E v)
{
    return put(w,NULL,(Term){NULL,v,Z,Z,Z,Z,Z,false,0});
}

static bool fraction(Work *w,E f,Fraction *r,int depth)
{
    if(depth<=0 || --w->budget<0) return false;
    int k=op(f);
    E a=left(f),b=right(f);
    Fraction l,h;
    if(k>=ADD && k<=NEG) {
        if(!fraction(w,a,&l,depth-1)) return false;
        if(k==NEG) { r->q=l.q; r->p=times(w,l.p,constant(w,O),NULL,-1); return r->p!=NULL; }
        if(k==POW) {
            if(!isint(b,2) && !isint(b,-2)) return false;
            if(isint(b,-2)) {
                if(classify(l.q,w->x)<1) return false;
                Term *v=l.p;l.p=l.q;l.q=v;
            }
            h=l;
        } else if(!fraction(w,b,&h,depth-1)) return false;
        if(k==DIV) {
            int t=classify(h.p,w->x);
            if(!t) w->empty=true;
            if(t!=1 || classify(h.q,w->x)<1) return false;
            Term *v=h.p; h.p=h.q; h.q=v;
        }
        if(!(r->q=times(w,l.q,h.q,NULL,1))) return false;
        if(k==ADD || k==SUB) {
            if(!(r->p=times(w,l.p,h.q,NULL,1))) return false;
            r->p=times(w,l.q,h.p,r->p,k==SUB?-1:1);
        } else r->p=times(w,l.p,h.p,NULL,1);
    } else {
        if(!(r->q=constant(w,O))) return false;
        if(k==NUM) r->p=constant(w,f);
        else if(k==EULER) r->p=wave(w,EXP,O);
        else if(k==SQRT && (isint(a,2) || isint(a,3) || isint(a,5) || isint(a,6))) {
            /* Use a raw product so simplification cannot rebuild sqrt(6). */
            if(isint(a,6)) {
                E root=node(MUL,unary(SQRT,integer(2)),unary(SQRT,integer(3)));
                return fraction(w,root,r,depth-1);
            }
            E z=divide(cas_pi(),integer(isint(a,2)?4:isint(a,3)?6:5));
            Term *v=wave(w,COS,z);
            if(!v) return false;
            r->p=times(w,v,constant(w,integer(isint(a,5)?4:2)),NULL,1);
            if(isint(a,5) && r->p) r->p=put(w,r->p,(Term){NULL,integer(-1),Z,Z,Z,Z,Z,false,0});
        } else if(k==TAN || k==TANH) {
            r->p=wave(w,k==TAN?SIN:SINH,a);
            r->q=wave(w,k==TAN?COS:COSH,a);
        } else if(k==SIN || k==COS || k==EXP || k==SINH || k==COSH) r->p=wave(w,k,a);
        else return false;
    }
    return r->p && r->q;
}

static E primitive(Term *p,E x,int weight)
{
    E v=Z;
    for(Term *a=p;a;a=a->next) {
        if(!a->active || !num(a->c)) continue;
        /* Conjugate pairs have identical real parts. */
        for(Term *b=a->next;b;b=b->next)
            if(b->active && b->g==a->g && b->a==a->a && b->u==neg(a->u) &&
               b->b==neg(a->b) && b->t==neg(a->t)) {
                a->c=add(a->c,b->c);
                if(op(a->c)!=NUM) return 0;
                b->active=false;
                break;
            }
        E t=a->t;
        E phase=add(a->u,a->b);
        bool sine=den(t)==2;
        int j=num(t)%4;
        if(den(t)==1 || sine) {
            if(sine?(j==1 || j==-3):(j%2!=0)) a->c=neg(a->c);
        } else phase=add(phase,mul(t,cas_pi()));
        E h=mul(a->c,unary(EXP,a->a));
        if(a->g!=Z) return 0;
        E s=unary(sine?SIN:COS,phase);
        E z;
        if(a->u==Z) z=mul(s,weight?divide(cas_pow_int(x,2),integer(2)):x);
        else {
            E d=diff(a->u,x);
            E k=weight?divide(d,x):d;
            E y=unary(sine?COS:SIN,phase);
            if(sine) y=neg(y);
            if(op(k)==NUM && num(k)) z=divide(y,k);
            else if(weight && op(d)==NUM && num(d))
                z=divide(add(mul(x,y),divide(s,d)),d);
            else return 0;
        }
        v=add(v,mul(h,z));
    }
    return v;
}

/* For a single frequency k, z=f'/k and R^2=f^2+z^2 are a
   quadrature component and a positive constant, respectively. */
static E reciprocal(Term *p,E f,E x)
{
    E k=Z;
    for(;p;p=p->next) if(p->active) {
        if(p->g!=Z || p->degree!=1) return 0;
        E t=diff(p->u,x);
        if(op(t)!=NUM || (k!=Z && k!=t && k!=neg(t))) return 0;
        k=t;
    }
    if(k==Z || contains_kind(f,LOG) || contains_kind(f,TAN) || contains_kind(f,TANH)) return 0;
    E z=divide(diff(f,x),k);
    E r=unary(SQRT,add(cas_pow_int(subst(f,x,Z),2),cas_pow_int(subst(z,x,Z),2)));
    if(r==Z) return 0;
    E v=divide(cas_log_abs(divide(sub(r,z),f)),mul(r,k));
    return contains_kind(v,REAL)?0:v;
}

/* For a nonconstant polynomial exponent P, integrating B exp(P)
   requires y'+P'y=B in the coefficient field. A simple pole excludes
   a rational y. For B=1 this fails when deg(P)>1 by degree at infinity.
   With B=sqrt(Q) for squarefree Q, the odd component y/B is rational.
   Its equation has logarithmic residue 1/2 at each root, forcing it
   to vanish there and excluding all finite poles; degrees then clash. */
E risch_phase619(E f,E x,bool *proved,bool *empty)
{
    extern bool risch_candidate617(E,int,int *);
    int budget=160;
    if(!risch_candidate617(f,22,&budget) || scratch_available()<4500 || cas_degrees() ||
       !(contains_kind(f,SIN) || contains_kind(f,COS) || contains_kind(f,EXP) ||
         contains_kind(f,SINH) || contains_kind(f,COSH))) return 0;
    enum { UNIT, LINEAR, SIMPLE_POLE, RADICAL } weight=UNIT;
    QFrac t;
    if(op(f)==DIV && qf_read(right(f),x,&t) && t.p.d==1 && !t.q.d) {
        weight=SIMPLE_POLE; f=left(f);
    } else if(op(f)==MUL) {
        E a=left(f),b=right(f);
        if(b==x || op(b)==SQRT) { E z=a;a=b;b=z; }
        if(a==x) { weight=LINEAR; f=b; }
        else if(op(a)==MUL && left(a)==x) { weight=LINEAR; f=mul(right(a),b); }
        else if(op(a)==SQRT && qf_read(left(a),x,&t) && t.p.d && !t.q.d && num(t.p.c[t.p.d])>0) {
            QPoly d,h;
            if(!qp_deriv(&d,&t.p) || !qp_gcd(&h,&d,&t.p) || h.d) return 0;
            weight=RADICAL; f=b;
        }
    }
    Work w={x,340,false};
    Fraction r;
    bool inverse=!weight && op(f)==DIV && left(f)==O;
    if(inverse) f=right(f);
    if(!fraction(&w,f,&r,18)) { *empty=w.empty; return 0; }
    int denType=classify(r.q,x);
    if(!denType) *empty=true;
    if(denType!=1) return 0;
    int type=classify(r.p,x);
    if(inverse) {
        if(!type) *empty=true;
        return type==2?reciprocal(r.p,f,x):0;
    }
    if(!type) return Z;
    if(type<0) return 0;
    if(type==2 && weight!=LINEAR) {
        bool obstruction=weight>=SIMPLE_POLE;
        for(Term *p=r.p;p;p=p->next)
            if(p->active && p->degree>1) obstruction=true;
        if(obstruction) { *proved=true;return 0; }
    }
    if(weight>=SIMPLE_POLE || r.q->next || r.q->a!=Z || r.q->b!=Z || r.q->t!=Z) return 0;
    E v=primitive(r.p,x,weight);
    if(v) v=divide(v,r.q->c);
    return v && !contains_kind(v,REAL)?v:0;
}
