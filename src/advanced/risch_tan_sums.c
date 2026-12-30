/* Sparse Hermite reduction at both ends of a single tangent chart.
   Neither the polynomial degrees nor the output sum bounds are array
   sizes. Use the existing exact coefficient field and single-power
   primitives. Never split a nonconstant residue into independent
   non-elementarity claims. */
#include "radfield.h"
#include "dfield.h"

extern E risch_plain(E,E,bool *);
extern E risch_algebraic_tangent(E,E,E,E,bool *);

typedef struct Term {
    struct Term *next;
    int n;
    E a;
} Term;
typedef struct {
    Field k;
    E t;
    Term *chunk;
    unsigned used;
} Chart;

static E one(void) { return integer(1); }
static E zero(void) { return integer(0); }
static Term *find(Term *p,int n) {
    for(;p;p=p->next) if(p->n==n) return p;
    return NULL;
}
static bool put(Chart *s,Term **p,int64_t n,E a) {
    if(s->k.bad || n < -INT32_MAX || n>INT32_MAX) return false;
    if(isint(a,0)) return true;
    Term *r=find(*p,n);
    if(r) r->a=field_calc(&s->k,ADD,r->a,a);
    else {
        if(s->used>=160) return false;
        if(!(s->used%8) && !(s->chunk=scratch_try(8*sizeof *r))) return false;
        r=s->chunk+(s->used++%8);
        *r=(Term){*p,n,a};
        *p=r;
    }
    return !s->k.bad;
}
static bool product(Chart *s,Term **p,Term *a,Term *b,bool inverse) {
    if(inverse) {
        Term *v=NULL;
        for(;b;b=b->next) if(!isint(b->a,0)) {
            if(v) return false;
            v=b;
        }
        if(!v) return false;
        for(;a;a=a->next)
            if(!put(s,p,(int64_t)a->n-v->n,field_calc(&s->k,DIV,a->a,v->a))) return false;
    } else {
        for(;a;a=a->next) for(Term *v=b;v;v=v->next) {
            tick();
            if(!put(s,p,(int64_t)a->n+v->n,field_calc(&s->k,MUL,a->a,v->a))) return false;
        }
    }
    return true;
}
/* Only monomial divisors in t are allowed, even if the corresponding
   numerator would vanish. Other poles require a separate reduction. */
static bool read_poly(Chart *s,Term **p,E f,unsigned depth) {
    tick();
    if(depth>26) return false;
    if(f==s->t) return put(s,p,1,one());
    if(!depends(f,s->t)) return put(s,p,0,field_value(&s->k,f));
    E a=left(f),b=right(f);
    int k=op(f);
    Term *l=NULL,*r=NULL;
    if(k==POW && cas_exact_den(b)==1) {
        int n=num(b);
        if(a==s->t) return put(s,p,n,one());
        if(op(a)==DIV && isint(left(a),1) && right(a)==s->t)
            return put(s,p,-(int64_t)n,one());
        if(n<1 || n>6 || !read_poly(s,&l,a,depth+1)) return false;
        r=l;
        for(int j=1;j<n;j++) {
            Term *v=NULL;
            if(!product(s,&v,r,l,false)) return false;
            r=v;
        }
        *p=r;
        return true;
    }
    if(k!=NEG && k!=ADD && k!=SUB && k!=DIV && k!=MUL) return false;
    if(!read_poly(s,&l,a,depth+1)) return false;
    if(k!=NEG && !read_poly(s,&r,b,depth+1)) return false;
    if(k==MUL || k==DIV) return product(s,p,l,r,k==DIV);
    if(k==NEG) { r=l; l=NULL; }
    for(;r;r=r->next) if(!put(s,&l,r->n,k==ADD?r->a:neg(r->a))) return false;
    *p=l;
    return true;
}

/* Let T=t or 1/t and T'=h(T^2+sign), L'=h, C'=hT. Subtract
   D(Q*T^(n-1)/(n-1)), Q=A_n/h. This removes A_n*T^n and
   subtracts Q'/(n-1), sign*A_n in the two lower positions.
   Prefer this step for a cancelling pair or a coefficient that
   cannot be integrated separately. Jump over arbitrary gaps for
   individually integrable terms using the finite-sum recurrence.
   Once only one obstructed power remains at this pole, the other
   orientation and A_0 are regular here. The single-power residue
   test in risch_tangent.c therefore still applies. */
static E side(Chart *s,Term **p,E u,E h,int sign,int dir,E y,bool *proved) {
    Field *k=&s->k;
    E t=dir>0?s->t:divide(one(),s->t);
    E l=sign<0 || dir<0?neg(u):u;
    if(dir<0 && sign>0) h=neg(h);
    int fun=sign>0?(dir>0?COS:SIN):(dir>0?COSH:SINH);
    E c=unary(fun,u);
    c=neg(unary(LOG,fun==COSH?c:unary(ABS,c)));
    unsigned steps=0;
    for(;;) {
        int n=0,others=0;
        Term *r=NULL;
        for(Term *v=*p;v;v=v->next) if(dir*v->n>0 && !isint(v->a,0)) {
            if(dir*v->n>n) { r=v; n=dir*v->n; }
            others++;
        }
        if(!r) return y;
        tick();
        E a=r->a,q=field_calc(k,DIV,a,h);
        Term *low=n>2?find(*p,dir*(n-2)):NULL;
        E drop=sign>0?a:neg(a);
        bool cancel=low && low->a==drop;
        E b=n%2 || cancel?zero():field_calc(k,DIV,field_diff(k,q),h);
        if(k->bad) return 0;
        r->a=zero();
        bool single=op(n%2?q:b)==NUM;
        if(!single && others==1) { *proved=true; return 0; }
        if(!single || cancel) {
            if(n<2 || ++steps>12) return 0;
            E d=integer(n-1);
            /* Cancel the large integer multiplier before differentiating
               Q: D((n-1)*x^3) can overflow a NUM while D(x^3) fits. */
            Field trial=*k;
            E v=field_calc(&trial,DIV,q,d);
            if(trial.bad) {
                /* The isolated pair has no other term at this pole.
                   Leave d outside the whole primitive if d*den(Q)
                   would overflow, reducing only (DQ/h)*T^(n-1). */
                if(!cancel || others!=2) return 0;
                E a1=field_calc(k,DIV,field_diff(k,q),h);
                E b1=n%2?field_calc(k,DIV,field_diff(k,a1),h):zero();
                if(k->bad) return 0;
                if(op(n%2?b1:a1)!=NUM) { *proved=true; return 0; }
                E p1=power(t,d);
                if(isint(a1,0)) return add(y,node(MUL,q,node(DIV,p1,d)));
                E y1=risch_compact_power(u,t,l,c,a1,b1,sign,n-1);
                if(!y1) return 0;
                return add(y,node(DIV,sub(mul(q,p1),y1),d));
            }
            E rest=field_diff(k,v);
            if(!put(s,p,dir*(n-1),neg(rest)) || !put(s,p,dir*(n-2),neg(drop))) return 0;
            y=cas_add_mul(y,v,power(t,d));
        } else {
            E v=n==1?mul(q,c):risch_compact_power(u,t,l,c,q,b,sign,n);
            if(!v) return 0;
            y=add(y,v);
        }
    }
}

E risch_tan_sums(const Tower *c,E f,E u,E h,int sign,bool *proved) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Chart s={.k={.x=c->x},.t=node(sign>0?TAN:TANH,u,0)};
    if(c->depth) { s.k.algebraic=true; s.k.radical=c; }
    Term *p=NULL;
    E y=0;
    if(read_poly(&s,&p,f,0)) {
        y=side(&s,&p,u,h,sign,1,zero(),proved);
        if(y) y=side(&s,&p,u,h,sign,-1,y,proved);
        Term *r=find(p,0);
        if(y && r && !isint(r->a,0)) {
            bool ignored=false;
            E a=risch_plain(r->a,c->x,&ignored);
            y=a?add(y,a):0;
        }
    }
    scratch_release(mem);
    return retain_expr(saved,y);
}

/* The ordinary int() dispatcher omits the branch-aware strict
   solver. Reuse the same chart before expanding a high power. */
static bool large_tangent(E f) {
    tick();
    int k=op(f);
    if(k==NEG) return large_tangent(left(f));
    if(k==MUL || k==DIV || k==ADD || k==SUB)
        return large_tangent(left(f)) || large_tangent(right(f));
    if(k!=POW || cas_exact_den(right(f))!=1) return false;
    E a=left(f);
    if(op(a)==DIV && isint(left(a),1)) a=right(a);
    if(op(a)==ADD || op(a)==SUB) {
        if(isint(left(a),1) || isint(left(a),-1)) a=right(a);
        else if(isint(right(a),1) || isint(right(a),-1)) a=left(a);
        if(op(a)!=TANH) return false;
    }
    int n=num(right(f));
    return (op(a)==TAN || op(a)==TANH) && (n>DF_MAX || n < -DF_MAX);
}
E risch_large_tangent(E f,E x,bool *proved) {
    if(!large_tangent(f)) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E y=risch_algebraic_tangent(f,x,0,0,proved);
    scratch_release(mem);
    return retain_expr(saved,y);
}

/* The same polynomial weights are often entered as 1/cos(u)^2
   or 1/cosh(u)^2. Only invert individual even powers on a
   multiplicative path, never invert the summands of a denominator.
   Zero means no change. Preserve raw products for the field checks. */
static E rewrite(E f,bool inverse,unsigned depth) {
    tick();
    if(depth>26) return 0;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==POW && cas_exact_den(b)==1) {
        int n=num(b);
        if(n < -12 || n>12 || n%2 || (inverse?n<=0:n>=0)) return 0;
        int fun=op(a);
        bool hyper=fun==SINH || fun==COSH;
        if(!hyper && fun!=SIN && fun!=COS) return 0;
        bool cot=fun==SIN || fun==SINH;
        E t=node(hyper?TANH:TAN,left(a),0);
        E w=node(POW,t,integer(cot?-2:2));
        E v=hyper?(cot?node(SUB,w,one()):node(SUB,one(),w)):node(ADD,one(),w);
        int m=(inverse?n:-n)/2;
        return m==1?v:node(POW,v,integer(m));
    }
    bool prod=k==DIV || k==MUL;
    if(!prod && k!=NEG && (inverse || (k!=ADD && k!=SUB))) return 0;
    E l=rewrite(a,inverse,depth+1);
    if(k==NEG) return l?node(NEG,l,0):0;
    bool inv=inverse!=(k==DIV);
    E r=rewrite(b,inv,depth+1);
    if(!l && !r) return 0;
    if(!l) l=inverse?node(DIV,one(),a):a;
    if(!r) r=inv?node(DIV,one(),b):b;
    return node(prod?MUL:k,l,r);
}
E risch_tan_weights(E f) {
    E g=large_tangent(f)?rewrite(f,false,0):0;
    return g?g:f;
}
