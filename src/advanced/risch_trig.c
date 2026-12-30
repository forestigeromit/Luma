/* Commensurate circular and hyperbolic extensions. Write the input as
   c*u' R(S(k*u),C(k*u)), k integral. First try the two real parity
   substitutions and tan(u) / tanh(u). The remaining charts tan(u/2)
   and exp(u) rationalize every rational combination in their family.
   Primitives are local on intervals avoiding poles and chart cuts.
   This is a construction only: failure is never a negative certificate. */
#include "qfield.h"
#include <limits.h>

extern E risch_rational_extra(E f,E x);

enum Chart { COSINE, SINE, TANGENT, HALF_ANGLE, EXPONENTIAL };
typedef struct {
    E x,phase,step;
    int sign,numerator,denominator;
    bool exponential;
} Family;
typedef struct { E outer,body; } Split;
/* A rational function times at most one power of the complementary
   generator w. Its square belongs to Q(t) in every chart. */
typedef struct { QFrac r; bool odd; } Form;
typedef struct { const Family *family; enum Chart chart; QFrac square; } Map;

static E zero(void) { return integer(0); }
static E one(void) { return integer(1); }
static int gcd(int a,int b)
{
    while(b) { int r=a%b; a=b; b=r; }
    return a;
}
static int kind(int k)
{
    return k>=SIN && k<=TAN?1:k>=SINH && k<=TANH?-1:0;
}
static E first_wave(E f,E x)
{
    if(op(f)<ADD) return 0;
    tick();
    if(kind(op(f)) && depends(f,x)) return f;
    if(op(f)>NEG) return 0;
    E a=first_wave(left(f),x);
    return a?a:first_wave(right(f),x);
}

/* Exact proportionality, including differently written rational phases.
   Never compare floating point samples of the two arguments. */
static E proportion(E a,E b,E x)
{
    if(isint(b,0)) return 0;
    if(a==b) return one();
    E r=divide(a,b);
    if(op(r)==NUM) return r;
    int saved=mark();
    QFrac q;
    if(qf_read(r,x,&q) && !q.p.d && !q.q.d && op(q.p.c[0])==NUM)
        return q.p.c[0];
    rewind_pool(saved);
    return 0;
}
static E scaled(E a,E *factor)
{
    *factor=one();
    while(op(a)==NEG || (op(a)==MUL && op(left(a))==NUM)
          || (op(a)==DIV && op(right(a))==NUM)) {
        if(op(a)==NEG) { *factor=neg(*factor); a=left(a); }
        else if(op(a)==MUL) { *factor=mul(*factor,left(a)); a=right(a); }
        else { *factor=divide(*factor,right(a)); a=left(a); }
    }
    return a;
}
static bool quarters(E a,int *turn)
{
    E n;
    if(op(scaled(a,&n))!=PI || op(n)!=NUM || den(n)>2) return false;
    *turn=(num(n)%4)*(2/den(n));
    return true;
}
static E angle(E u,int sign,int *turn)
{
    *turn=0;
    if(sign<0 || (op(u)!=ADD && op(u)!=SUB)) return u;
    if(quarters(right(u),turn)) {
        if(op(u)==SUB) *turn=-*turn;
        return left(u);
    }
    if(quarters(left(u),turn)) return op(u)==ADD?right(u):neg(right(u));
    return u;
}
static E frequency(Family *f,E u)
{
    E c;
    E base=scaled(u,&c);
    if(op(c)!=NUM) return 0;
    if(base!=f->phase) {
        E a=proportion(base,f->phase,f->x);
        if(!a) return 0;
        c=mul(c,a);
    }
    if(op(c)!=NUM || isint(c,0) || num(c)==INT_MIN) return 0;
    int n=num(c)<0?-num(c):num(c),d=den(c);
    int m=f->denominator/gcd(f->denominator,d);
    if(m>INT_MAX/d) return 0;
    f->denominator=m*d;
    f->numerator=gcd(f->numerator,n);
    return c;
}

/* Keep an ordinary x-factor outside the rational body. Inside the body
   a wave node stores its frequency and integer quarter-turn only. These
   private nodes never escape the method's allocation boundary. */
static bool prepare(Family *f,E a,Split *out)
{
    tick();
    int k=op(a);
    *out=(Split){a,one()};
    if(k<ADD || !depends(a,f->x)) return true;
    if(kind(k) || (f->sign<0 && k==EXP)) {
        if(k!=EXP && kind(k)!=f->sign) return false;
        int turn;
        E u=angle(left(a),f->sign,&turn);
        E c=frequency(f,u);
        if(!c) return k==EXP;
        if(k==EXP) f->exponential=true;
        *out=(Split){one(),node(k,c,integer(turn))};
        return true;
    }
    if(k>NEG) return true;
    Split l,r;
    if(!prepare(f,left(a),&l)) return false;
    if(k==NEG) { *out=(Split){neg(l.outer),l.body}; return true; }
    if(k==POW) {
        E n=right(a);
        if(isint(l.body,1)) return true;
        if(cas_exact_den(n)!=1) return false;
        *out=(Split){power(l.outer,n),node(POW,l.body,n)};
        return true;
    }
    if(!prepare(f,right(a),&r)) return false;
    if(isint(l.body,1) && isint(r.body,1)) return true;
    if(k==MUL || k==DIV) {
        if(k==DIV && isint(r.outer,0)) return false;
        out->outer=binary(k,l.outer,r.outer);
        out->body=binary(k,l.body,r.body);
        return true;
    }
    if(op(l.outer)==NUM && op(r.outer)==NUM) {
        out->outer=one();
        out->body=binary(k,mul(l.outer,l.body),mul(r.outer,r.body));
        return true;
    }
    E c=proportion(l.outer,r.outer,f->x);
    if(!c) return false;
    *out=(Split){r.outer,binary(k,mul(c,l.body),r.body)};
    return true;
}

/* Finite Fourier sums avoid all chart cuts. A sparse product-to-sum
   convolution costs space for the modes present, not for their indices.
   For instance frequencies 1000, 1001 and 1002 produce at most four. */
typedef struct Mode {
    struct Mode *next;
    int n;
    E a;
    bool sine;
} Mode;
static bool put(Mode **p,int64_t n,bool sine,E a)
{
    if((!n && sine) || isint(a,0)) return true;
    if(n<0) { n=-n; if(sine) a=neg(a); }
    if(n>INT_MAX || op(a)!=NUM) return false;
    while(*p && ((*p)->n<n || ((*p)->n==n && (*p)->sine<sine))) {
        tick(); p=&(*p)->next;
    }
    if(*p && (*p)->n==n && (*p)->sine==sine) {
        E v=add((*p)->a,a);
        if(op(v)!=NUM) return false;
        if(isint(v,0)) *p=(*p)->next;
        else (*p)->a=v;
        return true;
    }
    Mode *m=scratch_try(sizeof *m);
    if(!m) return false;
    *m=(Mode){*p,(int)n,a,sine};
    *p=m;
    return true;
}
static bool convolve(int sign,Mode **out,const Mode *a,const Mode *b)
{
    Mode *result=NULL;
    for(const Mode *l=a;l;l=l->next) for(const Mode *r=b;r;r=r->next) {
        tick();
        int64_t i=l->n,j=r->n;
        E c=mul(l->a,r->a);
        if(op(c)!=NUM) return false;
        bool mixed=l->sine!=r->sine;
        if(!i || !j) {
            if(!put(&result,i+j,mixed,c)) return false;
            continue;
        }
        c=divide(c,integer(2));
        E plus=c,minus=c;
        if(l->sine && r->sine) {
            if(sign>0) plus=neg(c);
            else minus=neg(c);
        }
        if(!put(&result,i+j,mixed,plus) ||
           !put(&result,mixed && r->sine?j-i:i-j,mixed,minus)) return false;
    }
    *out=result;
    return true;
}
static bool modes(const Family *family,E f,Mode **out)
{
    tick();
    *out=NULL;
    int k=op(f);
    if(k==NUM) return put(out,0,false,f);
    if(k==TAN || k==TANH || k==DIV) return false;
    if(kind(k) || k==EXP) {
        E m=divide(left(f),family->step);
        if(cas_exact_den(m)!=1) return false;
        int n=num(m);
        if(k==EXP) return put(out,n,false,one()) && put(out,n,true,one());
        int turn=(num(right(f))%4+4)%4;
        bool sine=k==SIN || k==SINH;
        E sign=integer((sine?turn>=2:turn==1 || turn==2)?-1:1);
        return put(out,n,sine!=(bool)(turn&1),sign);
    }
    if(k<ADD || k>NEG) return false;
    Mode *a,*b;
    if(!modes(family,left(f),&a)) return false;
    if(k==POW) {
        E e=right(f);
        if(cas_exact_den(e)!=1 || num(e)<0) return false;
        if(!put(out,0,false,one())) return false;
        int n=num(e);
        while(n) {
            if((n&1) && !convolve(family->sign,out,*out,a)) return false;
            if((n>>=1) && !convolve(family->sign,&a,a,a)) return false;
        }
        return true;
    }
    if(k==NEG) {
        for(Mode *m=a;m;m=m->next) m->a=neg(m->a);
        *out=a;
        return true;
    }
    if(!modes(family,right(f),&b)) return false;
    if(k==MUL) return convolve(family->sign,out,a,b);
    for(Mode *m=b;m;m=m->next)
        if(!put(&a,m->n,m->sine,k==SUB?neg(m->a):m->a)) return false;
    *out=a;
    return true;
}
/* Real primitive for a trigonometric polynomial over
      a + b cos(m u + delta),  a^2 > b^2.
   Set s=sign(a)*sqrt(a^2-b^2), r=-b/(a+s), rho=|r|^(1/m).
   With z=exp(i u) the reciprocal is
      (1 + sum_{j>=1} r^j (z^(mj) exp(i j delta)+conjugate))/s.
   Filter the series -log(1-rho exp(i(u+g))) with m-th roots of
   unity, g=(delta+arg r+2*pi*j)/m. Multiplying by exp(-i n g)
   selects exactly exponents n mod m. The conjugate supplies the
   negative exponents. Since rho<1 the logarithm's argument remains
   in the open right half plane on every turn, with no chart cut.
   Frequencies n-l*m>0 from the opposite tail have coefficient
   (r^l-r^-l)/s instead, computed by a second-order recurrence. */
static bool short_modes(E f,int *room) {
    if(--*room<0) return false;
    int k=op(f);
    if(k==NUM || k==SIN || k==COS) return true;
    if(k==POW && cas_exact_den(right(f))==1 && num(right(f))>0 && num(right(f))<=5) {
        for(int j=0;j<num(right(f));j++) if(!short_modes(left(f),room)) return false;
        return true;
    }
    return (k==ADD || k==SUB || k==MUL || k==NEG) && short_modes(left(f),room)
           && (k==NEG || short_modes(right(f),room));
}
static E periodic(const Family *family,E body,E u)
{
    if(family->sign<0 || op(body)!=DIV || cas_degrees() ||
       (op(right(body))!=ADD && op(right(body))!=SUB) ||
       scratch_available()<5200) return 0;
    int limit=20;
    if(!short_modes(right(body),&limit) || !short_modes(left(body),&limit)) return 0;
    Mode *d,*v;
    if(!modes(family,right(body),&d) || !d || d->n || !d->next) return 0;
    E a=d->a;
    d=d->next;
    int m=d->n;
    if(m<3 || m>128 || (d->next && (d->next->n!=m || d->next->next))) return 0;
    E pi=cas_pi(),b=d->a,delta=zero(),b2=mul(b,b);
    int sign=cas_exact_num(b);
    if(d->next) {
        E h=d->next->a;
        delta=neg(unary(ATAN,divide(h,b)));
        b2=add(b2,mul(h,h));
        b=unary(SQRT,b2);
        if(sign<0) b=neg(b);
    } else if(d->sine) delta=mul(rat(-1,2),pi);
    E disc=sub(mul(a,a),b2);
    if(cas_exact_num(disc)<=0 || !modes(family,left(body),&v) || !v) return 0;
    E s=unary(SQRT,disc);
    E radius=divide(add(unary(ABS,a),s),sign<0?neg(b):b);
    if(num(a)<0) s=neg(s);
    bool flip=(sign<0)==(num(a)<0);
    E r=divide(integer(flip?-1:1),radius);
    double base=numeric(radius,0,0);
    if(!isfinite(base) || !(base>1+1e-9*m)) return 0;
    E j=0;
    for(const char *k="jknrstuvabcdfghlmopqwxyz";*k;k++) {
        E i=var(*k);
        if(!depends(u,i) && lookup(*k)==i) { j=i; break; }
    }
    if(!j) return 0;
    /* Multiply each log argument by 1/rho. This adds a real
       constant only and avoids repeated reciprocal powers. */
    E rho=power(radius,rat(1,m)),idx=cas_scale(2,j);
    E g=d->sine?mul(pi,divide(add(idx,rat(flip?1:-1,2)),integer(m))):
        divide(cas_add_mul(delta,pi,flip?add(idx,one()):idx),integer(m));
    E theta=add(u,g),x=sub(rho,unary(COS,theta)),y=unary(SIN,theta);
    E arc=unary(ATAN,divide(y,x)),log=unary(LOG,add(mul(x,x),mul(y,y)));
    E A=zero(),B=zero(),rest=zero();
    int room=6;
    for(;v;v=v->next) {
        int n=v->n;
        if(--room<0 || n>5*m || pow(base,(double)n/m)>1e4) return 0;
        E t=power(radius,rat(n,m)),h=divide(one(),t),angle=cas_scale(n,g);
        E c=unary(COS,angle),sn=unary(SIN,angle);
        A=cas_add_mul(A,mul(v->a,add(t,h)),v->sine?neg(sn):c);
        B=cas_add_mul(B,mul(v->a,sub(t,h)),v->sine?c:sn);
        E prev=zero(),cur=divide(integer(2),b);
        for(int l=1;l*m<n;l++) {
            int k=n-l*m;
            E phase=cas_scale(k,u);
            int turn=(v->sine?3:0)+(d->sine?l:0);
            if(d->next) phase=sub(phase,cas_scale(l,delta));
            E wave=unary(turn&1?COS:SIN,phase);
            if(turn&2) wave=neg(wave);
            rest=cas_add_mul(rest,mul(v->a,divide(cur,integer(k))),wave);
            E next=sub(neg(divide(cas_scale(2,mul(a,cur)),b)),prev);
            prev=cur;
            cur=next;
        }
        if(n%m==0) {
            E phase=cas_scale(n/m,delta);
            E c0=v->sine?neg(unary(SIN,phase)):unary(COS,phase);
            E mean=divide(mul(mul(v->a,c0),cas_pow_int(r,n/m)),s);
            rest=cas_add_mul(rest,mean,u);
        }
    }
    E term=cas_add_mul(mul(A,arc),mul(rat(1,2),B),log);
    E sum=cas_finite_sum(term,j,zero(),integer(m-1));
    return add(rest,divide(sum,cas_scale(m,s)));
}

static E fourier(const Family *family,E body,E u)
{
    if(op(body)==DIV) return periodic(family,body,u);
    Mode *a;
    if(!modes(family,body,&a)) return 0;
    E blocks[32]={0};
    for(;a;a=a->next) {
        E c=a->a,t=u;
        if(a->n) {
            E n=integer(a->n);
            c=divide(c,n);
            if(op(c)!=NUM) return 0;
            if(a->sine && family->sign>0) c=neg(c);
            int k=family->sign>0?(a->sine?COS:SIN):(a->sine?COSH:SINH);
            t=unary(k,mul(n,u));
        }
        t=mul(c,t);
        int i=0;
        while(blocks[i]) { t=add(blocks[i],t); blocks[i++]=0; }
        blocks[i]=t;
    }
    E sum=zero();
    for(int i=0;i<32;i++) if(blocks[i]) sum=add(blocks[i],sum);
    return sum;
}

static void constant(QFrac *r,E v)
{
    qp_set(&r->p,v); qp_set(&r->q,one());
}
static void monomial(QPoly *p,int d,E v)
{
    p->d=d;
    for(int j=0;j<d;j++) p->c[j]=zero();
    p->c[d]=v;
}
static bool equal(const QPoly *a,const QPoly *b)
{
    return a->d==b->d && !memcmp(a->c,b->c,(a->d+1)*sizeof(E));
}
static void cancel(QPoly *p,QPoly *q)
{
    if(!p->d || !q->d) return;
    if(equal(p,q)) { qp_set(p,one()); qp_set(q,one()); return; }
    int saved=mark();
    QPoly g,a,b;
    if(qp_gcd(&g,p,q) && g.d && qp_div(&a,p,&g) && qp_div(&b,q,&g)) {
        *p=a; *q=b;
    } else rewind_pool(saved);
}
/* Cancel before multiplication, and avoid squaring a common denominator
   in sums. Failure of a gcd simplification need not lose an exact result. */
static bool fraction(QFrac *out,int k,const QFrac *a,const QFrac *b)
{
    QFrac u=*a,v=*b;
    if(k==ADD || k==SUB) {
        if(equal(&u.q,&v.q)) {
            if(!qp_addmul(&u.p,&v.p,0,integer(k==ADD?1:-1))) return false;
            *out=u;
        } else {
            QPoly den=u.q,t;
            cancel(&u.q,&v.q);
            if(!qp_mul(&out->q,&den,&v.q) || !qp_mul(&out->p,&u.p,&v.q)
               || !qp_mul(&t,&v.p,&u.q)
               || !qp_addmul(&out->p,&t,0,integer(k==ADD?1:-1))) return false;
        }
    } else {
        if(k==DIV) {
            if(qp_zero(&v.p)) return false;
            QPoly t=v.p; v.p=v.q; v.q=t;
        }
        cancel(&u.p,&v.q); cancel(&u.q,&v.p);
        if(!qp_mul(&out->p,&u.p,&v.p) || !qp_mul(&out->q,&u.q,&v.q)) return false;
    }
    if(qp_zero(&out->p)) qp_set(&out->q,one());
    return !qp_zero(&out->q);
}
static bool combine(const Map *map,Form *a,int k,const Form *b)
{
    int exponent=a->odd;
    if(k==ADD || k==SUB) {
        if(qp_zero(&a->r.p)) exponent=b->odd;
        else if(!qp_zero(&b->r.p) && a->odd!=b->odd) return false;
    } else exponent+=k==MUL?b->odd:-b->odd;
    if(!fraction(&a->r,k,&a->r,&b->r)) return false;
    if(exponent==2 || exponent==-1)
        if(!fraction(&a->r,exponent==2?MUL:DIV,&a->r,&map->square)) return false;
    a->odd=exponent==1 || exponent==-1;
    return true;
}

/* S_{j+1}=2 C S_j-S_{j-1}, and similarly for C. For t=S use
   C=w with w^2=1-sign*t^2; for t=C use S=w. */
static bool chebyshev(const Map *map,Form *out,int n,bool sine)
{
    bool cosvar=map->chart==COSINE;
    QPoly prev,next,*cur=&out->r.p;
    qp_set(&out->r.q,one());
    qp_set(&prev,integer(!sine));
    out->odd=cosvar==sine;
    monomial(cur,!out->odd,one());
    for(int j=1;j<n;j++) {
        next=prev;
        if(!qp_scale(&next,integer(-1))
           || !qp_addmul(&next,cur,cosvar,integer(2))) return false;
        if(!cosvar && out->odd &&
           !qp_addmul(&next,cur,2,integer(-2*map->family->sign))) return false;
        prev=*cur; *cur=next;
        if(!cosvar) out->odd=!out->odd;
    }
    return true;
}

/* In a projective chart expand (1+i*t)^n, i^2=-sign. For t=tan(u/2)
   double every frequency first. The powers of cos are kept separate. */
static bool projective(const Map *map,Form *s,Form *c,int n)
{
    if(map->chart==HALF_ANGLE) n*=2;
    if(n>ROOT_DEG) return false;
    s->odd=c->odd=n&1;
    qp_set(&s->r.p,zero()); qp_set(&c->r.p,one());
    int64_t coeff=1;
    for(int j=1;j<=n;j++) {
        coeff=coeff*(n-j+1)/j;
        if(coeff>INT_MAX) return false;
        QPoly *p=j&1?&s->r.p:&c->r.p;
        while(p->d<j) p->c[++p->d]=zero();
        p->c[j]=integer((j&2) && map->family->sign>0?-(int)coeff:(int)coeff);
    }
    qp_set(&c->r.q,one());
    for(int i=0;i<n/2;i++)
        if(!qp_mul(&c->r.q,&c->r.q,&map->square.q)) return false;
    s->r.q=c->r.q;
    return true;
}

static bool wave(const Map *map,E f,Form *out)
{
    E multiplier=divide(left(f),map->family->step);
    if(cas_exact_den(multiplier)!=1 ||
       num(multiplier)<-ROOT_DEG || num(multiplier)>ROOT_DEG) return false;
    int m=num(multiplier),n=m<0?-m:m;
    if(!n) return false;
    if(op(f)==EXP) {
        if(map->chart!=EXPONENTIAL) return false;
        constant(&out->r,one());
        monomial(m>0?&out->r.p:&out->r.q,n,one());
        out->odd=false;
        return true;
    }
    Form sine,cosine,*s=&sine,*c=&cosine;
    if(map->chart==COSINE || map->chart==SINE) {
        if(!chebyshev(map,s,n,true) || !chebyshev(map,c,n,false)) return false;
    } else if(map->chart==EXPONENTIAL) {
        if(2*n>ROOT_DEG) return false;
        s->odd=c->odd=false;
        monomial(&s->r.p,2*n,one());
        monomial(&s->r.q,n,integer(2));
        c->r=s->r;
        s->r.p.c[0]=integer(-1); c->r.p.c[0]=one();
    } else if(!projective(map,s,c,n)) return false;
    if(m<0 && !qp_scale(&s->r.p,integer(-1))) return false;
    int turn=(num(right(f))%4+4)%4;
    if(turn&1) { Form *tmp=c; c=s; s=tmp; }
    if(turn>=2 && !qp_scale(&s->r.p,integer(-1))) return false;
    if((turn==1 || turn==2) && !qp_scale(&c->r.p,integer(-1))) return false;
    int k=op(f);
    *out=k==COS || k==COSH?*c:*s;
    return (k!=TAN && k!=TANH) || combine(map,out,DIV,c);
}
/* Keep the power's temporary fraction out of recursive conversion frames. */
static __attribute__((noinline)) bool raise_form(const Map *map,Form *out,int n)
{
    if(n==INT_MIN) return false;
    Form base=*out;
    constant(&out->r,one()); out->odd=false;
    int k=n<0?-n:n;
    while(k) {
        if((k&1) && !combine(map,out,n<0?DIV:MUL,&base)) return false;
        if((k>>=1) && !combine(map,&base,MUL,&base)) return false;
    }
    return true;
}
static bool convert(const Map *map,E f,Form *out)
{
    tick();
    int k=op(f);
    if(k==NUM) { constant(&out->r,f); out->odd=false; return true; }
    if(kind(k) || k==EXP) return wave(map,f,out);
    if(k<ADD || k>NEG || !convert(map,left(f),out)) return false;
    if(k==NEG) return qp_scale(&out->r.p,integer(-1));
    if(k==POW)
        return cas_exact_den(right(f))==1 &&
               raise_form(map,out,num(right(f)));
    int saved=scratch_mark();
    Form *b=scratch(sizeof *b);
    bool ok=convert(map,right(f),b) && combine(map,out,k,b);
    scratch_release(saved);
    return ok;
}

static E chart_poles(QFrac *,E,const Map *);
static E rational(QFrac *f,E t,const Map *map)
{
    cancel(&f->p,&f->q);
    E a=qf_expr(f,t);
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E y=risch_base(a,t);
    if(!y) {
        cas_rewind(mem,saved);
        y=risch_rational_extra(a,t);
    }
    /* Remove repeated chart factors before the general linear
       system. A rejected reduction must leave the original fraction
       and all its coefficient handles valid for the fallback. */
    if(!y && map && f->q.d>=2) {
        cas_rewind(mem,saved);
        QFrac *copy=scratch(sizeof *copy);
        *copy=*f;
        y=chart_poles(copy,t,map);
    }
    if(!y) {
        cas_rewind(mem,saved);
        y=tower_search(a,t);
    }
    scratch_release(mem);
    return y;
}

/* Half-angle denominators introduce high powers of V=t^2+1 even for
   an otherwise square-free function. A full gcd with the derivative can
   overflow before detecting this factor. In P/(V^n*S), subtract
   (A/V^(n-1))' with A*(1-n)*V'*S = P mod V. The inversion below is
   over Q or Q[i], including the analogous exponential pole V=t. */
static bool lower_pole(QFrac *f,const QPoly *v,E t,E *head)
{
    int mem=scratch_mark(),n=0;
    QPoly *s=scratch(sizeof *s);
    *s=f->q;
    while(s->d>=v->d && qp_div(s,s,v)) n++;
    if(n<2) { scratch_release(mem); return true; }
    QPoly *m=scratch(sizeof *m),*a=scratch(sizeof *a),*p=scratch(sizeof *p);
    QPoly *r=scratch(sizeof *r),*w=scratch(sizeof *w);
    E V=qp_expr(v,t);
    while(n>1) {
        tick();
        n--;
        if(!qp_deriv(m,v) || !qp_mul(m,m,s) || !qp_scale(m,integer(-n))) return false;
        *r=*m; *p=f->p;
        if(!qp_divrem(r,v,NULL) || !qp_divrem(p,v,NULL) || qp_zero(r)) return false;
        if(v->d==1) {
            E c=divide(p->c[0],r->c[0]);
            if(op(c)!=NUM) return false;
            qp_set(a,c);
        } else {
            E b=r->c[0],c=qp_at(r,1),d=p->c[0],e=qp_at(p,1);
            E norm=add(mul(b,b),mul(c,c));
            if(op(norm)!=NUM || isint(norm,0)) return false;
            E u=divide(add(mul(b,d),mul(c,e)),norm);
            E h=divide(sub(mul(b,e),mul(c,d)),norm);
            if(op(u)!=NUM || op(h)!=NUM) return false;
            a->d=!isint(h,0); a->c[0]=u; a->c[1]=h;
        }
        if(!qp_mul(w,m,a) || !qp_addmul(&f->p,w,0,integer(-1))) return false;
        if(a->d && (!qp_mul(w,v,s) || !qp_addmul(&f->p,w,0,neg(a->c[1]))))
            return false;
        if(!qp_div(&f->p,&f->p,v) || !qp_div(&f->q,&f->q,v)) return false;
        if(!qp_zero(a)) {
            bool minus=num(a->c[a->d])<0;
            if(minus && !qp_scale(a,integer(-1))) return false;
            E u=divide(qp_expr(a,t),cas_pow_int(V,n));
            *head=binary(minus?SUB:ADD,*head,u);
        }
    }
    scratch_release(mem);
    return true;
}
static E chart_poles(QFrac *f,E t,const Map *map)
{
    int d=f->q.d;
    E head=zero();
    if(map->chart==EXPONENTIAL) {
        QPoly v={1,{zero(),one()}};
        if(!lower_pole(f,&v,t,&head)) return 0;
    } else if(map->chart==TANGENT && map->family->sign<0) {
        QPoly v={1,{one(),one()}};
        if(!lower_pole(f,&v,t,&head)) return 0;
        v.c[0]=integer(-1);
        if(!lower_pole(f,&v,t,&head)) return 0;
    } else if(map->chart==TANGENT || map->chart==HALF_ANGLE) {
        QPoly v={2,{one(),zero(),one()}};
        if(!lower_pole(f,&v,t,&head)) return 0;
    }
    if(f->q.d==d) return 0;
    E tail=rational(f,t,NULL);
    return tail?add(head,tail):0;
}
/* A caller such as the Puiseux pullback may already use '~' inside
   the phase. Replacing atan(t) by u and then t by tan(u) must not
   replace anything inside that newly inserted u. */
static E chart_variable(E u) {
    for(int name='~';name>'z';name--) {
        E t=var(name);
        if(!depends(u,t)) return t;
    }
    return 0;
}
static E chart(const Family *family,E body,E u,enum Chart chart)
{
    Map *map=scratch(sizeof *map);
    map->family=family; map->chart=chart;
    constant(&map->square,one());
    int sign=family->sign;
    if(chart==COSINE || chart==SINE) {
        monomial(&map->square.p,2,integer(-sign));
        map->square.p.c[0]=integer(chart==COSINE?sign:1);
    } else if(chart!=EXPONENTIAL) {
        monomial(&map->square.q,2,integer(sign));
        map->square.q.c[0]=one();
    }
    Form *value=scratch(sizeof *value);
    if(!convert(map,body,value)) return 0;
    if(qp_zero(&value->r.p)) return zero();
    E back;
    if(chart==COSINE || chart==SINE) {
        if(!value->odd) return 0;
        if(chart==COSINE && !qp_scale(&value->r.p,integer(-sign))) return 0;
        int k=chart==COSINE?(sign>0?COS:COSH):(sign>0?SIN:SINH);
        back=unary(k,u);
    } else {
        if(value->odd) return 0;
        if(chart==EXPONENTIAL) {
            monomial(&map->square.q,1,one());
            back=unary(EXP,u);
        } else {
            if(chart==HALF_ANGLE) {
                u=divide(u,integer(2));
                qp_set(&map->square.p,integer(2));
            }
            back=unary(sign>0?TAN:TANH,u);
        }
        if(!fraction(&value->r,MUL,&value->r,&map->square)) return 0;
    }
    E t=chart_variable(u);
    if(!t) return 0;
    E y=rational(&value->r,t,map);
    if(!y) return 0;
    /* On each chart atan(tan(u)) and u differ only by a constant. */
    if(sign>0 && (chart==HALF_ANGLE || chart==TANGENT))
        y=subst(y,unary(ATAN,t),u);
    return subst(y,t,back);
}

/* The small polynomial engine has a fixed degree bound. For larger
   rational functions preserve the common powers explicitly and hand
   the numerator and denominator to the variable-size base integrator.
   Store P/Q * V^v, V=t for exponentials, V=1+t^2 for the half angle.
   Adding two fractions needs only the difference of the valuations.
   This matters for 1/(a+cosh(100*u)+cosh(u)), for example. */
typedef struct { E p,q; int v,cost; } Shifted;
typedef struct { const Family *family; E t,V; int limit; } LargeChart;

static bool large_wave(const LargeChart *map,E f,Shifted *r)
{
    E ratio=divide(left(f),map->family->step);
    if(cas_exact_den(ratio)!=1 ||
       num(ratio)>map->limit/2 || num(ratio)<-map->limit/2) return false;
    int m=num(ratio),n=m<0?-m:m,k=op(f);
    *r=(Shifted){one(),one(),0,2*n};
    if(k==EXP) { r->v=m; return true; }
    E s,c;
    if(map->family->sign<0) {
        E z=power(map->t,integer(2*n));
        s=sub(z,one()); c=add(z,one());
        if(k!=TANH) r->q=integer(2);
    } else {
        Map chart={.family=map->family,.chart=HALF_ANGLE};
        monomial(&chart.square.q,2,one());
        chart.square.q.c[0]=one();
        Form sn,cs;
        if(!projective(&chart,&sn,&cs,n)) return false;
        s=qp_expr(&sn.r.p,map->t); c=qp_expr(&cs.r.p,map->t);
    }
    if(m<0) s=neg(s);
    int turn=(num(right(f))%4+4)%4;
    if(turn&1) { E tmp=c; c=s; s=tmp; }
    if(turn>=2) s=neg(s);
    if(turn==1 || turn==2) c=neg(c);
    r->p=k==COS || k==COSH?c:s;
    if(k==TAN || k==TANH) r->q=c;
    else r->v=-n;
    return true;
}
static bool shifted(const LargeChart *map,E f,Shifted *v)
{
    tick();
    int k=op(f);
    if(k==NUM) { *v=(Shifted){f,one(),0,0}; return true; }
    if(k==EXP || kind(k)) return large_wave(map,f,v);
    if(k<ADD || k>NEG || !shifted(map,left(f),v)) return false;
    if(k==NEG) { v->p=neg(v->p); return true; }
    if(k==POW) {
        E e=right(f);
        if(cas_exact_den(e)!=1 || num(e)==INT_MIN) return false;
        int m=num(e),n=m<0?-m:m;
        if(n>map->limit/(v->cost?v->cost:1)) return false;
        if(m<0) { E a=v->p; v->p=v->q; v->q=a; }
        v->p=cas_pow_int(v->p,n); v->q=cas_pow_int(v->q,n);
        v->v*=m; v->cost*=n;
        return !isint(v->q,0);
    }
    Shifted w;
    if(!shifted(map,right(f),&w) || v->cost>map->limit-w.cost) return false;
    v->cost+=w.cost;
    if(k==MUL || k==DIV) {
        if(k==DIV) { E a=w.p; w.p=w.q; w.q=a; w.v=-w.v; }
        v->p=mul(v->p,w.p); v->q=mul(v->q,w.q);
        v->v+=w.v;
    } else {
        int order=v->v<w.v?v->v:w.v;
        if(v->v>order) v->p=mul(v->p,power(map->V,integer(v->v-order)));
        if(w.v>order) w.p=mul(w.p,power(map->V,integer(w.v-order)));
        if(v->q==w.q) v->p=binary(k,v->p,w.p);
        else {
            v->p=binary(k,mul(v->p,w.q),mul(w.p,v->q));
            v->q=mul(v->q,w.q);
        }
        v->v=order;
    }
    return !isint(v->q,0);
}
static E large_chart(const Family *family,E body,E u)
{
    E t=chart_variable(u),two=integer(2);
    if(!t) return 0;
    bool hyp=family->sign<0;
    LargeChart map={family,t,hyp?t:add(one(),power(t,two)),
                    (int)(scratch_available()/(32*sizeof(E)))};
    Shifted r;
    if(!shifted(&map,body,&r)) return 0;
    if(!hyp) r.p=mul(two,r.p);
    r.v--;
    if(r.v>0) r.p=mul(r.p,power(map.V,integer(r.v)));
    if(r.v<0) r.q=mul(r.q,power(map.V,integer(-r.v)));
    if(isint(r.q,0)) return 0;
    E y=risch_rational_extra(divide(r.p,r.q),t);
    if(!y) return 0;
    if(!hyp) {
        u=divide(u,two);
        y=subst(y,unary(ATAN,t),u);
    }
    return subst(y,t,unary(hyp?EXP:TAN,u));
}

static bool exact_result(E a)
{
    tick();
    while(op(a)==LIST) {
        if(!exact_result(left(a))) return false;
        a=right(a);
    }
    if(op(a)<ADD) return op(a)!=REAL;
    return exact_result(left(a)) && exact_result(right(a));
}
/* For u'=a*r(x), extract the exact x-independent factor a. A zero a
   makes the whole phase constant, so the remaining outer differential
   needs its own primitive on that branch. */
static E differential(E d,E x,E *scale)
{
    if(!depends(d,x)) { *scale=mul(*scale,d); return one(); }
    if(op(d)==NEG) { *scale=neg(*scale); return differential(left(d),x,scale); }
    if(op(d)==DIV && !depends(right(d),x)) {
        *scale=divide(*scale,right(d));
        return differential(left(d),x,scale);
    }
    if(op(d)!=MUL) return d;
    E l=differential(left(d),x,scale);
    return mul(l,differential(right(d),x,scale));
}
/* Evaluate the argument at x=0, then the private wave tags at that
   argument. A singular origin is not a licence to divide by zero. */
static E collapsed(E f,E x,E phase)
{
    tick();
    int k=op(f);
    if(f==x) return zero();
    if(k<ADD) return f;
    E a,b;
    if(phase && (kind(k) || k==EXP)) {
        a=mul(left(f),phase);
        if(!isint(right(f),0))
            a=add(a,mul(rat(num(right(f)),2),cas_pi()));
        b=0;
    } else {
        if(!phase && !depends(f,x)) return f;
        if(k>NEG) return 0;
        a=collapsed(left(f),x,phase);
        b=right(f)?collapsed(right(f),x,phase):0;
        if(!a || (right(f) && !b)) return 0;
    }
    if((k==DIV && isint(b,0)) || (k==POW && isint(a,0) && cas_exact_num(b)<0)
       || (k==TAN && isint(unary(COS,a),0))) return 0;
    return b?binary(k,a,b):unary(k,a);
}
static E construct(E f,E x,E *slope,E *flat)
{
    E wave=first_wave(f,x);
    if(!wave) return 0;
    Family family={.x=x,.sign=kind(op(wave)),.denominator=1};
    int turn;
    E factor;
    family.phase=scaled(angle(left(wave),family.sign,&turn),&factor);
    Split value;
    if(!prepare(&family,f,&value) || !family.numerator) return 0;
    family.step=rat(family.numerator,family.denominator);
    E u=mul(family.step,family.phase);
    E d=diff(u,x);
    if(isint(d,0)) return 0;
    E c=op(d)==NUM && !depends(value.outer,x)
        ?divide(value.outer,d):proportion(value.outer,d,x);
    if(!c) {
        E scale=one(),rest=differential(d,x,&scale);
        if(isint(scale,0) || !exact_result(scale)) return 0;
        E ratio=isint(rest,1) && !depends(value.outer,x)
            ?value.outer:proportion(value.outer,rest,x);
        if(!ratio) return 0;
        E factor,base=scaled(scale,&factor);
        if(op(factor)!=NUM || isint(factor,0)) return 0;
        /* factor comes from du/dx. The zero-frequency branch integrates
           the original amplitude, with no change of variable. */
        scale=base;
        c=divide(divide(ratio,factor),scale);
        double known=numeric(scale,0,0);
        if(known==0) return 0;
        if(!isfinite(known)) {
            E b=collapsed(family.phase,x,0);
            E r=b?collapsed(value.body,x,b):0;
            E g=isint(rest,1)?x:risch_base(rest,x);
            if(!r || !g) return 0;
            *slope=scale;
            *flat=mul(mul(ratio,g),r);
        }
    }
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E harmonic=fourier(&family,value.body,u);
    scratch_release(mem);
    if(harmonic) return mul(c,harmonic);
    rewind_pool(saved);
    const enum Chart charts[]={COSINE,SINE,TANGENT,
        family.sign>0?HALF_ANGLE:EXPONENTIAL};
    for(int i=family.exponential?3:0;i<4;i++) {
        E y=chart(&family,value.body,u,charts[i]);
        scratch_release(mem);
        if(y) return mul(c,y);
        rewind_pool(saved);
    }
    E y=large_chart(&family,value.body,u);
    scratch_release(mem);
    return y?mul(c,y):0;
}
E risch_trig_extra(E f,E x)
{
    E slope=0,flat=0;
    E y=construct(f,x,&slope,&flat);
    if(y && slope) y=piece(node(EQ,slope,zero()),flat,y);
    return y && exact_result(y)?y:0;
}

/* Simultaneous change of variable for a list of differentials and
   the arguments of their common phase. Each result must be rational
   in the SAME chart. Restrict the generator to a nonconstant rational
   function of x so a local inverse exists in an elementary extension:
   inverse trig/log followed by an algebraic equation. This matters
   when a rational Risch obstruction is pulled back to the original x.
   All intermediate frequency tags are local to this call. */
bool risch_wave_project(E x,E t,E drift,const E *in,int n,int nd,E *out,E *back,E *offset)
{
    E first=0;
    for(int j=nd;j<n && !first;j++) first=first_wave(in[j],x);
    if(!first) return false;
    Family family={.x=x,.sign=kind(op(first)),.denominator=1};
    int turn;
    E factor;
    family.phase=scaled(angle(left(first),family.sign,&turn),&factor);
    Split *args=scratch_try(n*sizeof *args);
    if(!args) return false;
    for(int j=0;j<n;j++) if(!prepare(&family,in[j],args+j)) return false;
    if(!family.numerator) return false;
    family.step=rat(family.numerator,family.denominator);
    E u=mul(family.step,family.phase);
    QFrac q;
    if(!qf_read(u,x,&q) || (!q.p.d && !q.q.d)) return false;
    E d=diff(u,x);
    if(isint(d,0)) return false;
    E slope=proportion(diff(drift,x),d,x);
    if(!slope || op(slope)!=NUM) return false;
    for(int j=0;j<n;j++) {
        E a=args[j].outer;
        if(j<nd && !isint(a,0)) a=proportion(a,d,x);
        if(!a || op(a)!=NUM) return false;
        args[j].outer=a;
    }
    int sign=family.sign;
    Map *map=scratch_try(sizeof *map);
    Form *v=scratch_try(sizeof *v);
    if(!map || !v) return false;
    map->family=&family;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    /* No inverse sine or cosine term is needed when drift is constant. */
    const enum Chart charts[]={SINE,COSINE,TANGENT,sign>0?HALF_ANGLE:EXPONENTIAL};
    int start=family.exponential?3:isint(slope,0)?0:sign>0?2:3;
    for(int i=start;i<4;i++) {
        cas_rewind(mem,saved);
        enum Chart c=map->chart=charts[i];
        bool parity=c==SINE || c==COSINE;
        *offset=zero();
        constant(&map->square,one());
        if(parity) {
            monomial(&map->square.p,2,integer(-sign));
            map->square.p.c[0]=integer(c==COSINE?sign:1);
            *back=unary(c==SINE?(sign>0?SIN:SINH):(sign>0?COS:COSH),u);
        } else if(c==EXPONENTIAL) {
            monomial(&map->square.q,1,one());
            *back=unary(EXP,u);
            *offset=mul(slope,unary(LOG,t));
        } else {
            monomial(&map->square.q,2,integer(sign));
            map->square.q.c[0]=one();
            E scale=integer(c==HALF_ANGLE?2:1);
            qp_set(&map->square.p,scale);
            *back=unary(sign>0?TAN:TANH,divide(u,scale));
            *offset=mul(mul(slope,scale),unary(ATAN,t));
        }
        int j=0;
        for(;j<n;j++) {
            if(isint(args[j].outer,0)) { out[j]=zero(); continue; }
            if(!convert(map,args[j].body,v)) break;
            if(qp_zero(&v->r.p)) { out[j]=zero(); continue; }
            if(v->odd!=(parity && j<nd)) break;
            if(j<nd && !parity && !fraction(&v->r,MUL,&v->r,&map->square)) break;
            E a=args[j].outer;
            if(j<nd && c==COSINE && sign>0) a=neg(a);
            if(!qp_scale(&v->r.p,a) || !qf_reduce(&v->r)) break;
            out[j]=qf_expr(&v->r,t);
        }
        if(j==n) return true;
    }
    return false;
}
