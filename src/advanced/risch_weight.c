/* A finite Laurent polynomial in W=exp(i*phase), over a common
   circular or hyperbolic function field. Convert all coefficients and
   the phase together. On a chart t the kth pair must satisfy
       (A+i B)' + i*k*phase'*(A+i B) = P+i Q.
   Here P and Q already include dx/dt. Only wave_pair is allowed to
   certify inconsistency; it checks that the exponential is transcendental.
   Powers of a transcendental W are separate coefficients in Liouville's
   equation, but contributions to the SAME power must be added first. */
#include "qfield.h"
#include "wave.h"

extern E risch_trig_extra(E,E);
extern E risch_rational_extra(E,E);
extern E risch_primitive_term(E,E);
extern E risch_coefficient_square(E);

enum { ORDER=30, PHASE_TERMS=12, CAPACITY=2*ORDER+2+PHASE_TERMS };
typedef struct {
    E x,phase,drift,envelope;
    E in[CAPACITY],out[CAPACITY];
    E factor[PHASE_TERMS];
    int op[PHASE_TERMS];
    int degree,nd,count;
} Spectrum;
typedef struct { int s,c; E envelope; } Counts;

static E zero(void) { return integer(0); }
static E one(void) { return integer(1); }

/* The inner phase must itself use a circular or hyperbolic generator.
   Simple sin(u), cos(u) factors are weights, not extra upper modes. */
static bool nested(E f) {
    tick();
    int k=op(f);
    if((k>=SIN && k<=TAN) || (k>=SINH && k<=TANH)) return true;
    if(k==ABS || k==LOG || k==ATAN) return nested(left(f));
    if(k<ADD || k>NEG) return false;
    return nested(left(f)) || (right(f) && nested(right(f)));
}
static E strip(E f,Spectrum *s,Counts *m) {
    tick();
    int k=op(f);
    if(k==NEG) {
        E a=strip(left(f),s,m);
        return a?neg(a):0;
    }
    if(k==MUL || k==DIV) {
        E a=strip(left(f),s,m);
        E b=k==DIV?right(f):strip(right(f),s,m);
        if(!a || !b) return 0;
        return a==left(f) && b==right(f)?f:binary(k,a,b);
    }
    if(s->x && k==EXP && nested(left(f))) {
        if(m->envelope) return 0;
        m->envelope=left(f);
        return one();
    }
    E a=k==POW?left(f):f;
    if((op(a)!=SIN && op(a)!=COS) ||
       (s->x && !nested(left(a)) && !risch_primitive_term(left(a),s->x))) return f;
    if(s->phase && s->phase!=left(a)) return 0;
    s->phase=left(a);
    E p=k==POW?right(f):one();
    if(cas_exact_den(p)!=1 || num(p)<1 || num(p)>ORDER-m->s-m->c) return 0;
    if(op(a)==SIN) m->s+=num(p);
    else m->c+=num(p);
    return one();
}
static bool gather(E f,Spectrum *s,bool minus) {
    tick();
    int k=op(f);
    if(k==NEG) return gather(left(f),s,!minus);
    if(k==ADD || k==SUB)
        return gather(left(f),s,minus) && gather(right(f),s,minus!=(k==SUB));
    Counts m={0};
    E a=strip(f,s,&m);
    if(!a) return false;
    E envelope=m.envelope?m.envelope:zero();
    if(s->envelope && s->envelope!=envelope) return false;
    s->envelope=envelope;
    if(minus) a=neg(a);
    int n=m.s+m.c;
    if(n>s->degree) s->degree=n;
    int bin[ORDER/2+1];
    risch_mode_weights(bin,m.s,n);
    for(int j=0;2*j<=n;j++) if(bin[j]) {
        int h=n-2*j;
        int index=2*h-(m.s&1);
        E v=mul(rat(bin[j],1<<(n-(h!=0))),a);
        s->in[index]=s->in[index]?add(s->in[index],v):v;
    }
    return true;
}
/* A zero chart variable selects the algebraic coefficient reader.
   Here exp(U) has already been factored out. The curve solver must
   validate every remaining coefficient, including the constant mode. */
const E *risch_curve_spectrum(E f,E *angle,int *degree) {
    Spectrum *s=scratch_try(sizeof *s);
    if(!s || !gather(f,s,false) || !s->phase) return NULL;
    for(int j=0;j<=2*s->degree;j++) if(!s->in[j]) s->in[j]=zero();
    *angle=s->phase;
    *degree=s->degree;
    return s->in;
}
/* c*u is either part of the rational drift, a rational function of
   the chart, or a real log/atan of such a function. Keep coefficients
   outside the arguments, including signs of logarithmic rates. */
static bool angle(E u,E c,Spectrum *s) {
    tick();
    if(op(c)!=NUM) return false;
    CasView view_u=cas_view(u);
    int k=view_u.kind;
    E a=view_u.x,b=view_u.y;
    if(k==NEG) return angle(a,neg(c),s);
    if(k==ADD || k==SUB)
        return angle(a,c,s) && angle(b,k==SUB?neg(c):c,s);
    if(k==MUL && op(a)==NUM) return angle(b,mul(c,a),s);
    if((k==MUL || k==DIV) && op(b)==NUM) return angle(a,binary(k,c,b),s);
    if(!nested(u)) {
        s->drift=cas_add_mul(s->drift,c,u);
        return true;
    }
    if(s->count>=PHASE_TERMS) return false;
    if(k!=LOG && k!=ATAN) { k=0; a=u; }
    if(k==LOG && op(a)==ABS) a=left(a);
    int j=s->count++;
    s->op[j]=k;
    s->in[s->nd+j]=a;
    s->factor[j]=c;
    return true;
}
/* On u^n du, differentiation of the coefficient of exp(i b log|u|)
   acts by the single eigenvalue n+1+i b. This sparse case needs no
   degree-sized arrays, including for negative n and n=-1. */
static E remove_power(E f,E u,int64_t *n,int sign) {
    tick();
    if(f==u) { *n+=sign; return one(); }
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==POW && a==u && cas_exact_den(b)==1) {
        *n+=(int64_t)sign*num(b);
        return one();
    }
    if(k==NEG) return neg(remove_power(a,u,n,sign));
    if(k!=MUL && k!=DIV) return f;
    E l=remove_power(a,u,n,sign);
    E r=remove_power(b,u,n,k==DIV?-sign:sign);
    return binary(k,l,r);
}
static E monomial(E phase,E amp,E x,int kind) {
    E b=one(),p=phase;
    while(op(p)>=ADD && op(p)<=NEG) {
        E l=left(p),r=right(p);
        if(op(p)==NEG) { b=neg(b); p=l; }
        else if(op(p)==MUL && !depends(l,x)) { b=mul(b,l); p=r; }
        else if((op(p)==MUL || op(p)==DIV) && !depends(r,x)) { b=binary(op(p),b,r); p=l; }
        else if((op(p)==ADD || op(p)==SUB) && !depends(r,x)) p=l;
        else if((op(p)==ADD || op(p)==SUB) && !depends(l,x)) {
            if(op(p)==SUB) b=neg(b);
            p=r;
        }
        else return 0;
    }
    if(op(p)!=LOG) return 0;
    E q=risch_coefficient_square(b);
    if(!q) return 0;
    E u=left(p);
    if(op(u)==ABS) u=left(u);
    int64_t n=1;
    E a=remove_power(amp,u,&n,1),d=diff(u,x);
    if(n< -2147483647 || n>2147483647 || isint(d,0)) return 0;
    E c=divide(a,d);
    QFrac value;
    if(op(c)!=NUM) {
        if(!qf_read(c,x,&value) || value.p.d || value.q.d) return 0;
        c=value.p.c[0];
    }
    E m=integer((int)n);
    if(!kind) return n?divide(mul(c,power(u,m)),m):mul(c,cas_log_abs(u));
    E denom=add(mul(m,m),q);
    if(op(denom)!=NUM && op(denom)!=WIDE) return 0;
    E y=mul(m,unary(kind,phase));
    E h=mul(b,unary(kind==SIN?COS:SIN,phase));
    return mul(divide(mul(c,power(u,m)),denom),kind==SIN?sub(y,h):add(y,h));
}
static E sparse(Spectrum *s,E x) {
    E y=zero();
    for(int j=0;j<s->nd;j++) if(!isint(s->in[j],0)) {
        E v=monomial(j?mul(integer((j+1)/2),s->phase):s->phase,
                     s->in[j],x,j?(j&1?SIN:COS):0);
        if(!v) return 0;
        y=add(y,v);
    }
    return y;
}
static E transform(Spectrum *s,E f,E x,bool *proved,bool simple) {
    E t=var('~'),back,p;
    s->x=x;
    if(t==x || !gather(f,s,false) || !s->phase) return 0;
    /* Prefer short answers in the original generator over expanding
       sin(x) and cos(x) into polynomials in tan(x/2). Leave arbitrary
       compound phases to the normal simplifications first. */
    if(simple) {
        E l=risch_primitive_term(s->phase,x);
        if(op(l)!=LOG || l!=s->phase) return 0;
        E a=left(l);
        if(op(a)==ABS) a=left(a);
        int k=op(a);
        if(!((k>=SIN && k<=TAN) || (k>=SINH && k<=TANH))) return 0;
    }
    s->nd=2*s->degree+1;
    s->drift=zero();
    for(int j=0;j<s->nd;j++) if(!s->in[j]) s->in[j]=zero();
    bool envelope=!isint(s->envelope,0);
    if(!envelope) {
        int saved=mark();
        E exact=sparse(s,x);
        if(exact) return exact;
        rewind_pool(saved);
    }
    E phase=s->phase,scale=wave_scale(&phase,x),v=zero();
    if(!nested(phase)) {
        if(envelope) return 0;
        t=back=x;
        p=phase;
        QFrac q;
        for(int i=0;i<s->nd;i++) {
            if(!qf_read(s->in[i],x,&q)) return 0;
            s->out[i]=s->in[i];
        }
    } else {
        if(!angle(phase,one(),s) || !s->count) return 0;
        int end=s->nd+s->count;
        if(envelope) s->in[end]=s->envelope;
        if(!risch_wave_project(x,t,s->drift,s->in,end+envelope,s->nd,s->out,&back,&p)) return 0;
        if(envelope) v=s->out[end];
    }
    for(int j=0;j<s->count;j++) {
        E v=s->out[s->nd+j];
        if(s->op[j]==LOG && isint(v,0)) return 0;
        /* Only the derivative of this local logarithm is used.
           The returned waves always retain the original phase. */
        if(s->op[j]) v=node(s->op[j],v,0);
        p=cas_add_mul(p,s->factor[j],v);
    }
    E result=zero();
    bool incomplete=false;
    for(int k=1;k<=s->degree;k++) {
        E a,b,l=s->out[2*k-1],r=s->out[2*k];
        if(isint(l,0) && isint(r,0)) continue;
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        E j=integer(k),y=0;
        if(wave_mode(v,mul(mul(j,scale),p),l,r,t,&a,&b,proved)) {
            E q=mul(j,s->phase);
            y=add(mul(subst(a,t,back),unary(SIN,q)),
                  mul(subst(b,t,back),unary(COS,q)));
        }
        scratch_release(mem);
        if(*proved) return 0;
        y=retain_expr(saved,y);
        if(!y) incomplete=true;
        else result=add(result,y);
    }
    if(incomplete) return 0;
    if(envelope) {
        if(!isint(s->out[0],0)) {
            E dc=hyperexp_int(mul(s->out[0],unary(EXP,v)),t,proved);
            if(!dc) return 0;
            result=add(result,divide(subst(dc,t,back),unary(EXP,s->envelope)));
        }
        return mul(result,unary(EXP,s->envelope));
    }
    if(!isint(s->out[0],0)) {
        E dc=risch_trig_extra(s->in[0],x);
        if(!dc) {
            dc=risch_base(s->out[0],t);
            if(!dc) dc=risch_rational_extra(s->out[0],t);
            if(!dc) return 0;
            dc=subst(dc,t,back);
        }
        result=add(result,dc);
    }
    return result;
}
E risch_weighted(E f,E x,bool *proved,bool simple) {
    if(!nested(f)) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Spectrum *s=scratch_try(sizeof *s);
    E y=s?transform(s,f,x,proved,simple):0;
    scratch_release(mem);
    return retain_expr(saved,y);
}
