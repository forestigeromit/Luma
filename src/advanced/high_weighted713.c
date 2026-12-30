/* Exact high derivatives of elementary products.
   U is exp(w*R). V is U times a logarithm, arctangent or power.
   After clearing polynomial denominators, A V' = w B V + C U for
   log and atan. For powers the last term is C V. Two coupled rows
   represent w=i or the hyperbolic unit without complex arithmetic. */
#include "qfield.h"
#include "jet_local713.h"

typedef struct {
    Local a,b,c;
    int kind,channels,groups,width,rows,n;
    E amplitude,angle,scale;
} Model;

static bool basic(int k) {
    return k==EXP || k==SIN || k==COS || k==SINH || k==COSH;
}

static bool normalize(Local *p,int m) {
    int r=m/p->m;
    if(p->m*r!=m) return false;
    for(int i=0;i<=p->d;i++) {
        int t=p->c[i]*r;
        if(t<=-BASE || t>=BASE) return false;
        p->c[i]=t;
    }
    p->m=m;
    return true;
}

/* For a rational R=P/Q, the rates of the two factors need only the
   cross product P'Q-PQ'. Never divide a local jet by an unknown value:
   check each original denominator and the real branch at the centre. */
typedef struct { E u,v,at; } Rate;
static bool rate(Rate *r,E arg,E x,E p,int kind,E alpha,bool require_value) {
    E a=arg,b=O;
    int d=polynomial_order(arg,x);
    if(d>DEG) return false;
    if(d<0) {
        QFrac q;
        if(!rational_parts(arg,x,q.p.c,&q.p.d,q.q.c,&q.q.d)) return false;
        a=qp_expr(&q.p,x);
        b=qp_expr(&q.q,x);
    }
    E m=subst(b,x,p);
    if(require_value && isint(m,0)) fail("Undefined at point");
    if(op(m)!=NUM || !num(m)) return false;
    E at=divide(subst(a,x,p),m);
    if(op(at)!=NUM) return false;
    r->u=mul(alpha,sub(mul(diff(a,x),b),mul(diff(b,x),a)));
    r->v=cas_pow_int(b,2);
    if(kind==ATAN) r->v=add(r->v,cas_pow_int(a,2));
    if(kind==POW || kind==LOG) {
        if(!num(at) || (num(at)<0 && (kind==LOG || !(den(alpha)%2)))) return false;
        r->v=mul(a,b);
    }
    r->at=at;
    return true;
}

static bool match(Model *s,E f,E x,E p,int n) {
    int k=op(f);
    E w=0,g=0;
    bool quotient=k==DIV,reciprocal=false;
    if(basic(k)) {
        if(polynomial_order(left(f),x)>=0) return false;
        w=f;
    } else if(k==POW || k==SQRT || k==LOG || k==ATAN) {
        if(polynomial_order(left(f),x)>=0) return false;
        g=f;
    } else if(k==MUL || quotient) {
        w=left(f);g=right(f);
        if((!quotient && (!basic(op(w)) || (op(w)==EXP && basic(op(g))))) ||
           (quotient && (op(w)==LOG || op(w)==ATAN))) {
            E t=w;w=g;g=t;
            reciprocal=quotient;
            quotient=false;
        }
        if(!basic(op(w)) && (op(g)==SQRT || op(g)==POW) &&
           (op(w)==LOG || op(w)==ATAN)) {
            E t=w;w=g;g=t;
        }
    } else return false;
    E phase=w?left(w):Z,q=g?left(g):O,alpha=O,power0=O;
    int h=op(g);
    bool log=h==LOG,atan=h==ATAN;
    bool algebraic=w && !basic(op(w));
    if(algebraic) {
        if(op(w)==SQRT) power0=rat(1,2);
        else if(op(w)==POW && op(right(w))==NUM) power0=right(w);
        else return false;
        if(reciprocal) power0=neg(power0);
    } else if(reciprocal) {
        if(op(w)!=EXP) return false;
        phase=neg(phase);
    }
    if(log || atan) {
        if(quotient) return false;
    } else {
        if(h==SQRT) { h=POW; alpha=rat(1,2); }
        else if(h==POW) alpha=right(g);
        else if(h!=EXP && g) { h=POW; q=g; }
        if(op(alpha)!=NUM) return false;
        if(quotient) alpha=neg(alpha);
        if(!algebraic && g && h==POW && cas_exact_den(alpha)==1 && num(alpha)>=0 &&
           polynomial_order(phase,x)>=0 && polynomial_order(q,x)>=0) return false;
    }
    /* sin(t)/t and sinh(t)/t are entire after filling the hole.
       Their wave coefficients separately grow like n!/t^n. Keep the
       moment form for numerical evaluation instead of subtracting them. */
    if(isint(alpha,-1) && h==POW && (op(w)==SIN || op(w)==SINH) &&
       polynomial_order(q,x)==1 && polynomial_order(phase,x)==1 &&
       isint(sub(mul(subst(phase,x,Z),diff(q,x)),mul(subst(q,x,Z),diff(phase,x))),0))
        return false;
    Rate u,v;
    if(!rate(&u,phase,x,p,algebraic?POW:EXP,power0,false) ||
       !rate(&v,q,x,p,h,alpha,false)) return false;
    s->angle=algebraic?Z:u.at;
    s->scale=algebraic?power(u.at,power0):O;
    s->amplitude=log || atan?unary(h,v.at):h==EXP?unary(EXP,mul(alpha,v.at)):power(v.at,alpha);
    if(contains_kind(s->amplitude,REAL) || contains_kind(s->scale,REAL)) return false;
    s->kind=w && !algebraic?op(w):EXP;
    s->channels=s->kind==EXP?1:2;
    s->groups=log || atan?2:1;
    s->rows=s->channels*s->groups;
    s->n=n;
    E a=u.v,b=u.u,c=v.u;
    if(u.v!=v.v) {
        a=mul(u.v,v.v);
        b=mul(b,v.v);
        c=mul(c,u.v);
    }
    if(!translate(&s->a,a,x,p) ||
       !translate(&s->b,b,x,p) ||
       !translate(&s->c,c,x,p)) return false;
    int m=s->a.m;
    if(!lcm(rat(1,s->b.m),&m) || !lcm(rat(1,s->c.m),&m) ||
       !normalize(&s->a,m) || !normalize(&s->b,m) || !normalize(&s->c,m) ||
       !s->a.c[0]) return false;
    s->width=s->a.d;
    if(s->width<=s->b.d) s->width=s->b.d+1;
    if(s->width<=s->c.d) s->width=s->c.d+1;
    ++s->width;
    return true;
}
static int elem(const Local *p,int i) {
    return i>p->d?0:p->c[i];
}
static bool accumulate(Big *p,const Big *u,int a,int b,Big *t) {
    if(!a || !b || !u->n) return true;
    *t=*u;
    return scale(t,a) && scale(t,b) && plus(p,t,false);
}

/* Normalize order i by A(0)^i, and U by its initial value.
   Start V with zero in the inhomogeneous system. The initial
   log or angle enters only once, when we restore the solution. */
static Big *iterate(const Model *s,Big *cache,Big *t) {
    int rows=s->rows,h=s->channels,w=s->width;
    for(int j=0;j<rows;j++) set(cache+j,j==0);
    for(int i=1;i<=s->n;i++) {
        tick();
        int last=i<w?i:w-1;
        Big *dst=cache+(i%w)*rows;
        for(int k=0;k<rows;k++) {
            Big *z=dst+k;
            set(z,0);
            for(int j=last;j>=1;j--) {
                if(z->n && (!scale(z,i-j) || !scale(z,s->a.c[0]))) return NULL;
                Big *v=cache+((i-j)%w)*rows;
                if(!accumulate(z,v+k,j-i,elem(&s->a,j),t)) return NULL;
                int sign=(h==2 && !(k&1) && (s->kind==SIN || s->kind==COS))?-1:1;
                if(!accumulate(z,v+(h==2?(k^1):k),sign,elem(&s->b,j-1),t)) return NULL;
                if((s->groups==1 || k>=h) &&
                   !accumulate(z,v+k%h,1,elem(&s->c,j-1),t)) return NULL;
            }
        }
    }
    return cache+(s->n%w)*rows;
}

static E result(const Model *s,bool series,int divisor) {
    Big *t=scratch_try((1+s->rows*s->width)*sizeof(Big));
    if(!t) return 0;
    Big *final=iterate(s,t+1,t);
    if(!final) return 0;
    E y=Z;
    for(int k=0;k<s->rows;k++) {
        if(!final[k].n) continue;
        Big *v=final+k;
        set(t,1);
        if(!over(v,t,s->a.c[0],s->n) || !over(v,t,divisor,1)) return 0;
        if(series) for(int i=2;i<=s->n;i++) if(!over(v,t,i,1)) return 0;
        E a=ratio(v,t);
        if(k<s->channels) a=mul(a,s->amplitude);
        int kind=s->kind;
        if(k%s->channels) {
            if(kind==COS) a=neg(a);
            kind=kind==COS?SIN:kind==SIN?COS:kind==COSH?SINH:COSH;
        }
        y=add(y,mul(a,unary(kind,s->angle)));
    }
    return y;
}

/* Differentiate special primitives once. For Si at a zero of R,
   use t D Si(R) = sin(R) t R'/R with t=x-p. Removing the simple pole
   from R'/R leaves an analytic weight. Extract at order n and divide
   by n for both series coefficients and ordinary derivatives. */
static E evaluate(Model *s,E f,E x,E p,int n,bool series) {
    int k=op(f);
    int divisor=1;
    E factor=O;
    if(k>=ERF_FN && k<=EINT) {
        E arg=left(f);
        bool erf=k==ERF_FN || k==ERFI_FN;
        Rate r;
        if(!rate(&r,arg,x,p,EXP,O,!series)) return 0;
        E weight=divide(r.u,r.v);
        if(erf) {
            arg=cas_pow_int(arg,2);
            if(k==ERF_FN) arg=neg(arg);
            factor=divide(integer(2),unary(SQRT,cas_pi()));
        } else if(k==SINT) {
            if(num(r.at)) return 0;
            QFrac q;
            if(!qf_read(divide(mul(sub(x,p),weight),arg),x,&q)) return 0;
            weight=qf_expr(&q,x);
        } else {
            if(!num(r.at)) return series?0:fail("Undefined at point");
            if(k==CINT && num(r.at)<0) return 0;
            weight=divide(weight,arg);
        }
        f=node(MUL,node(k==CINT?COS:k==SINT?SIN:EXP,arg,0),weight);
        if(series || k==SINT) divisor=n;
        if(k!=SINT) --n;
    }
    if(!match(s,f,x,p,n)) return 0;
    E y=result(s,series,divisor);
    return y?mul(factor,mul(s->scale,y)):0;
}

E cas_weighted713(E f,E x,int n,E p,bool series) {
    if(n<5 || n>192 || op(p)!=NUM) return 0;
    bool negative=op(f)==NEG;
    if(negative) f=left(f);
    CasCheckpoint cp=cas_checkpoint();
    Model *s=scratch_try(sizeof(Model));
    E y=s?evaluate(s,f,x,p,n,series):0;
    scratch_release(cp.mem);
    if(!y || contains_kind(y,REAL)) {
        rewind_pool(cp.pool);return 0;
    }
    return retain_expr(cp.pool,negative?neg(y):y);
}

/* Identify the full logarithmic correction sum. Its two bases are
   allowed to depend on the evaluation variable but not the bound j. */
bool cas_logrow713(E body,E j,E lo,E hi,E *a,E *b)
{
    if(!isint(lo,1) || cas_exact_den(hi)!=1 || num(hi)<7 || num(hi)>192 ||
       op(body)!=DIV || right(body)!=j || op(left(body))!=MUL) return false;
    E mul=left(body),v=right(mul),prod=left(mul),u=O;
    if(op(v)!=POW || right(v)!=j || depends(left(v),j)) return false;
    if(op(prod)==MUL) {
        E r=right(prod);
        if(op(r)!=POW || op(right(r))!=SUB || left(right(r))!=hi ||
           right(right(r))!=j || depends(left(r),j)) return false;
        u=left(r);prod=left(prod);
    }
    if(op(prod)!=FINITE_PRODUCT) return false;
    E s=right(prod),i=left(s),range=right(s),t=left(prod);
    if(i==j || !isint(left(range),1) || right(range)!=j ||
       op(t)!=NEG || op(left(t))!=SUB || right(left(t))!=i ||
       !isint(left(left(t)),num(hi)+1)) return false;
    if(a) { *a=u;*b=left(v); }
    return true;
}

E cas_logrow_at713(E f,E x,E p) {
    E s=right(f),bounds=right(s),a,b;
    if(!cas_logrow713(left(f),left(s),left(bounds),right(bounds),&a,&b)) return 0;
    CasCheckpoint cp=cas_checkpoint();
    int m=1,n=num(right(bounds));
    Big *z=scratch_try(3*sizeof(Big));
    if(!z) return 0;
    E y=0;
    a=subst(a,x,p);b=subst(b,x,p);
    if(lcm(a,&m) && lcm(b,&m)) {
        int u=scaled(a,m),v=scaled(b,m);
        set(z,0);set(z+1,1);
        int j=1;
        for(;j<=n;j++) {
            tick();
            if(!scale(z,u) || !scale(z+1,j-1-n) || !scale(z+1,v)) break;
            z[2]=z[1];
            if(rem(z+2,j,true) || !plus(z,z+2,false)) break;
        }
        set(z+1,1);
        if(j>n && over(z,z+1,m,n)) y=ratio(z,z+1);
    }
    scratch_release(cp.mem);
    if(y) return retain_expr(cp.pool,y);
    rewind_pool(cp.pool);return 0;
}
