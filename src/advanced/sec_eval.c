/* Exact pattern checks for reciprocal wave sums. Recognize the whole
   finite sum including signs, powers, bounds and the inner binder. This
   is independent of the integration path and works on printed sums too.
   u is the phase. The represented expression is q*J_n - b*K_n, where
   dJ_n/du = W^n and dK_n/du = J_n, W = 1/f(u). */
#include "qfield.h"

typedef struct { E u,q,b; int kind,n; } Sec;
static E one(void) { return integer(1); }
static E two(void) { return integer(2); }

/* Peel the coefficient of t^(2*j+1) or of the integrated correction.
   Only multipliers independent of the summation index may be moved. */
static E factor(E *v,E j) {
    E y=one(),t=*v;
    while(op(t)==NEG || (op(t)==MUL && !depends(left(t),j))) {
        tick();
        if(op(t)==NEG) { y=neg(y); t=left(t); }
        else { y=mul(y,left(t)); t=right(t); }
    }
    *v=t;
    return y;
}

static bool even_row(E body,E j,E m,Sec *s) {
    E r=mul(two(),j),d=add(r,one());
    E c=left(body),a=right(body);
    int sign=1;
    if(op(body)==NEG) {
        sign=-1; body=left(body); c=left(body); a=right(body);
    }
    if(op(body)!=MUL) return false;
    if(op(a)==NEG) { sign=-sign; a=left(a); }
    if(op(a)!=DIV || right(a)!=d) return false;
    E y=left(a),z=0;
    int bsign=1;
    /* A printed Y + (S-log) can return as (Y+S)-log. */
    if(op(y)==SUB && op(left(y))==ADD && op(right(left(y)))==FINITE_SUM)
        y=node(ADD,left(left(y)),node(SUB,right(left(y)),right(y)));
    if(op(y)==ADD || op(y)==SUB) {
        z=right(y);
        if(op(y)==ADD) bsign=-1;
        y=left(y);
        E candidate=op(z)==MUL?right(z):z;
        if(op(candidate)==POW && right(candidate)==d) {
            E swap=y; y=z; z=swap;
            if(bsign>0) sign=-sign;
        }
    }
    E q=factor(&y,j);
    if(op(y)!=POW || right(y)!=d) return false;
    E t=left(y),v=t;
    bool inv=op(v)==DIV && isint(left(v),-1);
    bool minus=op(v)==NEG;
    if(inv) v=right(v);
    if(minus) v=left(v);
    bool h=op(v)==TANH;
    if((!h && op(v)!=TAN) || minus!=(h&&!inv)) return false;
    s->kind=h?(inv?SINH:COSH):(inv?SIN:COS);
    s->u=left(v);
    if(depends(s->u,j) || cas_sum_held(s->u) || cas_sum_held(q)) return false;
    E diff=sub(m,j);
    E expected=node(DIV,cas_sum_factorial(m),node(MUL,node(FACT,j,0),node(FACT,diff,0)));
    if(h) expected=mul(power(integer(-1),diff),expected);
    if(c!=expected) return false;
    E b=integer(0);
    if(z) {
        b=factor(&z,j);
        if(op(b)!=NUM) return false;
        if(!h) {
            if(op(z)!=MUL || left(z)!=power(integer(-1),j)) return false;
            z=right(z);
        }
        if(op(z)!=SUB || op(left(z))!=FINITE_SUM) return false;
        E f=node(s->kind,s->u,0);
        if(s->kind!=COSH) f=node(ABS,f,0);
        if(right(z)!=node(LOG,f,0)) return false;
        E row=left(z),args=right(row),k=left(args),bounds=right(args);
        if(k==j || depends(s->u,k) || !isint(left(bounds),1) || right(bounds)!=j)
            return false;
        E p=mul(two(),k),w=power(t,p);
        if(!h) w=mul(power(integer(-1),k),w);
        if(left(row)!=divide(w,p)) return false;
        if(bsign<0) b=neg(b);
    }
    if(s->kind==COSH && (s->n/2)%2) sign=-sign;
    s->q=sign<0?neg(q):q;
    s->b=sign<0?neg(b):b;
    return true;
}

/* B_j = (2j)!/[(4s)^j (j!)^2]. When a short printed sum
   is parsed again, (4s)^m can already be an exact power of two. */
static bool odd_scale(E b,E j,int sign) {
    E den=right(b),base=integer(4*sign);
    if(op(b)!=DIV || op(den)!=MUL || left(b)!=node(FACT,mul(two(),j),0) ||
       right(den)!=node(POW,node(FACT,j,0),two())) return false;
    E a=left(den);
    return a==node(POW,base,j) || a==power(base,j);
}

static bool odd_row(E body,E j,E m,Sec *s) {
    E sum=right(body),a=left(sum),b=right(sum);
    if(op(body)!=MUL || (op(sum)!=ADD && op(sum)!=SUB) ||
       op(a)!=DIV || right(a)!=m || op(b)!=DIV) return false;
    E numerator=left(b),denominator=right(b);
    if(op(sum)==SUB) {
        if(op(numerator)!=NEG) return false;
        numerator=left(numerator);
    }
    E t=left(numerator),p=right(numerator),w=left(p),r=mul(two(),j);
    if(op(numerator)!=MUL || op(p)!=POW || right(p)!=sub(r,one()) ||
       op(w)!=DIV || !isint(left(w),1)) return false;
    E f=right(w),u=left(f);
    int kind=op(f);
    if((kind!=SIN && kind!=COS && kind!=SINH && kind!=COSH) ||
       depends(u,j) || cas_sum_held(u)) return false;
    bool inv=kind==SIN || kind==SINH;
    int tanop=kind>=SINH?TANH:TAN;
    E tan=node(tanop,u,0);
    if(t!=(inv?node(DIV,integer(-1),tan):tan)) return false;
    E init=left(a);
    if(inv) {
        if(op(init)!=LOG || op(left(init))!=ABS ||
           op(left(left(init)))!=tanop) return false;
        E h=left(left(left(init)));
        if(h!=node(DIV,u,two()) && h!=divide(u,two())) return false;
    } else if(kind==COSH) {
        if(init!=node(ATAN,node(SINH,u,0),0)) return false;
    } else {
        E sn=node(SIN,u,0),z=node(DIV,node(ADD,one(),sn),f);
        if(init!=node(LOG,node(ABS,z,0),0)) return false;
    }
    int sign=kind==SINH?-1:1;
    if(op(denominator)!=MUL || !odd_scale(left(body),m,sign)) return false;
    if(left(denominator)!=r) {
        if(!isint(left(denominator),2)) return false;
        denominator=right(denominator);
        if(op(denominator)!=MUL || left(denominator)!=j) return false;
    }
    if(!odd_scale(right(denominator),j,sign)) return false;
    s->u=u; s->kind=kind; s->q=one(); s->b=integer(0);
    return true;
}

static bool read_sec(E f,Sec *s) {
    E args=right(f),j=left(args),a=left(right(args)),m=right(right(args));
    if(cas_exact_den(m)!=1 || num(m)<15 || num(m)>INT32_MAX/2-1) return false;
    if(isint(a,0)) {
        s->n=2*(num(m)+1);
        return even_row(left(f),j,m,s);
    }
    if(!isint(a,1)) return false;
    s->n=2*num(m)+1;
    return odd_row(left(f),j,m,s);
}

/* A short printed recurrence may otherwise be expanded or have
   its coefficient factored out before diff() sees the whole sum. */
bool cas_sec_keep(E body,E j,E a,E b) {
    int saved=mark();
    Sec s;
    E f=node(FINITE_SUM,body,node(PAIR,j,node(PAIR,a,b)));
    bool recognized=read_sec(f,&s);
    rewind_pool(saved);
    return recognized;
}

E cas_sec_derivative(E f,E x) {
    Sec s;
    if(!read_sec(f,&s)) return 0;
    E du=diff(s.u,x);
    /* D(q J_n - b K_n) = q W^n Du only if Dq = b Du. */
    E check=sub(diff(s.q,x),mul(s.b,du));
    if(!isint(check,0)) {
        int mem=scratch_mark();
        QFrac *r=scratch_try(sizeof *r);
        bool zero=r && qf_read(check,x,r) && qp_zero(&r->p);
        scratch_release(mem);
        if(!zero) return 0;
    }
    E w=power(node(s.kind,s.u,0),integer(s.n)),a=mul(s.q,du);
    return cas_exact_num(a)<0?neg(divide(neg(a),w)):divide(a,w);
}

/* Keep the trigonometric argument intact until the whole row is read.
   A numeric replacement cannot capture a free variable. */
static E hold(E f,E x,E v) {
    tick();
    if(f==x) return v;
    if(op(f)<ADD) return f;
    if(op(f)==FINITE_SUM && left(right(f))==x) return f;
    return node(op(f),hold(left(f),x,v),hold(right(f),x,v));
}
E cas_sec_subst(E f,E x,E v) {
    int saved=mark();
    Sec s;
    bool ok=read_sec(f,&s);
    rewind_pool(saved);
    return ok?hold(f,x,v):0;
}

bool cas_sec_value(E f,E x,double value,double *out) {
    Sec s;
    if(!read_sec(f,&s)) return false;
    double u=numeric(s.u,x,value),q=numeric(s.q,x,value),b=scalar(s.b);
    bool hyper=s.kind>=SINH,inv=s.kind==SIN || s.kind==SINH;
    int e=s.kind==COSH?-1:1,v=hyper?1:-1;
    double w=1/apply_real(s.kind,u,0),t=hyper?tanh(u):tan(u);
    if(inv) t=-1/t;
    else if(hyper) t=-t;
    int n=s.n;
    double J,K=0,wp;
    if(n%2) {
        if(s.kind==SINH && fabs(w)<1.5) {
            /* csch^(2m+1) tends to zero at either infinite endpoint.
               Integrate z^(n-1)/sqrt(1+z^2) from zero to |w|, expanding
               around the upper endpoint to keep every term positive. */
            double a=w*w/(1+w*w),term=1,total=1;
            for(int k=1;k<=128;k++) {
                tick();
                term*=a*(2*k-1)/(n+2*k);
                total+=term;
                if(term<1e-16) break;
            }
            *out=-pow(fabs(w),n)*total/(n*sqrt(1+w*w));
            return true;
        }
        if(s.kind==COSH) J=atan(sinh(u));
        else if(s.kind==SINH) J=log(fabs(tanh(u/2)));
        else J=asinh(w<0?-t:t);
        wp=w;
    } else {
        J=e*t;
        if(b) K=e*log(fabs(w));
        wp=1;
    }
    /* t=(log|W|)' and t'=e W^2=t^2-v. Differentiate t W^(i-2)
       to get J_i by reduction without binomial coefficients. In the
       even case K_i integrates the same recurrence, subtracting
       (-e*v)^((i-2)/2) so its polynomial part vanishes at t=0, as
       required by the original finite sum's integration constant. */
    double zero=1;
    for(int i=n%2?3:4;i<=n;i+=2) {
        tick();
        if(!(n%2) || i>3) wp*=w*w;
        zero*=-e*v;
        J=e*(t*wp-v*(i-2)*J)/(i-1);
        if(b) K=e*((wp-zero)/(i-2)-v*(i-2)*K)/(i-1);
    }
    *out=q*J-b*K;
    return true;
}
