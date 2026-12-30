/* Real trigonometric integrals with variable exponents, frequency
   or integration limits. Use exact endpoints for all period checks. */
#include "integrate.h"

static E z(void) { return integer(0); }
static E o(void) { return integer(1); }
static E half(E u) { return mul(rat(1,2),u); }
static E inf(void) { return node(INF,0,0); }
static bool zero(E v) { return isint(v,0) || (op(v)==REAL && !scalar(v)); }
static bool ray(E t) { return op(t)==INF || (op(t)==NEG && op(left(t))==INF); }
static E slope(E u,E x) {
    if(polynomial_order(u,x)!=1 || !zero(subst(u,x,z()))) return 0;
    return diff(u,x);
}

/* A product of two real sinc kernels, including either zero rate.
   Integrate by parts before evaluating at zero, since the two
   1/x terms cannot be evaluated separately there. */
static E sinc_end(E t,E r,E s) {
    if(ray(t)) {
        E v=binary(MIN_FN,unary(ABS,r),unary(ABS,s));
        E y=mul(mul(rat(op(t)==INF?1:-1,2),cas_pi()),v);
        return piece(node(LT,mul(r,s),z()),neg(y),y);
    }
    if(zero(t)) return z();
    E sum=add(r,s),gap=sub(r,s),u=mul(t,sum),v=mul(t,gap);
    E edge=divide(cas_scale(-2,mul(unary(SIN,mul(t,r)),unary(SIN,mul(t,s)))),t);
    E y=half(add(edge,sub(mul(sum,unary(SINT,u)),mul(gap,unary(SINT,v)))));
    return contains_kind(t,VAR)?piece(node(EQ,t,z()),z(),y):y;
}
static E sinc_product(E f,E x,E lo,E hi) {
    if(op(f)!=DIV || op(left(f))!=MUL || right(f)!=cas_pow_int(x,2)) return 0;
    E a=left(left(f)),b=right(left(f));
    if(op(a)!=SIN || op(b)!=SIN) return 0;
    E r=slope(left(a),x),s=slope(left(b),x);
    if(!r || !s) return 0;
    return sub(sinc_end(hi,r,s),sinc_end(lo,r,s));
}

typedef struct { E x,u,s,c; bool unsigned_s,unsigned_c; } Power;
static bool read_trig(Power *p,E f,bool inverse) {
    tick();
    int k=op(f);
    if(k==MUL || k==DIV)
        return read_trig(p,left(f),inverse) && read_trig(p,right(f),inverse^(k==DIV));
    if(isint(f,1)) return true;
    E a=o();
    if(k==POW) {
        a=right(f);
        if(depends(a,p->x)) return false;
        f=left(f);
        k=op(f);
    }
    if(k!=SIN && k!=COS) return false;
    E u=left(f);
    if(p->u && p->u!=u) return false;
    p->u=u;
    /* Negative bases must be legal in every original factor. The
       sum of two half powers could otherwise mask a domain hole. */
    if(cas_exact_den(a)%2==0) {
        if(k==SIN) p->unsigned_s=true;
        else p->unsigned_c=true;
    }
    E *q=k==SIN?&p->s:&p->c;
    *q=binary(inverse?SUB:ADD,*q,a);
    return true;
}
static E positive(E a,E value) {
    return piece(node(GT,a,integer(-1)),value,inf());
}
/* Stirling remainder for log Gamma. The two large x*log(x) terms
   of log Beta are combined as ratios before multiplying by x. */
static double correction(double t) {
    double u=1/t,v=u*u;
    if(t<12) return log(tgamma(t))-(t-.5)*log(t)+t-.9189385332046727418;
    return u*(1./12+v*(-1./360+v*(1./1260+v*(-1./1680+v/1188))));
}
static E large_beta(double a,double b,double fraction) {
    double c=a+b;
    if(!isfinite(c) || !(a>0 && b>0)) return 0;
    double v=.9189385332046727418+.5*log(1/a+1/b)
        -a*log1p(b/a)-b*log1p(a/b)+correction(a)+correction(b)-correction(c);
    double t=exp(v+log(fraction));
    return isfinite(t) && t>0?real(t):fail("Not finite");
}
/* On the first quadrant use t=sin^2(u). Both bases are positive
   there. Extend across a change of sign only for even integer powers. */
static E powers(E f,E x,E lo,E hi) {
    if(!zero(lo)) return 0;
    E turn=cas_pi_turns(hi);
    if(op(turn)!=NUM) return 0;
    Power p={.x=x,.s=z(),.c=z()};
    if(!read_trig(&p,f,false) || !p.u) return 0;
    E m=slope(p.u,x);
    if(op(m)!=NUM || num(m)<=0) return 0;
    E n=cas_scale(2,mul(m,turn));
    if(cas_exact_den(n)!=1 || num(n)<=0) return 0;
    if(num(n)>1 && (p.unsigned_c || cas_exact_den(p.c)!=1 || num(p.c)%2)) return 0;
    if(num(n)>2 && (p.unsigned_s || cas_exact_den(p.s)!=1 || num(p.s)%2)) return 0;
    double s=numeric(p.s,0,0),c=numeric(p.c,0,0);
    if(isfinite(s) && isfinite(c)) {
        if(s+c<330 || s<=-1 || c<=-1) return 0;
        return large_beta((s+1)*.5,(c+1)*.5,scalar(turn));
    }
    if(s<=-1 || c<=-1) return inf();
    E a=half(add(p.s,o())),b=half(add(p.c,o()));
    E v=isint(a,1)?divide(o(),b):isint(b,1)?divide(o(),a):
        divide(mul(unary(GAMMA_FN,a),unary(GAMMA_FN,b)),unary(GAMMA_FN,add(a,b)));
    return positive(p.s,positive(p.c,mul(turn,v)));
}
E cas_waves620(E f,E x,E lo,E hi) {
    if((!contains_kind(f,SIN) && !contains_kind(f,COS)) ||
       contains_kind(f,IMAG) || contains_kind(f,PIECE) || contains_kind(f,INF)) return 0;
    CasCheckpoint frame=cas_checkpoint();
    extern E cas_logwave620(E,E,E,E);
    E y=cas_logwave620(f,x,lo,hi);
    if(!y) y=powers(f,x,lo,hi);
    if(!y && (cas_sum_parameters(f,x) || contains_kind(lo,VAR) || contains_kind(hi,VAR)))
        y=sinc_product(f,x,lo,hi);
    scratch_release(frame.mem);
    if(op(y)==NO_REAL) return cas_branch_error(NO_REAL);
    return retain_expr(frame.pool,y);
}

/* Replay just the numerically sensitive definite integrals. Most
   specializations retain the original exact expression. */
E cas_wave_numeric620(E f,E x,E lo,E hi) {
    if(lo==hi || isint(f,0)) return z();
    if(!contains_kind(f,SIN) && !contains_kind(f,COS)) return 0;
    CasCheckpoint frame=cas_checkpoint();
    double l=numeric(lo,0,0),r=numeric(hi,0,0);
    bool swap=l>r;
    if(swap) { E t=lo;lo=hi;hi=t; }
    E y=powers(f,x,lo,hi);
    if(!y && zero(lo) && op(hi)==INF && contains_kind(f,SIN)){
        extern E cas_even_wave718(E,E);
        y=cas_even_wave718(f,x);
    }
    if(!y) {
        if(ray(lo) || ray(hi)) {
            extern E cas_improper_osc618(E,E,E,E);
            y=cas_improper_osc618(f,x,lo,hi);
        } else if(isfinite(l) && isfinite(r)) {
            y=cas_fresnel620(f,x,lo,hi);
            if(!y && op(f)==MUL) {
                E t=left(f),w=right(f);
                if(op(t)!=SIN && op(t)!=COS) { t=right(f);w=left(f); }
                if((op(t)==SIN || op(t)==COS) && polynomial_order(w,x)>0 &&
                   polynomial_order(left(t),x)==2) {
                    double a=numeric(diff(diff(left(t),x),x),0,0);
                    if(fabs(a)*(r-l)*(r-l)<512)
                        y=quadrature(f,x,swap?r:l,swap?l:r);
                }
            }
        }
    }
    if(y && swap) y=neg(y);
    scratch_release(frame.mem);
    return retain_expr(frame.pool,y);
}
