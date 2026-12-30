/* Expand a constant-coefficient cubic real logarithmic trace for
   presentation. Keep the original RootSum for algebra and replay. */
#include "qfield.h"
#ifdef CAS_GIII
#define Z integer(0)
static E sq(E u) { return cas_pow_int(u,2); }

static bool bounded(E f,int *budget,int depth)
{
    if(!f) return true;
    if(--*budget<0 || !depth) return false;
    int k=op(f);
    if(k==IMAG || k==REAL || k==INF || k==ROOTSUM || k==ALG_ROOT || k==LIST)
        return false;
    return k<ADD || (bounded(left(f),budget,depth-1) &&
                     bounded(right(f),budget,depth-1));
}

/* Q=z^3+a*z^2+b*z+c is monic. Test the real root expressions
   before using them in a logarithm. A numerical root from the
   general polynomial solver is not an exact elementary expansion. */
static bool reliable(const QPoly *q,E r,E t)
{
    int budget=72;
    if(!bounded(r,&budget,18)) return false;
    double z=numeric(r,0,0),a=scalar(q->c[2]),b=scalar(q->c[1]),c=scalar(q->c[0]);
    if(!isfinite(z)) return false;
    double d=(3*z+2*a)*z+b;
    if(fabs(d)<1e-7*(1+3*z*z+2*fabs(a*z)+fabs(b))) return false;
    double residual=((z+a)*z+b)*z+c;
    if(fabs(residual)>2e-13*fabs(d)*(1+fabs(z))) return false;
    if(!contains_kind(t,VAR)) {
        double u=numeric(t,0,0);
        if(!isfinite(u) || fabs(u-z)<1e-7*(1+fabs(z))) return false;
    }
    return true;
}

/* For Q=(z-r)((z-s)^2+v^2), decompose P=k*((z-s)^2+v^2)
   +(z-r)*(u*(z-s)+B). The phase is fixed at +infinity. Dropping
   -pi/2 would change the constant compared to the conjugate logs. */
static E pair_log(const QPoly *p,const QPoly *q,E t,E r,E derivative,E k,E first,E cut)
{
    E a=q->c[2],b=q->c[1],l=qp_at(p,1),m=qp_at(p,2);
    E v2=mul(rat(1,4),add(derivative,sub(cas_scale(3,b),sq(a))));
    if(!(numeric(v2,0,0)>1e-12)) return 0;
    E s=mul(rat(-1,2),add(a,r)),v=unary(SQRT,v2),z=sub(t,s);
    E gap=mul(rat(1,2),add(a,cas_scale(3,r)));
    E log=unary(LOG,add(sq(z),v2));
    E phase=sub(unary(ATAN,divide(z,v)),mul(rat(1,2),cas_pi()));
    if(cut) {
        /* For Q2(x)=-Q(-x), P2(x)=P(-x) the real root and center
           reflect, the log coefficients stay fixed and the phase
           coefficient changes sign. Combine F(t)+F2(c)-F(c).
           H=(c+r)/(c-r) is the real-log ratio; the quadratic ratio
           is -Q(-c)/Q(c)/H. Add the two endpoint angles by using
           their cotangent, retaining the half-turn for c<0. */
        E lq=qp_expr(q,cut),rq=qp_expr(q,neg(cut));
        if(!cas_exact_num(lq) || !cas_exact_num(rq)) return 0;
        E h=cas_log_abs(divide(add(cut,r),sub(cut,r)));
        E ratio=divide(neg(rq),lq);
        if(!cas_exact_num(ratio)) return 0;
        E offset=mul(rat(1,2),cas_pi());
        if(!isint(cut,0)) {
            E d=sub(add(sq(s),v2),sq(cut));
            offset=unary(ATAN,divide(d,mul(cas_scale(2,cut),v)));
            if(num(cut)<0) offset=add(offset,cas_pi());
        }
        phase=add(unary(ATAN,divide(z,v)),offset);
        first=add(first,h);
        log=add(log,sub(cas_log_abs(ratio),h));
    }
    /* Keep k factored for a constant numerator; its Cardano
       expression need only appear once in the displayed result. */
    if(isint(l,0) && isint(m,0))
        return mul(k,cas_sub_mul(sub(first,mul(rat(1,2),log)),divide(gap,v),phase));
    /* For P=l*t, k=l*r/Q'(r), so B/k=3*(r+a)/2+b/r.
       Avoid repeating both k and the cubic root in B. */
    if(isint(m,0) && isint(p->c[0],0) && !isint(r,0) &&
       fabs(numeric(r,0,0))>1e-8) {
        E z=mul(rat(3,2),add(r,a));
        E scale=num(b)<0?sub(z,divide(neg(b),r)):add(z,divide(b,r));
        return mul(k,cas_add_mul(sub(first,mul(rat(1,2),log)),divide(scale,v),phase));
    }
    E u=sub(m,k);
    E B=cas_sub_mul(cas_add_mul(l,m,mul(rat(1,2),sub(r,a))),k,gap);
    E y=cas_add_mul(mul(k,first),mul(rat(1,2),u),log);
    return cas_add_mul(y,divide(B,v),phase);
}

static E expand(E p,E q,E t,E cut)
{
    QFrac f;
    f.p.d=length(p)-1; f.q.d=3;
    if(f.p.d<0 || f.p.d>=3) return 0;
    for(int i=0;i<=3;i++,q=right(q)) {
        E a=left(q);
        if(op(a)!=NUM) return 0;
        f.q.c[i]=a;
    }
    if(isint(f.q.c[3],0) || (isint(f.q.c[1],0) && isint(f.q.c[2],0))) return 0;
    for(int i=0;i<=f.p.d;i++,p=right(p)) {
        E a=left(p);
        if(op(a)!=NUM) return 0;
        f.p.c[i]=a;
    }
    while(f.p.d && isint(f.p.c[f.p.d],0)) f.p.d--;
    if(qp_zero(&f.p) || !qf_reduce(&f) || f.q.d!=3 || !cas_squarefree(f.q.c,3)) return 0;
    QPoly deriv;
    int n;
    if(!qp_deriv(&deriv,&f.q) || !qp_variation(&f.q,&deriv,&n) || (n!=1 && n!=3))
        return 0;
    if(cut && n!=1) return 0;
    E roots[3];
    /* Reflect one-real-root depressed cubics to get a short positive
       Cardano form. Keep the original polynomial for all residues. */
    bool reflect=cut && n==1 && isint(f.q.c[2],0) && num(f.q.c[0])>0;
    if(reflect) f.q.c[0]=neg(f.q.c[0]);
    if(poly_roots(f.q.c,3,roots)!=3) return 0;
    if(reflect) { f.q.c[0]=neg(f.q.c[0]); roots[0]=neg(roots[0]); }
    E y=Z;
    for(int i=0;i<n;i++) {
        E r=roots[i];
        if(!reliable(&f.q,r,t) || (cut && (!reliable(&f.q,r,cut) ||
            !reliable(&f.q,r,neg(cut))))) return 0;
        if(i && !(numeric(roots[i-1],0,0)<numeric(r,0,0))) return 0;
        E d=qp_expr(&deriv,r),arg=sub(t,r);
        if(isint(d,0) || isint(arg,0)) return 0;
        E k=divide(qp_expr(&f.p,r),d);
        E first=cas_log_abs(arg);
        if(n==1) {
            y=pair_log(&f.p,&f.q,t,r,d,k,first,cut);
            if(!y) return 0;
        } else y=cas_add_mul(y,k,first);
    }
    int budget=850;
    return bounded(y,&budget,34)?y:0;
}

E cas_cubic_cut627(E p,E q,E t,E cut)
{
    if(op(q)!=LIST || length(q)!=4 || op(p)!=LIST ||
       scratch_available()<5000) return 0;
    int budget=32;
    if(!bounded(t,&budget,14)) return 0;
    CasCheckpoint frame=cas_checkpoint();
    E y=expand(p,q,t,cut);
    scratch_release(frame.mem);
    if(y) return retain_expr(frame.pool,y);
    rewind_pool(frame.pool);
    return 0;
}
E cas_cubic_log620(E p,E q,E t) { return cas_cubic_cut627(p,q,t,0); }
#endif
