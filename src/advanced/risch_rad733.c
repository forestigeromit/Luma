/* Normalize a real radical tower in the last rational parameter u.
     Y^m = (A/B)^m (P/Q)^e,    W^m=P/Q.
   An odd m permits Y=(A/B)W^e on either real ray. For even m we need
   a fixed sign of A/B on *all* reachable open arcs. Here u is itself
   an unsigned root. Test AB on u>0 and PQ>0 before taking |A/B| out.
   This resolves, in particular, two Mobius square roots sharing a zero.
   Reconstruct Y by multiplication, never dividing by A at its zeros. */
#include "radfield.h"

/* For m>2, allow two branch points with opposite orders mod m.
   Use the gcd filtration to classify multiplicity without factoring.
   The quotient of successive supports contains precisely those factors
   of multiplicity i. Move whole m-th powers into the multiplier. */
static bool extract(const QPoly *p,int m,QPoly *a,QPoly *top,QPoly *bot,int *power) {
    qp_set(a,integer(1));
    if(!p->d) return true;
    QPoly v=*p,prev,cur,g;
    if(!qp_scale(&v,divide(integer(1),v.c[v.d]))) return false;
    for(int i=0;;i++) {
        if(v.d) {
            if(!qp_deriv(&cur,&v) || !qp_gcd(&g,&v,&cur) || !qp_div(&cur,&v,&g))
                return false;
        } else qp_set(&cur,integer(1));
        if(i && prev.d!=cur.d) {
            int e=i%m;
            if(!qp_div(&prev,&prev,&cur)) return false;
            int n=i/m+(2*e>m);
            while(n--) if(!qp_mul(a,a,&prev)) return false;
            if(e) {
                QPoly *where=2*e>m?bot:top;
                if(2*e>m) e=m-e;
                if(prev.d!=1 || where->d || (*power && *power!=e)) return false;
                *where=prev;
                *power=e;
            }
        }
        if(!v.d) return true;
        prev=cur;
        v=g;
    }
}

/* A new pole of W at a regular zero of Y would split the chart.
   Each candidate is monic linear and comes from exactly one of the
   relatively prime input polynomials. Poles in the original denominator
   are harmless. A known unsigned u also excludes negative roots. */
static bool new_pole(const QPoly *q,const QPoly *d,bool ray) {
    QPoly v;
    return q->d && (!ray || num(q->c[0])<=0) && !qp_div(&v,d,q);
}

/* Convert F=c H^m R^e to (c^a H)^m (c^b R)^e by am+be=1.
   For even m this forces odd e,b, preserving the sign test. */
static bool kummer(QFrac *q,int m,QPoly *a,QPoly *b,int *power,bool ray) {
    QPoly top,bot;
    qp_set(&top,integer(1));
    qp_set(&bot,integer(1));
    *power=0;
    if(!extract(&q->p,m,a,&top,&bot,power) ||
       !extract(&q->q,m,b,&bot,&top,power) || !*power) return false;
    if(new_pole(&bot,&q->q,ray)) {
        /* H^m R^e = (H R)^m (1/R)^(m-e). */
        if(new_pole(&top,&q->q,ray) || !qp_div(a,a,&bot) || !qp_mul(a,a,&top)) return false;
        QPoly tmp=top;
        top=bot;
        bot=tmp;
        *power=m-*power;
    }
    int k=1;
    while(k<m && (*power*k)%m!=1) k++;
    if(k==m) return false;
    E c=divide(q->p.c[q->p.d],q->q.c[q->q.d]);
    if(!cas_exact_num(c) || !qp_scale(&top,cas_pow_int(c,k)) ||
       !qp_scale(b,cas_pow_int(c,(*power*k-1)/m))) return false;
    q->p=top;
    q->q=bot;
    return true;
}

static bool nonnegative(E u) {
    if(op(u)==SQRT || op(u)==ABS) return true;
    if(op(u)!=POW) return false;
    E e=right(u);
    return op(e)==NUM && (!(num(e)%2) || !(den(e)%2));
}

E risch_rad733(QFrac *q,E t,E back,Layer *layer,int *power) {
    int m=layer->m;
    bool ray=nonnegative(back);
    if((q->p.d<=1 && q->q.d<=1) || (!(m%2) && !ray && op(back)!=VAR)) return 0;
    QPoly a,b,d,h,r;
    *power=1;
    if(m==2) {
        if(!qp_desquare(&q->p,&a) || !qp_desquare(&q->q,&b) ||
           (!a.d && !b.d) || q->p.d+q->q.d>2) return 0;
    } else if(!kummer(q,m,&a,&b,power,nonnegative(back))) return 0;
    bool negative=false;
    if(!(m%2)) {
        if(!qp_mul(&h,&a,&b) || !qp_mul(&d,&q->p,&q->q)) return 0;
        qp_set(&r,integer(0));
        r.c[++r.d]=integer(1);
        const QPoly *signs[]={&h,&d,&r};
        int positive=qp_common_interval(signs,2+ray);
        if(positive<0 || !qp_scale(&h,integer(-1))) return 0;
        int minus=qp_common_interval(signs,2+ray);
        if(minus<0 || minus==positive) return 0;
        negative=minus!=0;
        /* For constant P and quadratic Q use the polynomial conic directly.
           The sign of Q equals that of P on PQ>0. */
        if(q->q.d==2) {
            if(!qp_mul(&b,&b,&q->q)) return 0;
            negative ^= num(q->p.c[0])<0;
            q->p=d;
            qp_set(&q->q,integer(1));
        }
    }
    if(!qf_reduce(q)) return 0;
    layer->radicand=qf_expr(q,back);
    E scale=divide(qp_expr(&a,t),qp_expr(&b,t));
    return negative?neg(scale):scale;
}

/* If Y^m = H^g with g | m, use the lower degree equation
   Y^(m/g)=H for odd g, or Y^(m/g)=|H| for even g. The latter
   replacement needs a single sign on all accessible open arcs.
   Each extracted multiplicity must be divisible by g and the
   rational leading coefficient must also be an exact g-th power. */
static bool lower(QFrac *q,int g,bool ray) {
    QPoly a,b,u,v;
    int e=0;
    qp_set(&u,integer(1));
    qp_set(&v,integer(1));
    if(!extract(&q->p,g,&a,&u,&v,&e) || e ||
       !extract(&q->q,g,&b,&u,&v,&e) || e) return false;
    E c=divide(q->p.c[q->p.d],q->q.c[q->q.d]);
    if(!cas_exact_num(c) || (!(g%2) && num(c)<0)) return false;
    E r=power(c,rat(1,g));
    if(op(r)!=NUM || cas_pow_int(r,g)!=c || !qp_scale(&a,r)) return false;
    if(!(g%2)) {
        if(!qp_mul(&u,&a,&b)) return false;
        qp_set(&v,integer(0));
        v.c[++v.d]=integer(1);
        const QPoly *s[]={&u,&v};
        int pos=qp_common_interval(s,1+ray);
        if(pos<0 || !qp_scale(&u,integer(-1))) return false;
        int neg=qp_common_interval(s,1+ray);
        if(neg<0 || pos==neg || (neg && !qp_scale(&a,integer(-1)))) return false;
    }
    q->p=a;
    q->q=b;
    return true;
}
/* Allocate this chart's local arrays only when it is selected. */
__attribute__((noinline)) bool risch_lower735(QFrac *q,E back,Layer *layer) {
    int m=layer->m;
    if(qp_zero(&q->p) || (!q->p.d && !q->q.d)) return false;
    for(int g=m;g>=2;g--) {
        if(m%g || q->p.d%g || q->q.d%g) continue;
        CasCheckpoint cp=cas_checkpoint();
        if(lower(q,g,nonnegative(back))) {
            layer->m=m/g;
            layer->radicand=qf_expr(q,back);
            return true;
        }
        cas_rewind(cp.mem,cp.pool);
    }
    return false;
}

/* Two finite branch points, both zeros, on the normalized cover
       Y^m = c A^e B^(m-e), A=u+a, B=u+b, a!=b.
   The ratio coordinate W^m=A/B has an artificial pole at B=0.
   Instead use t=1/(W-1). For odd m, t=B^(1/m)/(A^(1/m)-B^(1/m))
   has no finite pole, including at B=0. For even m and odd e select
   W with the sign of B when c>0, giving B W^e>=0 on both rays.
   For c<0 the real interval is bounded: choose W^m=-A/B, W<=0.
   The inverse is B=(a-b)t^m/(sign*(1+t)^m-t^m). */
/* Allocate this chart's local arrays only when it is selected. */
__attribute__((noinline)) E risch_bridge735(const QFrac *q,int m,E t,E back,E *T,E *Y) {
    if(m<3 || m>16 || q->p.d!=m || q->q.d) return 0;
    QPoly h,a,b;
    int e=0;
    qp_set(&a,integer(1));
    qp_set(&b,integer(1));
    if(!extract(&q->p,m,&h,&a,&b,&e) || !a.d || !b.d ||
       (!(m%2) && !(e%2)) ||
       (nonnegative(back) && (num(a.c[0])>0 || num(b.c[0])>0))) return 0;
    E c=divide(q->p.c[m],q->q.c[0]),delta=sub(a.c[0],b.c[0]);
    if(!cas_exact_num(c) || !cas_exact_num(delta)) return 0;
    bool bounded=!(m%2) && num(c)<0;
    if(bounded) c=neg(c);
    E p=rat(1,m),r=power(c,p);
    if(op(r)!=NUM || cas_pow_int(r,m)!=c) return 0;
    E A=add(back,a.c[0]),B=add(back,b.c[0]),sign=integer(1);
    if(bounded) {
        sign=integer(num(delta)<0?1:-1);
        A=neg(A);
    } else if(!(m%2)) {
        E s=add(A,B);
        sign=divide(s,unary(ABS,s));
    }
    E u=power(mul(sign,A),p),v=power(mul(sign,B),p);
    E w=add(t,integer(1)),z=cas_pow_int(t,m),d=cas_pow_int(w,m);
    d=sub(bounded?neg(d):d,z);
    *T=sub(divide(mul(delta,z),d),b.c[0]);
    E scale=mul(r,bounded?unary(ABS,delta):delta);
    *Y=divide(mul(scale,mul(cas_pow_int(t,m-e),cas_pow_int(w,e))),d);
    return bounded?neg(divide(v,add(u,v))):divide(v,sub(mul(sign,u),v));
}
