/* Real finite intervals with moving absolute-value zeros. Keep the
   sign changes in the limits of integration, never in a quadrature
   sample. Endpoint values of locally integrable logarithms are limits. */
#include "integrate.h"
#ifdef CAS_GIII
#define Z integer(0)
#define O integer(1)
typedef struct { E arg,slope,center,p; int logs; } Cut;
typedef struct { E x,poly,weight; int count; Cut cuts[4]; } Model;
static bool zero(E a) { return isint(a,0) || (op(a)==REAL && !scalar(a)); }
static E cond(int k,E a,E b,E y,E n) { return piece(node(k,a,b),y,n); }
static E mag(E a) { return unary(ABS,a); }
extern E cas_simple_terms710(E);
static E val(E f,E x,E t) { return subst(f,x,t); }
static bool collect(Model *m,E f,bool inv) {
    tick();
    E x=m->x,a=left(f),b=right(f);
    int k=op(f);
    if(!depends(f,x)) {
        m->poly=binary(inv?DIV:MUL,m->poly,f);
        return true;
    }
    if(k==NEG) { m->poly=neg(m->poly); return collect(m,a,inv); }
    if(k==MUL || k==DIV)
        return collect(m,a,inv) && collect(m,b,inv!=(k==DIV));
    E g=f,p=O;
    if(k==SQRT) { g=a; p=rat(1,2); }
    else if(k==POW && !depends(b,x)) { g=a; p=b; }
    int logs=0;
    if(op(g)==LOG && op(left(g))==ABS) {
        if(inv || cas_exact_den(p)!=1 || num(p)<1 || num(p)>12) return false;
        logs=num(p); g=left(g); p=Z;
    }
    if(op(g)==ABS) {
        E arg=left(g);
        if(polynomial_order(arg,x)!=1) return false;
        E slope=diff(arg,x);
        if(!cas_exact_num(slope)) return false;
        int i=0;
        while(i<m->count && m->cuts[i].arg!=arg) i++;
        if(i==m->count) {
            if(i==4) return false;
            E r=neg(divide(val(arg,x,Z),slope));
            m->cuts[m->count++]=(Cut){arg,slope,r,Z,0};
        }
        Cut *c=m->cuts+i;
        c->p=binary(inv?SUB:ADD,c->p,p);
        c->logs+=logs;
        return c->logs<=12;
    }
    if(!inv && polynomial_order(f,x)>=0) {
        m->poly=mul(m->poly,f);
        return true;
    }
    if(m->weight) return false;
    if(inv) {
        if(polynomial_order(f,x)!=2) return false;
        m->weight=node(DIV,O,f);
    } else {
        if((k!=SIN && k!=COS && k!=EXP && k!=LOG) || polynomial_order(a,x)!=1)
            return false;
        m->weight=f;
    }
    return true;
}

/* Integrate |m*t|^p t^j log^k |m*t| on either side of zero. Factoring
   t |m*t|^p out of the sum keeps both signs and all parity factors.
   When p+j+1 vanishes, the extra logarithm is needed only off zero. */
static E moment(E s,E l,int k) {
    E v=0,y=0;
    if(zero(s) || contains_kind(s,VAR))
        v=divide(cas_pow_int(l,k+1),integer(k+1));
    if(zero(s)) return v;
    y=O;
    for(int i=1;i<=k;i++)
        y=sub(cas_pow_int(l,i),divide(cas_scale(i,y),s));
    y=divide(y,s);
    return v?cond(EQ,s,Z,v,y):y;
}
static E endpoint(const Cut *c,E *a,int d,E t) {
    if(zero(t)) return Z;
    E r=mag(mul(c->slope,t)),l=c->logs?unary(LOG,r):Z,y=Z;
    for(int j=d;j>=0;j--) {
        y=mul(t,y);
        if(zero(a[j])) continue;
        E s=add(c->p,integer(j+1));
        if(!c->logs && (zero(s) || contains_kind(s,VAR))) l=unary(LOG,r);
        y=cas_add_mul(y,a[j],moment(s,l,c->logs));
    }
    y=mul(mul(t,power(r,c->p)),y);
    return y;
}
static E singular(const Model *m,E lo,E hi) {
    const Cut *c=m->cuts;
    int d=polynomial_order(m->poly,m->x);
    if(d<0 || d>16 || (d+1)*(c->logs+1)>64) return 0;
    E *a=cas_dense_poly(m->poly,m->x,&d);
    /* Horner translation P(x) -> P(t+center). The first nonzero
       coefficient may change after parameter substitution. */
    if(!zero(c->center)) for(int j=d-1;j>=0;j--)
        for(int i=j;i<d;i++) a[i]=cas_add_mul(a[i],c->center,a[i+1]);
    E l=sub(lo,c->center),h=sub(hi,c->center);
    E u=endpoint(c,a,d,l),v=endpoint(c,a,d,h);
    E y=sub(v,u);
    if(contains_kind(l,VAR) || contains_kind(h,VAR)) {
        /* Limits of integration on the zero of the affine base.
           Use the known width here instead of multiplying 0 by log 0. */
        E width=sub(hi,lo);
        if(contains_kind(l,VAR)) y=cond(EQ,c->center,lo,endpoint(c,a,d,width),y);
        if(contains_kind(h,VAR)) y=cond(EQ,c->center,hi,neg(endpoint(c,a,d,neg(width))),y);
    }
    E inside=y,bad=node(DIVERGES,0,0);
    for(int j=d;j>=0;j--) if(!zero(a[j])) {
        E s=add(c->p,integer(j+1));
        E test=contains_kind(a[j],VAR)?cond(EQ,a[j],Z,inside,bad):bad;
        inside=cond(GT,s,Z,y,test);
    }
    if(inside!=y) {
        if(zero(l) || zero(h)) y=inside;
        else y=cond(LE,mul(l,h),Z,inside,y);
    }
    if(contains_kind(sub(hi,lo),VAR)) y=cond(EQ,lo,hi,Z,y);
    return y;
}
/* A continuous primitive for the signed polynomial times one common
   weight. All extrema below are clipped to the closed interval. */
typedef struct { E *coeff,w,x,rate,q,r,s,disc; int d; } Integral;
static E value(const Integral *v,E t) {
    E y=Z,h=Z;
    int k=op(v->w);
    if(k==DIV) {
        /* D=q*t^2+r*t+s, 4qs>r^2. Reduce t^j/D by division. */
        E arg=divide(add(cas_scale(2,mul(v->q,t)),v->r),v->disc);
        E prev=divide(cas_scale(2,unary(ATAN,arg)),v->disc);
        E cur=divide(sub(unary(LOG,mag(val(right(v->w),v->x,t))),mul(v->r,prev)),
                     cas_scale(2,v->q));
        y=mul(v->coeff[0],prev);
        for(int j=1;j<=v->d;j++) {
            y=cas_add_mul(y,v->coeff[j],cur);
            if(j<v->d) {
                E a=divide(cas_pow_int(t,j),integer(j));
                E u=divide(sub(sub(a,mul(v->r,cur)),mul(v->s,prev)),v->q);
                prev=cur;cur=u;
            }
        }
        return y;
    }
    if(k==SIN || k==COS || k==EXP) {
        E phase=val(left(v->w),v->x,t);
        E a=unary(k,phase),b=k==EXP?a:k==SIN?neg(unary(COS,phase)):unary(SIN,phase);
        E u=Z,p=Z;
        for(int j=0;j<=v->d;j++) {
            E tj=cas_pow_int(t,j);
            E next=divide(sub(mul(tj,b),cas_scale(j,p)),v->rate);
            if(k==EXP) p=next;
            else p=divide(add(neg(mul(tj,a)),cas_scale(j,u)),v->rate);
            u=next;
            y=cas_add_mul(y,v->coeff[j],u);
        }
        return y;
    }
    if(k==LOG && zero(t)) return Z;
    for(int j=v->d;j>=0;j--) {
        E a=divide(v->coeff[j],integer(j+1));
        y=cas_add_mul(a,t,y);
        if(k==LOG) h=cas_add_mul(divide(a,integer(j+1)),t,h);
    }
    if(k==LOG) {
        y=mul(t,sub(mul(y,unary(LOG,t)),h));
        return contains_kind(t,VAR)?cond(EQ,t,Z,Z,y):y;
    }
    return mul(t,y);
}
static E split(const Integral *v,const E *knots,int n,E l,E h) {
    E end=value(v,h),start=value(v,l);
    E y=n&1?add(end,start):sub(end,start);
    for(int i=0;i<n;i++)
        y=add(y,cas_scale((n-i)&1?-2:2,value(v,knots[i])));
    return cas_simple_terms710(y);
}
static E lesser(E x,E y) { return x==y?x:binary(MIN_FN,x,y); }
static E greater(E x,E y) { return x==y?x:binary(MAX_FN,x,y); }
static E integral(const Integral *v,E *knots,int n,E l,E h,E root) {
    if(!root) return split(v,knots,n,l,h);
    E start=value(v,l),end=value(v,h),full=cas_simple_terms710(sub(end,start));
    if(isfinite(numeric(root,0,0))) {
        if(numeric(root,0,0)<=numeric(l,0,0)) return full;
        if(numeric(root,0,0)>=numeric(h,0,0)) return neg(full);
    }
    E part=cas_simple_terms710(sub(cas_simple_terms710(add(end,start)),
                                   cas_scale(2,cas_simple_terms710(value(v,root)))));
    return cond(LE,root,l,full,cond(GE,root,h,neg(full),part));
}
static E weighted(Model *m,E lo,E hi) {
    E x=m->x,poly=m->poly,knots[4];
    int n=0;
    bool unordered=contains_kind(lo,VAR) || contains_kind(hi,VAR);
    E l=unordered?lesser(lo,hi):lo,h=unordered?greater(lo,hi):hi;
    for(int j=0;j<m->count;j++) {
        Cut c=m->cuts[j];
        if(c.logs || cas_exact_den(c.p)!=1 || num(c.p)<1 || num(c.p)>16) return 0;
        int q=num(c.p);
        poly=mul(poly,cas_pow_int(num(c.slope)>0?c.arg:neg(c.arg),q));
        if(!(q&1)) continue;
        E a=c.center;
        for(int i=0;i<n;i++) {
            E b=knots[i];
            knots[i]=lesser(a,b);
            a=greater(a,b);
        }
        knots[n++]=a;
    }
    E single=n==1 && !unordered && op(m->weight)!=LOG?knots[0]:0;
    if(!single) for(int i=0;i<n;i++) knots[i]=greater(l,lesser(h,knots[i]));
    int d=polynomial_order(poly,x);
    if(d<0 || d>16 || (m->weight && d>8)) return 0;
    Integral t={.x=x,.w=m->weight};
    t.coeff=cas_dense_poly(poly,x,&t.d);
    int k=op(t.w);
    if(k==DIV) {
        E *p=cas_dense_poly(right(t.w),x,&d);
        if(d!=2) return 0;
        t.q=p[2];t.r=p[1];t.s=p[0];
        E delta=sub(cas_scale(4,mul(t.q,t.s)),cas_pow_int(t.r,2));
        if(cas_strict_sign(delta)!=1) return 0;
        t.disc=unary(SQRT,delta);
    } else if(k==LOG) {
        if(left(t.w)!=x || !(numeric(l,0,0)>=0)) return 0;
    } else if(t.w) {
        t.rate=diff(left(t.w),x);
        if(zero(t.rate)) return 0;
    }
    E y=integral(&t,knots,n,l,h,single);
    if(t.rate && contains_kind(t.rate,VAR)) {
        E f=val(t.w,x,Z);
        t.w=0;
        y=cond(EQ,t.rate,Z,mul(f,integral(&t,knots,n,l,h,single)),y);
    }
    return unordered?cond(GT,lo,hi,neg(y),y):y;
}
/* When the power approaches a resonant value the endpoint recurrence
   has opposite terms of order s^(-k-1). Off the singular point the
   integrand itself is well conditioned. The same applies to moments of
   a slowly varying wave. Evaluate the original, including on replay. */
static E sensitive(const Model *m,E f,E lo,E hi) {
    double l=numeric(lo,0,0),h=numeric(hi,0,0);
    if(!isfinite(l) || !isfinite(h) || l==h) return 0;
    if(m->weight) {
        int k=op(m->weight);
        if(k!=SIN && k!=COS && k!=EXP) return 0;
        int d=polynomial_order(m->poly,m->x);
        if(d<0 || d>8) return 0;
        for(int i=0;i<m->count;i++) {
            Cut c=m->cuts[i];
            if(c.logs || cas_exact_den(c.p)!=1 || num(c.p)<1 || num(c.p)>16) return 0;
            d+=num(c.p);
        }
        if(d>8) return 0;
        double w=fabs(numeric(diff(left(m->weight),m->x),0,0)*(h-l));
        if(!(w>0 && w<.04*d*d)) return 0;
    } else {
        if(m->count!=1) return 0;
        Cut c=m->cuts[0];
        double r=numeric(c.center,0,0);
        double p=numeric(c.p,0,0);
        int d=polynomial_order(m->poly,m->x);
        if(!isfinite(p) || !isfinite(r) || d<0 || d>16) return 0;
        /* At the opposite endpoint, integrate x^d |m (x-r)|^p
           by the beta recurrence. Never expand the two powers. */
        if(d>=2 && !c.logs && p>-1 && (op(m->poly)==POW && left(m->poly)==m->x)
           && ((zero(lo) && hi==c.center) || (zero(hi) && lo==c.center))) {
            E t=add(c.p,O),y=divide(O,t);
            for(int i=1;i<=d;i++) y=mul(y,divide(integer(i),add(t,integer(i))));
            y=mul(mul(y,cas_pow_int(c.center,d+1)),power(mag(mul(c.slope,c.center)),c.p));
            return zero(hi)?neg(y):y;
        }
        if(!((r<l && r<h) || (r>l && r>h))) {
            if(p<1 || c.logs || d<2 || d+p<18) return 0;
            return h<l?neg(quadrature(f,m->x,h,l)):quadrature(f,m->x,l,h);
        }
        if(!c.logs && cas_exact_den(c.p)==1 && p>=1 && p<=16-d) return 0;
        /* Translation by a remote center makes a degree d polynomial
           lose roughly d*log10(1+2|center|/scale) significant digits.
           Use unshifted moments for integer powers and otherwise
           integrate the smooth original when cancellation dominates. */
        double ratio=1+2*fabs(r)/fmax(fabs(l),fabs(h)),amp=1;
        for(int j=0;j<d && amp<2000;j++) amp*=ratio;
        double distance=fabs(p-round(p));
        bool resonance=p<0 && p>-d-2 && distance>0 && distance<(c.logs?.2:1e-4);
        if(amp<2000 && !resonance) return 0;
    }
    return h<l?neg(quadrature(f,m->x,h,l)):quadrature(f,m->x,l,h);
}
/* Keep the narrow-interval rules: on a translated, tiny interval even
   converting the two rational endpoints to doubles loses precision. */
static bool narrow(E lo,E hi) {
    if(op(lo)!=NUM || op(hi)!=NUM) return false;
    double a=scalar(lo),b=scalar(hi);
    return fabs(a-b)<=1e-6*fmax(fabs(a),fabs(b));
}
/* Do not replay a different family (for example |x^n-1| with
   n=0): it has its own exceptional-parameter tests. */
bool cas_cut_guard724(E f,E x) {
    CasCheckpoint save=cas_checkpoint();
    Model m={.x=x,.poly=O};
    bool ok=collect(&m,f,false) && m.count;
    cas_rewind(save.mem,save.pool);
    return ok;
}
E cas_cut_numeric724(E f,E x,E lo,E hi) {
    if(!contains_kind(f,ABS)) return 0;
    extern E cas_interval(E,E,E,E);
    if(narrow(lo,hi)) return cas_interval(f,x,lo,hi);
    Model m={.x=x,.poly=O};
    if(!collect(&m,f,false) || !m.count) return 0;
    return sensitive(&m,f,lo,hi);
}
E cas_cut724(E f,E x,E lo,E hi) {
    if(contains_kind(lo,INF) || contains_kind(hi,INF) || contains_kind(f,INF) ||
       contains_kind(lo,IMAG) || contains_kind(hi,IMAG) || contains_kind(f,IMAG) ||
       contains_kind(f,PIECE) || contains_kind(f,DIRAC)) return 0;
    bool bounds=contains_kind(lo,VAR) || contains_kind(hi,VAR);
    bool number=!bounds && !cas_sum_parameters(f,x);
    if(number && narrow(lo,hi)) return 0;
    Model m={.x=x,.poly=O};
    if(!collect(&m,f,false) || !m.count) return 0;
    if(number) {
        E y=sensitive(&m,f,lo,hi);
        if(y) return y;
        if(!contains_kind(f,LOG) && !contains_kind(f,DIV) && !contains_kind(f,POW))
            return 0;
    }
    if(m.count==1 && !m.weight) {
        Cut c=m.cuts[0];
        if(!c.logs && !bounds && !depends(m.poly,x)) return 0;
        if(!c.logs && cas_exact_den(c.p)==1 && num(c.p)>0 && num(c.p)<=16 &&
           polynomial_order(m.poly,x)<=16-num(c.p)) return weighted(&m,lo,hi);
        return singular(&m,lo,hi);
    }
    return weighted(&m,lo,hi);
}
#endif
