/* Real tangent extensions. If u in Q(x) is nonconstant, exp(iu)
   has an essential singularity and t=tan(u/2) is transcendental.
   Dt=h(1+t^2), h=Du/2. Only t^2+1 is special over the reals. */
#include "dfield.h"

typedef struct { E x,base,scale,t,d; bool half; } Chart;
static E one(void) { return integer(1); }
static E z(void) { return integer(0); }
static bool zero(E a) { return isint(a,0); }
static int gcd(int a,int b) {
    while(b) { int t=a%b; a=b; b=t; }
    return a;
}
static E phase_ratio(E u,const Chart *c) {
    if(u==c->base) return one();
    QFrac f;
    if(!qf_read(divide(u,c->base),c->x,&f) || f.p.d || f.q.d) return 0;
    E r=divide(f.p.c[0],f.q.c[0]);
    return op(r)==NUM && !zero(r)?r:0;
}
/* Keep the rational phase workspace off the recursive syntax walk.
   A long polynomial term can precede the first circular function. */
static __attribute__((noinline)) bool start_phase(E a,Chart *c) {
    QFrac r;
    if(!qf_read(a,c->x,&r) || (!r.p.d && !r.q.d)) return false;
    c->base=a;
    c->scale=one();
    return true;
}
static bool scan(E f,Chart *c) {
    tick();
    int k=op(f);
    if(k==NUM || f==c->x) return true;
    if(k==POW && (cas_exact_den(right(f))!=1)) return false;
    if(k>=ADD && k<=NEG)
        return scan(left(f),c) && (!right(f) || scan(right(f),c));
    if(k!=TAN && k!=SIN && k!=COS) return false;
    E a=left(f);
    if(!c->base) return start_phase(a,c);
    E r=phase_ratio(a,c);
    if(!r) return false;
    int m=num(r),d=den(r);
    int den0=den(c->scale);
    int factor=d/gcd(d,den0);
    if(factor>DF_MAX/den0) return false;
    c->scale=rat(gcd(m<0?-m:m,num(c->scale)),den0*factor);
    return true;
}
/* Write each subtree as R(t) cos(angle)^parity using
   (1+i*t)^m cos(angle)^m. Even powers are absorbed into R.
   Try the full angle first to keep degrees and results small. */
static E parity_factor(const Chart *c,E r,int n,int *odd) {
    *odd=n%2!=0;
    int d=(n-*odd)/2;
    if(d>DF_MAX || d< -DF_MAX) return 0;
    if(d>0) return divide(r,cas_pow_int(c->d,d));
    return d?mul(r,cas_pow_int(c->d,-d)):r;
}
static E convert(E f,const Chart *c,int *odd) {
    tick();
    *odd=0;
    int k=op(f);
    if(f==c->x || k==NUM) return f;
    if(k>=ADD && k<=NEG) {
        int i,j;
        E a=convert(left(f),c,&i);
        if(!a) return 0;
        if(k==NEG) { *odd=i; return neg(a); }
        E b=convert(right(f),c,&j);
        if(!b || (k==DIV && zero(b))) return 0;
        if(k==ADD || k==SUB) {
            if(i!=j) return 0;
            *odd=i;
            return binary(k,a,b);
        }
        if(k==POW) {
            if(j || cas_exact_den(b)!=1 || num(b)<-DF_MAX || num(b)>DF_MAX ||
               (zero(a) && num(b)<0)) return 0;
            return parity_factor(c,power(a,b),i*num(b),odd);
        }
        return parity_factor(c,binary(k,a,b),k==DIV?i-j:i+j,odd);
    }
    E r=phase_ratio(left(f),c);
    if(!r) return 0;
    E n=divide(r,c->scale);
    if(cas_exact_den(n)!=1 || num(n)>DF_MAX || num(n)<-DF_MAX) return 0;
    int m=num(n)<0?-num(n):num(n);
    if(c->half) m*=2;
    if(m>DF_MAX) return 0;
    E s=z(),h=z();
    int64_t v=1;
    for(int i=0;i<=m;i++) {
        E coeff=integer((i&2)?-(int)v:(int)v);
        E term=mul(coeff,cas_pow_int(c->t,i));
        if(i&1) s=add(s,term);
        else h=add(h,term);
        v=(v*(m-i))/(i+1);
    }
    if(num(n)<0) s=neg(s);
    if(k==TAN) return zero(h)?0:divide(s,h);
    return parity_factor(c,k==SIN?s:h,m,odd);
}
#ifdef CAS_GIII
/* Pull two rational expressions into one half-angle field. Only a
   linear common phase permits a rational Jacobian in this coordinate. */
E cas_circular_pair(E u,E v,E x,E t,E *angle,E *slope,E *body) {
    Chart c={.x=x,.t=t,.half=true};
    if(!scan(u,&c) || !c.base || !scan(v,&c)) return 0;
    E w=mul(c.scale,c.base);
    QFrac phase;
    if(!qf_read(w,x,&phase) || (!phase.p.d && !phase.q.d)) return 0;
    c.d=add(one(),power(t,integer(2)));
    int odd=0;
    E f=convert(u,&c,&odd);
    if(!f || odd || depends(f,x)) return 0;
    *body=convert(v,&c,&odd);
    if(!*body || odd || depends(*body,x)) return 0;
    *angle=w;
    if(phase.q.d || phase.p.d!=1) { *slope=0; return f; }
    *slope=divide(phase.p.c[1],phase.q.c[0]);
    return op(*slope)==NUM && !zero(*slope)?f:0;
}
#endif
static E integrate_poly(Field *k,E angle,Poly *p,bool *proved) {
    E y=z();
    for(int i=p->d;i>=2;i--) if(!zero(p->c[i])) {
        E d=field_calc(k,MUL,integer(i-1),k->h);
        E u=field_calc(k,DIV,p->c[i],d);
        p->c[i-1]=field_calc(k,SUB,p->c[i-1],field_diff(k,u));
        p->c[i-2]=field_calc(k,SUB,p->c[i-2],p->c[i]);
        if(k->bad) return 0;
        y=cas_add_mul(y,u,cas_pow_int(k->t,i-1));
    }
    if(p->d && !zero(p->c[1])) {
        /* A logarithmic derivative can contribute only a constant
           multiple of h*t at infinity. */
        E c=field_calc(k,DIV,p->c[1],field_calc(k,MUL,integer(2),k->h));
        if(k->bad) return 0;
        if(op(c)!=NUM) { *proved=true; return 0; }
        E a=field_calc(k,MUL,integer(-2),c);
        if(k->bad) return 0;
        y=cas_add_mul(y,a,cas_log_abs(unary(COS,angle)));
    }
    if(zero(p->c[0])) return y;
    E a=risch_base(p->c[0],k->x);
    return a?add(y,a):0;
}

/* At S=t^2+1, the principal numerator of D((A t+B)/S^j)
   is (A'-2jh B)t + (B'+2jh A). The next denominator receives
   (1-2j)h A. No complex arithmetic or binomial expansion is needed. */
static E special(Field *k,E phase,Poly *p,int m,E *constant,bool *proved) {
    E y=z();
    Poly *q=scratch(sizeof *q);
    for(int j=m;j>0;j--) {
        q->d=p->d>=2?p->d-2:0;
        q->c[0]=z();
        for(int i=p->d;i>=2;i--) {
            q->c[i-2]=p->c[i];
            p->c[i-2]=field_calc(k,SUB,p->c[i-2],p->c[i]);
        }
        E c=p->c[0],s=p->d?p->c[1]:z();
        if(k->bad) return 0;
        if(!zero(s) || !zero(c)) {
            E a,b;
            if(!wave_pair(cas_scale(j,phase),s,c,k->x,&a,&b,proved)) return 0;
            E correction=field_calc(k,MUL,integer(2*j-1),field_calc(k,MUL,k->h,a));
            q->c[0]=field_calc(k,ADD,q->c[0],correction);
            if(k->bad) return 0;
            E u=mul(divide(a,integer(2)),unary(SIN,phase));
            E c2=unary(COS,phase);
            E v=j==1 && op(b)==NUM?c2:add(one(),c2);
            u=cas_add_mul(u,divide(b,integer(2)),v);
            if(j>1) {
                E cs=unary(COS,divide(phase,integer(2)));
                u=mul(u,power(cs,integer(2*j-2)));
            }
            y=add(y,u);
        }
        while(q->d && zero(q->c[q->d])) q->d--;
        *p=*q;
    }
    if(p->d) return 0;
    *constant=p->c[0];
    return y;
}
static E reduce(Chart *c,E f,bool *proved) {
    E phase=mul(c->base,c->scale);
    c->t=var('!');
    c->d=add(one(),power(c->t,integer(2)));
    int odd,saved=mark();
    E g=convert(f,c,&odd);
    if(!g || odd) {
        rewind_pool(saved);
        c->half=true;
        g=convert(f,c,&odd);
        if(!g || odd) return 0;
    }
    E angle=c->half?divide(phase,integer(2)):phase;
    if(!c->half) phase=mul(integer(2),phase);
    QFrac h;
    if(!qf_read(angle,c->x,&h) || !qf_deriv(&h,&h) || qp_zero(&h.p)) return 0;
    Field k={.x=c->x,.t=c->t,.h=qf_expr(&h,c->x),.tangent=true};
    Poly *p=scratch(2*sizeof *p),*r=p+1;
    int m;
    E y=field_tangent_parts(&k,g,p,r,&m,proved);
    if(!y) return 0;
    if(m) {
        E v;
        E a=special(&k,phase,r,m,&v,proved);
        if(!a) return 0;
        p->c[0]=field_calc(&k,ADD,p->c[0],v);
        y=add(y,a);
    }
    E b=integrate_poly(&k,angle,p,proved);
    if(!b || k.bad) return 0;
    return subst(add(y,b),k.t,unary(TAN,angle));
}
E tangent_int(E f,E x,bool *proved) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Chart c={.x=x};
    E y=scan(f,&c) && c.base?reduce(&c,f,proved):0;
    scratch_release(mem);
    return retain_expr(saved,y);
}
