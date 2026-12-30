/* Rational trigonometric expressions in one nonconstant algebraic
   argument over a geometrically integral real radical tower K.
   A pole of u makes exp(2iu) transcendental over K. Hence t=tan u
   is transcendental, Dt=h(1+t^2), h=Du. Normal poles admit the same
   Hermite reduction as over Q(x): their residues must be constant.
   Within K, constant means Q by geometric integrality. Residues in
   algebraic extensions of K are checked by implicit differentiation.

   Hyperbolic t=tanh(u) uses the same reasoning with exp(2u).
   Taking h=-Du gives Dt=h*(t^2-1). The leading term h*t^2 and
   logarithmic correction at infinity keep exactly the same form. */
#include "radfield.h"
#include "dfield.h"

extern E risch_plain(E,E,bool *);

static E z(void) { return integer(0); }
static E one(void) { return integer(1); }

/* Retry the derivative of N/q in the monomial basis. First divide
   delta(N) by H, before introducing q^2 into the denominator. This
   avoids raising a repeated rational denominator to a tower norm. */
static E coefficient_derivative(const Tower *c,E f,QPoly *v,QPoly *q) {
    if(!rad_read(c,f,false,v,q)) return 0;
    int n=c->n;
    QPoly *w=rad_vector(2*n+3);
    if(!w || !rad_delta(c,w,v)) return 0;
    QPoly *a=w+n,*d=a+n,*r=d+1,*p=r+1;
    qp_set(a+n-1,one());
    qp_set(d,one());
    E b=rad_expression(c,a,d),e=rad_expression(c,w,d);
    rad_reset(a,n);
    if(!b || !e || !rad_read(c,divide(e,b),false,a,d) ||
       !qp_deriv(r,q) || !qp_mul(r,r,d)) return 0;
    for(int i=0;i<n;i++)
        if(!qp_mul(p,r,v+i) || !qp_mul(a+i,a+i,q) ||
           !qp_addmul(a+i,p,0,integer(-1))) return 0;
    if(!qp_mul(p,q,q) || !qp_mul(d,d,p)) return 0;
    return rad_expression(c,a,d);
}

/* A high-degree norm can hide a quotient in Q(x). Get a candidate
   from one nonzero coordinate and check the whole cross product. */
static E proportional(const Tower *c,E f,QPoly *v,QPoly *q) {
    E a=left(f),b=right(f),x=c->x;
    QPoly *w=rad_vector(c->n+1);
    if(!w || !rad_read(c,a,false,v,q) || !rad_read(c,b,false,w,w+c->n)) return 0;
    for(int i=0;i<c->n;i++) if(!qp_zero(w+i)) {
        E p=divide(mul(qp_expr(v+i,x),qp_expr(w+c->n,x)),
                   mul(qp_expr(w+i,x),qp_expr(q,x)));
        QFrac *t=scratch_try(sizeof *t);
        if(!t || !qf_read(p,x,t)) return 0;
        E y=qf_expr(t,x);
        rad_reset(v,c->n);
        if(!rad_read(c,cas_sub_mul(a,y,b),false,v,q)) return 0;
        for(int j=0;j<c->n;j++) if(!qp_zero(v+j)) return 0;
        return y;
    }
    return 0;
}

/* Every coefficient operation is reduced in the actual field, including
   differentiation of the moving denominator in a residue calculation. */
E risch_radical_value(const void *tower,E f,bool derivative) {
    const Tower *c=tower;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    QPoly *v=rad_vector(c->n),q;
    int base=scratch_mark();
    E u=derivative?diff(f,c->x):f;
    E y=v && rad_read(c,u,false,v,&q)?rad_expression(c,v,&q):0;
    if(v && !y && (derivative || op(f)==DIV)) {
        cas_rewind(base,saved);
        rad_reset(v,c->n);
        y=derivative?coefficient_derivative(c,f,v,&q):proportional(c,f,v,&q);
    }
    scratch_release(mem);
    return retain_expr(saved,y);
}

typedef struct Chart {
    Tower *c;
    struct Chart *other;
    E u,t,base,step,angle,h;
    bool half,pole,hyper,shifted,large;
} Chart;
static bool wave(int k) { return (k>=SIN && k<=TAN) || (k>=SINH && k<=TANH); }
static bool tangent(int k) { return k==TAN || k==TANH; }
static bool cosine(int k) { return k==COS || k==COSH; }
/* One chart for commensurate angles. Only peel literal rational
   factors; equal derivatives alone would miss a relative phase.
   The frequency to use for sin/cos is half its displayed frequency. */
E cas_frequency727(E u,bool half,E *base) {
    E a=half?rat(1,2):one();
    while(true) {
        E b=left(u),c=right(u);
        if(op(u)==NEG) { a=neg(a); u=b; }
        else if(op(u)==MUL && op(b)==NUM) { a=mul(a,b); u=c; }
        else if(op(u)==MUL && op(c)==NUM) { a=mul(a,c); u=b; }
        else if(op(u)==DIV && op(c)==NUM && num(c)) { a=divide(a,c); u=b; }
        else break;
        if(op(a)!=NUM || !num(a)) return 0;
    }
    *base=u;
    return a;
}
static bool align_angle(Chart *s,E a,bool half) {
    if(!s->step) {
        if(a==s->u) return true;
        s->step=cas_frequency727(s->u,s->half,&s->base);
        if(!s->step) return false;
    }
    E base,b=cas_frequency727(a,half,&base);
    if(!b || base!=s->base) return false;
    /* gcd_Q(a,b)=a/den(b/a) up to sign. The ratio is reduced. */
    E r=divide(b,s->step);
    if(op(r)!=NUM) return false;
    s->step=divide(s->step,integer(den(r)));
    return cas_exact_num(s->step)!=0;
}
/* Group literal rational multiples first. A miss may start a second
   chart of the same kind, so a failed match must not change the first. */
static bool accepts(Chart *s,int k,E a) {
    if(!s->u) return true;
    if(s->hyper!=(k>=SINH)) return false;
    E base=s->base,step=s->step;
    if(align_angle(s,a,!tangent(k))) return true;
    s->base=base; s->step=step;
    return false;
}
static E pi_shift(E,E);
static bool scan(Chart *s,E f,bool denominator) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(wave(k)) {
        if(!accepts(s,k,a)) {
            s=s->other;
            if(!accepts(s,k,a)) return false;
        }
        if(!s->u) {
            s->u=a; s->hyper=k>=SINH;
            E pi=cas_pi();
            if(depends(a,pi)) {
                if(!pi_shift(a,pi)) return false;
                s->shifted=true;
                a=subst(a,pi,z());
            }
            if(!rad_discover(s->c,a)) return false;
        }
        if(!tangent(k)) s->half=true;
        if(tangent(k) || denominator) s->pole=true;
        return true;
    }
    if(k==SQRT || (k==POW && cas_exact_den(b)>1))
        return rad_discover(s->c,f);
    if(f==s->c->x || k==NUM) return true;
    if(k<ADD || k>NEG) return false;
    if(k==POW && cas_exact_den(b)==1 &&
       (num(b)>DF_MAX || num(b)<-DF_MAX) &&
       (wave(op(a)) || (op(a)==DIV && isint(left(a),1) && wave(op(right(a))))))
        s->large=true;
    bool negpower=k==POW && cas_exact_num(b)<0;
    return scan(s,a,denominator || negpower) && (!b || scan(s,b,denominator || k==DIV));
}
/* Odd and even parts of (1+i*t)^n or (1+t)^n. For sin/cos,
   n=2m and the common denominator is (1 +/- t^2)^m. */
static E multiple_ratio(const Chart *s,int k,E r) {
    int limit=DF_MAX<31?DF_MAX:31;
    if(!tangent(k)) limit/=2;
    if(cas_exact_den(r)!=1 || !num(r) || num(r)<-limit || num(r)>limit) return 0;
    int n=num(r)<0?-num(r):num(r);
    if(!tangent(k)) n*=2;
    E odd=z(),even=one();
    int64_t c=1;
    for(int j=1;j<=n;j++) {
        c=c*(n+1-j)/j; /* n<=31, central binomial fits in int32 */
        E v=mul(integer(!s->hyper && (j&2)?-c:c),cas_pow_int(s->t,j));
        if(j%2) odd=add(odd,v);
        else even=add(even,v);
    }
    if(num(r)<0) odd=neg(odd);
    if(tangent(k)) return divide(odd,even);
    E q=power(s->t,integer(2));
    return divide(cosine(k)?even:odd,power(s->hyper?sub(one(),q):add(one(),q),integer(n/2)));
}
static E chart(const Chart *s,E f) {
    tick();
    int k=op(f);
    if(wave(k)) {
        E a=left(f),base;
        if(s->hyper!=(k>=SINH) || (a!=s->u &&
           (!s->step || !cas_frequency727(a,!tangent(k),&base) || base!=s->base)))
            s=s->other;
        if(s->hyper!=(k>=SINH)) return 0;
        if(s->step) {
            E b=cas_frequency727(a,!tangent(k),&base);
            if(!b || base!=s->base) return 0;
            return multiple_ratio(s,k,divide(b,s->step));
        }
        if(a!=s->u) return 0;
        E t=s->t;
        if(!s->half) return t;
        E p=power(t,integer(2));
        if(s->hyper) p=neg(p);
        E q=sub(one(),p);
        return divide(cosine(k)?q:mul(integer(2),t),tangent(k)?q:add(one(),p));
    }
    if(k<ADD || k>NEG) return f;
    E a=chart(s,left(f)),b=right(f)?chart(s,right(f)):0;
    if(!a || (right(f) && !b)) return 0;
    return a==left(f) && b==right(f)?f:node(k,a,b);
}

/* At t=infinity subtract D(a*t^(j-1)) to remove t^j. A proper
   fraction has derivative of order at most zero there. Only constant
   multiples of h*t can come from logarithmic derivatives. */
static E polynomial(Field *k,E u,Poly *p,bool *proved) {
    E y=z();
    for(int j=p->d;j>=2;j--) if(!isint(p->c[j],0)) {
        E b=field_calc(k,MUL,integer(j-1),k->h);
        E a=field_calc(k,DIV,p->c[j],b);
        p->c[j-1]=field_calc(k,SUB,p->c[j-1],field_diff(k,a));
        p->c[j-2]=field_calc(k,k->tangent<0?ADD:SUB,p->c[j-2],p->c[j]);
        if(k->bad) return 0;
        y=cas_add_mul(y,a,cas_pow_int(k->t,j-1));
    }
    if(p->d && !isint(p->c[1],0)) {
        E a=field_calc(k,DIV,p->c[1],k->h);
        if(k->bad) return 0;
        if(op(a)!=NUM) { *proved=true; return 0; }
        E b=k->tangent<0?unary(COSH,u):unary(ABS,unary(COS,u));
        y=cas_sub_mul(y,a,unary(LOG,b));
    }
    return y;
}
/* t'=L'*(t^2+s), dC/dL=t, Q=A/L', b=dQ/dL constant.
   J_1=C, J_(r+2)=t^(r+1)/(r+1)-s*J_r integrates odd powers.
   For even powers replace t^(r+1) by Q*t^(r+1)-b*J_(r+1).
   Collect the recurrence as balanced sums. A block stores the
   sum of the main terms, the alternating odd primitives' increments,
   the reciprocal weights and their weighted prefix sums. Use raw
   additions so a long harmonic sum never rounds to floating point. */
typedef struct { E main,prefix,weight,weighted; } BlockSum;
static E power_sum(E u,int sign,bool inverse,E q,E b,uint32_t n) {
    uint32_t m=n/2;
    E t=unary(sign>0?TAN:TANH,u),l=sign<0 || inverse?neg(u):u;
    if(inverse) t=divide(one(),t);
    int fun=sign>0?(inverse?SIN:COS):(inverse?SINH:COSH);
    E c=unary(fun,u);
    c=neg(unary(LOG,fun==COSH?c:unary(ABS,c)));
    /* The text parser flattens balanced sums on a return trip.
       Keep long results below its nesting budget even on a PC. */
    if(m>32 || m>scratch_available()/384)
        return risch_compact_power(u,t,l,c,q,b,sign,n);
    BlockSum *v=scratch_try(m*sizeof *v);
    if(!v) return 0;
    bool slope=!isint(b,0);
    for(int j=1;j<=(int)m;j++) {
        int a=sign>0 && j%2?-1:1,r=2*j-1+(n%2);
        BlockSum *p=v+j-1;
        p->main=mul(rat(a,r),cas_pow_int(t,r));
        if(slope) {
            p->prefix=j==1?cas_scale(a,c):mul(rat(a,r-1),cas_pow_int(t,r-1));
            p->weight=rat(1,r);
            p->weighted=mul(p->prefix,p->weight);
        }
    }
    for(uint32_t step=1;step<m;step*=2)
        for(uint32_t j=0;j+step<m;j+=2*step) {
            BlockSum *p=v+j,*r=p+step;
            p->main=node(ADD,p->main,r->main);
            if(slope) {
                E cross=node(MUL,p->prefix,r->weight);
                p->weighted=node(ADD,p->weighted,node(ADD,r->weighted,cross));
                p->weight=node(ADD,p->weight,r->weight);
                p->prefix=node(ADD,p->prefix,r->prefix);
            }
        }
    E y=node(MUL,q,node(ADD,n%2?c:l,v->main));
    if(slope) y=node(SUB,y,node(MUL,b,node(ADD,divide(power(l,integer(2)),integer(2)),v->weighted)));
    return sign>0 && m%2?neg(y):y;
}
/* Put Q=A/Du and delta=D/Du. At a normal pole of a pure power
   T^m, take w=1/T. The local change of phase L(w) has L(0)=0 and
   is atan or atanh for tan, cot, tanh, coth, or asin/asinh for
   csc, sec, csch, sech (up to nonzero complex rescalings).
   The differential residue [w^(m-1)] L'(w) exp(L(w)*delta) Q
   must be constant. Its lowest derivative is Q for m odd and
   delta Q for m even: after rescaling, L' and L*L' have strictly
   positive coefficients of every even and odd order respectively.
   At a pole of u, delta raises valuation strictly, so an operator
   polynomial in delta with constant coefficients and nonzero
   constant term has trivial kernel. Differentiate the residue once:
   Q must be constant for odd m, affine in u for even m. The scale
   of h (sign and half-angle) is immaterial. No power is expanded. */
static bool power_pole(const Tower *c,E a,E u,E h,int sign,bool inverse,int kind,
                       uint32_t m,E *primitive) {
    Field k={.x=c->x,.radical=c->depth?c:NULL,.algebraic=c->depth!=0};
    if(inverse && sign>0) h=neg(h);
    E q=field_calc(&k,DIV,field_value(&k,a),h);
    if(k.bad) return false;
    E b=m%2?z():field_calc(&k,DIV,field_diff(&k,q),h);
    if(k.bad) return false;
    if(op(m%2?q:b)!=NUM) return true;
    if(sign && m>DF_MAX) *primitive=power_sum(u,sign,inverse,q,b,m);
    if(!sign && inverse && m>DF_MAX && !tangent(kind))
        *primitive=risch_compact_sec(u,kind,q,b,m);
    return false;
}
/* A/(t+B)^n uses w=1/(t+B), t'=h*(t^2+k), k=+/-1.
       w'=-d*w^2+2*h*B*w-h, d=B'+h*(B^2+k).
   Require u and B integral on the smooth affine model. At a finite
   place P, let e=ord_P(x-x(P)). Then ord(h),ord(B'),ord(d)>-e.
   If A/d has a pole, division by d after differentiation increases
   its pole order by e+ord(d)>0. The lower Riccati terms cannot
   cancel this: for a pole Y, Y' dominates h*B*Y and h times every
   earlier coefficient. Inducting down from the highest power shows
   that the residual linear coefficient divided by d still has a
   pole. But a logarithmic derivative has linear coefficient equal
   to an integer multiple of d. No assumption about real zeros is
   needed: the pole of A/d may be at a complex point of the curve. */
static E moving_rate(const Tower *c,E b,E h,int sign,QPoly *v) {
    QPoly q;
    rad_reset(v,c->n);
    if(!rad_read(c,b,false,v,&q) || q.d) return 0;
    E d=add(diff(b,c->x),mul(h,add(power(b,integer(2)),integer(sign))));
    rad_reset(v,c->n);
    if(!rad_read(c,d,false,v,&q)) return 0;
    E y=rad_expression(c,v,&q);
    return y && !isint(y,0)?y:0;
}
/* (1 +/- tanh u)^(-m)=(1+exp(-/+2u))^m/2^m, m>0. A nonzero
   exponential mode must solve dY + lambda*Y*du = A dx in K. When
   u,A are affine integral, Y has no finite pole (dY dominates).
   Without infinity defect and with a unique leading monomial of u,
   pole(u)=w*e/n at each pole of x of order e. Thus the pole order
   of Y there is at most B*e/n, B=wt(A)+n-w, since Y du dominates
   dY. For B<0 this forces Y=0. Otherwise all Y lie in a common
   space of dimension at most B+1 (sum of e equals n).
   If m>B+1, there is a constant linear dependence between B+2
   solutions at distinct nonzero lambdas. Applying the product of
   their delta+lambda operators yields P(delta)(A/Du)=0 with P
   nonzero of degree <=B+1 (evaluate P at each -lambda). As above,
   A/Du must therefore be a polynomial in u of degree <=B. This
   precludes a finite pole or an incompatible weight. Smoothness
   makes the affine monomial basis integral and denominators exact. */
static bool growing(const Tower *c,E a,E h,QPoly *v,uint32_t m) {
    if(c->defect) return false;
    int w=rad_weight(c,v),count=0;
    for(int i=0;i<c->n;i++) if(!qp_zero(v+i) && c->wt[i]+c->n*v[i].d==w)
        count++;
    if(count!=1 || w<=0) return false;
    QPoly q;
    rad_reset(v,c->n);
    if(!rad_read(c,a,false,v,&q) || q.d) return false;
    int b=rad_weight(c,v);
    if(b<0) return false;
    int bound=b+c->n-w;
    if(bound<0) return true;
    if(bound && m<=(uint32_t)bound+1) return false;
    rad_reset(v,c->n);
    if(!rad_read(c,divide(a,h),false,v,&q)) return false;
    int r=rad_weight(c,v);
    return r>=0 && (q.d || r%w || r/w>bound);
}
/* Peel a single wave power along multiplicative paths, including a
   negated product or reciprocal. All remaining factors still have to
   be in the coefficient field before the pole test can succeed. */
static E peel_power(E f,E *p,bool *inverse) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    bool inv=k==POW && op(a)==DIV && isint(left(a),1);
    if(inv) a=right(a);
    if(k==POW && cas_exact_den(b)==1 && (wave(op(a)) ||
       ((op(a)==ADD || op(a)==SUB) &&
        (tangent(op(left(a))) || tangent(op(right(a))))))) {
        if(*p) return 0;
        *p=inv?node(POW,a,b):f;
        *inverse=(num(b)<0)!=inv;
        return one();
    }
    if(k!=NEG && k!=MUL && k!=DIV) return wave(k)?0:f;
    E v=peel_power(a,p,inverse);
    if(!v) return 0;
    if(k==NEG) return v==a?f:neg(v);
    E w=peel_power(b,p,inverse);
    if(!w) return 0;
    if(v==a && w==b) return f;
    if(k==DIV && w!=b) *inverse=!*inverse;
    return binary(k,v,w);
}

/* f(u)^m has m nonzero Laurent frequencies for even m, m+1 for
   odd m. The argument used in growing() needs only m. Over Q(x)
   the same degree bound is deg A+1-deg u. No geometric assumption
   about the real roots of the critical polynomial u' is needed. */
static bool wave_pole(const Tower *c,E a,E u,E h,uint32_t m) {
    if(!c->depth) {
        QFrac *p=scratch_try(sizeof *p);
        if(!p || !qf_read(u,c->x,p) || p->q.d || !p->p.d) return false;
        int w=p->p.d;
        if(!qf_read(a,c->x,p) || p->q.d || qp_zero(&p->p)) return false;
        int bound=p->p.d+1-w;
        if(bound<0) return true;
        if(m<=(uint32_t)bound+1) return false;
        return qf_read(divide(a,h),c->x,p) && (p->q.d || p->p.d%w);
    }
    if(!c->smooth) return false;
    QPoly *v=rad_vector(c->n),q;
    return v && rad_read(c,u,false,v,&q) && !q.d && growing(c,a,h,v,m);
}

static bool high(const Tower *c,E f,E u,E h,int sign,E *primitive) {
    E p=0;
    bool reciprocal=false;
    E a=peel_power(f,&p,&reciprocal);
    if(!a || !p) return false;
    int n=num(right(p)),kind=op(left(p));
    if(!n) return false;
    E b=0;
    if(reciprocal && sign && (kind==ADD || kind==SUB)) {
        E l=left(left(p)),r=right(left(p));
        if(tangent(op(l))) b=kind==SUB?neg(r):r;
        else if(tangent(op(r))) b=kind==SUB?neg(l):l;
        else return false;
    } else if(!wave(kind)) return false;
    uint32_t m=n<0?0u-(uint32_t)n:(uint32_t)n;
    if(!tangent(kind) && wave(kind) && !reciprocal) {
        if(m<=DF_MAX || sign) return false;
        E angle=left(left(p)),rate=mul(h,integer(kind>=SINH?-2:2));
        int mem=scratch_mark(),base=mark();
        /* A constant translation changes only the nonzero
           multipliers of the Laurent coefficients. */
        E pi=cas_pi();
        E r=depends(angle,pi)?subst(angle,pi,z()):angle;
        bool bad=wave_pole(c,a,r,rate,m);
        scratch_release(mem);
        rewind_pool(base);
        if(!bad) *primitive=risch_compact_wave(c,angle,rate,a,kind,m);
        return bad;
    }
    if(!c->depth && m<=DF_MAX) return false;
    if(!b) {
        int base=mark(),mem=scratch_mark();
        E angle=sign?u:left(left(p));
        E rate=sign?h:mul(h,integer(kind>=SINH?-2:2));
        bool bad=power_pole(c,a,angle,rate,sign,reciprocal,kind,m,primitive);
        if(!*primitive) rewind_pool(base);
        scratch_release(mem);
        if(bad || *primitive) return bad;
        /* A large tower norm can exhaust the coefficient degree
           bound during differentiation. A finite pole of A/h
           with u integral already rules out an affine function. */
    }
    if(b && sign<0 && (isint(b,1) || isint(b,-1)) && m>DF_MAX) {
        int pool=mark(),work=scratch_mark();
        E factor=kind==SUB && tangent(op(right(left(p)))) && (m%2)?neg(a):a;
        *primitive=risch_compact_modes(c,u,h,factor,num(b),m);
        scratch_release(work);
        if(*primitive) return false;
        rewind_pool(pool);
    }
    if(!c->smooth) return false;
    int mem=scratch_mark(),base=mark();
    QPoly *v=rad_vector(c->n),q;
    bool ok=v && rad_read(c,u,false,v,&q) && !q.d;
    if(ok && b && sign<0 && (isint(b,1) || isint(b,-1))) ok=growing(c,a,h,v,m);
    else if(ok) {
        if(b) h=moving_rate(c,b,h,sign,v);
        rad_reset(v,c->n);
        ok=h && rad_read(c,divide(a,h),false,v,&q) && q.d;
    }
    scratch_release(mem);
    rewind_pool(base);
    return ok;
}
/* Synthetic division by t-a. Zero input is a valid quotient. */
static E remove_linear(Field *k,Poly *p,E a) {
    E r=p->c[p->d];
    if(!p->d) { p->c[0]=z(); return r; }
    for(int i=p->d;i>0;i--) {
        E c=p->c[i-1];
        p->c[i-1]=r;
        r=field_calc(k,ADD,c,field_calc(k,MUL,a,r));
    }
    p->d--;
    return r;
}
/* A single special pole v=t+e, e=+/-1, has Dv=h*v*(v-2e).
   Trial primitive sum A_j/v^j has coefficient
       D A_j + 2 e j h A_j - (j+1) h A_(j+1)
   at v^-j. Try A_0=0 and determine the rest upwards. A nonzero
   final residual is inconclusive: the constant part was a choice.
   Do not propagate the temporary field's arithmetic failures. */
static E special(Field k,const Poly *r,int m,E tail,int sign) {
    Poly *p=scratch_try(sizeof *p);
    E *b=scratch_try((m+1)*sizeof *b);
    if(!p || !b) return 0;
    *p=*r;
    E e=integer(sign),v=add(k.t,e);
    for(int i=0;i<m;i++)
        if(!isint(remove_linear(&k,p,e),0) || k.bad) return 0;
    b[0]=tail;
    for(int i=m;i>0;i--) b[i]=remove_linear(&k,p,neg(e));
    if(k.bad || p->d || !isint(p->c[0],0)) return 0;
    E y=z(),a=z();
    for(int j=0;j<=m;j++) {
        E c=field_calc(&k,MUL,integer(2*sign*j),field_calc(&k,MUL,k.h,a));
        c=field_calc(&k,SUB,field_calc(&k,ADD,field_diff(&k,a),c),b[j]);
        if(k.bad) return 0;
        if(j==m) return isint(c,0)?y:0;
        E n=integer(j+1);
        a=field_calc(&k,DIV,c,field_calc(&k,MUL,n,k.h));
        if(k.bad) return 0;
        if(!isint(a,0)) y=add(y,divide(a,power(v,n)));
    }
    return 0;
}
/* The algebraic angles u and v must both be nonconstant. For real
   branches no nontrivial integer multiple of i*u plus a multiple of v
   is constant. Thus their exponentials are algebraically independent
   over the complexified radical field: a shortest linear relation among
   distinct exponential monomials, differentiated after normalization,
   would give an algebraic logarithmic derivative equal to the derivative
   of a nonconstant algebraic function. This is impossible at a pole.

   In particular either tangent may be adjoined last. Its coefficient
   field is rational in the other tangent, still with constant field Q.
   A normal pole obstruction there is valid for the entire integrand. */
static bool prepare(Chart *s) {
    E u=s->step?mul(s->step,s->base):s->half?divide(s->u,integer(2)):s->u;
    Field k={.x=s->c->x};
    if(s->c->depth) { k.algebraic=true; k.radical=s->c; }
    /* A constant phase translates a generator by a nonzero
       exponential factor. Remove it only for differentiation,
       never for the displayed primitive or to merge angles. */
    E v=field_value(&k,s->shifted?subst(u,cas_pi(),z()):u);
    E h=field_diff(&k,v);
    if(k.bad || isint(h,0)) return false;
    s->angle=u;
    s->h=s->hyper?neg(h):h;
    return true;
}
/* For two circular (or two hyperbolic) charts the real/imaginary
   argument alone no longer applies. Require Du/Dv to be nonconstant
   in the certified field. Thus no integer combination of u and v is
   constant, and the shortest-relation argument above still applies.
   In particular at tan(u)=infinity the coefficient tan(v)/Du cannot
   be constant, unless other terms cancel it in the full reduction.
   Neither distinct syntax nor a nonconstant u/v suffices: translations
   have proportional derivatives and may satisfy addition identities. */
static E frequency_ratio(const Chart *s) {
    Field k={.x=s->c->x};
    if(s->c->depth) { k.algebraic=true; k.radical=s->c; }
    E r=field_calc(&k,DIV,s->other->h,s->h);
    return k.bad?0:r;
}
static E back(const Chart *s,E y) {
    return subst(y,s->t,unary(s->hyper?TANH:TAN,s->angle));
}
/* S=t^2+1 or t^2-1. A proper remainder N(t)/S^m with no
   normal poles is a finite trigonometric/hyperbolic polynomial. */
static E finite_sum(const Chart *s,const Poly *p,int m,E y) {
    E u=s->angle;
    E si=unary(s->hyper?SINH:SIN,u),co=unary(s->hyper?COSH:COS,u);
    for(int j=0;j<=p->d;j++) if(!isint(p->c[j],0)) {
        E c=p->c[j];
        if(s->hyper && m%2) c=neg(c);
        y=cas_add_mul(y,c,mul(cas_pow_int(si,j),power(co,integer(2*m-j))));
    }
    return y;
}
/* This coefficient multiplies a nonconstant upper mode. Do NOT
   integrate it separately or reuse a negative answer from reducing
   it. Accept only an exact conversion to a finite lower spectrum. */
static E spectral(const Chart *s,Field k,E v) {
    if(!depends(v,k.t)) return v;
    int mem=scratch_mark(),saved=mark(),m;
    bool ignored=false;
    Poly *p=scratch_try(2*sizeof *p);
    E y=p?field_tangent_parts(&k,v,p,p+1,&m,&ignored):0;
    if(y && !k.bad && isint(y,0) && !p->d)
        y=m?finite_sum(s,p+1,m,p->c[0]):p->c[0];
    else y=0;
    scratch_release(mem);
    return retain_expr(saved,y);
}
/* Keep the exact lower-field term separate until it too has been
   reduced, and collect all finite contributions before testing them. */
static E reduce(const Chart *s,Field *k,E g,E *rest,E *modes,bool *proved) {
    Poly *p=scratch_try(2*sizeof *p);
    if(!p) return 0;
    int m;
    E u=s->angle;
    E y=field_tangent_parts(k,g,p,p+1,&m,proved);
    if(!y || k->bad) return 0;
    E a=polynomial(k,u,p,proved);
    if(!a || k->bad) return 0;
    y=back(s,add(y,a));
    E tail=p->c[0];
    bool upper=!k->algebraic && k->lower;
    if(m && s->hyper && !upper) {
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        for(int sign=1;sign>=-1;sign-=2) {
            E v=special(*k,p+1,m,tail,sign);
            scratch_release(mem);
            if(v) { *rest=z(); return add(y,back(s,v)); }
            rewind_pool(saved);
        }
    }
    if(m) {
        if(upper) for(int i=0;i<=p[1].d;i++) {
            E v=spectral(s->other,*k->lower,p[1].c[i]);
            if(!v) return 0;
            p[1].c[i]=v;
        }
        *modes=finite_sum(s,p+1,m,*modes);
    }
    *rest=tail;
    return y;
}
/* If every coefficient of the reduced spectrum contains Du, pull
   the entire remainder back to the common phase. Keep the derivative
   outside; only constant quotients in the algebraic field qualify. */
static bool waves(E f) {
    tick();
    int k=op(f);
    if(wave(k)) return true;
    return k>=ADD && k<=NEG && (waves(left(f)) || (right(f) && waves(right(f))));
}
static E lift(Field *k,E f,E u,E t,E du) {
    tick();
    if(!waves(f)) {
        E c=field_calc(k,DIV,f,du);
        return !k->bad && op(c)==NUM?c:0;
    }
    CasView view_f=cas_view(f);
    int kind=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(kind==ADD || kind==SUB || kind==NEG) {
        E l=lift(k,a,u,t,du);
        if(!l || kind==NEG) return l?neg(l):0;
        E r=lift(k,b,u,t,du);
        return r?binary(kind,l,r):0;
    }
    if(kind==MUL) {
        for(int j=0;j<2;j++) {
            E z=subst(j?a:b,u,t);
            if(depends(z,k->x)) continue;
            E r=lift(k,j?b:a,u,t,du);
            return r?mul(z,r):0;
        }
    }
    return 0;
}
static E order(const Chart *s,E g,bool *proved) {
    const Chart *b=s->other->u?s->other:s;
    E x=s->c->x,y=z(),modes=z();
    Field k={.x=x,.t=b->t,.h=b->h,.tangent=b->hyper?-1:1};
    if(b->c->depth) { k.algebraic=true; k.radical=b->c; }
    int mem=scratch_mark();
    if(s!=b) {
        Field top={.x=x,.t=s->t,.h=s->h,.lower=&k,.tangent=s->hyper?-1:1};
        y=reduce(s,&top,g,&g,&modes,proved);
        scratch_release(mem);
        if(top.bad || k.bad) { *proved=false; return 0; }
        if(!y) return 0;
        y=back(b,y);
    }
    if(!isint(g,0)) {
        E a=reduce(b,&k,g,&g,&modes,proved);
        scratch_release(mem);
        if(k.bad) { *proved=false; return 0; }
        if(!a) return 0;
        y=add(y,a);
    }
    g=add(g,modes);
    if(isint(g,0)) return y;
    /* f=Dy+g exactly. All removed terms have explicit elementary
       primitives, so a certified obstruction in g also obstructs f. */
    E a=risch_plain(g,x,proved);
    if(!a && !*proved && k.algebraic && s!=b && s->angle==b->angle) {
        E t=var('W'),u=s->angle;
        E v=lift(&k,g,u,t,b->hyper?neg(k.h):k.h);
        bool ignored=false;
        E p=v?risch_plain(v,t,&ignored):0;
        if(p) a=subst(p,t,u);
    }
    return a?add(y,a):0;
}
/* An open interval anywhere on the real curve does not suffice on a
   specified half-line or inside a piece. Strict rational witnesses only:
   an exhausted search says nothing about emptiness. A nonzero element
   of K(t) cannot vanish throughout this branch, so isolated poles of
   the integrand itself do not invalidate the open-interval witness. */
extern bool risch_interior(E,E,E);
static bool branch(const Tower *c,E lo,E hi) {
    if(!lo && !hi) return rad_branch(c);
    int saved=mark();
    for(int j=0;j<36;j++) {
        E t=j==0 && lo && hi?divide(add(lo,hi),integer(2)):
            j==1 && lo?add(lo,one()):j==2 && hi?sub(hi,one()):
            j<20?rat(j%2?1+j/2:-j/2,4):integer(j%2?j-18:18-j);
        bool ok=risch_interior(t,lo,hi) && rad_branch_at(c,t);
        rewind_pool(saved);
        if(ok) return true;
    }
    return false;
}
/* A sum of univariate tangent polynomials needs no common chart.
   Collect the algebraic part while extracting terms. Products across
   different polynomials and divisors containing waves are excluded. */
typedef struct Term {
    struct Term *next;
    E u,a,h,scale,turn;
    uint8_t kind,degree;
} Term;

/* Split only literal Q-linear occurrences of pi. The remaining
   algebraic part must still pass the ordinary tower checks. */
static E pi_shift(E f,E pi) {
    if(f==pi) return one();
    if(!depends(f,pi)) return z();
    E a=left(f),b=right(f),r=0;
    int k=op(f);
    if(k==ADD || k==SUB) {
        a=pi_shift(a,pi); b=pi_shift(b,pi);
        if(a && b) r=binary(k,a,b);
    } else if(k==NEG) {
        a=pi_shift(a,pi);
        if(a) r=neg(a);
    } else if(k==MUL || k==DIV) {
        if(k==MUL && op(a)==NUM) { E t=a; a=b; b=t; }
        if(op(b)==NUM && !isint(b,0) && (a=pi_shift(a,pi))) r=binary(k,a,b);
    }
    return r && op(r)==NUM?r:0;
}

/* Shared exact quarter-turn extraction for exponential charts. */
E risch_quarter_turn(E f,E pi) {
    E a=pi_shift(f,pi);
    return a?mul(a,integer(2)):0;
}

/* Detect identically vanishing denominators in a translated phase.
   Comparing the same pi-free expression (possibly negated) is
   essential: identical derivatives would still permit a translation.
   tan u +/- tan v vanishes iff u +/- v is an integer multiple of pi;
   tan u tan v +/- 1 vanishes for a half turn of u -/+ v. */
bool risch_tangent_zero(E f) {
    int k=op(f);
    if(k!=ADD && k!=SUB) return false;
    E a=left(f),b=right(f),pi=cas_pi();
    bool product=false,plus=k==ADD;
    if(isint(a,1) || isint(b,1)) {
        E pair=isint(a,1)?b:a;
        if(op(pair)!=MUL) return false;
        product=true; plus=!plus;
        a=left(pair); b=right(pair);
    }
    if(op(a)!=TAN || op(b)!=TAN) return false;
    E u=left(a),v=left(b),i=pi_shift(u,pi),j=pi_shift(v,pi);
    if(!i || !j) return false;
    E r=plus?add(i,j):sub(i,j);
    if(op(r)!=NUM || den(r)!=(product?2:1)) return false;
    E p=subst(u,pi,z()),q=subst(v,pi,z());
    return p==(plus?neg(q):q);
}

static E separate(Tower *c,E f,Term **list) {
    tick();
    int k=op(f);
    E a=left(f),b=right(f),t=k==POW?a:f;
    if(tangent(op(t))) {
        if(k==POW && (cas_exact_den(b)!=1 || num(b)<1 || num(b)>DF_MAX))
            return 0;
        E u=left(t),pi=cas_pi(),turn=0;
        if(op(t)==TAN && depends(u,pi)) {
            turn=pi_shift(u,pi);
            if(!turn) return 0;
            u=subst(u,pi,z());
        }
        if(!rad_discover(c,u)) return 0;
        Term *r=scratch_try(sizeof *r);
        if(!r) return 0;
        *r=(Term){*list,u,one(),0,0,turn,op(t),k==POW?num(b):1};
        *list=r;
        return z();
    }
    if(k!=ADD && k!=SUB && k!=MUL && k!=DIV && k!=NEG)
        return rad_discover(c,f)?f:0;
    Term *end=*list;
    E p=separate(c,a,list);
    if(!p) return 0;
    Term *mid=*list;
    E q=b?separate(c,b,list):0;
    if(b && !q) return 0;
    if(end==*list) return f;
    if(k==MUL || k==DIV) {
        if(mid!=*list && (mid!=end || k==DIV)) return 0;
        for(Term *r=*list;r!=end;r=r->next)
            r->a=node(k,r->a,mid==end?p:q);
    } else if(k!=ADD) {
        Term *stop=k==NEG?end:mid;
        for(Term *r=*list;r!=stop;r=r->next) r->a=neg(r->a);
    }
    return node(k,p,q);
}

/* tan(u_i + b_i*pi) has poles u_i/pi = 1/2-b_i + Z.
   Shared divisors require u_j=(p/q)u_i with p/q reduced. Indeed,
   nonparallel characters have no common divisor (see below), and
   an extra algebraic constant would have to be a rational multiple
   of pi, hence zero. The congruence below then selects one class
   modulo q, or none. This works also for negative p. */
static E overlap(E r,const Term *i,const Term *j) {
    if(op(r)!=NUM) return z();
    E a=mul(integer(num(r)),i->turn),b=mul(integer(den(r)),j->turn);
    if(op(a)!=NUM || op(b)!=NUM) return 0;
    E d=sub(a,b);
    return op(d)!=NUM?0:den(d)==1?rat(1,den(r)):z();
}

/* Let M be the 0/1 incidence matrix of polar components against
   angles. No high-frequency expansion: overlap is M^T M with each
   row divided by its diagonal entry. Its kernel equals ker M over Q
   and hence over K. For the linear residues R, GR must be constant
   by Liouville. Conversely solve Gc=GR over Q. Then M(R-c)=0.
   The remaining sum in each direction has no poles, even at 0 and
   infinity in its exponential coordinate. Its values there are
   opposite, so the constant remainder vanishes. */
static E periodic(Field *k,Term *list,E *rest,bool *proved) {
    E y=z(),pi=cas_pi();
    int n=0;
    for(Term *r=list;r;r=r->next) if(r->kind==TAN) {
        n++;
        r->turn=sub(rat(1,2),r->turn?r->turn:z());
        if(op(r->turn)!=NUM) return 0;
    }
    if(!n || (size_t)n>scratch_available()/sizeof(E)/(n+2)/2) return 0;
    E *g=scratch_try(n*(n+2)*sizeof(E));
    if(!g) return 0;
    /* The same matrix detects a zero sum of sec^2 terms. In each
       direction the leading coefficient is A/frequency^2 up to a
       common factor. There is no simple pole in the local angle,
       and sec^2 vanishes at both ends of the torus. This avoids
       differentiating a large algebraic expression that cancels. */
    bool cancel=true;
    E *row=g,*solution=g+n*(n+1);
    for(Term *r=list;r;r=r->next) if(r->kind==TAN) {
        E test=z();
        Field trial=*k;
        for(Term *t=list;t;t=t->next) if(t->kind==TAN) {
            E q=field_calc(k,DIV,t->u,r->u);
            E d=overlap(q,r,t);
            if(k->bad || !d) return 0;
            *row++=d;
            if(cancel && t->degree==2 && !isint(d,0)) {
                E w=field_calc(&trial,DIV,d,field_calc(&trial,MUL,q,q));
                test=field_calc(&trial,ADD,test,field_calc(&trial,MUL,w,t->a));
            }
        }
        if(trial.bad || !isint(test,0)) cancel=false;
        row++;
    }
    for(Term *r=list;r;r=r->next) if(r->kind==TAN) {
        /* Keep the full angle even for cancelled powers. The singular
           Gram system may select their columns as logarithm pivots. */
        r->u=cas_add_mul(r->u,sub(rat(1,2),r->turn),pi);
        if(cancel && r->degree==2) {
            *rest=field_calc(k,SUB,*rest,r->a);
            r->a=z();
            continue;
        }
        E h=r->degree==1?r->h:field_calc(k,MUL,r->h,r->scale);
        if(k->bad || isint(h,0)) return 0;
        /* Remove higher powers before testing residues, since even
           a nonconstant one can cancel across different frequencies. */
        E a=r->a,b=z();
        for(int d=r->degree;d>=2;d--) {
            E v=field_calc(k,DIV,a,field_calc(k,MUL,h,integer(d-1)));
            E next=field_calc(k,SUB,b,field_diff(k,v));
            if(k->bad) return 0;
            y=cas_add_mul(y,v,power(unary(TAN,r->u),integer(d-1)));
            b=neg(a); a=next;
        }
        *rest=field_calc(k,ADD,*rest,b);
        r->a=field_calc(k,DIV,a,h);
        if(r->degree==1) r->a=field_calc(k,DIV,r->a,r->scale);
        if(k->bad) return 0;
    }
    row=g;
    for(Term *r=list;r;r=r->next) if(r->kind==TAN) {
        E rhs=z();
        for(Term *t=list;t;t=t->next) if(t->kind==TAN) {
            E d=*row++;
            rhs=field_calc(k,ADD,rhs,field_calc(k,MUL,d,t->a));
            if(k->bad) return 0;
        }
        if(op(rhs)!=NUM) { *proved=true; return 0; }
        *row++=rhs;
    }
    if(exact_solve(g,n,n,solution)!=1) return 0;
    for(Term *r=list;r;r=r->next) if(r->kind==TAN) {
        E a=*solution++;
        if(!isint(a,0))
            y=cas_sub_mul(y,a,cas_log_abs(unary(COS,r->u)));
        r->kind=0;
    }
    return y;
}

/* Why may polynomial() certify a nonconstant residue for one angle?
   Work over C, adjoining exponentials of a Z-basis of the lattice
   generated modulo constants by 2iu (tan) and 2v (tanh). They are
   algebraically independent: differentiating a minimal relation
   would make a nonconstant algebraic differential dF a logarithmic
   derivative, impossible at a pole of F.

   Each remaining simple pole lies on a binomial divisor of this
   torus. Nonparallel lattice vectors have no common component.
   In each rational direction orient the angles by oddness, writing
   them n*U+b for n positive integers and rational b (geometric
   integrality). Real and imaginary directions are separate. Of
   terms with nonconstant residue take one of maximal n. Its normal
   pole U=(P/2-b)/n, P=pi or i*pi, cannot be shared with m*U+c:
   comparing the rational and P parts forces m/n odd and c=m*b/n.
   For m<=n this is exactly the same angle. Hence, after merging
   equal and opposite angles in the field, a nonconstant residue
   survives. Terms with constant residue can first be integrated
   out and do not affect this argument. */
static E projected(E f,E x,E lo,E hi,bool *proved) {
    Tower *c=scratch_try(sizeof *c);
    if(!c) return 0;
    c->x=x;
    Term *list=NULL;
    E rest=separate(c,f,&list);
    if(!rest || !list || (!list->next && !list->turn)) return 0;
    Field k={.x=x};
    if(c->depth) {
        if(!rad_build(c) || !rad_integral(c) || !branch(c,lo,hi)) return 0;
        k.algebraic=true;
        k.radical=c;
    }
    rest=field_value(&k,rest);
    bool shifts=false;
    for(Term *r=list;r;r=r->next) {
        if(r->turn) shifts=true;
        r->u=field_value(&k,r->u);
        r->a=field_value(&k,r->a);
        /* For linear terms a rational frequency scales the primitive,
           not the obstruction. Avoid differentiating a huge numerator.
           The actual phase, including the offset, is still used below. */
        E v=r->u,b;
        if((op(v)==ADD || op(v)==SUB) && op(right(v))==NUM) v=left(v);
        else if(op(v)==ADD && op(left(v))==NUM) v=right(v);
        r->scale=cas_frequency727(v,false,&b);
        if(!r->scale) return 0;
        r->h=field_diff(&k,b);
        if(k.bad || isint(r->h,0)) return 0;
    }
    Poly *p=scratch_try(sizeof *p);
    if(!p) return 0;
    E y=shifts?periodic(&k,list,&rest,proved):z();
    if(!y) return 0;
    for(Term *r=list;r;r=r->next) if(r->kind) {
        p->d=0; p->c[0]=z();
        for(Term *t=r;t;t=t->next) if(t->kind==r->kind) {
            bool opposite=!isint(field_calc(&k,SUB,r->u,t->u),0);
            if(opposite && !isint(field_calc(&k,ADD,r->u,t->u),0)) continue;
            if(k.bad) return 0;
            int d=t->degree;
            while(p->d<d) p->c[++p->d]=z();
            p->c[d]=field_calc(&k,opposite && d%2?SUB:ADD,p->c[d],t->a);
            if(t!=r) t->kind=0;
        }
        if(k.bad) return 0;
        k.t=unary(r->kind,r->u);
        k.tangent=r->kind==TAN?1:-1;
        k.h=k.tangent>0?r->h:neg(r->h);
        if(p->d>1) k.h=field_calc(&k,MUL,k.h,r->scale);
        if(k.bad) return 0;
        if(k.algebraic && p->d>1) {
            /* A single power may have a short pole certificate even
               when Hermite reduction exceeds the degree budget. Only
               attempt it after merging the entire signed phase. */
            int j=p->d-1;
            while(j && isint(p->c[j],0)) j--;
            if(!j && !isint(p->c[p->d],0)) {
                E g=node(MUL,p->c[p->d],node(POW,k.t,integer(p->d))),ignored=0;
                if(high(c,g,r->u,k.h,k.tangent,&ignored)) {
                    *proved=true;
                    return 0;
                }
            }
        }
        E v=polynomial(&k,r->u,p,proved);
        if(!v || k.bad) return 0;
        y=add(y,p->d>1?v:divide(v,r->scale));
        rest=field_calc(&k,ADD,rest,p->c[0]);
        if(k.bad) return 0;
    }
    if(isint(rest,0)) return y;
    E a=risch_plain(rest,x,proved);
    return a?add(y,a):0;
}

/* Replace both formal tangent variables simultaneously. Keep raw
   quotients: a dependent pair may make a denominator identically zero. */
static E bind(const Chart *s,E f,E v,E w) {
    tick();
    if(f==s->t) return v;
    if(f==s->other->t) return w;
    int k=op(f);
    if(k<ADD || k>NEG) return f;
    E a=bind(s,left(f),v,w),b=right(f)?bind(s,right(f),v,w):0;
    return node(k,a,b);
}
/* Extract exactly one copy of each chart variable in the numerator.
   Sums, nonlinear terms and all other occurrences are excluded. */
static E amplitude(const Chart *s,E f,unsigned *mask) {
    tick();
    unsigned bit=f==s->t?1:f==s->other->t?2:0;
    if(bit) {
        if(*mask&bit) return 0;
        *mask|=bit;
        return one();
    }
    int k=op(f);
    if(k!=MUL && k!=DIV && k!=NEG)
        return depends(f,s->t)||depends(f,s->other->t)?0:f;
    E a=amplitude(s,left(f),mask);
    if(!a) return 0;
    if(k==NEG) return neg(a);
    unsigned before=*mask;
    E b=amplitude(s,right(f),mask);
    if(!b || (k==DIV && before!=*mask)) return 0;
    return node(k,a,b);
}

/* V=qU+C, C=b+c*pi with b,c rational. Quarter turns give a
   rational Mobius map over the original coefficient field, so the
   ENTIRE integrand may be reduced in the chart for U/den(q). */
static E parallel(Chart *s,E g,E q,bool *proved) {
    Field k={.x=s->c->x};
    if(s->c->depth) { k.algebraic=true; k.radical=s->c; }
    E pi=cas_pi(),u=s->angle,v=s->other->angle;
    E i=pi_shift(u,pi),j=pi_shift(v,pi);
    if(!i || !j) return 0;
    E c=cas_sub_mul(j,q,i);
    E b=field_value(&k,sub(subst(v,pi,z()),mul(q,subst(u,pi,z()))));
    if(k.bad || op(b)!=NUM || op(c)!=NUM || !num(q)) return 0;
    int fun=s->hyper?TANH:TAN;
    if(isint(b,0) && (s->hyper?isint(c,0):4%den(c)==0)) {
        E d=integer(den(q));
        E t=multiple_ratio(s,fun,d),w=multiple_ratio(s,fun,integer(num(q)));
        if(!t || !w) return 0;
        unsigned r=((unsigned)num(c)*(4/den(c)))&3;
        if(r==2) w=divide(integer(-1),w);
        else if(r) {
            E a=integer(r==1?1:-1);
            w=divide(add(w,a),sub(one(),mul(w,a)));
        }
        E f=bind(s,g,t,w);
        s->angle=divide(u,d);
        s->h=field_calc(&k,DIV,s->h,d);
        s->other->u=0;
        if(k.bad) return 0;
        E y=order(s,f,proved);
        /* For an odd quarter turn and q=+/-1 the poles are disjoint.
           If the common-chart norm was too large, the direct product
           formula below uses the original angle and rate (d=1). */
        if(y || *proved || !(r%2) || (!isint(q,1) && !isint(q,-1))) return y;
    }
    /* For A*tan(U)*tan(V) one of U=pi/2 or U=3pi/2 must give
       a nonzero regular second factor: otherwise both V values
       are half-integral multiples of pi, forcing b=0, 2q and
       4c integral (an odd quarter turn and q=+/-1 also exclude
       coincidence directly). In the hyperbolic case the nonzero real shift
       excludes all zeros and poles at a purely imaginary pole of U.
       Thus A/DU must be constant. For q=+/-1 the difference of
       the two log-cosine derivatives gives an explicit primitive. */
    unsigned mask=0;
    E a=amplitude(s,g,&mask);
    if(!a || mask!=3) return 0;
    E h=field_calc(&k,DIV,field_value(&k,a),s->h);
    if(k.bad) return 0;
    if(op(h)!=NUM) { *proved=true; return 0; }
    if(!isint(q,1) && !isint(q,-1)) return 0;
    E l=s->hyper?unary(COSH,v):unary(ABS,unary(COS,u));
    E r=s->hyper?unary(COSH,u):unary(ABS,unary(COS,v));
    E delta=sub(unary(LOG,l),unary(LOG,r));
    E factor=unary(fun,cas_add_mul(b,c,pi));
    return mul(h,sub(divide(delta,factor),mul(q,u)));
}

E risch_algebraic_tangent(E f,E x,E lo,E hi,bool *proved) {
    extern E risch_tan_weights(E);
    f=risch_tan_weights(f);
    CasCheckpoint check_base=cas_checkpoint();
    int base=check_base.pool,start=check_base.mem;
    Chart *s=scratch_try(2*sizeof *s);
    Tower *c=scratch_try(sizeof *c);
    if(!s || !c) return 0;
    /* scratch_try returns zero-filled storage. */
    c->x=x;
    for(int i=0;i<2;i++) {
        s[i].c=c; s[i].other=s+1-i;
        s[i].t=var(i?'%':'!');
        if(x==s[i].t) return 0;
    }
    if(!scan(s,f,false)) {
        if(!s->u) return 0;
        goto retry;
    }
    bool entire=!s->pole && !s[1].pole;
    if(entire && (!s->large || s[1].u || s->step)) return 0;
    bool pair=s[1].u && s->hyper==s[1].hyper;
    bool translated=s->shifted && !s[1].u;
    if(translated && (!s->large || s->step)) goto retry;
    if(!translated && (pair || s->shifted || s[1].shifted)) {
        /* Preserve the sparse sum path before trying a product chart. */
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        E v=projected(f,x,lo,hi,proved);
        if(v || *proved) return v;
        cas_rewind(mem,saved);
    }
    if(c->depth) {
        if(!rad_build(c) || !rad_integral(c) || !branch(c,lo,hi)) return 0;
    } else if(!s[1].u && s->step) goto retry;
    if(!prepare(s) || (s[1].u && !prepare(s+1))) return 0;

    E y=0;
    if(!s[1].u && !s->step &&
       high(c,f,s->angle,s->h,s->half?0:s->hyper?-1:1,&y)) { *proved=true; return 0; }
    if(!y && s->large && !s[1].u && !s->step && !s->half) {
        extern E risch_tan_sums(const Tower *,E,E,E,int,bool *);
        y=risch_tan_sums(c,f,s->angle,s->h,s->hyper?-1:1,proved);
        if(*proved) return 0;
    }
    if(translated && !y) goto retry;
    if(y || entire || (!c->depth && !s[1].u)) return y;
    E g=chart(s,f);
    if(!g && pair) return 0;
    if(!g) goto retry;
    if(pair) {
        E q=frequency_ratio(s);
        if(!q) return 0;
        if(op(q)==NUM) return parallel(s,g,q,proved);
    }
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    if(!s->pole) s=s->other;
    y=order(s,g,proved);
    if(!y && !*proved && s->other->u) {
        cas_rewind(mem,saved);
        y=order(s->other,g,proved);
    }
    if(y || *proved || pair || (!s->step && !s->other->step)) return y;
retry:
    cas_rewind(start,base);
    return projected(f,x,lo,hi,proved);
}
