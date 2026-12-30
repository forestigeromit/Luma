/* Truncated Laurent series in h = x - point. Entries c[0..n-1] start
   at h^lo. An empty jet means O(h^lo), never an exact zero. Cancellation
   can consume precision, so retry with more terms before giving up. */
#include "qfield.h"
extern E cas_limcoeff629(E,bool);
extern int rational_factor(const E *coef,int degree,E *out);

typedef struct { int lo,n; E c[]; } Jet;
typedef struct { E x,point; int terms; bool real_axis; bool *nonanalytic; int *stride; char *exception; } Expansion;

/* Sizes are limited by the shared scratch allocator, not by a fixed
   coefficient array. Check arithmetic before allocating on 32-bit SH. */
static Jet *jet(int n) {
    if(n<0 || (size_t)n>(SIZE_MAX-sizeof(Jet))/sizeof(E))
        fail("Workspace limit");
    return scratch(sizeof(Jet)+(size_t)n*sizeof(E));
}
static void copy_jet(Jet *dst,const Jet *src) {
    memcpy(dst,src,sizeof(Jet)+(size_t)src->n*sizeof(E));
}
static int exponent(int64_t n) {
    if(n< -INT32_MAX || n>INT32_MAX) fail("Exponent range");
    return (int)n;
}

static E zero(void) { return integer(0); }
static E one(void) { return integer(1); }
static int min(int a,int b) { return a<b?a:b; }
static bool empty(E e) { return isint(e,0) || (op(e)==REAL && scalar(e)==0); }
static bool whole(E e) { return cas_exact_den(e)==1; }
static bool rational(E e) { return op(e)==NUM || op(e)==WIDE; }

/* Normalize Gaussian rational coefficients before testing for a zero.
   Otherwise even (1+i)^2 - 2*i can hide the leading term of a pole. */
static bool gaussian(E e,E *a,E *b) {
    if(rational(e)) { *a=e; *b=zero(); return true; }
    if(op(e)==IMAG) { *a=zero(); *b=one(); return true; }
    if(op(e)==NEG && gaussian(left(e),a,b)) {
        *a=neg(*a); *b=neg(*b); return true;
    }
    if(op(e)==MUL && rational(left(e)) && op(right(e))==IMAG) {
        *a=zero(); *b=left(e); return true;
    }
    if(op(e)==ADD || op(e)==SUB) {
        tick();
        E x,y;
        if(!gaussian(left(e),a,b) || !gaussian(right(e),&x,&y)) return false;
        *a=binary(op(e),*a,x); *b=binary(op(e),*b,y);
        return true;
    }
    return false;
}
/* Reuse the exact Gaussian decomposition for complex oscillatory
   limits. A real nonzero divisor cannot change which parts vanish. */
bool limit_imaginary621(E e,bool *rotates) {
    if(op(e)==DIV && op(right(e))==NUM && num(right(e))) e=left(e);
    E a,b;
    if(!gaussian(e,&a,&b) || !rational(a) || !rational(b) || empty(b)) return false;
    *rotates=!empty(a);
    return true;
}
static E coeff(int k,E u,E v) {
    E a,b,c,d,x,y;
    if((rational(u) && rational(v)) || !gaussian(u,&a,&b) || !gaussian(v,&c,&d)) {
        E w=binary(k,u,v);
        if((k==MUL || k==DIV) && op(w)==REAL && empty(w) && !empty(u) && !empty(v))
            fail("Series underflow");
        return w;
    }
    if(k==ADD || k==SUB) {
        x=binary(k,a,c); y=binary(k,b,d);
    } else {
        E s=one();
        if(k==DIV) { s=add(mul(c,c),mul(d,d)); d=neg(d); }
        x=divide(sub(mul(a,c),mul(b,d)),s);
        y=divide(add(mul(a,d),mul(b,c)),s);
    }
    return empty(y)?x:cas_add_mul(x,y,node(IMAG,0,0));
}
/* Keep division by i and its real multiples in rectangular form. */
static E quotient(E a,E b) {
    if(empty(a)) return zero();
    if(op(b)==NEG) return neg(quotient(a,left(b)));
    if(op(b)==IMAG) return neg(coeff(MUL,a,b));
    if(op(b)==MUL && op(right(b))==IMAG && op(left(b))==NUM)
        return coeff(MUL,neg(divide(one(),left(b))),coeff(MUL,a,right(b)));
    if(op(b)==NUM && !isint(b,1) && !rational(a))
        return coeff(MUL,divide(one(),b),a);
    if(op(b)==POW && op(left(b))==LOG && whole(right(b)) && cas_strict_sign(left(b)))
        return coeff(MUL,a,power(b,integer(-1)));
    return coeff(DIV,a,b);
}

/* Exact imaginary arguments such as 2*pi*i must be recognized before
   dividing by exp(z)-1 or sinh(z). */
static E angle(E z) {
    if(op(z)==IMAG) return one();
    if(op(z)==NEG) { E t=angle(left(z)); return t?neg(t):0; }
    if(op(z)==MUL || op(z)==DIV) {
        E a=left(z),b=right(z);
        if(isfinite(numeric(b,0,0))) {
            E t=angle(a);
            return t?binary(op(z),t,b):0;
        }
        if(op(z)==MUL && isfinite(numeric(a,0,0))) {
            E t=angle(b);
            return t?mul(a,t):0;
        }
    }
    return 0;
}
static E term(const Jet *s,int k) {
    int64_t i=(int64_t)k-s->lo;
    return i<0 || i>=s->n ? zero():s->c[(int)i];
}
static void trim(Jet *s) {
    int j=0;
    while(j<s->n && empty(s->c[j])) j++;
    if(j) {
        s->lo=exponent((int64_t)s->lo+j); s->n-=j;
        memmove(s->c,s->c+j,s->n*sizeof(E));
    }
}
static void constant(Jet *s,E a,int n) {
    s->lo=0; s->n=n;
    if(!n) return;
    s->c[0]=a;
    E z=zero();
    for(int j=1;j<n;j++) s->c[j]=z;
}
static void combine(Jet *r,const Jet *u,const Jet *v,int k) {
    r->lo=min(u->lo,v->lo);
    int64_t end_u=(int64_t)u->lo+u->n,end_v=(int64_t)v->lo+v->n;
    r->n=(int)((end_u<end_v?end_u:end_v)-r->lo);
    for(int j=0;j<r->n;j++)
        r->c[j]=coeff(k,term(u,exponent((int64_t)r->lo+j)),
                        term(v,exponent((int64_t)r->lo+j)));
    trim(r);
}
/* The divisor's leading coefficient must be known. In particular, a
   vanishing denominator at the point need not be a division by zero. */
static bool product(Jet *r,const Jet *u,const Jet *v,bool divide_by_v) {
    if(divide_by_v && !v->n) return false;
    r->lo=exponent((int64_t)u->lo+(divide_by_v?-v->lo:v->lo));
    r->n=min(u->n,v->n);
    int last=r->n-1;
    while(last>=0 && empty(v->c[last])) last--;
    /* In these convolution loops the inputs and previous coefficients
       precede keep. Only the running sum (a sine/cosine pair in trig)
       survives each batch. This also leaves room for exact wide products
       before they could fall back to symbolic differences. */
    for(int j=0;j<r->n;j++) {
        tick();
        int keep=mark();
        E a=divide_by_v?u->c[j]:zero();
        for(int i=divide_by_v;i<=min(j,last);i++) {
            E b=divide_by_v?r->c[j-i]:u->c[j-i];
            if(empty(v->c[i]) || empty(b)) continue;
            E p=coeff(MUL,v->c[i],b);
            a=coeff(divide_by_v?SUB:ADD,a,p);
            if((i&3)==3) a=retain_expr(keep,a);
        }
        r->c[j]=retain_expr(keep,divide_by_v?quotient(a,v->c[0]):a);
    }
    trim(r);
    return true;
}
static bool int_power(Jet *r,Jet *u,int p) {
    Jet *tmp=jet(u->n);
    constant(r,one(),u->n);
    if(p<0) {
        if(!product(tmp,r,u,true)) return false;
        copy_jet(u,tmp);
        p=-p;
    }
    while(p) {
        if(p&1) { product(tmp,r,u,false); copy_jet(r,tmp); }
        if(p>>=1) { product(tmp,u,u,false); copy_jet(u,tmp); }
    }
    return true;
}

/* Expand the differential identities y'=u'y, u y'=u', and
   u y'=p u'y for exp(u), log(u), and u^p respectively. */
static void elementary(Jet *r,const Jet *u,int k,E p) {
    E a=u->c[0];
    if(k!=EXP && empty(a)) fail("Series branch");
    r->lo=0; r->n=u->n;
    E t=k==EXP?angle(a):0;
    if(t && op(unary(SIN,t))!=SIN)
        r->c[0]=add(unary(COS,t),mul(node(IMAG,0,0),unary(SIN,t)));
    else r->c[0]=k==POW?power(a,p):unary(k,a);
    for(int j=1;j<r->n;j++) {
        int keep=mark();
        /* Derivative weights must multiply through the exact coefficient
           path even when a digit group spans several integer nodes. */
        E y=k==LOG?coeff(MUL,integer(j),u->c[j]):zero();
        for(int i=1;i<=j-(k==LOG);i++) {
            if(empty(u->c[i]) || empty(r->c[j-i])) continue;
            E w=integer(i);
            if(k==POW) w=sub(mul(w,add(p,one())),integer(j));
            if(k==LOG) w=integer(i-j);
            y=coeff(ADD,y,coeff(MUL,w,coeff(MUL,u->c[i],r->c[j-i])));
            if(!(i&3)) y=retain_expr(keep,y);
        }
        r->c[j]=retain_expr(keep,quotient(y,k==EXP?integer(j):coeff(MUL,integer(j),a)));
    }
    trim(r);
}
static bool trig(Jet *r,const Jet *u,int k) {
    bool hyp=k>=SINH;
    Jet *s=jet(u->n),*c=jet(u->n);
    s->n=c->n=u->n;
    E t=hyp?angle(u->c[0]):0;
    s->c[0]=t?mul(node(IMAG,0,0),unary(SIN,t)):unary(hyp?SINH:SIN,u->c[0]);
    c->c[0]=t?unary(COS,t):unary(hyp?COSH:COS,u->c[0]);
    for(int j=1;j<u->n;j++) {
        int keep=mark();
        E pair[2]={zero(),zero()};
        for(int i=1;i<=j;i++) if(!empty(u->c[i])) {
            E d=coeff(MUL,integer(i),u->c[i]);
            pair[0]=coeff(ADD,pair[0],coeff(MUL,d,c->c[j-i]));
            pair[1]=coeff(ADD,pair[1],coeff(MUL,d,s->c[j-i]));
            if(!(i&3)) cas_retain_many(keep,pair,2);
        }
        pair[0]=quotient(pair[0],integer(j));
        pair[1]=quotient(pair[1],integer(hyp?j:-j));
        if(mark()-keep>12) cas_retain_many(keep,pair,2);
        s->c[j]=pair[0]; c->c[j]=pair[1];
    }
    trim(s); trim(c);
    if(k==TAN || k==TANH) return product(r,s,c,true);
    copy_jet(r,(k==SIN || k==SINH)?s:c);
    return true;
}
/* From y'=u'/sqrt(1-u^2), -u'/sqrt(1-u^2), or u'/(1+u^2). */
static void inverse_trig(Jet *r,const Jet *u,int k) {
    Jet *v=jet(u->n),*w=jet(u->n);
    product(v,u,u,false);
    constant(w,one(),u->n);
    combine(r,w,v,k==ATAN?ADD:SUB);
    if(r->lo || !r->n) fail("Series branch");
    if(k==ATAN) copy_jet(w,r);
    else elementary(w,r,POW,rat(-1,2));
    copy_jet(v,u);
    for(int i=0;i<v->n;i++) v->c[i]=coeff(MUL,integer(i),u->c[i]);
    if(k==ATAN) {
        if(!product(r,v,w,true)) fail("Series branch");
    } else product(r,v,w,false);
    copy_jet(v,r);
    r->lo=0; r->n=min(u->n,v->lo+v->n);
    r->c[0]=unary(k,u->c[0]);
    for(int i=1;i<r->n;i++)
        r->c[i]=quotient(term(v,i),integer(k==ACOS?-i:i));
    trim(r);
}
static bool compose(Jet *r,const Jet *u,int k,E p,int terms) {
    if(u->lo<0) {
        if(!u->n) return false;
        fail("No Laurent rule");
    }
    Jet *v=jet(terms);
    v->n=u->lo>=terms?terms:min(terms,u->lo+u->n);
    if(!v->n) return false;
    for(int i=0;i<v->n;i++) v->c[i]=term(u,i);
    if((k>=SIN && k<=TAN) || (k>=SINH && k<=TANH)) return trig(r,v,k);
    if(k>=ASIN && k<=ATAN) inverse_trig(r,v,k);
    else if(k==SQRT) elementary(r,v,POW,rat(1,2));
    else if(k==EXP || k==LOG || k==POW) elementary(r,v,k,p);
    else fail("No series rule");
    return true;
}
static bool exact_entire(Jet *r,const Jet *u,int k,int terms);
static bool special_jet(const Expansion *d,int k,E a,Jet *r,int regular);
static int regular_part(E a,E b) {
    if((op(a)!=CINT && op(a)!=EINT) || op(b)!=LOG) return 0;
    if(left(a)==left(b)) return 1;
    return left(b)==unary(ABS,left(a))?2:0;
}
/* On the positive side write x=t^q. If a radical needs a finer
   lattice, restart with the smallest multiple of q that makes its
   valuation integral. Taylor at a real center has to work on both
   sides: an even root whose extracted power is odd has an abs cut. */
static bool root_jet(const Expansion *d,Jet *r,Jet *u,E p) {
    if(!u->n) return false;
    bool even=!(den(p)%2);
    double c=numeric(u->c[0],0,0);
    int64_t m=(int64_t)u->lo*num(p);
    int n=den(p);
    if(!d->nonanalytic) {
        if(m%n || (even && ((m/n)%2 || !(c>0)))) fail("Series branch");
    } else {
        if((even && c<=0) || (u->lo && even && !isfinite(c))) {
            *d->nonanalytic=true;
            return false;
        }
        if(m%n) {
            int a=n,b=(int)(m%n);
            if(b<0) b=-b;
            while(b) { int t=a%b; a=b; b=t; }
            int64_t q=(int64_t)*d->stride*(n/a);
            if(q>INT32_MAX || q>(int64_t)(scratch_available()/sizeof(E)))
                *d->nonanalytic=true;
            else *d->stride=(int)q;
            return false;
        }
    }
    u->lo=0;
    elementary(r,u,POW,p);
    r->lo=exponent((int64_t)r->lo+m/n);
    return true;
}

static bool gamma_jet(const Expansion *d,Jet *r,Jet *u,E logbase);
/* The singularity of a finite geometric moment at q=1 is
   removable when the ratio varies analytically. */
static E moment_series(E f,E x) {
    E ratio=right(left(right(f))),form=left(f);
    return depends(ratio,x)?right(right(form)):form;
}
/* A vanishing symbolic denominator coefficient may change even the
   constant term. Record a sole exceptional letter while the jet is
   live. Its handle would be invalidated by the precision retries. */
static void far_check(E c,int depth) {
    if(depth>32) fail("Series branch");
    int k=op(c);
    if(k<ADD || k>ABS) return;
    tick();
    E a=left(c),b=right(c);
    if(k==ADD || k==SUB) {
        double u=numeric(a,0,0),v=numeric(b,0,0);
        if(isfinite(u) && isfinite(v) &&
           fabs(k==ADD?u+v:u-v)<=1e-12*fmax(fabs(u),fabs(v)))
            fail("Series branch");
    }
    if(a) far_check(a,depth+1);
    if(b) far_check(b,depth+1);
}
static void far_denominator(const Expansion *d,const Jet *v) {
    if(!d->exception || !v->n) return;
    far_check(v->c[0],0);
    if(!contains_kind(v->c[0],VAR)) return;
    E c=v->c[0];
    if(cas_strict_sign(c)) return;
    for(;;) {
        if(op(c)==NEG) c=left(c);
        else if(op(c)==MUL && cas_exact_num(left(c))) c=right(c);
        else if(op(c)==MUL && cas_exact_num(right(c))) c=left(c);
        else if(op(c)==DIV && cas_exact_num(right(c))) c=left(c);
        else if(op(c)==POW && cas_exact_den(right(c))==1 && num(right(c))>0)
            c=left(c);
        else break;
    }
    if(op(c)!=VAR || (*d->exception && *d->exception!=letter(c))) fail("Series branch");
    *d->exception=letter(c);
}
/* Split f=p+h without evaluating h. Only use the recurrence when the
   variable parts are identical (opposite for the reflection formula). */
static E gamma_shift(E f,E *h) {
    E a=left(f),b=right(f);
    if(op(f)==ADD || op(f)==SUB) {
        if(op(a)==NUM) { *h=op(f)==ADD?b:neg(b); return a; }
        if(op(b)==NUM) { *h=a; return op(f)==ADD?b:neg(b); }
        if(op(a)==ADD || op(a)==SUB) {
            E p=gamma_shift(a,h);
            if(!empty(p)) { *h=binary(op(f),*h,b); return p; }
        }
    }
    *h=f;
    return zero();
}
/* Gamma(z+k)/Gamma(z) and Gamma(z) Gamma(1-z+k) are products
   of linear factors, with one extra pi/sin(pi*z) for reflection.
   Keep the factors at zero: Laurent division must account for their
   multiplicities when a Gamma argument tends to a pole. */
static E monomial(E f,E x,E h,int *order);
static __attribute__((noinline)) E gamma_pair(const Expansion *d,E a,E b,bool reflect,Jet *sinc) {
    E h,t,p=gamma_shift(a,&h),q=gamma_shift(b,&t);
    if(h!=(reflect?neg(t):t) &&
       !cas_limcoeff629(binary(reflect?ADD:SUB,h,t),true)) return 0;
    E n=reflect?sub(add(p,q),one()):sub(p,q);
    if(!whole(n) || num(n)>16 || num(n)< -16) return 0;
    E value=one(),base=b;
    if(reflect) {
        E pi=cas_pi();
        int half=cas_exact_den(p)==2;
        int sign=whole(p)?num(p):half?(num(p)-1)/2:0;
        E arg=half || whole(p)?h:a;
        int power=0;
        E c=whole(p) && empty(d->point)?monomial(h,d->x,d->x,&power):0;
        if(c && power>0 && op(c)==NUM && num(c)) {
            /* pi*h/sin(pi*h) has even coefficients
               |B_n| (2^n-2) pi^n / n!. Generate them directly for
               monomial phases to avoid a huge nested reciprocal. */
            extern E cas_even_bern629(int);
            int64_t step=(int64_t)power*(d->stride?*d->stride:1);
            constant(sinc,one(),d->terms);
            for(int j=2;j*step<d->terms;j+=2) {
                tick();
                E v=cas_even_bern629(j),coef;
                if(v) {
                    int64_t top=((1LL<<j)-2)*num(v),bot=1;
                    if(top<0) top=-top;
                    E extra=0;
                    for(int i=0;i<=j;i++) {
                        int64_t a=top,b=i?i:den(v);
                        while(b) { int64_t r=a%b;a=b;b=r; }
                        top/=a;
                        int64_t factor=(i?i:den(v))/a;
                        if(bot>INT64_MAX/factor) { extra=integer64(bot);bot=1; }
                        bot*=factor;
                    }
                    coef=extra?node(DIV,integer64(top),node(MUL,extra,integer64(bot))):
                               cas_input_ratio713(integer64(top),integer64(bot));
                    coef=mul(coef,cas_pow_int(pi,j));
                } else coef=mul(sub(integer(2),divide(integer(4),cas_pow_int(integer(2),j))),zeta_integer(j));
                sinc->c[j*step]=mul(cas_pow_int(c,j),coef);
            }
            value=divide(integer(sign%2?-1:1),h);
        } else value=divide(sign%2?neg(pi):pi,unary(half?COS:SIN,mul(pi,arg)));
        base=sub(one(),a);
    }
    int shift=num(n);
    if(!shift) return reflect?value:0;
    /* Avoid a deep expression when translating by many units. */
    E acc=one(),pair=one();
    for(int j=0;j<(shift<0?-shift:shift);j++) {
        tick();
        E d=add(base,integer(shift<0?-j-1:j));
        if(j%2) acc=mul(acc,mul(pair,d));
        else pair=d;
    }
    if(shift%2) acc=mul(acc,pair);
    return binary(shift>0?MUL:DIV,value,acc);
}
static bool regular_gamma(const Jet *s) {
    if(s->lo || !s->n) return false;
    E c=s->c[0];
    return cas_exact_den(c)==2 || (whole(c) && num(c)>0);
}
static bool expand(const Expansion *,E,Jet *);
/* ψ^(m)(-p+h) has a single principal term. Its regular part at
   a nonpositive integer comes from recurrence to 1+h. The same
   coefficient loop also works at ordinary points and for h=O(x^d). */
static bool psi_jet(const Expansion *d,E order,E arg,Jet *r,bool *retry) {
    if(!whole(order) || num(order)<0 || num(order)>32) return false;
    int m=num(order),mem=scratch_mark();
    Jet *u=jet(d->terms);
    if(!expand(d,arg,u) || u->lo<0) return false;
    E a=term(u,0);
    bool pole=whole(a) && num(a)<=0;
    if(pole && num(a)<-128) return false;
    if(!u->lo) { u->c[0]=zero();trim(u); }
    /* A pole can be reached through a higher order zero than the
       current truncation detects. Ask for more terms before deciding. */
    if(!u->n && pole) { *retry=true; return false; }
    int n=u->lo>=d->terms?d->terms:u->lo+min(u->n,d->terms-u->lo);
    if(!n) return false;
    int stop=u->n?(n-1)/u->lo:0;
    Jet *w=jet(d->terms),*t=jet(d->terms);
    constant(r,zero(),n);
    E fac=one(),ratio=unary(FACT,order);
    for(int j=0;j<=stop;j++) {
        tick();
        if(j) {
            fac=mul(fac,integer(j));
            ratio=mul(ratio,rat(m+j,j));
            if(j==1) copy_jet(w,u);
            else {product(t,w,u,false);copy_jet(w,t);}
        }
        E y=binary(PSI720,integer(m+j),pole?one():a);
        y=quotient(y,fac);
        if(pole && num(a)<0) {
            E h=zero();
            for(int k=1;k<=-num(a);k++)
                h=add(h,cas_pow_int(rat(1,k),m+j+1));
            y=cas_add_mul(y,ratio,h);
        }
        if(!j) r->c[0]=y;
        else for(int i=0;i<w->n && w->lo+i<n;i++)
            if(!empty(w->c[i])) r->c[w->lo+i]=coeff(ADD,r->c[w->lo+i],coeff(MUL,y,w->c[i]));
    }
    trim(r);
    if(pole) {
        if(!int_power(w,u,-m-1)) return false;
        E v=unary(FACT,order);
        if(!(m&1)) v=neg(v);
        for(int j=0;j<w->n;j++) w->c[j]=coeff(MUL,v,w->c[j]);
        combine(t,w,r,ADD);copy_jet(r,t);
    }
    scratch_release(mem);
    return true;
}
/* A typed power and a generated Taylor coefficient must agree even
   when the base is rational or its power exceeds one machine word. */
static E rational_power(E v) {
    CasView h=cas_view(v);
    if(h.kind==POW && whole(h.y)) {
        extern E lit_power733(E,int);
        E t=lit_power733(h.x,num(h.y));
        if(t) return t;
    }
    return v;
}
static bool expand(const Expansion *d,E f,Jet *r) {
    if(op(f)==RAY_VALUE) f=left(f);
    if(op(f)==SUM_MOMENT) f=moment_series(f,d->x);
    tick();
    int k=op(f);
    if(f==d->x) {
        if(empty(d->point)) { constant(r,one(),d->terms); r->lo=d->stride?*d->stride:1; }
        else { constant(r,d->point,d->terms); r->c[1]=one(); }
        return true;
    }
    if(!depends(f,d->x)) {
        if(d->nonanalytic && k==POW) f=rational_power(f);
        constant(r,f,d->terms);
        trim(r);
        return true;
    }
    E a=left(f),b=right(f);
    if(k==NEG) {
        if(!expand(d,a,r)) return false;
        /* Normalize signed numerators for a two-sided comparison. */
        for(int i=0;i<r->n;i++) r->c[i]=binary(SUB,zero(),r->c[i]);
        return true;
    }
    if(k==PSI720) {
        bool retry=false,ok=psi_jet(d,a,b,r,&retry);
        if(!ok && !retry && d->nonanalytic) *d->nonanalytic=true;
        return ok;
    }
    if(k>=ERF_FN && k<=FRESNEL_S) return special_jet(d,k,a,r,0);
    if((k==MUL || k==DIV) && op(b)==GAMMA_FN) {
        E g=a,factor=0;
        if(op(a)==MUL) {
            g=right(a);factor=left(a);
            if(op(g)!=GAMMA_FN) { g=left(a);factor=right(a); }
        }
        if(op(g)==GAMMA_FN) {
            int mem=scratch_mark();
            Jet *sinc=jet(d->terms);
            sinc->n=0;
            E value=gamma_pair(d,left(g),left(b),k==MUL,sinc);
            if(value) {
                if(factor) value=mul(factor,value);
                Jet *t=sinc->n?jet(d->terms):r;
                bool ok=expand(d,value,t);
                if(ok && sinc->n) ok=product(r,t,sinc,false);
                scratch_release(mem);
                if(!ok) return false;
                for(int i=0;i<r->n;i++) {
                    E t=cas_limcoeff629(r->c[i],false);
                    if(!t) continue;
                    if(op(t)==DIV && whole(right(t)) && op(left(t))==POW && op(left(left(t)))==PI)
                        t=mul(rat(1,num(right(t))),left(t));
                    r->c[i]=t;
                }
                trim(r);
                return true;
            }
            scratch_release(mem);
        }
    }
    if(k==SUB) {
        int regular=regular_part(a,b);
        if(regular) return special_jet(d,op(a),left(a),r,regular);
    }
    if(d->nonanalytic && (k==PIECE || (k==POW && depends(b,d->x) &&
       !depends(a,d->x) && numeric(a,0,0)<=0) ||
       (k>=EQ && k<=NE) || (k>=FACT && k!=GAMMA_FN))) {
        *d->nonanalytic=true;
        return false;
    }
    if(k==PIECE && d->real_axis && op(a)>=EQ && op(a)<=NE) {
        double t=numeric(d->point,0,0);
        double gap=numeric(sub(left(a),right(a)),d->x,t);
        if(!isfinite(gap) || gap==0) fail("Series branch");
        return expand(d,numeric(a,d->x,t)?left(b):right(b),r);
    }
    /* Invert an exponential by reversing its exponent. The generic
       reciprocal recurrence mixes large factorial denominators and can
       lose exact cancellations in high-order Taylor remainders. Keep
       the same constant scale and require a positive real power base. */
    if(d->nonanalytic && k==DIV && op(b)==MUL) {
        E u=left(b),v=right(b);
        bool first=depends(u,d->x),second=depends(v,d->x);
        if(!first) {E t=u;u=v;v=t;}
        if(first!=second && cas_strict_sign(v)) {
            CasView h=cas_view(u);
            E w=h.kind==EXP?node(EXP,neg(h.x),0):
                h.kind==POW && !depends(h.x,d->x) && cas_strict_sign(h.x)>0?
                    node(POW,h.x,neg(h.y)):0;
            if(w) return expand(d,node(DIV,mul(a,w),v),r);
        }
    }
    if(k==POW && depends(b,d->x))
        return expand(d,unary(EXP,mul(b,unary(LOG,a))),r);
    int mem=scratch_mark();
    Jet *u=jet(d->terms);
    /* Avoid re-expanding log(exp(...)) at a regular (half-)integer. Use the
       direct logarithmic series only on a proven positive real ratio. */
    if(k==LOG && (op(a)==GAMMA_FN || (op(a)==DIV && op(left(a))==GAMMA_FN))) {
        E den=op(a)==DIV?right(a):one();
        E g=op(a)==DIV?left(a):a;
        bool ratio=op(den)==GAMMA_FN && depends(den,d->x);
        if(ratio || (!depends(den,d->x) && cas_strict_sign(den))) {
            int kept=mark();
            Jet *v=ratio?jet(d->terms):NULL;
            if(!expand(d,left(g),u) || (ratio && !expand(d,left(den),v))) {
                scratch_release(mem);
                return false;
            }
            if(regular_gamma(u) && (!ratio || regular_gamma(v))) {
                if(ratio) den=unary(GAMMA_FN,term(v,0));
                E base=divide(unary(GAMMA_FN,term(u,0)),den);
                if(cas_strict_sign(base)>0) {
                    Jet *a1=ratio?jet(d->terms):r;
                    bool ok=gamma_jet(d,a1,u,base);
                    if(ok && ratio) {
                        ok=gamma_jet(d,u,v,one());
                        if(ok) combine(r,a1,u,SUB);
                    }
                    scratch_release(mem);
                    return ok;
                }
            }
            cas_rewind(mem,kept);
            u=jet(d->terms);
        }
    }
    bool ok=expand(d,a,u);
    if(ok && d->exception && u->n && k>=SIN && k<=ABS) far_check(u->c[0],0);
    if(ok) {
        if(k>=ADD && k<=DIV) {
            Jet *v=jet(d->terms);
            ok=expand(d,b,v);
            if(ok && k==DIV) far_denominator(d,v);
            if(ok && (k==ADD || k==SUB)) {
                combine(r,u,v,k);
                /* A leading radical cancellation must be decided before
                   taking a quotient or choosing a one-sided sign. */
                extern bool cas_limit_same710(E,E);
                while(d->nonanalytic && r->n && (op(r->c[0])==ADD || op(r->c[0])==SUB)
                      && (cas_limcoeff629(r->c[0],true) ||
                          (!contains_kind(r->c[0],VAR) && risch_const_zero68(r->c[0])) ||
                          ((contains_kind(r->c[0],LOG) ||
                            (contains_kind(r->c[0],VAR) && !contains_kind(r->c[0],DIV)))
                           && cas_limit_same710(r->c[0],zero())))) {
                    r->c[0]=zero();
                    trim(r);
                }
            }
            else if(ok) ok=product(r,u,v,k==DIV);
        } else if(d->nonanalytic && k==ABS) {
            if(!u->n) ok=false;
            else {
                double sign=numeric(u->c[0],0,0);
                if(!isfinite(sign) || !sign) {
                    ok=false; *d->nonanalytic=true;
                } else {
                    copy_jet(r,u);
                    if(sign<0) for(int j=0;j<r->n;j++) r->c[j]=neg(r->c[j]);
                }
            }
        } else if(k==ABS && d->real_axis) {
            if(!u->n) ok=false;
            else {
                double c=numeric(u->c[0],0,0);
                if(!isfinite(c) || !c || u->lo%2) fail("No series rule");
                copy_jet(r,u);
                if(c<0) for(int i=0;i<r->n;i++) r->c[i]=neg(r->c[i]);
            }
        } else if(k==POW && whole(b)) {
            if(num(b)<0) far_denominator(d,u);
            ok=int_power(r,u,num(b));
        }
        else if(exact_entire(r,u,k,d->terms)) ok=true;
        else if(k==GAMMA_FN) ok=gamma_jet(d,r,u,0);
        else if(d->real_axis && (d->nonanalytic || u->lo) &&
                (k==SQRT || (k==POW && op(b)==NUM))) {
            far_denominator(d,u);
            ok=root_jet(d,r,u,k==SQRT?rat(1,2):b);
        } else if(d->nonanalytic && k==ATAN && u->lo<0 && u->n &&
                  isfinite(numeric(u->c[0],0,0)) && numeric(u->c[0],0,0)!=0) {
            int sign=numeric(u->c[0],0,0)<0?-1:1;
            E c=divide(cas_pi(),integer(2*sign));
            ok=expand(d,sub(c,unary(ATAN,divide(one(),a))),r);
        } else if(d->real_axis && (k==ASIN || k==ACOS) && !u->lo && u->n &&
                  (isint(u->c[0],1) || isint(u->c[0],-1))) {
            /* acos(1-h)=2 asin(sqrt(h/2)), on the real branch. */
            int sign=num(u->c[0]);
            E gap=sub(one(),sign>0?a:neg(a)),pi=cas_pi();
            E tail=mul(integer(2),unary(ASIN,divide(unary(SQRT,mul(gap,integer(2))),integer(2))));
            E v=k==ACOS?(sign>0?tail:sub(pi,tail)):
                mul(integer(sign),sub(divide(pi,integer(2)),tail));
            ok=expand(d,v,r);
        } else if(d->nonanalytic) {
            double c=u->n?numeric(u->c[0],0,0):0;
            if(u->lo<0 || ((k==LOG || k==POW) &&
               (u->lo || !u->n || c<=0)) ||
               ((k==ACOS || k==ASIN) && !u->lo && fabs(c)>=1)) {
                *d->nonanalytic=true; ok=false;
            } else ok=compose(r,u,k,b,d->terms);

        } else ok=compose(r,u,k,b,d->terms);
    }
    scratch_release(mem);
    return ok;
}

/* Integrate the regular derivative term-by-term. Ei(u)-ln|u| and
   Ci(u)-ln|u| both have the removable value Euler's constant at u=0. */
static bool special_jet(const Expansion *d,int k,E a,Jet *r,int regular) {
    int mem=scratch_mark();
    Jet *u=jet(d->terms);
    bool ok=expand(d,a,u);
    if(ok && (u->lo<0 || (!regular && (k==CINT || k==EINT) && u->lo>0))) {
        if(!d->nonanalytic) fail("Series branch");
        *d->nonanalytic=true;
        ok=false;
    }
    if(ok && regular && !u->n) ok=false;
    if(ok && regular==1 && d->nonanalytic && numeric(u->c[0],0,0)<0)
        fail("Limit domain");
    if(ok && !regular && exact_entire(r,u,k,d->terms)) {
        scratch_release(mem);
        return true;
    }
    if(ok) {
        E v=term(u,0);
        E c=regular && empty(v)?node(EULERG,0,0):unary(k,v);
        if(regular && !empty(v)) c=sub(c,unary(LOG,regular==1?v:unary(ABS,v)));
        E da=diff(a,d->x);
        E derivative=regular?mul(da,divide(sub(unary(k==EINT?EXP:COS,a),one()),a)):
                              special_derivative(k,a,da);
        ok=expand(d,derivative,u);
        if(ok) {
            /* d/dt = q t^(q-1) d/dx after x=t^q. */
            if(d->stride && *d->stride>1) {
                u->lo=exponent((int64_t)u->lo+*d->stride-1);
                E q=integer(*d->stride);
                for(int j=0;j<u->n;j++) u->c[j]=coeff(MUL,u->c[j],q);
            }
            if(u->lo<0) fail("Series branch");
            r->lo=0;
            r->n=u->lo>=d->terms?d->terms:min(d->terms,u->lo+u->n+1);
            r->c[0]=c;
            for(int i=1;i<r->n;i++) r->c[i]=quotient(term(u,i-1),integer(i));
            trim(r);
        }
    }
    scratch_release(mem);
    return ok;
}

/* Real Poincare expansions at positive poles. Reuse the Laurent
   arithmetic, with coefficients rational in L = -ln(t). This pass is
   restricted to limits: an asymptotic coefficient at an accumulating
   sequence of complex poles is NOT a residue or a Taylor coefficient. */
typedef struct { Expansion d; E L; bool used; } Mixed;
extern E cas_even_bern629(int);
extern E cas_simple_terms710(E);

/* A coefficient has an eventual nonzero sign if its leading ratio at
   L -> +infinity is finite and nonzero after removing the degree gap.
   In particular, a cancelled coefficient cannot be used as a divisor. */
static __attribute__((noinline)) E leading_log(E f,E L,int *degree)
{
    *degree=0;
    if(!depends(f,L)) return f;
    QFrac q;
    if(!qf_read(f,L,&q) || qp_zero(&q.q)){
        E a=f,b=one();
        if(op(f)==DIV){a=left(f); b=right(f);}
        int i=polynomial_order(a,L),j=polynomial_order(b,L);
        if(i<0 || j<0 || i>8 || j>8) return 0;
        int m=scratch_mark();
        E *p=cas_dense_poly(a,L,&i),*d=cas_dense_poly(b,L,&j);
        extern bool cas_limit_same710(E,E);
        while(i && (cas_limcoeff629(p[i],true) || cas_limit_same710(p[i],zero()))) i--;
        while(j && (cas_limcoeff629(d[j],true) || cas_limit_same710(d[j],zero()))) j--;
        E c=cas_strict_sign(d[j])?divide(p[i],d[j]):0;
        scratch_release(m);
        *degree=i-j;
        return c && (!i || cas_strict_sign(c))?c:0;
    }
    *degree=q.p.d-q.q.d;
    return divide(q.p.c[q.p.d],q.q.c[q.q.d]);
}

static bool pole_function(Mixed *s,int m,E arg,Jet *r)
{
    int n=s->d.terms;
    Jet *u=jet(n);
    if(!expand(&s->d,arg,u) || !u->n || cas_exact_num(u->c[0])<=0) return false;
    int p=u->lo;
    if(m<=0){
        /* Normalize u before the ordinary logarithmic recurrence. */
        u->lo=0;
        Jet *log=jet(u->n);
        elementary(log,u,LOG,0);
        u->lo=p;
        constant(r,cas_scale(-p,s->L),u->n);
        for(int j=0;j<r->n;j++) r->c[j]=add(r->c[j],term(log,j));
        if(m==-2){trim(r);return true;}  /* plain logarithm */
    }
    if(p>=0 || p < -256 || m>12) return false;
    s->used=true;
    n=u->n;
    Jet *h=jet(n),*w=jet(n),*v=jet(n);
    constant(w,one(),n);
    if(!product(h,w,u,true)) return false;
    /* m=-1 denotes ln Gamma; m>=0 denotes the m-th derivative of psi.
       The remainder is of the first omitted order in h=1/u. */
    if(m<0){
        constant(v,rat(1,2),n);
        combine(w,u,v,SUB);
        product(v,w,r,false);
        combine(w,v,u,SUB);
        constant(v,divide(unary(LOG,cas_scale(2,cas_pi())),integer(2)),n);
        combine(r,w,v,ADD);
    } else if(m){
        constant(r,zero(),n);
        r->lo=-m*p;
    }
    E lead=one(),bin=one();
    for(int i=1;i<m;i++) lead=cas_scale(-i,lead);
    constant(w,one(),n);
    for(int j=1;-p*j<r->lo+r->n;j++){
        tick();
        product(v,w,h,false);
        Jet *swap=v;v=w;w=swap;
        E c=0;
        if(m<0) {
            if(j%2) c=divide(cas_even_bern629(j+1),integer(j*(j+1)));
        } else if(!m) {
            if(j==1) c=rat(-1,2);
            else if(!(j%2)) c=divide(cas_even_bern629(j),integer(-j));
        } else if(j>=m){
            int k=j-m;
            if(k) bin=mul(bin,rat(j-1,k));
            if(!k) c=lead;
            else if(k==1) c=mul(lead,rat(m,2));
            else if(!(k%2)) c=mul(mul(lead,bin),cas_even_bern629(k));
        }
        if(!c) continue;
        for(int i=0;i<w->n && i+w->lo<r->lo+r->n;i++){
            int k=i+w->lo-r->lo;
            if(!empty(w->c[i])) r->c[k]=cas_add_mul(r->c[k],c,w->c[i]);
        }
    }
    trim(r);
    return true;
}

/* exp(a*L+b+v) = t^(-a)*exp(b)*exp(v). Only an exact integral
   slope and v=o(1) enter this recurrence. */
static bool mixed_exp(Mixed *s,Jet *u,Jet *r)
{
    if(u->lo<0) return false;
    int n=s->d.terms;
    if(u->lo<n) n=min(n,u->lo+u->n);
    if(!n) return false;
    E f=term(u,0);
    int d=polynomial_order(f,s->L);
    if(d<0 || d>1) return false;
    E *p=cas_dense_poly(f,s->L,&d);
    E a=d?p[1]:zero(),b=p[0];
    if(!whole(a) || num(a)<-256 || num(a)>256 || op(b)!=NUM) return false;
    Jet *v=jet(n);
    constant(v,zero(),n);
    for(int j=1;j<n;j++) v->c[j]=term(u,j);
    elementary(r,v,EXP,0);
    r->lo=-num(a);
    E c=unary(EXP,num(b)<0?neg(b):b);
    for(int j=0;j<n;j++) r->c[j]=binary(num(b)<0?DIV:MUL,r->c[j],c);
    return true;
}
static bool mixed_read(Mixed *s,E f,Jet *r)
{
    tick();
    int k=op(f),n=s->d.terms;
    E a=left(f),b=right(f);
    if(!depends(f,s->d.x) || (!contains_kind(f,PSI720) && !contains_kind(f,LOG) &&
       !contains_kind(f,GAMMA_FN)))
        return expand(&s->d,f,r);
    int mem=scratch_mark();
    bool ok=false;
    if(k==PSI720 && whole(a) && num(a)>=0)
        ok=pole_function(s,num(a),b,r);
    else if(k==LOG)
        ok=op(a)==GAMMA_FN?pole_function(s,-1,left(a),r):pole_function(s,-2,a,r);
    else if(k==EXP || (k==POW && op(a)==GAMMA_FN && depends(b,s->d.x))){
        Jet *u=jet(n),*v=jet(n),*w=jet(n);
        if(k==EXP) ok=mixed_read(s,a,w);
        else ok=pole_function(s,-1,left(a),u) && mixed_read(s,b,v) && product(w,u,v,false);
        ok=ok && mixed_exp(s,w,r);
    } else if(k>=ADD && k<=NEG){
        Jet *u=jet(n);
        if(!mixed_read(s,a,u)) return false;
        if(k==NEG){
            copy_jet(r,u);
            for(int i=0;i<r->n;i++) r->c[i]=neg(r->c[i]);
            ok=true;
        } else {
            Jet *v=jet(n);
            if(k!=POW && !mixed_read(s,b,v)) return false;
            if(k==ADD || k==SUB){
                combine(r,u,v,k);ok=true;
            } else {
                if(k==POW && (!whole(b) || num(b)<-32 || num(b)>32)) return false;
                if(k==DIV || (k==POW && num(b)<=0)){
                    Jet *den=k==DIV?v:u;
                    int d;
                    E lead=den->n?leading_log(den->c[0],s->L,&d):0;
                    if(!lead || !cas_strict_sign(lead)) return false;
                }
                ok=k==POW?int_power(r,u,num(b)):product(r,u,v,k==DIV);
            }
        }
    }
    scratch_release(mem);
    if(ok){
        /* A rounded coefficient fixes a cutoff, never an exact
           cancellation at this or a later order. */
        for(int i=0;i<r->n;i++) if(contains_kind(r->c[i],REAL)){r->n=i;break;}
        while(r->n && (op(r->c[0])==ADD || op(r->c[0])==SUB)){
            E c=cas_simple_terms710(r->c[0]);
            r->c[0]=c;
            if(!empty(c)) break;
            trim(r);
        }
    }
    return ok;
}

E cas_pole_jet721(E f,E x)
{
    if(x==var(':') || depends(f,var(':')) || cas_sum_parameters(f,x) ||
       contains_kind(f,REAL) || contains_kind(f,IMAG)) return 0;
    CasCheckpoint mark=cas_checkpoint();
    for(int n=4;n<=16;n*=2){
        int stride=1;
        bool reject=false;
        Mixed s={{x,zero(),n,true,&reject,&stride,NULL},var(':'),false};
        Jet *v=jet(n);
        bool ok=mixed_read(&s,f,v);
        if(ok && s.used && stride==1 && !reject){
            E y=0;
            if(v->lo>0) y=zero();
            else if(v->n && !contains_kind(v->c[0],REAL)){
                int d;
                E c=leading_log(v->c[0],s.L,&d);
                if(!c || contains_kind(c,REAL)){cas_rewind(mark.mem,mark.pool);return 0;}
                if(!v->lo && d<=0) y=d<0?zero():c;
                else {
                    int sign=cas_strict_sign(c);
                    if(sign) y=cas_scale(sign,node(INF,0,0));
                }
            }
            if(y) {scratch_release(mark.mem);return retain_expr(mark.pool,y);}
        }
        bool retry=!reject && stride==1 && (!ok || (s.used && !v->n));
        cas_rewind(mark.mem,mark.pool);
        if(!retry) break;
    }
    return 0;
}

static bool gamma_cancellation(E y) {
    if(op(y)==NEG) y=left(y);
    if(op(y)==DIV && op(right(y))==PI) return true;
    return (op(y)==ADD || op(y)==SUB || op(y)==DIV) &&
           (contains_kind(y,SQRT) || contains_kind(y,LOG));
}

/* Leading term at x -> 0+ for the real limit solver. Returning handle
   zero declines a non-meromorphic input. An actual zero expression is
   sufficient when the caller only needs to know that the limit is zero. */
E cas_limit_lead(E f,E x,E *order,bool need_coefficient) {
    bool unsupported=false;
    int stride=1;
    Expansion d={x,zero(),4,true,&unsupported,&stride,NULL};
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    for(;;) {
        int q=stride;
        Jet *s=jet(d.terms);
        bool ok=expand(&d,f,s);
        if(ok && s->n && (contains_kind(s->c[0],LOG) || contains_kind(f,ERF_FN) || contains_kind(f,ERFI_FN) ||
                          contains_kind(f,FRESNEL_C) || contains_kind(f,FRESNEL_S) ||
                          (contains_kind(f,GAMMA_FN) && gamma_cancellation(s->c[0])))) {
            while(s->n) {
                E y=cas_limcoeff629(s->c[0],false);
                if(!y) break;
                s->c[0]=y;
                if(!empty(y)) break;
                trim(s);
            }
        }
        int lo=s->lo;
        E result=ok && s->n?s->c[0]:0;
        if(ok && !result && lo>0 && !need_coefficient) result=zero();
        scratch_release(mem);
        if(result) { *order=rat(lo,q); return result; }
        rewind_pool(saved);
        if(unsupported) return 0;
        if(q!=stride) continue;
        if(ok && lo<=0) d.terms=exponent((int64_t)d.terms-lo+1);
        else d.terms=exponent(2*(int64_t)d.terms);
    }
}

/* Recognize a single Laurent monomial C*h^m. */
static E monomial(E f,E x,E h,int *order) {
    tick();
    if(f==h) { *order=1; return one(); }
    if(!depends(f,x)) { *order=0; return f; }
    E a=left(f),b=right(f);
    if(op(f)==POW && whole(b)) {
        int m;
        E c=monomial(a,x,h,&m);
        if(!c) return 0;
        *order=exponent((int64_t)m*num(b));
        return power(c,b);
    }
    if(op(f)==NEG) {
        E c=monomial(a,x,h,order);
        return c?neg(c):0;
    }
    if(op(f)!=MUL && op(f)!=DIV) return 0;
    int m,n;
    E c=monomial(a,x,h,&m),d=monomial(b,x,h,&n);
    if(!c || !d) return 0;
    *order=exponent((int64_t)m+(op(f)==MUL?n:-n));
    return coeff(op(f),c,d);
}
static bool entire(int k) {
    return k==SIN || k==COS || k==EXP || k==SINH || k==COSH ||
           (k>=ERF_FN && k<=SINT);
}
/* Sparse formula C*h^m*F(A+B*h^p). For an entire F this also works
   at an essential singularity (p < 0), without treating the principal
   part as if it had a finite lower bound. */
typedef struct { E scale,a,b; int m,p,k,power; } Formula;

static bool affine(E f,const Expansion *d,E h,E *a,E *b,int *p) {
    if(f==d->x) { *a=d->point; *b=one(); *p=1; return true; }
    *a=zero(); *b=monomial(f,d->x,h,p);
    if(*b) return *p!=0;
    if(op(f)!=ADD && op(f)!=SUB) return false;
    E l=left(f),r=right(f);
    if(!depends(l,d->x)) {
        if(r==d->x) {
            *a=coeff(op(f),l,d->point); *b=integer(op(f)==ADD?1:-1);
            *p=1; return true;
        }
        *a=l; *b=monomial(r,d->x,h,p);
        if(*b && op(f)==SUB) *b=neg(*b);
    } else if(!depends(r,d->x)) {
        if(l==d->x) {
            *a=coeff(op(f),d->point,r); *b=one(); *p=1; return true;
        }
        *a=op(f)==ADD?r:neg(r);
        *b=monomial(l,d->x,h,p);
    }
    return *b && *p;
}
static bool formula(E f,const Expansion *d,E h,Formula *q) {
    tick();
    int k=op(f);
    if(k==NEG) {
        q->scale=neg(q->scale);
        return formula(left(f),d,h,q);
    }
    if(k==MUL || k==DIV) {
        E a=left(f),b=right(f);
        int m;
        E c=monomial(b,d->x,h,&m);
        if(c) {
            q->scale=coeff(k,q->scale,c);
            q->m=exponent((int64_t)q->m+(k==MUL?m:-m));
            return formula(a,d,h,q);
        }
        c=monomial(a,d->x,h,&m);
        if(!c) return false;
        q->scale=coeff(MUL,q->scale,c);
        q->m=exponent((int64_t)q->m+m);
        if(k==MUL) return formula(b,d,h,q);
        while(op(b)==MUL) {
            E l=left(b),r=right(b);
            c=monomial(l,d->x,h,&m);
            if(!c) { c=monomial(r,d->x,h,&m); r=l; }
            if(!c) return false;
            q->scale=quotient(q->scale,c);
            q->m=exponent((int64_t)q->m-m);
            b=r;
        }
        if(op(b)==POW && whole(right(b))) {
            q->k=POW; q->power=-num(right(b));
            return affine(left(b),d,h,&q->a,&q->b,&q->p) && !empty(q->a) && q->p>0;
        }
        q->k=DIV;
        return affine(b,d,h,&q->a,&q->b,&q->p) && !empty(q->a) && q->p>0;
    }
    if(k==POW && whole(right(f))) {
        q->k=POW; q->power=num(right(f));
        return affine(left(f),d,h,&q->a,&q->b,&q->p) && !empty(q->a) && q->p>0;
    }
    if(!entire(k) && k!=LOG && k!=ATAN && k!=GAMMA_FN) return false;
    q->k=k;
    if(!affine(left(f),d,h,&q->a,&q->b,&q->p)) return false;
    if(k==LOG) return q->p>0 && !empty(q->a);
    if(k==ATAN) return q->p>0 && empty(q->a);
    if(k==GAMMA_FN) return q->p>0;
    if(k>=ERF_FN && k<=SINT) return empty(q->a);
    return true;
}
static E exact_power(E b,int j) {
    if(isint(b,-1)) return j%2?b:one();
    return rational_power(cas_pow_int(b,j));
}
/* Generalized binomial for integral powers. Use symmetry before the
   recurrence so [x^n](1-x)^-2 takes constant work even for huge n. */
static E choose(int p,int j) {
    if(p>=0 && j>p) return zero();
    int64_t top=p>=0?p:(int64_t)j-p-1;
    int steps=(int64_t)j<top-j?j:(int)(top-j);
    int64_t v=1;
    for(int k=1;k<=steps;k++) {
        tick();
        int64_t t=top-k+1,a=t,b=k;
        while(b) { int64_t rem=a%b; a=b; b=rem; }
        t/=a;
        v/=k/a;
        if(v>INT64_MAX/t) {
            E numerator=unary(FACT,integer(exponent(top)));
            E denominator=mul(unary(FACT,integer(steps)),unary(FACT,integer((int)top-steps)));
            E c=divide(numerator,denominator);
            return p<0 && j%2?neg(c):c;
        }
        v*=t;
    }
    return integer64(p<0 && j%2?-v:v);
}
static E derivative(int k,E a,int j) {
    E t=angle(a);
    if(k==EXP) {
        if(t && op(unary(SIN,t))!=SIN)
            return add(unary(COS,t),mul(node(IMAG,0,0),unary(SIN,t)));
        return unary(EXP,a);
    }
    bool hyp=k==SINH || k==COSH;
    int phase=(j%4)+(k==COS || k==COSH);
    E v;
    if(hyp && t)
        v=phase%2?unary(COS,t):mul(node(IMAG,0,0),unary(SIN,t));
    else v=unary(hyp?(phase%2?COSH:SINH):(phase%2?COS:SIN),a);
    return !hyp && (phase&2)?neg(v):v;
}
static E formula_term(const Formula *q,int j) {
    int k=q->k;
    E a=q->a,b=q->b,c=q->scale;
    if(k==POW) {
        E v=choose(q->power,j);
        if(empty(v)) return zero();
        E base=exact_power(a,exponent((int64_t)q->power-j));
        return coeff(MUL,coeff(MUL,c,v),coeff(MUL,base,exact_power(b,j)));
    }
    if(k==DIV) {
        E r=neg(quotient(b,a));
        return coeff(MUL,quotient(c,a),exact_power(r,j));
    }
    if(k==LOG) {
        if(!j) return coeff(MUL,c,unary(LOG,a));
        E r=exact_power(quotient(b,a),j);
        return quotient(coeff(MUL,c,r),integer(j%2?j:-j));
    }
    if(k==ATAN) {
        if(!(j%2)) return zero();
        return quotient(coeff(MUL,c,exact_power(b,j)),integer((j&2)?-j:j));
    }
    if(k>=ERF_FN && k<=SINT) {
        if(!(j%2)) return zero();
        E v=coeff(MUL,c,exact_power(b,j));
        if(k!=SINT) v=coeff(MUL,v,divide(integer(2),unary(SQRT,cas_pi())));
        E fact=unary(FACT,integer(k==SINT?j:j/2));
        v=quotient(quotient(v,integer(j)),fact);
        return k!=ERFI_FN && (j&2)?neg(v):v;
    }
    E v=derivative(k,a,j);
    if(empty(v)) return zero();
    E y=coeff(MUL,coeff(MUL,c,v),exact_power(b,j));
    /* Keep j! in the expression after it outgrows the small rational
       representation. The normal factorial renderer prints it exactly. */
    E fact=unary(FACT,integer(j));
    /* Large ratios store a minus sign on their numerator. Subtract
       from zero exactly so opposite sides share the same magnitude. */
    E top=op(y)==DIV?left(y):y;
    if(rational(top)?num64(top)<0:op(top)==NEG)
        return neg(quotient(binary(SUB,zero(),y),fact));
    return quotient(y,fact);
}
/* Exact coefficients matter in differences such as exp(x)-Taylor_n(x):
   an intermediate round-off error must not become a spurious pole. */
static bool exact_entire(Jet *r,const Jet *u,int k,int terms) {
    if(!entire(k) || !u->n || u->lo<=0) return false;
    for(int i=1;i<u->n;i++) if(!empty(u->c[i])) return false;
    Formula q={.scale=one(),.a=zero(),.b=u->c[0],.k=k};
    int n=u->lo>=terms?terms:min(terms,u->lo+u->n);
    constant(r,zero(),n);
    for(int64_t j=0;j<n;j+=u->lo) r->c[(int)j]=formula_term(&q,(int)j/u->lo);
    trim(r);
    return true;
}

/* Preserve the short-polynomial layout. Join longer runs in a balanced
   tree so the depth of a sum grows logarithmically with its length. */
typedef struct { E bin[32],run; unsigned count; } Sum;
static void append(Sum *s,E c,E h,int k) {
    if(empty(c)) return;
    bool negative=k<0 && (rational(c) || op(c)==REAL) && scalar(c)<0;
    if(negative) c=neg(c);
    E t=k<0?divide(c,cas_pow_int(h,-k)):mul(c,cas_pow_int(h,k));
    if(negative) t=neg(t);
    s->run=s->run?add(s->run,t):t;
    if(++s->count%8) return;
    E z=s->run;
    s->run=0;
    int i=0;
    while(s->bin[i]) { z=add(s->bin[i],z); s->bin[i++]=0; }
    s->bin[i]=z;
}
static E finish(Sum *s) {
    E z=s->run;
    for(int i=0;i<32;i++) if(s->bin[i]) z=z?add(s->bin[i],z):s->bin[i];
    return z?z:zero();
}
typedef struct { int lo,hi; bool single,window; } Range;

/* For Gamma(1+z), [z^k] log Gamma is (-1)^k zeta(k)/k for k>1.
   Translate by m using products of (1+z/j), or at a pole remove its
   principal monomial and divide by the products of (1-z/j). */
static E gamma_log_term(int k,int m,bool pole,bool half) {
    E g=k==1?neg(node(EULERG,0,0)):zeta_integer(k);
    if(k>1 && k%2) g=neg(g);
    /* Duplication gives Gamma(1/2+z)/sqrt(pi) =
       2^(-2z) Gamma(1+2z)/Gamma(1+z). Translate by a signed
       integer m; for m<0 the factors 1-2z/(2j-1) divide the series.
       This is the normalized series even when Gamma(1/2+m)<0. */
    if(half) {
        if(k==1) g=sub(g,cas_scale(2,unary(LOG,integer(2))));
        else {
            g=mul(sub(exact_power(integer(2),k),one()),g);
            if(!(k%2)) { E t=cas_limcoeff629(g,false);if(t) g=t; }
        }
    }
    int64_t count=m<0?-(int64_t)m:m;
    for(int64_t i=1;i<=count;i++) {
        tick();
        E h=exact_power(half?rat(2,(int)(2*i-1)):rat(1,(int)i),k);
        int kind=pole || m<0 || k%2?ADD:SUB;
        E next=binary(kind,g,h);
        /* A rounded harmonic sum must not decide cancellation. */
        g=half && contains_kind(next,REAL)?node(kind,g,h):next;
    }
    return g;
}
/* Multiply exp(g_k*z^k/k) one sparse factor at a time. Terms of a
   displayed coefficient then follow integer partitions instead of the
   much larger number of ordered compositions. Two arrays suffice. */
static E *gamma_coefficients(int last,int m,bool pole,bool half) {
    if((size_t)last>=scratch_available()/(2*sizeof(E))) fail("Workspace limit");
    E *c=scratch(2*((size_t)last+1)*sizeof(E)),*powers=c+last+1;
    c[0]=one();
    for(int j=1;j<=last;j++) c[j]=zero();
    E second=0;
    for(int k=last;k>0;k--) {
        tick();
        E g=gamma_log_term(k,m,pole,half);
        if(k==2) second=g;
        /* Keep rational prefactors inside their own fraction so products
           such as zeta(8)*zeta(10) do not overflow the scalar denominator. */
        bool large=(op(g)==MUL && op(left(g))==NUM) ||
                   (op(g)==DIV && op(right(g))!=NUM);
        E factor=large?node(DIV,g,integer(k)):divide(g,integer(k));
        for(int i=1;i<=last/k;i++)
            powers[i]=divide(exact_power(factor,i),unary(FACT,integer(i)));
        for(int j=last;j>=k;j--) {
            tick();
            for(int i=1;i<=j/k;i++) {
                E prev=c[j-i*k];
                if(!empty(prev)) c[j]=cas_add_mul(c[j],prev,powers[i]);
            }
        }
    }
    if(last>=2) c[2]=divide(add(mul(c[1],c[1]),second),integer(2));
    return c;
}
/* Compose the same normalized Gamma series used by the sparse path
   with an arbitrary regular argument m+u, including u of higher order.
   At a pole divide by u after composition to retain the principal part. */
static bool gamma_jet(const Expansion *d,Jet *r,Jet *u,E logbase) {
    E a=term(u,0);
    bool half=cas_exact_den(a)==2;
    if(u->lo<0 || (!whole(a) && !half)) {
        if(!d->nonanalytic) fail("No series rule");
        *d->nonanalytic=true;
        return false;
    }
    bool pole=!half && num(a)<=0;
    int m=half?(num(a)-1)/2:pole?-num(a):num(a)-1;
    if(!u->lo) { u->c[0]=zero(); trim(u); }
    if(!u->n && pole) return false;
    E v=half?unary(GAMMA_FN,a):unary(FACT,integer(m));
    if(pole) v=quotient(integer(m%2?-1:1),v);
    int n=u->n?u->n:min(u->lo,d->terms);
    if(!pole) n=u->lo>=d->terms?d->terms:u->lo+min(u->n,d->terms-u->lo);
    constant(r,logbase?unary(LOG,logbase):v,n);
    if(!u->n) { if(logbase) trim(r);return n>0; }
    int last=(n-1)/u->lo;
    Jet *w=jet(n),*t=jet(n);
    if(last) {
        E *c=logbase?NULL:gamma_coefficients(last,m,pole,half);
        copy_jet(w,u);
        for(int k=1;k<=last;k++) {
            E b=logbase?divide(gamma_log_term(k,m,pole,half),integer(k)):coeff(MUL,v,c[k]);
            for(int i=0;i<n-w->lo;i++) if(!empty(w->c[i]))
                r->c[w->lo+i]=coeff(ADD,r->c[w->lo+i],coeff(MUL,b,w->c[i]));
            if(k<last) { product(t,w,u,false); copy_jet(w,t); }
        }
    }
    if(logbase) trim(r);
    if(pole) {
        if(!product(t,r,u,true)) return false;
        copy_jet(r,t);
    }
    return true;
}

static E gamma_series(const Formula *q,const Expansion *d,E h,Range range) {
    E a=q->a;
    bool integral=whole(a) || op(a)==WIDE;
    bool pole=integral && num64(a)<=0;
    int start=exponent((int64_t)q->m-(pole?q->p:0));
    if(d->real_axis && start<0) return fail("Pole at point");
    if(range.hi<start) return zero();
    int64_t span=(int64_t)range.hi-start;
    if(range.window && (int64_t)range.hi-span%q->p<range.lo) return zero();
    int last=exponent(span/q->p);
    bool half=cas_exact_den(a)==2;
    if(last && !integral && !half) return fail("No series rule");
    int m=integral?exponent(pole?-num64(a):num64(a)-1):half?(num(a)-1)/2:0;
    E v=integral?unary(FACT,integer(m)):unary(GAMMA_FN,a);
    if(pole) v=quotient(integer(m%2?-1:1),coeff(MUL,v,q->b));
    v=coeff(MUL,v,q->scale);
    int mem=scratch_mark();
    E *coef=last?gamma_coefficients(last,m,pole,half):NULL;
    Sum s={0};
    for(int i=0;i<=last;i++) {
        int j=exponent((int64_t)start+(int64_t)i*q->p);
        if(range.window && j<range.lo) continue;
        E c=v;
        if(i) c=coeff(MUL,coeff(MUL,v,exact_power(q->b,i)),coef[i]);
        if(range.single) { scratch_release(mem); return c; }
        append(&s,c,h,j);
    }
    scratch_release(mem);
    return finish(&s);
}

static E sparse(const Expansion *d,E f,E h,Range range) {
    int m;
    E c=monomial(f,d->x,h,&m);
    Sum s={0};
    if(c) {
        if(d->real_axis && m<0) return fail("Pole at point");
        if(m>range.hi || (range.window && m<range.lo)) return zero();
        if(range.single) return c;
        append(&s,c,h,m);
        return finish(&s);
    }
    Formula q={.scale=one()};
    if(!formula(f,d,h,&q)) return 0;
    if(q.k==GAMMA_FN) return gamma_series(&q,d,h,range);
    if(q.p<0 && !range.window) return fail("No Laurent rule");
    if(d->real_axis && q.m<0 &&
       (!empty(formula_term(&q,0)) || (int64_t)q.m+q.p<0))
        return fail("Pole at point");
    int64_t start=0,end,step;
    if(q.p>0) {
        if(range.hi<q.m) return zero();
        if(range.window && range.lo>q.m)
            start=((int64_t)range.lo-q.m+q.p-1)/q.p;
        end=((int64_t)range.hi-q.m)/q.p;
        step=1;
    } else {
        if(range.lo>q.m) return zero();
        start=((int64_t)q.m-range.lo)/(-q.p);
        end=range.hi>=q.m?0:((int64_t)q.m-range.hi-q.p-1)/(-q.p);
        step=-1;
    }
    if(q.k==POW && q.power>=0 && end>q.power) end=q.power;
    for(int64_t j=start;step>0?j<=end:j>=end;j+=step) {
        tick();
        E v=formula_term(&q,exponent(j));
        if(range.single) return v;
        append(&s,v,h,exponent(q.m+j*q.p));
    }
    return finish(&s);
}

/* A polynomial of known degree never needs extra trailing zeros. */
static int polynomial_degree(E f,E x) {
    tick();
    if(f==x) return 1;
    if(!depends(f,x)) return 0;
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==NEG || (k==DIV && !depends(b,x))) return polynomial_degree(a,x);
    if(k==POW && whole(b) && num(b)>0) {
        int64_t t=(int64_t)polynomial_degree(a,x)*num(b);
        return t<0 || t>INT32_MAX?-1:(int)t;
    }
    if(k!=ADD && k!=SUB && k!=MUL) return -1;
    int l=polynomial_degree(a,x),r=polynomial_degree(b,x);
    if(l<0 || r<0) return -1;
    if(k==MUL) return l>INT32_MAX-r?-1:l+r;
    return l>r?l:r;
}
static E dense(Expansion d,E f,Range range,E reverse)
{
    E h=reverse?reverse:sub(d.x,d.point);
    int degree=polynomial_degree(f,d.x);
    if(degree>=0) {
        if(range.window && range.lo>degree) return zero();
        range.hi=min(range.hi,degree);
    }
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    d.terms=range.hi<2?3:exponent((int64_t)range.hi+1);
    Jet *s;
    for(;;) {
        s=jet(d.terms);
        bool ok=expand(&d,f,s);
        int64_t known=(int64_t)s->lo+s->n;
        if(ok && known>range.hi) break;
        int64_t extra=ok?(int64_t)range.hi-known+1:d.terms;
        d.terms=exponent(d.terms+extra);
        cas_rewind(mem,saved);
    }
    E result;
    if(range.single) result=term(s,range.hi);
    else {
        if(d.real_axis && s->lo<0) return fail("Pole at point");
        Sum z={0};
        for(int i=0;i<s->n;i++) {
            int p=reverse?s->n-1-i:i;
            int64_t j=(int64_t)s->lo+p;
            if(j<=range.hi && (!range.window || j>=range.lo))
                append(&z,s->c[p],h,exponent(reverse?-j:j));
        }
        result=finish(&z);
    }
    scratch_release(mem);
    return result;
}

/* Only an entire function of a nonpolynomial argument can require
   the reciprocal-coordinate path. Skip ordinary polynomial residues. */
static bool reciprocal_candidate(E f,E x)
{
    tick();
    int k=op(f);
    if(entire(k)) return polynomial_degree(left(f),x)<0;
    if(k<ADD || k>NEG) return false;
    return reciprocal_candidate(left(f),x) || (right(f) && reciprocal_candidate(right(f),x));
}

/* Test whether g(t) has the form t^-m times an entire function. Inside
   a transcendental function its argument must be entire, not just
   meromorphic. Thus exp(t + 1/t), for example, is never accepted. */
static bool entire_product(E g,E t,bool inside,bool *found)
{
    tick();
    if(g==t || !depends(g,t)) return true;
    int k=op(g),m;
    E a=left(g),b=right(g);
    if(entire(k)) {
        *found=true;
        return entire_product(a,t,true,found);
    }
    if(k==ADD || k==SUB || k==MUL)
        return entire_product(a,t,inside,found) && entire_product(b,t,inside,found);
    if(k==NEG || (k==POW && whole(b) && num(b)>=0))
        return entire_product(a,t,inside,found);
    if(k==DIV)
        return monomial(b,t,t,&m) && (!inside || m<=0) && entire_product(a,t,inside,found);
    return k==POW && whole(b) && monomial(a,t,t,&m) && (!inside || m<=0);
}

/* Let t=1/(z-a). When g(t)=f(a+1/t) is entire off zero, a Laurent
   coefficient of f is the coefficient of the opposite degree in g.
   With a polynomial denominator, the residue at a instead equals
   [t]g minus the other finite residues. Enumerate only proven Gaussian rational
   roots, once per distinct site, retaining the original pole order. */
static E reflected(Expansion d,E f,Range range)
{
    E t=var(':'),u=add(divide(one(),t),d.point);
    E g=subst(f,d.x,u);
    bool found=false;
    E poles[ROOT_DEG];
    int count=0;
    if(!entire_product(g,t,false,&found)) {
        if(!range.single || range.hi!=-1 || op(f)!=DIV || op(d.point)!=NUM) return 0;
        found=false;
        if(!entire_product(subst(left(f),d.x,u),t,false,&found) || !found) return 0;
        QFrac q;
        if(!qf_read(right(f),d.x,&q) || q.q.d || !q.p.d) return 0;
        while(q.p.d) {
            tick();
            QPoly b;
            b.d=rational_factor(q.p.c,q.p.d,b.c);
            if(!b.d || !qp_div(&q.p,&q.p,&b)) return 0;
            if(b.d==1) {
                E x=divide(neg(b.c[0]),b.c[1]);
                if(op(x)!=NUM) return 0;
                if(!same(x,d.point)) poles[count++]=x;
            } else {
                E m=mul(integer(2),b.c[2]);
                E x=divide(neg(b.c[1]),m);
                E w=sub(divide(b.c[0],b.c[2]),mul(x,x));
                if(op(x)!=NUM || cas_exact_num(w)<=0) return 0;
                E y=unary(SQRT,w);
                if(op(y)!=NUM || !same(mul(y,y),w)) return 0;
                E z=mul(y,node(IMAG,0,0));
                poles[count++]=add(x,z);
                poles[count++]=sub(x,z);
            }
            while(qp_div(&q.p,&q.p,&b)) tick();
        }
    }
    if(!found) return 0;
    E h=sub(d.x,d.point);
    Expansion e={t,zero(),0,false,NULL,NULL,NULL};
    Range w={exponent(-(int64_t)range.hi),exponent(-(int64_t)range.lo),range.single,true};
    E result=dense(e,g,w,h);
    for(int i=0;i<count;i++) {
        d.point=poles[i];
        result=coeff(SUB,result,dense(d,f,range,0));
    }
    return result;
}

static E calculate(Expansion d,E f,Range range);

/* A piecewise real jet needs the same Taylor coefficients on both
   punctured sides and the correct value at the center. A polynomial
   test decides the two branches by its first nonzero coefficient. */
static __attribute__((noinline)) E joined(Expansion d,E f,Range range)
{
    E cond=left(f),pair=right(f);
    int k=op(cond);
    if(k<EQ || k>NE) return 0;
    E gap=subst(sub(left(cond),right(cond)),d.x,add(d.point,d.x));
    QFrac q;
    if(polynomial_degree(gap,d.x)<0 || !qf_read(gap,d.x,&q) ||
       q.q.d || !empty(q.p.c[0])) return 0;
    E a=left(pair),b=right(pair);
    E at=(k==EQ || k==LE || k==GE)?a:b;
    if(!q.p.d) return calculate(d,at,range);
    int i=1;
    while(i<q.p.d && empty(q.p.c[i])) i++;
    bool lt=num(q.p.c[i])<0;
    bool right_side=k==NE || ((k==LT || k==LE) && lt) || ((k==GT || k==GE) && !lt);
    E result=calculate(d,right_side?a:b,range);
    if((i&1) && k!=EQ && k!=NE) {
        E other=calculate(d,right_side?b:a,range);
        if(!same(result,other) && !isint(sub(result,other),0)) return fail("Series branch");
    }
    E val=subst(result,d.x,d.point),actual=subst(at,d.x,d.point);
    if(!same(val,actual) && !isint(sub(val,actual),0)) return fail("Series branch");
    return result;
}

static E calculate(Expansion d,E f,Range range) {
    if(op(f)==RAY_VALUE) f=left(f);
    if(op(f)==SUM_MOMENT) f=moment_series(f,d.x);
    tick();
    E h=sub(d.x,d.point);
    E direct=sparse(&d,f,h,range);
    if(direct) return direct;
    int k=op(f);
    if((k==PIECE && d.real_axis) || (range.window && !d.real_axis && reciprocal_candidate(f,d.x))) {
        int m=mark();
        E y=d.real_axis?joined(d,f,range):reflected(d,f,range);
        if(y) return y;
        rewind_pool(m);
    }
    if(range.single && (k==ADD || (k==SUB && !regular_part(left(f),right(f))))) {
        E a=calculate(d,left(f),range),b=calculate(d,right(f),range);
        return coeff(k,a,b);
    }
    if(range.single && k==MUL) {
        E a=left(f),b=right(f);
        if(entire(op(a))) { E t=a; a=b; b=t; }
        if(entire(op(b)) && (op(a)==ADD || op(a)==SUB)) {
            E l=calculate(d,mul(left(a),b),range);
            E r=calculate(d,mul(right(a),b),range);
            return coeff(op(a),l,r);
        }
    }
    return dense(d,f,range,0);
}
/* Work on the positive t-axis: x=side/t. A stride q permits the
   Puiseux lattice t^(1/q); poles contribute ordinary growing terms.
   Only emit coefficients whose precision is known after cancellation. */
static E far_series(E f,E x,E point,int order,char *exception) {
    extern E cas_asym_tail629(E,E,E,int);
    CasCheckpoint frame=cas_checkpoint();
    far_check(f,0);
    E tail=cas_asym_tail629(f,x,point,order);
    scratch_release(frame.mem);
    if(tail) return retain_expr(frame.pool,tail);
    rewind_pool(frame.pool);
    int side=op(point)==INF?1:-1,stride=1;
    E g=subst(f,x,divide(integer(side),x));
    bool logterm=op(g)==LOG,unsupported=false;
    if(logterm) {
        g=left(g);
        if(empty(g)) return fail("Series branch");
    }
    Expansion d={x,zero(),4,true,&unsupported,&stride,exception};
    CasCheckpoint original=cas_checkpoint();
    for(;;) {
        int q=stride,hi=exponent((int64_t)q*order);
        Jet *j=jet(d.terms);
        bool ok=expand(&d,g,j);
        if(unsupported) return fail("No series rule");
        if(ok && logterm && !j->n) ok=false;
        if(q==stride && ok && logterm) {
            far_check(j->c[0],0);
            if(!(numeric(j->c[0],0,0)>0)) return fail("Series branch");
            int lead=j->lo;
            Jet *r=jet(d.terms);
            j->lo=0;
            elementary(r,j,LOG,zero());
            if(lead) {
                E logx=unary(LOG,side>0?x:neg(x));
                E c=mul(rat(-lead,q),logx);
                if(r->lo>0) {
                    int add=min(r->lo,d.terms);
                    r->n=min(r->n,d.terms-add);
                    memmove(r->c+add,r->c,r->n*sizeof(E));
                    for(int i=0;i<add;i++) r->c[i]=zero();
                    r->n+=add; r->lo=0;
                }
                if(!r->n) { r->n=1; r->lo=0; r->c[0]=zero(); }
                r->c[0]=add(r->c[0],c);
            }
            j=r;
        }
        int64_t known=ok?(int64_t)j->lo+j->n:0;
        if(q==stride && ok && known>hi) {
            Sum result={0};
            for(int i=0;i<j->n;i++) {
                int k=exponent((int64_t)j->lo+i);
                if(k>hi) break;
                E c=j->c[i];
                if(empty(c)) continue;
                if(!(k%q)) {
                    if(side<0 && ((k/q)%2)) c=neg(c);
                    append(&result,c,x,-(k/q));
                } else {
                    E m=power(side<0?neg(x):x,rat(-k,q));
                    append(&result,mul(c,m),x,0);
                }
            }
            E y=finish(&result);
            scratch_release(original.mem);
            return retain_expr(frame.pool,y);
        }
        if(q==stride) {
            int64_t step=ok && known<=hi?(int64_t)hi+1-known:d.terms;
            d.terms=exponent((int64_t)d.terms+step);
        }
        cas_rewind(original.mem,original.pool);
    }
}

/* Ei(P) and Ci(P) have a logarithmic part at a real zero of P.
   If P=(x-a)^m H, H(a) != 0, expand ln|H| together with the analytic
   remainder, and keep m ln|x-a| intact. No value at the pole is implied. */
static E local_log629(Expansion d,E f,int order) {
    int k=op(f);
    if((k!=EINT && k!=CINT) || op(d.point)!=NUM) return 0;
    E x=d.x,p=left(f);
    int n=polynomial_order(p,x);
    if(n<1 || n>ROOT_DEG || contains_kind(p,IMAG) || contains_kind(p,REAL)) return 0;
    E shifted=isint(d.point,0)?p:subst(p,x,add(x,d.point));
    E *v=cas_dense_poly(shifted,x,&n);
    int m=0;
    while(m<=n && isint(v[m],0)) m++;
    if(!m || m>n || !cas_exact_num(v[m])) return 0;
    E h=sub(x,d.point),u=zero();
    for(int j=n;j>=m;j--) u=cas_add_mul(v[j],h,u);
    if(num(v[m])<0) u=neg(u);
    E logpart=cas_scale(m,unary(LOG,unary(ABS,h)));
    E regular=node(SUB,f,unary(LOG,unary(ABS,p)));
    E y=add(regular,unary(LOG,u));
    return add(logpart,calculate(d,y,(Range){order,order,false,false}));
}

/* Do not substitute a zero parameter into a quotient before testing
   whether the denominator then vanishes identically. A zero at only
   finitely many x is handled by re-expanding the specialized input. */
static bool vanishes_with(E f,E p) {
    if(f==p || isint(f,0)) return true;
    tick();
    E a=left(f),b=right(f);
    switch(op(f)) {
    case MUL: return vanishes_with(a,p) || vanishes_with(b,p);
    case ADD: case SUB: return vanishes_with(a,p) && vanishes_with(b,p);
    case NEG: case ABS: case SQRT: return vanishes_with(a,p);
    case POW: return op(b)==NUM && num(b)>0 && vanishes_with(a,p);
    default: return false;
    }
}
static bool singular_with(E f,E p) {
    int k=op(f);
    if(k<ADD || k>ABS) return false;
    tick();
    E a=left(f),b=right(f);
    if(k==DIV && vanishes_with(b,p)) return true;
    if(k==POW && op(b)==NUM && num(b)<0 && vanishes_with(a,p)) return true;
    return (a && singular_with(a,p)) || (b && singular_with(b,p));
}

E cas_series(const char *name,E *a,int n) {
    bool res=!strcmp(name,"residue") || !strcmp(name,"res");
    bool single=res || !strcmp(name,"seriescoef");
    bool real_axis=!strcmp(name,"taylor");
    bool laurent=!strcmp(name,"laurent");
    if(!single && !real_axis && !laurent) return 0;
    if(n!=(res?3:4) && !(laurent && n==5)) return fail("Check arguments");
    if(op(a[1])!=VAR || op(a[0])==LIST) return fail("Need free variable");
    bool far=real_axis && (op(a[2])==INF || (op(a[2])==NEG && op(left(a[2]))==INF));
    bool inf=res && op(a[2])==INF;
    if(depends(a[2],a[1]) || op(a[2])==LIST || (!far && !inf && isinf(numeric(a[2],0,0))))
        return fail("Need finite point");
    if(!res && (op(a[3])==WIDE || (n==5 && op(a[4])==WIDE)))
        return fail("Exponent range");
    if(!res && (!whole(a[3]) || (n==5 && !whole(a[4]))))
        return fail("Need integer order");
    int hi=res?-1:num(a[n-1]),lo=n==5?num(a[3]):hi;
    if(real_axis && hi<0) return fail("Need order >= 0");
    if(lo>hi) return fail("Invalid window");
    if(far) {
        char letter1=0,letter2=0;
        E y=far_series(a[0],a[1],a[2],hi,&letter1);
        if(!letter1) return y;
        E parameter=var(letter1);
        E alt=singular_with(a[0],parameter)?node(NO_REAL,0,0):
              far_series(subst(a[0],parameter,zero()),a[1],a[2],hi,&letter2);
        if(letter2) return fail("Series branch");
        return piece(node(EQ,parameter,zero()),alt,y);
    }
    if(single && hi>=6) {
        E exact=cas_polyjet713(a[0],a[1],hi,a[2],true);
        if(!exact) exact=cas_weighted713(a[0],a[1],hi,a[2],true);
        if(exact) return exact;
    }
    Expansion d={a[1],a[2],0,real_axis,NULL,NULL,NULL};
    if(real_axis && (op(a[0])==CINT || op(a[0])==EINT)) {
        CasCheckpoint frame=cas_checkpoint();
        E result=local_log629(d,a[0],hi);
        scratch_release(frame.mem);
        if(result) return retain_expr(frame.pool,result);
        rewind_pool(frame.pool);
    }
    if(inf) {
        /* Res(f, infinity) = -[t^1] f(1/t). */
        d.point=zero();
        E g=subst(a[0],d.x,divide(one(),d.x));
        return neg(calculate(d,g,(Range){1,1,true,true}));
    }
    return calculate(d,a[0],(Range){lo,hi,single,single || n==5});
}
