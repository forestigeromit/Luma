/* Generalized oscillatory moments. On each half-line independently
   put u=|x|^n, and collect a finite sum of u^(s-1) times real waves.
   Check the combined Taylor coefficients at zero BEFORE applying the
   continued Mellin formula. At infinity a DC term needs s<0, and each
   nonzero frequency needs s<1 by Dirichlet. No principal values. */
#include "integrate.h"

typedef struct Term {
    struct Term *next;
    E c,p,a,d;
    bool sine;
} Term;
typedef struct { E x,n; bool left,nonreal,exp; } Phase;
static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static E pi(void) { return cas_pi(); }

static bool put(Term **list,E c,E p,E a,E d,bool sine)
{
    if(op(c)!=NUM || op(p)!=NUM || op(a)!=NUM || op(d)!=NUM) return false;
    if(!num(c) || (sine && !num(a))) return true;
    if(num(a)<0) {
        a=neg(a);
        if(sine) c=neg(c);
        if(op(a)!=NUM || op(c)!=NUM) return false;
    }
    for(Term **link=list;*link;link=&(*link)->next) {
        Term *t=*link;
        if(t->sine!=sine || t->p!=p || t->a!=a || t->d!=d) continue;
        t->c=add(t->c,c);
        if(op(t->c)!=NUM) return false;
        if(!num(t->c)) *link=t->next;
        return true;
    }
    Term *t=scratch_try(sizeof *t);
    if(!t) return false;
    *t=(Term){*list,c,p,a,d,sine}; *list=t;
    return true;
}

/* Record branch restrictions factor by factor, before combining powers. */
static E monomial(Phase *v,E f,E *p)
{
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==NUM) { *p=z(); return f; }
    if(k==NEG) {
        E c=monomial(v,a,p);
        return c?neg(c):0;
    }
    if(k==MUL || k==DIV) {
        E m,n,l=monomial(v,a,&m),r=monomial(v,b,&n);
        if(!l || !r) return 0;
        *p=binary(k==MUL?ADD:SUB,m,n);
        return op(*p)==NUM?binary(k,l,r):0;
    }
    if(f==v->x) *p=one();
    else if(a==v->x && k==SQRT) *p=rat(1,2);
    else if(a==v->x && k==POW && op(b)==NUM) *p=b;
    else return 0;
    if(v->left && den(*p)%2==0) v->nonreal=true;
    return integer(v->left && num(*p)%2?-1:1);
}

static bool multiply_wave(Term **list,E a,bool sine)
{
    Term *out=NULL;
    for(Term *t=*list;t;t=t->next) {
        tick();
        E c=divide(t->c,integer(2));
        bool odd=sine!=t->sine;
        E delta=sine && odd?sub(a,t->a):sub(t->a,a);
        if(!put(&out,c,t->p,delta,t->d,odd) ||
           !put(&out,sine && t->sine?neg(c):c,t->p,add(t->a,a),t->d,odd)) return false;
    }
    *list=out;
    return true;
}

static bool read_wave(Phase *v,Term **list,E f,int power_n)
{
    tick();
    int k=op(f);
    E a=left(f),b=right(f),p,c=monomial(v,f,&p);
    if(c) {
        if(op(c)!=NUM || (!num(c) && power_n<0)) return false;
        E m=integer(power_n);
        c=power(c,m); p=mul(p,m);
        for(Term *t=*list;t;t=t->next) {
            t->c=mul(c,t->c); t->p=add(p,t->p);
            if(op(t->c)!=NUM || op(t->p)!=NUM) return false;
        }
        return true;
    }
    if(k==NEG) {
        if(power_n%2) for(Term *t=*list;t;t=t->next) t->c=neg(t->c);
        return read_wave(v,list,a,power_n);
    }
    if(k==MUL || k==DIV)
        return read_wave(v,list,a,power_n) && read_wave(v,list,b,k==DIV?-power_n:power_n);
    if(k==POW && cas_exact_den(b)==1) {
        int64_t m=(int64_t)num(b)*power_n;
        return m>=-INT32_MAX && m<=INT32_MAX && read_wave(v,list,a,(int)m);
    }
    if(k==EXP) {
        E rate=monomial(v,a,&p);
        if(op(rate)!=NUM || !num(rate) || op(p)!=NUM || !num(p) || (v->n && v->n!=p)) return false;
        v->n=p; v->exp=true;
        E d=mul(rate,integer(power_n));
        if(op(d)!=NUM) return false;
        for(Term *t=*list;t;t=t->next)
            if(op(t->d=sub(t->d,d))!=NUM) return false;
        return true;
    }
    if(power_n<=0) return false;
    if(k==SIN || k==COS) {
        E rate=monomial(v,a,&p);
        if(!rate || op(rate)!=NUM || !num(rate) || !num(p) || (v->n && v->n!=p)) return false;
        v->n=p;
        for(int j=0;j<power_n;j++) {
            tick();
            if(!multiply_wave(list,rate,k==SIN)) return false;
        }
        return true;
    }
    if(k!=ADD && k!=SUB) return false;
    for(int j=0;j<power_n;j++) {
        tick();
        Term *other=NULL;
        for(Term *t=*list;t;t=t->next)
            if(!put(&other,t->c,t->p,t->a,t->d,t->sine)) return false;
        if(!read_wave(v,list,a,1) || !read_wave(v,&other,b,1)) return false;
        for(Term *t=other;t;t=t->next)
            if(!put(list,k==ADD?t->c:neg(t->c),t->p,t->a,t->d,t->sine)) return false;
    }
    return true;
}

/* For products, a lower bound on the vanishing order can settle
   regularity without materializing large Taylor coefficients. This
   runs only after read_wave has excluded nonmonomial denominators. */
static E order(Phase *v,E f)
{
    E a=left(f),b=right(f),p;
    if(monomial(v,f,&p)) return divide(p,v->n);
    int k=op(f);
    if(k==SIN) return one();
    if(k==COS || k==EXP) return z();
    E r=order(v,a);
    if(!r || op(r)!=NUM) return 0;
    if(k==NEG) return r;
    if(k==POW && cas_exact_num(b)>0) return mul(r,b);
    if(k!=MUL && k!=DIV) return 0;
    E s=order(v,b);
    return s && op(s)==NUM?binary(k==MUL?ADD:SUB,r,s):0;
}

static bool exact(E a) { return op(a)==NUM || op(a)==WIDE; }

/* Multiply two complex numbers with rational components. Check each
   product before subtraction: a rounded cancellation is not a proof. */
static bool rotate(E x,E y,E *r,E *i)
{
    E u=mul(x,*r),v=mul(y,*i),w=mul(y,*r),s=mul(x,*i);
    if(!exact(u) || !exact(v) || !exact(w) || !exact(s)) return false;
    *r=sub(u,v); *i=add(w,s);
    return exact(*r) && exact(*i);
}

/* Advance the two real components of (-d+i*a)^k/k!. */
static bool advance(Term *t,int k,E *r,E *i)
{
    if(!rotate(neg(t->d),t->a,r,i)) return false;
    *r=divide(*r,integer(k)); *i=divide(*i,integer(k));
    return op(*r)==NUM && op(*i)==NUM;
}

/* All coefficients of nonintegrable powers at u=0 must cancel.
   In particular a zero of the denominator alone is not a pole test. */
static bool regular(Term *list)
{
    Term *bad=NULL;
    for(Term *t=list;t;t=t->next) {
        E c=t->c,s=t->p;
        if(num(s)>0) continue;
        if(num(t->d)) {
            E r=c,i=z();
            for(int k=0;;) {
                tick();
                if(!put(&bad,t->sine?i:r,s,z(),z(),false)) return false;
                s=add(s,one());
                if(op(s)!=NUM) return false;
                if(num(s)>0) break;
                if(k==INT32_MAX || !advance(t,++k,&r,&i)) return false;
            }
            continue;
        }
        if(t->sine) { c=mul(c,t->a); s=add(s,one()); }
        if(op(s)!=NUM) return false;
        for(int j=t->sine;num(s)<=0;) {
            tick();
            if(!put(&bad,c,s,z(),z(),false)) return false;
            if(!num(t->a) || num(s)>-2*(int64_t)den(s)) break;
            if(j>INT32_MAX-2) return false;
            c=neg(divide(mul(c,power(t->a,integer(2))),integer64((int64_t)(j+1)*(j+2))));
            s=add(s,integer(2)); j+=2;
            if(op(s)!=NUM || op(c)!=NUM) return false;
        }
    }
    if(bad) fail("Pole in interval");
    return true;
}

/* Constant term at s=-m of Gamma(s) a^-s sin/cos(pi*s/2).
   In the resonant case the Euler constants disappear in the sum
   because their multiplier is exactly the canceled 1/u coefficient. */
static E mellin(E a,E s,bool sine,bool *factor,bool same)
{
    if(!num(a)) return z();
    if(den(s)!=1) {
        E angle=mul(divide(s,integer(2)),pi());
        return divide(mul(unary(GAMMA_FN,s),unary(sine?SIN:COS,angle)),power(a,s));
    }
    if(num(s)==INT32_MIN) return 0;
    int m=-num(s);
    E scale=cas_pow_int(a,m),fac=unary(FACT,integer(m));
    if(op(scale)==REAL) scale=node(POW,a,integer(m));
    E r=divide(scale,fac);
    if(op(r)==REAL) r=node(DIV,scale,fac);
    if((m/2)%2) r=neg(r);
    if(sine!=(m%2)) {
        *factor=true;
        return divide(r,integer(sine?2:-2));
    }
    E h=z();
    if(!same) for(int j=1;j<=m;j++) { tick(); h=add(h,rat(1,j)); }
    return mul(r,sub(h,unary(LOG,a)));
}

/* For d>0 and Re s>0 use Gamma(s)(d-i*a)^(-s).
   Continue all summands with the SAME shift s -> s+epsilon.
   The Taylor test removes every pole at the lower endpoint. At
   s=-m the constant term is (-d+i*a)^m/m! times
       H_m - gamma - log|d-i*a| + i atan(a/d).
   The total multiplier of gamma is precisely the vanishing 1/u
   coefficient. This also works with undamped terms via mellin(). */
static E laplace(Term *t,bool same)
{
    E a=t->a,d=t->d,s=t->p;
    E q=add(mul(d,d),mul(a,a)),arg=divide(a,d);
    if(!exact(q) || !exact(arg)) return 0;
    E angle=unary(ATAN,arg);
    if(den(s)!=1) {
        E wave=unary(t->sine?SIN:COS,mul(s,angle));
        return divide(mul(unary(GAMMA_FN,s),wave),power(q,divide(s,integer(2))));
    }
    if(num(s)==INT32_MIN) return 0;
    int m=num(s)>0?num(s):-num(s);
    E x=num(s)>0?d:neg(d),y=a,r=one(),i=z();
    for(int k=m;k;k>>=1) {
        tick();
        if((k&1) && !rotate(x,y,&r,&i)) return 0;
        if(k>1 && !rotate(x,y,&x,&y)) return 0;
    }
    E top=t->sine?i:r;
    if(num(s)>0) {
        /* (s-1)! times the chosen component of (d+i*a)^s/q^s. */
        E g=unary(FACT,sub(s,one())),v=mul(top,g),w=power(q,s);
        if(op(v)==REAL) v=node(MUL,top,g);
        if(op(w)==REAL) w=node(POW,q,s);
        E answer=divide(v,w);
        return op(answer)==REAL?node(DIV,v,w):answer;
    }
    E h=z();
    if(!same) for(int k=0;k<m;) {
        tick();
        h=add(h,rat(1,++k));
        if(op(h)!=NUM) return 0;
    }
    E mag=num(a)?divide(unary(LOG,q),integer(2)):unary(LOG,d);
    E v=add(mul(top,sub(h,mag)),mul(t->sine?r:neg(i),angle));
    return divide(v,unary(FACT,integer(m)));
}

/* Integrate from zero to R (finite part) or from R to infinity.
   For each integration by parts the lower endpoint contributes its
   constant Taylor coefficient in addition to the boundary at R. */
static E endpoint(E a,E s,bool sine,E R,bool tail)
{
    if(num(s)==INT32_MIN) return 0;
    int m=-num(s);
    if(!num(a)) {
        if(!m) return unary(LOG,R);
        E y=divide(one(),mul(integer(m),cas_pow_int(R,m)));
        return tail?y:neg(y);
    }
    E u=mul(a,R);
    bool odd=sine!=(m%2);
    E y=unary(odd?SINT:CINT,u);
    if(tail) y=odd?sub(divide(pi(),integer(2)),y):neg(y);
    else if(!odd) y=sub(sub(y,node(EULERG,0,0)),unary(LOG,a));
    E c=odd?z():one();
    for(int j=1;j<=m;j++) {
        tick();
        odd=!odd;
        E n=integer(j),v=divide(unary(odd?SIN:COS,u),power(R,n));
        y=mul(odd?a:neg(a),y);
        if(!tail) {
            c=divide(mul(odd?a:neg(a),c),n);
            y=add(y,c);
        }
        y=divide(binary(tail?ADD:SUB,y,v),n);
    }
    return y;
}

/* Sinc powers share a common factorial. Accumulate integer moments
   first, so large alternating terms cancel before rational reduction. */
static E common_angle(Term *terms)
{
    int m=-1,d=1;
    for(Term *t=terms;t;t=t->next) if(num(t->a)) {
        if(den(t->p)!=1 || den(t->a)!=1 || num(t->p)<-19) return 0;
        if(m<0) m=-num(t->p);
        if(m!=-num(t->p) || t->sine==(m%2)) return 0;
        if(den(t->c)>d) d=den(t->c);
    }
    if(m<0) return 0;
    E sum=z();
    for(Term *t=terms;t;t=t->next) if(num(t->a)) {
        if(d%den(t->c)) return 0;
        E w=mul(t->c,integer(d));
        E q=mul(w,cas_pow_int(t->a,m));
        if(op(q)!=NUM && op(q)!=WIDE) return 0;
        sum=binary(t->sine!=((m/2)%2)?ADD:SUB,sum,q);
        if(op(sum)!=NUM && op(sum)!=WIDE) return 0;
    }
    E deno=mul(integer64(2*(int64_t)d),unary(FACT,integer(m)));
    if(op(deno)!=NUM && op(deno)!=WIDE) return 0;
    E y=divide(sum,deno);
    if(op(y)==REAL) y=node(DIV,sum,deno);
    return mul(y,pi());
}

static E ray(E f,E x,bool left,E low,E high)
{
    Phase v={.x=x,.left=left};
    Term *terms=NULL;
    if(!put(&terms,one(),z(),z(),z(),false) || !read_wave(&v,&terms,f,1) || !v.n) return 0;
    if(v.nonreal) return fail("Outside real domain");
    bool start=isint(low,0),end=op(high)==INF;
    if(!start && !end) return 0;
    bool full=start && end,tail=num(v.n)>0?end:start;
    if(v.exp && !full) return 0;
    bool negative=false;
    for(Term *t=terms;t;t=t->next) {
        E s=divide(add(t->p,one()),v.n);
        if(op(s)!=NUM) return 0;
        t->p=s;
        negative|=num(s)<0;
        if(num(t->d)<0) return fail("Diverges");
        if(tail && !num(t->d) && num(s)>=(num(t->a)?den(s):0)) return fail("Diverges");
        if(!full && (num(s)>0 || den(s)!=1)) return 0;
    }
    if(!tail && !negative && num(v.n)>0) return 0;
    if(full || !tail) {
        E d=order(&v,f);
        E s=d?add(d,divide(one(),v.n)):0;
        if((!s || cas_exact_num(s)<=0) && !regular(terms)) return 0;
    }
    /* If all Mellin exponents coincide, H_m also multiplies the
       canceled residue. Drop it before forming the expression. */
    bool same=v.exp;
    for(Term *t=terms;t && same;t=t->next) same=t->p==terms->p;
    E direct=full && !v.exp?common_angle(terms):0;
    if(direct) return divide(direct,unary(ABS,v.n));
    E result=z(),angle=z(),R=full?0:power(start?high:low,v.n);
    for(Term *t=terms;t;t=t->next) {
        tick();
        bool factor=false;
        E y=num(t->d)?laplace(t,same):full?mellin(t->a,t->p,t->sine,&factor,same):endpoint(t->a,t->p,t->sine,R,tail);
        if(!y) return 0;
        E term=mul(t->c,y);
        if(op(term)==REAL && op(y)!=REAL) term=node(MUL,t->c,y);
        if(factor) {
            E sum=add(angle,term);
            angle=op(sum)==REAL?node(ADD,angle,term):sum;
        } else {
            E sum=add(result,term);
            result=v.exp && op(sum)==REAL?node(ADD,result,term):sum;
        }
    }
    if(op(angle)==REAL) return 0;
    return divide(add(result,mul(angle,pi())),unary(ABS,v.n));
}

static bool has_wave(E f)
{
    tick();
    int k=op(f);
    if(k==SIN || k==COS) return true;
    return k>=ADD && k<=NEG && (has_wave(left(f)) || (right(f) && has_wave(right(f))));
}

E cas_oscillatory(E f,E x,E l,E h)
{
    double a=numeric(l,0,0),b=numeric(h,0,0);
    if(!(a<b) || (a>0 && isfinite(b)) || (b<0 && isfinite(a))) return 0;
    if(!has_wave(f) && !(contains_kind(f,EXP) &&
       (contains_kind(f,ADD) || contains_kind(f,SUB)))) return 0;
    if((isinf(a) || isinf(b)) && (isint(l,0) || isint(h,0) || (isinf(a) && isinf(b))) &&
       sinc_integral(op(f)==NEG?left(f):f,x,z(),false)) return 0;
    int mem=scratch_mark();
    E r=b>0?ray(f,x,false,a>0?l:z(),h):z();
    scratch_release(mem);
    if(!r) return 0;
    E s=a<0?ray(f,x,true,b<0?neg(h):z(),neg(l)):z();
    scratch_release(mem);
    return s?add(r,s):0;
}
