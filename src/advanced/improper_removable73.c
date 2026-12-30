/* Definite integrals through holes. Never combine divergent integrals
   on opposite sides of a cut. For each denominator zero r of order n,
   first prove that the entire numerator vanishes through order n-1. */
#include "qfield.h"
extern int rational_factor(const E *,int,E *);
extern int risch_cut_compare(E,E);
extern E cas_interval(E,E,E,E);

static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool zero(E a) { return isint(a,0); }
static E sq(E a) { return mul(a,a); }
static E ipow(E a,int n) { return n?cas_pow_int(a,n):one(); }

/* F(u) = -Li2(-u), F(0)=0. Reflection and inversion leave a real
   power series with |argument| <= 1/2. In particular u=-1 is the
   integrable logarithmic endpoint, u=0 the removable singularity. */
static double log_value(double t) {
    const double k=1.6449340668482264365;
    if(t==-1.) return -k;
    if(t>1.) return k+.5*log(t)*log(t)-log_value(1/t);
    if(t<-.5) return -k+log(-t)*log1p(t)-log_value(-1-t);
    if(t>.5) return .5*log1p(t)*log1p(t)-log_value(-t/(1+t));
    double y=0;
    for(int n=52;n;n--) y=t*(1./(n*n)-y);
    return y;
}
static E log_pair(E l,E h) {
    if(l==h) return z();
    E pi=sq(cas_pi());
    if((zero(l) || isint(l,-1) || isint(l,1)) &&
       (zero(h) || isint(h,-1) || isint(h,1))) {
        int a=num(l),b=num(h);
        int q=(b<0?-2:b)-(a<0?-2:a);
        return divide(cas_scale(q<0?-1:1,pi),integer(12/(q<0?-q:q)));
    }
    double a=scalar(l),b=scalar(h);
    if(a< -1 || b< -1) return 0;
    return real(log_value(b)-log_value(a));
}

/* B_n=G(u)-Taylor_{n-1}(G,0). Return the primitive of B_n/u^n
   normalized to vanish at zero. Integration by parts lowers n.
   For G=ln(1+u), B'_n=(-u)^(n-1)/(1+u); at -1 combine the
   logarithmic terms BEFORE evaluating their common finite limit. */
static E basis(int k,int n,E u) {
    if(zero(u)) return z();
    /* On very short intervals the closed form subtracts almost equal
       values, then divides that difference by u^(n-1). Integrate the
       Taylor tail directly instead. At |u|<=1/4 the omitted part is
       less than |u|*(1/4)^32/(1-1/4). */
    if(op(u)==NUM && fabs(scalar(u))<=(n==1?1e-4:.25)) {
        double v=scalar(u),t=1.,fact=1.,a=0;
        for(int j=1;j<n+32;j++) {
            fact*=j;
            if(j<n) continue;
            double c=k==LOG?(j%2?1.:-1.)/j:
                     k==EXP?1./fact:(j%2==(k==SIN)?(j&2?-1.:1.)/fact:0.);
            t*=v;
            a+=t*c/(j-n+1);
        }
        return real(a);
    }
    if(n==1) {
        if(k==SIN) return unary(SINT,u);
        E a=unary(ABS,u);
        E v=unary(k==EXP?EINT:CINT,k==EXP?u:a);
        return sub(sub(v,unary(LOG,a)),node(EULERG,0,0));
    }
    E y=z();
    if(k==LOG) {
        for(int j=n-1;j>0;j--) y=mul(u,add(y,rat(j%2?1:-1,j)));
        E p=ipow(u,n-1),a=divide(y,p);
        if(!isint(u,-1)) {
            E m=sub(integer(n%2?1:-1),divide(one(),p));
            a=cas_add_mul(a,m,unary(LOG,add(one(),u)));
        }
        return divide(a,integer(n-1));
    }
    int fact=1;
    for(int j=0;j<n;j++) {
        int c=k==EXP?1:(j%2==(k==SIN)?(j&2?-1:1):0);
        if(j) fact*=j;
        if(c) y=cas_add_mul(y,rat(c,fact),ipow(u,j));
    }
    E tail=divide(sub(unary(k,u),y),ipow(u,n-1));
    E lower=basis(k==EXP?EXP:k==COS?SIN:COS,n-1,u);
    return divide(sub(k==COS?neg(lower):lower,tail),integer(n-1));
}
enum { DEG=9, PARTS=8 };
typedef struct { E a,scale; int k; } Function;
typedef struct { E x,lo,hi,poly; int count; Function term[PARTS]; } Sum;
static bool collect(Sum *s,E f,E c) {
    tick();
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==ADD || k==SUB)
        return collect(s,a,c) && collect(s,b,k==ADD?c:neg(c));
    if(k==NEG) return collect(s,a,neg(c));
    if(k==MUL && !depends(a,s->x)) return collect(s,b,mul(c,a));
    if((k==MUL || k==DIV) && !depends(b,s->x)) return collect(s,a,binary(k,c,b));
    if(!depends(f,s->x) || polynomial_order(f,s->x)>=0) {
        s->poly=cas_add_mul(s->poly,c,f);
        return true;
    }
    if(s->count==PARTS || (k!=EXP && k!=LOG && k!=SIN && k!=COS && k!=SQRT) ||
       polynomial_order(a,s->x)<1) return false;
    s->term[s->count++]=(Function){a,c,k};
    return true;
}
static E integral(int k,int n,E a,E b) {
    if((k==SIN || k==COS) && zero(add(a,b)))
        return n%2==(k==SIN)?cas_scale(2,basis(k,n,b)):z();
    if(n==1 && (k==EXP || k==COS) && op(a)==NUM && op(b)==NUM &&
       fabs(scalar(a))>1e-4 && fabs(scalar(b))>1e-4) {
        int fn=k==EXP?EINT:CINT;
        if(k==COS) { a=unary(ABS,a); b=unary(ABS,b); }
        E t=unary(LOG,unary(ABS,divide(b,a)));
        return sub(sub(unary(fn,b),unary(fn,a)),t);
    }
    return sub(basis(k,n,b),basis(k,n,a));
}
static E remainder_integral(const Sum *s,Function g,E r,int n) {
    E m=diff(g.a,s->x),a=subst(g.a,s->x,r);
    if(g.k==LOG) {
        if(cas_exact_num(a)<=0 || !cas_exact_num(m)) return 0;
        m=divide(m,a);
    }
    E l=mul(m,sub(s->lo,r)),h=mul(m,sub(s->hi,r));
    E y;
    if(g.k==LOG) {
        if(op(l)!=NUM || op(h)!=NUM || num(l)<-den(l) || num(h)<-den(h)) return 0;
        y=n==1?log_pair(l,h):integral(LOG,n,l,h);
    } else if(g.k==EXP) y=mul(unary(EXP,a),integral(EXP,n,l,h));
    else {
        E c=unary(g.k,a),d=unary(g.k==SIN?COS:SIN,a);
        if(g.k==COS) d=neg(d);
        y=zero(c)?z():mul(c,integral(COS,n,l,h));
        if(!zero(d)) y=cas_add_mul(y,d,integral(SIN,n,l,h));
    }
    return y?mul(g.scale,mul(ipow(m,n-1),y)):0;
}
/* 1/Q = sum_{r,j} d[r,j]/(x-r)^j. At every r the principal
   polynomial of the other summands exactly cancels the one coming
   from the elementary functions. A polynomial numerator of degree
   below deg Q therefore needs no separate primitive. */
static __attribute__((noinline)) E affine(const Sum *s,E numerator,const QPoly *den,bool force) {
    if(polynomial_order(s->poly,s->x)>=den->d) return 0;
    for(int i=0;i<s->count;i++) {
        Function t=s->term[i];
        if(t.k==SQRT || polynomial_order(t.a,s->x)!=1) return 0;
        E c=diff(t.a,s->x);
        if(!cas_strict_sign(c)) return 0;
        if(t.k==LOG && (cas_exact_num(subst(t.a,s->x,s->lo))<0 ||
                       cas_exact_num(subst(t.a,s->x,s->hi))<0)) return 0;
    }
    E roots[DEG],out=z();
    int count=0;
    bool contact=false;
    QPoly h,q=*den;
    while(q.d) {
        if(q.d==1) h=q;
        else if(rational_factor(q.c,q.d,h.c)!=1) return 0;
        h.d=1;
        E r=divide(neg(h.c[0]),h.c[1]);
        if(op(r)!=NUM) return 0;
        if(risch_cut_compare(r,s->lo)>=0 && risch_cut_compare(r,s->hi)<=0) contact=true;
        /* Retain the established zero-centred Fourier moments. */
        if(!count && zero(r) && !force && s->count==1 && s->term[0].k!=LOG) {
            int k=s->term[0].k;
            bool centered=(k==SIN || k==COS) && zero(subst(s->term[0].a,s->x,z()));
            for(int i=0;centered && i<den->d;i++) centered=zero(den->c[i]);
            if(centered || (den->d==1 && zero(subst(s->term[0].a,s->x,z())))) return 0;
        }
        roots[count++]=r;
        if(!qp_div(&q,&q,&h)) return 0;
    }
    if(!contact) return 0;
    for(int i=0;i<count;i++) {
        E r=roots[i];
        if(!r) continue;
        int n=1;
        for(int j=i+1;j<count;j++) if(roots[j]==r) { roots[j]=0; n++; }
        for(int j=0;j<s->count;j++) if(s->term[j].k==LOG &&
           cas_exact_num(subst(s->term[j].a,s->x,r))<=0) return 0;
        bool inside=risch_cut_compare(r,s->lo)>=0 && risch_cut_compare(r,s->hi)<=0;
        E f=numerator,jet[DEG];
        int fact=1;
        for(int j=0;j<n;j++) {
            if(j) fact*=j;
            E v=subst(f,s->x,r);
            if(inside && !zero(v)) return 0;
            jet[j]=divide(v,integer(fact));
            if(j+1<n) f=diff(f,s->x);
        }
        /* Coefficients of 1/(Q(r+h)/h^n), computed by triangular
           power series division. The first nonzero term is exact. */
        q=*den;
        for(int j=0;j<q.d;j++) for(int k=q.d-1;k>=j;k--) {
            q.c[k]=cas_add_mul(q.c[k],r,q.c[k+1]);
            if(op(q.c[k])!=NUM) return 0;
        }
        if(zero(q.c[n])) return 0;
        E d[DEG];
        for(int j=0;j<n;j++) {
            E t=integer(!j);
            for(int k=1;k<=j && k+n<=q.d;k++) t=cas_sub_mul(t,d[j-k],q.c[n+k]);
            d[j]=divide(t,q.c[n]);
            if(op(d[j])!=NUM) return 0;
            if(zero(d[j])) continue;
            /* Only poles strictly OUTSIDE the interval may contribute
               ordinary rational terms to the integral. */
            if(!inside) for(int m=0;m<n-j;m++) if(!zero(jet[m])) {
                int e=m+j+1-n;
                E a=sub(s->lo,r),b=sub(s->hi,r);
                E t=e?divide(sub(ipow(b,e),ipow(a,e)),integer(e)):
                      unary(LOG,divide(b,a));
                out=cas_add_mul(out,mul(d[j],jet[m]),t);
            }
            for(int k=0;k<s->count;k++) {
                E v=remainder_integral(s,s->term[k],r,n-j);
                if(!v) return 0;
                out=cas_add_mul(out,d[j],v);
            }
        }
    }
    return out;
}
/* Test for an open interval on which p is positive. The domain
   check is global: two positive endpoints alone do not suffice. */
static int positive(const QPoly *p,const Sum *s) {
    QPoly a={.d=1,.c={neg(s->lo),one()}};
    QPoly b={.d=1,.c={s->hi,integer(-1)}};
    const QPoly *v[]={p,&a,&b};
    return qp_common_interval(v,3);
}
static E log_ratio(E u,E v) {
    /* u=1+v>0. Around zero truncate ln(1+v)/v with an absolute
       error below 1e-18. Away from zero use u itself to retain
       small values at the logarithmic endpoint. */
    E a=z();
    for(int i=10;i>0;i--) a=cas_add_mul(rat(i%2?1:-1,i),v,a);
    return piece(node(LT,unary(ABS,v),rat(1,64)),a,divide(unary(LOG,u),v));
}
/* For g(x)=c+kD(x), all zeros of D (including multiple and
   irrational zeros) are treated at once. Evaluate the divided
   difference in the argument of G, without subtracting rounded
   values G(g) and G(c). Domain certification precedes quadrature. */
static __attribute__((noinline)) E compound(const Sum *s,QPoly *d,bool second,bool square) {
    if(s->count!=1 || d->d<1) return 0;
    Function f=s->term[0];
    QFrac g;
    if(!qf_read(f.a,s->x,&g) || g.q.d || g.p.d!=d->d) return 0;
    E k=divide(g.p.c[d->d],d->c[d->d]);
    if(!cas_exact_num(k)) return 0;
    for(int i=1;i<d->d;i++) if(!zero(sub(g.p.c[i],mul(k,d->c[i])))) return 0;
    E c=sub(g.p.c[0],mul(k,d->c[0]));
    if(op(c)!=NUM || ((f.k==SQRT || f.k==LOG) && num(c)<=0)) return 0;
    E u=mul(k,qp_expr(d,s->x));
    E val=unary(f.k,c),error=cas_add_mul(s->poly,f.scale,val);
    E slope=0,v=0;
    if(f.k==SIN || f.k==COS)
        slope=f.k==SIN?unary(COS,c):neg(unary(SIN,c));
    if(f.k==SQRT) slope=divide(one(),cas_scale(2,val));
    if(second && !square) {
        if(!slope) return 0;
        error=cas_add_mul(error,mul(f.scale,slope),u);
    }
    if(!zero(error) && (!qf_read(error,s->x,&g) || !qp_zero(&g.p))) return 0;
    if(!qf_read(f.a,s->x,&g)) return 0;
    if(f.k==LOG || f.k==SQRT) {
        if(!qp_scale(&g.p,integer(-1))) return 0;
        int bad=positive(&g.p,s);
        if(bad==1) return fail("Outside real domain");
        if(bad) return 0;
    }
    if(!zero(subst(u,s->x,s->lo)) && !zero(subst(u,s->x,s->hi))) {
        /* Count repeated zeros as well: after division by gcd(D,D')
           each real zero changes sign. */
        QPoly h;
        if(!qp_deriv(&h,d) || !qp_gcd(&h,d,&h) || !qp_div(d,d,&h) ||
           positive(d,s)!=1 || !qp_scale(d,integer(-1)) || positive(d,s)!=1) return 0;
    }
    if(f.k==SQRT) {
        E y=add(unary(SQRT,f.a),val);
        v=second && !square?divide(neg(slope),sq(y)):divide(one(),y);
    } else if(f.k==LOG) {
        if(second && !square) return 0;
        v=divide(log_ratio(divide(f.a,c),divide(u,c)),c);
    } else if(f.k==EXP) {
        if(second && !square) return 0;
        E tail=divide(sub(unary(EXP,u),one()),u);
        v=mul(val,piece(node(EQ,u,z()),one(),tail));
    } else {
        E tail=mul(val,sub(unary(COS,u),one()));
        if(second && !square) {
            if(!zero(slope)) return 0;
            v=piece(node(EQ,u,z()),mul(val,rat(-1,2)),divide(tail,sq(u)));
        } else {
            tail=cas_add_mul(tail,slope,unary(SIN,u));
            v=piece(node(EQ,u,z()),slope,divide(tail,u));
        }
    }
    E weight=mul(f.scale,second && !square?sq(k):k);
    if(square) { weight=sq(weight); v=sq(v); }
    return mul(weight,quadrature(v,s->x,scalar(s->lo),scalar(s->hi)));
}

static __attribute__((noinline)) E quotient(E f,E x,E lo,E hi,bool force) {
    if(op(f)!=DIV || !depends(left(f),x) || op(lo)!=NUM || op(hi)!=NUM ||
       polynomial_order(right(f),x)<1 || contains_kind(f,REAL)) return 0;
    QFrac d;
    if(!qf_read(right(f),x,&d) || d.q.d || !d.p.d) return 0;
    if(polynomial_order(left(f),x)>=0) {
        int degree=d.p.d;
        if(degree<2 || !qf_read(f,x,&d) || d.q.d>=degree) return 0;
        return cas_interval(qf_expr(&d,x),x,lo,hi);
    }
    Sum s={.x=x,.lo=lo,.hi=hi,.poly=z()};
    E a=left(f),b=right(f);
    bool second=op(b)==POW && isint(right(b),2);
    bool square=second && op(a)==POW && isint(right(a),2);
    E rest=0;
    /* Divide a polynomial weight before matching the singular part.
       The quotient is a regular moment; only a constant remainder is
       admitted here. */
    if(!square && op(a)==MUL && d.p.d==1) {
        E w=left(a),g=right(a);
        if(op(w)==LOG || op(w)==EXP || op(w)==SIN || op(w)==COS) { E t=g; g=w; w=t; }
        if((op(g)==LOG || op(g)==EXP || op(g)==SIN || op(g)==COS) &&
           polynomial_order(left(g),x)==1 && polynomial_order(w,x)>0) {
            QFrac weight;
            QPoly q;
            if(!qf_read(w,x,&weight) || weight.q.d || !qp_divrem(&weight.p,&d.p,&q)) return 0;
            if(zero(weight.p.c[0])) return 0;
            a=mul(weight.p.c[0],g);
            rest=mul(qp_expr(&q,x),g);
        }
    }
    if(!collect(&s,square?left(a):a,one()) || !s.count) return 0;
    if(!square && d.p.d<=DEG && polynomial_order(s.term[0].a,x)==1 &&
       s.term[0].k!=SQRT) {
        E y=affine(&s,a,&d.p,force || rest);
        return rest && y?add(y,cas_interval(rest,x,lo,hi)):y;
    }
    if(rest) return 0;
    int dim=polynomial_order(s.term[0].a,x);
    if(dim==1 && ((!second && s.term[0].k==SQRT) ||
       (square && (s.term[0].k==SIN || s.term[0].k==COS) && left(b)==x))) return 0;
    if(!square && dim==d.p.d) second=false;
    if(second && (!qf_read(left(b),x,&d) || d.q.d)) return 0;
    return compound(&s,&d.p,second,square);
}
static E decide(E f,E x,E lo,E hi,bool force) {
    int k=op(f);
    if(k==NEG) {
        E v=decide(left(f),x,lo,hi,force);
        return v?neg(v):0;
    }
    if((k==ADD || k==SUB) && op(left(f))==DIV && op(right(f))==DIV) {
        E a=left(f),b=right(f);
        if(right(a)==right(b))
            return quotient(node(DIV,binary(k,left(a),left(b)),right(a)),x,lo,hi,true);
        E u=quotient(a,x,lo,hi,true);
        E v=u?quotient(b,x,lo,hi,true):0;
        return v?binary(k,u,v):0;
    }
    return quotient(f,x,lo,hi,force);
}
E cas_removable73(E f,E x,E lo,E hi) {
    if(!contains_kind(f,DIV)) return 0;
    CasCheckpoint c=cas_checkpoint();
    E y=decide(f,x,lo,hi,false);
    scratch_release(c.mem);
    return retain_expr(c.pool,y);
}
/* A finite removable pole with an arbitrary real frequency. The
   original numerator must vanish at every order below n, identically
   in the parameters. A constant frequency contributes no remainder. */
E cas_param_holes77(E f,E x,E lo,E hi){
    if(op(f)!=DIV || !(contains_kind(f,COS) || contains_kind(f,EXP) || contains_kind(f,SIN)) ||
       op(lo)!=NUM || op(hi)!=NUM || !cas_sum_parameters(f,x) || cas_degrees() ||
       contains_kind(f,IMAG) || contains_kind(f,REAL) || contains_kind(f,LOG) ||
       contains_kind(f,INF) || contains_kind(f,PIECE) || contains_kind(f,SQRT)) return 0;
    E d=right(f),a=left(f);
    int n=1;
    if(op(d)==POW && cas_exact_den(right(d))==1){
        n=num(right(d));d=left(d);
    }
    if(n<1 || n>6 || polynomial_order(d,x)!=1 || contains_kind(a,DIV)) return 0;
    E p=diff(d,x),q=subst(d,x,z());
    if(!cas_exact_num(p) || op(q)!=NUM) return 0;
    E r=divide(neg(q),p);
    if(op(r)!=NUM || risch_cut_compare(lo,r)>0 || risch_cut_compare(hi,r)<0) return 0;
    Sum s={.x=x,.lo=lo,.hi=hi,.poly=z()};
    if(!collect(&s,a,one()) || !s.count || polynomial_order(s.poly,x)>=n) return 0;
    for(int j=0;j<s.count;j++)
        if(polynomial_order(s.term[j].a,x)!=1) return 0;
    E v=a;
    for(int j=0;j<n;j++){
        if(!zero(subst(v,x,r))) return 0;
        if(j+1<n) v=diff(v,x);
    }
    E result=z();
    for(int j=0;j<s.count;j++){
        Function g=s.term[j];
        E m=diff(g.a,x);
        if(zero(m)) continue;
        E y=remainder_integral(&s,g,r,n);
        if(!y) return 0;
        if(contains_kind(m,VAR) && !(n==1 && g.k==SIN && zero(subst(g.a,x,r))))
            y=piece(node(EQ,m,z()),z(),y);
        result=add(result,y);
    }
    return divide(result,ipow(p,n));
}
