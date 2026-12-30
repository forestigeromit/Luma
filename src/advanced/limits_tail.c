#include <stdlib.h>
/* Asymptotic arithmetic at positive infinity. Keep the exponential
   scales until after products have cancelled, followed by a finite
   Poincare expansion with an explicit order on the unknown remainder.

   exp(A X^2 + B X ln X + C X + F) D^X X^P pi^Q sqrt(H)
                    * (sum(c[i] X^-i, i=0..n-1) + O(X^-n ln(X)^k))

   for some finite k. All stored values are rational. Never interpret a
   truncated zero as an identity, or use a rounded coefficient for sign. */
#include "qfield.h"

enum { A,B,C,P,Q,F,D,H,ORDER=11 };
typedef struct { E s[8],c[ORDER]; int n; bool log; } Tail;
static E z(void) { return integer(0); }
static E o(void) { return integer(1); }
static E calc(int k,E a,E b) {
    if(!a || !b || (k==DIV && !num(b))) return 0;
    E t=binary(k,a,b);
    return op(t)==NUM?t:0;
}
static E times(E a,E b) { return calc(MUL,a,b); }
static E plus(E a,E b) { return calc(ADD,a,b); }
static E ratio(E a,E b) { return calc(DIV,a,b); }
static void init(Tail *a) {
    for(int j=0;j<8;j++) a->s[j]=j<D?z():o();
    for(int j=0;j<ORDER;j++) a->c[j]=j?z():o();
    a->n=ORDER; a->log=true;
}
static bool trim(Tail *r) {
    int k=0;
    while(k<r->n && !num(r->c[k])) k++;
    if(k) {
        r->n-=k;
        memmove(r->c,r->c+k,r->n*sizeof(E));
        r->s[P]=calc(SUB,r->s[P],integer(k));
    }
    return r->s[P]!=0;
}
/* For pure products retain c[0] exp(sum(c[j]/X^j,j>=1)).
   Cancelling the logarithms before exponentiating keeps exact
   rational intermediates substantially smaller in Gamma ratios. */
static void ordinary(Tail *a) {
    if(!a->log) return;
    a->log=false;
    E log[ORDER];
    for(int j=1;j<a->n;j++) {
        log[j]=times(integer(j),a->c[j]);
        E t=z();
        for(int i=1;i<=j;i++) t=plus(t,times(log[i],a->c[j-i]));
        if(!(a->c[j]=ratio(t,integer(j)))) { a->n=j; break; }
    }
}
static void change_sign(Tail *a) {
    for(int i=0;i<a->n && (!i || !a->log);i++) a->c[i]=neg(a->c[i]);
}
static bool product(Tail *a,Tail *b,bool div) {
    if(div && !b->n) return fail("Limit unresolved");
    for(int i=0;i<8;i++)
        if(!(a->s[i]=calc(i<D?(div?SUB:ADD):(div?DIV:MUL),a->s[i],b->s[i]))) return false;
    if(a->log && b->log) {
        if(a->n>b->n) a->n=b->n;
        for(int i=0;i<a->n;i++) {
            int op=i?(div?SUB:ADD):(div?DIV:MUL);
            if(!(a->c[i]=calc(op,a->c[i],b->c[i]))) { a->n=i; break; }
        }
        return true;
    }
    ordinary(a); ordinary(b);
    E t[ORDER];
    if(a->n>b->n) a->n=b->n;
    for(int i=0;i<a->n;i++) {
        E c=div?a->c[i]:z();
        for(int j=div;j<=i;j++) {
            E v=times(b->c[j],div?t[i-j]:a->c[i-j]);
            c=calc(div?SUB:ADD,c,v);
        }
        if(div) c=ratio(c,b->c[0]);
        if(!c) { a->n=i; break; }
        t[i]=c;
    }
    memcpy(a->c,t,a->n*sizeof(E));
    return true;
}
static bool combine(Tail *a,Tail *b,int k) {
    ordinary(a); ordinary(b);
    for(int i=0;i<8;i++) if(i!=P && i!=H && a->s[i]!=b->s[i]) return false;
    E gap=calc(SUB,a->s[P],b->s[P]);
    if(!gap || den(gap)!=1) return false;
    if(num(gap)<0) {
        Tail tmp=*a; *a=*b; *b=tmp;
        if(k==SUB) {
            change_sign(a);
            k=ADD;
        }
    }
    int h=abs(num(gap));
    if(h>=a->n) return true;
    E t=ratio(b->s[H],a->s[H]);
    if(!t || op(t=unary(SQRT,t))!=NUM) return false;
    if(a->n>b->n+h) a->n=b->n+h;
    for(int i=h;i<a->n;i++) {
        E c=calc(k,a->c[i],times(t,b->c[i-h]));
        if(!c) { a->n=i; break; }
        a->c[i]=c;
    }
    return trim(a);
}

/* For Gamma(d X+b), the logarithm of the correction to Stirling
   has coefficient (-1)^(j+1) B_(j+1)(b)/(j(j+1)d^j).
   Exponentiate by differentiating the formal series. */
static bool stirling(Tail *a,E d,E b) {
    if(num(d)<=0) return false;
    E p=calc(SUB,b,rat(1,2)),v=times(integer(2),p);
    if(!v || (!isint(d,1) && den(v)!=1)) return false;
    a->s[B]=d; a->s[C]=neg(d); a->s[D]=calc(POW,d,d);
    a->s[P]=p; a->s[Q]=rat(1,2); a->s[H]=times(integer(2),calc(POW,d,v));
    if(!a->s[D] || !a->s[H]) return false;
    static const int8_t bm[]={1,-2,6,0,-30,0,42,0,-30,0,66,0};
    E denom=o();
    for(int j=1;j<ORDER;j++) {
        E val=o(); int bin=1;
        for(int i=1;i<=j+1;i++) {
            bin=bin*(j+2-i)/i;
            val=times(val,b);
            if(bm[i]) val=plus(val,rat(i==10?5*bin:bin,bm[i]));
        }
        denom=times(denom,d);
        E c=integer((j%2?j:-j)*(j+1));
        if(!(a->c[j]=ratio(val,times(c,denom)))) { a->n=j; break; }
    }
    return true;
}
static bool polynomial(E f,E x,E *c) {
    QFrac q;
    int k=polynomial_order(f,x);
    if(k<0 || k>2 || !qf_read(f,x,&q) || q.q.d || q.p.d>2) return false;
    for(int i=0;i<=2;i++) c[i]=qp_at(&q.p,i);
    return true;
}
/* After removing e^z/z from Ei, and e^(+/-z^2)/(z sqrt(pi))
   from erfi and erfc, integration by parts gives these recurrences. */
static bool special(Tail *r,int k,E u,E x,int erfc) {
    E c[3];
    if(!polynomial(u,x,c) || num(c[2]) || !num(c[1])) return false;
    E d=c[1];
    if(k==GAMMA_FN) return stirling(r,d,c[0]);
    r->log=false;
    int step=k==EINT?1:2;
    E scale=d;
    if(step==1) r->s[C]=d;
    else {
        if(k==ERF_FN && (!erfc || (num(d)>0)!=(erfc>0))) return false;
        scale=times(d,d);
        if(!scale) return false;
        r->s[Q]=rat(-1,2);
        r->s[A]=k==ERF_FN?neg(scale):scale;
        scale=times(integer(2),r->s[A]);
    }
    r->s[P]=integer(-1);
    if(!(r->c[0]=ratio(o(),d))) return false;
    for(int j=step;j<ORDER;j+=step) {
        E v=integer(step==1?j:j-1);
        E t=ratio(times(v,r->c[j-step]),scale);
        if(!t) { r->n=j; break; }
        r->c[j]=t;
    }
    if(num(c[0])) {
        /* Re-expand each (X+b/d)^(-k-1) in inverse powers of X.
           The coefficient at j is a binomial transform. Descend so
           earlier terms remain intact if a late rational overflows. */
        E h=ratio(neg(c[0]),d);
        int sign=k==ERF_FN?-1:1;
        if(step==1) r->s[F]=c[0];
        else {
            r->s[C]=times(times(integer(2*sign),d),c[0]);
            r->s[F]=times(times(integer(sign),c[0]),c[0]);
        }
        if(!h || !r->s[C] || !r->s[F]) return false;
        for(int j=r->n-1;j>0;j--) {
            E t=r->c[0];
            int bin=1;
            for(int i=1;i<=j;i++) {
                bin=bin*(j+1-i)/i;
                t=plus(times(h,t),times(integer(bin),r->c[i]));
            }
            if(t) r->c[j]=t;
            else r->n=j;
        }
    }
    return true;
}
extern E cas_even_bern629(int);
/* For n=0 put exp(ψ(dX+b)) in the product of logarithm
   arguments. For n>0 differentiate its log series exactly n times,
   including the leading derivative of ln(dX). */
static bool psi_tail(Tail *a,E order,E arg,E x) {
    E v[3];
    if(cas_exact_den(order)!=1 || num(order)<0 || num(order)>12 ||
       !polynomial(arg,x,v) || num(v[2]) || num(v[1])<=0) return false;
    E d=v[1],b=v[0],denom=o(),lead=o();
    int n=num(order);
    init(a);
    if(!n) { a->s[P]=o();a->c[0]=d; }
    else {
        a->log=false;a->s[P]=integer(-n);
        for(int i=1;i<=n;i++) {
            denom=times(denom,d);
            if(i>1) lead=times(lead,integer(1-i));
        }
        if(!(a->c[0]=ratio(lead,denom))) return false;
    }
    for(int j=1;j<ORDER;j++) {
        E t=o(); int bin=1;
        for(int i=1;i<=j;i++) {
            bin=bin*(j+1-i)/i;
            t=times(t,b);
            if(i==1) t=plus(t,rat(-bin,2));
            else if(!(i&1)) t=plus(t,times(integer(bin),cas_even_bern629(i)));
        }
        denom=times(denom,d);
        for(int i=0;i<n;i++) t=times(t,integer(-j-i));
        a->c[j]=ratio(t,times(integer(j%2?j:-j),denom));
        if(!a->c[j]) { a->n=j;break; }
    }
    return true;
}
static bool read_tail(Tail *a,E f,E x);
/* Collect additive logarithms in the product domain. Check positivity
   on each original factor before combining. This prevents two negative
   arguments from passing a domain test on their quotient. */
static bool factors(Tail *r,E f,E x) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E u=view_f.x,v=view_f.y;
    if(k==PSI720 && isint(u,0)) return psi_tail(r,u,v,x);
    if(k==ADD || k==SUB) {
        if(!factors(r,u,x)) return false;
        int mem=scratch_mark();
        Tail *t=scratch_try(sizeof *t);
        if(!t || !factors(t,v,x) || !product(r,t,k==SUB)) return false;
        scratch_release(mem);
        return true;
    }
    if(k==MUL && op(v)==LOG) { E t=u; u=v; v=t; }
    if(k==LOG) return read_tail(r,u,x) && r->n && num(r->c[0])>0;
    if((k==MUL || k==DIV) && op(u)==LOG) {
        E a=left(u);
        if(k==DIV) {
            if(op(v)!=NUM || !(v=ratio(o(),v))) return false;
        }
        if(a!=x && (!read_tail(r,a,x) || !r->n || num(r->c[0])<=0)) return false;
        return read_tail(r,node(POW,a,v),x);
    }
    return read_tail(r,node(EXP,f,0),x);
}
/* For F=ln(U), U approaching one, use U F'=U'. */
static bool logarithms(Tail *a,E f,E x) {
    if(!factors(a,f,x) || !a->n || num(a->s[B]) || !isint(a->s[D],1)) return false;
    if(num(a->s[A]) || num(a->s[C])) {
        bool q=num(a->s[A])!=0;
        E v=a->s[q?A:C];
        init(a);
        a->s[P]=integer(q?2:1); a->c[0]=v; a->n=1;
        return true;
    }
    if(num(a->s[P]) || num(a->s[Q]) || num(a->s[F]) ||
       !isint(times(a->s[H],times(a->c[0],a->c[0])),1)) return false;
    a->s[H]=o();
    E c=a->c[0]; a->c[0]=z();
    if(a->log) { a->log=false; return trim(a); }
    for(int i=1;i<a->n;i++) {
        a->c[i]=ratio(a->c[i],c);
        if(!a->c[i]) { a->n=i; break; }
    }
    E t[ORDER]={z()};
    for(int i=1;i<a->n;i++) {
        E v=z();
        for(int j=1;j<i;j++)
            v=plus(v,times(integer(j),times(t[j],a->c[i-j])));
        if(!(t[i]=calc(SUB,a->c[i],ratio(v,integer(i))))) { a->n=i; break; }
    }
    memcpy(a->c,t,a->n*sizeof(E));
    return trim(a);
}
static bool loghead(E f) {
    while(op(f)==ADD || op(f)==SUB) f=left(f);
    return (op(f)==PSI720 && isint(left(f),0)) || op(f)==LOG || ((op(f)==MUL || op(f)==DIV) &&
        (op(left(f))==LOG || (op(f)==MUL && op(right(f))==LOG)));
}
/* Combine a regular sine/cosine of c/X with a special-function
   tail without dropping the first correction in a difference. */
static bool small_angle(Tail *r,E arg,E x,int sine) {
    QFrac q;
    if(!qf_read(arg,x,&q) || q.p.d || q.q.d!=1 || num(q.q.c[0])) return false;
    E c=ratio(q.p.c[0],q.q.c[1]);
    if(!c || !num(c)) return false;
    r->log=false;
    if(sine) { r->s[P]=integer(-1); r->c[0]=c; }
    E d=times(neg(c),c);
    for(int j=2;j<ORDER;j+=2) {
        E t=ratio(times(d,r->c[j-2]),integer((j+sine)*(j+sine-1)));
        if(!t) { r->n=j; break; }
        r->c[j]=t;
    }
    return true;
}
static bool read_tail(Tail *a,E f,E x) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E u=view_f.x,v=view_f.y;
    init(a);
    if(f==x) { a->s[P]=o(); return true; }
    if(k==NUM && num(f)) { a->c[0]=f; return true; }
    if(k==EULER) { a->s[F]=o(); return true; }
    if(k==PI) { a->s[Q]=o(); return true; }
    if(k==SIN || k==COS) return small_angle(a,u,x,k==SIN);
    if(k==PSI720 && !isint(u,0)) return psi_tail(a,u,v,x);
    if(k==GAMMA_FN || k==ERFI_FN || k==EINT) return special(a,k,u,x,0);
    if(k==EXP) {
        E c[3];
        if(!polynomial(u,x,c)) return false;
        a->s[F]=c[0];
        a->s[A]=c[2]; a->s[C]=c[1];
        return true;
    }
    if(k==LOG || ((k==ADD || k==SUB) && (loghead(u) || loghead(v)))) {
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        if(logarithms(a,f,x)) return true;
        cas_rewind(mem,saved);
        if(k==LOG) return false;
    }
    if(k==NEG) {
        if(!read_tail(a,u,x)) return false;
        change_sign(a);
        return true;
    }
    if(k==SQRT || k==POW) {
        E p=k==SQRT?rat(1,2):v;
        if(op(p)==DIV && op(left(p))==NUM && (right(p)==x ||
           (op(right(p))==MUL && right(right(p))==x && op(left(right(p)))==NUM))) {
            /* X-th roots leave a relative O(log(X)/X) remainder. */
            if(!read_tail(a,u,x) || !a->n || num(a->c[0])<=0) return false;
            E q=right(p)==x?left(p):ratio(left(p),left(right(p)));
            E b=times(q,a->s[B]),c=times(q,a->s[C]);
            E d=a->s[D],l=times(q,a->s[A]);
            if(!q) return false;
            while(!(den(q)%2)) {
                if(op(d=unary(SQRT,d))!=NUM) return false;
                q=rat(num(q),den(q)/2);
            }
            d=calc(POW,d,q);
            init(a);
            a->n=1; a->s[P]=b; a->s[F]=c; a->c[0]=d; a->s[C]=l;
            return b && c && d && l;
        }
        if(op(p)!=NUM) {
            E c[3];
            if(!polynomial(p,x,c) || num(c[2])) return false;
            if(u==x) { a->s[B]=c[1]; a->s[P]=c[0]; return true; }
            if(op(u)==MUL && right(u)==x && cas_exact_num(left(u))>0) {
                /* (d*X)^(a*X+b), X positive. Keep d^b with the
                   constant square-root factor even when b is a half. */
                E d=left(u),p=times(integer(2),c[0]);
                if(!p || den(p)!=1) return false;
                a->s[B]=c[1]; a->s[P]=c[0];
                a->s[D]=calc(POW,d,c[1]); a->s[H]=calc(POW,d,p);
                return a->s[D] && a->s[H];
            }
            if(cas_exact_num(u)<=0) return false;
            a->s[D]=calc(POW,u,c[1]); a->c[0]=calc(POW,u,c[0]);
            return a->s[D] && a->c[0];
        }
        if(u==x || op(u)==PI) { a->s[u==x?P:Q]=p; return true; }
        int mark=scratch_mark();
        Tail *r=scratch_try(sizeof(Tail));
        if(!r || !read_tail(r,u,x)) return false;
        if(den(p)==2) {
            for(int i=1;i<ORDER;i++) if(i>=r->n || num(r->c[i])) return false;
            if(!isint(r->s[D],1) || !isint(r->s[H],1) || num(r->c[0])<=0) return false;
            for(int i=0;i<D;i++) if(!(a->s[i]=times(p,r->s[i]))) return false;
            a->s[H]=calc(POW,r->c[0],integer(num(p)));
        } else {
            if(den(p)!=1 || abs(num(p))>32) return false;
            for(int i=0;i<abs(num(p));i++) if(!product(a,r,num(p)<0)) return false;
        }
        scratch_release(mark);
        return a->s[H]!=0;
    }
    if(k<ADD || k>DIV) return false;
    if((k==ADD || k==SUB) && op(u)==ERF_FN && (isint(v,1) || isint(v,-1))) {
        if(!special(a,ERF_FN,left(u),x,k==SUB?num(v):-num(v))) return false;
        change_sign(a);
        return true;
    }
    if((k==ADD || k==SUB) && op(v)==ERF_FN && (isint(u,1) || isint(u,-1))) {
        if(!special(a,ERF_FN,left(v),x,k==SUB?num(u):-num(u))) return false;
        if(k==ADD) change_sign(a);
        return true;
    }
    if(!read_tail(a,u,x)) return false;
    int mem=scratch_mark();
    Tail *b=scratch_try(sizeof *b);
    if(!b || !read_tail(b,v,x)) return false;
    bool ok=k<=SUB?combine(a,b,k):product(a,b,k==DIV);
    scratch_release(mem);
    return ok;
}
static bool has_tail(E f) {
    tick();
    int k=op(f);
    if(k==PSI720 || k==GAMMA_FN || k==ERF_FN || k==ERFI_FN || k==EINT) return true;
    if((k<ADD || k>NEG) && k!=SQRT && k!=LOG && k!=EXP) return false;
    return has_tail(left(f)) || (right(f) && has_tail(right(f)));
}
static E tail_value(Tail a) {
    int d=num(a.s[A]);
    if(!d) d=num(a.s[B]);
    if(!d) {
        d=num(a.s[C]);
        int e=num(a.s[D])-den(a.s[D]);
        if(e && d && (e>0)!=(d>0)) return 0;
        if(!d) d=e;
    }
    if(!d) d=num(a.s[P]);
    if(d<0) return z();
    if(!a.n) return fail("Limit unresolved");
    if(d>0) return num(a.c[0])<0?neg(node(INF,0,0)):node(INF,0,0);
    E t=a.c[0],p=a.s[Q],h=a.s[H],pi=cas_pi();
    if(num(a.s[F])<0) t=divide(t,unary(EXP,neg(a.s[F])));
    else if(num(a.s[F])) t=mul(t,unary(EXP,a.s[F]));
    if(p==rat(1,2)) return mul(t,unary(SQRT,mul(h,pi)));
    if(p==rat(-1,2)) {
        E y=ratio(o(),h);
        if(y && den(y)==1) return divide(t,unary(SQRT,mul(y,pi)));
        return mul(t,unary(SQRT,divide(h,pi)));
    }
    return mul(mul(t,unary(SQRT,h)),power(pi,p));
}

/* A sum of logarithms need not approach zero. If its original
   arguments are all eventually positive, take the limit of their
   balanced product first, retaining the constant Stirling factor. */
static E log_rate(E f,E x) {
    Tail a;
    if(!factors(&a,f,x) || !a.n || num(a.c[0])<=0 || num(a.s[A]) ||
        num(a.s[B]) || num(a.s[C]) || !isint(a.s[D],1)) return 0;
    return a.s[P];
}
static E terminal(E f,E x) {
    CasCheckpoint before=cas_checkpoint();
    if(op(f)==DIV && loghead(left(f)) && loghead(right(f))) {
        E p=log_rate(left(f),x),q=log_rate(right(f),x);
        if(p && q && num(q)) return ratio(p,q);
        cas_rewind(before.mem,before.pool);
    }
    Tail a;
    if(!loghead(f) || !factors(&a,f,x) || !a.n || num(a.c[0])<=0) {
        cas_rewind(before.mem,before.pool);
        if(!read_tail(&a,f,x)) return 0;
        /* Dense powers run out early on even Gaussian expansions.
           A sparse jet carries the next nonzero orders explicitly. */
        if(!a.n && (contains_kind(f,ERF_FN) || contains_kind(f,ERFI_FN))) {
            extern E cas_log_jet710(E,E,E,int);
            E y=cas_log_jet710(f,x,node(INF,0,0),1);
            if(y) return y;
        }
        return tail_value(a);
    }
    E t=tail_value(a);
    if(!t || op(t)==INF) return t;
    if(isint(t,0)) return neg(node(INF,0,0));
    return unary(LOG,t);
}

/* On a positive coordinate, recover a * x^p using exact rationals
   only. Do not simplify a radical with an unknown or negative base. */
static E monomial(E f,E x,E *a) {
    tick();
    if(f==x) { *a=o(); return o(); }
    int k=op(f);
    if(k==NUM && num(f)) { *a=f; return z(); }
    if(k!=NEG && k!=ABS && k!=SQRT && k!=MUL && k!=DIV && k!=POW) return 0;
    E p=monomial(left(f),x,a);
    if(!p) return 0;
    if(k==NEG || k==ABS) {
        *a=unary(k,*a);
        return op(*a)==NUM?p:0;
    }
    if(k==SQRT || k==POW) {
        E q=k==SQRT?rat(1,2):right(f);
        if(op(q)!=NUM || (num(*a)<0 && den(q)>1)) return 0;
        *a=calc(POW,*a,q);
        return *a && num(*a)?times(p,q):0;
    }
    E b,q=monomial(right(f),x,&b);
    if(!q) return 0;
    *a=calc(k,*a,b);
    return *a && num(*a)?calc(k==MUL?ADD:SUB,p,q):0;
}
/* Pick the positive axis t=x^q on which a special argument becomes
   d*t+b. The literal substitution must be valid for the entire input,
   including all the factors that cancel its leading behaviour. */
static E coordinate(E f,E x) {
    tick();
    int k=op(f);
    if(k==PSI720 || k==GAMMA_FN || k==ERF_FN || k==ERFI_FN || k==EINT) {
        E a,u=k==PSI720?right(f):left(f);
        if(op(u)==ADD || op(u)==SUB) {
            if(op(left(u))==NUM) u=right(u);
            else if(op(right(u))==NUM) u=left(u);
        }
        E q=monomial(u,x,&a);
        return q && num(q)?q:0;
    }
    if((k<ADD || k>NEG) && k!=LOG && k!=SQRT) return 0;
    E q=coordinate(left(f),x);
    return q || !right(f)?q:coordinate(right(f),x);
}
static E change_axis(E f,E x,E q) {
    tick();
    if(!depends(f,x)) return f;
    E a,p=monomial(f,x,&a);
    if(p) {
        p=ratio(p,q);
        if(!p) return 0;
        if(!num(p)) return a;
        E v=isint(p,1)?x:node(POW,x,p);
        return isint(a,1)?v:mul(a,v);
    }
    int k=op(f);
    if(k<ADD) return 0;
    E u=change_axis(left(f),x,q);
    if(!u) return 0;
    if(k==LOG && op(u)==POW && left(u)==x && op(right(u))==NUM)
        return mul(right(u),unary(LOG,x));
    E v=right(f)?change_axis(right(f),x,q):0;
    if(right(f) && !v) return 0;
    return node(k,u,v);
}
static E composite(E f,E x,bool local) {
    E q=coordinate(f,x);
    if(!q || (num(q)<0)!=local || isint(q,1)) return 0;
    E g=change_axis(f,x,q);
    return g?terminal(g,x):0;
}
/* Rewrite only a complete logarithmic coordinate. A leftover x
   would have an exponential scale and cannot be treated as constant. */
static E pole_jet(E f,E x,bool local) {
    if(!contains_kind(f,PSI720) &&
       (!contains_kind(f,GAMMA_FN) || (!contains_kind(f,LOG) && !contains_kind(f,POW)))) return 0;
    E inv=divide(o(),x);
    if(!local) f=subst(f,x,inv);
    for(int i=0;i<4;i++){
        extern E cas_pole_jet721(E,E);
        E y=cas_pole_jet721(f,x);
        if(y || !contains_kind(f,LOG)) return y;
        E t=var('~');
        if(t==x || depends(f,t)) break;
        E q=divide(o(),t);
        E g=subst(f,unary(LOG,inv),q);
        g=subst(g,unary(LOG,x),neg(q));
        if(depends(g,x) || !depends(g,t)) break;
        f=subst(g,t,x);
    }
    return 0;
}
E cas_limit_local718(E f,E x) {
    if(!has_tail(f)) return 0;
    CasCheckpoint before=cas_checkpoint();
    E result=composite(f,x,true);
    if(!result){
        cas_rewind(before.mem,before.pool);
        result=pole_jet(f,x,true);
    }
    scratch_release(before.mem);
    return retain_expr(before.pool,result);
}
E cas_limit_tail(E f,E x,int side) {
    if(!has_tail(f)) return 0;
    if(side<0) f=subst(f,x,neg(x));
    CasCheckpoint before=cas_checkpoint();
    E r=terminal(f,x);
    if(r) return r;
    cas_rewind(before.mem,before.pool);
    r=composite(f,x,false);
    if(r) return r;
    cas_rewind(before.mem,before.pool);
    return pole_jet(f,x,false);
}
