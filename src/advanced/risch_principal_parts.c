/* Principal parts of t^s/Q(t)^m at the roots of square-free Q.
   Write H_r(z)=Q(r+z)/z and
      c_j(r)=[z^(m-1-j)] (r+z)^s / H_r(z)^m.
   The four-argument rootsum is sum_r c_0(r) log(t-r). The six-
   argument one is sum_r c_j(r)/(t-r)^h. Form real conjugate pairs.
   Their difference L - sum_{j=1}^{m-1} R(j,j)/j is elementary.
   Its derivative has all the right principal parts, and the rational
   difference vanishes at infinity since 0<=s<m deg Q. */
#include "qfield.h"

static E one(void) { return integer(1); }
static bool whole(E a) {
    return op(a)==WIDE || (cas_exact_den(a)==1);
}
static E trace(E q,E t,E m,E s,E j,E h) {
    return node(POLE_TRACE,t,list((E[]){q,m,s,j,h},j?5:3));
}
static E assemble(E q,E t,E m,E s,E j) {
    E l=trace(q,t,m,s,0,0);
    E term=node(DIV,trace(q,t,m,s,j,j),j);
    return node(SUB,l,cas_finite_sum(term,j,one(),sub(m,one())));
}
/* For a general P, use P(r+z) instead of (r+z)^s. One numerator
   list is shared between both traces. Only constant coefficients
   are admitted so the chain rule below still applies. */
E cas_poly_trace(E q,E t,E m,E coefficients,E avoid) {
    for(const char *c="jklmnprstuvwxyza";*c;c++) {
        E i=var(*c);
        if(i!=avoid && lookup(*c)==i && !depends(t,i))
            return assemble(q,t,m,coefficients,i);
    }
    return 0;
}
/* A list of [order, q0, ..., qd] rows represents the product of
   pairwise coprime square-free polynomials, each to its own order.
   At a root of order n use j=0..n-1, with zero coefficients above
   this range. A single summation up to max(n)-1 then suffices. */
typedef struct {
    int count,degree;
    E rows[ROOT_DEG],unit;
    int64_t shift;
} Poles;

static bool polynomial(E q,QPoly *a) {
    int d=length(q)-1;
    if(d<1 || d>ROOT_DEG) return false;
    a->d=d;
    for(int i=0;i<=d;i++,q=right(q)) {
        a->c[i]=left(q);
        if(op(a->c[i])!=NUM) return false;
    }
    return !isint(a->c[d],0);
}
/* Only comparison with the numerator degree needs the total order.
   Saturate above INT64_MAX, without limiting any one exponent. */
static uint64_t degree(E rows,int64_t *maximum) {
    uint64_t sum=0;
    *maximum=0;
    for(;rows;rows=right(rows)) {
        E r=left(rows);
        uint64_t n=num64(left(r));
        int d=length(r)-2;
        if(n>(uint64_t)*maximum) *maximum=(int64_t)n;
        if(sum>INT64_MAX || n>(INT64_MAX-sum)/d) sum=(uint64_t)INT64_MAX+1;
        else sum+=n*d;
    }
    return sum;
}
static bool validate(E rows,E m,int64_t power) {
    int mem=scratch_mark(),saved=mark(),total=0;
    QPoly *a=scratch(3*sizeof *a);
    bool ok=true;
    for(E u=rows;u && ok;u=right(u)) {
        E r=left(u);
        if(op(r)!=LIST || !whole(left(r)) || num64(left(r))<1 ||
           !polynomial(right(r),a) || (total+=a->d)>ROOT_DEG ||
           !cas_squarefree(a->c,a->d)) { ok=false; break; }
        for(E v=rows;v!=u;v=right(v)) {
            if(!polynomial(right(left(v)),a+1) ||
               !qp_gcd(a+2,a,a+1) || a[2].d) { ok=false; break; }
        }
    }
    cas_rewind(mem,saved);
    int64_t max;
    return ok && degree(rows,&max)>(uint64_t)power && max==num64(m);
}
static E poly_eval(E q,E t) {
    E y=integer(0);
    for(int i=length(q)-1;i>=0;i--) y=add(mul(t,y),nth(q,i));
    return y;
}
/* Products in the numerator need no square-free or coprimality
   condition. Bound every degree before multiplying by its order. */
static int64_t source_degree(E a) {
    bool grouped=op(left(a))==LIST;
    int64_t total=0;
    do {
        E r=grouped?left(a):a;
        int64_t n=1;
        if(grouped) {
            if(op(r)!=LIST || !whole(left(r)) || (n=num64(left(r)))<1) return -1;
            r=right(r);
        }
        int d=length(r)-1;
        if(d<0 || (grouped && (d<1 || d>ROOT_DEG || isint(nth(r,d),0))) ||
           (d && n>(INT64_MAX-total)/d)) return -1;
        for(;r;r=right(r)) if(op(left(r))!=NUM && op(left(r))!=WIDE) return -1;
        total+=n*d;
    } while(grouped && (a=right(a)));
    return total;
}
static E product_eval(E rows,E t) {
    E y=one();
    for(;rows;rows=right(rows)) {
        E r=left(rows);
        y=mul(y,power(cas_list_poly(right(r),t),left(r)));
    }
    return y;
}
E parse_pole_trace(E *a,int n) {
    E q=a[0],t=a[1],m=a[2],s=a[3];
    int64_t power;
    if(cas_gap_marker(q)) {
        if(op(t)==LIST || !whole(m) || num64(m)<2 || cas_gap_order(q,s)!=num64(m))
            return fail("Check sparse poles");
    } else {
        if(op(s)==LIST) {
            if(op(left(q))==LIST && op(left(s))!=LIST) return fail("RootSum degrees");
            if((power=source_degree(s))<0) return fail("Need rational P");
        } else if(whole(s)) power=num64(s);
        else return fail("RootSum degrees");
        if(op(q)!=LIST || op(t)==LIST || !whole(m) || num64(m)<2 || power<0)
            return fail("RootSum degrees");
        if(op(left(q))==LIST) {
            if(!validate(q,m,power)) return fail("Check root groups");
        } else {
            int d=length(q)-1;
            if(d<1 || d>ROOT_DEG || num64(m)>INT64_MAX/d || power>=d*num64(m))
                return fail("RootSum degrees");
            QPoly b;
            if(!polynomial(q,&b)) return fail("Need rational Q");
            if(isint(b.c[0],0) || !cas_squarefree(b.c,d)) return fail("Check root multiplicity");
        }
    }
    if(n==4) return trace(q,t,m,s,0,0);
    E j=a[4],h=a[5];
    if(op(j)==LIST || op(h)==LIST || op(j)==REAL || op(h)==REAL ||
       ((op(j)==NUM || op(j)==WIDE) && (!whole(j) || num64(j)<0 || num64(j)>=num64(m))) ||
       ((op(h)==NUM || op(h)==WIDE) && (!whole(h) || num64(h)<=0)))
        return fail("RootSum index");
    return trace(q,t,m,s,j,h);
}

/* Recognize the entire partial fraction expansion on re-entry.
   Altering a bound, a root set or a coefficient disables this rule. */
bool pole_trace_complete(E f) {
    E l=left(f),a=right(f);
    if(op(f)!=SUB || op(l)!=POLE_TRACE || length(right(l))!=3 ||
       op(a)!=FINITE_SUM) return false;
    E term=left(a),args=right(a),j=left(args),bounds=right(args),p=left(term);
    if(op(term)!=DIV || right(term)!=j || op(p)!=POLE_TRACE ||
       left(p)!=left(l) || !isint(left(bounds),1) || length(right(p))!=5 ||
       nth(right(p),3)!=j || nth(right(p),4)!=j || depends(left(l),j))
        return false;
    for(int i=0;i<3;i++) if(nth(right(p),i)!=nth(right(l),i)) return false;
    E n=right(bounds);
    return whole(n) && num64(n)==num64(nth(right(l),1))-1;
}
E pole_trace_diff(E f,E x) {
    bool complete=op(f)==SUB;
    E l=complete?left(f):f,t=left(l),args=right(l);
    E q=nth(args,0),m=nth(args,1),s=nth(args,2);
    if(complete) {
        if(!pole_trace_complete(f)) return 0;
        if(cas_gap_marker(q)) return cas_gap_diff(q,s,t,x);
        if(op(left(q))==LIST) {
            E d=one();
            for(;q;q=right(q)) {
                E r=left(q);
                d=mul(d,power(poly_eval(right(r),t),left(r)));
            }
            E a=op(s)==LIST?product_eval(s,t):power(t,s);
            return mul(diff(t,x),divide(a,d));
        }
        if(op(s)==LIST) {
            E a=op(left(s))==LIST?product_eval(s,t):cas_list_poly(s,t);
            return mul(diff(t,x),divide(a,power(poly_eval(q,t),m)));
        }
        E y=integer(0);
        /* D exp(u) supplies another power. Move whole blocks of
           m powers back into Q instead of producing huge exponents. */
        if(op(t)==EXP && !((num64(s)+1)%num64(m))) {
            int k=(num64(s)+1)/num64(m);
            for(int i=0;i<length(q);i++) if(!isint(nth(q,i),0)) {
                E term=unary(EXP,cas_scale(i-k,left(t)));
                y=add(y,mul(term,nth(q,i)));
            }
            return mul(diff(left(t),x),divide(one(),power(y,m)));
        }
        y=poly_eval(q,t);
        return mul(diff(t,x),divide(power(t,s),power(y,m)));
    }
    E d=diff(t,x);
    if(length(args)==3) return mul(d,trace(q,t,m,s,integer(0),one()));
    E j=nth(args,3),h=nth(args,4);
    if(depends(j,x) || depends(h,x)) return fail("Variable index");
    return mul(neg(mul(h,d)),trace(q,t,m,s,j,add(h,one())));
}

static int gcd_pos(int a,int b) {
    while(b) { int r=a%b; a=b; b=r; }
    return a;
}
/* Determine the rational generator before rewriting any powers.
   No constant phases, hidden roots, or empirical rate comparisons. */
static E rate(E a,E x) {
    if(a==x) return one();
    if(op(a)==NEG) {
        E q=rate(left(a),x);
        return q?neg(q):0;
    }
    E p=left(a),q=right(a);
    if(op(a)==MUL && q==x && op(p)==NUM) return p;
    if(op(a)==DIV && p==x && op(q)==NUM && num(q)) return divide(one(),q);
    return 0;
}
static bool lattice(E a,E x,E *step) {
    tick();
    if(op(a)==NUM || op(a)==WIDE) return true;
    if(op(a)==EXP) {
        E q=rate(left(a),x);
        if(op(q)!=NUM || !num(q) || num(q)==INT32_MIN) return false;
        int p=num(q)<0?-num(q):num(q),d=den(q);
        if(*step) {
            p=gcd_pos(p,num(*step));
            int64_t l=(int64_t)(d/gcd_pos(d,den(*step)))*den(*step);
            if(l>INT32_MAX) return false;
            d=(int)l;
        }
        *step=rat(p,d);
        return true;
    }
    return op(a)>=ADD && op(a)<=NEG && lattice(left(a),x,step) &&
           (!right(a) || lattice(right(a),x,step));
}
static E convert(E a,E x,E step) {
    tick();
    if(op(a)==NUM || op(a)==WIDE) return a;
    if(op(a)==EXP) {
        E n=divide(rate(left(a),x),step);
        return cas_exact_den(n)==1 && num(n)<=ROOT_DEG && num(n)>=-ROOT_DEG?
            node(POW,x,n):0;
    }
    E l=convert(left(a),x,step),r=right(a);
    if(!l || (r && !(r=convert(r,x,step)))) return 0;
    return node(op(a),l,r);
}

/* Extract t^k times a polynomial with nonzero constant term. */
static bool laurent(E f,E x,E step,QFrac *v,int *k) {
    if(step) f=convert(f,x,step);
    if(!f || !qf_read(f,x,v) || qp_zero(&v->p)) return false;
    for(int i=0;i<v->q.d;i++) if(!isint(v->q.c[i],0)) return false;
    if(!isint(v->q.c[v->q.d],1)) return false;
    int i=0;
    while(i<v->p.d && isint(v->p.c[i],0)) i++;
    *k=i-v->q.d;
    v->p.d-=i;
    memmove(v->p.c,v->p.c+i,(v->p.d+1)*sizeof(E));
    return true;
}
static E row(QPoly *a,int64_t order) {
    return cons(integer64(order),list(a->c,a->d+1));
}
static void scale_by(Poles *p,E c,int64_t n) {
    if(isint(c,1)) return;
    E a=n==1?c:node(POW,c,integer64(n));
    p->unit=isint(p->unit,1)?a:node(MUL,p->unit,a);
}
/* Insert a square-free layer. An overlap splits the old row into
   its complement and a gcd whose orders add. No roots are computed. */
static bool insert(Poles *p,QPoly *a,int64_t n,QPoly *v) {
    QPoly *b=v,*g=v+1;
    int count=p->count;
    for(int i=0;i<count && a->d;i++) {
        tick();
        E r=p->rows[i];
        int64_t h=num64(left(r));
        if(!polynomial(right(r),b) || !qp_gcd(g,a,b)) return false;
        if(!g->d) continue;
        if(n>INT64_MAX-h || !qp_div(a,a,g) || !qp_div(b,b,g)) return false;
        if(b->d) {
            if(p->count>=ROOT_DEG) return false;
            p->rows[p->count++]=row(b,h);
        } else scale_by(p,b->c[0],h);
        p->rows[i]=row(g,h+n);
    }
    if(!a->d) scale_by(p,a->c[0],n);
    else {
        if((p->degree+=a->d)>ROOT_DEG) return false;
        p->rows[p->count++]=row(a,n);
    }
    return true;
}
static bool shift_by(Poles *p,int64_t k,int64_t n) {
    if(k==INT64_MIN || (k && n>INT64_MAX/(k<0?-k:k))) return false;
    k*=n;
    if((k<0 && p->shift< -INT64_MAX-k) || (k>0 && p->shift>INT64_MAX-k))
        return false;
    p->shift+=k;
    return true;
}
static bool peel(Poles *p,QFrac *f,int64_t n,QPoly *work) {
    QPoly *a=&f->p,*g=&f->q;
    if(!a->d) { scale_by(p,a->c[0],n); return true; }
    while(!cas_squarefree(a->c,a->d)) {
        if(!qp_deriv(g,a) || !qp_gcd(g,a,g) || !g->d ||
           !qp_div(a,a,g) || !a->d || !cas_squarefree(a->c,a->d) ||
           !insert(p,a,n,work)) return false;
        *a=*g;
    }
    return insert(p,a,n,work);
}

/* Normalize the polynomial powers produced by a rational chart.
   Group coincident poles before computing the finite summation bound.
   Only emit a proper integrand, including any uncancelled zero roots. */
E cas_grouped_trace(E rows,E t,E source,E x) {
    QFrac *f=scratch_try(sizeof *f);
    QPoly *work=scratch_try(2*sizeof *work);
    Poles *p=scratch_try(sizeof *p);
    if(!f || !work || !p) return 0;
    *p=(Poles){.unit=one()};
    for(;rows;rows=right(rows)) {
        E r=left(rows);
        if(!polynomial(right(r),&f->p) || !peel(p,f,num64(left(r)),work)) return 0;
    }
    int64_t m,l=source_degree(source);
    E q=list(p->rows,p->count);
    uint64_t total=degree(q,&m);
    if(l<0 || (uint64_t)l>=total || m<2) return 0;
    if(p->count==1 && total<=INT64_MAX && !isint(left(right(left(q))),0))
        q=right(left(q));
    E y=cas_poly_trace(q,t,integer64(m),source,x);
    return !y || isint(p->unit,1)?y:node(DIV,y,p->unit);
}
/* Repeatedly peel D/gcd(D,D'). For an already factored product
   different exponents are carried down to the factors unchanged. */
static bool collect(Poles *p,E b,int64_t n,E x,E step,QFrac *f,QPoly *work) {
    tick();
    if(op(b)==POW && whole(right(b)) && num64(right(b))>0) {
        int64_t k=num64(right(b));
        return n<=INT64_MAX/k && collect(p,left(b),n*k,x,step,f,work);
    }
    if(op(b)==MUL && n==1)
        return collect(p,left(b),n,x,step,f,work) && collect(p,right(b),n,x,step,f,work);
    if(step && op(b)==EXP) {
        E a=divide(rate(left(b),x),step);
        return whole(a) && num64(a)!=INT64_MIN && shift_by(p,-num64(a),n);
    }
    int k;
    if(!laurent(b,x,step,f,&k)) {
        return op(b)==MUL && n!=1 && collect(p,left(b),n,x,step,f,work) &&
               collect(p,right(b),n,x,step,f,work);
    }
    if(!shift_by(p,-k,n)) return false;
    return peel(p,f,n,work);
}
static E reverse(E q) {
    E y=0;
    for(;q;q=right(q)) y=cons(left(q),y);
    return y;
}
static E reverse_rows(E q) {
    E y=0;
    for(;q;q=right(q)) {
        E r=left(q);
        y=cons(cons(left(r),reverse(right(r))),y);
    }
    return y;
}
static E reduce(E a,E b,E x,int64_t m) {
    E step=0;
    bool exp=lattice(b,x,&step) && step;
    if(!exp) step=0;
    else if(!lattice(a,x,&step)) return 0;
    QFrac *v=scratch_try(sizeof *v);
    QPoly *tmp=scratch_try(2*sizeof *tmp);
    Poles *p=scratch_try(sizeof *p);
    if(!v || !tmp || !p) return 0;
    *p=(Poles){.unit=one()};
    if(!collect(p,b,m,x,step,v,tmp) || !p->count) return 0;
    if(m>1 && a==diff(b,x))
        return divide(integer(-1),mul(integer64(m-1),power(b,integer64(m-1))));
    int k;
    if(exp && op(a)==EXP) {
        E idx=divide(rate(left(a),x),step);
        if(!whole(idx) || !shift_by(p,num64(idx),1)) return 0;
        a=one();
    } else if(!exp && op(a)==POW && left(a)==x && whole(right(a))) {
        if(!shift_by(p,num64(right(a)),1)) return 0;
        a=one();
    }
    if(!laurent(a,x,step,v,&k) || !shift_by(p,k-exp,1)) return 0;
    QPoly *numr=&v->p;
    E t=exp?unary(EXP,mul(step,x)):x,j=0;
    for(const char *c="jklmnprstuvwxyza";*c;c++) {
        E u=var(*c);
        if(u!=x && lookup(*c)==u) { j=u; break; }
    }
    if(!j || p->shift>INT64_MAX-numr->d) return 0;
    E rows=list(p->rows,p->count),y=integer(0);
    int64_t max;
    uint64_t total=degree(rows,&max);
    if(max<2 && p->shift>=-1 && (p->shift<0 || (uint64_t)p->shift<total)) return 0;
    for(int i=0;i<=numr->d;i++) {
        E c=numr->c[i],r=rows,u=t;
        if(isint(c,0)) continue;
        int64_t s=p->shift+i,order=max;
        /* Substitute 1/t for an improper term. A remaining power
           of t in the denominator is a separate pole at zero. */
        if((s==-1 && total<=INT64_MAX) || (s>=0 && (uint64_t)s>=total)) {
            r=reverse_rows(rows);
            u=exp?unary(EXP,neg(mul(step,x))):divide(one(),x);
            if(s>=0 && s-(int64_t)total>INT64_MAX-2) return 0;
            s=(int64_t)total-2-s;
            c=neg(c);
        }
        if(s<0) {
            if(p->degree==ROOT_DEG) return 0;
            r=cons(list((E[]){integer64(-s),integer(0),one()},3),r);
            if(-s>order) order=-s;
            s=0;
        } else if(p->count==1 && total<=INT64_MAX) r=right(left(r));
        if(order<2) return 0;
        if(exp) c=divide(c,step);
        if(op(c)!=NUM && op(c)!=WIDE) return 0;
        y=add(y,mul(c,assemble(r,u,integer64(order),integer64(s),j)));
    }
    return isint(p->unit,1)?y:node(DIV,y,p->unit);
}
/* Normalize products, chained quotients and negative powers before
   reading the coefficient fields. Do not distribute across sums. */
static bool candidate(E f,int min,bool denominator) {
    if(op(f)==POW && whole(right(f)))
        return denominator?num64(right(f))>=min:num64(right(f))<=-min;
    if(op(f)!=MUL && op(f)!=DIV) return false;
    tick();
    return candidate(left(f),min,denominator) ||
           candidate(right(f),min,denominator!=(op(f)==DIV));
}
void cas_split_product(E f,E *a,E *b) {
    tick();
    if(op(f)==MUL || op(f)==DIV) {
        cas_split_product(left(f),a,b);
        if(op(f)==DIV) cas_split_product(right(f),b,a);
        else cas_split_product(right(f),a,b);
        return;
    }
    if(op(f)==POW && whole(right(f)) && num64(right(f))<0 &&
       num64(right(f))!=INT64_MIN) {
        f=node(POW,left(f),integer64(-num64(right(f))));
        a=b;
    }
    if(!isint(f,1)) *a=isint(*a,1)?f:node(MUL,*a,f);
}
/* A rational function of a common elementary generator can be
   pulled back only when the residual coefficient of du is exact.
   Examples include sin(x) with a cosine multiplier, log(x) with
   dx/x, and exp(k P(x)) with P'(x) dx. */
static E atom(E f,E x) {
    tick();
    int k=op(f);
    if(k>=SIN && k<=LOG) {
        if(!depends(f,x)) return 0;
        if(k!=EXP) return f;
        E a=left(f);
        if(op(a)==NEG) a=left(a);
        if(op(a)==MUL && op(left(a))==NUM) a=right(a);
        return a==x?0:a;
    }
    if(k<ADD || k>NEG) return 0;
    E a=atom(left(f),x);
    return a || !right(f)?a:atom(right(f),x);
}
static E rational_in(E a,E b,E x) {
    if(op(b)==POW && whole(right(b)) && num64(right(b))>=2) {
        E q=left(b);
        if(op(q)==ADD || op(q)==SUB || op(q)==MUL || op(q)==DIV)
            return reduce(a,q,x,num64(right(b)));
    } else if(op(b)==MUL) return reduce(a,b,x,1);
    return 0;
}
static E pull(E f,E a,E b,E x) {
    E u=atom(b,x);
    if(!u || op(x)!=VAR || letter(x)<'a' || letter(x)>'z') return 0;
    E t=var('~'),c=one(),g=0,du=diff(u,x);
    if(isint(du,0)) return 0;
    if((op(u)==TAN || op(u)==TANH) && left(u)==x) {
        E v=power(u,integer(2));
        E w=op(u)==TAN?add(one(),v):sub(one(),v);
        if(a==w) du=w;
    }
    if(a==du || (op(du)==NEG && left(du)==a)) {
        g=subst(b,u,t);
        if(depends(g,x)) return 0;
        c=integer(a==du?1:-1);
        a=one(); b=g;
    } else {
        g=cas_pull_factor(f,x,u,t,&c,NULL);
        if(!g || depends(g,x) || op(c)!=NUM) return 0;
        a=one(); b=one();
        cas_split_product(g,&a,&b);
    }
    E y=rational_in(a,b,t);
    return y?mul(c,subst(y,t,u)):0;
}
E risch_trace(E f,E x,bool early) {
    E h=op(f)==NEG?left(f):f;
    if(early && op(h)==DIV && (op(right(h))==ADD || op(right(h))==SUB ||
       op(right(h))==POW || op(right(h))==MUL)) {
        CasCheckpoint check_base=cas_checkpoint();
        int base=check_base.pool,mem=check_base.mem;
        extern E cas_power_primitive747(E,E);
        E y=cas_power_primitive747(h,x);
        if(h!=f) y=y?neg(y):0;
        else if(!y) {
            cas_rewind(mem,base);
            y=cas_sparse_rational(f,x);
        }
        scratch_release(mem);
        if(y) return retain_expr(base,y);
        rewind_pool(base);
    }
    if(!candidate(f,early?32:2,false)) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E a=one(),b=one();
    cas_split_product(f,&a,&b);
    E y=rational_in(a,b,x);
    scratch_release(mem);
    if(!y) {
        y=pull(f,a,b,x);
        scratch_release(mem);
    }
    return retain_expr(saved,y);
}
