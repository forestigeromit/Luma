/* Mixed rational tails. Combine the original terms before deciding
   convergence: summing separate logarithmically divergent pieces is
   not a valid use of linearity. Keep the uncancelled denominator until
   every possible integer pole in the range has been excluded. */
#include "qfield.h"

extern int rational_factor(const E *,int,E *);
extern E sum_rational_certificate(const QFrac *f,E x,E a,E b,bool *regular);
static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static E pi(void) { return cas_pi(); }
static bool whole(E n) { return cas_exact_den(n)==1; }

static __attribute__((noinline)) E factorial_ratio(E a,E b,E x,E lo)
{
    QFrac u,v;
    if(polynomial_order(left(a),x)!=1 || polynomial_order(left(b),x)!=1 ||
       !qf_read(left(a),x,&u) || !qf_read(left(b),x,&v) ||
       u.q.d || v.q.d || u.p.d!=1 || v.p.d!=1 ||
       u.p.c[1]!=v.p.c[1] || !whole(u.p.c[1]) || num(u.p.c[1])<=0 ||
       !whole(u.p.c[0]) || !whole(v.p.c[0])) return 0;
    int i=num(u.p.c[0]),j=num(v.p.c[0]),m=i<j?i:j;
    int64_t n=(int64_t)(i<j?j:i)-m;
    if(n>ROOT_DEG || (int64_t)num(lo)*num(u.p.c[1])+m<0) return 0;
    E y=one(),t=mul(u.p.c[1],x);
    while(n--) y=mul(y,add(t,integer(++m)));
    return i<j?divide(one(),y):y;
}

static __attribute__((noinline)) E parity(E b,E x,bool *alt)
{
    QFrac p;
    if(polynomial_order(b,x)!=1 || !qf_read(b,x,&p) || p.q.d || p.p.d!=1 ||
       !whole(p.p.c[0]) || !whole(p.p.c[1])) return 0;
    *alt=num(p.p.c[1])%2!=0;
    return integer(num(p.p.c[0])%2?-1:1);
}

/* Extract a common (-1)^k. A factorial quotient of equal positive
   stride can be replaced by a finite product on its original domain. */
static E rewrite(E f,E x,E lo,bool *alt,int depth)
{
    if(depth>22) return 0;
    int k=op(f);
    if(k==NUM || f==x) return f;
    if(k<ADD || k>NEG) return 0;
    E a=left(f),b=right(f);
    if(k==DIV && op(a)==FACT && op(b)==FACT) return factorial_ratio(a,b,x,lo);
    if(k==POW && isint(a,-1) && depends(b,x)) return parity(b,x,alt);
    if(k==DIV && polynomial_order(b,x)<0) return 0;
    if(k==POW && (!whole(b) || num(b)< -ROOT_DEG || num(b)>ROOT_DEG ||
       (num(b)<0 && polynomial_order(a,x)<0))) return 0;
    bool l=false,r=false;
    E u=rewrite(a,x,lo,&l,depth+1);
    if(!u) return 0;
    if(k==NEG) { *alt=l; return node(NEG,u,0); }
    E v=rewrite(b,x,lo,&r,depth+1);
    if(!v || ((k==ADD || k==SUB) && l!=r)) return 0;
    *alt=k==ADD || k==SUB?l:k==POW?l&&num(b)%2:l!=r;
    return node(k,u,v);
}

/* Regularized reciprocal tail at a positive argument. Used only for
   long shifts or Gauss sums with more than 15 logarithms. The digamma
   asymptotic at x>=16 has error below 1/(12*x^14) after B12. */
static double reciprocal_tail(double x)
{
    double y=-0.5772156649015328606;
    while(x<16) { y+=1/x; x++; }
    double h=1/(x*x);
    return y-log(x)+.5/x+h*(1./12+h*(-1./120+h*(1./252+h*(-1./240+
           h*(1./132-h*691./32760)))));
}

/* For 0<p<q, Gauss' formula for -psi(p/q)-EulerGamma.
   Symmetry keeps the logarithms identical at complementary arguments. */
static E gauss(E r)
{
    int p=num(r),q=den(r);
    if(q==1) return z();
    E ln2=unary(LOG,integer(2));
    if(q==2) return mul(integer(2),ln2);
    if(q>32) return real(reciprocal_tail(scalar(r)));
    bool negcot=2*p>q;
    if(negcot) p=q-p;
    E a=mul(pi(),rat(p,q));
    E cot=divide(unary(COS,a),unary(SIN,a)),e;
    if(q==3 || q==6) {
        e=mul(rat(3,2),unary(LOG,integer(3)));
        if(q==6) e=cas_add_mul(e,integer(2),ln2);
        cot=mul(unary(SQRT,integer(3)),q==3?rat(1,3):one());
    } else if(q==4) { e=cas_scale(3,ln2); cot=one(); }
    else {
        e=unary(LOG,integer(2*q));
        for(int k=1;2*k<q;k++) {
            E t=unary(COS,mul(pi(),rat(2*p*k,q)));
            E v=unary(LOG,unary(SIN,mul(pi(),rat(k,q))));
            e=cas_sub_mul(e,integer(2),mul(t,v));
        }
    }
    E tail=mul(rat(1,2),mul(pi(),cot));
    return negcot?sub(e,tail):add(e,tail);
}

typedef struct { E r,c; int j; } Group;
typedef struct { E lo,hi,value,residue; bool alt; int count; Group *g; } Tail;

/* With T=lo+h=r+m and 0<r<=1, shift a pole to its canonical orbit.
   A finite sum uses the same correction at its upper endpoint. */
static bool orbit(Tail *s,E h,int j,E c)
{
    if(isint(c,0)) return true;
    E t=add(s->lo,h);
    if(op(t)!=NUM) return false;
    int p=num(t),q=den(t);
    int rem=p%q;
    if(rem<=0) rem+=q;
    int64_t m=((int64_t)p-rem)/q;
    if(m>64 && j==1 && !s->alt && op(s->hi)==INF) {
        s->value=add(s->value,mul(c,real(reciprocal_tail(scalar(t)))));
        return op(s->residue=add(s->residue,c))==NUM;
    }
    if(m< -64 || m>64) return false;
    E r=rat(rem,q);
    if(s->alt && ((m-num(s->lo))%2)) c=neg(c);
    for(int i=m<0?(int)m:0;i<(m>0?m:0);i++) {
        tick();
        E v=add(r,integer(i)),power_j=integer(j);
        if(op(v)!=NUM || !num(v)) return false;
        E head=divide(one(),power(v,power_j));
        if(op(s->hi)!=INF) {
            E end=add(s->hi,add(sub(v,s->lo),one()));
            E tail=divide(one(),power(end,power_j));
            if(s->alt) tail=mul(tail,power(integer(-1),add(sub(s->hi,s->lo),one())));
            head=sub(head,tail);
        }
        E term=mul(c,head);
        bool minus=(m>0)!=(s->alt && i%2);
        s->value=minus?sub(s->value,term):add(s->value,term);
    }
    int k=0;
    while(k<s->count && (s->g[k].r!=r || s->g[k].j!=j)) k++;
    if(k==s->count) s->g[s->count++]=(Group){r,z(),j};
    return op(s->g[k].c=add(s->g[k].c,c))==NUM;
}

/* Taylor coefficients of P/S at -h give all principal parts at once
   when the denominator is (k+h)^m S. No dense linear solve is needed. */
static bool translate(QPoly *v,E h)
{
    for(int i=1;i<=v->d;i++) for(int j=v->d-1;j>=i-1;j--) {
        E t=mul(h,v->c[j+1]);
        if(op(t)!=NUM || op(v->c[j]=sub(v->c[j],t))!=NUM) return false;
    }
    return true;
}

static bool decompose(Tail *s,const QFrac *f)
{
    QPoly v=f->q;
    while(v.d) {
        E fac[3];
        if(rational_factor(v.c,v.d,fac)!=1) return false;
        E h=divide(fac[0],fac[1]);
        if(op(h)!=NUM) return false;
        if(whole(h) && (int64_t)num(s->lo)+num(h)<=0) {
            if(op(s->hi)==INF) fail("Divide by zero");
            return false;
        }
        QPoly l={.d=1,.c={h,one()}},a=f->p,b=f->q;
        int m=0;
        while(v.d) {
            QPoly r=v,t;
            if(!qp_divrem(&r,&l,&t)) return false;
            if(!qp_zero(&r)) break;
            if(!qp_div(&b,&b,&l)) return false;
            v=t; m++;
        }
        if(!m || !translate(&a,h) || !translate(&b,h) || !num(b.c[0])) return false;
        E t[ROOT_DEG];
        for(int i=0;i<m;i++) {
            E w=qp_at(&a,i);
            for(int k=1;k<=b.d && k<=i;k++) {
                E u=mul(b.c[k],t[i-k]);
                if(op(u)!=NUM || op(w=sub(w,u))!=NUM) return false;
            }
            if(op(t[i]=divide(w,b.c[0]))!=NUM || !orbit(s,h,m-i,t[i])) return false;
        }
    }
    return true;
}

/* Pair complementary residues. The bilateral sums of reciprocal
   powers are derivatives of pi*cot(pi*r), or pi*csc(pi*r) for the
   alternating lattice. Use the polynomial recurrence for cot(pi*r)
   rather than differentiating a large expression tree. */
static __attribute__((noinline)) E reflect(E r,int j,bool alt)
{
    QPoly p,q;
    qp_set(&p,one());
    if(!alt) { p.d=1; p.c[1]=one(); p.c[0]=z(); }
    for(int m=1;m<j;m++) {
        if(!qp_deriv(&q,&p) || !qp_addmul(&q,&q,2,one()) ||
           (alt && !qp_addmul(&q,&p,1,one())) || !qp_scale(&q,rat(1,m))) return 0;
        p=q;
    }
    E cot,csc;
    int d=den(r);
    if(d==3 || d==4 || d==6) {
        E w=integer(3),t=unary(SQRT,w);
        E square=d==3?rat(1,3):d==4?one():w;
        q=(QPoly){.d=2,.c={neg(square),z(),one()}};
        if(!qp_divrem(&p,&q,NULL)) return 0;
        cot=d==3?mul(rat(1,3),t):d==4?one():t;
        if(2*num(r)>d) cot=neg(cot);
        csc=d==3?mul(rat(2,3),t):d==4?unary(SQRT,integer(2)):integer(2);
    } else {
        E a=mul(pi(),r),s=unary(SIN,a);
        cot=divide(unary(COS,a),s);
        csc=divide(one(),s);
    }
    E v=qp_expr(&p,cot);
    return mul(power(pi(),integer(j)),alt?mul(v,csc):v);
}

static E complement(Tail *s,int i)
{
    Group g=s->g[i];
    if(isint(g.r,1) || g.r==rat(1,2)) return 0;
    E other=sub(one(),g.r);
    bool opposite=(g.j%2)!=s->alt;
    for(int k=i+1;k<s->count;k++) {
        Group *h=s->g+k;
        if(h->j!=g.j || h->r!=other || isint(h->c,0)) continue;
        E y=0;
        if(h->c==(opposite?neg(g.c):g.c)) {
            y=reflect(g.r,g.j,s->alt);
        } else if(g.j>1 && !s->alt && h->c==g.c) {
            /* Modulo 3, 4 or 6 the pair exhausts all units. */
            int q=den(g.r);
            if(q==3 || q==4 || q==6) {
                E n=integer(g.j),d=power(integer(q),n);
                if(q!=3) d=sub(d,power(integer(q/2),n));
                if(q!=4) d=sub(d,power(integer(q/3),n));
                if(q==6) d=add(d,one());
                y=mul(d,zeta_integer(g.j));
            }
        }
        if(y) h->c=z();
        return y;
    }
    return 0;
}

static E finish(Tail *s)
{
    E sum=s->value,total=s->residue;
    for(int i=0;i<s->count;i++) {
        Group g=s->g[i];
        if(isint(g.c,0)) continue;
        if(op(s->hi)!=INF) return 0;
        E w=complement(s,i);
        if(w) { sum=cas_add_mul(sum,g.c,w); continue; }
        if(g.j==1) {
            if(s->alt) {
                if(isint(g.r,1)) w=unary(LOG,integer(2));
                else if(g.r==rat(1,2)) w=divide(pi(),integer(2));
                else {
                    E a=gauss(mul(g.r,rat(1,2)));
                    E b=gauss(mul(add(g.r,one()),rat(1,2)));
                    if(a && b) w=mul(rat(1,2),sub(a,b));
                }
            } else {
                if(op(total=add(total,g.c))!=NUM) return 0;
                w=gauss(g.r);
            }
        } else if(isint(g.r,1)) {
            w=zeta_integer(g.j);
            if(s->alt) w=mul(w,sub(one(),power(integer(2),integer(1-g.j))));
        } else if(!s->alt && g.r==rat(1,2))
            w=mul(sub(power(integer(2),integer(g.j)),one()),zeta_integer(g.j));
        else if(s->alt && g.r==rat(1,2) && g.j%2) {
            E v=reflect(g.r,g.j,true);
            if(v) w=mul(rat(1,2),v);
        }
        if(!w) return 0;
        sum=cas_add_mul(sum,g.c,w);
    }
    return isint(total,0)?sum:0;
}

static E rational_tail(E f,E x,E lo,E hi)
{
    bool alt=false;
    E r=rewrite(f,x,lo,&alt,0);
    QFrac u;
    if(!r || !qf_sparse(r,x,&u) || !u.q.d) return 0;
    bool inf=op(hi)==INF;
    Tail s={.lo=lo,.hi=hi,.value=z(),.residue=z(),.alt=alt,
            .g=scratch(u.q.d*sizeof(Group))};
    bool split=decompose(&s,&u),safe=split;
    if(!split && !alt) {
        E y=sum_rational_certificate(&u,x,lo,hi,&safe);
        if(y) return y;
    }
    if(!safe) return 0;
    /* A polynomial self-quotient equals one only after the lattice
       check above. Do not erase a removable hole when parsing. */
    if(!inf && op(f)==DIV && left(f)==right(f)) return add(sub(hi,lo),one());
    if(qp_zero(&u.p)) return z();
    if(u.p.d>=u.q.d || (inf && !alt && u.p.d+1>=u.q.d))
        return inf?fail("Divergent series"):0;
    E y=split?finish(&s):0;
    /* The Gauss / shifted-harmonic form may already contain rounded
       terms with large opposite coefficients. Avoid subtracting them. */
    if(y && inf && op(f)==DIV) {
        bool rounded=contains_kind(y,REAL),large=false;
        for(int i=0;i<s.count;i++)
            if(fabs(scalar(s.g[i].c))>4096) large=true;
        if(rounded || large) {
            E w=cas_psi_sum722(f,x,lo,hi);
            if(w && (rounded || op(w)==REAL)) return w;
        }
    }
    if(y || !inf || alt || (op(r)!=ADD && op(r)!=SUB)) return y;
    /* The combined tail converges. Splitting it is invalid when the
       individual pieces diverge, even if no closed form was found. */
    QFrac left_term;
    if(qf_sparse(left(r),x,&left_term) && !qp_zero(&left_term.p) &&
       left_term.p.d+1>=left_term.q.d) {
        E paired=cas_psi_sum722(f,x,lo,hi);
        return paired?paired:fail("No series rule");
    }
    return 0;
}

E sum_rational_extra(E f,E x,E lo,E hi)
{
    if(!whole(lo) || (op(hi)!=INF && op(hi)!=VAR) || hi==x) return 0;
    CasCheckpoint check_mark0=cas_checkpoint();
    int mark0=check_mark0.pool,space=check_mark0.mem;
    E y=rational_tail(f,x,lo,hi);
    scratch_release(space);
    return retain_expr(mark0,y);
}
