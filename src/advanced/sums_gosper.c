/* Exact hypergeometric summation over Q(k). Only return a checked
   antidifference or a generating function with a proven tail. */
#include "qfield.h"

static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool whole(E v) { return cas_exact_den(v)==1; }
static bool has_fact(E f) {
    tick();
    if(op(f)==FACT) return true;
    return op(f)>=ADD && op(f)<=NEG && (has_fact(left(f)) ||
           (op(f)!=NEG && has_fact(right(f))));
}

/* Translate coefficients by Horner steps. */
static bool shift(QPoly *out,const QPoly *p,int step) {
    *out=*p;
    E t=integer(step);
    for(int i=1;i<=p->d;i++) for(int j=p->d-1;j>=i-1;j--) {
        E y=mul(t,out->c[j+1]);
        if(op(y)!=NUM || op(out->c[j]=add(out->c[j],y))!=NUM) return false;
    }
    return true;
}
/* Prove nonvanishing only on the integer lattice. Check a finite
   prefix exactly, then stop as soon as every Taylor coefficient at
   its new origin has the sign of the constant term. A polynomial
   with no real zero needs no prefix, even far from the origin. */
static bool regular(const QPoly *p,int lo) {
    QPoly a;
    if(!shift(&a,p,lo)) return false;
    for(int step=0;;step++) {
        if(isint(a.c[0],0)) return false;
        int i=1;
        while(i<=a.d && (isint(a.c[i],0) || (num(a.c[i])<0)==(num(a.c[0])<0))) i++;
        if(i>a.d) return true;
        if(!step && !(a.d&1)) {
            int count;
            QPoly v;
            if(qp_deriv(&v,p) && qp_variation(p,&v,&count) && !count) return true;
        }
        if(step>=ROOT_DEG || !shift(&a,&a,1)) return false;
    }
}

/* Extract H and P/Q separately, so zeros of P do not create artificial
   poles in the certificate. Track H(k+1)/H(k) by factorial recurrence. */
typedef struct {
    QFrac weight,ratio;
    E h,x;
    int lo;
    bool at_zero;
} Term;
static __attribute__((noinline)) bool atom(Term *t,E f,int mult,bool denominator) {
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E u=view_f.x,v=view_f.y;
    QPoly *dest=mult>0?&t->ratio.p:&t->ratio.q;
    int count=mult>0?mult:-mult;
    if(k==FACT || (k==POW && depends(v,t->x))) {
        E arg=k==FACT?u:v;
        QFrac a;
        if(polynomial_order(arg,t->x)!=1 || !qf_read(arg,t->x,&a) ||
           a.q.d || a.p.d!=1 || !whole(a.p.c[0]) || !whole(a.p.c[1])) return false;
        int d=num(a.p.c[1]);
        if(d<1 || d>ROOT_DEG/count) return false;
        if(k==FACT) {
            if((int64_t)d*t->lo+num(a.p.c[0])<0) return false;
            if(num(a.p.c[0])<0) t->at_zero=false;
            for(int j=1;j<=d;j++) {
                a.p.c[0]=add(a.p.c[0],one());
                if(op(a.p.c[0])!=NUM) return false;
                for(int i=0;i<count;i++) if(!qp_mul(dest,dest,&a.p)) return false;
            }
        } else {
            if(op(u)!=NUM || isint(u,0) ||
               !qp_scale(dest,power(u,integer(d*count)))) return false;
        }
        E factor=count==1?f:cas_pow_int(f,count);
        t->h=mult>0?mul(t->h,factor):divide(t->h,factor);
        return true;
    }
    int d=polynomial_order(f,t->x);
    QFrac a;
    if(d<0 || d>ROOT_DEG || !qf_read(f,t->x,&a) || a.q.d) return false;
    if(denominator && !regular(&a.p,t->lo)) return false;
    dest=mult>0?&t->weight.p:&t->weight.q;
    for(int i=0;i<count;i++) if(!qp_mul(dest,dest,&a.p)) return false;
    return true;
}
static bool collect(Term *t,E f,int mult,bool denominator) {
    for(;;) {
        tick();
        CasView view_f=cas_view(f);
        int k=view_f.kind;
        E u=view_f.x,v=view_f.y;
        if(k==MUL || k==DIV) {
            if(!collect(t,u,mult,denominator)) return false;
            f=v;
            if(k==DIV) { mult=-mult; denominator=true; }
        } else if(k==NEG) {
            if(mult%2) t->h=neg(t->h);
            f=u;
        } else if(k==POW && whole(v)) {
            if(num(v)<-ROOT_DEG || num(v)>ROOT_DEG) return false;
            if(num(v)<0) denominator=true;
            mult*=num(v);
            if(!mult || mult<-ROOT_DEG || mult>ROOT_DEG) return false;
            f=u;
        } else return atom(t,f,mult,denominator);
    }
}

/* Degree bound from the top two coefficients of A X(k+1)-B X(k).
   A candidate, including an exceptional leading cancellation, must
   reproduce every coefficient of C by exact arithmetic. */
static __attribute__((noinline)) bool solve_shift(const QPoly *a,const QPoly *b,const QPoly *c,QPoly *x) {
    int d=a->d>b->d?a->d:b->d,n=c->d-d;
    if(a->d==b->d && a->c[d]==b->c[d]) {
        n++;
        E extra=divide(sub(qp_at(b,d-1),qp_at(a,d-1)),a->c[d]);
        if(whole(extra) && num(extra)>n) n=num(extra);
    }
    if(n<0 || n>ROOT_DEG-d) return false;
    int rows=d+n+1,cols=n+1;
    if(c->d>=rows) return false;
    E *matrix=scratch_try(rows*(cols+1)*sizeof(E));
    if(!matrix || scratch_available()<(size_t)rows*(cols+1)*sizeof(E)+1024) return false;
    for(int i=0;i<rows;i++) matrix[i*(cols+1)+cols]=qp_at(c,i);
    QPoly col=*a,term;
    for(int j=0;j<cols;j++) {
        if(j && !qp_addmul(&col,&col,1,one())) return false;
        term=col;
        if(!qp_addmul(&term,b,j,integer(-1))) return false;
        for(int i=0;i<=term.d;i++) matrix[i*(cols+1)+j]=term.c[i];
    }
    if(exact_solve(matrix,rows,cols,x->c)!=1) return false;
    x->d=n;
    while(x->d && isint(x->c[x->d],0)) x->d--;
    return shift(&term,x,1) && qp_mul(&term,&term,a) && qp_mul(&col,x,b) &&
           qp_addmul(&term,&col,0,integer(-1)) &&
           qp_addmul(&term,c,0,integer(-1)) && qp_zero(&term);
}

/* Write T=H*P/Q, H(k+1)/H(k)=U/V. Initially A=U*Q, B=V*Q(k+1).
   For g=gcd(A(k),B(k+h)) remove g from A and g(k-h) from B.
   Multiplying L by g(k-1)...g(k-h) preserves
       T(k+1)/T(k) = A(k)/B(k) * (P L)(k+1)/(P L)(k).
   With C=P L solve A X(k+1)-B(k-1) X(k)=C. Then
       F=H*B(k-1)*X/(Q L),  F(k+1)-F(k)=T(k).
   A bounded shift search can miss solutions, never certify a guess. */
static __attribute__((noinline)) bool gosper(const Term *t,QFrac *cert) {
    QPoly a,b,g,h,l,c;
    const QPoly *q=&t->weight.q;
    if(!qp_mul(&a,&t->ratio.p,q) || !shift(&b,q,1) || !qp_mul(&b,&b,&t->ratio.q)) return false;
    qp_set(&l,one());
    for(int j=0;j<=ROOT_DEG && a.d && b.d;j++) {
        int saved=mark();
        /* Earlier reductions already give a valid identity. Large
           unused shifts may overflow even for a small certificate. */
        if(!shift(&h,&b,j) || !qp_gcd(&g,&a,&h)) { rewind_pool(saved); break; }
        if(!g.d) { rewind_pool(saved); continue; }
        if(!qp_div(&a,&a,&g) || !shift(&h,&g,-j) || !qp_div(&b,&b,&h)) return false;
        for(int i=1;i<=j;i++) if(!shift(&h,&g,-i) || !qp_mul(&l,&l,&h)) return false;
    }
    return shift(&b,&b,-1) && qp_mul(&c,&t->weight.p,&l) &&
           solve_shift(&a,&b,&c,&h) && qp_mul(&cert->p,&b,&h) &&
           qp_mul(&cert->q,q,&l) && qf_reduce(cert) && regular(&cert->q,t->lo);
}

/* For H times a rational function R, a strict ratio bound gives geometric
   decay. At unit modulus compute the power exponent from 1+lambda/k+
   O(k^-2) and the degree difference of R. Only lambda+deg R<0 suffices. */
static bool vanishes(const QFrac *ratio,const QFrac *r) {
    const QPoly *a=&ratio->p,*b=&ratio->q;
    int d=a->d;
    if(d!=b->d) return d<b->d;
    E u=unary(ABS,a->c[d]),v=unary(ABS,b->c[d]);
    if(op(u)!=NUM || op(v)!=NUM) return false;
    if(u!=v) return (int64_t)num(u)*den(v)<(int64_t)num(v)*den(u);
    E delta=sub(divide(qp_at(a,d-1),a->c[d]),divide(qp_at(b,d-1),b->c[d]));
    if(op(delta)!=NUM) return false;
    delta=add(delta,integer(r->p.d-r->q.d));
    return cas_exact_num(delta)<0;
}

/* For H(k+1)/H(k)=(a*k+b)/(k+1), the generating function is
   H(0)*(1-a*z)^(-b/a), or H(0)*exp(b*z) at a=0. Falling factorial
   moments are its derivatives at z=1, justified by |a|<1. */
static __attribute__((noinline)) E generating(const Term *t,E lo) {
    const QPoly *u=&t->ratio.p,*v=&t->ratio.q;
    if(t->weight.q.d || u->d>1 || v->d!=1 || !isint(v->c[0],1) ||
       !whole(lo) || num(lo)>1 || t->lo<0) return 0;
    E a=qp_at(u,1),b=u->c[0],gap=sub(one(),a);
    if(num(a)>=den(a) || num(a)<=-den(a) || op(gap)!=NUM) return 0;
    int d=t->weight.p.d;
    E values[ROOT_DEG+1]={0};
    for(int i=0;i<=d;i++) {
        E y=z();
        for(int j=d;j>=0;j--) y=add(mul(y,integer(i)),t->weight.p.c[j]);
        if(op(y)!=NUM) return 0;
        values[i]=y;
    }
    E sum=z(),scale=one(),first=values[0];
    for(int j=0;j<=d;j++) {
        sum=cas_add_mul(sum,scale,values[0]);
        if(op(sum)!=NUM) return 0;
        for(int i=0;i<d-j;i++) {
            values[i]=sub(values[i+1],values[i]);
            if(op(values[i])!=NUM) return 0;
        }
        if(j<d) {
            scale=divide(mul(scale,add(b,cas_scale(j,a))),cas_scale(j+1,gap));
            if(op(scale)!=NUM) return 0;
        }
    }
    E exponent=isint(a,0)?b:neg(divide(b,a));
    if(op(exponent)!=NUM) return 0;
    E total=isint(a,0)?unary(EXP,b):power(gap,exponent);
    if(op(total)==REAL) return 0;
    E result=mul(sum,total);
    if(num(lo)) result=sub(result,first);
    return mul(subst(t->h,t->x,z()),result);
}

/* Complete rows of binomial coefficients are not generally Gosper
   summable. Parse their factorial notation and use the binomial theorem
   on each falling-factorial moment, or Vandermonde for a squared row. */
typedef struct { E x,n,rest,u,v,p; int top,left,right,offset,shift; } Row;
static bool read_row(Row *r,E f,int m) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==MUL || k==DIV) {
        if((k==DIV && m<0) || !read_row(r,a,m)) return false;
        return read_row(r,b,k==MUL?m:-m);
    }
    if(k==FACT) {
        if(a==r->n) r->top+=m;
        else if(a==r->x) r->left-=m;
        else if(a==r->rest) r->right-=m;
        else if(m==-1 && op(a)==ADD && left(a)==r->x && whole(right(a)) &&
                num(right(a))>0 && num(right(a))<=12 && !r->shift) {
            r->shift=num(right(a));
            r->left++;
        } else return false;
        return true;
    }
    if(k==POW && isint(b,2) && (m==1 || m==-1) && has_fact(a))
        return read_row(r,a,2*m);
    if(k==POW && m==1 && !depends(a,r->x) && (b==r->x || b==r->rest)) {
        E *base=b==r->x?&r->u:&r->v;
        *base=mul(*base,a);
        return true;
    }
    if(m==-1 && k==ADD && a==r->x && whole(b) && num(b)>0 && num(b)<=20 &&
       !r->offset) {
        r->offset=num(b);
        return true;
    }
    if(m!=1 || polynomial_order(f,r->x)<0) return false;
    r->p=mul(r->p,f);
    return true;
}
/* Integrate t^(h-1) (v+u*t)^n from zero to one. At u=-v the
   beta integral gives a product with no cancellation. At u=0 only
   k=0 contributes. The polynomial weight is divided by k+h first. */
static E integral_row(const Row *r,E base)
{
    int h=r->offset;
    E n=r->n,u=r->u,v=r->v,flat=divide(power(v,n),integer(h));
    if(isint(u,0)) return flat;
    if(isint(base,0)) {
        E y=power(v,n);
        for(int j=1;j<=h;j++) {
            if(j>1) y=mul(y,integer(j-1));
            y=divide(y,add(n,integer(j)));
        }
        return y;
    }
    E y=z(),coef=one();
    for(int j=0;j<h;j++) {
        E d=add(n,integer(j+1));
        E a=divide(sub(power(base,d),power(v,d)),d);
        y=cas_add_mul(y,mul(coef,power(neg(v),integer(h-j-1))),a);
        if(j+1<h) coef=divide(mul(coef,integer(h-j-1)),integer(j+1));
    }
    y=divide(y,cas_pow_int(u,h));
    return op(u)==NUM?y:piece(node(EQ,u,z()),flat,y);
}

/* n!/[(k+h)!(n-k)!] is C(n+h,k+h)/(n+1)...(n+h).
   Remove the first h terms of the translated binomial row. */
static E shifted_row(const Row *r,E base,E lo)
{
    int h=r->shift;
    E u=r->u,v=r->v,n=add(r->n,integer(h)),coef=one();
    E flat=divide(power(v,r->n),unary(FACT,integer(h)));
    if(isint(u,0)) return isint(lo,0)?flat:z();
    E y=power(base,n);
    for(int j=0;j<h;j++) {
        E b=sub(n,integer(j));
        y=cas_sub_mul(y,coef,power(v,b));
        coef=divide(mul(mul(coef,b),u),integer(j+1));
    }
    y=divide(y,mul(coef,unary(FACT,integer(h))));
    if(op(u)!=NUM) y=piece(node(EQ,u,z()),flat,y);
    return isint(lo,0)?y:sub(y,flat);
}

static __attribute__((noinline)) E row_sum(E f,E x,E n,E lo) {
    Row r={.x=x,.n=n,.rest=sub(n,x),.u=one(),.v=one(),.p=one()};
    if(!read_row(&r,f,1) || r.top!=r.left || r.top!=r.right) return 0;
    bool square=r.top==2;
    if(square && (r.shift || r.offset || r.u!=r.v)) return 0;
    if(!square && r.top!=1) return 0;
    E base=add(r.u,r.v);
    if(r.shift) return !r.offset && isint(r.p,1)?shifted_row(&r,base,lo):0;
    if(polynomial_order(r.p,x)>ROOT_DEG) return 0;
    QFrac poly;
    if(!qf_read(r.p,x,&poly) || poly.q.d) return 0;
    E result=z(),head=poly.p.c[0];
    if(r.offset) {
        QPoly divisor={.d=1,.c={integer(r.offset),one()}},q;
        if(!qp_divrem(&poly.p,&divisor,&q)) return 0;
        if(!qp_zero(&poly.p)) result=mul(poly.p.c[0],integral_row(&r,base));
        head=divide(head,integer(r.offset));
        poly.p=q;
    }
    int d=poly.p.d;
    /* Horner evaluation in the falling factorial basis:
       k*(k)_j=(k)_(j+1)+j*(k)_j. This avoids explicitly forming
       d^d and j! when only a much smaller Stirling number is needed. */
    E delta[ROOT_DEG+1];
    delta[0]=poly.p.c[d];
    for(int i=1;i<=d;i++) {
        delta[i]=z();
        for(int j=i;j>=1;j--) {
            E v=cas_scale(j,delta[j]);
            if(op(v)!=NUM && op(v)!=WIDE) return 0;
            delta[j]=add(v,delta[j-1]);
            if(op(delta[j])!=NUM && op(delta[j])!=WIDE) return 0;
        }
        delta[0]=poly.p.c[d-i];
    }
    E coef=one();
    for(int j=0;j<=d;j++) {
        E h=integer(j),term;
        if(square) {
            /* Vandermonde after k -> k+j:
               sum (k)_j C(n,k)^2 = (n)_j C(2n-j,n). */
            E c=divide(unary(FACT,sub(mul(integer(2),n),h)),
                       mul(unary(FACT,n),unary(FACT,sub(n,h))));
            term=mul(mul(coef,delta[j]),mul(c,power(r.v,n)));
        } else term=mul(mul(coef,delta[j]),power(base,sub(n,h)));
        if(j && (square || op(base)!=NUM || isint(base,0)))
            term=piece(node(LT,n,integer(j)),z(),term);
        result=add(result,term);
        if(j<d) coef=mul(mul(coef,square?one():r.u),sub(n,h));
    }
    return isint(lo,0)?result:cas_sub_mul(result,head,power(r.v,n));
}

static __attribute__((noinline)) E evaluate(E f,E x,E lo,E hi) {
    if(op(hi)==VAR && (isint(lo,0) || isint(lo,1))) {
        E row=row_sum(f,x,hi,lo);
        if(row) return row;
    }
    Term t={.h=one(),.x=x,.lo=whole(lo)?num(lo):0,.at_zero=true};
    qp_set(&t.ratio.p,one()); qp_set(&t.ratio.q,one());
    qp_set(&t.weight.p,one()); qp_set(&t.weight.q,one());
    if(!collect(&t,f,1,false) || !qf_reduce(&t.ratio) || !qf_reduce(&t.weight)) return 0;
    QFrac cert;
    bool inf=op(hi)==INF;
    if(inf && t.at_zero) {
        E answer=generating(&t,lo);
        if(answer) return answer;
    }
    if(!gosper(&t,&cert) || (inf && !vanishes(&t.ratio,&cert))) return 0;
    E F=mul(t.h,qf_expr(&cert,x));
    E head=subst(F,x,lo);
    return inf?neg(head):sub(subst(F,x,add(hi,one())),head);
}

/* Normalize a sum or product of similar hypergeometric terms as
     R(k) q^k prod_d ((d k)!)^m[d].
   Integer shifts of factorials go into R. Nonvanishing is checked
   on every original divisor before rational cancellation. */
typedef struct {
    QFrac r;
    E q;
    int8_t m[ROOT_DEG+1];
} Similar;

static bool has_geometric(E f,E x) {
    tick();
    if(op(f)==POW && op(left(f))==NUM && depends(right(f),x)) return true;
    if(op(f)<ADD || op(f)>NEG) return false;
    return has_geometric(left(f),x) || (right(f) && has_geometric(right(f),x));
}

static __attribute__((noinline)) bool shift_atom(Similar *t,E f,E x,int lo) {
    bool fact=op(f)==FACT;
    E h=fact?left(f):right(f);
    QFrac a;
    if(polynomial_order(h,x)!=1 || !qf_read(h,x,&a) || a.q.d ||
       a.p.d!=1 || !whole(a.p.c[0]) || !whole(a.p.c[1])) return false;
    int d=num(a.p.c[1]),c=num(a.p.c[0]);
    if(!fact) {
        E b=left(f);
        if(op(b)!=NUM || isint(b,0) || d< -ROOT_DEG || d>ROOT_DEG ||
           c< -ROOT_DEG || c>ROOT_DEG) return false;
        E v=power(b,a.p.c[0]);
        if(op(v)!=NUM || op(t->q=power(b,a.p.c[1]))!=NUM) return false;
        qp_set(&t->r.p,v);
        return true;
    }
    if(d<=0 || d>ROOT_DEG || c< -ROOT_DEG || c>ROOT_DEG ||
       (int64_t)d*lo+c<0) return false;
    t->m[d]=1;
    QPoly *p=c<0?&t->r.q:&t->r.p;
    for(int i=c<0?c+1:1;i<=(c<0?0:c);i++) {
        a.p.c[0]=integer(i);
        if(!qp_mul(p,p,&a.p)) return false;
    }
    return true;
}

static __attribute__((noinline)) bool raise_similar(Similar *t,E v,int lo) {
    if(!whole(v) || num(v)< -ROOT_DEG || num(v)>ROOT_DEG || !num(v)) return false;
    int n=num(v);
    for(int i=1;i<=ROOT_DEG;i++) {
        int d=t->m[i]*n;
        if(d< -ROOT_DEG || d>ROOT_DEG) return false;
        t->m[i]=d;
    }
    if(op(t->q=power(t->q,v))!=NUM) return false;
    QFrac a=t->r;
    if(n<0) {
        if(!regular(&a.p,lo)) return false;
        t->r.p=a.q; t->r.q=a.p;
        a=t->r; n=-n;
    }
    while(--n) if(!qp_mul(&t->r.p,&t->r.p,&a.p) || !qp_mul(&t->r.q,&t->r.q,&a.q)) return false;
    return true;
}

static bool similar(Similar *t,E f,E x,int lo) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E u=view_f.x,v=view_f.y;
    if(k==NUM || f==x || k==FACT || (k==POW && depends(v,x))) {
        t->q=one();
        qp_set(&t->r.p,one()); qp_set(&t->r.q,one());
        if(k==NUM) t->r.p.c[0]=f;
        else if(f==x) { t->r.p.c[0]=z(); t->r.p.c[1]=one(); t->r.p.d=1; }
        else return shift_atom(t,f,x,lo);
        return true;
    }
    if(k<ADD || k>NEG || !similar(t,u,x,lo)) return false;
    if(k==NEG) return qp_scale(&t->r.p,integer(-1));
    if(k==POW) return raise_similar(t,v,lo);
    int work=scratch_mark();
    Similar *b=scratch_try(sizeof *b);
    if(!b || !similar(b,v,x,lo)) return false;
    if(k==ADD || k==SUB) {
        if(t->q!=b->q || memcmp(t->m,b->m,sizeof t->m)) return false;
    } else {
        if(k==DIV && !regular(&b->r.p,lo)) return false;
        if(op(t->q=binary(k,t->q,b->q))!=NUM) return false;
        for(int i=1;i<=ROOT_DEG;i++) {
            int d=t->m[i]+(k==DIV?-b->m[i]:b->m[i]);
            if(d< -ROOT_DEG || d>ROOT_DEG) return false;
            t->m[i]=d;
        }
    }
    bool ok=qf_op(&t->r,k,&t->r,&b->r);
    scratch_release(work);
    return ok;
}

static __attribute__((noinline)) E common_term(E f,E x,E lo,E hi,bool fact) {
    if(!whole(lo) || num(lo)<0 || (!fact && !has_geometric(f,x))) return 0;
    Similar *s=scratch_try(sizeof *s);
    if(!s || !similar(s,f,x,num(lo)) || (!fact && !s->r.q.d)) return 0;
    if(qp_zero(&s->r.p)) return z();
    Term t={.x=x,.h=power(s->q,x),.lo=num(lo),.weight=s->r};
    qp_set(&t.ratio.p,s->q); qp_set(&t.ratio.q,one());
    for(int d=1;d<=ROOT_DEG;d++) if(s->m[d]) {
        E arg=cas_scale(d,x);
        if(!atom(&t,unary(FACT,arg),s->m[d],s->m[d]<0)) return 0;
    }
    if(!qf_reduce(&t.ratio)) return 0;
    QFrac cert;
    if(!gosper(&t,&cert)) return 0;
    bool inf=op(hi)==INF;
    if(inf && !vanishes(&t.ratio,&cert)) return 0;
    E y=mul(t.h,qf_expr(&cert,x)),a=subst(y,x,lo);
    return inf?neg(a):sub(subst(y,x,add(hi,one())),a);
}

E sum_gosper(E f,E x,E lo,E hi) {
    if((whole(lo) && whole(hi)) || !(whole(lo) || op(lo)==VAR) ||
       !(op(hi)==INF || op(hi)==VAR) || depends(lo,x) || depends(hi,x) ||
       !has_fact(f)) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E r=evaluate(f,x,lo,hi);
    scratch_release(mem);
    return retain_expr(saved,r);
}

/* A pure rational function also fits the hypergeometric certificate:
   H=1 and H(k+1)/H(k)=1. Exclude every original pole first. */
E sum_rational_certificate(const QFrac *f,E x,E a,E b,bool *safe)
{
    Term t={.x=x,.lo=num(a),.weight=*f};
    QFrac cert;
    qp_set(&t.ratio.p,one()); qp_set(&t.ratio.q,one());
    *safe=regular(&f->q,t.lo);
    if(!*safe || qp_zero(&f->p) || f->p.d>=f->q.d || !gosper(&t,&cert)) return 0;
    E y=qf_expr(&cert,x),end;
    if(op(b)==INF) {
        if(cert.p.d>cert.q.d) return 0;
        end=cert.p.d==cert.q.d?divide(cert.p.c[cert.p.d],cert.q.c[cert.q.d]):z();
    } else end=subst(y,x,add(b,one()));
    return sub(end,subst(y,x,a));
}
/* Isolate a shift orbit before multiplying large denominators.
   The next-to-leading coefficient of a monic degree d denominator
   changes by d*h under k -> k+h. It gives a unique candidate; both
   complete polynomials still have to match, including q^h. */
static __attribute__((noinline)) E shifted_pair(E f,E x,E lo,E hi) {
    E factor=one(),q=one(),u=left(f),v=right(f);
    int k=op(f);
    if(k==MUL || k==DIV) {
        if(k==MUL && op(u)==POW) { E t=u; u=v; v=t; }
        if(op(v)!=POW || right(v)!=x || op(left(v))!=NUM || isint(left(v),0)) return 0;
        factor=binary(k,one(),v);
        q=binary(k,one(),left(v));
        k=op(u); v=right(u); u=left(u);
    }
    if(k!=SUB && k!=ADD) return 0;
    Similar *a=scratch_try(2*sizeof *a);
    if(!a) return 0;
    /* A common power of a denominator need not be expanded. Prove
       the shift on its base, retaining the original leading scale. */
    E m=right(u),p=right(v);
    if(op(u)==DIV && op(v)==DIV && op(left(u))==NUM && op(left(v))==NUM &&
       op(m)==POW && op(p)==POW && right(m)==right(p) &&
       whole(right(m)) && num(right(m))>1 && num(right(m))<=ROOT_DEG) {
        if(!similar(a,left(m),x,num(lo)) || !similar(a+1,left(p),x,num(lo))) return 0;
        for(int i=0;i<2;i++) {
            QFrac *v0=&a[i].r;
            if(!isint(a[i].q,1) || v0->q.d || !v0->p.d || !regular(&v0->p,num(lo))) return 0;
            v0->q=v0->p;
            qp_set(&v0->p,left(i?v:u));
        }
        if(a[0].r.q.c[a[0].r.q.d]!=a[1].r.q.c[a[1].r.q.d]) return 0;
    } else if(!similar(a,u,x,num(lo)) || !similar(a+1,v,x,num(lo))) return 0;
    for(int j=1;j<=ROOT_DEG;j++) if(a[0].m[j] || a[1].m[j]) return 0;
    if(a[0].q!=a[1].q || op(q=mul(q,a[0].q))!=NUM) return 0;
    QFrac *r=&a[0].r,*s=&a[1].r;
    int d=r->q.d;
    if(!d || d!=s->q.d || !qf_reduce(r) || !qf_reduce(s) ||
       r->q.d!=d || s->q.d!=d || r->p.d!=s->p.d) return 0;
    E h=divide(sub(s->q.c[d-1],r->q.c[d-1]),integer(d));
    if(!whole(h) || isint(h,0)) return 0;
    if(num(h)<0) {
        h=neg(h); QFrac *tmp=r; r=s; s=tmp;
        u=k==ADD?v:neg(v);
    }
    int n=num(h);
    if(n>ROOT_DEG && !isint(q,1) && !isint(q,-1)) return 0;
    E scale=power(q,h);
    QPoly t;
    if(op(scale)!=NUM || !shift(&t,&r->q,n) ||
       memcmp(t.c,s->q.c,(d+1)*sizeof(E)) || !shift(&t,&r->p,n) ||
       !qp_scale(&t,k==ADD?neg(scale):scale) ||
       memcmp(t.c,s->p.c,(t.d+1)*sizeof(E))) return 0;
    bool inf=op(hi)==INF;
    int magnitude=num(q)<0?-num(q):num(q);
    /* For |q|>1 the certified difference is nonzero and cannot
       tend to zero: its rational leading term contains 1-q^n. */
    if(inf && magnitude>den(q)) return fail("Divergent series");
    if(inf && magnitude==den(q) && r->p.d>=d) return 0;
    E body=mul(factor,u),end=inf?0:add(hi,one());
    if(n>ROOT_DEG) {
        if(inf) return cas_finite_sum(body,x,lo,add(lo,integer(n-1)));
        E first=subst(body,x,add(x,lo)),last=subst(body,x,add(x,end));
        return cas_finite_sum(sub(first,last),x,z(),integer(n-1));
    }
    E value=z();
    for(int i=0;i<n;i++) {
        E step=integer(i);
        value=add(value,subst(body,x,add(lo,step)));
        if(!inf) value=sub(value,subst(body,x,add(end,step)));
    }
    return value;
}

/* After the original short forms, retry sums of similar terms and
   shifted products. Release all temporary storage after each attempt. */
E sum_similar(E f,E x,E lo,E hi) {
    if(!whole(lo) || num(lo)<0 || (op(hi)!=VAR && op(hi)!=INF) || hi==x) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E value=shifted_pair(f,x,lo,hi);
    scratch_release(mem);
    if(!value) {
        rewind_pool(saved);
        value=common_term(f,x,lo,hi,has_fact(f));
        scratch_release(mem);
    }
    return retain_expr(saved,value);
}
