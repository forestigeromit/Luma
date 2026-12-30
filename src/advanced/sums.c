/* Extra closed forms. Return 0 without changing the old summation rule
   when the hypotheses are not known. Only the caller decides on fallback. */
#include "qfield.h"

static E zero(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool whole(E v) { return cas_exact_den(v)==1; }

/* B_2 through B_26. B_28 is the first even Bernoulli number outside
   this engine's reduced 32-bit numerator range. Use B_1=+1/2 here. */
static const struct { int p,q; } even[]={
    {1,6},{-1,30},{1,42},{-1,30},{5,66},{-691,2730},{7,6},
    {-3617,510},{43867,798},{-174611,330},{854513,138},
    {-236364091,2730},{8553103,6}
};
static E bernoulli(int i) {
    if(!i) return one();
    if(i==1) return rat(1,2);
    if(i%2) return zero();
    return rat(even[i/2-1].p,even[i/2-1].q);
}

E cas_even_bern629(int n) {
    return n>=2 && n<=26 && !(n&1)?bernoulli(n):0;
}

/* Euler-Maclaurin also continues zeta through 0<s<1. This strip is
   used by the alternating series only, never to regularize a p-series. */
double zeta_value(double s) {
    if(!(s>0) || s==1) return NAN;
    if(s>54) return 1;
    double y=pow(16.0,-s),sum=y*(.5+16.0/(s-1)),v=y*s/32.0;
    for(int k=0;k<8;k++) {
        sum+=v*even[k].p/even[k].q;
        v*=(s+2*k+1)*(s+2*k+2)/((2*k+3)*(2*k+4)*256.);
    }
    for(int i=15;i>1;i--) sum+=pow((double)i,-s);
    return 1+sum;
}
E zeta_integer(int n) {
    if(n==1) return fail("Zeta pole");
    if(!n) return rat(-1,2);
    if(n<0 && n%2==0) return zero();
    if(n<0 && n>=-25) return divide(bernoulli(1-n),integer(n-1));
    if(n<0) return node(ZETA_FN,integer(n),0);
    if(n%2 || n>26) return node(ZETA_FN,integer(n),0);
    E p=power(cas_pi(),integer(n));
    if(n<=6) return divide(p,integer(n==2?6:n==4?90:945));
    E c=unary(ABS,bernoulli(n));
    /* Reduce 2^(n-1) |B_n| / n! a factor at a time, preserving very
       large denominators as products instead of coercing to double. */
    int64_t nume=(int64_t)num(c)<<(n-1),deno=1;
    E extra=0;
    for(int i=1;i<=n;i++) {
        int64_t f=i==1?den(c):i,g=nume,h=f;
        while(h) { int64_t t=g%h; g=h; h=t; }
        nume/=g;
        f/=g;
        if(deno>INT64_MAX/f) {
            extra=integer64(deno);
            deno=1;
        }
        deno*=f;
    }
    if(!extra && deno<=INT32_MAX && nume<=INT32_MAX)
        return mul(rat(nume,deno),p);
    E d=integer64(deno);
    return node(DIV,mul(integer64(nume),p),extra?node(MUL,extra,d):d);
}
static E powers(E t,int n) {
    if(isint(t,0)) return zero();
    int64_t bin=1;
    E result=zero();
    for(int i=0;i<=n;i++) {
        if(i<2 || i%2==0) {
            E c=mul(rational64(bin,n+1-i),bernoulli(i));
            result=cas_add_mul(result,c,cas_pow_int(t,n+1-i));
        }
        bin=bin*(n-i)/(i+1);
    }
    return result;
}

/* Balanced folding keeps a long series off the SH call stack. */
static E fold(E *s,int n,int k) {
    while(n>1) {
        int m=0;
        for(int j=0;j<n;j+=2) s[m++]=j+1<n?binary(k,s[j],s[j+1]):s[j];
        n=m;
    }
    return s[0];
}

/* An exact Stirling row, in base 10^9.  The transient row is the only
   multi-precision buffer. Very large constants are retained as exact
   grouped expressions instead of rounding them to double. */
E cas_radix9(const uint32_t *p,int w) {
    while(w>1 && !p[w-1]) w--;
    if(w<=2) return integer64(p[0]+(w==2?(int64_t)p[1]*1000000000:0));
    /* Convert in bounded groups. Reuse the canonical literal format,
       so a later substitution never multiplies out the limb tree. */
    char text[20*9];
    if(w<=20) {
        for(int i=0;i<w;i++) {
            uint32_t a=p[i];
            for(int j=1;j<=9;j++,a/=10) text[(w-i)*9-j]='0'+a%10;
        }
        return cas_long_literal712(text,9*w);
    }
    E r=integer(p[--w]);
    while(w) {
        r=node(MUL,r,integer(1000000000));
        if(p[--w]) r=node(ADD,r,integer(p[w]));
    }
    return r;
}
/* Ordinary prefix: sum (k)_j = (b+1)_(j+1)/(j+1).
   Geometric from k=0: sum (k)_j*q^k = j!*(q/(1-q))^j/(1-q).
   For positive powers k=0 contributes zero. */
static E moments(int d,E b,E q) {
    int mem=scratch_mark();
    if((size_t)d>scratch_available()/sizeof(uint32_t)) return fail("Workspace limit");
    int width=1+(int)(d*log10(2.0*d)/9);
    if((size_t)d+1>scratch_available()/sizeof(uint32_t)/width) return fail("Workspace limit");
    uint32_t *row=scratch((d+1)*width*sizeof(*row));
    row[0]=1;
    for(int i=1;i<=d;i++) {
        for(int j=i;j>=1;j--) {
            uint32_t *p=row+j*width;
            uint64_t carry=0;
            for(int k=0;k<width;k++) {
                uint64_t val=(uint64_t)p[k]*j+(uint64_t)p[k-width]*(q?j:1)+carry;
                p[k]=val%1000000000;
                carry=val/1000000000;
            }
            tick();
        }
        row[0]=0;
    }
    E *terms=scratch(d*sizeof(E));
    E *factors=scratch((d+1)*sizeof(E));
    E gap=q?sub(one(),q):one(),t=q?divide(q,gap):zero();
    for(int j=1;j<=d;j++) {
        E c=cas_radix9(row+j*width,width),p;
        if(q) p=cas_pow_int(t,j);
        else {
            for(int h=0;h<=j;h++) factors[h]=add(b,integer(1-h));
            p=divide(fold(factors,j+1,MUL),integer(j+1));
        }
        terms[j-1]=mul(c,p);
    }
    E r=divide(fold(terms,d,ADD),gap);
    scratch_release(mem);
    return r;
}
/* Sum of j^d q^j from j=a, using forward differences at a. The
   boundary difference F(a)-F(b+1) also holds for finite sums at |q|>=1. */
static E weighted_tail(E a,int d,E q) {
    if(d>8 && (isint(a,0)||isint(a,1))) return moments(d,0,q);
    E gap=sub(one(),q),step=divide(q,gap);
    E term=a;
    if(d==1) term=add(a,step);
    else {
        int mem=scratch_mark();
        if((size_t)d>=scratch_available()/(2*sizeof(E))) return fail("Workspace limit");
        E *s=scratch(2*(d+1)*sizeof(E)),*v=s+d+1,weight=one();
        term=zero();
        for(int i=0;i<=d;i++) s[i]=power(add(a,integer(i)),integer(d));
        for(int order=0;order<=d;order++) {
            v[order]=mul(weight,s[0]);
            if(d<=8) term=add(term,v[order]);
            for(int j=0;j<d-order;j++) s[j]=sub(s[j+1],s[j]);
            weight=mul(weight,step);
        }
        if(d>8) term=fold(v,d+1,ADD);
        scratch_release(mem);
    }
    return divide(mul(power(q,a),term),gap);
}
static E polynomial_sum(E f,E x,E a,E b);
/* Keep the data of a finite moment next to its ordinary closed form.
   The q=1 case is a VALUE at an isolated point, not a branch that can
   be differentiated in isolation. Retaining the data, rather than
   matching a printed piece(), leaves user-specified conditions alone.
   The two PAIRs on the right are (P,q) and (index,(lo,hi)). */
static E finite_moment(E p,E q,E index,E lo,E hi,E flat,E other) {
    E form=piece(node(EQ,q,one()),flat,other);
    if(op(form)!=PIECE) return form;
    E input=node(PAIR,node(PAIR,p,q),node(PAIR,index,node(PAIR,lo,hi)));
    return node(SUM_MOMENT,form,input);
}
extern E cas_series_ratio73(E,E,int);
static E weighted(E p,E g,E x,E a,E b) {
    if(op(g)!=POW || right(g)!=x || depends(left(g),x)) return 0;
    int d=p==x?1:op(p)==POW && left(p)==x && whole(right(p))?num(right(p)):0;
    if(d<1) return 0;
    E q=left(g);
    if(isint(q,1)) return 0;
    if(whole(a) && whole(b) && fabs(numeric(q,0,0)-1)<0.125) return 0;
    if(op(b)==INF) {
        double r=numeric(q,0,0);
        if(!isnan(r) && !(fabs(r)<1)) return fail("Need |ratio| < 1");
    }
    E result=weighted_tail(a,d,q);
    if(op(b)==INF) return cas_series_ratio73(q,result,0);
    result=sub(result,weighted_tail(add(b,one()),d,q));
    if(!isnan(numeric(q,0,0))) return result;
    return finite_moment(p,q,x,a,b,polynomial_sum(p,x,a,b),result);
}
static E stride(E f,E x) {
    if(f==x) return one();
    if(!depends(f,x)) return zero();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E u=view_f.x,v=view_f.y;
    if(k==NEG) { E s=stride(u,x); return s?neg(s):0; }
    if(k==ADD || k==SUB) {
        E a=stride(u,x),b=stride(v,x);
        return a && b?binary(k,a,b):0;
    }
    if(k==MUL && !depends(u,x)) {
        E s=stride(v,x); return s?mul(u,s):0;
    }
    if((k==MUL || k==DIV) && !depends(v,x)) {
        E s=stride(u,x); return s?binary(k,s,v):0;
    }
    return 0;
}
/* Newton expansion of a polynomial p(a+j). Each binomial in j
   integrates discretely to the next binomial in the term count. */
static E polynomial_sum(E f,E x,E a,E b) {
    int d=polynomial_order(f,x),mem=scratch_mark();
    if(d<=0) return 0;
    if((size_t)d>=scratch_available()/(2*sizeof(E))) return fail("Workspace limit");
    E *s=scratch(2*(d+1)*sizeof(E)),*terms=s+d+1;
    E count=add(sub(b,a),one()),c=one();
    for(int i=0;i<=d;i++) s[i]=subst(f,x,add(a,integer(i)));
    for(int j=0;j<=d;j++) {
        c=divide(mul(c,sub(count,integer(j))),integer(j+1));
        terms[j]=mul(c,s[0]);
        for(int i=0;i<d-j;i++) s[i]=sub(s[i+1],s[i]);
    }
    E r=fold(terms,d+1,ADD);
    scratch_release(mem);
    return r;
}
/* Sum P(k) q^k by linearity in the degree, preserving the removable
   q=1 branch on finite intervals. Use a single Newton sum on that branch. */
E sum_moment(E p,E q,E x,E a,E b) {
    bool inf=op(b)==INF;
    int d=polynomial_order(p,x);
    if(d<0 || d>ROOT_DEG) return 0;
    double r=numeric(q,0,0);
    if(inf && !isnan(r) && fabs(r)>=1) return fail("Need |ratio| < 1");
    if(inf && r<-.75) {
        extern E cas_edge_moment76(E,E,E,E,int);
        E value=cas_edge_moment76(p,q,x,a,d);
        if(value) return value;
    }
    E flat=0;
    if(!inf && (isint(q,1) || isnan(r))) {
        flat=d?polynomial_sum(p,x,a,b):mul(p,add(sub(b,a),one()));
        if(isint(q,1)) return flat;
    }
    E *c=cas_dense_poly(p,x,&d),y=zero(),end=inf?zero():add(b,one());
    for(int i=0;i<=d;i++) if(!isint(c[i],0)) {
        E term;
        if(!i) term=divide(sub(power(q,a),inf?zero():power(q,end)),sub(one(),q));
        else {
            term=weighted_tail(a,i,q);
            if(!inf) term=sub(term,weighted_tail(end,i,q));
        }
        y=cas_add_mul(y,c[i],term);
    }
    return flat?finite_moment(p,q,x,a,b,flat,y):y;
}


/* D(sum P(j) q^j) is the sum of P_x(j) q^j plus q' times
   sum (j+1) P(j+1) q^j over the shifted interval. Skipping the
   j=0 term of the original derivative avoids a false 0/q at q=0.
   Each new sum has its own polynomial q=1 branch, so higher
   derivatives use the same identity and need no limiting argument. */
static E moment_term(E p,E q,E j,E lo,E hi) {
    if(isint(p,0) || (whole(lo) && whole(hi) && num(hi)<num(lo))) return zero();
    int mem=scratch_mark();
    E y=sum_moment(p,q,j,lo,hi);
    scratch_release(mem);
    return y?y:cas_finite_sum(mul(p,power(q,j)),j,lo,hi);
}
E cas_moment_diff(E source,E x) {
    E term=left(source),range=right(source),j=left(range),bounds=right(range);
    if(depends(bounds,x)) return fail("Variable sum bounds");
    E p=left(term),q=right(term),lo=left(bounds),hi=right(bounds);
    int saved=mark();
    E a=moment_term(diff(p,x),q,j,lo,hi);
    E d=diff(q,x);
    if(!isint(d,0)) {
        E t=add(j,one());
        E coeff=mul(t,subst(p,j,t));
        E start=isint(lo,0)?lo:sub(lo,one());
        a=add(a,mul(d,moment_term(coeff,q,j,start,sub(hi,one()))));
    }
    return retain_expr(saved,a);
}

/* Re-reading a displayed closed form has lost its sum metadata.
   Recognize only (x^A-x^B)/(1-x) at x=1, including the exact
   printed value B-A. Restrict the exponents to integer literals or
   simple parameter bounds, with no floating-point comparisons. */
static E read_exponent(E f,E x) {
    if(isint(f,1)) return zero();
    if(f==x) return one();
    if(op(f)!=POW || left(f)!=x) return 0;
    E a=right(f);
    if(whole(a) || (op(a)==VAR && a!=x)) return a;
    return op(a)==ADD && op(left(a))==VAR && left(a)!=x &&
           isint(right(a),1)?a:0;
}
E cas_read_moment(E condition,E arms,E x) {
    E n=left(arms),y=right(arms);
    if(op(x)!=VAR || op(condition)!=EQ || left(condition)!=x ||
       !isint(right(condition),1) || op(y)!=DIV || op(left(y))!=SUB ||
       right(y)!=sub(one(),x)) return 0;
    E a=read_exponent(left(left(y)),x),b=read_exponent(right(left(y)),x);
    if(!a || !b) return 0;
    E hi=sub(b,one());
    if(add(sub(hi,a),one())!=n) return 0;
    /* Literal nonempty intervals recover all higher moments. For a
       general real parameter the coefficient of x-1 is exactly
       (B-A)(A+B-1)/2 by the binomial expansion about 1. */
    if(whole(a) && whole(hi) && num(a)<=num(hi)) {
        E j=var(x==var('j')?'k':'j');
        return moment_term(add(j,one()),x,j,isint(a,0)?a:sub(a,one()),sub(hi,one()));
    }
    E slope=divide(mul(n,sub(add(a,b),one())),integer(2));
    return piece(condition,slope,diff(y,x));
}

static E periodic(int kind,E phase,E x,E a,E b) {
    E step=stride(phase,x);
    if(!step) return 0;
    E h=divide(step,integer(2)),div=unary(SIN,h);
    E len=add(sub(b,a),one()),start=subst(phase,x,a);
    E flat=mul(len,unary(kind,start));
    if(isint(div,0)) return flat;
    E middle=cas_add_mul(start,sub(b,a),h);
    E wave=divide(mul(unary(SIN,mul(len,h)),unary(kind,middle)),div);
    return isnan(numeric(div,0,0))?piece(node(EQ,div,zero()),flat,wave):wave;
}

/* Sums with a known integer shift. For infinity only use reciprocal
   tails known to tend to zero on the positive half-line. */
static E telescoping(E f,E x,E a,E b) {
    E u=left(f),v=right(f);
    if(!whole(a) || num(a)<1 || op(u)!=DIV || depends(left(u),x)) return 0;
    E d=right(u),e=op(v)==DIV?right(v):0;
    if(!e || left(u)!=left(v)) return 0;
    if(op(d)==POW && op(e)==POW && right(d)==right(e)
       && whole(right(d)) && num(right(d))>0) { d=left(d); e=left(e); }
    if(d!=x || op(e)!=ADD || left(e)!=x || !whole(right(e))) return 0;
    int step=num(right(e));
    if(step<1) return 0;
    if(step>64 && op(b)==INF) {
        double sum=0,c=0;
        int degree=op(right(u))==POW?num(right(right(u))):1;
        for(int i=0;i<step;i++) {
            double z=(double)num(a)+i;
            double y=(degree==1?1/z:pow(z,-degree))-c,next=sum+y;
            c=(next-sum)-y; sum=next;
            tick();
        }
        return mul(left(u),real(sum));
    }
    E r=zero();
    for(int i=0;i<step;i++) {
        r=add(r,subst(u,x,add(a,integer(i))));
        if(op(b)!=INF) r=sub(r,subst(u,x,add(b,integer(i+1))));
    }
    return r;
}

/* Recognise only matching bases and exponents. In particular, do not
   infer convergence by looking at a few initial terms of a series. */
static E power_series(E u,E v,E x,E a) {
    if(!whole(a) || num(a)<0) return 0;
    if(isint(a,1) && v==x && op(u)==POW && right(u)==x && !depends(left(u),x)) {
        E q=left(u);
        double z=numeric(q,0,0);
        if(z>=1 || z< -1) return fail("Divergent series");
        return cas_series_ratio73(q,neg(unary(LOG,sub(one(),q))),1);
    }
    if(op(v)!=FACT) return 0;
    E t=left(v);
    if(x==t && (isint(a,0)||isint(a,1))) {
        E p=u,y=one();
        if(op(u)==MUL) {
            E f=left(u),g=right(u);
            if(op(f)==POW && right(f)==x && !depends(left(f),x)) { p=g; y=left(f); }
            else if(op(g)==POW && right(g)==x && !depends(left(g),x)) { p=f; y=left(g); }
            else return 0;
        }
        int d=p==x?1:op(p)==POW && left(p)==x && whole(right(p))?num(right(p)):0;
        if(d>0) {
            /* Touchard polynomials from (y*d/dy)^d exp(y). */
            int mem=scratch_mark();
            if((size_t)d>=scratch_available()/sizeof(E)) return fail("Workspace limit");
            E *s=scratch((d+1)*sizeof(E));
            for(int j=0;j<=d;j++) s[j]=j?zero():one();
            for(int i=1;i<=d;i++) {
                for(int j=i;j>0;j--) s[j]=add(cas_scale(j,s[j]),s[j-1]);
                s[0]=zero();
            }
            for(int j=1;j<=d;j++) s[j]=mul(s[j],cas_pow_int(y,j));
            E r=mul(fold(s+1,d,ADD),unary(EXP,y));
            scratch_release(mem);
            return r;
        }
    }
    if(!isint(a,0) && !isint(a,1)) return 0;
    E twice=mul(integer(2),x);
    bool odd=t==add(twice,one());
    if(!odd && t!=twice) return 0;
    E alt=power(integer(-1),x),p=u;
    bool alternating=false;
    if(u==alt) { alternating=true; p=one(); }
    else if(op(u)==MUL && (left(u)==alt || right(u)==alt)) {
        alternating=true; p=left(u)==alt?right(u):left(u);
    }
    E base=isint(p,1)?one():op(p)==POW && right(p)==t?left(p):0;
    if(!base || depends(base,x)) return 0;
    int kind=odd?(alternating?SIN:SINH):(alternating?COS:COSH);
    E result=unary(kind,base);
    return isint(a,0)?result:sub(result,odd?base:one());
}

/* Rational summation on one orbit of the unit shift. Do not cancel
   the denominator before checking that all its poles precede a.
   Each column represents Q/(x+shift)^j in the partial fraction system. */
extern int rational_factor(const E *,int,E *);
static E rational_sum(E f,E x,E a,E b) {
    if(!whole(a) || whole(b) || isfinite(numeric(b,0,0)) ||
       polynomial_order(left(f),x)<0 || polynomial_order(right(f),x)<0) return 0;
    QPoly p,q,u,v,d;
    if(!rational_parts(f,x,p.c,&p.d,q.c,&q.d) || p.d+2>q.d) return 0;
    int n=q.d;
    E *matrix=scratch(n*(n+1)*sizeof(E)),*coeff=scratch(n*sizeof(E));
    E *offset=scratch(n*sizeof(E)),*order=scratch(n*sizeof(E));
    E base=0;
    v=q;
    for(int i=0;i<n;i++) matrix[i*(n+1)+n]=qp_at(&p,i);
    for(int j=0;j<n;j++) {
        if(rational_factor(v.c,v.d,d.c)!=1) return 0;
        d.d=1;
        E h=divide(d.c[0],d.c[1]);
        if(op(h)!=NUM) return 0;
        if(op(b)==INF && whole(h) && (int64_t)num(a)+num(h)<=0)
            return fail("Divide by zero");
        if(!base || scalar(h)<scalar(base)) base=h;
        offset[j]=h;
        d.c[0]=h; d.c[1]=one();
        if(!qp_div(&v,&v,&d)) return 0;
        order[j]=1; u=q;
        for(int i=0;i<j;i++) if(offset[i]==h) order[j]++;
        for(int i=0;i<order[j];i++) if(!qp_div(&u,&u,&d)) return 0;
        for(int i=0;i<n;i++) matrix[i*(n+1)+j]=qp_at(&u,i);
    }
    E start=add(a,base);
    if(cas_exact_num(start)<=0) return 0;
    int span=0;
    for(int j=0;j<n;j++) {
        E s=sub(offset[j],base);
        if(!whole(s) || num(s)<0 || num(s)>64) return 0;
        offset[j]=num(s);
        if(num(s)>span) span=num(s);
    }
    if(!span || exact_solve(matrix,n,n,coeff)!=1) return 0;
    bool inf=op(b)==INF;
    E value=zero();
    for(int j=1;j<=n;j++) {
        E total=zero(),power_j=integer(j);
        bool present=false;
        for(int s=0;s<=span;s++) {
            for(int i=0;i<n;i++) if(order[i]==j && offset[i]==s) {
                total=add(total,coeff[i]); present=true;
                if(op(total)!=NUM) return 0;
            }
            if(isint(total,0) || s==span) continue;
            E head=divide(one(),power(add(start,integer(s)),power_j));
            if(!inf) {
                E tail=add(b,add(base,integer(s+1)));
                head=sub(head,divide(one(),power(tail,power_j)));
            }
            value=cas_add_mul(value,total,head);
        }
        if(!present) break;
        if(!isint(total,0)) {
            if(!inf || j==1 || !whole(start) || num(start)>64) return 0;
            E prefix=zero();
            for(int i=1;i<num(start)+span;i++)
                prefix=add(prefix,divide(one(),power(integer(i),power_j)));
            value=add(value,mul(total,sub(zeta_integer(j),prefix)));
        }
    }
    return value;
}
/* A polynomial P(T) of forward shifts acting on one kernel g(t).
   Each factor 1-T in P is one vanishing moment, found by prefix sums
   of exact rational coefficients. Sum before splitting the addends:
   even when all their individual series diverge, the boundary term
   of [P(T)/(1-T)]g can have a finite limit. */
enum { SPAN730=32 };
typedef struct {
    E x,lo,d,first,p,weight,c[SPAN730+1];
    int kind,n;
} Shifts730;

static bool put_shift(Shifts730 *s,int kind,E p,E d,E h,E c)
{
    if(op(d)!=NUM || num(d)<=0 || op(h)!=NUM || num(h)<0) return false;
    E w=one();
    if(op(c)!=NUM) {
        if(op(c)==NEG) { w=left(c); c=integer(-1); }
        else if(op(c)==MUL && op(left(c))==NUM) { w=right(c); c=left(c); }
        else if(op(c)==DIV && op(left(c))==NUM) {
            w=divide(one(),right(c)); c=left(c);
        } else { w=c; c=one(); }
        if(contains_kind(w,IMAG) || contains_kind(w,INF)) return false;
    }
    if(!s->p) {
        s->weight=w; s->p=p; s->kind=kind; s->first=h; s->d=d;
    }
    if(s->weight!=w || s->p!=p || s->kind!=kind || d!=s->d) return false;
    E offset=divide(sub(h,s->first),d);
    if(!whole(offset)) return false;
    int i=num(offset);
    if(i<0) {
        if(i<s->n-SPAN730) return false;
        for(int j=s->n;j>=0;j--) s->c[j-i]=s->c[j];
        for(int j=0;j< -i;j++) s->c[j]=0;
        s->first=h; s->n-=i; i=0;
    }
    if(i>SPAN730) return false;
    if(i>s->n) s->n=i;
    if(s->c[i]) c=add(s->c[i],c);
    s->c[i]=c;
    return op(c)==NUM;
}

static bool read_shifts(Shifts730 *s,E f,E c)
{
    tick();
    CasView v=cas_view(f);
    E a=v.x,b=v.y;
    int k=v.kind;
    if(k==ADD || k==SUB)
        return read_shifts(s,a,c) && read_shifts(s,b,k==SUB?neg(c):c);
    if(k==NEG) return read_shifts(s,a,neg(c));
    if((k==MUL || k==DIV) && !depends(b,s->x))
        return read_shifts(s,a,binary(k,c,b));
    if(k==MUL && !depends(a,s->x)) return read_shifts(s,b,mul(c,a));
    bool inverse=k==DIV;
    if(inverse) {
        if(depends(a,s->x)) return false;
        c=mul(c,a); f=b;
        if(op(f)==MUL) {
            E g=left(f),h=right(f);
            if(!depends(g,s->x)) { c=divide(c,g); f=h; }
            else if(!depends(h,s->x)) { c=divide(c,h); f=g; }
        }
    }
    E p=one();
    if(op(f)==POW || op(f)==SQRT) {
        p=op(f)==SQRT?rat(1,2):right(f);
        if(depends(p,s->x) || contains_kind(p,IMAG)) return false;
        f=left(f);
    }
    if(inverse) p=neg(p);
    k=op(f);
    if(k==LOG || k==ATAN || k==ERF_FN) f=left(f);
    else k=POW;
    E d=stride(f,s->x);
    return d && put_shift(s,k,p,d,subst(f,s->x,s->lo),c);
}

/* For log(P/Q) retain all original linear factors, including common
   roots. Each must be positive (up to its leading coefficient) on
   the summation lattice. Exclude nested reciprocals, where clearing
   fractions can silently erase a pole. */
static bool plain_ratio(E f,E x)
{
    tick();
    CasView v=cas_view(f);
    if(v.kind==DIV) return polynomial_order(v.y,x)>=0 && plain_ratio(v.x,x);
    if(v.kind==POW && cas_exact_num(v.y)<0) return polynomial_order(v.x,x)>=0;
    return v.kind<ADD || (plain_ratio(v.x,x) && plain_ratio(v.y,x));
}
static bool read_ratio(Shifts730 *s,E f)
{
    QPoly u,v,d;
    E x=s->x,lo=s->lo;
    if(!plain_ratio(left(f),x) ||
       !rational_parts(left(f),x,u.c,&u.d,v.c,&v.d)) return false;
    if(op(f)==ATAN) {
        /* atan(z+t*j)-atan(z)=atan(t*j/(1+z*(z+t*j))).
           For C/(x^2+B*x+D), j^2 solves
           w^2-(B^2-4D)*w-4C^2=0. Require z>=0, t>0. */
        if(u.d || v.d!=2) return false;
        E a=divide(u.c[0],v.c[2]),b=divide(v.c[1],v.c[2]);
        if(!cas_exact_num(a) || op(b)!=NUM) return false;
        E r=sub(mul(b,b),cas_scale(4,divide(v.c[0],v.c[2])));
        E det=add(mul(r,r),cas_scale(16,mul(a,a)));
        if(op(det)!=NUM) return false;
        E span=unary(SQRT,divide(add(r,unary(SQRT,det)),integer(2)));
        if(!whole(span) || num(span)<=0 || num(span)>SPAN730) return false;
        E step=divide(span,unary(ABS,a)),scale=integer(num(a)>0?1:-1);
        E h=mul(step,add(lo,divide(sub(b,span),integer(2))));
        return put_shift(s,ATAN,one(),step,h,neg(scale)) &&
               put_shift(s,ATAN,one(),step,cas_add_mul(h,step,span),scale);
    }
    if(!u.d || u.d!=v.d || u.c[u.d]!=v.c[v.d]) return false;
    d.d=1;
    for(int i=0;i<2;i++) {
        QPoly *q=i?&v:&u;
        while(q->d) {
            if(rational_factor(q->c,q->d,d.c)!=1 || !qp_div(q,q,&d)) return false;
            E h=add(lo,divide(d.c[0],d.c[1]));
            if(!put_shift(s,LOG,one(),one(),h,integer(i?-1:1))) return false;
        }
    }
    return true;
}

extern E cas_series_zero73(E,E);
static E shift_sum(E f,E x,E lo)
{
    Shifts730 s={.x=x,.lo=lo};
    if(op(f)==LOG || op(f)==ATAN) {
        if(!read_ratio(&s,f)) return 0;
    } else if(!read_shifts(&s,f,one())) return 0;
    E p=s.p;
    if(!s.n || (s.kind==POW && whole(p) && num(p)<0)) return 0;
    if(s.kind==LOG) {
        if(isint(s.first,0)) return 0;
        if(scalar(s.first)<=1) {
            /* A reciprocal log has a pole wherever the progression
               hits one, even if two translated tails later cancel. */
            E at=divide(sub(one(),s.first),s.d);
            if(whole(at)) {
                double r=numeric(p,0,0);
                if(r<0) return fail("Divide by zero");
                if(!(r>0)) return 0;
            }
            if(!isint(s.first,1) && !whole(p)) return 0;
        }
    }
    if(isint(s.first,0)) {
        double r=numeric(p,0,0);
        if(r<0) return fail("Divide by zero");
        if(!(r>0)) return 0;
    }
    E head=zero(),tail=zero();
    for(int j=0;j<=s.n;j++) {
        E t=zero();
        for(int i=0;i<=s.n-j;i++) {
            tick();
            if(s.c[i]) t=add(t,s.c[i]);
            if(op(t)!=NUM) return 0;
            s.c[i]=t;
            if(!j && !isint(t,0) && i<s.n) {
                E h=add(s.first,cas_scale(i,s.d));
                if(s.kind!=POW) h=unary(s.kind,h);
                head=cas_add_mul(head,t,power(h,p));
            }
        }
        if(!isint(t,0)) {
            if(!j) return 0;
            if(s.kind==ATAN || s.kind==ERF_FN) {
                E g=unary(s.kind,node(INF,0,0));
                return mul(s.weight,j>1?head:cas_sub_mul(head,t,power(g,p)));
            }
            /* (1-T)^m t^p is asymptotic to a nonzero multiple of
               t^(p-m), except for polynomials of degree below m.
               For log(t)^p even one difference always tends to 0. */
            head=mul(s.weight,head);
            if(s.kind==LOG && j>1) return head;
            int bound=s.kind==LOG?0:j-1;
            if(whole(p) && num(p)>=0 && num(p)<=bound) return zero();
            E edge=integer(bound);
            tail=piece(node(EQ,p,edge),zero(),node(DIVERGES,0,0));
            tail=piece(node(LT,p,edge),head,tail);
            tail=cas_series_zero73(s.weight,tail);
            return op(tail)==DIVERGES?fail("Divergent series"):tail;
        }
    }
    return zero();
}


extern E sum_kernels(E,E,E,E);
extern E sum_rational_extra(E,E,E,E);
extern E sum_gosper(E,E,E,E);
extern E sum_similar(E,E,E,E);
E sum_extended(E f,E x,E a,E b) {
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E u=view_f.x,v=view_f.y;
    bool inf=op(b)==INF;
    if(inf && whole(a) && (k==ADD || k==SUB || k==LOG || k==ATAN)) {
        int saved=mark();
        E y=shift_sum(f,x,a);
        if(y) return retain_expr(saved,y);
        rewind_pool(saved);
    }
    if(inf && (k==DIV || k==MUL || k==POW || k==NEG) && contains_kind(f,LOG)) {
        if(k==DIV && contains_kind(v,LOG)) {
            extern E cas_log_sum76(E,E,E,E);
            E y=cas_log_sum76(f,x,a,b);
            if(y) return y;
        }
        extern E cas_bertrand77(E,E,E,E);
        int base=mark();
        E y=cas_bertrand77(f,x,a,b);
        if(y) return retain_expr(base,y);
        rewind_pool(base);
    }
    if(inf && k==DIV) {
        E result=power_series(u,v,x,a);
        if(result) return result;
    }
    if(k==DIV && (op(v)==MUL || op(v)==ADD || op(v)==SUB ||
                  (op(v)==POW && left(v)!=x && whole(right(v))))) {
        CasCheckpoint check_base=cas_checkpoint();
        int base=check_base.pool,mem=check_base.mem;
        E result=rational_sum(f,x,a,b);
        scratch_release(mem);
        if(result) return retain_expr(base,result);
        rewind_pool(base);
    }
    E hyper=sum_gosper(f,x,a,b);
    if(hyper) return hyper;
    if(!depends(a,x) && !depends(b,x)) {
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,space=check_saved.mem;
        E y=sum_kernels(f,x,a,b);
        scratch_release(space);
        if(y) return retain_expr(saved,y);
        rewind_pool(saved);
    }
    if(!inf && (k==SIN || k==COS)) return periodic(k,u,x,a,b);
    if(k==SUB) {
        E r=telescoping(f,x,a,b);
        if(r) return r;
    }
    bool zeta=inf && isint(a,1) && k==DIV && (v==x ||
        (op(v)==POW && left(v)==x && whole(right(v)) && num(right(v))>0)) &&
        (isint(u,1) || (op(u)==POW && isint(left(u),-1)));
    if(!zeta && (k==SUB || k==ADD || k==DIV || k==MUL ||
                (k==POW && whole(v) && num(v)<0))) {
        E r=sum_rational_extra(f,x,a,b);
        if(r) return r;
        r=sum_similar(f,x,a,b);
        if(!r) r=cas_psi_sum722(f,x,a,b);
        if(r || k==SUB) return r;
    }
    if(k==MUL) {
        E r=weighted(u,v,x,a,b);
        if(!r) r=weighted(v,u,x,a,b);
        if(r) return r;
    }
    if(k==DIV && op(v)==POW && right(v)==x && !depends(left(v),x) && depends(u,x))
        return weighted(u,power(divide(one(),left(v)),x),x,a,b);
    if(!inf && k==POW && u==x && whole(v) && num(v)>8 && num(v)<=27)
        return sub(powers(b,num(v)),powers(sub(a,one()),num(v)));
    if(!inf && k==POW && u==x && whole(v) && num(v)>27) {
        if(whole(a) && whole(b)) return 0;
        E start=isint(a,1)||isint(a,0)?zero():moments(num(v),sub(a,one()),0);
        return sub(moments(num(v),b,0),start);
    }
    if(!inf && (!whole(a)||!whole(b)) &&
       ((k==POW && u!=x) || (k==MUL && depends(u,x) && depends(v,x))))
        return polynomial_sum(f,x,a,b);
    if(!inf || !isint(a,1)) return 0;
    if(k==POW && u==x && whole(v) && num(v)<-1) return zeta_integer(-num(v));
    if(k!=DIV) return 0;
    bool alt=op(u)==POW && isint(left(u),-1);
    if(isint(u,1) && op(v)==MUL && left(v)==x && op(right(v))==ADD &&
       left(right(v))==x && whole(right(right(v)))) {
        int m=num(right(right(v)));
        if(m>1)
            return divide(telescoping(sub(divide(one(),x),divide(one(),right(v))),x,a,b),integer(m));
    }
    if(isint(u,1) && op(v)==POW && left(v)==x && !whole(right(v)) &&
       !depends(right(v),x)) {
        E p=right(v);
        if(numeric(p,0,0)<=1) return fail("Divergent series");
        return piece(node(GT,p,one()),unary(ZETA_FN,p),node(DIVERGES,0,0));
    }
    int n=v==x?1:op(v)==POW && left(v)==x && whole(right(v))?num(right(v)):0;
    if((!alt && !isint(u,1)) || n<1) return 0;
    bool sign=false;
    if(alt) {
        E ex=right(u);
        if(ex==x) sign=true;
        else if((op(ex)!=ADD && op(ex)!=SUB) || left(ex)!=x || !whole(right(ex))) return 0;
        else sign=num(right(ex))%2==0;
        if(n==1) {
            E z=unary(LOG,integer(2));
            return sign?neg(z):z;
        }
    }
    if(n==1) return 0;
    E result=zeta_integer(n);
    if(alt) {
        E frac=n<=31?rat(1,1<<(n-1)):node(POW,integer(2),integer(1-n));
        E scale=sub(one(),frac);
        result=n<=6 && n%2==0?mul(divide(scale,right(result)),left(result)):
            mul(scale,result);
    }
    return sign?neg(result):result;
}
