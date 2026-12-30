#include "integrate.h"

/* S = sin(u), C = cos(u), or their hyperbolic counterparts. With
   sign = +1 or -1 respectively, S' = C, C' = -sign*S. Keep only two
   distinct arguments and bound the degree for the SH expression pool. */
enum { MAX_DEG = 20 };
typedef struct { E u; int s,c; } Term;
typedef struct { Term t[2]; E scale,exp_arg; int sign; } Product;

static E one(void) { return integer(1); }
static E logabs(E a) { return cas_log_abs(a); }
static E ipow(E a,int n) { return power(a,integer(n)); }
static int mag(int n) { return n<0?-n:n; }
static int sk(int sign) { return sign==1?SIN:SINH; }
static int ck(int sign) { return sign==1?COS:COSH; }
static int tk(int sign) { return sign==1?TAN:TANH; }
static bool zero(E a) { return isint(a,0) || (op(a)==REAL && scalar(a)==0); }

static E slope(E u,E x) {
    E d=diff(u,x);
    return zero(d) || depends(d,x)?0:d;
}

/* Collect products and quotients; tan^p contributes (p,-p). */
static bool collect(Product *p,E f,E x,int direction) {
    tick();
    int k=op(f);
    if(!depends(f,x)) {
        p->scale=direction==1?mul(p->scale,f):divide(p->scale,f);
        return true;
    }
    if(k==MUL || k==DIV)
        return collect(p,left(f),x,direction) &&
               collect(p,right(f),x,k==MUL?direction:-direction);
    if(k==NEG) {
        p->scale=neg(p->scale);
        return collect(p,left(f),x,direction);
    }
    if(k==EXP && !p->exp_arg) {
        p->exp_arg=direction==1?left(f):neg(left(f));
        return true;
    }
    int n=direction;
    if(k==POW) {
        E b=right(f);
        if(cas_exact_den(b)!=1 || mag(num(b))>MAX_DEG) return false;
        n*=num(b);
        f=left(f); k=op(f);
    }
    int sign=k>=SIN && k<=TAN?1:k>=SINH && k<=TANH?-1:0;
    if(!sign || (p->sign && sign!=p->sign)) return false;
    p->sign=sign;
    E u=left(f);
    Term *t=&p->t[p->t[0].u && p->t[0].u!=u];
    if(t->u && t->u!=u) return false;
    t->u=u;
    if(k!=ck(sign)) t->s+=n;
    if(k!=sk(sign)) t->c+=k==tk(sign)?-n:n;
    return mag(t->s)<=MAX_DEG && mag(t->c)<=MAX_DEG;
}

static bool simple(Term t) {
    return (t.s==1 && !t.c) || (t.c==1 && !t.s);
}

/* A zero sum or difference frequency contributes a constant times x.
   Reconstruct the affine phase to combine e.g. 2*x+3*x into 5*x. */
static E wave(bool sine,int sign,E d,E shift,E x) {
    if(zero(d)) return mul(unary(sine?sk(sign):ck(sign),shift),x);
    E arg=add(mul(d,x),shift);
    E a=unary(sine?ck(sign):sk(sign),arg);
    E value=divide(sine && sign==1?neg(a):a,d);
    if(!isfinite(numeric(d,0,0))) {
        E flat=mul(unary(sine?sk(sign):ck(sign),shift),x);
        return piece(node(EQ,d,integer(0)),flat,value);
    }
    return value;
}

static E pair(Term a,Term b,int sign,E x) {
    if(!simple(a) || !simple(b)) return 0;
    if(a.c && b.s) { Term t=a; a=b; b=t; }
    E da=slope(a.u,x),db=slope(b.u,x);
    if(!da || !db) return 0;
    E zero=integer(0),u=subst(a.u,x,zero),v=subst(b.u,x,zero);
    bool mixed=a.s!=b.s;
    E delta=wave(mixed,sign,sub(da,db),sub(u,v),x);
    E sum=wave(mixed,sign,add(da,db),add(u,v),x);
    if(!mixed && a.s) return divide(sign==1?sub(delta,sum):sub(sum,delta),integer(2));
    return divide(add(delta,sum),integer(2));
}

static E exp_wave(Term t,E arg,E d,E x) {
    if(!simple(t)) return 0;
    E a=slope(arg,x);
    if(!a) return 0;
    E s=unary(SIN,t.u),c=unary(COS,t.u);
    E b=t.s?sub(mul(a,s),mul(d,c)):add(mul(a,c),mul(d,s));
    E q=add(ipow(a,2),ipow(d,2));
    if(zero(q)) return 0;
    E value=divide(mul(unary(EXP,arg),b),q);
    if(!isfinite(numeric(a,0,0)) && !isfinite(numeric(d,0,0))) {
        E z=integer(0);
        E flat=mul(subst(unary(EXP,arg),x,z),subst(t.s?s:c,x,z));
        return piece(node(EQ,q,z),mul(flat,x),value);
    }
    return value;
}

/* A positive odd exponent leaves a single derivative factor. Expand
   (1-sign*S^2)^k or sign^k*(1-C^2)^k, including Laurent/log terms. */
static E odd(Term t,int sign) {
    bool use_s=t.c>0 && t.c%2 && !(t.s>0 && t.s%2 && t.s<t.c);
    E z=unary(use_s?sk(sign):ck(sign),t.u);
    int k=(use_s?t.c:t.s)/2, p=(use_s?t.s:t.c)+1;
    int coeff=use_s?1:(sign<0 && !(k%2)?1:-1);
    E result=integer(0);
    for(int j=0;j<=k;j++,p+=2) {
        tick();
        E w=!p?logabs(z):p>0?divide(ipow(z,p),integer(p)):
            neg(divide(one(),mul(integer(-p),ipow(z,-p))));
        result=add(result,cas_scale(coeff,w));
        coeff=coeff*(k-j)/(j+1)*(use_s?-sign:-1);
    }
    return result;
}

/* Even positive powers. Coefficients of (1-z)^s (1+z)^c obey a
   three-term recurrence. Pair the two opposite frequencies. */
static E even(Term t,int sign,E d,E x) {
    int n=t.s+t.c,coeff[MAX_DEG/2+1],k=n/2;
    coeff[0]=sign==1 && (t.s%4)?-1:1;
    for(int j=0;j<k;j++)
        coeff[j+1]=((t.c-t.s)*coeff[j]-(j?(n-j+1)*coeff[j-1]:0))/(j+1);
    E result=n==2?divide(x,integer(coeff[k])):mul(rat(coeff[k],1<<n),x);
    for(int j=1;j<=k;j++) {
        tick();
        if(!coeff[k-j]) continue;
        E q=rat(coeff[k-j],j*(1<<n));
        E w=unary(sk(sign),mul(integer(2*j),t.u));
        result=add(result,divide(mul(integer(num(q)),w),mul(integer(den(q)),d)));
    }
    return result;
}

/* T_n = sign*(tan^(n-1)/(n-1)-T_(n-2)) and the analogous
   cotangent recurrence. Keep cot as C/S, valid even at C=0. */
static E tangent(Term t,int sign) {
    bool cot=t.s<0;
    E s=unary(sk(sign),t.u),c=unary(ck(sign),t.u);
    E z=cot?divide(c,s):unary(tk(sign),t.u);
    int n=mag(t.s);
    E result=t.u;
    if(n%2) result=cot?logabs(s):sign==1?neg(logabs(c)):unary(LOG,c);
    for(int j=2+n%2;j<=n;j+=2) {
        tick();
        E term=divide(ipow(z,j-1),integer(j-1));
        if(cot) result=sign==1?neg(add(term,result)):sub(result,term);
        else result=sign==1?sub(term,result):sub(result,term);
    }
    return result;
}

/* Differentiate S^(m+1)*C^(n+1) to raise a negative exponent by 2.
   Iterate instead of recursing, and stop if the residual vanishes. */
static E reciprocal(Term t,int sign) {
    E s=unary(sk(sign),t.u),c=unary(ck(sign),t.u);
    E result=integer(0),q=one();
    int m=t.s,n=t.c;
    while(m<-1 || n<-1 || m>0 || n>0) {
        tick();
        int a=m+1,b=n+1,k,r;
        if(m<-1) { k=a; r=sign*(m+n+2); m+=2; }
        else if(n<-1) { k=-b; r=-(m+n+2); n+=2; }
        else if(m>0) { k=-sign*(m+n); r=1-m; m-=2; a-=2; }
        else { k=m+n; r=n-1; n-=2; b-=2; }
        E z=a==1 && b==-1?unary(tk(sign),t.u):
            divide(mul(ipow(s,a>0?a:0),ipow(c,b>0?b:0)),
                   mul(ipow(s,a<0?-a:0),ipow(c,b<0?-b:0)));
        q=divide(q,integer(k));
        result=cas_add_mul(result,q,z);
        if(!r) return result;
        q=mul(q,integer(r));
    }
    E tail=t.u;
    if(m && n) tail=logabs(unary(tk(sign),t.u));
    else if(m) tail=logabs(unary(tk(sign),divide(t.u,integer(2))));
    else if(n) tail=sign==1?logabs(divide(add(one(),s),c)):unary(ATAN,s);
    return cas_add_mul(result,q,tail);
}

static E integrate(Product *p,E x) {
    Term t=p->t[0];
    int sign=p->sign;
    if(!t.u) return 0;
    if(p->t[1].u) return p->exp_arg?0:pair(t,p->t[1],sign,x);
    E d=slope(t.u,x);
    if(!d) return 0;
    if(p->exp_arg) return sign==1?exp_wave(t,p->exp_arg,d,x):0;
    if(!t.s && !t.c) return x;
    if(t.s==-t.c) return divide(tangent(t,sign),d);
    if(mag(t.s)+mag(t.c)>MAX_DEG) return 0;
    if((t.s>0 && t.s%2) || (t.c>0 && t.c%2)) return divide(odd(t,sign),d);
    if(t.s>=0 && t.c>=0) return even(t,sign,d,x);
    return divide(reciprocal(t,sign),d);
}

E trig_int(E f,E x) {
    int saved=mark();
    Product p={.scale=one()};
    E result=collect(&p,f,x,1)?integrate(&p,x):0;
    if(result) return mul(p.scale,result);
    rewind_pool(saved);
    return 0;
}
