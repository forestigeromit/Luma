/* Compact odd/even Hermite recurrences for powers of tangents and
   hyperbolic tangents. The number of nodes is independent of the
   exponent. The binder is local, including in nested sums. */
#include "radfield.h"
#include "dfield.h"

static E index_for(E u,E avoid) {
    for(const char *p="jklmnprstuvwxyzabcdfghoq";*p;p++) {
        E v=var(*p);
        if(v!=avoid && !depends(u,v) && lookup(*p)==v) return v;
    }
    return 0;
}

static E term(E t,E r,E j,bool alternating) {
    E a=power(t,r);
    if(alternating) a=mul(power(integer(-1),j),a);
    return divide(a,r);
}

/* d t / d L=t^2+sign, d C / d L=t. Write s=-sign.
   J_(2m+p)=s^m (J_p + sum_{j=1}^m s^j t^(2j-1+p)/(2j-1+p)),
   where J_0=L, J_1=C. If q is affine and p=0, integrate q dJ
   by parts. The integral of J then uses s^j J_(2j-1) =
   s (C + sum_{k=1}^{j-1} s^k t^(2k)/(2k)). */
E risch_compact_power(E u,E t,E l,E c,E q,E b,int sign,uint32_t n) {
    E j=index_for(u,0),m=integer(n/2),two=integer(2),one=integer(1);
    if(!j) return 0;
    E r=mul(two,j);
    if(!(n%2)) r=sub(r,one);
    E terms=cas_finite_sum(term(t,r,j,sign>0),j,one,m);
    E y=mul(q,add(n%2?c:l,terms));
    if(!isint(b,0)) {
        E k=index_for(u,j);
        if(!k || n%2) return 0;
        E row=term(t,mul(two,k),k,sign>0);
        E prefix=cas_finite_sum(row,k,one,sub(j,one));
        E rest=cas_finite_sum(divide(add(c,prefix),r),j,one,m);
        E integral=add(divide(power(l,two),two),sign>0?neg(rest):rest);
        y=cas_sub_mul(y,b,integral);
    }
    return sign>0 && (n/2)%2?neg(y):y;
}

/* For A/(tanh(u)+s)^n, s=+/-1, expand (1+exp(-2su))^n/(2s)^n
   into modes symbolically. D=d/du and Q=A/u'. If D^r Q is constant,
   the j>0 mode has a terminating primitive exp(lambda*u)*P,
   P=(Q-(DQ-(...)/lambda)/lambda)/lambda, lambda=-2sj.
   The zero mode follows by the same integrations by parts with
   u/(k+1) in place of 1/lambda. No huge factorial is evaluated. */
E risch_compact_modes(const Tower *c,E u,E h,E a,int sign,uint32_t n) {
    Field field={.x=c->x,.algebraic=c->depth!=0,.radical=c->depth?c:NULL};
    E q[DF_MAX+1],one=integer(1),j=index_for(u,0);
    if(!j || n>INT32_MAX) return 0;
    E lambda=mul(integer(-2*sign),j),p=integer(0),v=p;
    E base=op(a)==NEG?left(a):a;
    E exponent=right(base);
    if(u==c->x && op(base)==POW && left(base)==u &&
       cas_exact_den(exponent)==1 && num(exponent)>7) {
        /* D^k x^d = d! x^(d-k)/(d-k)!. Keep both factorials local
           to the inner sum so even a billionth power stays exact. */
        E k=index_for(u,j);
        if(!k) return 0;
        E h1=sub(exponent,k),d1=integer64((int64_t)num(exponent)+1);
        E ratio=node(DIV,cas_sum_factorial(exponent),node(FACT,h1,0));
        E weight=divide(power(integer(-1),k),power(lambda,add(k,one)));
        E row=node(MUL,ratio,mul(power(u,h1),weight));
        p=cas_finite_sum(row,k,integer(0),exponent);
        v=node(DIV,node(POW,u,d1),d1);
        if(op(a)==NEG) { p=neg(p); v=neg(v); }
    } else {
        E du=neg(h);
        q[0]=field_calc(&field,DIV,field_value(&field,a),du);
        int r=0;
        while(!field.bad && op(q[r])!=NUM) {
            if(r==DF_MAX) return 0;
            E d=field_diff(&field,q[r]);
            if(field.bad) return 0;
            q[++r]=field_calc(&field,DIV,d,du);
        }
        if(field.bad) return 0;
        for(int k=r;k>=0;k--) {
            p=divide(sub(q[k],p),lambda);
            /* Keep the integration factors exact even when a partial
               product of their denominators would overflow a NUM. */
            E term=sub(q[k],v);
            v=r>7 && k?node(DIV,node(MUL,u,term),integer(k+1)):
                divide(mul(u,term),integer(k+1));
        }
    }
    E m=integer(n);
    E choose=node(DIV,cas_sum_factorial(m),
                  node(MUL,node(FACT,j,0),node(FACT,sub(m,j),0)));
    E mode=mul(unary(EXP,mul(lambda,u)),p);
    E sum=cas_finite_sum(node(MUL,choose,mode),j,one,m);
    E scale=integer(sign<0 && (n%2)?-2:2);
    return node(DIV,add(v,sum),node(POW,scale,m));
}

/* W=1/f(u), t=(log|W|)' wrt u, t' = e W^2 = t^2-v.
   v=-1 on the circle, +1 on the hyperbola, e=-1 only for sech.
   J_n = integral(W^n du). Even powers become a binomial in t.
   For an affine multiplier q, integrate q*dJ by parts using
   int t^(2j+1) du = v^j (log|W|+sum v^i*t^(2i)/(2i)).
   Odd powers use (t W^(n-2))' = e*(n-1)*W^n + v*(n-2)*W^(n-2).
   Its homogeneous product is B_j=(-ev)^j (2j)!/(4^j j!^2).
   All factorials live inside a binder, never as printed integers. */
static E odd_scale(E j,int sign) {
    E a=cas_sum_factorial(mul(integer(2),j)),b=cas_sum_factorial(j);
    return node(DIV,a,node(MUL,node(POW,integer(4*sign),j),node(POW,b,integer(2))));
}
E risch_compact_sec(E u,int kind,E q,E b,uint32_t n) {
    bool hyper=kind>=SINH,inv=kind==SIN || kind==SINH;
    int e=kind==COSH?-1:1,v=hyper?1:-1;
    E j=index_for(u,0),m=integer(n/2),two=integer(2),one=integer(1);
    if(!j || n<3) return 0;
    E f=unary(kind,u),t=unary(hyper?TANH:TAN,u);
    if(inv) t=divide(integer(-1),t);
    else if(hyper) t=neg(t);
    E r=mul(two,j),w=divide(one,f);
    if(n%2) {
        if(!isint(b,0)) return 0;
        E init;
        if(inv) init=cas_log_abs(unary(hyper?TANH:TAN,divide(u,two)));
        else if(hyper) init=unary(ATAN,unary(SINH,u));
        else init=cas_log_abs(divide(add(one,unary(SIN,u)),f));
        E den=node(MUL,r,odd_scale(j,-e*v));
        E y=node(DIV,mul(t,power(w,sub(r,one))),den);
        E row=node(MUL,odd_scale(m,-e*v),add(divide(init,m),e<0?neg(y):y));
        return mul(q,cas_finite_sum(row,j,one,m));
    }
    E top=sub(m,one),d=add(r,one);
    E coef=node(DIV,cas_sum_factorial(top),node(MUL,node(FACT,j,0),node(FACT,sub(top,j),0)));
    if(hyper) coef=mul(power(integer(-1),sub(top,j)),coef);
    E y=mul(q,power(t,d));
    if(!isint(b,0)) {
        E i=index_for(u,j);
        if(!i) return 0;
        E sum=cas_finite_sum(term(t,mul(two,i),i,v<0),i,one,j);
        E z=sub(sum,unary(LOG,kind==COSH?f:unary(ABS,f)));
        if(v<0) z=mul(power(integer(-1),j),z);
        y=cas_sub_mul(y,b,z);
    }
    E ans=cas_finite_sum(node(MUL,coef,divide(y,d)),j,integer(0),top);
    return e<0 && (n/2)%2?neg(ans):ans;
}

