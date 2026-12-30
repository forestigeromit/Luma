/* A single high power f(u)^n in an algebraic change of variable.
   With Q=A/(du/dx), D=d/du, f''=v*f and (f')^2=v*f^2+e,
   J_n = int f^n du = (v*f'*f^(n-1)-v*e*(n-1)*J_(n-2))/n.
   For n=2m+p let B_m=(-v*e)^m product (2j+p-1)/(2j+p).
   Then J_n/B_m=J_p+v*f'*sum f^(2j+p-1)/((2j+p) B_j).
   A second integral replaces f'*f^(d-1) by f^d/d. This keeps
   even an affine multiplier in a single sum. In particular, no
   alternating exponential expansion is used for powers of sinh. */
#include "radfield.h"
#include "dfield.h"

static E scale(E j,int sign,bool odd) {
    E two=integer(2),r=mul(two,j);
    E a=cas_sum_factorial(r),b=cas_sum_factorial(j);
    E z=node(DIV,a,node(MUL,node(POW,integer(4*sign),j),node(POW,b,two)));
    if(odd) z=node(DIV,integer(1),node(MUL,add(r,integer(1)),z));
    return z;
}

/* More generally put I_d(Q)=int Q*f^d du. Two integrations by
   parts give, for d=2j+p>=2,
     I_d(Q)/B_j - I_(d-2)(Q)/B_(j-1)
       = (Q*v*f'*f^(d-1)-v*Q'*f^d/d)/(d*B_j)
         + v*I_d(Q'')/(d^2*B_j).
   Build the innermost sum first. The number of indices depends on
   the degree of Q, never on n. No factorial can escape its binder. */
static E moments(E u,E *idx,int kind,E *q,int deg,uint32_t n,E integral) {
    bool odd=n%2,hyper=kind>=SINH;
    E m=integer(n/2),one=integer(1),two=integer(2),zero=integer(0);
    int sign=kind==SINH?-1:1;
    E f=unary(kind,u),tail=zero,base=zero;
    E g=unary(kind==SIN?COS:kind==COS?SIN:kind==SINH?COSH:SINH,u);
    if(kind==SIN) g=neg(g);  /* vf' */
    for(int i=deg&~1;i>=0;i-=2) {
        E j=idx[i/2],d=mul(two,j);
        if(odd) d=add(d,one);
        E b=i<deg?q[i+1]:zero;
        if(odd) {
            E t=cas_sub_mul(base,b,f);
            base=add(mul(q[i],g),hyper?t:neg(t));
        } else if(i) base=q[i-1];
        else if(integral) base=integral;
        else {
            base=zero;
            for(int k=deg;k>=i;k--) {
                E t=sub(q[k],base);
                base=deg-i>7 && k>i?node(DIV,node(MUL,u,t),integer(k-i+1)):
                    divide(mul(u,t),integer(k-i+1));
            }
        }
        E y=mul(q[i],mul(g,power(f,sub(d,one))));
        E z=mul(b,divide(power(f,d),d));
        E row=hyper?sub(y,z):add(y,z);
        E w=scale(j,sign,false);
        row=odd?mul(row,w):divide(row,mul(d,w));
        if(!isint(tail,0)) {
            E v=divide(tail,power(d,two));
            row=hyper?add(row,v):sub(row,v);
        }
        if(i) tail=add(base,cas_finite_sum(row,j,one,idx[i/2-1]));
        else {
            E value=cas_sum_denominator(base,m)?node(DIV,base,m):divide(base,m);
            E terms=add(value,row);
            tail=cas_finite_sum(node(MUL,scale(m,sign,odd),terms),j,one,m);
        }
    }
    return tail;
}

E risch_compact_wave(const Tower *c,E u,E h,E a,int kind,uint32_t n) {
    Field field={.x=c->x,.algebraic=c->depth!=0,.radical=c->depth?c:NULL};
    E q[DF_MAX+1],idx[DF_MAX/2+1];
    if(n<=DF_MAX || n>INT32_MAX) return 0;
    q[0]=field_calc(&field,DIV,field_value(&field,a),h);
    int r=0;
    while(!field.bad && op(q[r])!=NUM) {
        if(r==DF_MAX) return 0;
        E d=field_diff(&field,q[r]);
        if(field.bad) return 0;
        q[++r]=field_calc(&field,DIV,d,h);
    }
    if(field.bad) return 0;
    int used=0;
    for(const char *p="jklmnprstuvwxyzabcdfghoq";*p && used<=r/2;p++) {
        E v=var(*p);
        if(v!=c->x && !depends(u,v) && lookup(*p)==v) idx[used++]=v;
    }
    if(used<=r/2) return 0;
    E integral=0;
    if(n%2==0 && r>=2) {
        /* The mean mode integrates Q du = A dx. Prefer the short
           polynomial primitive to a long alternating combination. */
        QFrac *p=scratch_try(sizeof *p);
        if(p && qf_read(a,c->x,p) && p->q.d==0) {
            integral=integer(0);
            for(int i=p->p.d;i>=0;--i) {
                E factor=divide(divide(p->p.c[i],p->q.c[0]),integer(i+1));
                if(op(factor)!=NUM) { integral=0; break; }
                integral=cas_add_mul(integral,factor,cas_pow_int(c->x,i+1));
            }
        }
    }
    return moments(u,idx,kind,q,r,n,integral);
}



/* The derivative of a long reduction can lose all significant digits
   to cancellation. Recover a prospective amplitude from the unique
   f^(2j+p-1)*f' term, then prove the whole identity by rebuilding the
   exact finite reduction. Inspect only integer powers in the same
   binder. Treat any change to a coefficient, phase or bound as a miss. */
static E wave_weight(E t,E j,E d,E *wave) {
    tick();
    int k=op(t);
    if(k<ADD || k>NEG) return 0;
    E a=left(t),b=right(t);
    if(k==MUL && op(b)==POW && right(b)==d) {
        E f=left(b);
        int type=op(f);
        if(type!=SIN && type!=COS && type!=SINH && type!=COSH) return 0;
        int other=type==SIN?COS:type==COS?SIN:type==SINH?COSH:SINH;
        E g=node(other,left(f),0);
        if(op(a)==NEG) a=left(a);
        if(a!=g && !(op(a)==MUL && right(a)==g)) return 0;
        *wave=f;
        return a==g?integer(1):left(a);
    }
    E y=wave_weight(a,j,d,wave);
    if(y || !b || k==POW || k==DIV) return y;
    y=wave_weight(b,j,d,wave);
    if(y && k==MUL && !depends(a,j)) y=mul(a,y);
    return y;
}

/* Products and additions parse left-associatively. Compare exact
   expression nodes after reassociation, never rendered decimals. */
static E associate(int k,E a,E b) {
    if(k==ADD && op(b)==SUB)
        return node(SUB,associate(ADD,a,left(b)),right(b));
    if(op(b)==k) return associate(k,associate(k,a,left(b)),right(b));
    return node(k,a,b);
}
static E ordered(E f) {
    tick();
    int k=op(f);
    if(k<ADD) return f;
    E a=ordered(left(f)),b=ordered(right(f));
    if(k==MUL || k==ADD) return associate(k,a,b);
    if(k==POW && cas_exact_den(b)==1 && num(b)>=16 && num(b)<32 &&
       (isint(a,4) || isint(a,-4))) return power(a,b);
    return node(k,a,b);
}

E cas_wave_derivative(E f,E x) {
    E args=right(f),j=left(args),bounds=right(args),m=right(bounds);
    E body=left(f),w=left(body);
    if(op(body)!=MUL || op(w)!=DIV || !isint(left(bounds),1) ||
       cas_exact_den(m)!=1 || num(m)<16 || num(m)>INT32_MAX/2) return 0;
    int p=isint(left(w),1);
    if(!p && op(left(w))!=FACT) return 0;
    E d=mul(integer(2),j);
    if(!p) d=sub(d,integer(1));
    E wave=0,q=wave_weight(right(body),j,d,&wave);
    if(!q || depends(q,j) || depends(wave,j) || cas_sum_held(q) ||
       cas_sum_held(wave) || !depends(wave,x)) return 0;
    E n=integer(num(m)*2+p),u=left(wave);
    E a=mul(q,diff(u,x)),original=mul(a,power(wave,n));
    extern E risch_algebraic_tangent(E,E,E,E,bool *);
    for(int i=0;i<2;i++) {
        CasCheckpoint check_base=cas_checkpoint();
        int base=check_base.pool,mem=check_base.mem;
        bool proved=false;
        E v=risch_algebraic_tangent(original,x,0,0,&proved);
        scratch_release(mem);
        if(v==f || (op(v)==FINITE_SUM && ordered(v)==ordered(f))) {
            rewind_pool(base);
            return original;
        }
        rewind_pool(base);
        original=neg(original);
    }
    return 0;
}
