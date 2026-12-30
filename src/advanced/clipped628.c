/* Exact finite-interval integrals of two polynomial pieces. A crossing
   polynomial D selects the negative and positive branch. Use a primitive
   of their difference only on the portion where D<0. Clamping each
   endpoint separately also handles symbolic and reversed bounds. */
#include "integrate.h"

#define Z integer(0)
#define O integer(1)
typedef struct { int d; E *a; } Moments;
static E cond(int k,E a,E b,E u,E v) { return piece(node(k,a,b),u,v); }
static E sq(E x) { return cas_pow_int(x,2); }
static E find_cut(E f,E x) {
    if(!depends(f,x)) return 0;
    int k=op(f);
    if(k==NEG) return find_cut(left(f),x);
    if(k==ABS || k==MIN_FN || k==MAX_FN || k==PIECE) return f;
    if(k<ADD || k>POW || (k==DIV && depends(right(f),x)) ||
       (k==POW && (cas_exact_den(right(f))!=1 || num(right(f))<=0))) return 0;
    E u=find_cut(left(f),x);
    return u || !right(f)?u:find_cut(right(f),x);
}
static bool moments(Moments *v,E f,E x) {
    int d=polynomial_order(f,x);
    if(d<0 || d>ROOT_DEG) return false;
    v->a=cas_dense_poly(f,x,&v->d);
    for(int i=0;i<=v->d;i++)
        v->a[i]=divide(v->a[i],integer(i+1));
    return true;
}
static E parameter_letter(E f) {
    if(op(f)==VAR) return f;
    if(op(f)<ADD || op(f)>NEG) return 0;
    E u=parameter_letter(left(f));
    return u || !right(f)?u:parameter_letter(right(f));
}
static E compact(E f) {
    E x=parameter_letter(f);
    int n=x?polynomial_order(f,x):0;
    if(n<1 || n>16 || scratch_available()<3072) return f;
    CasCheckpoint frame=cas_checkpoint();
    E *p=cas_dense_poly(f,x,&n),y=Z;
    for(int i=0;i<=n;i++) {
        if(op(p[i])!=NUM) { cas_rewind(frame.mem,frame.pool); return f; }
        if(!isint(p[i],0)) y=cas_add_mul(y,p[i],cas_pow_int(x,i));
    }
    scratch_release(frame.mem);
    return retain_expr(frame.pool,y);
}
static E at(const Moments *v,E t) {
    E y=Z;
    for(int i=v->d;i>=0;i--) y=cas_add_mul(v->a[i],t,y);
    return mul(t,y);
}
static E segment(const Moments *v,E lo,E hi) {
    return compact(sub(at(v,hi),at(v,lo)));
}
static void swap(E *a,E *b) { E t=*a; *a=*b; *b=t; }
static E linear(E negpart,E pospart,E x,E lo,E hi,E cut) {
    Moments a,b;
    if(!moments(&a,negpart,x) || !moments(&b,pospart,x)) return 0;
    if(op(lo)==NUM && op(hi)==NUM) {
        E mid=compact(add(segment(&a,lo,cut),segment(&b,cut,hi)));
        return cond(LE,cut,lo,segment(&b,lo,hi),
                    cond(GE,cut,hi,segment(&a,lo,hi),mid));
    }
    E offset=sub(at(&a,cut),at(&b,cut));
    E high=cond(LE,hi,cut,at(&a,hi),add(at(&b,hi),offset));
    E low=cond(LE,lo,cut,at(&a,lo),add(at(&b,lo),offset));
    return sub(high,low);
}
static E clamp(E t,E l,E r) {
    return binary(MAX_FN,l,binary(MIN_FN,t,r));
}
static E root(E s,int n) {
    return n==2?unary(SQRT,s):power(s,rat(1,n));
}
static E even_power(E negpart,E pospart,E x,E lo,E hi,E center,E s,int n) {
    Moments outside,inside,delta;
    if(!moments(&outside,pospart,x) || !moments(&inside,negpart,x) ||
       !moments(&delta,sub(negpart,pospart),x)) return 0;
    E base=segment(&outside,lo,hi);
    if(op(s)==NUM && num(s)<=0) return base;
    E l=sub(lo,center),h=sub(hi,center);
    E r=root(s,n);
    E a=op(l)==NUM?cas_pow_int(l,n):0,b=op(h)==NUM?cas_pow_int(h,n):0;
    if(!a || !b || op(a)!=NUM || op(b)!=NUM) {
        E left=sub(center,r),right=add(center,r);
        E u=clamp(lo,left,right),v=clamp(hi,left,right);
        return cond(LE,s,Z,base,add(base,segment(&delta,u,v)));
    }
    /* With numeric endpoints, no nested min/max is needed. U(c+r)
       is even(s)+r*odd(s), reducing all high powers of the radical. */
    E even=Z,odd=Z;
    if(n>2) {
        /* Center is zero. Reduce t^k by t^n=s before specializing. */
        for(int i=0;i<=delta.d;i++) {
            if(isint(delta.a[i],0)) continue;
            int k=i+1;
            E t=mul(cas_pow_int(s,k/n),cas_pow_int(r,(k%n)&~1));
            E *acc=(k&1)?&odd:&even;
            *acc=cas_add_mul(*acc,delta.a[i],t);
        }
    } else for(int i=delta.d;i>=-1;i--) {
        E y=add(mul(center,even),mul(s,odd));
        odd=add(even,mul(center,odd));
        even=i<0?y:add(y,delta.a[i]);
    }
    E tail=mul(r,odd),u=sub(even,tail),v=add(even,tail);
    E full=segment(&inside,lo,hi);
    E small=(num(l)<0 && num(h)>0)?add(base,cas_scale(2,tail)):base;
    extern int risch_cut_compare(E,E);
    int order=risch_cut_compare(a,b);
    if(order==2) return 0;
    E result=full;
    if(order) {
        E mid;
        if(order<0) mid=add(base,sub(v,at(&delta,lo)));
        else { swap(&a,&b); mid=add(base,sub(at(&delta,hi),u)); }
        result=cond(GE,s,b,full,mid);
    }
    if(!isint(a,0)) result=cond(LE,s,a,small,result);
    return cond(LE,s,Z,base,result);
}

E cas_clipped628(E f,E x,E lo,E hi) {
    if(contains_kind(lo,INF) || contains_kind(hi,INF) || contains_kind(f,INF) ||
       contains_kind(f,IMAG) || contains_kind(lo,IMAG) || contains_kind(hi,IMAG) ||
       contains_kind(f,REAL) || contains_kind(lo,REAL) || contains_kind(hi,REAL)) return 0;
    E t=find_cut(f,x);
    if(!t) return 0;
    if(op(t)!=PIECE && (contains_kind(t,SIN) || contains_kind(t,COS) ||
       (op(t)==ABS && t==f && cas_sum_parameters(t,x) && (contains_kind(t,EXP) ||
        contains_kind(t,LOG) || contains_kind(t,SINH) || contains_kind(t,SQRT))))) {
        extern E cas_abs_wave73(E,E,E,E,E);
        CasCheckpoint frame=cas_checkpoint();
        E y=cas_abs_wave73(f,t,x,lo,hi);
        scratch_release(frame.mem);
        if(y) return retain_expr(frame.pool,y);
        rewind_pool(frame.pool);
    }
    E a=left(t),b=right(t),u,v,diff;
    if(op(t)==ABS) {
        if(!cas_sum_parameters(f,x) && !contains_kind(lo,VAR) && !contains_kind(hi,VAR)) return 0;
        u=neg(a); v=a; diff=a;
    } else if(op(t)==PIECE) {
        if(op(a)<LT || op(a)>GE) return 0;
        u=left(b); v=right(b);
        if(op(a)>=GT) swap(&u,&v);
        diff=sub(left(a),right(a));
    } else {
        u=a; v=b;
        if(op(t)==MAX_FN) swap(&u,&v);
        diff=sub(a,b);
    }
    int n=polynomial_order(diff,x);
    if(n<1 || n>ROOT_DEG) return 0;
    E *p=cas_dense_poly(diff,x,&n);
    if(!n || isint(p[n],0)) return 0;
    if(n>2 || op(p[n])!=NUM)
        for(int i=1;i<n;i++) if(!isint(p[i],0)) return 0;
    if(op(p[n])!=NUM && op(t)!=PIECE && op(lo)==NUM && op(hi)==NUM) {
        /* At slope zero the two polynomials keep their order on the
           whole interval. Do not divide by that slope on this branch. */
        u=subst(f,t,u); v=subst(f,t,v);
        Moments a,b;
        if(!moments(&a,u,x) || !moments(&b,v,x)) return 0;
        E left=segment(&a,lo,hi),right=segment(&b,lo,hi);
        E k=p[n],s=divide(neg(p[0]),k),r=root(s,n);
        E c=clamp(r,lo,hi),up,down;
        if(n&1) {
            E delta=sub(at(&a,c),at(&b,c));
            up=add(sub(at(&b,hi),at(&a,lo)),delta);
            down=sub(sub(at(&a,hi),at(&b,lo)),delta);
        } else {
            E d=clamp(neg(r),lo,hi);
            E delta=sub(segment(&a,d,c),segment(&b,d,c));
            up=cond(LE,s,Z,right,add(right,delta));
            down=cond(LE,s,Z,left,sub(left,delta));
        }
        return cond(EQ,k,Z,cond(LT,p[0],Z,left,right),cond(GT,k,Z,up,down));
    }
    if(!cas_exact_num(p[n])) return 0;
    if(op(t)==PIECE && n==1) return 0;
    if(op(t)==ABS && t==f && n==1) return 0;
    if(num(p[n])<0) swap(&u,&v);
    u=subst(f,t,u);
    v=subst(f,t,v);
    E s=divide(neg(p[0]),p[n]);
    if(n&1) return linear(u,v,x,lo,hi,root(s,n));
    E center=n==2?divide(neg(p[1]),cas_scale(2,p[2])):Z;
    s=compact(add(sq(center),s));
    return even_power(u,v,x,lo,hi,center,s,n);
}
