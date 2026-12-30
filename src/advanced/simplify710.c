/* Small algebraic rewrites common to ordinary input and simplify().
   Keep denominators that depend on a symbol. Never distribute a
   product if the expanded polynomial would take more room. */
#include "qfield.h"
extern E cas_simple_terms710(E);
extern E cas_mq_value79(E,E *);
extern bool cas_limit_identity710(E,E);
#define Z integer(0)
#define O integer(1)
static int size(E f,int cap) {
    if(!f || cap<=0) return 0;
    if(op(f)<ADD) return 1;
    int a=1+size(left(f),cap-1);
    return a+size(right(f),cap-a);
}
static bool sq(E f,int kind) {
    return op(f)==POW && isint(right(f),2) && op(left(f))==kind;
}
static E positive_argument(E a) {
    if(op(a)==NEG) return left(a);
    if(op(a)==NUM && num(a)<0) return neg(a);
    if(op(a)==MUL && cas_exact_num(left(a))<0) return mul(neg(left(a)),right(a));
    return 0;
}
static E trig(int k,E a,E b) {
    if(k==SUB && isint(a,1) && (sq(b,SIN)||sq(b,COS)))
        return cas_pow_int(unary(sq(b,SIN)?COS:SIN,left(left(b))),2);
    if(k==SUB && sq(a,COSH) && sq(b,SINH) && left(left(a))==left(left(b))) return O;
    if((sq(a,COS)&&sq(b,SIN)) || (sq(a,SIN)&&sq(b,COS))) {
        E t=left(left(a));
        if(t==left(left(b))) {
            if(k==ADD) return O;
            E y=unary(COS,cas_scale(2,t));
            return sq(a,COS)?y:neg(y);
        }
    }
    if(op(a)==MUL && op(b)==MUL) {
        E u=left(a),v=right(a),w=left(b),z=right(b);
        if(op(u)==COS && op(v)==SIN) { E tmp=u;u=v;v=tmp; }
        if(op(w)==COS && op(z)==SIN) { E tmp=w;w=z;z=tmp; }
        if(op(u)==SIN && op(v)==COS && op(w)==SIN && op(z)==COS &&
           left(u)==left(z) && left(v)==left(w)) return unary(SIN,binary(k,left(u),left(v)));
        if(op(u)==COS && op(v)==COS && op(w)==SIN && op(z)==SIN &&
           ((left(u)==left(w)&&left(v)==left(z)) || (left(u)==left(z)&&left(v)==left(w))))
            return unary(COS,binary(k==ADD?SUB:ADD,left(u),left(v)));
    }
    return 0;
}
static E radical(E a) {
    if(op(a)==POW && cas_exact_den(right(a))==1 && num(right(a))>0 && !(num(right(a))&1)) {
        int n=num(right(a))/2;
        return cas_pow_int(n&1?unary(ABS,left(a)):left(a),n);
    }
    if(op(a)==MUL && (op(left(a))==NUM || sq(left(a),VAR)) && sq(right(a),VAR)) {
        if(op(left(a))==NUM && num(left(a))<0) return 0;
        return mul(unary(SQRT,left(a)),unary(ABS,left(right(a))));
    }
    /* sqrt(A +/- B sqrt(C)) = sqrt(u) +/- sqrt(v), u >= v >= 0 */
    if((op(a)!=ADD && op(a)!=SUB) || cas_exact_num(left(a))<=0) return 0;
    E t=right(a),b=O,h=left(a);
    if(op(t)==MUL && cas_exact_num(left(t))>0) { b=left(t);t=right(t); }
    if(op(t)!=SQRT || cas_exact_num(left(t))<=0) return 0;
    E d=sub(cas_pow_int(h,2),mul(cas_pow_int(b,2),left(t)));
    if(op(d)!=NUM || num(d)<0 || op(d=unary(SQRT,d))!=NUM) return 0;
    E u=mul(rat(1,2),add(h,d)),v=mul(rat(1,2),sub(h,d));
    if(op(u)!=NUM || op(v)!=NUM || num(v)<0) return 0;
    return binary(op(a),unary(SQRT,u),unary(SQRT,v));
}
static bool protected_divisor(E f) {
    int k=op(f);
    if(k<ADD) return false;
    E a=left(f),b=right(f);
    if((k==DIV && contains_kind(b,VAR)) ||
       (k==POW && cas_exact_num(b)<=0 && contains_kind(a,VAR))) return true;
    return protected_divisor(a) || (b && protected_divisor(b));
}
static E local(E f,E a,E b,bool deep) {
    int k=op(f);
    if(k==SQRT) {
        E r=radical(a);
        if(r) return r;
    }
    if(k==ABS || (k>=SIN && k<=TANH && k!=ACOS) || k==ERF_FN || k==ERFI_FN || k==SINT) {
        E t=positive_argument(a);
        if(t) {
            E y=unary(k,t);
            return k==ABS||k==COS||k==COSH?y:neg(y);
        }
    }
    if(k==ADD || k==SUB) {
        E t=trig(k,a,b);
        if(t && !protected_divisor(f)) return t;
        if(op(a)==LOG && op(b)==LOG && cas_strict_sign(left(a))>0 && cas_strict_sign(left(b))>0) {
            E y=binary(k==ADD?MUL:DIV,left(a),left(b));
            if(!contains_kind(y,REAL)) return unary(LOG,y);
        }
        if(deep && (op(a)==ATAN || op(b)==ATAN || op(a)==ASIN || op(b)==ASIN)) {
            E c=mul(rat(1,4),cas_pi());
            if(cas_limit_identity710(f,c)) return c;
        }
    }
    if((k==MUL || k==DIV) && op(a)==EXP && op(b)==EXP && !protected_divisor(f))
        return unary(EXP,binary(k==MUL?ADD:SUB,left(a),left(b)));
    if(k==MUL && op(a)==NUM && num(a)==1 && den(a)==2 && op(b)==LOG &&
       cas_exact_num(left(b))>0) {
        E r=unary(SQRT,left(b));
        if(op(r)==NUM) return unary(LOG,r);
    }
    if(k==ASIN && (a==rat(1,2) || a==rat(-1,2))) return mul(rat(num(a),6),cas_pi());
    if(a==left(f) && b==right(f)) return f;
    if(protected_divisor(f)) return node(k,a,b);
    return b?binary(k,a,b):unary(k,a);
}
static E walk(E f,int depth,int *fuel,bool deep) {
    if(!f || op(f)<ADD || !depth || --*fuel<0) return f;
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==PIECE) {
        E y=walk(left(b),depth-1,fuel,deep),n=walk(right(b),depth-1,fuel,deep);
        return piece(a,y,n);
    }
    if((k>ABS && k!=ERF_FN && k!=ERFI_FN && k!=SINT) || (k>=EQ && k<=NE)) return f;
    E p=walk(a,depth-1,fuel,deep),q=b?walk(b,depth-1,fuel,deep):0;
    return local(f,p,q,deep);
}
static E variable(E f) {
    if(op(f)==VAR) return f;
    if(op(f)<ADD) return 0;
    E x=variable(left(f));
    return x?x:variable(right(f));
}
static E shorten(E f,bool deep) {
    if(op(f)<ADD || contains_kind(f,IMAG) || contains_kind(f,INF) ||
       contains_kind(f,REAL) || cas_has_signal(f)) return f;
    int fuel=180;
    E y=walk(f,28,&fuel,deep);
    y=cas_simple_terms710(y);
    if(!deep || size(y,56)>=56) return y;
    if(!contains_kind(y,VAR) && contains_kind(y,SQRT) && contains_kind(y,DIV)) {
        E r=cas_mq_value79(y,NULL);
        if(r && size(r,56)<=size(y,56)+2) return r;
    }
    if((op(y)==ADD || op(y)==SUB) && !protected_divisor(y)) {
        E x=variable(y);
        if(x && !cas_sum_parameters(y,x)) {
            int d=polynomial_order(y,x);
            QFrac q;
            if(d>=0 && d<=10 && qf_read(y,x,&q) && q.q.d==0 && isint(q.q.c[0],1)) {
                E r=qp_expr(&q.p,x);
                if(size(r,56)<size(y,56)) return r;
            }
        }
    }
    return y;
}
E cas_simplify710(E f,bool explicit) {
    if(!f || op(f)==PAIR || !cas_scalar_input(f)) return f;
    CasCheckpoint cp=cas_checkpoint();
    E y=shorten(f,explicit);
    scratch_release(cp.mem);
    return retain_expr(cp.pool,y);
}
