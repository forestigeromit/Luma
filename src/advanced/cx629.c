/* Final scalar reduction in Q(i). Keep symbolic formulas and containers
   intact. Use exact rational components and quarter turns only. */
#include "integrate.h"

typedef struct { E r,i; } Gaussian;
static E one(void) { return integer(1); }
static E zero(void) { return integer(0); }
static bool exact(Gaussian u) { return op(u.r)==NUM && op(u.i)==NUM; }

static bool product(Gaussian *v,Gaussian a,Gaussian b,bool divide_by_b) {
    E n=one();
    if(divide_by_b) {
        if(isint(b.r,0) && isint(b.i,0)) fail("Divide by zero");
        n=add(mul(b.r,b.r),mul(b.i,b.i));
        if(op(n)!=NUM || !num(n)) return false;
        b.i=neg(b.i);
    }
    E x=sub(mul(a.r,b.r),mul(a.i,b.i)),y=add(mul(a.r,b.i),mul(a.i,b.r));
    if(op(x)!=NUM || op(y)!=NUM) return false;
    *v=(Gaussian){divide(x,n),divide(y,n)};
    return exact(*v);
}

static bool ipower(Gaussian *v,Gaussian a,int n) {
    Gaussian p={one(),zero()};
    if(n<0) {
        if(n==INT32_MIN || !product(&a,p,a,true)) return false;
        n=-n;
    }
    while(n) {
        tick();
        if(n%2 && !product(&p,p,a,false)) return false;
        n/=2;
        if(n && !product(&a,a,a,false)) return false;
    }
    *v=p;
    return true;
}

static E magnitude(Gaussian z) {
    E d=add(mul(z.r,z.r),mul(z.i,z.i));
    return op(d)==NUM?unary(SQRT,d):0;
}

/* Principal square root, with nonnegative imaginary part on the
   negative real axis. Do not expand non-square roots into long sums. */
static bool root(Gaussian *v,Gaussian a) {
    E m=magnitude(a);
    if(op(m)!=NUM) return false;
    E x=mul(rat(1,2),add(m,a.r)),y=mul(rat(1,2),sub(m,a.r));
    if(op(x)!=NUM || op(y)!=NUM || num(x)<0 || num(y)<0) return false;
    v->r=unary(SQRT,x);
    v->i=unary(SQRT,y);
    if(num(a.i)<0) v->i=neg(v->i);
    return exact(*v);
}

/* Accept exp(i*pi*r) only for exact quarter turns. Other rotations may
   involve new radicals, and are usually shorter in exponential form. */
static E rotation(E f,int *bits,int depth) {
    if(depth>16) return 0;
    int k=op(f);
    if(k==NUM) return f;
    if(k==PI || k==IMAG) {
        int bit=k==PI?1:2;
        if(*bits&bit) return 0;
        *bits|=bit;
        return one();
    }
    if(k!=MUL && k!=DIV && k!=NEG) return 0;
    E a=rotation(left(f),bits,depth+1);
    if(!a || op(a)!=NUM) return 0;
    if(k==NEG) return neg(a);
    E b=k==MUL?rotation(right(f),bits,depth+1):right(f);
    return op(b)==NUM && (k==MUL || num(b))?binary(k,a,b):0;
}

static int quadrant(E phase) {
    int bits=0;
    E t=rotation(phase,&bits,0);
    if(bits!=3 || op(t)!=NUM || den(t)>2) return -1;
    return ((num(t)%4)*(2/den(t))+8)%4;
}

/* The whole value need not be Gaussian. At a Fourier band edge the
   phase can be a quarter turn even when the amplitude contains pi.
   Visit only arithmetic, never conditions or unevaluated branches. */
static E fold_turns(E f,int depth,int *budget) {
    int k=op(f);
    if(k<ADD || depth>16 || --*budget<0) return f;
    if(k==EXP) {
        int n=quadrant(left(f));
        if(n<0) return f;
        E u=(n&1)?node(IMAG,0,0):one();
        return n>=2?neg(u):u;
    }
    if((k<ADD || k>DIV) && k!=NEG) return f;
    E a=left(f),b=right(f),u=fold_turns(a,depth+1,budget);
    E v=b?fold_turns(b,depth+1,budget):0;
    if(u==a && v==b) return f;
    return b?binary(k,u,v):neg(u);
}

static bool read_scalar(Gaussian *v,E f,int depth,int *budget,bool probe) {
    tick();
    if(depth>(probe?10:24) || --*budget<0 || scratch_available()<1536) return false;
    int k=op(f);
    if(k==NUM) { *v=(Gaussian){f,zero()}; return true; }
    if(k==IMAG) { *v=(Gaussian){zero(),one()}; return true; }
    E p=left(f),q=right(f);
    if(k==EXP) {
        int n=quadrant(p);
        return n>=0 && ipower(v,(Gaussian){zero(),one()},n);
    }
    if((k<ADD || k>NEG) && k!=SQRT && k!=ABS) return false;
    if(k==POW && cas_exact_den(q)!=1) return false;
    Gaussian a,b;
    if(!read_scalar(&a,p,depth+1,budget,probe)) return false;
    if(k==NEG) { *v=(Gaussian){neg(a.r),neg(a.i)}; return true; }
    if(k==POW) {
        if(probe && num(q)<=0 && isint(a.r,0) && isint(a.i,0)) return false;
        return ipower(v,a,num(q));
    }
    if(k==SQRT) return root(v,a);
    if(k==ABS) { *v=(Gaussian){magnitude(a),zero()}; return exact(*v); }
    if(!read_scalar(&b,q,depth+1,budget,probe)) return false;
    if(probe && k==DIV && isint(b.r,0) && isint(b.i,0)) return false;
    if(k==MUL || k==DIV) return product(v,a,b,k==DIV);
    *v=(Gaussian){binary(k,a.r,b.r),binary(k,a.i,b.i)};
    return exact(*v);
}

/* Conditions can occur inside an inactive branch. A pole or a
   non-Gaussian operand is inconclusive, never a reason to enter it. */
int cas_cx_equal718(E a,E b) {
    int base=mark(),budget=72,out=-1;
    Gaussian u,v;
    if(read_scalar(&u,a,0,&budget,true) && read_scalar(&v,b,0,&budget,true))
        out=u.r==v.r && u.i==v.i;
    rewind_pool(base);
    return out;
}
E cas_exact_cx629(E f) {
    if(op(f)<ADD || op(f)>ABS || !contains_kind(f,IMAG) || contains_kind(f,VAR))
        return f;
    if(op(f)==MUL && op(left(f))==NUM && op(right(f))==IMAG) return f;
    int base=mark(),budget=96;
    Gaussian z;
    E result=0;
    if(op(f)==ABS) {
        if(read_scalar(&z,left(f),0,&budget,false)) result=magnitude(z);
    } else if(read_scalar(&z,f,0,&budget,false)) {
        E i=node(IMAG,0,0);
        E a=num(z.i)<0?neg(z.i):z.i;
        E term=num(a)==1?divide(i,integer(den(a))):mul(a,i);
        result=binary(num(z.i)<0?SUB:ADD,z.r,term);
    }
    if(!result && op(f)!=EXP && contains_kind(f,PI) && contains_kind(f,EXP)) {
        rewind_pool(base);
        budget=64;
        result=fold_turns(f,0,&budget);
    }
    if(!result || result==f) { rewind_pool(base); return f; }
    return retain_expr(base,result);
}
