/* Real quadratic logarithms on complete half-lines. Use ordinary
   improper integrals, never a principal value at an interior pole. */
#include "integrate.h"

enum { MAX_ORDER=6 };
typedef struct { E a,b,c,d,scale,weight; int n; } Ray;
static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static E empty(void) { return node(NO_REAL,0,0); }
static E divergent(void) { return node(DIVERGES,0,0); }
static E root(E a) { return unary(SQRT,a); }
static bool zero(E a) { return isint(a,0) || (op(a)==REAL && !scalar(a)); }
static int sign(E a) {
    if(op(a)==REAL || op(a)==WIDE) return (scalar(a)>0)-(scalar(a)<0);
    return cas_strict_sign(a);
}
static bool nonnegative(E a) {
    int k=op(a);
    if(k==ABS || k==SQRT || k==EXP || zero(a)) return true;
    if(k==POW && cas_exact_den(right(a))==1 && !(num(right(a))%2)) return true;
    if(k==ADD || k==MUL) return nonnegative(left(a)) && nonnegative(right(a));
    return sign(a)>0;
}
static E test(E a,int k,E yes,E no) {
    if(yes==no) return yes;
    if(zero(a)) return k==EQ?yes:no;
    int s=sign(a);
    if(s) return (k==GT && s>0) || (k==LT && s<0)?yes:no;
    if(k==LT && nonnegative(a)) return no;
    if(op(a)==SUB && isint(right(a),1)) return piece(node(k,left(a),one()),yes,no);
    return piece(node(k,a,z()),yes,no);
}
static E limit_sign(E a) {
    E v=node(INF,0,0);
    if(nonnegative(a)) return v;
    return test(a,GT,v,neg(v));
}

/* Polynomials in the parameters, finite real constants, and expressions
   known to be real for every parameter value. Avoid erasing a parameter
   pole through polynomial cancellation. */
static bool real_coefficients(E f,int depth) {
    if(!depth) return false;
    int k=op(f);
    if(k<ADD) return k==NUM || k==WIDE || k==REAL || k==VAR || k==PI || k==EULER;
    E a=left(f),b=right(f);
    if(k==DIV && !sign(b)) return false;
    if(k==POW && (cas_exact_den(b)!=1 || num(b)<=0)) return false;
    if((k==LOG && sign(a)<=0) || (k==SQRT && !nonnegative(a))) return false;
    if(k>NEG && k!=LOG && k!=SQRT && k!=ABS && k!=EXP && k!=SIN && k!=COS) return false;
    return real_coefficients(a,depth-1) && (!b || real_coefficients(b,depth-1));
}
static bool even_pair(E p,E x,E *a,E *b) {
    int degree=polynomial_order(p,x);
    if((degree!=0 && degree!=2) || !real_coefficients(p,14)) return false;
    if(!degree) { *a=p; *b=z(); return true; }
    int mem=scratch_mark();
    E *v=cas_dense_poly(p,x,&degree);
    bool ok=!degree || zero(v[1]);
    *a=v[0]; *b=degree==2?v[2]:z();
    scratch_release(mem);
    return ok;
}

/* r^2=C/D>0, S=sqrt(A)+r sqrt(B), t=r sqrt(B)/S.
   For n=1, x=r tan(theta) yields pi log(S)/(D r).
   At fixed D the next order is -1/n times the C derivative.
   The scaled bracket P satisfies
     P[1]=log(S)
     2n P[n+1]=(2n-1)P[n]-t P_L-t(1-t)P_t, L=log(S).
   Keep only one short coefficient row and evaluate by Horner. */
static E regular(const Ray *v,E r,E den) {
    E u=mul(r,root(v->b)),s=add(root(v->a),u);
    E L=zero(v->b)?divide(unary(LOG,v->a),integer(2)):unary(LOG,s);
    if(v->n>1) {
        E t=divide(u,s),w=one(),p[MAX_ORDER]={0};
        for(int n=1;n<v->n;n++) {
            tick();
            E d=integer(2*n);
            for(int k=n;k>0;k--) {
                E q=k==n?z():cas_scale(2*n-1-k,p[k]);
                if(k>1) q=add(q,cas_scale(k-1,p[k-1]));
                else q=sub(q,w);
                p[k]=divide(q,d);
            }
            w=divide(cas_scale(2*n-1,w),d);
        }
        E y=z();
        for(int k=v->n-1;k>0;k--) y=cas_add_mul(p[k],y,t);
        L=cas_add_mul(mul(w,L),y,t);
        den=mul(den,cas_pow_int(v->c,v->n-1));
    }
    return divide(mul(v->scale,L),den);
}

/* For C/D<0, r^2=-C/D. At x=r the log must vanish. For a
   nonconstant argument this cancels exactly one power of x^2-r^2.
   With s=sqrt(A/B), integration of the derivative in s gives
       integral log((x^2+s^2)/(r^2+s^2))/(x^2-r^2)
         = pi/r (pi/2-atan(s/r)) = pi/r acos(sqrt(A)).
   The last form includes A=0 and B=0 without a division. */
static E interior(const Ray *v,E r) {
    if(v->n>1) {
        E bad=divergent();
        return test(v->b,EQ,test(sub(v->a,one()),EQ,z(),bad),bad);
    }
    if(isint(v->a,1)) return test(v->b,EQ,z(),divergent());
    if(zero(v->b)) return test(sub(v->a,one()),EQ,z(),divergent());
    E gap=cas_sub_mul(mul(v->d,sub(v->a,one())),v->b,v->c);
    if(sign(gap)) return divergent();
    E theta=unary(ACOS,root(v->a));
    E value=divide(mul(v->scale,theta),mul(v->d,r));
    return test(gap,EQ,value,divergent());
}
static E nonzero_pair(const Ray *v) {
    E c=v->c,d=v->d;
    int sc=nonnegative(c)?1:sign(c),sd=nonnegative(d)?1:sign(d);
    /* Form the square roots separately. The ratio C/D itself can
       overflow even when the coordinate and the integral are finite. */
    E u=root(sc>0?c:sc<0?neg(c):unary(ABS,c));
    E w=root(sd>0?d:sd<0?neg(d):unary(ABS,d));
    E r=divide(u,w);
    if(sc*sd<0) return interior(v,r);
    int s=sc?sc:sd;
    E den=s>0?mul(u,w):s<0?neg(mul(u,w)):mul(d,r);
    E good=regular(v,r,den);
    if(sc*sd>0 || c==d) return good;
    E bad=interior(v,r);
    if(sc) return test(d,sc>0?GT:LT,good,bad);
    if(sd) return test(c,sd>0?GT:LT,good,bad);
    return test(mul(c,d),GT,good,bad);
}
static E integrate(const Ray *v) {
    E a=v->a,b=v->b,c=v->c,d=v->d,t=sub(a,one());
    if(sign(a)<0 || sign(b)<0 || (zero(a) && zero(b))) return empty();
    if(zero(c) && zero(d)) return empty();
    E y=0;
    if(!zero(d)) {
        if(!zero(c)) y=nonzero_pair(v);
        if(!sign(c)) {
            /* At zero log(A+B x^2) has order two only if A=1. */
            E s=v->n%2?mul(v->weight,d):v->weight;
            E special=v->n==1?divide(mul(v->scale,root(b)),d):test(b,EQ,z(),limit_sign(s));
            E low=test(t,EQ,special,limit_sign(mul(t,s)));
            y=zero(c)?low:test(c,EQ,low,y);
        }
    }
    if(!sign(d)) {
        E s=v->n%2?mul(v->weight,c):v->weight;
        E high=test(b,EQ,test(t,EQ,z(),limit_sign(mul(t,s))),limit_sign(s));
        y=zero(d)?high:test(d,EQ,high,y);
    }
    /* A vanishing scalar removes isolated poles but the denominator
       polynomial must still be nonzero. */
    if(!sign(v->weight)) y=test(v->weight,EQ,z(),y);
    if(!sign(c) && !sign(d)) {
        E condition=add(unary(ABS,c),unary(ABS,d));
        y=test(condition,EQ,empty(),y);
    }
    if(!sign(a) && !sign(b)) y=test(add(a,b),EQ,empty(),y);
    return test(a,LT,empty(),test(b,LT,empty(),y));
}

/* Permit a scalar multiple, either division or a negative integer
   power, and x^(2n) as the C=0 specialization. */
static E kernel(E f,E x,bool whole,E weight) {
    E q=one();
    Ray v={.n=1};
    for(;;) {
        tick();
        int k=op(f);
        E a=left(f),b=right(f);
        if(k==NEG) { weight=neg(weight); f=a; continue; }
        if(k==LOG) break;
        if(k==DIV && isint(q,1)) { f=a; q=b; continue; }
        if(k!=MUL) return 0;
        if(op(a)==POW && cas_exact_num(right(a))<0) { E t=a; a=b; b=t; }
        if(op(b)==POW && cas_exact_den(right(b))==1 && num(right(b))<0 &&
           num(right(b))>=-MAX_ORDER && isint(q,1)) {
            f=a;
            q=cas_pow_int(left(b),-num(right(b)));
            continue;
        }
        if(!depends(b,x) && op(b)!=LOG) { E t=a; a=b; b=t; }
        if(depends(a,x) || !real_coefficients(a,10)) return 0;
        weight=mul(weight,a);
        f=b;
    }
    E p=left(f);
    if(op(q)==POW && cas_exact_den(right(q))==1 && num(right(q))>=2) {
        int n=num(right(q));
        if(left(q)==x && !(n%2)) {
            v.n=n/2; q=cas_pow_int(x,2);
        } else if(polynomial_order(left(q),x)==2) {
            v.n=n; q=left(q);
        }
        if(v.n>MAX_ORDER) return 0;
    }
    if(!even_pair(p,x,&v.a,&v.b) || !even_pair(q,x,&v.c,&v.d)) return 0;
    if(!depends(p,x) && !depends(q,x)) return 0;
    v.weight=weight;
    v.scale=mul(weight,whole?cas_scale(2,cas_pi()):cas_pi());
    return integrate(&v);
}

/* A common affine coordinate also covers translated whole lines
   and either ray starting at the center. Require an exact endpoint
   match, a nonzero constant slope, and no untransformed x anywhere. */
static E coordinate(E f,E x,int depth) {
    if(!depth || op(f)<ADD) return 0;
    E a=left(f),b=right(f);
    if(op(f)==POW && a!=x && isint(b,2) && polynomial_order(a,x)==1) return a;
    E u=coordinate(a,x,depth-1);
    return u || !b?u:coordinate(b,x,depth-1);
}
static E translate(E f,E x,E end) {
    E u=coordinate(f,x,12),t=var('|');
    if(!u || x==t || depends(f,t) || !real_coefficients(u,9)) return 0;
    E slope=diff(u,x);
    if(!sign(slope) || depends(slope,x)) return 0;
    if(end && (!real_coefficients(end,9) || depends(end,x) ||
               !zero(subst(u,x,end)))) return 0;
    E g=cas_guarded_subst(f,u,t);
    if(depends(g,x)) return 0;
    return kernel(g,t,!end,divide(one(),unary(ABS,slope)));
}
E cas_logray620(E f,E x,E lo,E hi) {
    bool minus=op(lo)==NEG && op(left(lo))==INF,plus=op(hi)==INF;
    int k=op(f);
    if((!minus && !plus) || (k!=DIV && k!=MUL && k!=LOG && k!=NEG) ||
       !contains_kind(f,LOG) || contains_kind(f,PIECE) || contains_kind(f,IMAG) ||
       contains_kind(f,INF) || cas_has_signal(f)) return 0;
    E end=minus?(plus?0:hi):lo;
    CasCheckpoint frame=cas_checkpoint();
    E y=!end || zero(end)?kernel(f,x,!end,one()):0;
    if(!y && contains_kind(f,POW)) {
        cas_rewind(frame.mem,frame.pool);
        y=translate(f,x,end);
    }
    scratch_release(frame.mem);
    if(op(y)==NO_REAL || op(y)==DIVERGES) return cas_branch_error(op(y));
    return retain_expr(frame.pool,y);
}
