/* Principal parts of rational sequences on one or both parity classes.
   For p=1 use the finite part -psi(t) only after the full rational
   sequence has passed the degree test. Never add two divergent sums. */
#include "integrate.h"

#define Z integer(0)
#define O integer(1)
enum { SHIFTS=10, WEIGHT=33 };
typedef struct { E h; int m; } Pole722;
typedef struct {
    E x,lo,hi,scale,imag;
    int n,degree;
    bool alt;
    Pole722 poles[SHIFTS];
} Rational722;

extern E cas_simple_terms710(E);
static bool whole(E x) { return cas_exact_den(x)==1; }
static E light(E f) {
    return op(f)==ADD || op(f)==SUB?cas_simple_terms710(f):f;
}
static bool add_pole(Rational722 *r,E h,int m) {
    if(r->degree>WEIGHT-m) return false;
    h=light(h);
    r->degree+=m;
    for(int j=0;j<r->n;j++) {
        if(r->poles[j].h==h || isint(light(sub(r->poles[j].h,h)),0)) {
            r->poles[j].m+=m;
            return true;
        }
    }
    if(r->n==SHIFTS) return false;
    r->poles[r->n++]=(Pole722){h,m};
    return true;
}
static bool denominator(Rational722 *r,E f,int m) {
    tick();
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==MUL) return denominator(r,a,m) && denominator(r,b,m);
    if(k==POW && whole(b) && num(b)>0 && num(b)<=WEIGHT/m)
        return denominator(r,a,num(b)*m);
    if(k==NEG) {
        if(m%2) r->scale=neg(r->scale);
        return denominator(r,a,m);
    }
    int d=polynomial_order(f,r->x);
    if(d<0 || d>2) return false;
    int mem=scratch_mark();
    E *c=cas_dense_poly(f,r->x,&d);
    if(!c || !cas_exact_num(c[d])) return false;
    r->scale=mul(r->scale,cas_pow_int(c[d],m));
    if(op(r->scale)!=NUM) return false;
    E h=d?divide(c[d-1],c[d]):0,disc=0;
    if(d==2) {
        h=divide(h,integer(2));
        disc=light(sub(mul(h,h),divide(c[0],c[2])));
        if(op(disc)!=NUM || op(h)!=NUM) return false;
    }
    scratch_release(mem);
    if(d<2) return !d || add_pole(r,h,m);
    if(num(disc)<0) r->imag=unary(SQRT,neg(disc));
    E root=unary(SQRT,disc);
    return add_pole(r,sub(h,root),m) && add_pole(r,add(h,root),m);
}

/* Positive and negative integer offsets are checked before combining
   principal parts. An apparent cancellation cannot repair an input
   with a zero denominator on the summation lattice. */
static bool regular(Rational722 *r,E t) {
    if(contains_kind(t,VAR) || contains_kind(t,IMAG)) return true;
    if(whole(t) && num(t)<=0) {
        if(op(r->hi)==INF) fail("Divide by zero");
        return false;
    }
    if(op(t)==NUM) return true;
    double z=numeric(t,0,0);
    if(op(t)==REAL && z<=0 && z==floor(z) && op(r->hi)==INF) fail("Divide by zero");
    return isfinite(z) && (z>0 || fabs(z-round(z))>1e-10);
}

static E lattice(E t,int p,bool alt) {
    /* Before a negative half-integer the two halves of the
       finite symmetric segment cancel exactly in these parities. */
    if(op(t)==NUM && den(t)==2 && num(t)<0 && (p%2!=alt)) t=sub(O,t);
    E n=integer(p-1),z;
    if(alt) {
        E u=cas_psi720(n,divide(t,integer(2)));
        E v=cas_psi720(n,divide(add(t,O),integer(2)));
        return divide(p%2?sub(v,u):sub(u,v),mul(integer64(INT64_C(1)<<p),unary(FACT,n)));
    } else z=cas_psi720(n,t);
    if(p>2) z=divide(z,unary(FACT,n));
    return p%2?neg(z):z;
}

static E term(Rational722 *r,E h,int p) {
    E y=lattice(light(add(r->lo,h)),p,r->alt);
    if(r->alt && num(r->lo)%2) y=neg(y);
    if(op(r->hi)!=INF) {
        E u=light(add(r->hi,O));
        E w=lattice(light(add(u,h)),p,r->alt);
        if(r->alt) w=mul(power(integer(-1),u),w);
        y=sub(y,w);
    }
    return y;
}

/* Divided differences are both shorter and better conditioned than
   a pair of enormous partial fractions. The imaginary part is a real
   answer for an irreducible quadratic with real coefficients. */
static E pair_sum(Rational722 *r,E c) {
    E a=r->poles[0].h,b=r->poles[1].h;
    E u=term(r,b,1);
    if(r->imag) {
        E v=op(u)==NEG?unary(IM_FN,left(u)):neg(unary(IM_FN,u));
        return divide(mul(c,v),mul(r->scale,r->imag));
    }
    E v=term(r,a,1),d=light(sub(b,a));
    E w=op(v)==NEG && op(u)==NEG?sub(left(u),left(v)):sub(v,u);
    E z=c==d?O:isint(light(add(c,d)),0)?integer(-1):divide(c,d);
    if(isint(c,1) && !isint(z,1)) return divide(w,mul(d,r->scale));
    return divide(mul(z,w),r->scale);
}

/* At k=-h, keep m Taylor coefficients of P(k). Divide in place
   by the other regular linear factors. This is triangular, with
   storage proportional to the largest multiplicity. */
static E parts(Rational722 *r,const E *a,int d) {
    if(!d && r->n==2 && r->degree==2) return pair_sum(r,a[0]);
    E sum=Z;
    bool two=r->n==2 && r->imag;
    for(int i=two;i<r->n;i++) {
        int m=r->poles[i].m;
        if(m>12 && r->n>1) return 0;
        E h=r->poles[i].h;
        int mark0=scratch_mark();
        E *t=scratch(m*sizeof *t);
        for(int j=0;j<m;j++) t[j]=Z;
        for(int k=d;k>=0;k--){
            for(int j=m-1;j>0;j--) t[j]=cas_sub_mul(t[j-1],h,t[j]);
            t[0]=cas_sub_mul(a[k],h,t[0]);
        }
        for(int k=0;k<r->n;k++) if(i!=k) {
            E u=light(sub(r->poles[k].h,h));
            if(isint(u,0)) return 0;
            for(int n=r->poles[k].m;n;n--) {
                tick();
                t[0]=divide(t[0],u);
                for(int j=1;j<m;j++) t[j]=divide(sub(t[j],t[j-1]),u);
            }
        }
        for(int j=0;j<m;j++) if(!isint(t[j],0)) {
            extern E cas_exact_cx629(E);
            E c=contains_kind(t[j],IMAG)?cas_exact_cx629(t[j]):t[j];
            sum=cas_add_mul(sum,c,term(r,h,m-j));
        }
        scratch_release(mark0);
    }
    if(two) sum=cas_scale(2,unary(RE_FN,sum));
    else if(r->imag && !contains_kind(sum,VAR)) sum=unary(RE_FN,sum);
    return divide(sum,r->scale);
}

static bool alternating(E f,E x,int *sign) {
    if(op(f)!=POW || !isint(left(f),-1) || polynomial_order(right(f),x)!=1) return false;
    int mem=scratch_mark(),d;
    E *line=cas_dense_poly(right(f),x,&d);
    if(!line || d!=1 || !whole(line[0]) || !whole(line[1]) || !(num(line[1])%2)) return false;
    *sign=num(line[0])%2?-1:1;
    scratch_release(mem);
    return true;
}
extern E cas_rational_tail722(E,E,E,E,bool);

/* Estimate cancellation in the divided differences using relative
   pole separation. For unresolved shifts keep the symbolic result;
   specialization always goes back through this check. */
static bool sensitive(Rational722 *r) {
    if(r->n<2) return false;
    for(int i=0;i<r->n;i++) {
        double u=numeric(r->poles[i].h,0,0);
        if(!isfinite(u)) continue;
        double loss=1;
        for(int j=0;j<r->n;j++) if(i!=j) {
            double v=numeric(r->poles[j].h,0,0);
            if(!isfinite(v)) continue;
            double scale=fmax(1,fmax(fabs(u),fabs(v))+num(r->lo));
            double gap=fabs(u-v)/scale;
            if(!gap) return true;
            if(gap<1) loss*=pow(1/gap,r->poles[i].m+r->poles[j].m-1);
        }
        if(loss>10000) return true;
    }
    return false;
}
static E solve(Rational722 *r,E f) {
    int k=op(f);
    E x=r->x,a=left(f),b=right(f);
    bool inf=op(r->hi)==INF;
    bool split=true;
    if(k==DIV) {
        split=denominator(r,b,1);
    } else if(k==POW && whole(b) && num(b)<0 && num(b)>=-WEIGHT) {
        if(!denominator(r,a,-num(b))) return 0;
        a=O;
    } else if(inf && (k==ADD || k==SUB) && op(a)==DIV && op(b)==DIV) {
        E u=right(a),v=right(b);
        if(!denominator(r,u,1) || !denominator(r,v,1)) return 0;
        a=binary(k,mul(left(a),v),mul(left(b),u));
    } else return 0;
    if(split && !r->n) return 0;
    int sign=1;
    if(alternating(a,x,&sign)) {
        r->alt=true;
        a=O;
    } else if(op(a)==MUL) {
        E u=left(a),v=right(a);
        if(alternating(u,x,&sign)) {r->alt=true;a=v;}
        else if(alternating(v,x,&sign)) {r->alt=true;a=u;}
    }
    if(!split && inf && k==DIV && isint(a,1) &&
       (op(b)==SQRT || (op(b)==POW && !depends(right(b),x) && !whole(right(b)))) &&
       polynomial_order(left(b),x)==1) {
        E p=op(b)==SQRT?rat(1,2):right(b),linear=left(b),d=diff(linear,x);
        if(op(d)!=NUM || num(d)<=0) return 0;
        E shift=divide(subst(linear,x,Z),d);
        E t=add(r->lo,shift);
        if(op(t)!=NUM || num(t)<=0 || op(shift)!=NUM) return 0;
        if(contains_kind(p,VAR)) {
            E nume=r->alt?node(POW,integer(-1),x):O;
            E body=node(DIV,nume,node(POW,add(x,shift),p));
            E y=node(FINITE_SUM,body,node(PAIR,x,node(PAIR,r->lo,r->hi)));
            y=divide(y,power(d,p));
            return piece(node(GT,p,integer(!r->alt)),sign<0?neg(y):y,node(DIVERGES,0,0));
        }
        double s=numeric(p,0,0);
        if(s<=!r->alt) return fail("Divergent series");
        int quota=160;
        double y=cas_shift_zeta722(p,s,scalar(t),scalar(d),r->alt,&quota);
        if(isfinite(y)) return real((r->alt && num(r->lo)%2?-sign:sign)*y);
        return 0;
    }
    if(inf && k==DIV && (!split || sensitive(r)) && !cas_sum_parameters(f,x)) {
        E y=cas_rational_tail722(a,b,x,r->lo,r->alt);
        if(!y && split) return fail("No series rule");
        return sign<0 && y?neg(y):y;
    }
    if(!split) return 0;
    if(sign<0) r->scale=neg(r->scale);
    int d=polynomial_order(a,x);
    if(d<0 || d>12) return 0;
    E *c=cas_dense_poly(a,x,&d);
    if(!c || d>=r->degree) return 0;
    for(int i=0;i<r->n;i++)
        if(!regular(r,light(add(r->lo,r->poles[i].h)))) return 0;
    if(!d && isint(c[0],0)) return Z;
    if(inf && !r->alt && d+1==r->degree) {
        if(op(c[d])==NUM && num(c[d])) return fail("Divergent series");
        return 0;
    }
    E test=0;
    for(int i=1;i<r->n;i++) for(int j=0;j<i;j++) {
        E h=r->poles[j].h,u=r->poles[i].h;
        if(!contains_kind(h,VAR) && !contains_kind(u,VAR)) continue;
        E v=light(sub(h,u));
        if(!contains_kind(v,VAR)) continue;
        if(r->n>2) return 0;
        test=node(EQ,h,u);
    }
    E y=parts(r,c,d);
    if(!test || !y || (!d && r->degree==2 &&
       (isint(light(add(c[0],sub(left(test),right(test)))),0) ||
        isint(light(add(c[0],sub(right(test),left(test)))),0)))) return y;
    /* The two shifts can coalesce. Recompute the Laurent expansion
       for one pole of the combined multiplicity on the equality arm. */
    r->poles[0].m=r->degree;r->n=1;
    E same=parts(r,c,d);
    return same?piece(test,same,y):0;
}

E cas_psi_sum722(E f,E x,E lo,E hi) {
    if(!whole(lo) || num(lo)<0 || (op(hi)!=INF && op(hi)!=VAR) ||
       contains_kind(f,LIST) || contains_kind(f,PIECE) || contains_kind(f,INF) ||
       contains_kind(f,PSI720) || contains_kind(f,IMAG)) return 0;
    CasCheckpoint base=cas_checkpoint();
    Rational722 r={.x=x,.lo=lo,.hi=hi,.scale=O};
    E y=solve(&r,f);
    scratch_release(base.mem);
    return retain_expr(base.pool,y);
}
