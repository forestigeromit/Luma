/* Real infinite series. Keep the convergence test in the result so
   substitution, copying a displayed answer and re-evaluation agree. */
#include "integrate.h"

static E zero(void) { return integer(0); }
static E one(void) { return integer(1); }
static E bad(void) { return node(DIVERGES,0,0); }
static bool whole(E x) { return cas_exact_den(x)==1; }

/* A scalar can switch an otherwise divergent series off. Apply this
   only after ruling out poles of the original term on the lattice. */
E cas_series_zero73(E c,E y)
{
    if(!y || !c || !contains_kind(y,DIVERGES)) return y;
    if(contains_kind(c,VAR) && !cas_strict_sign(c))
        return piece(node(EQ,c,zero()),zero(),y);
    return isint(c,0)?zero():y;
}

/* The permitted endpoints depend on decay of the coefficient of q^k.
   mode 0 excludes both, mode 1 includes -1, mode 2 includes both. */
E cas_series_ratio73(E q,E y,int mode)
{
    if(!y || !contains_kind(q,VAR)) return y;
    bool negative=op(q)==NEG;
    E r=negative?left(q):q;
    if(op(r)==POW && whole(right(r)) && num(right(r))>0) {
        if(mode==1 && !(num(right(r))%2)) mode=negative?2:0;
        r=left(r);
    }
    if(mode==1) {
        if(negative) return piece(node(LE,r,integer(-1)),bad(),piece(node(LE,r,one()),y,bad()));
        return piece(node(LT,r,integer(-1)),bad(),piece(node(LT,r,one()),y,bad()));
    }
    return piece(node(mode?LE:LT,unary(ABS,r),one()),y,bad());
}

/* C q^k/(d*k+h)^p, q=1 or -1. For M=lo+h/d integral, the
   absolute series has threshold p>1, the alternating one p>0.
   The eta formula has a removable singularity at 1. */
static E p_tail(E linear,E x,E lo,E p,E q,E c,bool guarded)
{
    E d=diff(linear,x);
    if(op(d)!=NUM || !num(d)) return 0;
    E first=subst(linear,x,lo),m=divide(first,d);
    if(whole(m) && num(m)<=0) return fail("Divide by zero");
    if(op(m)!=NUM || num(m)<=0 || (num(d)<0 && !whole(p))) return 0;
    double r=numeric(q,0,0),s=numeric(p,0,0);
    if(isint(q,0) || (op(q)==REAL && !r))
        return isint(lo,0)?divide(c,power(first,p)):zero();
    bool alt=isint(q,-1) || (op(q)==REAL && r==-1);
    if(fabs(r)>1 || (r==1 && s<=1) || (r==-1 && s<=0)) {
        E y=cas_series_zero73(c,bad());
        return op(y)==DIVERGES && !guarded?fail("Divergent series"):y;
    }
    if((!alt && !isint(q,1) && !(op(q)==REAL && r==1)) || !whole(m) || num(m)>64) return 0;
    E y;
    if(alt && (isint(p,1) || (op(p)==REAL && s==1))) y=unary(LOG,integer(2));
    else {
        y=unary(ZETA_FN,p);
        if(alt) {
            E scale=op(p)==REAL && fabs(s-1)<.25?
                real(-expm1((1-s)*.69314718055994530942)):
                sub(one(),power(integer(2),sub(one(),p)));
            y=linear==x && isint(lo,1) && whole(p) && num(p)<=6 && !(num(p)%2) && op(y)==DIV?
                mul(divide(scale,right(y)),left(y)):mul(scale,y);
            if(contains_kind(p,VAR))
                y=piece(node(EQ,p,one()),unary(LOG,integer(2)),y);
        }
    }
    for(int j=1;j<num(m);j++)
        y=sub(y,divide(integer(alt && !(j%2)?-1:1),power(integer(j),p)));
    if(alt && (((num(m)-1)^num(lo))&1)) y=neg(y);
    y=divide(mul(c,y),power(d,p));
    if(contains_kind(p,VAR))
        y=piece(node(GT,p,integer(!alt)),y,bad());
    return cas_series_zero73(c,y);
}

/* On the open disk, retain a canonical sum instead of introducing a
   new special function. Its positive integral index and exact bounds
   make it safe to replay after the ratio or the order is specialized. */
E cas_p_tail73(E linear,E x,E lo,E p,E q,E c)
{
    /* A distant alternating harmonic tail is well-conditioned in
       Euler differences, unlike log(2) minus a long prefix. */
    if(linear==x && isint(q,-1) && isint(p,1) && whole(lo) && num(lo)>64) {
        E body=node(DIV,node(POW,q,x),x);
        return mul(c,node(FINITE_SUM,body,node(PAIR,x,node(PAIR,lo,node(INF,0,0)))));
    }
    E y=p_tail(linear,x,lo,p,q,c,false);
    if(y || isint(p,1) || isint(q,1) || isint(q,-1)) return y;
    E d=diff(linear,x);
    if(op(d)!=NUM || num(d)<=0) return 0;
    E m=divide(subst(linear,x,lo),d);
    if(!whole(m) || num(m)<1 || num(m)>64) return 0;
    double ratio=numeric(q,0,0);
    if(!(fabs(ratio)<1) && !contains_kind(q,VAR)) return 0;
    if(whole(p) && num(p)<=0 && num(p)>=-8) {
        extern E sum_moment(E,E,E,E,E);
        E value=sum_moment(power(linear,neg(p)),q,x,lo,node(INF,0,0));
        if(!value) return 0;
        return cas_series_zero73(c,cas_series_ratio73(q,mul(c,value),0));
    }
    E body=node(DIV,node(POW,q,x),node(POW,x,p));
    E bounds=node(PAIR,m,node(INF,0,0));
    y=node(FINITE_SUM,body,node(PAIR,x,bounds));
    E shift=sub(lo,m);
    y=divide(mul(c,mul(power(q,shift),y)),power(d,p));
    if(!contains_kind(q,VAR)) return y;
    if(num(lo)<num(m)) {
        E first=isint(lo,0)?divide(c,power(mul(m,d),p)):zero();
        y=piece(node(EQ,q,zero()),first,y);
    }
    E plus=p_tail(linear,x,lo,p,one(),c,true);
    E minus=p_tail(linear,x,lo,p,integer(-1),c,true);
    if(!plus || !minus) return 0;
    E outside=piece(node(EQ,q,one()),plus,piece(node(EQ,q,integer(-1)),minus,bad()));
    return cas_series_zero73(c,piece(node(LT,unary(ABS,q),one()),y,outside));
}

/* Numeric value of the retained sum: never infer convergence by
   sampling. For nonnegative orders the absolute ratio is <= |q|.
   For negative orders the ratio decreases and bounds the rest once
   below one. If the work limit is reached, do not return a prefix. */
double cas_tail_value73(E source,double q,double p,double start,int *quota)
{
    if(!(fabs(q)<1) || !(start>=1) || start>64 || !isfinite(p)) return NAN;
    if(!q) return 0;
    /* For a rational input obtain 1-|q| by integer subtraction.
       For a REAL preserve the stored value, without guessing decimals. */
    double gap=op(source)==NUM?(den(source)-fabs((double)num(source)))/den(source):1-fabs(q);
    double lambda=fabs(q)>.65?-log1p(-gap):0;
    if(p<0 && lambda>0 && lambda<.4 && p>=-64) {
        extern double cas_power_edge76(double,double,int,double,int *);
        return cas_power_edge76(q,-p,(int)start,lambda,quota);
    }
    double t=pow(q,start)*pow(start,-p),total=0,err=0;
    if(!isfinite(t) || (!t && p<0)) return NAN;
    if(p>=0 && (q<-.65 || q>.94)) {
        /* For a positive tail near 1, first condense into an alternating
           series. For a(j)=q^(m+j-1)/(m+j-1)^p the coefficient of sign
           (-1)^(j-1) is sum_r 2^r a(2^r j). Each subseries consists
           of positive terms with a decreasing ratio. In both cases
           the sequence is completely monotone, so after Euler's
           transformation the omitted tail is bounded by row[0]/2^56. */
        enum { N=56 };
        if(*quota<N) return NAN;
        int mem=scratch_mark();
        double *row=scratch(N*sizeof(double)),step=.5,scale=q<0?t:pow(q,start-1);
        for(int j=0;j<N;j++) {
            tick();
            if(q<0) {
                (*quota)--;
                row[j]=pow(-q,j)*pow(start/(start+j),p);
                continue;
            }
            double sum=0,factor=1;
            for(;;) {
                if(*quota<=0) { scratch_release(mem); return NAN; }
                (*quota)--;
                /* Squaring a rounded q^(j+1) multiplies the error
                   by 2 on every step, which is severe near q=1. */
                double r=exp(-lambda*(j+1)*factor);
                double term=factor*r*pow(factor*(j+1)+start-1,-p);
                sum+=term;
                if(r<.5 && term*2*r<=2e-16*sum*(1-2*r)) break;
                factor*=2;
            }
            row[j]=sum;
        }
        for(int n=N;n>0;n--,step*=.5) {
            total+=step*row[0];
            for(int j=1;j<n;j++) row[j-1]-=row[j];
        }
        scratch_release(mem);
        return scale*total;
    }
    for(int j=0;j<8192 && *quota>0;j++) {
        (*quota)--;
        if(!(j&31)) tick();
        double a=start+j,y=t-err,next=total+y;
        if(!isfinite(next)) return NAN;
        err=(next-total)-y;
        total=next;
        double ratio=q*pow(a/(a+1),p),bound=p>=0?fabs(q):fabs(ratio);
        t*=ratio;
        if(bound<1 && fabs(t)<=2e-14*fabs(total)*(1-bound)) return total;
    }
    return NAN;
}

/* A real sine or cosine sequence vanishes identically iff two
   consecutive values do. For affine phase this is sin(step)=0
   and wave(offset)=0. At unit modulus a logarithmic kernel
   additionally needs q*cos(step) != 1 unless the wave vanishes. */
E cas_wave_bound73(E q,E step,E offset,int k,E y,bool log)
{
    if(!y) return 0;
    E start=unary(k,offset),sin_step=unary(SIN,step);
    if(log && !isint(start,0) && (contains_kind(q,VAR) || contains_kind(step,VAR))) {
        E resonance=mul(q,unary(COS,step));
        y=piece(node(EQ,resonance,one()),piece(node(EQ,start,zero()),zero(),bad()),y);
    }
    y=cas_series_ratio73(q,y,log?2:0);
    if(contains_kind(y,DIVERGES) && (isint(start,0) || contains_kind(start,VAR)) &&
       (isint(sin_step,0) || contains_kind(sin_step,VAR))) {
        E flat=add(cas_pow_int(start,2),cas_pow_int(sin_step,2));
        y=piece(node(EQ,flat,zero()),zero(),y);
    }
    return y;
}

/* For a polynomial weight the only exception to the strict radius
   is the zero polynomial. Verify its coefficients, not sampled terms. */
E cas_poly_zero73(E p,E x)
{
    if(!cas_sum_parameters(p,x)) return one();
    int degree=polynomial_order(p,x);
    if(degree<0 || degree>ROOT_DEG) return one();
    int mem=scratch_mark();
    E *v=cas_dense_poly(p,x,&degree),test=zero();
    if(degree<0) test=one();
    for(int j=0;j<=degree;j++) {
        if(cas_strict_sign(v[j])) { test=one(); break; }
        test=add(test,cas_pow_int(v[j],2));
    }
    scratch_release(mem);
    return test;
}

/* A bilateral sum of F(|k|) has two equal one-sided tails. Keep the
   term at zero separate, since it need not be defined. */
bool cas_even_index73(E f,E x,E norm)
{
    tick();
    if(f==norm) return true;
    if(op(f)<ADD) return f!=x;
    if(op(f)==FINITE_SUM || op(f)==FINITE_PRODUCT) return false;
    return cas_even_index73(left(f),x,norm) && cas_even_index73(right(f),x,norm);
}

/* Abel's theorem applies from inside the disk. At +1 the terms are
   nonnegative, so divergence there also gives the one-sided limit
   +infinity. At -1 an ordinarily divergent tail may still have an
   Abel value: do not transfer a divergence verdict to that limit. */
E cas_tail_limit73(E f,E x,E point,int side)
{
    if(op(f)!=PIECE ||
       op(left(f))!=LT || !isint(right(left(f)),1) ||
       left(left(f))!=unary(ABS,x)) return 0;
    E held=left(right(f));
    if(op(held)!=FINITE_SUM) return 0;
    E args=right(held),index=left(args),bounds=right(args),m=left(bounds),body=left(held);
    E top=left(body),bottom=right(body),p=right(bottom);
    if(op(right(bounds))!=INF || !whole(m) || num(m)<1 || num(m)>64 ||
       op(body)!=DIV || op(top)!=POW || left(top)!=x || right(top)!=index ||
       op(bottom)!=POW || left(bottom)!=index || depends(p,x) || depends(p,index)) return 0;
    /* A power series is continuous at every real interior point.
       Substitute into the bound sum only after checking its radius. */
    double t=numeric(point,0,0);
    if(!isfinite(t) || contains_kind(point,VAR)) return 0;
    if(fabs(t)<1) return subst(held,x,point);
    if(!side || !isint(point,-side)){
        if(contains_kind(right(right(f)),DIVERGES)) return fail("Limit domain");
        return 0;
    }
    if(side>0 && !(numeric(p,0,0)>0)) return fail("Limit unresolved");
    if(side<0 && numeric(p,0,0)<=1) return node(INF,0,0);
    E y=p_tail(index,index,m,p,point,one(),true);
    if(side<0 && op(y)==PIECE && op(right(right(y)))==DIVERGES)
        y=piece(left(y),left(right(y)),node(INF,0,0));
    return y;
}
