/* Finite Fourier sums, DFT and unilateral/bilateral integral transforms.
   The integral transforms share the same piecewise interval walker. */
#include "integrate.h"
#ifdef CAS_GIII
#include "qfield.h"
#include "wave.h"
#include "guard62.h"
#include "advanced/impulse.h"
extern int rational_factor(const E *coef,int degree,E *out);
#endif

static E pi(void) { return cas_pi(); }
static E imag(void) { return node(IMAG,0,0); }
static E sq(E x) { return power(x,integer(2)); }
static E ex(E x) { return unary(EXP,x); }
static E cis(E a) { return ex(mul(imag(),a)); }
static E scale_by(E a,E f)
{
    return op(f)==DIV ? divide(mul(a,left(f)),right(f)) : mul(a,f);
}

/* For longer DFTs read complex numbers directly from arithmetic expressions.
   No compiler complex runtime is needed on SuperH. */
static bool sample(E f,double *r,double *z,int depth)
{
    tick();
#ifndef CAS_GIII
    if(depth>12) return false;
#endif
    if(op(f)==IMAG) { *r=0; *z=1; return true; }
    if(op(f)==NEG) {
        if(!sample(left(f),r,z,depth+1)) return false;
        *r=-*r; *z=-*z;
        return true;
    }
    if(op(f)>=ADD && op(f)<=DIV) {
        double a,b,c,d;
        if(!sample(left(f),&a,&b,depth+1) || !sample(right(f),&c,&d,depth+1))
            return false;
        if(op(f)==ADD) { *r=a+c; *z=b+d; }
        if(op(f)==SUB) { *r=a-c; *z=b-d; }
        if(op(f)==MUL) { *r=a*c-b*d; *z=a*d+b*c; }
        if(op(f)==DIV) {
            double scale=fabs(c)>fabs(d) ? fabs(c) : fabs(d);
            if(!scale) return false;
            a/=scale; b/=scale; c/=scale; d/=scale;
            double h=c*c+d*d;
            *r=(a*c+b*d)/h; *z=(b*c-a*d)/h;
        }
        return true;
    }
    *z=0;
    *r=numeric(f,0,0);
    return !isnan(*r);
}

#ifdef CAS_GIII
/* At the four cardinal angles the twiddles are exact. Avoid making
   cos(pi/2) a small source of spurious output for large samples. */
static void twiddle_at(int j,int n,double *c,double *s) {
    if((4*j)%n==0) {
        static const int8_t axis[]={1,0,-1,0,1};
        int q=4*j/n;
        *c=axis[q]; *s=-axis[q+1];
    } else {
        double a=6.283185307179586*j/n;
        *c=cos(a); *s=sin(a);
    }
}
static void accumulate(double v,double *sum,double *err) {
    double a=*sum,t=a+v;
    *err+=fabs(a)>=fabs(v)?(a-t)+v:(v-t)+a;
    *sum=t;
}
/* A radix-2 transform needs no second vector. Swap to bit-reversed
   order once and compute each twiddle once per stage. */
static void fft(double *re,double *im,int n) {
    for(int i=1,j=0;i<n;i++) {
        int bit=n>>1;
        while(j&bit) { j^=bit; bit>>=1; }
        j^=bit;
        if(i<j) {
            double v=re[i]; re[i]=re[j]; re[j]=v;
            v=im[i]; im[i]=im[j]; im[j]=v;
        }
    }
    for(int len=2;len<=n;len*=2) {
        int half=len/2;
        for(int j=0;j<half;j++) {
            tick();
            double c,s;
            twiddle_at(j,len,&c,&s);
            for(int k=j;k<n;k+=len) {
                int h=k+half;
                double r=re[h]*c+im[h]*s,z=im[h]*c-re[h]*s;
                re[h]=re[k]-r; im[h]=im[k]-z;
                re[k]+=r; im[k]+=z;
            }
        }
    }
}
#endif

/* Small spectra and symbolic samples keep roots of unity. */
static E dft(E seq,bool inverse)
{
    if(op(seq)!=LIST) return fail("DFT needs list");
    int n=length(seq),size=n;
#ifdef CAS_GIII
    int mem=scratch_mark();
    /* If all nonzero indices are multiples of s, the length-n
       transform is s repetitions of the transform of x[s*j].
       Reduce before allocating the FFT arrays. The normalization
       always refers to the original length. */
    int stride=1;
    if(n>4) {
        stride=n;
        E q=seq;
        for(int i=0;i<n && stride>1;i++,q=right(q)) {
            if(!(i&127)) tick();
            E v=left(q);
            if(!isint(v,0) && (op(v)!=REAL || scalar(v)!=0))
                for(int a=i;a;) { int r=stride%a; stride=a; a=r; }
        }
        n/=stride;
    }
    E *a=scratch(2*n*sizeof *a),*bins=a+n;
    double *reals=scratch(2*n*sizeof *reals),*imags=reals+n,norm=0;
#else
    enum { MAX_DFT=32 };
    if(n<1 || n>MAX_DFT) return fail("DFT size 1..32");
    E a[MAX_DFT], bins[MAX_DFT];
    double reals[MAX_DFT], imags[MAX_DFT], norm=0;
#endif
    bool symbolic=false, all_real=true;
    for(int i=0;i<n;i++,seq=right(seq)) {
        a[i]=left(seq);
        if(op(a[i])==LIST) return fail("DFT needs vector");
#ifdef CAS_GIII
        if(!cas_scalar_input(a[i]) || contains_kind(a[i],INF)) return fail("DFT needs vector");
        for(int j=1;j<stride;j++) seq=right(seq);
#endif
        if(!sample(a[i],&reals[i],&imags[i],0)) symbolic=true;
        else {
            norm+=fabs(reals[i])+fabs(imags[i]);
            if(imags[i]!=0) all_real=false;
        }
    }
    if(!isfinite(norm)) return fail("DFT range");
#ifdef CAS_GIII
    int mode=cas_dft_mode();
    if(inverse) mode=2-mode;
    bool exact=symbolic || (all_real && size<=4);
    /* Keep exact bins symbolic. On the numerical path scale both
       components before allocating numbers, after the noise test. */
    E divisor=exact && mode?integer(size):0;
    if(divisor && mode==1) divisor=unary(SQRT,divisor);
    double scale=mode==1?sqrt((double)size):mode==2?size:1;
    bool fast=!exact && !(size&(size-1));
    double *twiddle=NULL;
    if(fast) fft(reals,imags,n);
    else if(!symbolic && n>4) {
        twiddle=scratch_try(2*n*sizeof(double));
        if(twiddle) for(int j=0;j<n;j++)
            twiddle_at(j,n,&twiddle[2*j],&twiddle[2*j+1]);
    }
#else
    if(symbolic && n>12) return fail("Symbolic DFT <=12");
#endif
    for(int k=0;k<n;k++) {
        tick();
        E re=integer(0), im=integer(0);
        if(symbolic || (all_real && size<=4)) {
            for(int j=0;j<n;j++) {
                if(isint(a[j],0)) continue;
                int m=(j*k)%n;
                E phase=mul(rat(2*m,n),pi());
                re=cas_add_mul(re,a[j],unary(COS,phase));
                im=cas_sub_mul(im,a[j],unary(SIN,phase));
            }
        }
        else {
            double r=0, z=0;
#ifdef CAS_GIII
            if(fast) { r=reals[k]; z=imags[k]; }
            else {
                double er=0,ez=0;
                for(int j=0;j<n;j++) {
                    if(!(j&127)) tick();
                    int m=(j*k)%n;
                    double c,s;
                    if(twiddle) { c=twiddle[2*m]; s=twiddle[2*m+1]; }
                    else twiddle_at(m,n,&c,&s);
                    accumulate(reals[j]*c+imags[j]*s,&r,&er);
                    accumulate(imags[j]*c-reals[j]*s,&z,&ez);
                }
                r+=er; z+=ez;
            }
            double tolerance=(4*k)%n?norm*1e-14:0;
            if(fabs(r)>tolerance) {
                if(mode) r/=scale;
                re=(r==1 || r==-1)?integer((int)r):real(r);
            }
            if(fabs(z)>tolerance) {
                if(mode) z/=scale;
                im=(z==1 || z==-1)?integer((int)z):real(z);
            }
#else
            for(int j=0;j<n;j++) {
                double angle=6.283185307179586*((j*k)%n)/n;
                double c=cos(angle), s=sin(angle);
                r+=reals[j]*c+imags[j]*s;
                z+=imags[j]*c-reals[j]*s;
            }
            if(fabs(r)>norm*1e-14) re=(r==1 || r==-1) ? integer((int)r) : real(r);
            if(fabs(z)>norm*1e-14) im=(z==1 || z==-1) ? integer((int)z) : real(z);
#endif
        }
#ifdef CAS_GIII
        if(divisor) { re=divide(re,divisor); im=divide(im,divisor); }
#endif
        /* Reversing the nonzero output bins changes only the exponent
           sign. This covers both exact twiddles and the in-place FFT. */
        bins[inverse && k?n-k:k]=add(re,mul(im,imag()));
    }
    E result=list(bins,n);
#ifdef CAS_GIII
    for(int i=1;i<stride;i++) {
        if(!(i&127)) tick();
        for(int j=n-1;j>=0;j--) result=cons(bins[j],result);
    }
    scratch_release(mem);
#endif
    return result;
}

enum Transform { SERIES, BILATERAL, LAPLACE };
typedef struct {
    E x, w;      /* x and frequency variable (series: original scaled L) */
    E L, freq;   /* half period and angular frequency (series) */
#ifdef CAS_GIII
    E index;     /* bound positive integer in a symbolic Fourier sum */
#endif
    int mode;    /* 0: DC, +n: cosine, -n: sine */
    int kind;
} Kernel;

/* 0 for either endpoint denotes the corresponding infinity. */
static E integral(const Kernel *k,E f,E lo,E hi);
#ifdef CAS_GIII
static bool ray_variable(E f);
static double ray_number(E f);
#endif

/* Conservative degree bound for finite integration by parts. */
static int degree(E f,E x)
{
    if(!depends(f,x)) return 0;
    if(same(f,x)) return 1;
    int kind=op(f);
    if(kind==NEG) return degree(left(f),x);
    if(kind<ADD || kind>POW) return -1;
    int l=degree(left(f),x), r=degree(right(f),x);
    if(l<0 || r<0) return -1;
    if(kind==ADD || kind==SUB) return l>r ? l : r;
    if(kind==DIV && r==0) return l;
#ifdef CAS_GIII
    if(kind==MUL) return l<=INT32_MAX-r?l+r:-1;
    E p=right(f);
    if(kind==POW && op(p)==NUM && den(p)==1 && num(p)>=0 &&
       (!l || num(p)<=INT32_MAX/l)) return l*num(p);
#else
    if(kind==MUL) return l+r<=12 ? l+r : -1;
    E p=right(f);
    if(kind==POW && op(p)==NUM && den(p)==1 && num(p)>=0 &&
       num(p)<=12 && l*num(p)<=12) return l*num(p);
#endif
    return -1;
}

/* Split a step on an interval. The value exactly at the cut is immaterial.
   The split is also used for |x-a| and bounded rectangular pulses. */
static E split(const Kernel *k,E a,E b,E cut,E lo,E hi)
{
    double c=numeric(cut,0,0);
#ifdef CAS_GIII
    if(depends(cut,imag()) || (!isfinite(c) && !ray_variable(cut)))
        return fail("Need real cut");
#endif
    if(lo && (same(lo,cut) || numeric(lo,0,0)>=c)) return integral(k,b,lo,hi);
    if(hi && (same(hi,cut) || numeric(hi,0,0)<=c)) return integral(k,a,lo,hi);
#ifndef CAS_GIII
    if(k->kind==LAPLACE && isint(lo,0) && !hi && !isfinite(c)) {
        E past=integral(k,b,lo,hi);
        E future=add(integral(k,a,lo,cut),integral(k,b,cut,hi));
        return piece(node(LE,cut,lo),past,future);
    }
    if((lo && !isfinite(numeric(lo,0,0))) || (hi && !isfinite(numeric(hi,0,0))) ||
       ((lo || hi) && !isfinite(c))) return fail("Need numeric cuts");
#else
    /* Unknown relative order is a parameter question. Form the
       interior expression once and clip it lazily at the two ends. */
    bool past=lo && (!isfinite(c) || !isfinite(numeric(lo,0,0)));
    bool future=hi && (!isfinite(c) || !isfinite(numeric(hi,0,0)));
    if(k->index && isint(cut,0) && hi==k->L && lo==neg(k->L) &&
       (degree(a,k->x)>=0 || (op(a)==EXP && degree(left(a),k->x)==1)) &&
       (degree(b,k->x)>=0 || (op(b)==EXP && degree(left(b),k->x)==1))) {
        /* Reflection about a central jump removes odd integrands
           before building two nearly identical endpoint formulas. */
        E mirror=subst(a,k->x,neg(k->x));
        E both=k->mode<0?sub(b,mirror):add(b,mirror);
        return integral(k,both,cut,hi);
    }
    if(past || future) {
        E out=add(integral(k,a,lo,cut),integral(k,b,cut,hi));
        if(past) out=piece(node(LE,cut,lo),integral(k,b,lo,hi),out);
        if(future) out=piece(node(GE,cut,hi),integral(k,a,lo,hi),out);
        return out;
    }
#endif

    return add(integral(k,a,lo,cut),integral(k,b,cut,hi));
}

/* A pulse may be clipped on either side by a parent piece or by the
   unilateral/periodic integration range. Retain exact symbolic endpoints. */
static E window(const Kernel *k,E a,E b,E center,E radius,E lo,E hi)
{
    E start=sub(center,radius), end=add(center,radius);
    if(!lo && !hi && isint(b,0)) return integral(k,a,start,end);
    E inner=piece(node(LT,k->x,end),a,b);
    return split(k,b,inner,start,lo,hi);
}

#ifdef CAS_GIII
static E tone(E f,E x,E *omega,E *phase);
static E take_wave(E f,E x,E *out);
static E modulate(const Kernel *,E,E,E,E);
/* Select a monic divisor over Q. A failed bounded factor search never
   certifies irreducibility: consumers must verify their own hypotheses. */
static bool divisor(const QPoly *q,QPoly *d)
{
    d->d=rational_factor(q->c,q->d,d->c);
    return d->d && qp_scale(d,divide(integer(1),d->c[d->d]));
}

/* Exact rational cuts of a polynomial sign test. Even multiplicities
   cancel, and irreducible positive quadratics do not affect the sign. */
static bool cut_less(E a,E b)
{
    if(op(a)==NUM && op(b)==NUM)
        return (int64_t)num(a)*den(b)<(int64_t)num(b)*den(a);
    return numeric(a,0,0)<numeric(b,0,0);
}

static E poly_cut(const Kernel *k,E d,E a,E b,bool isolated,E lo,E hi)
{
    QFrac p;
    if(!qf_read(d,k->x,&p)) return 0;
    /* P/Q and P*Q have the same sign off the finitely many poles. */
    if(p.q.d && !qp_mul(&p.p,&p.p,&p.q)) return 0;
    if(qp_zero(&p.p)) return 0;
    if(isolated) return integral(k,b,lo,hi);
    bool negative=num(p.p.c[p.p.d])<0;
    E cuts[ROOT_DEG];
    int n=0;
    while(p.p.d) {
        tick();
        QPoly g;
        if(!divisor(&p.p,&g) || !qp_div(&p.p,&p.p,&g)) return 0;
        if(g.d==2) {
            E disc=sub(sq(g.c[1]),cas_scale(4,g.c[0]));
            if(op(disc)!=NUM || num(disc)>0) return 0;
            continue;
        }
        E c=neg(g.c[0]);
        if(op(c)!=NUM) return 0;
        int j=n;
        while(j && cut_less(c,cuts[j-1])) { cuts[j]=cuts[j-1]; j--; }
        cuts[j]=c; n++;
    }
    if((lo && !isfinite(numeric(lo,0,0))) || (hi && !isfinite(numeric(hi,0,0)))) return 0;
    E ans=integer(0);
    while(n) {
        E c=cuts[--n];
        if(n && same(c,cuts[n-1])) { n--; continue; }
        if(lo && !cut_less(lo,c)) break;
        if(!hi || cut_less(c,hi)) {
            ans=add(ans,integral(k,negative?a:b,c,hi));
            hi=c;
        }
        negative=!negative;
    }
    return add(ans,integral(k,negative?a:b,lo,hi));
}

static E fixed_branch(const Kernel *k,E f,E lo,E hi)
{
    E test=subst(left(f),k->x,integer(0)),pair=right(f);
    double result=numeric(test,0,0);
    if(isfinite(result)) return integral(k,result?left(pair):right(pair),lo,hi);
    return piece(test,integral(k,left(pair),lo,hi),integral(k,right(pair),lo,hi));
}
#endif

#ifdef CAS_GIII
static E cardinal(const Kernel *,E,E,E);
static E weighted(E,E,E,E,E);
E ray_note(E,E,E,E,int);
static E strip_exp(E,E,E *);
static E wave_moment(E,E,E,E,E,E);
/* Split an interior piece before nonlinear operations. For instance,
   cubing a delayed ramp must leave the delay outside the power.
   Stop at binders, special functions and the branch selector itself.
   Fold mode 2 also splits absolute values below log and sqrt when
   projecting on a finite interval with endpoint moments. */
static E cut_atom(E f,E x,int fold)
{
    tick();
    int k=op(f);
    E u=left(f);
    if(k==PIECE) return fold?0:f;
    if(k==ABS && fold && degree(u,x)>0 && !depends(u,imag())) return f;
    if(k==NEG || k==ABS || k==EXP || k==SIN || k==COS || k==SINH || k==COSH ||
       (fold==2 && (k==LOG || k==SQRT))) return cut_atom(u,x,fold);
    if(k<ADD || k>POW) return 0;
    E t=cut_atom(u,x,fold);
    return t?t:cut_atom(right(f),x,fold);
}

/* One split replaces every occurrence of the same knot in the whole
   integrand, including its exponential rate and polynomial weight.
   Resolve any additional cuts on the resulting clipped intervals. */
static __attribute__((noinline)) E resolve_cut(const Kernel *k,E f,E lo,E hi,bool fold)
{
    E p=cut_atom(f,k->x,fold && k->kind==SERIES?2:fold);
    if(!p || p==f) return 0;
    E a=left(p),b=right(p),test=fold?node(LT,a,integer(0)):a;
    if(fold && k->kind==LAPLACE && degree(a,k->x)==1 &&
       isint(subst(a,k->x,integer(0)),0)) {
        E rate=diff(a,k->x);
        if(ray_variable(rate)) {
            E t=mul(unary(ABS,rate),k->x);
            return integral(k,cas_guarded_subst(f,p,t),lo,hi);
        }
    }
    if(fold && k->kind==LAPLACE && op(a)==MUL) {
        E c=left(a),v=right(a);
        if(depends(c,k->x)) { E t=c;c=v;v=t; }
        if(!depends(c,k->x) && ray_variable(c)) {
            E y=mul(unary(ABS,c),unary(ABS,v));
            return integral(k,cas_guarded_subst(f,p,y),lo,hi);
        }
    }
    E l=cas_guarded_subst(f,p,fold?neg(a):left(b));
    E r=cas_guarded_subst(f,p,fold?a:right(b));
    return integral(k,piece(test,l,r),lo,hi);
}

#endif
static E piece_integral(const Kernel *k,E f,E lo,E hi)
{
    E cond=left(f), a=left(right(f)), b=right(right(f));
    E u=left(cond), v=right(cond);
    int cmp=op(cond);
#ifdef CAS_GIII
    if(!depends(cond,k->x))
        return fixed_branch(k,f,lo,hi);
    bool isolated=cmp==EQ || cmp==NE;
    if(!isolated && (cmp<LT || cmp>GE)) return fail("Need < or > cut");
#else
    if(cmp<LT || cmp>GE) return fail("Need < or > cut");
#endif
    bool less=(cmp==LT || cmp==LE);
    if(!depends(u,k->x)) { E t=u; u=v; v=t; less=!less; }
#ifdef CAS_GIII
    if(isolated) less=cmp==EQ;
#endif
    if(!less) { E t=a; a=b; b=t; }
    if(op(u)==ABS && degree(left(u),k->x)==1 && !depends(v,k->x)) {
        E slope=diff(left(u),k->x);
#ifdef CAS_GIII
        double m=numeric(slope,0,0);
        if(depends(left(u),imag()) || !isfinite(m)) return fail("Unknown cut sign");
        if(m==0) return fixed_branch(k,f,lo,hi);
        if(isolated) return integral(k,b,lo,hi);
#endif
        if(numeric(v,0,0)<=0) return integral(k,b,lo,hi);
#ifdef CAS_GIII
        /* On a complete window an affine function of |m(x-h)| is
           a rectangle plus a tent. Keep the area at zero frequency.
           For Laplace require the window to lie to the right of zero
           or a centered window whose left half is clipped. */
        bool ft=k->kind==BILATERAL;
        if(!hi && (ft?!lo:k->kind==LAPLACE && isint(lo,0)) && isint(b,0)
           && !depends(v,imag())) {
            if(ft) {
                E rate,phase,g=tone(a,k->x,&rate,&phase);
                if(g) {
                    E y=integral(k,piece(node(LT,u,v),g,b),lo,hi);
                    return scale_by(phase,subst(y,k->w,sub(k->w,rate)));
                }
                E h=divide(neg(subst(left(u),k->x,integer(0))),slope);
                E r=divide(v,unary(ABS,slope));
                E y=cardinal(k,a,sub(h,r),add(h,r));
                if(y) return isfinite(numeric(v,0,0))?y:piece(node(GT,v,integer(0)),y,integer(0));
                g=take_wave(a,k->x,&rate);
                if(g && op(rate)!=POW) return modulate(k,rate,piece(node(LT,u,v),g,b),lo,hi);
            }
            E t=var(':'),p=subst(a,u,t);
            bool symbolic=!isfinite(numeric(v,0,0));
            int d=degree(p,t);
            if(!depends(p,k->x) && d<=1 && d>=0 && (d || symbolic)) {
                E h=divide(neg(subst(left(u),k->x,integer(0))),slope);
                E R=divide(v,unary(ABS,slope)),w=k->w,z=mul(R,w);
                E y=0;
                if(!ft && isint(h,0))
                    y=integral(k,subst(p,t,mul(unary(ABS,slope),k->x)),lo,R);
                else if(ft || h==R || numeric(sub(h,R),0,0)>=0) {
                    E top=subst(p,t,integer(0)),edge=subst(p,t,v);
                    E rect=divide(mul(mul(integer(2),edge),unary(ft?SIN:SINH,z)),w);
                    E gap=ft?sub(integer(1),unary(COS,z)):sub(unary(COSH,z),integer(1));
                    E tent=divide(mul(mul(integer(2),sub(top,edge)),gap),mul(R,sq(w)));
                    E phase=neg(mul(h,w));
                    y=piece(node(EQ,w,integer(0)),mul(R,add(top,edge)),
                        mul(ft?cis(phase):ex(phase),add(rect,tent)));
                }
                if(y) return symbolic?piece(node(GT,v,integer(0)),y,integer(0)):y;
            }
            /* A common knot can be split without ordering symbolic
               endpoints. On the positive-width branch the center
               lies between them. Clip a centered unilateral pulse. */
            if(depends(a,u)) {
                E h=divide(neg(subst(left(u),k->x,integer(0))),slope);
                E R=divide(v,unary(ABS,slope)),l=sub(h,R),r=add(h,R);
                if(ft || isint(h,0) || isint(l,0) || numeric(l,0,0)>0) {
                    E t=m<0?neg(left(u)):left(u);
                    E y=integral(k,cas_guarded_subst(a,u,t),h,r);
                    if(ft || !isint(h,0))
                        y=add(integral(k,cas_guarded_subst(a,u,neg(t)),l,h),y);
                    return symbolic?piece(node(GT,v,integer(0)),y,integer(0)):y;
                }
            }
        }
#else
        if(!isfinite(numeric(v,0,0))) return fail("Need pulse width");
#endif
        E center=divide(neg(subst(left(u),k->x,integer(0))),slope);
        E radius=divide(v,unary(ABS,slope));
        E result=window(k,a,b,center,radius,lo,hi);
#ifdef CAS_GIII
        if(!isfinite(ray_number(v)))
            return piece(node(GT,v,integer(0)),result,integral(k,b,lo,hi));
#endif
        return result;
    }
    E d=sub(u,v);
#ifdef CAS_GIII
    /* A nonconstant quadratic is negative between the two roots iff
       its leading coefficient is positive. A double root (or EQ/NE)
       changes at most finitely many values, never an integral. */
    int n=degree(d,k->x);
    if(n>2 || n<0) {
        E y=poly_cut(k,d,a,b,isolated,lo,hi);
        if(y) return y;
    }
    if(n==2) {
        E p=diff(d,k->x), lead=divide(diff(p,k->x),integer(2));
        double m=numeric(lead,0,0);
        if(!isfinite(m)) return fail("Unknown cut sign");
        if(m) {
            if(isolated) return integral(k,b,lo,hi);
            E center=divide(neg(subst(p,k->x,integer(0))),mul(integer(2),lead));
            E r2=divide(neg(subst(d,k->x,center)),lead);
            double radius2=numeric(r2,0,0);
            if(!isfinite(radius2)) return fail("Need pulse width");
            if(m<0) { E t=a; a=b; b=t; }
            if(radius2<=0) return integral(k,b,lo,hi);
            return window(k,a,b,center,unary(SQRT,r2),lo,hi);
        }
        d=add(mul(subst(p,k->x,integer(0)),k->x),subst(d,k->x,integer(0)));
        n=degree(d,k->x);
    }
    if(n==0) return fixed_branch(k,f,lo,hi);
#endif
    if(degree(d,k->x)!=1) return fail("Need linear cut");
    E slope=diff(d,k->x);
    double m=numeric(slope,0,0);
#ifdef CAS_GIII
    if(m==0) return fixed_branch(k,f,lo,hi);
#endif
    if(!isfinite(m) || !m) return fail("Unknown cut sign");
#ifdef CAS_GIII
    if(isolated) return integral(k,b,lo,hi);
#endif
    if(m<0) { E t=a; a=b; b=t; }
    E cut=divide(neg(subst(d,k->x,integer(0))),slope);
    return split(k,a,b,cut,lo,hi);
}

/* Evaluate a harmonic at a series boundary without losing exact parity
   when L is symbolic or the frequency involves pi/L. */
static E wave(const Kernel *k,E at,bool sine)
{
    if(isint(at,0)) return integer(sine ? 0 : 1);
    if(same(at,k->L) || same(at,neg(k->L))) {
#ifdef CAS_GIII
        if(k->index && !sine) return power(integer(-1),k->index);
#endif
        return integer(sine ? 0 : (k->mode%2 ? -1 : 1));
    }
#ifdef CAS_GIII
    if(k->index && (op(at)==NEG || cas_exact_num(at)<0)) {
        E y=unary(sine?SIN:COS,mul(k->freq,neg(at)));
        return sine?neg(y):y;
    }
#endif
    return unary(sine ? SIN : COS,mul(k->freq,at));
}

#ifdef CAS_GIII
/* On one side of a zero of an affine form put x=h+d*t, 0<t<1.
   For u=A*t the needed moments are those of (A*t)^p or ln(A*t)
   against exp(i*z*t). Half powers start at p=-1/2 (Fresnel C/S),
   logarithms at p=0 (Si/Ci). Integrate by parts to raise p; the
   logarithmic recurrence also uses the unweighted integer moments.
   Return the real projected integral, including the Jacobian. */
static E edge_arg738(E f,int *twice)
{
    int k=op(f);
    if(k==LOG) *twice=0;
    else if(k==SQRT) *twice=1;
    else if(k==POW && cas_exact_den(right(f))==2) *twice=num(right(f));
    else return 0;
    return left(f);
}

static __attribute__((noinline)) E edge_series738(const Kernel *k,E f,E lo,E hi)
{
    E x=k->x,zero=integer(0),one=integer(1),p=one,u;
    int q;
    if(op(f)==MUL || op(f)==DIV) {
        p=left(f);
        u=edge_arg738(right(f),&q);
        if(op(f)==DIV) {
            if(!u || !q || q==INT32_MIN) return 0;
            q=-q;
        } else if(!u) {
            p=right(f);
            u=edge_arg738(left(f),&q);
        }
    } else u=edge_arg738(f,&q);
    if(!u || q < -1 || q>11 || contains_kind(u,IMAG)) return 0;
    int m=degree(p,x),start=(q+1)/2;
    if(m<0 || m>6-start) return 0;
    if(!q && op(u)==POW && cas_exact_den(right(u))==1 &&
       num(right(u))%2==0 && degree(left(u),x)==1)
        return mul(right(u),integral(k,mul(p,unary(LOG,unary(ABS,left(u)))),lo,hi));
    if(!q && degree(u,x)==2 && isint(subst(u,x,lo),0) && isint(subst(u,x,hi),0)) {
        /* A quadratic with zeros at both ends is a positive multiple
           of (x-lo)*(hi-x) precisely when its curvature is negative. */
        E a=divide(neg(diff(diff(u,x),x)),integer(2));
        if(!(numeric(a,0,0)>0) && (!k->w || (a!=k->w && a!=sq(k->w)))) return 0;
        E l=mul(p,unary(LOG,sub(x,lo))),r=mul(p,unary(LOG,sub(hi,x)));
        E w=mul(unary(LOG,a),integral(k,p,lo,hi));
        return add(w,add(integral(k,l,lo,hi),integral(k,r,lo,hi)));
    }
    if(degree(u,x)!=1) return 0;
    E h=lo,other=hi;
    if(!isint(subst(u,x,h),0)) {
        h=hi; other=lo;
        if(!isint(subst(u,x,h),0)) return 0;
    }
    E A=subst(u,x,other);
    if(A!=k->w && !(numeric(A,0,0)>0) &&
       !((op(A)==MUL || op(A)==DIV) && k->w &&
         ((left(A)==k->w && numeric(right(A),0,0)>0) ||
          (right(A)==k->w && numeric(left(A),0,0)>0)))) return 0;
    E width=sub(hi,lo),ratio=divide(width,k->L);
    /* Very short cells need local expansions rather than a recurrence
       subtracting nearly equal endpoint values. */
    if(!(numeric(ratio,0,0)>=.5)) return 0;
    E d=sub(other,h),amplitude=q?power(A,rat(q,2)):one;
    E logA=q?zero:unary(LOG,A),C=0,S=0,U=0,V=0,s=0,c=0,z=0;
    if(k->mode) {
        E j=k->index?k->index:integer(k->mode<0?-k->mode:k->mode);
        E r=mul(ratio,j);
        z=mul(r,pi());
        if(isint(ratio,1) || isint(ratio,2)) {
            s=zero;c=isint(ratio,1)?power(integer(-1),j):one;
        } else {
            s=unary(SIN,z); c=unary(COS,z);
        }
        if(q) {
            E two=integer(2),a=unary(SQRT,mul(two,r)),g=unary(SQRT,divide(two,r));
            C=mul(g,unary(FRESNEL_C,a));
            S=mul(g,unary(FRESNEL_S,a));
        } else {
            E gap=sub(one,c);
            U=divide(s,z); V=divide(gap,z);
            C=divide(sub(mul(logA,s),unary(SINT,z)),z);
            E tail=sub(sub(unary(CINT,z),node(EULERG,0,0)),unary(LOG,z));
            S=divide(add(mul(logA,gap),tail),z);
        }
    }
    E sum=zero;
    for(int j=0;;j++) {
        tick();
        E v=q?rat(2*j+1,2):integer(j+1);
        if(j>=start) {
            E a=mul(amplitude,subst(p,x,h));
            if(!isint(a,0)) {
                E t;
                if(!k->mode) t=divide(q?one:sub(logA,divide(one,v)),v);
                else {
                    bool sine=k->mode<0;
                    E l=mul(wave(k,h,sine),C),r=mul(wave(k,h,!sine),S);
                    t=(h==lo)==sine?add(l,r):sub(l,r);
                }
                sum=cas_add_mul(sum,a,t);
            }
            if(j==m+start) break;
            p=diff(p,x);
            amplitude=divide(mul(amplitude,d),integer(j-start+1));
        }
        if(!k->mode) continue;
        E left=mul(v,S),right=mul(v,C);
        if(q) {
            C=divide(sub(s,left),z);
            S=divide(sub(right,c),z);
        } else {
            C=divide(sub(sub(mul(logA,s),left),V),z);
            S=divide(sub(add(right,U),mul(logA,c)),z);
            E prev=U;
            U=divide(sub(s,mul(v,V)),z);
            V=divide(sub(mul(v,prev),c),z);
        }
    }
    return mul(width,sum);
}


/* Half the integral of cos(t*u) on [-1,1], with the resonant
   value retained for frequency parameters supplied later. */
static E sinc_period(E t)
{
    if(isint(t,0) || (op(t)==REAL && !scalar(t))) return integer(1);
    E a=unary(SIN,t);
    if(isint(a,0)) return a;
    E v=divide(a,t);
    return ray_variable(t)?piece(node(EQ,t,integer(0)),integer(1),v):v;
}
#endif
static E series_integral(const Kernel *k,E f,E lo,E hi)
{
#ifdef CAS_GIII
    if(k->kind==SERIES && ((k->w && isint(lo,-1) && isint(hi,1)) ||
       (k->index && hi==k->L && lo==neg(k->L))) &&
       (op(f)==SIN || op(f)==COS) && degree(left(f),k->x)==1) {
        E phase=subst(left(f),k->x,integer(0));
        E c=unary(k->mode<0?(op(f)==SIN?COS:SIN):op(f),phase);
        if(isint(c,0)) return c;
        E a=diff(left(f),k->x);
        if(k->mode<0 && op(f)==COS) c=neg(c);
        if(k->index) {
            /* Integer carrier: project to its one resonant bin.
               For other slopes retain the removable sinc limits. */
            E m=k->L==pi()?a:divide(mul(a,k->L),pi());
            if(cas_exact_den(m)==1 && num(m)) {
                if(!k->mode) return integer(0);
                if(k->mode<0 && num(m)<0) c=neg(c);
                return mul(k->L,piece(node(EQ,k->index,unary(ABS,m)),c,integer(0)));
            }
            a=mul(a,k->L);
            c=mul(c,k->L);
        }
        if(!k->mode) return mul(mul(integer(2),c),sinc_period(a));
        E w=k->index?mul(pi(),k->index):k->freq;
        E l=sinc_period(sub(a,w)),r=sinc_period(add(a,w));
        return mul(c,k->mode<0?sub(l,r):add(l,r));
    }
    if(k->index && (op(f)==SINH || op(f)==COSH) && degree(left(f),k->x)==1) {
        E a=integral(k,ex(left(f)),lo,hi),b=integral(k,ex(neg(left(f))),lo,hi);
        return divide(binary(op(f)==SINH?SUB:ADD,a,b),integer(2));
    }
    E exact=cardinal(k,f,lo,hi);
    if(exact) return exact;
    E folded=resolve_cut(k,f,lo,hi,true);
    if(folded) return folded;
    if(op(f)==LOG || op(f)==SQRT || op(f)==MUL || op(f)==DIV || op(f)==POW) {
        int base=mark();
        E edge=edge_series738(k,f,lo,hi);
        if(edge) return retain_expr(base,edge);
        rewind_pool(base);
    }
    /* Polynomial times an exponential, including each side of a
       shifted absolute decay. Reuse the real Laplace moments so a
       clipped Fourier series does not fall back to quadrature. */
    if(op(f)==MUL) {
        if(k->index) {
            E a=left(f),b=right(f);
            if(op(a)==SIN || op(a)==COS) {E t=a;a=b;b=t;}
            if((op(b)==SIN || op(b)==COS) && degree(left(b),k->x)==1 &&
               degree(a,k->x)>0 && degree(a,k->x)<=4) {
                E z=integer(0);
                if(!k->mode) return wave_moment(a,b,k->x,z,lo,hi);
                /* Keep the zero-frequency limit at matching modes. */
                E phase=mul(k->freq,k->x);
                int t=(op(b)==SIN)!=(k->mode<0)?SIN:COS;
                E u=wave_moment(a,unary(t,sub(left(b),phase)),k->x,z,lo,hi);
                E v=wave_moment(a,unary(t,add(left(b),phase)),k->x,z,lo,hi);
                if(u && v) return divide(k->mode>0?add(u,v):op(b)==SIN?sub(u,v):sub(v,u),integer(2));
            }
        }
        E q,p=strip_exp(f,k->x,&q);
        if(p && degree(p,k->x)>=1 && !depends(q,imag())) {
            E z=neg(diff(q,k->x)),a=ex(subst(q,k->x,integer(0))),v;
            if(k->mode) {
                E basis=unary(k->mode<0?SIN:COS,mul(k->freq,k->x));
                v=wave_moment(p,basis,k->x,z,lo,hi);
            } else {
                if(isint(z,0)) return mul(a,definite(p,k->x,lo,hi));
                v=weighted(p,k->x,z,lo,hi);
                if(!isfinite(numeric(z,0,0)))
                    v=piece(node(EQ,z,integer(0)),definite(p,k->x,lo,hi),v);
            }
            if(v) return scale_by(a,v);
        }
    }
    /* The DC mode of a wave with symbolic slope must also specialize
       at zero. Keep the removable singularity behind a lazy branch. */
    if(!k->mode && (op(f)==SIN || op(f)==COS || op(f)==EXP) &&
       degree(left(f),k->x)==1) {
        E a=diff(left(f),k->x);
        if(!isfinite(numeric(a,0,0)) || isint(a,0)) {
            E dc=mul(sub(hi,lo),subst(f,k->x,integer(0)));
            if(isint(a,0)) return dc;
            E h=op(f)==EXP?f:unary(op(f)==SIN?COS:SIN,left(f));
            E delta=sub(subst(h,k->x,hi),subst(h,k->x,lo));
            return piece(node(EQ,a,integer(0)),dc,divide(op(f)==SIN?neg(delta):delta,a));
        }
    }
#endif
    if(!k->mode) return definite(f,k->x,lo,hi);
    bool sine=k->mode<0;
    int d=degree(f,k->x);
    if(d>=0) {
        E factor=integer(1), sum=integer(0);
        for(int j=0;j<=d;j++) {
#ifdef CAS_GIII
            if(k->index) {
                E a=mul(subst(f,k->x,lo),wave(k,lo,!sine));
                E b=mul(subst(f,k->x,hi),wave(k,hi,!sine));
                E delta=((j+(k->mode<0?3:0))&2)?sub(a,b):sub(b,a);
                sum=add(sum,divide(delta,cas_pow_int(k->freq,j+1)));
                if(j<d) f=diff(f,k->x);
                sine=!sine;
                continue;
            }
#endif
            factor=divide(factor,k->freq);
            /* cos -> sin/freq, sin -> -cos/freq */
            if(sine) factor=neg(factor);
            E a=mul(subst(f,k->x,lo),wave(k,lo,!sine));
            E b=mul(subst(f,k->x,hi),wave(k,hi,!sine));
            sum=cas_add_mul(sum,factor,sub(b,a));
            if(j<d) f=diff(f,k->x);
            factor=neg(factor);
            sine=!sine;
        }
        return sum;
    }
    if(op(f)==EXP && degree(left(f),k->x)==1) {
        E m=diff(left(f),k->x), v=sine ? neg(k->freq) : k->freq;
        E a=add(mul(m,wave(k,lo,sine)),mul(v,wave(k,lo,!sine)));
        E b=add(mul(m,wave(k,hi,sine)),mul(v,wave(k,hi,!sine)));
        E delta=sub(mul(b,subst(f,k->x,hi)),mul(a,subst(f,k->x,lo)));
        return divide(delta,add(sq(m),sq(k->freq)));
    }
    if((op(f)==SIN || op(f)==COS) && degree(left(f),k->x)==1 &&
       same(lo,neg(k->L)) && same(hi,k->L)) {
        /* Orthogonality of modes on a complete period. */
        E freq=diff(left(f),k->x);
        E m=same(k->L,pi()) ? freq : divide(mul(freq,k->L),pi());
        if(op(m)==NUM && den(m)==1) {
            if(!isint(m,k->mode) && !isint(m,-k->mode)) return integer(0);
            E phase=subst(left(f),k->x,integer(0));
            E c=unary(sine ? (op(f)==SIN ? COS : SIN) : op(f),phase);
            if(sine && ((num(m)<0)!=(op(f)==COS))) c=neg(c);
            return mul(c,k->L);
        }
    }
    E basis=unary(sine ? SIN : COS,mul(k->freq,k->x));
    return definite(mul(f,basis),k->x,lo,hi);
}

/* Keep the sign outside the fraction and cancel common powers of L. */
static E coefficient(E area,E L)
{
    if(op(area)==NEG) return neg(coefficient(left(area),L));
    if(op(area)==REAL && scalar(area)<0) return neg(coefficient(neg(area),L));
    if(op(area)==MUL && cas_exact_num(left(area))<0)
        return neg(coefficient(neg(area),L));
    if(op(area)==MUL && op(left(area))==NUM)
        return scale_by(left(area),coefficient(right(area),L));
    if(op(area)==DIV && op(left(area))==DIV)
        return coefficient(left(left(area)),mul(L,mul(right(left(area)),right(area))));
    if(op(area)==DIV && op(right(area))==NUM)
        return divide(coefficient(left(area),L),right(area));
    if(op(L)==MUL && op(left(L))==NUM)
        return coefficient(divide(area,left(L)),right(L));
    if(op(area)==NUM && op(L)!=NUM) {
        if(num(area)<0) return neg(coefficient(neg(area),L));
        return divide(integer(num(area)),mul(integer(den(area)),L));
    }
    return divide(area,L);
}

#ifdef CAS_GIII
/* A symbolic width is assumed positive unless its form already
   rules this out. Never classify an arbitrary unknown sign as zero. */
static bool nonpositive_period(E f)
{
    if(op(f)!=NEG) return false;
    E a=left(f),b=right(a);
    int k=op(a);
    return k==ABS || k==EXP || k==SQRT || k==COSH ||
        (k==POW && op(b)==NUM && !(num(b)%2));
}

/* Work on -1<u<1 for symbolic L>0. Extract an integral power of L
   while replacing x by L*u. Keeping this grade separate cancels L
   inside harmonic phases, absolute values and moving cut tests before
   any decision about the sign of a slope or the location of a cut. */
static E restore_period(E a,E L,int d)
{
    if(!d) return a;
    E v=power(L,integer(d>0?d:-d));
    return d>0?mul(v,a):divide(a,v);
}
static E unit_period(E f,E x,E L,int *grade)
{
    tick();
    *grade=0;
    if(f==x || f==L) { *grade=1; return f==x?x:integer(1); }
    int k=op(f);
    E a=left(f),b=right(f);
    if(k<ADD || (!depends(f,x) && !depends(f,L))) return f;
    if(k==PIECE) {
        int j,m,n;
        E test=unit_period(a,x,L,&j);
        E u=unit_period(left(b),x,L,&m),v=unit_period(right(b),x,L,&n);
        *grade=m==n?m:0;
        return piece(test,restore_period(u,L,m-*grade),restore_period(v,L,n-*grade));
    }
    if(k>FACT && k!=STEP && k!=DIRAC)
        return depends(f,x)?fail("Need numeric period"):f;
    int m,n=0;
    E u=unit_period(a,x,L,&m),v=b?unit_period(b,x,L,&n):0;
    if(k==NEG || k==ABS || k==STEP || k==DIRAC) {
        if(k==STEP) return node(k,u,0);
        if(k==DIRAC) {
            E p=power(L,mul(integer(-m),add(b,integer(1))));
            return mul(p,node(k,u,b));
        }
        *grade=m; return unary(k,u);
    }
    if(k==ADD || k==SUB || (k>=EQ && k<=NE)) {
        /* Choose the scale of the variable side for an affine cut. */
        int d=m==n?m:depends(a,x)?m:depends(b,x)?n:0;
        if(k==ADD || k==SUB) *grade=d;
        return binary(k,restore_period(u,L,m-d),restore_period(v,L,n-d));
    }
    /* Bound the extracted exponent. Larger powers stay in the
       expression instead of overflowing a C accumulator. */
    if((k==MUL || k==DIV) && m>=-1024 && m<=1024 && n>=-1024 && n<=1024) {
        *grade=k==MUL?m+n:m-n;
        return binary(k,u,v);
    }
    if(k==POW && !n && op(v)==NUM && den(v)==1 && num(v)>=-32 && num(v)<=32 &&
       m>=-1024 && m<=1024) {
        *grade=m*num(v);
        return power(u,v);
    }
    /* L>0. Keep the grade outside log of a power so that the
       normalized base retains its roots and multiplicity. */
    if(k==LOG && m && op(u)==POW) return add(unary(LOG,u),cas_scale(m,unary(LOG,L)));
    u=restore_period(u,L,m);
    return b?binary(k,u,restore_period(v,L,n)):unary(k,u);
}
/* A finite Fourier polynomial has no coefficients beyond the
   sum of the bandwidths of its factors. Unknown frequencies and
   variable denominators must still take the usual integral path. */
static int bandwidth(E f,E x,E L)
{
    tick();
    if(!depends(f,x)) return 0;
    int k=op(f);
    E a=left(f),b=right(f);
    if((k==SIN || k==COS) && degree(a,x)==1) {
        E r=diff(a,x);
        if(!same(L,pi())) r=divide(mul(r,L),pi());
        if(op(r)!=NUM || den(r)!=1 || num(r)==INT32_MIN) return -1;
        return num(r)<0?-num(r):num(r);
    }
    if(k==NEG || (k==DIV && !depends(b,x))) return bandwidth(a,x,L);
    if(k==POW && op(b)==NUM && den(b)==1 && num(b)>0) {
        int d=bandwidth(a,x,L);
        return d>=0 && d<=INT32_MAX/num(b)?d*num(b):-1;
    }
    if(k!=ADD && k!=SUB && k!=MUL) return -1;
    int l=bandwidth(a,x,L),r=bandwidth(b,x,L);
    if(l<0 || r<0) return -1;
    if(k==MUL) return l<=INT32_MAX-r?l+r:-1;
    return l>r?l:r;
}
/* Reserve the bound as well as the waveform and half-period. */
static E series_index737(E f,E x,E L,E n) {
    for(int i=0;i<26;i++) {
        char c='a'+((10+i)%26);
        if(c=='i' || c=='e') continue;
        E j=var(c);
        if(j!=x && !depends(f,j) && !depends(L,j) && !depends(n,j)) return j;
    }
    return 0;
}
/* Integrate a polynomial harmonic by parts down to its two endpoints.
   A degree-d monomial contributes d!/(d-j+1)! over (k*pi)^j, with j
   of the same parity as d. The finite binder keeps long partial sums
   compact in both Ans and history and remains differentiable. */
static __attribute__((noinline)) E polynomial_series72(E f,E x,E L,E count) {
    int degree=polynomial_order(f,x);
    if(degree<=0 || degree>18 || contains_kind(f,IMAG) || contains_kind(f,INF)) return 0;
    E index=series_index737(f,x,L,count);
    if(!index) return 0;
    E *a=cas_dense_poly(f,x,&degree);
    E dc=a[0],even=integer(0),odd=integer(0);
    bool standard=L==pi();
    E freq=standard?index:mul(index,pi());
    for(int d=1;d<=degree;d++) {
        if(isint(a[d],0)) continue;
        tick();
        E weight=mul(a[d],cas_pow_int(L,d));
        if(!(d&1)) dc=add(dc,divide(weight,integer(d+1)));
        int64_t c=2;
        E amps=integer(0);
        for(int j=1;j<=d;j++) {
            if((d-j)%2==0) {
                E v=standard?mul(a[d],cas_pow_int(L,d-j)):weight;
                E term=divide(mul(integer64(c),v),cas_pow_int(freq,j));
                amps=((j-1)&2)?sub(amps,term):add(amps,term);
            }
            c*=d-j+1;
        }
        if(d&1) odd=add(odd,amps); else even=add(even,amps);
    }
    E phase=mul(freq,x);
    if(!standard) phase=divide(phase,L);
    E body=integer(0);
    if(!isint(even,0)) body=mul(mul(even,power(integer(-1),index)),unary(COS,phase));
    if(!isint(odd,0)) body=add(body,mul(mul(odd,power(integer(-1),add(index,integer(1)))),unary(SIN,phase)));
    return add(dc,cas_finite_sum(body,index,integer(1),count));
}
/* The integer harmonics of sin(u)^m and cos(u)^m have a finite
   expansion. Adjacent coefficients are binomial coefficients over
   powers of two. Keep the exact reduced ratio, including wide atoms. */
static E dyadic72(int64_t c,int shift) {
    while(shift && !(c%2)) { c/=2;shift--; }
    int64_t d=INT64_C(1)<<shift;
    if(!shift) return integer64(c);
    if(c<=INT32_MAX && d<=INT32_MAX) return rat(c,d);
    return node(DIV,integer64(c),integer64(d));
}
static __attribute__((noinline)) E harmonic_power72(E f,E x,E L,int count,E upper,E index) {
    if(op(f)!=POW || cas_exact_den(right(f))!=1) return 0;
    int m=num(right(f));
    if(m<2 || m>62) return 0;
    E v=left(f);
    int k=op(v);
    if(k!=SIN && k!=COS) return 0;
    int freq=bandwidth(v,x,L);
    E u=left(v);
    if(freq<=0 || !isint(subst(u,x,integer(0)),0)) return 0;
    int64_t c=1;
    for(int j=1;j<=m/2;j++) {
        int t=m+1-j;
        c=c/j*t+c%j*t/j;
    }
    E y=integer(0),dc=y;
    for(int j=m/2;j>=0;j--) {
        tick();
        int h=m-2*j;
        if(h>count/freq) {
            if(index) return 0;
            break;
        }
        E a=dyadic72(c,m-(h!=0));
        if(h) {
            int fn=k==SIN && (m&1)?SIN:COS;
            E angle=op(u)==DIV?divide(cas_scale(h,left(u)),right(u)):cas_scale(h,u);
            E wave=unary(fn,angle);
            a=mul(a,wave);
            if(index) a=piece(node(EQ,index,integer(h*freq)),a,integer(0));
        } else if(index) {dc=a;a=integer(0);}
        y=k==SIN && (h&2)?sub(y,a):add(y,a);
        int t=m-j+1;
        c=c/t*j+c%t*j/t;
    }
    return index?add(dc,cas_finite_sum(y,index,integer(1),upper)):y;
}

bool cas_harmonic_count737(E n,E x) {
    if(op(n)==NUM) return den(n)==1 && num(n)>=0;
    return contains_kind(n,VAR) && !depends(n,x) && cas_index_bound(n);
}

/* One real carrier after collecting a + b cos u + c sin u.
   Factor the two roots on the unit circle when the carrier changes
   sign inside an absolute value. For a positive carrier use the
   smaller root, including its limit at a repeated endpoint zero. */
extern bool cas_collect_wave73(E,E,E *);
static __attribute__((noinline)) E log_wave738(E g,E x,E L,E n,E j)
{
    bool folded=op(g)==ABS;
    if(folded) g=left(g);
    E v[4];
    if(!cas_collect_wave73(g,x,v) || !v[3] || contains_kind(g,IMAG)) return 0;
    E a=v[0],b=v[1],c=v[2],u=v[3];
    if(op(a)!=NUM || op(b)!=NUM || op(c)!=NUM) return 0;
    if(folded && num(a)<0) { a=neg(a); b=neg(b); c=neg(c); }
    if(num(a)<0 || (!num(b) && !num(c))) return 0;
    E two=integer(2),one=integer(1),r2=add(sq(b),sq(c)),R=b;
    bool pure=isint(a,0);
    if(num(c)) {
        if(!num(b)) {
            R=c;
            if(!pure) u=sub(u,divide(pi(),two));
        } else {
            R=unary(SQRT,r2);
            if(num(b)<0) R=neg(R);
            u=sub(u,unary(ATAN,divide(c,b)));
        }
    }
    if(pure) u=mul(two,u);
    int m=bandwidth(node(COS,u,0),x,L);
    if(m<=0 || !isfinite(numeric(subst(u,x,integer(0)),0,0))) return 0;
    E weight,scale;
    if(pure) {
        /* One positive half-wave of cosine needs no absolute sign. */
        if(!folded) {
            if(m!=1) return fail("Outside real domain");
            if(num(c) || num(b)<0 || !isint(subst(u,x,integer(0)),0)) return 0;
        }
        scale=unary(ABS,R);
        weight=num(b)?power(integer(-1),j):one;
    } else {
        E disc=sub(sq(a),r2);
        if(op(disc)!=NUM) return 0;
        if(num(disc)<0) {
            if(!folded) return fail("Outside real domain");
            scale=unary(ABS,R);
            weight=unary(COS,mul(j,unary(ACOS,divide(neg(a),R))));
        } else {
            scale=add(a,unary(SQRT,disc));
            weight=power(divide(neg(R),scale),j);
        }
    }
    E term=divide(mul(weight,unary(COS,mul(j,u))),j);
    E tail;
    if(op(n)==NUM && num(n)/m<=12) {
        tail=integer(0);
        for(int h=1;h<=num(n)/m;h++) tail=add(tail,subst(term,j,integer(h)));
    } else {
        if(m>1) term=piece(node(LE,mul(integer(m),j),n),term,integer(0));
        tail=cas_finite_sum(term,j,one,n);
    }
    return sub(unary(LOG,divide(scale,two)),pure?tail:mul(two,tail));
}


/* One exact pair of coefficients, summed over all requested modes.
   Work on the same interval and cuts as the numeric-count evaluator. */
static __attribute__((noinline)) E symbolic_series737(E f,E x,E L,E n,bool unit) {
    if(!depends(f,x) && !contains_kind(f,DIRAC) && !contains_kind(f,INF)) return f;
    if(!cas_has_signal(f)) {
        CasCheckpoint saved=cas_checkpoint();
        E y=polynomial_series72(f,x,L,n);
        scratch_release(saved.mem);
        if(y) return retain_expr(saved.pool,y);
        rewind_pool(saved.pool);
    }
    E j=series_index737(f,x,L,n);
    if(!j) return fail("No free sum index");
    if(op(f)==POW && (op(left(f))==SIN || op(left(f))==COS)) {
        E y=harmonic_power72(f,x,L,INT32_MAX,n,j);
        if(y) return y;
    }
    if(op(f)==ABS && (op(left(f))==SIN || op(left(f))==COS) && !contains_kind(f,IMAG)) {
        int freq=bandwidth(left(f),x,L);
        if(freq>0 && freq<=INT32_MAX/2) {
            /* The rectified carrier has only even multiples. */
            E t=mul(integer(2),j),wave=unary(COS,mul(t,left(left(f))));
            if(op(left(f))==COS) wave=mul(power(integer(-1),j),wave);
            E v=divide(mul(integer(4),wave),sub(sq(t),integer(1)));
            E hit=piece(node(LE,mul(integer(freq*2),j),n),v,integer(0));
            return divide(sub(integer(2),cas_finite_sum(hit,j,integer(1),n)),pi());
        }
    }
    E scale=integer(1),period=0;
    if(unit) {
        int d;
        f=unit_period(f,x,L,&d);
        scale=restore_period(scale,L,d);
        period=L; L=integer(1);
    }
    E z=integer(0);
    /* With no impulses a step's value at the cut has zero measure.
       Split it before introducing the unknown harmonic frequency. */
    while(cas_has_signal(f) && !contains_kind(f,DIRAC)) {
        E t=f;
        while(op(t)!=STEP && cas_has_signal(t)) {
            tick();
            t=cas_has_signal(left(t))?left(t):right(t);
        }
        if(op(t)!=STEP) return fail("Need step");
        E u=left(t),gate=piece(node(LT,u,z),z,integer(1));
        /* Preserve H(0)=1/2 when the zero set may have positive length. */
        if(degree(u,x)<=0) gate=piece(node(EQ,u,z),rat(1,2),gate);
        E next=subst(f,t,gate);
        if(next==f) return fail("Need step");
        f=next;
    }
    Kernel k={.kind=SERIES,.x=x,.L=L,.w=period,.index=j};
    E lo=neg(L);
    E dc=divide(coefficient(integral(&k,f,lo,L),L),integer(2));
    E freq=L==pi()?j:divide(mul(j,pi()),L);
    k.freq=freq;
    E angle=mul(freq,x),body=z;
    if(period) angle=divide(angle,period);
    for(int t=0;t<2;t++) {
        k.mode=t?-1:1;
        int start=mark();
        E c=coefficient(integral(&k,f,lo,L),L);
        if(isint(c,0)) { rewind_pool(start); continue; }
        body=retain_expr(start,add(body,mul(c,unary(t?SIN:COS,angle))));
    }
    E y=isint(body,0)?dc:add(dc,cas_finite_sum(body,j,integer(1),n));
    return scale_by(scale,y);
}
#endif
static E series(E f,E x,E L,E n)
{
    E period=0;
#ifdef CAS_GIII
    E scale=0;
    double size=numeric(L,0,0);
    if(op(f)==LIST || op(x)!=VAR || depends(L,x) || depends(L,imag()) ||
       contains_kind(L,INF) || isinf(size) || size<=0 || nonpositive_period(L) ||
       (isnan(size) && !ray_variable(L))) return fail("Need variable,L>0");
    if(op(f)==INF || (op(f)==NEG && op(left(f))==INF)) return fail("Need finite operand");
    if(!cas_harmonic_count737(n,x)) return fail("Need harmonic count");
    if(op(f)==LOG && (contains_kind(f,SIN) || contains_kind(f,COS))) {
        int base=mark();
        E j=series_index737(f,x,L,n),wave=j?log_wave738(left(f),x,L,n,j):0;
        if(wave) return retain_expr(base,wave);
        rewind_pool(base);
    }
    if(op(n)!=NUM) return symbolic_series737(f,x,L,n,isnan(size));
    /* Every non-DC coefficient vanishes for a constant. Check the
       period and count first, even when N is the largest integer. */
    if(!cas_has_signal(f) && !contains_kind(f,INF)) {
        if(!depends(f,x)) return f;
        if(num(n)>24) {
            int start=mark(),d=bandwidth(f,x,L);
            rewind_pool(start);
            if(d>=0 && (op(f)==SIN || op(f)==COS)) return d<=num(n)?f:integer(0);
            if(d>=0 && d<num(n)) n=integer(d);
        }
    }
    if(num(n)>64 && !cas_has_signal(f)) {
        CasCheckpoint frame=cas_checkpoint();
        E finite=polynomial_series72(f,x,L,n);
        scratch_release(frame.mem);
        if(finite) return retain_expr(frame.pool,finite);
        rewind_pool(frame.pool);
    }
    if(op(f)==POW && op(left(f))>=SIN && op(left(f))<=COS) {
        int start=mark();
        E finite=harmonic_power72(f,x,L,num(n),0,0);
        if(finite) return retain_expr(start,finite);
        rewind_pool(start);
    }
    if(isnan(size)) {
        int d;
        f=unit_period(f,x,L,&d);
        scale=restore_period(integer(1),L,d);
        period=L; L=integer(1);
    }
    E closed=cas_trig_series(f,x,L,period,scale,num(n));
    if(closed) return closed;
    E groups[24]={0};
#else
    if(op(f)==LIST || op(x)!=VAR || depends(L,x) || !(numeric(L,0,0)>0) ||
       !isfinite(numeric(L,0,0))) return fail("Need variable,L>0");
    if(op(n)!=NUM || den(n)!=1 || num(n)<0 || num(n)>16)
        return fail("Harmonics 0..16");
#endif
    Kernel k={.kind=SERIES,.x=x,.L=L,.w=period};
    E lo=neg(L);
    E sum=divide(coefficient(integral(&k,f,lo,L),L),integer(2));
#ifdef CAS_GIII
    if(scale) sum=scale_by(scale,sum);
    int series_base=mark();
#endif
    for(int j0=0;j0<num(n);j0++) {
        tick();
        int i=j0+1;
        k.freq=same(L,pi()) ? integer(i) : divide(mul(integer(i),pi()),L);
        for(int j=0;j<2;j++) {
            k.mode=j ? -i : i;
            int saved=mark();
            E c=coefficient(integral(&k,f,lo,L),L);
            if(isint(c,0)) { rewind_pool(saved); continue; }
#ifdef CAS_GIII
            if(scale) {
                bool minus=op(c)==NEG;
                if(minus) c=left(c);
                if(op(c)==DIV && op(right(c))==MUL && op(left(c))==NUM &&
                   op(left(right(c)))==NUM)
                    c=divide(divide(left(c),left(right(c))),right(right(c)));
                c=scale_by(scale,c);
                if(minus) c=neg(c);
            }
#endif
            E phase=mul(k.freq,x);
            if(period) phase=divide(phase,period);
            E term=mul(c,unary(j ? SIN : COS,phase));
#ifdef CAS_GIII
            if(num(n)>24) {
                int p=0;
                while(groups[p]) {
                    term=add(groups[p],term);
                    groups[p++]=0;
                }
                groups[p]=term;
                continue;
            }
#endif
            sum=add(sum,term);
        }
#ifdef CAS_GIII
        /* Completed groups own every earlier harmonic, including their
           frequencies. Discard intermediate integrals between blocks. */
        if(num(n)>24 && (!(i%32) || (!(i%4) && scratch_available()<1536) || i==num(n)))
            cas_retain_many(series_base,groups,24);
#endif
    }
#ifdef CAS_GIII
    for(int i=23;i>=0;i--) if(groups[i]) sum=add(sum,groups[i]);
#endif
    return sum;
}

/* Transform of exp(a*(x-h)^2+c), or of a shifted Cauchy kernel.
   Positive symbolic widths are understood as parameters of convergence. */
#ifdef CAS_GIII
E cas_quadratic_center(E f,E x,E derivative,E a)
{
    /* Preserve a translated square before a symbolic scale obscures
       the cancellation in -f'(0)/(2*a). */
    E q=op(f)==NEG?left(f):f;
    if(op(q)==MUL) q=depends(left(q),x)?left(q):right(q);
    if(op(q)==POW && isint(right(q),2) && degree(left(q),x)==1) {
        E u=left(q),m=diff(u,x);
        if(!isint(m,0)) return neg(divide(subst(u,x,integer(0)),m));
    }
    return divide(neg(subst(derivative,x,integer(0))),mul(integer(2),a));
}

/* Split an explicit complex rate as r+i*b. Preserve real parameters and
   refuse an unknown complex denominator instead of implicitly fixing a
   sign. Algebraic identities keep the result exact under at(). */
static bool parts721(E f,E *r,E *b,int depth)
{
    if(depth>16) return false;
    tick();
    if(!depends(f,imag())) {
        *r=f; *b=integer(0);
        return true;
    }
    if(f==imag()) { *r=integer(0); *b=integer(1); return true; }
    int k=op(f);
    if(k==NEG) {
        if(!parts721(left(f),r,b,depth+1)) return false;
        *r=neg(*r); *b=neg(*b);
        return true;
    }
    E x,y,u,v;
    if(k==POW && isint(right(f),2)) {
        if(!parts721(left(f),&x,&y,depth+1)) return false;
        *r=sub(sq(x),sq(y)); *b=mul(integer(2),mul(x,y));
        return true;
    }
    if(k<ADD || k>DIV || !parts721(left(f),&x,&y,depth+1) ||
       !parts721(right(f),&u,&v,depth+1)) return false;
    if(k==ADD || k==SUB) {
        *r=binary(k,x,u); *b=binary(k,y,v);
    } else if(k==MUL) {
        *r=sub(mul(x,u),mul(y,v)); *b=add(mul(x,v),mul(y,u));
    } else if(isint(v,0)) {
        *r=divide(x,u); *b=divide(y,u);
    } else {
        E norm=add(sq(u),sq(v));
        if(!(numeric(norm,0,0)>0)) return false;
        *r=divide(add(mul(x,u),mul(y,v)),norm);
        *b=divide(sub(mul(y,u),mul(x,v)),norm);
    }
    return true;
}
static E growth721(E rate,E *phase)
{
    E r;
    if(!parts721(rate,&r,phase,0)) return fail("Need real decay");
    ray_number(r); ray_number(*phase);
    return r;
}
/* Completing an expanded quadratic may leave unevaluated squares of
   imaginary constants. Only collapse their imaginary part when exact. */
static E width722(E h,E v)
{
    E a,b;
    if(depends(h,imag()) && depends(v,imag()) &&
       parts721(v,&a,&b,0) && isint(b,0)) return a;
    return v;
}
/* Square rational multiples of radicals before testing distances to
   the real axis. Squaring sqrt(5)/2 numerically misses its pole. */
static E square_shift722(E y)
{
    tick();
    int k=op(y);
    if(k==NEG) return square_shift722(left(y));
    if(k==MUL || k==DIV)
        return binary(k,square_shift722(left(y)),square_shift722(right(y)));
    return sq(y);
}
/* A vertical shift can put both poles on the same side of the
   real line. Return the half-plane containing both poles, or zero
   for a straddling pair. Never move the contour through a real pole. */
static int center_side722(E h,E width2)
{
    if(!depends(h,imag())) {
        /* A negative square has no strictly positive specialization
           on the real line. In particular, do not treat 1/(x^2-a^2)
           as a Cauchy density with complex width. */
        if(op(width2)==NEG && op(left(width2))==POW &&
           isint(right(left(width2)),2) && !depends(width2,imag()))
            return fail("FT pole");
        return 0;
    }
    E y;
    growth721(h,&y);
    if(depends(width2,imag())) return fail("Need real center");
    E gap=sub(width2,square_shift722(y));
    double g=numeric(gap,0,0);
    if(!g) return fail("FT pole");
    double t=numeric(y,0,0),d=numeric(width2,0,0);
    /* An unresolved cancellation cannot choose a contour reliably. */
    if(op(gap)!=NUM && fabs(g)<=1e-13*(fabs(d)+t*t)) return fail("Need real center");
    if(g>0) return 0;
    if(g<0 && d!=0 && isfinite(t) && t!=0) return t>0?1:-1;
    return fail("Need real center");
}
/* Both residues now belong to the same contour. Its orientation
   reverses for the second pole; the even moments are polynomials
   in |w| times a single exponential. */
static E joined722(E y,E w,int side)
{
    if(!side) return y;
    E t=unary(ABS,w),z=integer(0);
    return piece(node(side>0?LT:GT,w,z),sub(y,subst(y,t,neg(t))),z);
}
#endif

static E quadratic(E f,E x,E w,bool gaussian)
{
    E p=diff(f,x);
    E a=divide(diff(p,x),integer(2));
#ifdef CAS_GIII
    E h=cas_quadratic_center(f,x,p,a);
#else
    E h=divide(neg(subst(p,x,integer(0))),mul(integer(2),a));
#endif
    E c=subst(f,x,h);
    E phase=cis(neg(mul(w,h)));
    if(gaussian) {
        E width=neg(a);
#ifdef CAS_GIII
        if(depends(width,imag())) {
            E b,r=growth721(width,&b);
            if(numeric(r,0,0)<0) return fail("FT diverges");
            if(isint(r,0)) {
                E linear=growth721(subst(p,x,integer(0)),&b);
                if(!isint(linear,0)) return fail("Need real decay");
            }
        } else
#endif
        if(numeric(width,0,0)<=0) return fail("FT diverges");
        E scale=unary(SQRT,divide(pi(),width));
        E exponent=sub(c,divide(sq(w),cas_scale(4,width)));
        return mul(phase,mul(scale,ex(exponent)));
    }
    E width2=divide(c,a);
#ifdef CAS_GIII
    width2=width722(h,width2);
    int side=center_side722(h,width2);
#else
    int side=0;
#endif
    if(!side && numeric(width2,0,0)<=0) return fail("FT pole");
    E width=unary(SQRT,width2);
    E scale=divide(pi(),mul(a,width));
    E y=mul(scale,ex(neg(mul(width,unary(ABS,w)))));
#ifdef CAS_GIII
    y=joined722(y,w,side);
#endif
    return mul(phase,y);
}

/* Decompose scalar * abs(linear) to recognize shifted two-sided decays. */
static E abs_exponent(E q,E x,E *coef,E *offset)
{
    E a=integer(1), b=integer(0);
    if(op(q)==ADD || op(q)==SUB) {
        E l=left(q), r=right(q);
        if(!depends(r,x)) { b=op(q)==ADD ? r : neg(r); q=l; }
        else if(!depends(l,x)) { b=l; if(op(q)==SUB) a=neg(a); q=r; }
    }
    if(op(q)==NEG) { a=neg(a); q=left(q); }
    if(op(q)==MUL) {
        if(!depends(left(q),x)) { a=mul(a,left(q)); q=right(q); }
        else if(!depends(right(q),x)) { a=mul(a,right(q)); q=left(q); }
    }
    if(op(q)==DIV && !depends(right(q),x)) {
        a=divide(a,right(q)); q=left(q);
    }
    if(op(q)!=ABS || degree(left(q),x)!=1) return 0;
#ifdef CAS_GIII
    if(depends(left(q),imag()) || depends(a,imag())) return fail("Need real scale");
    ray_number(a);
    ray_number(diff(left(q),x));
    ray_number(subst(left(q),x,integer(0)));
#endif
    *coef=a;
    *offset=b;
    return left(q);
}

static E decay(E q,E x,E w)
{
    E a,b,u=abs_exponent(q,x,&a,&b);
    if(!u) return 0;
    E m=diff(u,x);
    E h=divide(neg(subst(u,x,integer(0))),m);
    E scale=neg(mul(a,unary(ABS,m)));
    if(numeric(scale,0,0)<=0) return fail("FT diverges");
    E g=divide(mul(integer(2),scale),add(sq(scale),sq(w)));
    return mul(mul(ex(b),cis(neg(mul(h,w)))),g);
}

/* For p a polynomial, exp(-z*t)*Q(t) is the negative primitive, where
   Q=p/z+p'/z^2+... . For a sine or cosine, Q is the closed 2x2 solution. */
static E weighted(E f,E x,E z,E lo,E hi)
{
    E q=integer(0);
    int d=degree(f,x);
#ifdef CAS_GIII
    E derivatives=0;
    /* Constant windows also suffer subtraction of two 1/z terms
       near zero. Reuse the endpoint expansion for degree zero. */
    bool moments=lo && hi && d>=0 && !depends(f,imag());
#endif
    if(d>=0) {
        for(int j=0;j<=d;j++) {
#ifdef CAS_GIII
            if(moments)
                derivatives=cons(node(PAIR,subst(f,x,lo),subst(f,x,hi)),derivatives);
#endif
            q=add(q,divide(f,cas_pow_int(z,j+1)));
            if(j<d) f=diff(f,x);
        }
    }
    else {
        int kind=op(f);
        bool hyp=kind==SINH || kind==COSH;
        if(!(kind==SIN || kind==COS || hyp) || degree(left(f),x)!=1)
            return fail("No transform rule");
        E a=diff(left(f),x);
        E deno=hyp ? sub(sq(z),sq(a)) : add(sq(z),sq(a));
        q=divide(add(mul(z,f),diff(f,x)),deno);
    }
    E first=lo ? scale_by(ex(neg(mul(z,lo))),subst(q,x,lo)) : integer(0);
    E last=hi ? scale_by(ex(neg(mul(z,hi))),subst(q,x,hi)) : integer(0);
    E value=sub(first,last);
#ifdef CAS_GIII
    if(derivatives) value=ray_note(value,z,sub(hi,lo),cons(lo,derivatives),-3);
#endif
    return value;
}

static E exp_arg(E f)
{
    if(op(f)==EXP) return left(f);
    if(op(f)==POW && op(left(f))==EULER) return right(f);
    return 0;
}

static int moment(E term,E x)
{
    if(same(term,x)) return 1;
    E n=right(term);
    if(op(term)==POW && same(left(term),x) && op(n)==NUM && den(n)==1 &&
#ifdef CAS_GIII
       num(n)>=1) return num(n);
#else
       num(n)>=1 && num(n)<=4) return num(n);
#endif
    return 0;
}

/* F(g*cos(a*x+b)) and F(g*sin(a*x+b)) follow from modulation. */
static E modulated(const Kernel *k,E trig,E a,E b,E G)
{
    E p=mul(cis(b),subst(G,k->w,sub(k->w,a)));
    E m=mul(cis(neg(b)),subst(G,k->w,add(k->w,a)));
    if(op(trig)==COS) return divide(add(p,m),integer(2));
    return divide(mul(imag(),sub(m,p)),integer(2));
}

static E modulate(const Kernel *k,E trig,E g,E lo,E hi)
{
    if((op(trig)!=SIN && op(trig)!=COS) || degree(left(trig),k->x)!=1)
        return 0;
    E a=diff(left(trig),k->x);
    E b=subst(left(trig),k->x,integer(0));
#ifdef CAS_GIII
    if(depends(a,imag())) return fail("Need real scale");
    ray_number(a);
#endif
    return modulated(k,trig,a,b,integral(k,g,lo,hi));
}

#ifdef CAS_GIII
static E one(void) { return integer(1); }
static E zero(void) { return integer(0); }
static E root(E v) { return unary(SQRT,v); }
static E absolute(E v) { return unary(ABS,v); }
static E slope(E f,E x) {
    if(degree(f,x)!=1 || !isint(subst(f,x,zero()),0)) return 0;
    return diff(f,x);
}
static E two(E v) { return mul(integer(2),v); }
/* Extract one exponential from a product independent of grouping. */
static E take_exp_degree(E f,E x,E *q,int d) {
    tick();
    E a=exp_arg(f);
    if(a && degree(a,x)==d) { *q=a; return one(); }
    if(op(f)!=MUL) return 0;
    E u=take_exp_degree(left(f),x,q,d);
    if(u) return mul(u,right(f));
    u=take_exp_degree(right(f),x,q,d);
    return u?mul(left(f),u):0;
}
static E strip_exp(E f,E x,E *q) { return take_exp_degree(f,x,q,1); }
/* L[(t+a)^(-n)] on the right half-plane. Select the s=0 limit
   separately, after any logarithmic tails have been combined. */
static E laplace_linear(E a,E s,int n)
{
    E q=mul(a,s);
    E y=neg(mul(ex(q),unary(EINT,neg(q))));
    for(int j=1;j<n;j++) {
        tick();
        E start=divide(one(),cas_pow_int(a,j));
        y=divide(cas_sub_mul(start,s,y),integer(j));
    }
    return y;
}

/* The Laplace formulas use real parameters and a real s to the right
   of singularities. A recognized nonintegrable endpoint is an error. */
static E laplace_rule(E f,E x,E s) {
    int k=op(f);
    E u=left(f),v=right(f);
    if(k==EXP && degree(u,x)==2) {
        E d=diff(u,x),a=neg(divide(diff(d,x),integer(2)));
        if(numeric(a,0,0)<=0) return fail("Laplace diverges");
        E b=sub(s,subst(d,x,zero()));
        E scale=divide(root(pi()),two(root(a)));
        E e=add(subst(u,x,zero()),divide(sq(b),cas_scale(4,a)));
        return mul(mul(scale,ex(e)),sub(one(),unary(ERF_FN,divide(b,two(root(a))))));
    }
    if(k>=ERF_FN && k<=EINT) {
        E a=slope(u,x);
        if(!a && (k==ERF_FN || k==ERFI_FN)) {
            E b=one(),h=u;
            if(op(h)==NEG) { b=neg(b); h=left(h); }
            if(op(h)==MUL && !depends(left(h),x)) { b=mul(b,left(h)); h=right(h); }
            if(op(h)==MUL && !depends(right(h),x)) { b=mul(b,right(h)); h=left(h); }
            if(op(h)==SQRT && left(h)==x) {
                E q=binary(k==ERF_FN?ADD:SUB,s,sq(b));
                return divide(b,mul(s,root(q)));
            }
        }
        if(!a) return 0;
        if(k==SINT) return divide(unary(ATAN,divide(a,s)),s);
        if(k==CINT || k==EINT) {
            E q=k==CINT?root(add(sq(s),sq(a))):sub(s,a);
            return divide(unary(LOG,divide(absolute(a),q)),s);
        }
        if(depends(a,imag())) return fail("Need real scale");
        if(k==ERFI_FN) return fail("Laplace diverges");
        E b=absolute(a);
        E tail=sub(one(),unary(ERF_FN,divide(s,two(b))));
        E e=ex(divide(sq(s),mul(integer(4),sq(a))));
        E result=divide(mul(mul(divide(a,b),e),tail),s);
        return isfinite(numeric(a,0,0))?result:piece(node(EQ,a,zero()),zero(),result);
    }
    if(k==POW && isint(v,2) && op(u)==DIV && op(left(u))==SIN) {
        E a=slope(left(left(u)),x),b=slope(right(u),x);
        if(a && b) {
            E q=divide(two(a),s);
            E z=divide(mul(s,unary(LOG,add(one(),sq(q)))),integer(4));
            return divide(sub(mul(a,unary(ATAN,q)),z),sq(b));
        }
    }
    if(k==DIV && v==x && op(u)==SUB) {
        E p=left(u),q=right(u);
        if(isint(p,1) && op(q)==COS) {
            E a=slope(left(q),x);
            if(a) return divide(unary(LOG,add(one(),sq(divide(a,s)))),integer(2));
        }
        E a=isint(p,1)?zero():exp_arg(p)?slope(exp_arg(p),x):0;
        E b=isint(q,1)?zero():exp_arg(q)?slope(exp_arg(q),x):0;
        if(a && b) return unary(LOG,divide(sub(s,b),sub(s,a)));
    }
    if(k==DIV && !depends(u,x) && op(v)==POW && left(v)==x &&
       !depends(right(v),x)) {
        E n=right(v);
        if(numeric(n,0,0)>=1) return fail("Laplace diverges");
        E p=sub(one(),n);
        return divide(mul(u,unary(GAMMA_FN,p)),power(s,p));
    }
    if(k==DIV && !depends(u,x)) {
        int n=1;
        if(op(v)==POW && op(right(v))==NUM && den(right(v))==1 && num(right(v))>0) {
            n=num(right(v)); v=left(v);
        }
        if(degree(v,x)!=1) return 0;
        E m=diff(v,x),a=divide(subst(v,x,zero()),m);
        if(numeric(a,0,0)<=0) return fail("Laplace diverges");
        E y=laplace_linear(a,s,n);
        if(n>1) {
            E dc=divide(one(),mul(integer(n-1),cas_pow_int(a,n-1)));
            y=piece(node(EQ,s,zero()),dc,y);
        }
        return mul(divide(u,cas_pow_int(m,n)),y);
    }
    return 0;
}

/* Products of sines over powers of one affine factor. Expanding the
   factors separately before checking their common zero would create
   spurious poles. Each new rate at least doubles the term count;
   keep 12 groups on the stack and generate one spectral term at a time. */
typedef struct {
    E x,h,weight,decay;
    int m,n,groups;
    struct { E rate; int count; } group[12];
} Cardinal;

static E cardinal_rate(Cardinal *p,E arg) {
    if(degree(arg,p->x)!=1) return 0;
    E a=diff(arg,p->x);
    if(depends(a,imag())) return 0;
    if(isint(a,0) || (op(a)==REAL && !scalar(a))) return 0;
    E r=subst(arg,p->x,p->h?p->h:zero());
    if(op(r)==REAL && !scalar(r)) r=zero();
    if(!p->h) p->h=isint(r,0)?zero():neg(divide(r,a));
    else if(!isint(r,0)) return 0;
    return a;
}
static bool cardinal_group(Cardinal *p,E rate,int n) {
    /* For m<=30 both 2^m and every binomial product are exact NUMs. */
    if(!rate || n<=0 || n>30-p->m) return false;
    p->m+=n;
    int j=0;
    while(j<p->groups && p->group[j].rate!=rate) j++;
    if(j==p->groups) {
        if(j==12) return false;
        p->group[p->groups++].rate=rate;
    }
    p->group[j].count+=n;
    return true;
}
static __attribute__((noinline)) bool cardinal_factor(Cardinal *p,E f,int n,bool laplace) {
    int k=op(f);
    E a=left(f),b=right(f),x=p->x;
    if(k==SIN) {
        E rate=cardinal_rate(p,a);
        if(!rate && p->h && degree(a,x)==1) {
            /* The numerator can vanish at any integer multiple of pi.
               Confirm the phase exactly, never from a rounded sine. */
            E u=cas_pi_turns(subst(a,x,p->h));
            if(!u || cas_exact_den(u)!=1) return false;
            rate=diff(a,x);
            if(depends(rate,imag()) || isint(rate,0)) return false;
            if(n%2 && num(u)%2) p->weight=neg(p->weight);
        }
        return cardinal_group(p,rate,n);
    }
    if(k==SUB && op(a)==COS && isint(b,1)) {
        if(n%2) p->weight=neg(p->weight);
        b=a; a=one();
    }
    if(k==SUB && op(b)==COS && (isint(a,1) || op(a)==COS)) {
        E u=isint(a,1)?zero():cardinal_rate(p,left(a)),v=cardinal_rate(p,left(b));
        if(!u || !v) return false;
        p->weight=mul(p->weight,power(integer(2),integer(n)));
        return cardinal_group(p,divide(add(v,u),integer(2)),n) &&
               cardinal_group(p,divide(sub(v,u),integer(2)),n);
    }
    E q=exp_arg(f);
    if(q) {
        E r,h;
        if(laplace) {
            if(degree(q,x)!=1 || depends(q,imag())) return false;
            r=diff(q,x); h=subst(q,x,zero());
        } else {
            E z=abs_exponent(q,x,&r,&h),v=z?cardinal_rate(p,z):0;
            if(!v || depends(r,imag())) return false;
            r=mul(r,absolute(v));
        }
        p->weight=mul(p->weight,ex(cas_scale(n,h)));
        p->decay=sub(p->decay,cas_scale(n,r));
        return true;
    }
    E slope=cardinal_rate(p,f);
    if(!slope) return false;
    p->n-=n;
    p->weight=mul(p->weight,cas_pow_int(slope,n));
    return true;
}

static bool cardinal_read(Cardinal *p,E f,int n,bool laplace) {
    for(;;) {
        tick();
        int k=op(f);
        E a=left(f),b=right(f);
        if(!depends(f,p->x)) {
            if(isint(f,0) && n<0) return false;
            p->weight=mul(p->weight,cas_pow_int(f,n));
            return true;
        }
        if(k==NEG) {
            if(n%2) p->weight=neg(p->weight);
            f=a;
        } else if(k==POW && op(b)==NUM && den(b)==1) {
            if(num(b)<-30 || num(b)>30) return false;
            n*=num(b);
            if(!n || n< -30 || n>30) return false;
            f=a;
        } else if(k==MUL || k==DIV) {
            /* Locate the potential hole before choosing the sine origin. */
            if(k==DIV && !p->h && !laplace && contains_kind(f,PI))
                cardinal_rate(p,op(b)==POW?left(b):b);
            if(!cardinal_read(p,a,n,laplace)) return false;
            if(k==DIV) n=-n;
            f=b;
        } else return cardinal_factor(p,f,n,laplace);
    }
}

/* The m-fold frequency difference annihilates every polynomial of
   degree <m. Thus the finite part for each exponential may discard
   the divergent common endpoint terms of degree <=n-1. For real s>0
   the remaining term is (-1)^n (s-i*b)^(n-1) log(s-i*b)/(n-1)!.
   Select its real part after multiplication by i^(-parity). */
static E spectral_log(E s,E b,int n,int parity,bool endpoint) {
    int k=n-1;
    E u=one(),v=zero(),angle=unary(ATAN,divide(b,s));
    if(endpoint && !isint(b,0) && op(b)==NUM)
        angle=piece(node(EQ,s,zero()),divide(pi(),integer(num(b)>0?2:-2)),angle);
    E r2=add(sq(s),sq(b)),log=divide(unary(LOG,r2),integer(2));
    if(k<=4) {
        E c=one();
        u=zero();
        for(int j=0;j<=k;j++) {
            E z=mul(c,mul(cas_pow_int(s,k-j),cas_pow_int(b,j)));
            if(j&2) z=neg(z);
            if(j&1) v=add(v,z); else u=add(u,z);
            if(j<k) c=mul(c,rat(k-j,j+1));
        }
    } else {
        E r=power(r2,rat(k,2)),theta=cas_scale(k,angle);
        u=mul(r,unary(COS,theta)); v=mul(r,unary(SIN,theta));
    }
    E y=parity%2?add(mul(u,angle),mul(v,log)):sub(mul(u,log),mul(v,angle));
    return (n+(parity+1)/2)%2?neg(y):y;
}
static E spectral_dc(E b,int n,int m) {
    int d=m-n;
    E amp=cas_pow_int(b,n-1);
    E sign=piece(node(LT,b,zero()),integer(-1),one());
    E t=d%2?unary(LOG,absolute(b)):divide(mul(sign,pi()),integer(2));
    E y=mul(amp,t);
    if(d/2%2) y=neg(y);
    return piece(node(EQ,b,zero()),zero(),y);
}

/* On [-R,R] the same cancellation leaves Si and endpoint terms
   only. K_j integrates sin(bt)/t^j for odd j, cos(bt)/t^j for even j,
   omitting lower-end polynomials killed by the frequency difference. */
static E spectral_window(E b,E R,int n) {
    E phase=mul(b,R),t=unary(SINT,phase);
    for(int j=2;j<=n;j++) {
        E z=divide(unary(j%2?SIN:COS,phase),cas_pow_int(R,j-1));
        t=divide(sub(mul(j%2?b:neg(b),t),z),integer(j-1));
    }
    return t;
}

static E cardinal_form(const Kernel *k,E f,E lo,E hi) {
    bool laplace=k->kind==LAPLACE,window=lo && hi;
    if((op(f)!=DIV && op(f)!=MUL && op(f)!=POW) ||
       (laplace?hi || !isint(lo,0):!window && (lo || hi))) return 0;
    Cardinal p={.x=k->x,.weight=one(),.decay=zero()};
    if(!cardinal_read(&p,f,1,laplace) || !p.m || p.n<1 || p.n>p.m) return 0;
    int m=p.m,n=p.n,d=m-n;
    E w=k->kind==SERIES?k->mode?k->freq:zero():k->w;
    E s=laplace?add(w,p.decay):p.decay;
    bool damp=!isint(p.decay,0);
    if(laplace && !isint(p.h,0)) return 0;
    if(!laplace && !window && numeric(s,0,0)<0) return fail("FT tail diverges");
    /* Entire translated cardinal products allow a contour shift. Only the
       undamped full-line integral has no endpoints or absolute-value kink.
       For n=1 use the same symmetric half-sum at jumps as sinc_integral;
       this is not a rule for an ordinary improper integral at a jump. */
    if((laplace || window || damp) && depends(p.h,imag())) return 0;
    E R=0;
    if(window) {
        if(damp || !isint(sub(add(lo,hi),two(p.h)),0)) return 0;
        R=sub(hi,p.h);
        if((d%2 && isint(w,0)) ||
           (k->kind==SERIES && isint(p.h,0) && (k->mode<0)!=(d%2!=0))) return zero();
    }
    if(laplace && p.groups==1 && m==2 && n==1) {
        E t=unary(LOG,add(one(),sq(divide(two(p.group[0].rate),s))));
        E y=piece(node(EQ,p.group[0].rate,zero()),zero(),t);
        if(isint(p.weight,2)) return divide(y,integer(2));
        return mul(p.weight,divide(y,integer(4)));
    }
    if(laplace && p.groups==1 && m==n && n<=2) {
        E a=p.group[0].rate,q=unary(ATAN,divide(n==1?a:two(a),s));
        E dc=n==1?spectral_dc(a,1,1):divide(mul(pi(),absolute(a)),integer(2));
        if(n==2) {
            E t=unary(LOG,add(one(),sq(divide(two(a),s))));
            q=sub(mul(a,q),divide(mul(s,t),integer(4)));
        }
        return mul(p.weight,piece(node(EQ,s,zero()),dc,q));
    }
    int count=1;
    for(int j=0;j<p.groups;j++) count*=p.group[j].count+1;
    E sum=zero(),dc=zero();
    bool atzero=(laplace || (damp && !isfinite(numeric(s,0,0)))) && (n>1 || m%2);
    for(int i=0;i<count;i++) {
        tick();
        /* Complementary binomial terms have identical real parts
           on the positive Laplace axis. */
        if(laplace && i>count-1-i) break;
        int rem=i,c=1;
        E b=zero();
        for(int j=0;j<p.groups;j++) {
            int q=p.group[j].count,r=rem%(q+1);
            rem/=q+1;
            for(int t=1;t<=r;t++) c=(int)(-(int64_t)c*(q-t+1)/t);
            b=cas_add_mul(b,integer(q-2*r),p.group[j].rate);
        }
        if(laplace && i!=count-1-i) c*=2;
        E y;
        if(window) y=spectral_window(sub(b,w),R,n);
        else if(laplace || damp) {
            E t=laplace?b:sub(b,w);
            y=spectral_log(s,t,n,laplace?m:n,false);
            if(atzero) dc=add(dc,mul(integer(c),spectral_dc(t,n,laplace?m:n)));
        } else {
            /* Use the positive part of the truncated power to keep
               the exterior of the compact support identically zero. */
            if((op(b)==NUM || op(b)==REAL) && (scalar(b)<0 || (!scalar(b) && n>1))) continue;
            if(contains_kind(b,PI)) {
                E turns=cas_pi_turns(b);
                if(turns && op(turns)==NUM && num(turns)<0) continue;
            }
            E a=absolute(w),edge=n==1?piece(node(EQ,a,b),rat(1,2),zero()):zero();
            y=piece(node(LT,a,b),power(sub(b,a),integer(n-1)),edge);
        }
        sum=add(sum,cas_scale(c,y));
    }
    E scale=mul(p.weight,rat(1,1<<(m-!laplace)));
    if(!window) scale=divide(scale,unary(FACT,integer(n-1)));
    if(atzero) sum=piece(node(EQ,s,zero()),dc,sum);
    if(laplace) return mul(scale,sum);
    if(window) {
        /* The symmetric integral of each mode supplies i for odd
           denominator order. Each sine supplied 1/i. Rotate by the
           translated center before extracting cosine and sine modes. */
        if(m/2%2) scale=neg(scale);
        bool odd=d%2;
        if(odd && m%2) scale=neg(scale);
        if(k->kind==SERIES) {
            E phase=unary((k->mode<0)!=odd?SIN:COS,mul(w,p.h));
            if(odd && k->mode<0) phase=neg(phase);
            return mul(scale,mul(phase,sum));
        }
        if(odd) {
            scale=mul(imag(),scale);
            sum=piece(node(EQ,w,zero()),zero(),sum);
        }
    } else {
        scale=mul(scale,power(imag(),integer(-d)));
        if(!damp) {
            scale=mul(scale,pi());
            if(d%2) sum=piece(node(LT,w,zero()),neg(sum),sum);
        }
    }
    return mul(cis(neg(mul(w,p.h))),mul(scale,sum));
}
static __attribute__((noinline)) E cardinal(const Kernel *k,E f,E lo,E hi) {
    int m=mark();
    E y=cardinal_form(k,f,lo,hi);
    if(!y) rewind_pool(m);
    return y;
}

/* (a*((x-h)^2+b^2))^(-n). Computing the reverse Bessel polynomial
   by its coefficient recurrence avoids repeated symbolic derivatives. */
static E cauchy_power(E f,E x,E w) {
    E scale=one(),p=f;
    if(op(f)==DIV && !depends(left(f),x)) { scale=left(f); p=right(f); }
    if(op(p)!=POW || op(right(p))!=NUM || den(right(p))!=1) return 0;
    int n=num(right(p))*(p==f?-1:1);
    E q=left(p);
    if(n<=1 || degree(q,x)!=2) return 0;
    E d=diff(q,x),a=divide(diff(d,x),integer(2));
    E h=neg(divide(subst(d,x,zero()),two(a)));
    E width=divide(subst(q,x,h),a);
    width=width722(h,width);
    int side=center_side722(h,width);
    if(!side && numeric(width,0,0)<=0) return fail("FT pole");
    E b=root(width),z=mul(b,absolute(w));
    E c=one(),poly=c;
    int m=n-1;
    for(int j=m;j>0;j--) {
        tick();
        E top=integer64(((int64_t)2*m-j+1)*j);
        E bottom=integer64(2*(int64_t)(m-j+1));
        c=divide(mul(c,top),bottom);
        poly=cas_add_mul(c,z,poly);
    }
    E deno=mul(cas_pow_int(a,n),power(b,integer64(2*(int64_t)n-1)));
    deno=mul(deno,mul(power(integer(2),integer(m)),unary(FACT,integer(m))));
    E value=divide(mul(mul(scale,pi()),mul(poly,ex(neg(z)))),deno);
    return mul(cis(neg(mul(w,h))),joined722(value,w,side));
}

/* Fourier transform of (a*x+b)/D^j with D=(x-h)^2+r^2.
   The conditional odd term at j=1 takes its symmetric Fourier value
   at the jump. At nonzero frequency it converges by Dirichlet's test. */
static E pole_ft(E D,E h,E r,E x,E w,E a,E b,int j)
{
    E T=j==1?quadratic(D,x,w,false):
        cauchy_power(divide(one(),cas_pow_int(D,j)),x,w);
    E ans=mul(cas_add_mul(b,a,h),T);
    if(isint(a,0)) return ans;
    E odd;
    if(j==1) {
        int side=center_side722(h,width722(h,sq(r)));
        if(side) {
            /* (x-h)/D is the half-sum of the two simple poles. */
            E cut=piece(node(side>0?LT:GT,w,zero()),integer(2),
                        piece(node(EQ,w,zero()),one(),zero()));
            E phase=mul(cis(neg(mul(w,h))),unary(COSH,mul(r,w)));
            odd=mul(integer(-side),mul(pi(),mul(cut,phase)));
        } else {
            E sign=piece(node(LT,w,zero()),integer(-1),piece(node(GT,w,zero()),one(),zero()));
            odd=mul(mul(r,sign),T);
        }
    } else {
        E U=j==2?quadratic(D,x,w,false):
            cauchy_power(divide(one(),cas_pow_int(D,j-1)),x,w);
        odd=mul(divide(w,integer(2*j-2)),U);
    }
    return sub(ans,mul(mul(a,imag()),odd));
}

/* The shifted even quartic X^4+B X^2+C may split only over radicals.
   For B<2 sqrt(C) the two Lorentzians have centers +/-h and width r.
   Combine them before forming the phase to keep even transforms real. */
static E quartic_ft(const QFrac *v,E x,E w)
{
    if(v->q.d!=4 || v->p.d>3) return 0;
    const E *q=v->q.c;
    E center=divide(neg(q[3]),integer(4)),t=sq(center);
    E B=sub(q[2],cas_scale(6,t)),C=cas_sub_mul(q[0],t,add(t,B));
    E odd=add(q[1],mul(two(center),add(two(t),B)));
    E disc=sub(sq(B),cas_scale(4,C));
    if(!isint(odd,0) || op(C)!=NUM || op(B)!=NUM || op(disc)!=NUM) return 0;
    if(num(C)<=0 || (num(B)<0 && num(disc)>=0)) return fail("FT pole");
    if(!num(disc)) return 0; /* repeated rational quadratic, handled above */
    E p3=qp_at(&v->p,3),p2=qp_at(&v->p,2),p1=qp_at(&v->p,1);
    E p0=cas_add_mul(v->p.c[0],center,add(p1,mul(center,cas_add_mul(p2,center,p3))));
    p1=add(add(p1,mul(two(center),p2)),cas_scale(3,mul(t,p3)));
    p2=add(p2,cas_scale(3,mul(center,p3)));
    E F;
    if(num(disc)>0) {
        E z=root(disc),b=divide(add(B,z),integer(2)),a=divide(C,b);
        E A=pole_ft(add(sq(x),a),zero(),root(a),x,w,cas_sub_mul(p1,a,p3),cas_sub_mul(p0,a,p2),1);
        E D=pole_ft(add(sq(x),b),zero(),root(b),x,w,cas_sub_mul(p1,b,p3),cas_sub_mul(p0,b,p2),1);
        F=divide(sub(A,D),z);
    } else {
        E c=root(C),u=divide(p0,c);
        E h=divide(root(sub(two(c),B)),integer(2));
        E r=divide(root(add(two(c),B)),integer(2));
        E z=mul(h,w),y=mul(r,absolute(w));
        E even=add(mul(add(u,p2),unary(COS,z)),
            mul(mul(sub(u,p2),divide(r,h)),unary(SIN,mul(h,absolute(w)))));
        E linear=cas_sub_mul(p1,divide(B,integer(2)),p3);
        E oddpart=mul(mul(imag(),divide(linear,h)),unary(SIN,z));
        if(!isint(p3,0)) {
            E sg=piece(node(EQ,w,zero()),zero(),divide(w,absolute(w)));
            E v=mul(mul(two(r),p3),mul(sg,unary(COS,z)));
            oddpart=add(oddpart,mul(imag(),v));
        }
        F=mul(divide(mul(pi(),ex(neg(y))),two(r)),sub(even,oddpart));
    }
    return mul(cis(neg(mul(center,w))),F);
}

/* Real Laplace transform for D=x+c or D=(x+h)^2+k. For a quadratic
   use I=L[D^-m], J=L[(x+h)D^-m]. At s=0 retain the finite parts of
   logarithmically divergent terms: the log R tails cancel exactly
   for a proper fraction with degree gap at least two. */
static E pole_laplace(const QPoly *d,E k,E s,E a,E b,int j,E *dc)
{
    E c=d->c[0],I,J,I0,J0;
    if(d->d==1) {
        I0=j==1?neg(unary(LOG,c)):divide(one(),mul(integer(j-1),cas_pow_int(c,j-1)));
        *dc=add(*dc,mul(b,I0));
        return mul(b,laplace_linear(c,s,j));
    }
    E h=divide(d->c[1],integer(2));
    b=cas_sub_mul(b,a,h);
    J0=neg(unary(LOG,root(c)));
    if(num(k)<0) {
        /* Both real roots strictly negative. No complex Ei needed. */
        E r=root(neg(k)),v=add(h,r),u=divide(c,v);
        E A=laplace_linear(u,s,1),B=laplace_linear(v,s,1);
        I=divide(sub(A,B),two(r));
        J=divide(add(A,B),integer(2));
        I0=divide(unary(LOG,divide(v,u)),two(r));
    } else {
        E r=root(k),u=mul(r,s),sn=unary(SIN,u),cs=unary(COS,u);
        E half=divide(pi(),integer(2)),C=unary(CINT,u),S=sub(half,unary(SINT,u));
        I=divide(add(mul(sn,C),mul(cs,S)),r);
        J=sub(mul(sn,S),mul(cs,C));
        I0=divide(half,r);
    }
    /* Integrate the derivatives of D^-m and (x+h) D^-m by parts. */
    for(int m=1;m<j;m++) {
        tick();
        E n=integer(2*m),l=integer(2*m-1),z=mul(n,k);
        E edge=divide(one(),cas_pow_int(c,m)),start=mul(h,edge);
        E next=divide(sub(add(mul(s,J),mul(l,I)),start),z);
        J=divide(cas_sub_mul(edge,s,I),n); I=next;
        I0=divide(sub(mul(l,I0),start),z); J0=divide(edge,n);
    }
    *dc=add(*dc,add(mul(b,I0),mul(a,J0)));
    return add(mul(b,I),mul(a,J));
}

/* Peel one principal part at a time. If Q=D^j S, then
   (a*x+b) S = P mod D determines the highest pole coefficient.
   Exact division of the residual checks each step; no dense system. */
static E rational_kernel(E f,E x,E w,bool ft)
{
    QFrac v;
    if(!qf_read(f,x,&v)) return 0;
    if(qp_zero(&v.p)) return zero();
    if(!v.q.d && op(f)!=DIV && op(f)!=ADD && op(f)!=SUB) return 0;
    bool dc_ok=v.p.d+2<=v.q.d;
    if(ft && v.p.d>=v.q.d) return 0;
    E ans=zero(),dc=zero();
    if(v.p.d>=v.q.d) {
        QPoly t;
        if(!qp_divrem(&v.p,&v.q,&t)) return 0;
        for(int j=0;j<=t.d;j++) if(!isint(t.c[j],0))
            ans=add(ans,divide(mul(t.c[j],unary(FACT,integer(j))),cas_pow_int(w,j+1)));
    }
    while(v.q.d) {
        QPoly d,r,t;
        if(!divisor(&v.q,&d)) {
            E extra=ft?quartic_ft(&v,x,w):0;
            return extra?add(ans,extra):0;
        }
        E h=zero(),r2=d.c[0];
        if(d.d==2) {
            h=neg(divide(d.c[1],integer(2)));
            r2=sub(r2,sq(h));
            if(op(r2)!=NUM) return 0;
            if(ft && num(r2)<=0) return fail("FT pole");
            if(!ft) {
                if(num(r2)<=0 && (num(d.c[1])<=0 || num(d.c[0])<=0))
                    return fail("Laplace diverges");
                if(!num(r2) || (num(r2)>0 && !isint(h,0))) return 0;
            }
        } else if(ft) return fail("FT pole");
        else if(num(r2)<=0) return fail("Laplace diverges");
        int count=0;
        while(qp_div(&v.q,&v.q,&d)) count++;
        if(!count) return 0;
        r=v.q;
        if(!qp_divrem(&r,&d,NULL)) return 0;
        E u=r.c[0],s=qp_at(&r,1),l=cas_sub_mul(u,d.c[1],s),z=mul(d.c[0],s);
        E det=add(mul(u,l),mul(z,s));
        if(op(det)!=NUM || isint(det,0)) return 0;
        for(int j=count;j;j--) {
            tick();
            t=v.p;
            if(!qp_divrem(&t,&d,NULL)) return 0;
            E p=t.c[0],q=qp_at(&t,1);
            E b=divide(add(mul(p,l),mul(q,z)),det);
            E a=divide(sub(mul(q,u),mul(p,s)),det);
            if(!qp_addmul(&v.p,&v.q,0,neg(b)) || !qp_addmul(&v.p,&v.q,1,neg(a)) ||
               !qp_div(&v.p,&v.p,&d)) return 0;
            if(!isint(a,0) || !isint(b,0)) {
                E value=ft?pole_ft(qp_expr(&d,x),h,root(r2),x,w,a,b,j):
                    pole_laplace(&d,r2,w,a,b,j,&dc);
                if(!value) return 0;
                ans=add(ans,value);
            }
        }
    }
    if(!qp_zero(&v.p)) return 0;
    return !ft && dc_ok?piece(node(EQ,w,zero()),dc,ans):ans;
}

/* Screen products before invoking the sparse field reader. An
   exponential, a free parameter or a plain polynomial belongs to one
   of the other kernels and needs no partial-fraction workspace. */
static int rational_shape(E f,E x)
{
    tick();
    int k=op(f);
    if(k==NUM || f==x) return 1;
    if(k<ADD || k>NEG) return 0;
    int l=rational_shape(left(f),x);
    if(!l || k==NEG) return l;
    E v=right(f);
    if(k==POW) {
        if(op(v)!=NUM || den(v)!=1) return 0;
        return num(v)<0?2:l;
    }
    int r=rational_shape(v,x);
    if(!r) return 0;
    return k==DIV || l==2 || r==2 ? 2:1;
}

static E try_rational(E f,E x,E w,bool ft)
{
    if(op(f)!=DIV && op(f)!=MUL && op(f)!=POW && op(f)!=ADD && op(f)!=SUB) return 0;
    if(ft && op(f)==DIV && !depends(left(f),x) && degree(right(f),x)==2) return 0;
    if(rational_shape(f,x)!=2) return 0;
    int m=mark();
    E y=rational_kernel(f,x,w,ft);
    if(!y) rewind_pool(m);
    return y;
}

static E wave_term(int k,E s,E a,E b,int n)
{
    /* Real even and odd parts of (s+j*a)^(n+1), j^2=+/-1.
       Avoid repeated quotient differentiation at low orders. */
    bool hyp=k==SINH || k==COSH;
    int m=n+1;
    E c=one(),u=zero(),v=zero();
    for(int j=0;j<=m;j++) {
        E t=mul(c,mul(cas_pow_int(s,m-j),cas_pow_int(a,j)));
        if(!hyp && (j/2)%2) t=neg(t);
        if(j%2) v=add(v,t); else u=add(u,t);
        if(j<m) c=mul(c,rat(m-j,j+1));
    }
    E h=unary(hyp?COSH:COS,b),l=unary(hyp?SINH:SIN,b);
    E y=k==SIN || k==SINH?add(mul(h,v),mul(l,u)):
        binary(hyp?ADD:SUB,mul(h,u),mul(l,v));
    E den=power(binary(hyp?SUB:ADD,sq(s),sq(a)),integer(m));
    return divide(y,den);
}

/* n-th moment of a damped sinusoid. The two conjugate fractions give
   O(1) expression depth even when the derivative order is very large. */
static E laplace_moment(E g,E x,E s,int n) {
    if(op(g)==LOG && left(g)==x) {
        E h=zero();
        for(int64_t j=1;j<=n;j++) { tick(); h=add(h,rat(1,(int)j)); }
        E c=sub(h,add(unary(LOG,s),node(EULERG,0,0)));
        return divide(mul(unary(FACT,integer(n)),c),power(s,integer64((int64_t)n+1)));
    }
    int k=op(g);
    if(!(k==SIN || k==COS || k==SINH || k==COSH) ||
       degree(left(g),x)!=1) return 0;
    E a=diff(left(g),x),b=subst(left(g),x,zero());
    if(n<=4) return scale_by(unary(FACT,integer(n)),wave_term(k,s,a,b,n));
    if(k==SIN || k==COS) { a=mul(imag(),a); b=mul(imag(),b); }
    E p=integer64((int64_t)n+1);
    E u=divide(ex(b),power(sub(s,a),p));
    E v=divide(ex(neg(b)),power(add(s,a),p));
    E t=(k==SIN || k==SINH)?sub(u,v):add(u,v);
    if(k==SIN) t=mul(neg(imag()),t);
    return mul(divide(unary(FACT,integer(n)),integer(2)),t);
}

/* Gaussian moments follow from completing the square with an auxiliary
   linear term. The coefficient polynomial has floor(n/2)+1 terms. */
static E fourier_moment(E g,E x,E w,int n) {
    E q=exp_arg(g);
    if(!q) return 0;
    E a,b,u=abs_exponent(q,x,&a,&b);
    if(u && isint(subst(u,x,zero()),0)) {
        E width=neg(mul(a,absolute(diff(u,x))));
        if(numeric(width,0,0)<=0) return fail("FT diverges");
        E z=mul(imag(),w),p=integer64((int64_t)n+1);
        E r=divide(one(),power(add(width,z),p));
        E l=divide(one(),power(sub(width,z),p));
        return mul(mul(ex(b),unary(FACT,integer(n))),binary(n%2?SUB:ADD,r,l));
    }
    if(degree(q,x)!=2) return 0;
    E d=diff(q,x);
    a=neg(divide(diff(d,x),integer(2)));
    E linear=subst(d,x,zero()),z=sub(linear,mul(imag(),w));
    E base=quadratic(q,x,w,true),c=one(),poly=one();
    E z2=isint(linear,0)?neg(sq(w)):sq(z);
    for(int j=1;j<=n/2;j++) {
        tick();
        int64_t m=n-2*j+2;
        c=mul(c,mul(a,rational64(m*(m-1),j)));
        poly=add(mul(poly,z2),c);
    }
    if(n%2) poly=mul(poly,z);
    return divide(mul(base,poly),power(two(a),integer(n)));
}
#endif

#ifdef CAS_GIII
/* A polynomial envelope times a wave has a finite integration-by-parts
   recurrence. Evolve coefficients in the real (sin,cos) basis, avoiding
   expansion of powers of the polynomial or use of numerical quadrature. */
static E wave_moment(E p,E wave,E x,E z,E lo,E hi)
{
    int d=degree(p,x),kind=op(wave);
    if(d<0 || (kind!=SIN && kind!=COS && kind!=SINH && kind!=COSH) ||
       degree(left(wave),x)!=1) return 0;
    if(kind==SINH || kind==COSH) {
        /* The two real exponential rates have separate removable
           singularities for a finite window. */
        E a=diff(left(wave),x),b=subst(left(wave),x,zero());
        E u=sub(z,a),v=add(z,a);
        E l=weighted(p,x,u,lo,hi),r=weighted(p,x,v,lo,hi);
        if(hi) {
            E area=definite(p,x,lo,hi);
            l=piece(node(EQ,u,zero()),area,l);
            r=piece(node(EQ,v,zero()),area,r);
        }
        return divide(binary(kind==SINH?SUB:ADD,
            scale_by(ex(b),l),scale_by(ex(neg(b)),r)),integer(2));
    }
    E h=left(wave),a=diff(h,x),D=add(sq(z),sq(a));
    E value;
    if(!d) value=mul(p,weighted(wave,x,z,lo,hi));
    else if(d>4) {
        /* Printing the two real recurrence coefficients would double
           their text at every step. Use two shifted polynomial moments
           for high degrees; both the DAG and the display stay compact. */
        E b=subst(h,x,zero()),m=mul(imag(),a);
        E l=scale_by(cis(b),weighted(p,x,sub(z,m),lo,hi));
        E r=scale_by(cis(neg(b)),weighted(p,x,add(z,m),lo,hi));
        value=divide(kind==SIN?mul(neg(imag()),sub(l,r)):add(l,r),integer(2));
    } else {
        E q=zero(),term=p;
        for(int j=0;j<=d;j++) {
            tick();
            q=add(q,scale_by(term,wave_term(kind,z,a,h,j)));
            if(j<d) term=diff(term,x);
        }
        E first=scale_by(ex(neg(mul(z,lo))),subst(q,x,lo));
        E last=hi?scale_by(ex(neg(mul(z,hi))),subst(q,x,hi)):zero();
        value=sub(first,last);
    }
    if(hi && (!isfinite(numeric(a,0,0)) || isint(a,0))) {
        E dc=mul(subst(wave,x,zero()),definite(p,x,lo,hi));
        return piece(node(EQ,D,zero()),dc,value);
    }
    return value;
}

/* Return a for an unambiguously pure modulation rate i*a. */
static E modulation(E rate)
{
    tick();
    if(rate==imag()) return one();
    E a=left(rate),b=right(rate);
    if(op(rate)==NEG) {
        E t=modulation(a);
        return t?neg(t):0;
    }
    if(op(rate)==MUL || op(rate)==DIV) {
        if(op(rate)==MUL && depends(b,imag())) { E t=a; a=b; b=t; }
        if(depends(b,imag())) return 0;
        E t=modulation(a);
        return t?binary(op(rate),t,b):0;
    }
    return 0;
}
/* Move exact factors of i out of magnitudes and wave arguments.
   Do this before expanding powers or splitting a clipped interval:
   |i*z|=|z| holds even for non-real z, while |z|=z does not. */
static E real_phase(E f,E x)
{
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    if(k>=ADD && k<=POW) {
        E l=real_phase(a,x),r=real_phase(b,x);
        return l==a && r==b?f:binary(k,l,r);
    }
    if(k==PIECE) {
        E l=real_phase(left(b),x),r=real_phase(right(b),x);
        return l==left(b) && r==right(b)?f:piece(a,l,r);
    }
    if(k!=NEG && k!=EXP && k!=ABS && k!=COS && k!=SIN && k!=COSH && k!=SINH)
        return f;
    E t=real_phase(a,x);
    if(k!=NEG && k!=EXP) {
        E u=modulation(t);
        if(u) {
            if(k==ABS) return absolute(u);
            if(k==COS || k==COSH) return unary(k==COS?COSH:COS,u);
            return mul(imag(),unary(k==SIN?SINH:SIN,u));
        }
        if((k==COS || k==COSH) && op(t)==ABS && left(t)==x) return unary(k,x);
    }
    return t==a?f:k==NEG?neg(t):unary(k,t);
}
/* Pull a genuinely imaginary linear term out of the exponent. This
   changes only frequency and phase; real decay tests still run on g. */
static E tone(E f,E x,E *omega,E *phase)
{
    int k=op(f);
    if(k==MUL || k==DIV) {
        E a=tone(left(f),x,omega,phase);
        if(a) return binary(k,a,right(f));
        if(k==MUL && (a=tone(right(f),x,omega,phase))) return mul(left(f),a);
        return 0;
    }
    E q=exp_arg(f);
    if(!q || !depends(q,imag())) return 0;
    int h=op(q);
    for(int i=0;i<3;i++) {
        if(i && h!=ADD && h!=SUB) break;
        E u=!i?q:i==1?left(q):right(q);
        if(degree(u,x)!=1) continue;
        E a=modulation(diff(u,x));
        if(!a || depends(a,imag())) continue;
        if(i==2 && h==SUB) { a=neg(a); u=neg(u); }
        *omega=a;
        *phase=ex(subst(u,x,zero()));
        return !i?one():ex(i==2?left(q):h==ADD?right(q):neg(right(q)));
    }
    return 0;
}

/* A translated sinc is regular only when the zero in the numerator
   follows the zero of the denominator. Preserve half-values at edges. */
static E shifted_sinc(E f,E x,E w)
{
    bool square=op(f)==POW && isint(right(f),2);
    E g=square?left(f):f;
    if(op(g)==MUL) {
        E a=left(g),b=right(g);
        if(op(a)==DIV) { E t=a; a=b; b=t; }
        if(op(a)==SIN && op(b)==DIV && isint(left(b),1)) g=divide(a,right(b));
    }
    if(!square && op(g)==DIV && op(left(g))==POW && op(right(g))==POW &&
       isint(right(left(g)),2) && isint(right(right(g)),2) &&
       op(left(left(g)))==SIN && degree(left(right(g)),x)==1) {
        g=divide(left(left(g)),left(right(g)));
        square=true;
    }
    if(op(g)!=DIV || op(left(g))!=SIN) return 0;
    E p=left(left(g)),q=right(g);
    if(degree(p,x)!=1 || degree(q,x)!=1) return 0;
    E b=diff(q,x);
    if(isint(b,0)) return 0;
    E h=neg(divide(subst(q,x,zero()),b));
    E turns=cas_pi_turns(subst(p,x,h));
    if(!turns || cas_exact_den(turns)!=1) return 0;
    E a=diff(p,x);
    if(depends(a,imag())) return 0;
    E u=divide(unary(SIN,mul(a,x)),mul(b,x));
    E t=sinc_integral(square?sq(u):u,x,w,false);
    if(t && !square && num(turns)%2) t=neg(t);
    return t?mul(cis(neg(mul(h,w))),t):0;
}

/* sech(u)^n: F_(n+2) = (n^2+v^2) F_n / (n(n+1)), from its
   second derivative. The even seed has a removable zero at v=0. */
static E sech_transform(E f,E x,E w)
{
    E p=f,c=one();
    int n=1;
    if(op(f)==DIV && (!depends(left(f),x) || op(left(f))==TANH)) {
        p=right(f); c=left(f);
    }
    if(op(p)==POW && op(right(p))==NUM && den(right(p))==1) {
        n=num(right(p));
        if(p==f && op(left(p))==DIV && isint(left(left(p)),1)) p=right(left(p));
        else {
            if(p==f) n=-n;
            p=left(p);
        }
    } else if(p==f) return 0;
    if(n<1 || op(p)!=COSH || degree(left(p),x)!=1 || depends(p,imag())) return 0;
    E a=diff(left(p),x);
    if(isint(a,0)) return fail("FT tail diverges");
    if(depends(c,x)) {
        if(left(c)!=left(p)) return 0;
        c=neg(divide(mul(imag(),w),mul(a,integer(n))));
    }
    E h=neg(divide(subst(left(p),x,zero()),a)),b=absolute(a);
    E v=divide(w,b),t=mul(pi(),v),q=divide(t,integer(2));
    E g=n%2?divide(pi(),unary(COSH,q)):
        piece(node(EQ,w,zero()),integer(2),divide(t,unary(SINH,q)));
    for(int j=n%2?1:2;j<n;j+=2) {
        tick();
        g=mul(g,divide(add(integer64((int64_t)j*j),sq(v)),integer64((int64_t)j*(j+1))));
    }
    return scale_by(mul(c,cis(neg(mul(w,h)))),divide(g,b));
}

/* Repeated synthetic division extracts the affine remainder at each
   quadratic pole. Consume the leading coefficients in place and use
   the same two Fourier moments as the rational partial fractions. */
static E polynomial_pole722(E p,E base,E x,E w,int n,E a,E h,E b)
{
    if(n>64) return 0;
    if(!center_side722(h,b) && numeric(b,0,0)<=0) return fail("FT pole");
    int mem=scratch_mark(),d;
    E *c=cas_dense_poly(p,x,&d);
    E t=add(sq(h),b),r=root(b),y=zero();
    E D=isint(a,1)?base:add(sq(sub(x,h)),b);
    while(d>=0) {
        tick();
        for(int j=d;j>=2;j--) {
            c[j-1]=cas_add_mul(c[j-1],two(h),c[j]);
            c[j-2]=cas_sub_mul(c[j-2],t,c[j]);
        }
        E u=d?c[1]:zero();
        if(!isint(u,0) || !isint(c[0],0))
            y=add(y,pole_ft(D,h,r,x,w,u,c[0],n));
        d-=2; n--;
        if(d>=0) c+=2;
    }
    scratch_release(mem);
    return y;
}
/* For degree <=2 and n>=2, use (x-h)^2=(Q-Q(h))/a and
   transform (x-h)/Q^n by a single integration by parts. */
static E cauchy_numerator(E p,E q,E x,E w)
{
    int n=1,d=degree(p,x);
    E base=q;
    if(op(q)==POW && op(right(q))==NUM && den(right(q))==1) {
        n=num(right(q)); base=left(q);
    }
    if(n<1 || d<1 || d>=2*(int64_t)n || degree(base,x)!=2) return 0;
    E a=divide(diff(diff(base,x),x),integer(2));
    if(isint(a,0)) return 0;
    E h=neg(divide(subst(diff(base,x),x,zero()),two(a)));
    E b=width722(h,divide(subst(base,x,h),a));
    if(n==1 || d>2) {
        E y=polynomial_pole722(p,base,x,w,n,a,h,b);
        return y?divide(y,cas_pow_int(a,n)):0;
    }
    E c=divide(diff(diff(p,x),x),integer(2)),r=subst(diff(p,x),x,h);
    E m=sub(subst(p,x,h),mul(c,b));
    E v=sub(divide(c,a),divide(mul(mul(imag(),w),r),mul(two(a),integer(n-1))));
    E g=n==2?quadratic(base,x,w,false):
        cauchy_power(divide(one(),cas_pow_int(base,n-1)),x,w);
    return add(mul(m,cauchy_power(divide(one(),q),x,w)),mul(v,g));
}

/* Translate the polynomial together with the Gaussian or two-sided
   exponential, then take centered moments. Keep a shifted monomial
   in a single term even at high order. */
static E centered(E p,E g,E x,E w)
{
    E q=exp_arg(g);
    if(!q) return 0;
    int d=degree(p,x);
    E l=op(p)==POW?left(p):p;
    bool even=op(l)==ABS && (p==l ||
        (op(right(p))==NUM && den(right(p))==1 && num(right(p))>0));
    if(d<=0 && !even) return 0;
    E a,c,h,u=abs_exponent(q,x,&a,&c),v;
    if(u) {
        E m=diff(u,x);
        if(isint(m,0)) return 0;
        h=neg(divide(subst(u,x,zero()),m));
        if(even) {
            /* |x-h|^n has the same sign on both tails, even for odd n. */
            if(degree(left(l),x)!=1 || !isint(subst(left(l),x,h),0)) return 0;
            E n=p==l?one():right(p),r=add(n,one()),z=mul(imag(),w);
            E width=neg(mul(a,absolute(m)));
            if(numeric(width,0,0)<=0) return fail("FT diverges");
            E t=add(divide(one(),power(add(width,z),r)),divide(one(),power(sub(width,z),r)));
            E scale=mul(power(absolute(diff(left(l),x)),n),unary(FACT,n));
            return mul(mul(ex(c),cis(neg(mul(h,w)))),mul(scale,t));
        }
        v=ex(mul(mul(a,absolute(m)),absolute(x)));
    } else if(!even && degree(q,x)==2) {
        E r=diff(q,x);
        a=divide(diff(r,x),integer(2));
        if(isint(a,0)) return 0;
        h=cas_quadratic_center(q,x,r,a);
        c=subst(q,x,h);
        v=ex(mul(a,sq(x)));
    } else return 0;
    if(!exp_arg(v)) return fail("FT diverges");
    E phase=mul(ex(c),cis(neg(mul(h,w))));
    if(degree(l,x)==1 && isint(subst(l,x,h),0)) {
        E coeff=power(diff(l,x),integer(d));
        return scale_by(mul(phase,coeff),fourier_moment(v,x,w,d));
    }
    E sum=zero();
    for(int j=0;j<=d;j++) {
        tick();
        E coeff=subst(p,x,h);
        if(!isint(coeff,0))
            sum=add(sum,scale_by(coeff,fourier_moment(v,x,w,j)));
        if(j<d) p=divide(diff(p,x),integer(j+1));
    }
    return scale_by(phase,sum);
}

/* On either ray x=h+side*t, t>0, collect C t^(b-1) exp(r*t)
   times at most one wave. Never distribute a fractional power over
   a product with unknown sign. In particular a left ray through h
   is not allowed to turn sqrt(x-h) into sqrt(h-x). */
typedef struct {
    E x,h,scale,b,rate,wave,harmonics;
    int side;
    bool gap;
} Ray;

static bool fractional(E f) {
    tick();
    int k=op(f);
    if(k==NEG) return fractional(left(f));
    if(k==MUL || k==DIV) return fractional(left(f)) || fractional(right(f));
    return k==SQRT || (k==POW && op(right(f))==NUM && den(right(f))>1);
}

/* A full-line pair needs one common center for all absolute values. */
static E ray_center(E f,E x) {
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==ABS && degree(a,x)==1) {
        E m=diff(a,x);
        double v=numeric(m,0,0);
        if(!depends(m,imag()) && isfinite(v) && v!=0)
            return neg(divide(subst(a,x,zero()),m));
    }
    if(k==POW || k==EXP || k==NEG || k==SQRT) return ray_center(a,x);
    if(k==MUL || k==DIV || k==ADD || k==SUB) {
        E h=ray_center(a,x);
        return h?h:ray_center(b,x);
    }
    return 0;
}

static bool ray_rate(const Ray *p,E f,E *r,E *c) {
    E arg=exp_arg(f);
    if(isint(f,1)) { *r=zero(); *c=one(); return true; }
    if(!arg) return false;
    if(degree(arg,p->x)==1) {
        *r=diff(arg,p->x);
        if(p->side<0) *r=neg(*r);
        *c=ex(subst(arg,p->x,p->h));
    } else {
        E u=abs_exponent(arg,p->x,r,c);
        if(!u || !isint(subst(u,p->x,p->h),0)) return false;
        E m=diff(u,p->x);
        if(depends(m,imag())) return false;
        *r=mul(*r,absolute(m));
        *c=ex(*c);
    }
    return !depends(*r,imag());
}

static __attribute__((noinline)) bool ray_factor(Ray *p,E f,bool denom) {
    E x=p->x,h=p->h,a=left(f),n=right(f),r,c;
    int k=op(f);
    if(!depends(f,x)) c=f;
    else if(ray_rate(p,f,&r,&c)) {
        p->rate=binary(denom?SUB:ADD,p->rate,r);
    } else {
        if(!denom && !p->wave) {
            if(k==SUB && (isint(a,1) || exp_arg(a)) && (isint(n,1) || exp_arg(n))) {
                p->wave=f;
                return true;
            }
            if(k==SUB && isint(a,1) && op(n)==COS) {
                p->gap=true;
                f=n;
            } else if(k==POW && isint(n,2) && op(a)==SIN) {
                p->gap=true;
                f=unary(COS,two(left(a)));
                p->scale=divide(p->scale,integer(2));
            } else if(k==POW && op(n)==NUM && den(n)==1 && num(n)>2 &&
                    (op(a)==SIN || op(a)==COS)) {
                p->harmonics=n;
                f=a;
            }
            int w=op(f);
            if(w==SIN || w==COS || w==SINH || w==COSH) {
                if(degree(left(f),x)!=1 || depends(left(f),imag())) return false;
                p->wave=f;
                return true;
            }
        }
        if(k==SQRT) n=rat(1,2);
        else if(k!=POW) { a=f; n=one(); }
        if(op(n)!=NUM) return false;
        bool abs=op(a)==ABS;
        if(abs) a=left(a);
        if(op(a)==POW && op(right(a))==NUM && den(right(a))==1) {
            E d=right(a);
            abs|=num(d)%2==0;
            n=mul(n,d);
            a=left(a);
        }
        if(op(n)!=NUM || degree(a,x)!=1 || !isint(subst(a,x,h),0))
            return false;
        E m=diff(a,x);
        if(depends(m,imag())) return false;
        if(abs) m=absolute(m);
        else if(p->side<0) m=neg(m);
        if(den(n)>1 && !abs && !(numeric(m,0,0)>0)) return false;
        c=power(m,n);
        p->b=binary(denom?SUB:ADD,p->b,n);
    }
    p->scale=binary(denom?DIV:MUL,p->scale,c);
    return true;
}
static bool ray_read(Ray *p,E f,bool denom) {
    tick();
    int k=op(f);
    if(k==NEG) {
        p->scale=neg(p->scale);
        return ray_read(p,left(f),denom);
    }
    if(k==MUL || k==DIV)
        return ray_read(p,left(f),denom) && ray_read(p,right(f),denom!=(k==DIV));
    return ray_factor(p,f,denom);
}
static E ray_power(E z,E b) {
    return num(b)<0?power(z,neg(b)):divide(one(),power(z,b));
}

/* The Gamma integral is Gamma(b) z^(-b). When a difference of
   exponentials, a sine power or 1-cos vanishes to order m at t=0,
   combine the shifted powers first. Analytic continuation then
   gives the integral for b>-m away from integer poles. For Fourier
   rays at zero damping require absolute convergence (b<0). */
static bool ray_variable(E f) {
    tick();
    if(op(f)==VAR) return true;
    return op(f)>=ADD && (ray_variable(left(f)) || ray_variable(right(f)));
}
static double ray_number(E f) {
    double v=numeric(f,0,0);
    if(!isfinite(v) && !ray_variable(f)) fail("Need real scale");
    return v;
}

/* Numerical annotation for cancellation in spectral differences or
   polynomial windows (order -3, derivatives at the left endpoint).
   Its left child is the exact formula, also used by symbolic operations.
   The right child records ((decay,frequency),(exponent,order)).
   order n>0: sin^n, 0: 1-cos, -1: sinh, -2: twice sinh. */
E ray_note(E formula,E z,E a,E b,int order) {
    E args=node(PAIR,node(PAIR,z,a),node(PAIR,b,integer(order)));
    return node(RAY_VALUE,formula,args);
}

/* Outside the disk, reject a high-order spectral difference if its
   absolute term sum is too large relative to the numerical result. */
bool cas_ray_safe(E info,CasRoot z,double a,CasRoot value) {
    E spec=right(info);
    int n=num(right(spec));
    if(n==-3) {
        /* Backward Horner for the sum of the absolute magnitudes
           of all endpoint terms of the integration-by-parts form. */
        E p=left(spec);
        double lo=numeric(left(p),0,0),r=hypot(z.x,z.y),u=0,v=0;
        for(p=right(p);p;p=right(p)) {
            E pair=left(p);
            u=(u+fabs(numeric(left(pair),0,0)))/r;
            v=(v+fabs(numeric(right(pair),0,0)))/r;
        }
        double b=u*exp(-lo*z.x)+v*exp(-(lo+a)*z.x);
        return isfinite(b) && b<=1e5*(1+hypot(value.x,value.y));
    }
    double b=scalar(left(spec)),sum=0,c=1;
    for(int j=0;j<=n;j++) {
        tick();
        sum+=c*pow(hypot(z.x,z.y-(n-2*j)*a),-b);
        c*=(double)(n-j)/(j+1);
    }
    double bound=fabs(tgamma(b))*sum/pow(2,n);
    return isfinite(bound) && bound<=1e5*hypot(value.x,value.y);
}

/* At low frequency the two endpoint polynomials can each exceed
   the actual integral by a factor |zL|^(-d-1). With t=(x-lo)/L,
   integrate each Taylor monomial against exp(-zLt) instead:
     M_j = sum_{k>=0} (-zL)^k / (k! (j+k+1)).
   Backward Horner needs no table. For |zL|<=6 the tail after k=52
   is below 2e-29. Keep the ordinary formula outside this disk. */
static __attribute__((noinline)) int finite_moments(E coeff,CasRoot z,double L,CasRoot *out)
{
    double x=z.x*L,y=z.y*L;
    if(hypot(x,y)>6) return length(coeff)>9?2:0;
    double lo=numeric(left(coeff),0,0);
    if(!isfinite(lo)) return -1;
    coeff=right(coeff);
    int d=length(coeff)-1;
    bool reverse=isint(right(nth(coeff,d)),0);
    double width=reverse?-L:L;
    if(reverse) { x=-x; y=-y; lo+=L; }
    double u=0,v=0,size=0;
    for(int j=d;j>=0;j--,coeff=right(coeff)) {
        tick();
        E t=left(coeff);
        double c=numeric(reverse?right(t):left(t),0,0);
        if(!isfinite(c)) return -1;
        double r=1.0/(j+53),s=0;
        for(int k=52;k>0;k--) {
            double t=(x*r-y*s)/k;
            s=-(x*s+y*r)/k;
            r=1.0/(k+j)-t;
        }
        double scale=width/(j+1);
        u=c*r+u*scale;
        v=c*s+v*scale;
        size=fabs(c)/(j+1)+size*fabs(scale);
    }
    double phase=-lo*z.y,m=L*exp(-lo*z.x);
    double c=m*cos(phase),s=m*sin(phase);
    if(!(size<=1e6*(1+hypot(u,v)))) return -1;
    *out=(CasRoot){c*u-s*v,s*u+c*v};
    return isfinite(out->x) && isfinite(out->y)?1:-1;
}

/* Expand sin(a*t)^n before integrating, after extracting (a*t)^n.
   B[j,k] = [x^(j+2k)] sinh(x)^j * (j+2k)!/j!. Differentiating
   twice gives B[j,k]=j^2 B[j,k-1]+B[j-2,k]. Store just one column
   divided by n^(2k), so the series ratio tends to |n*a/z|^2.
   Return 1 for a stable numerical value, 0 to use the closed form,
   2 to check its condition number, -1 when neither is reliable. */
int cas_ray_series(E info,CasRoot z,double a,CasRoot *out) {
    E spec=right(info);
    int order=num(right(spec)),n=order>0?order:order?1:2;
    if(!isfinite(a) || !isfinite(z.x) || !isfinite(z.y)) return -1;
    if(order==-6 || order==-7) {
        if(z.y) return 0;
        extern double cas_sinc623(double,double,double,bool);
        out->x=cas_sinc623(z.x,a,numeric(left(spec),0,0),order==-7);
        out->y=0;
        return isfinite(out->x)?1:-1;
    }
    if(order==-5) {
        /* [sin(wt)/w-t cos(wt)]/(2w^2), also for w^2<0.
           Evaluate its regular series near the double-root limit. */
        double t=z.x,d=a*t*t;
        if(z.y || fabs(d)>1) return 0;
        double y=1;
        for(int j=9;j>=1;j--) y=1-d*y/(2*j*(2*j+3));
        *out=(CasRoot){t*t*t*y/6,0};
        return isfinite(out->x)?1:-1;
    }
    if(order==-4) {
        if(z.y) return 0;
        *out=(CasRoot){z.x?-expm1(-a*z.x)/z.x:a,0};
        return isfinite(out->x)?1:-1;
    }
    if(order==-3) return finite_moments(left(spec),z,a,out);
    if(!a) { *out=(CasRoot){0,0}; return 1; }
    if(!order) a*=.5;
    double R=hypot(z.x,z.y),rho=R?fabs(a)*n/R:INFINITY;
    if(z.x<0) return -1;
    if(!R || rho>=.8) return n>6?2:0;
    double alpha=scalar(left(spec))+n;
    if(n>68 || alpha>160 || alpha<=0) return -1;
    int saved=scratch_mark(),m=(n+1)/2;
    double *c=scratch(m*sizeof(*c));
    for(int i=0;i<m;i++) c[i]=1;
    double u=z.x/R,v=-z.y/R;
    double sign=order<0?1:-1,r2=rho*rho;
    double re=sign*r2*(u*u-v*v),im=sign*r2*2*u*v;
    double x=1,y=0,sx=1,sy=0,size=1;
    bool ok=false;
    for(int j=1;j<=224;j++) {
        tick();
        double last=0;
        for(int i=0;i<m;i++) {
            double d=(2*i+2-n%2)/(double)n;
            last=c[i]=d*d*c[i]+last;
        }
        double ratio=((alpha+2*j-2)/(n+2*j-1))*((alpha+2*j-1)/(n+2*j));
        double tmp=ratio*(x*re-y*im);
        y=ratio*(x*im+y*re); x=tmp;
        sx+=x*last; sy+=y*last;
        double term=hypot(x,y)*last;
        size+=term;
        /* The normalized column is a complete homogeneous polynomial
           in m numbers <=1; its next ratio is at most (j+m)/(j+1). */
        double bound=r2*(ratio>1?ratio:1)*(j+m)/(j+1);
        if(bound<1 && term*bound<=1e-16*size*(1-bound)) { ok=true; break; }
    }
    scratch_release(saved);
    if(!ok || !(hypot(sx,sy)>1e-7*size)) return -1;
    double mag=exp(log(tgamma(alpha))+n*log(fabs(a))-alpha*log(R));
    if(a<0 && n%2) mag=-mag;
    if(!order || order==-2) mag*=2;
    double phase=-alpha*atan2(z.y,z.x),co=cos(phase),si=sin(phase);
    out->x=mag*(sx*co-sy*si);
    out->y=mag*(sy*co+sx*si);
    return isfinite(out->x) && isfinite(out->y)?1:-1;
}
static void ray_growth(E r,E b) {
    double g=ray_number(r);
    if(g>0 || (!g && num(b)>0)) fail("FT tail diverges");
}
static E ray_harmonics(E z,E r,E b,E n,bool sine) {
    /* (e^u +/- e^-u)^n. Generate one binomial coefficient at a
       time; a rounded coefficient would spoil endpoint cancellation. */
    int d=num(n);
    E c=one(),y=zero();
    for(int j=0;;j++) {
        tick();
        E m=integer64((int64_t)d-2*(int64_t)j);
        E t=ray_power(cas_sub_mul(z,m,r),b);
        y=binary(sine && j%2?SUB:ADD,y,scale_by(c,t));
        if(j==d) break;
        c=mul(c,rat(d-j,j+1));
        if(op(c)==REAL) return fail("Transform coefficient");
    }
    return divide(y,power(two(sine?imag():one()),n));
}
static E ray_value(const Ray *p,E z,bool ft) {
    E b=p->b,wave=p->wave,a=0,phase=0;
    int k=op(wave);
    bool sine=k==SIN || k==SINH,hyp=k==SINH || k==COSH;
    if(op(b)!=NUM || den(b)==1) return 0;
    if(ft && p->side<0) z=neg(z);
    z=sub(z,p->rate);
    if(k==SUB) {
        E r,t,c,d;
        if(!ray_rate(p,left(wave),&r,&c) || !ray_rate(p,right(wave),&t,&d)) return 0;
        if(r==t && c==d) return zero();
        if(num(b)<0 && c!=d) return 0;
        if(scalar(b)<=-1) return fail(ft?"FT pole":"Laplace diverges");
        if(ft) { ray_growth(add(p->rate,r),b); ray_growth(add(p->rate,t),b); }
        E u=sub(z,r),v=sub(z,t),y;
        if(c==d && b==rat(-1,2)) {
            /* Rationalize the common square-root gap. Coincident
               rates cancel even when both shifted arguments vanish. */
            y=divide(mul(c,sub(t,r)),add(root(u),root(v)));
        } else y=sub(scale_by(c,ray_power(u,b)),scale_by(d,ray_power(v,b)));
        if(c==d && b!=rat(-1,2)) {
            if(!isint(c,1)) y=sub(ray_power(u,b),ray_power(v,b));
            E avg=divide(add(r,t),integer(2)),delta=divide(sub(r,t),integer(2));
            y=ray_note(scale_by(unary(GAMMA_FN,b),y),sub(z,avg),delta,b,-2);
            return scale_by(mul(p->scale,c),piece(node(EQ,r,t),zero(),y));
        }
        if(c==d) y=piece(node(EQ,r,t),zero(),y);
        return scale_by(mul(p->scale,unary(GAMMA_FN,b)),y);
    }
    if(wave) {
        phase=subst(left(wave),p->x,p->h);
        a=diff(left(wave),p->x);
        ray_number(a);
        if(p->side<0) a=neg(a);
    }
    /* Reduce exactly known quarter turns before evaluating differences;
       exp(i*pi) is rounded and should never create a spurious residual. */
    E scale=p->scale;
    if(wave && !hyp && !isint(phase,0)) {
        E cs=unary(COS,phase),sn=unary(SIN,phase);
        if(isint(sn,0) && (isint(cs,1) || (!p->gap && isint(cs,-1)))) {
            if(isint(cs,-1) && (!p->harmonics || num(p->harmonics)%2)) scale=neg(scale);
            phase=zero();
        } else if(!p->gap && !sine && isint(cs,0) && (isint(sn,1) || isint(sn,-1))) {
            if(isint(sn,1) && (!p->harmonics || num(p->harmonics)%2)) scale=neg(scale);
            phase=zero();
            sine=true; k=SIN;
        }
    }
    if(p->harmonics && !isint(phase,0)) return 0;
    int m=0;
    if(wave) {
        E at=unary(k,phase);
        if(p->gap && isint(at,1)) m=2;
        if(!p->gap && isint(at,0)) m=p->harmonics?num(p->harmonics):1;
        if(!m && num(b)<0 && !isfinite(numeric(at,0,0))) return 0;
    }
    if(scalar(b)<=-m) return fail(ft?"FT pole":"Laplace diverges");
    if(ft) ray_growth(hyp?add(p->rate,absolute(a)):p->rate,b);
    E y;
    if(!wave) y=ray_power(z,b);
    else {
        E r=hyp?a:mul(imag(),a),t=hyp?phase:mul(imag(),phase);
        if(p->harmonics) y=ray_harmonics(z,r,b,p->harmonics,sine);
        else {
            E u=scale_by(ex(t),ray_power(sub(z,r),b));
            E v=scale_by(ex(neg(t)),ray_power(add(z,r),b));
            y=divide(binary(sine?SUB:ADD,u,v),integer(2));
            if(k==SIN) y=mul(neg(imag()),y);
            if(p->gap) y=sub(ray_power(z,b),y);
        }
        if(m && isint(phase,0) && (p->gap || p->harmonics || hyp || ft)) {
            y=ray_note(scale_by(unary(GAMMA_FN,b),y),z,a,b,p->gap?0:hyp?-1:m);
            if(!isfinite(numeric(a,0,0))) y=piece(node(EQ,a,zero()),zero(),y);
            return scale_by(scale,y);
        }
        if(m && !isfinite(numeric(a,0,0)))
            y=piece(node(EQ,a,zero()),zero(),y);
    }
    return scale_by(mul(scale,unary(GAMMA_FN,b)),y);
}

/* The reciprocal square-root edge on a finite Laplace window:
   t=u^2 gives erf or erfi according to the shifted rate's sign.
   The zero-rate value is evaluated before either division. */
static E ray_window(const Ray *p,E s,E length) {
    if(p->wave || p->b!=rat(1,2)) return 0;
    E z=sub(p->side<0?neg(s):s,p->rate),v=mul(z,length);
    E pos=mul(root(divide(pi(),z)),unary(ERF_FN,root(v)));
    E negz=mul(root(divide(pi(),neg(z))),unary(ERFI_FN,root(neg(v))));
    E y=piece(node(GT,z,zero()),pos,negz);
    return scale_by(p->scale,piece(node(EQ,z,zero()),two(root(length)),y));
}

static __attribute__((noinline)) E fractional_transform(const Kernel *k,E f,E lo,E hi) {
    bool ft=k->kind==BILATERAL,window=lo && hi;
    if((window && ft) || !fractional(f)) return 0;
    if(!ft && !hi && (op(f)==SQRT || op(f)==DIV)) {
        E r=op(f)==SQRT?f:right(f);
        if(op(r)==SQRT && left(r)==k->x && (r==f || !depends(left(f),k->x)))
            return 0; /* Preserve the shorter elementary forms. */
    }
    int saved=mark();
    E x=k->x,h=lo?lo:hi?hi:ray_center(f,x),y=0;
    if(h && !depends(h,imag())) {
        E z=ft?mul(imag(),k->w):k->w;
        for(int side=hi && !lo?-1:1;side>=-1;side-=2) {
            if(window && side<0) h=hi;
            Ray p={.x=x,.h=h,.scale=one(),.b=one(),.rate=zero(),.side=side};
            bool ok=ray_read(&p,f,false);
            if(window) {
                if(!ok) continue;
                y=ray_window(&p,z,sub(hi,lo));
                break;
            }
            E term=ok?ray_value(&p,z,ft):0;
            if(!term) { y=0; break; }
            y=y?add(y,term):term;
            if(lo || hi) break;
        }
        if(y) return retain_expr(saved,scale_by(ex(neg(mul(h,z))),y));
    }
    rewind_pool(saved);
    return 0;
}

/* Find a circular wave in a product, including numerator factors.
   Recursion always removes a factor or reduces a power. */
/* Expand an exponential polynomial before integrating its individual
   modes. The two spectral coordinates are real exponential growth and
   circular frequency. Split products on independent axes before the
   convolution so their Cartesian product need not be stored. */
typedef struct {
    E x,f[2],scale,gaussian;
    int degree,order,hyp,waves;
    bool mixture,uncertain;
} Harmonic;
static bool collect_tones(Harmonic *p,E f,int n,int depth) {
    if(depth>16 || n>30 || n< -30) return false;
    tick();
    E x=p->x,a=left(f),b=right(f);
    int k=op(f);
    if(f==x) { p->degree+=n; return true; }
    if(!depends(f,x)) {
        if(n<0 && isint(f,0)) return false;
        p->scale=mul(p->scale,cas_pow_int(f,n));
        return true;
    }
    if(k==MUL || k==DIV)
        return collect_tones(p,a,n,depth+1) && collect_tones(p,b,k==DIV?-n:n,depth+1);
    if(k==NEG) {
        if(n%2) p->scale=neg(p->scale);
        return collect_tones(p,a,n,depth+1);
    }
    if(k==POW && op(b)==NUM && den(b)==1 && num(b)>=-30 && num(b)<=30)
        return collect_tones(p,a,n*num(b),depth+1);
    if(n<=0) return false;
    bool hyp=k==SINH || k==COSH;
    int col=hyp || k==EXP;
    if(col || k==SIN || k==COS) {
        if(k==EXP && !p->gaussian && degree(a,x)==2 && !depends(a,imag())) {
            E c=diff(diff(a,x),x);
            if((op(c)!=NUM && op(c)!=REAL) || !scalar(c)) return false;
            p->gaussian=ex(cas_scale(n,a));
            return true;
        }
        if(degree(a,x)!=1) return false;
        E r=diff(a,x),h=subst(a,x,zero());
        if((op(r)!=NUM && op(r)!=REAL) || (op(h)!=NUM && op(h)!=REAL)) return false;
        if(hyp) p->hyp+=n;
        if(k!=EXP) p->waves+=n;
        if(op(h)==REAL && !scalar(h)) h=zero();
        if(isint(h,0) && (k==SIN || k==SINH)) p->order+=n;
        if(!scalar(r) || (!col && op(h)!=NUM)) p->uncertain=true;
        /* Use one canonical form for rational rates: x/2+x/2+x/2
           must coalesce with 3*x/2 before the next convolution. */
        f=node(k,add(mul(r,x),h),0);
    } else if(k==ADD || k==SUB) {
        /* curve_expand only accepts integer powers. Constant
           coefficients and affine phases are verified on the result. */
        p->mixture=true;
        /* Unequal absolute rational phases cannot have equal cosines
           (or hyperbolic cosines). Other sums may cancel at the origin,
           so defer their order test to the full Taylor coefficients. */
        if(k==SUB && (op(a)==COS || op(a)==COSH) && op(a)==op(b) &&
           degree(left(a),x)==1 && degree(left(b),x)==1) {
            E u=subst(left(a),x,zero()),v=subst(left(b),x,zero());
            if(op(u)!=NUM || op(v)!=NUM || same(absolute(u),absolute(v)))
                p->uncertain=true;
        } else p->uncertain=true;
        if(k==SUB) {
            if((op(a)==COS || op(a)==COSH) && isint(b,1) &&
               degree(left(a),x)==1 && isint(subst(left(a),x,zero()),0)) p->order+=2*n;
            if((op(b)==COS || op(b)==COSH) && isint(a,1) &&
               degree(left(b),x)==1 && isint(subst(left(b),x,zero()),0)) p->order+=2*n;
        }
    } else return false;
    E g=n==1?f:node(POW,f,integer(n));
    p->f[col]=p->f[col]?node(MUL,p->f[col],g):g;
    return true;
}

/* The zero of the complete product, not of a single exponential,
   decides whether division by t^d is regular. Up to terms annihilated
   by that zero the integral on a ray is (-1)^d z^(d-1) log(z)/(d-1)!.
   z is in the closed right half-plane. For d>1 the value at z=0 is
   removable; use the continuous boundary values of the argument. */
static E tone_log(E a,E b,int d) {
    E r2=add(sq(a),sq(b)),h=divide(pi(),integer(2));
    E edge=piece(node(LT,b,zero()),neg(h),h);
    E angle=isint(a,0)?edge:piece(node(EQ,a,zero()),edge,unary(ATAN,divide(b,a)));
    E z=add(a,mul(imag(),b));
    E val=add(divide(unary(LOG,r2),integer(2)),mul(imag(),angle));
    if(d>1) val=piece(node(EQ,r2,zero()),zero(),mul(cas_pow_int(z,d-1),val));
    return d%2?neg(val):val;
}
static E tone_kernel(const Kernel *k,E lo,E hi,Mode m,int n) {
    bool ft=k->kind==BILATERAL;
    E rate=m.v,b=m.u,w=k->w,x=k->x;
    /* Real kernels have conjugate circular modes at each fixed growth
       rate. Project the positive frequency once in the Laplace case. */
    if(!ft && !isint(b,0)) {
        if(op(b)==NUM) {
            if(num(b)<0) return zero();
            m.a=two(m.a);m.b=two(m.b);
        } else if(op(b)==REAL && scalar(b)<0) { b=neg(b);m.b=neg(m.b); }
    }
    E a=ft?neg(rate):sub(w,rate);
    if(ft && (!lo || !hi)) {
        if(op(rate)!=NUM) return 0;
        int r=num(rate);
        if((!hi && r>0) || (!lo && r<0) || (!r && n>=-1))
            return fail("FT tail diverges");
    }
    if(n<0) {
        int d=-n;
        if(ft) {
            E t=sub(w,b);
            E value=hi?tone_log(neg(a),neg(t),d):tone_log(a,t,d);
            if(hi && d%2) value=neg(value);
            return mul(add(m.a,mul(imag(),m.b)),value);
        }
        /* A conjugate pair contributes the real part of each mode.
           Keep a wholly real result on the Laplace axis. */
        E y=zero();
        if(!isint(m.a,0)) y=mul(m.a,spectral_log(a,b,d,0,true));
        if(!isint(m.b,0)) y=sub(y,mul(m.b,spectral_log(a,b,d,1,true)));
        if(d>1 && isint(b,0)) y=piece(node(EQ,a,zero()),zero(),y);
        return y;
    }
    E g=cas_pow_int(x,n);
    if(!ft && !isint(b,0)) {
        E r=zero(),arg=mul(b,x);
        if(!isint(m.a,0)) {
            E v=wave_moment(g,node(COS,arg,0),x,a,lo,hi);
            if(!v) return 0;
            r=mul(m.a,v);
        }
        if(!isint(m.b,0)) {
            E v=wave_moment(g,node(SIN,arg,0),x,a,lo,hi);
            if(!v) return 0;
            r=cas_sub_mul(r,m.b,v);
        }
        return r;
    }
    E t=ft?sub(w,b):zero();
    E z=ft?add(a,mul(imag(),t)):a;
    E value=weighted(g,x,z,lo,hi);
    if(lo && hi && (!ft || isint(rate,0))) {
        E d=integer(n+1),area=divide(sub(power(hi,d),power(lo,d)),d);
        value=piece(node(EQ,ft?t:z,zero()),area,value);
    }
    E amp=ft?add(m.a,mul(imag(),m.b)):m.a;
    return scale_by(amp,value);
}
static Mode cross_tones(Series **s,int i) {
    Mode unit={zero(),zero(),one(),zero()};
    Mode a=s[0]?s[0]->t[i%s[0]->n]:unit;
    Mode b=s[1]?s[1]->t[i/(s[0]?s[0]->n:1)]:unit;
    Mode m={add(a.v,b.v),add(a.u,b.u),sub(mul(a.a,b.a),mul(a.b,b.b)),
        add(mul(a.a,b.b),mul(a.b,b.a))};
    return m;
}
static E tone_sum(const Kernel *k,Harmonic *p,E lo,E hi) {
    int n=p->degree;
    bool ft=k->kind==BILATERAL;
    if(n< -24 || n>12) return 0;
    if(p->gaussian) {
        if(lo || hi || n<0 || (!p->mixture && !p->hyp)) return 0;
    } else if(!lo && !hi) {
        /* A single real exponential cannot damp both hyperbolic tails.
           Only assert growth for a nonzero product, never a sum. */
        if(p->hyp && !p->mixture && !p->uncertain &&
           ((op(p->scale)==NUM && !isint(p->scale,0)) || p->scale==imag()))
            return fail("FT tail diverges");
        return 0;
    } else if(n>=0 && !p->mixture &&
       (!p->hyp || (p->waves<2 && !(n && ft) && p->scale==one()))) return 0;
    if(n<0 && (!isint(lo,0) || hi) && (!ft || lo || !isint(hi,0))) return 0;
    if(n+p->order<0 && (p->waves || p->mixture) && !p->uncertain &&
       op(p->scale)==NUM && !isint(p->scale,0))
        return fail(ft?"FT pole":"Laplace diverges");
    Series *s[2]={NULL,NULL};
    for(int j=0;j<2;j++) if(p->f[j]) {
        s[j]=curve_expand(p->f[j]);
        if(!s[j]) return 0;
        for(int i=0;i<s[j]->n;i++) {
            Mode *m=s[j]->t+i;
            if(degree(m->v,p->x)<0 || degree(m->v,p->x)>1 ||
               degree(m->u,p->x)<0 || degree(m->u,p->x)>1 ||
               op(m->a)!=NUM || op(m->b)!=NUM) return 0;
            E v=subst(m->v,p->x,zero()),u=subst(m->u,p->x,zero());
            m->v=diff(m->v,p->x); m->u=diff(m->u,p->x);
            if((op(m->v)!=NUM && op(m->v)!=REAL) ||
               (op(m->u)!=NUM && op(m->u)!=REAL) ||
               (op(v)!=NUM && op(v)!=REAL) || (op(u)!=NUM && op(u)!=REAL)) return 0;
            if(!isint(u,0) || !isint(v,0)) {
                E a=mul(ex(v),unary(COS,u)),b=mul(ex(v),unary(SIN,u));
                E c=sub(mul(a,m->a),mul(b,m->b));
                m->b=add(mul(a,m->b),mul(b,m->a)); m->a=c;
            }
        }
    }
    if(!s[0] && !s[1]) return 0;
    int count=(s[0]?s[0]->n:1)*(s[1]?s[1]->n:1);
    if(count>128) return 0;
    /* For sums whose cancellation is not apparent from the factors,
       check the Taylor coefficients of the entire spectrum over Q(i). */
    if(n+p->order<0) {
        int start=mark();
        for(int j=p->order;j< -n;j++) {
            E v=zero();
            for(int i=0;i<count;i++) {
                Mode m=cross_tones(s,i);
                if(op(m.a)!=NUM || op(m.b)!=NUM || op(m.v)!=NUM || op(m.u)!=NUM) return 0;
                for(int t=0;t<j;t++) {
                    E re=sub(mul(m.a,m.v),mul(m.b,m.u));
                    m.b=add(mul(m.a,m.u),mul(m.b,m.v));m.a=re;
                    if(op(m.a)!=NUM || op(m.b)!=NUM) return 0;
                }
                v=add(v,m.a);
                if(op(v)!=NUM) return 0;
            }
            if(!isint(v,0)) {
                if(op(p->scale)!=NUM || isint(p->scale,0)) return 0;
                return fail(ft?"FT pole":"Laplace diverges");
            }
            rewind_pool(start);
        }
    }
    E sum[8]={0};
    for(int i=0;i<count;i++) {
        tick();
        Mode m=cross_tones(s,i);
        E y;
        if(p->gaussian) {
            /* exp((v+i*u)*x) shifts the Fourier argument to w-u+i*v.
               A negative quadratic dominates every linear rate. */
            E w=add(sub(k->w,m.u),mul(imag(),m.v));
            E amp=add(m.a,mul(imag(),m.b));
            y=scale_by(amp,fourier_moment(p->gaussian,p->x,w,n));
        } else y=tone_kernel(k,lo,hi,m,n);
        if(!y) return 0;
        int j=0;
        while(sum[j]) { y=add(sum[j],y);sum[j++]=0; }
        sum[j]=y;
    }
    E value=zero();
    for(int i=0;i<8;i++) if(sum[i]) value=add(sum[i],value);
    if(n<0) value=divide(value,unary(FACT,integer(-n-1)));
    return scale_by(p->scale,value);
}
static __attribute__((noinline)) E tone_product(const Kernel *k,E f,E lo,E hi) {
    if((op(f)!=MUL && op(f)!=POW && op(f)!=DIV) ||
       (!lo && !hi && !contains_kind(f,EXP) && !contains_kind(f,SINH) &&
        !contains_kind(f,COSH))) return 0;
    int saved=mark(),mem=scratch_mark();
    Harmonic p={.x=k->x,.scale=one()};
    E value=collect_tones(&p,f,1,0)?tone_sum(k,&p,lo,hi):0;
    scratch_release(mem);
    return retain_expr(saved,value);
}

static E take_wave(E f,E x,E *out)
{
    int k=op(f);
    if(k==MUL || k==DIV) {
        E a=take_wave(left(f),x,out);
        if(a) return binary(k,a,right(f));
        if(k==MUL && (a=take_wave(right(f),x,out))) return mul(left(f),a);
        return 0;
    }
    E u=f;
    if(k==POW && op(right(f))==NUM && den(right(f))==1 && num(right(f))>1) u=left(f);
    if((op(u)!=SIN && op(u)!=COS) || degree(left(u),x)!=1) return 0;
    *out=f;
    return one();
}
static E harmonics(const Kernel *k,E f,E lo,E hi)
{
    E a,b,x=k->x;
    /* Prefer modulation of the other factor as a whole, in particular
       when it is a sinc whose numerator cancels a removable pole. */
    if(k->kind==BILATERAL && op(f)==MUL &&
       (op(left(f))==SIN || op(left(f))==COS ||
        op(right(f))==SIN || op(right(f))==COS)) return 0;
    /* A cosine in a quotient modulates the entire remaining
       cardinal product. Expanding sin^m first destroys its zero. */
    if(k->kind==BILATERAL && !lo && !hi && op(f)==DIV && op(left(f))==MUL) {
        E t=left(left(f)),u=right(left(f));
        /* Only one sine has to remove a simple pole. Keep that
           numerator attached to its denominator during modulation. */
        if((op(t)==SIN || op(u)==SIN) && degree(right(f),x)==1) {
            E slope=diff(right(f),x);
            if(!isint(slope,0)) {
                E h=neg(divide(subst(right(f),x,zero()),slope));
                for(int j=0;j<2;j++) {
                    E wave=j?u:t,other=j?t:u;
                    if(op(wave)!=SIN || (op(other)!=SIN && op(other)!=COS)) continue;
                    E r=cas_pi_turns(subst(left(wave),x,h));
                    if(r && isint(r,0) && op(other)==COS && isint(subst(left(other),x,h),0)) continue;
                    if(r && cas_exact_den(r)==1)
                        return modulate(k,other,divide(wave,right(f)),lo,hi);
                }
            }
        }
        if(op(u)==COS) { E swap=t; t=u; u=swap; }
        if(op(t)==COS && degree(left(t),x)==1 &&
           !depends(left(t),imag()) && op(u)==POW && op(left(u))==SIN)
            return modulate(k,t,divide(u,right(f)),lo,hi);
    }
    E p=take_wave(f,x,&a);
    if(!p) return 0;
    if(op(a)==POW) {
        int n=num(right(a)),sine=op(left(a))==SIN;
        E phase=left(left(a)),c=one(),y=zero();
        for(int j=0;j<=n/2;j++) {
            tick();
            int m=n-2*j;
            E coeff=m?two(c):c;
            if(op(coeff)==REAL) return fail("Transform coefficient");
            E w=unary(sine && n%2?SIN:COS,cas_scale(m,phase));
            E term=scale_by(coeff,integral(k,mul(p,w),lo,hi));
            y=binary(sine && ((n/2-j)%2)?SUB:ADD,y,term);
            if(m>1) c=mul(c,rat(n-j,j+1));
        }
        return divide(y,power(integer(2),integer(n)));
    }
    E r=take_wave(p,x,&b);
    if(r) {
        if(op(b)==POW) return harmonics(k,mul(b,mul(a,r)),lo,hi);
        if(op(a)==COS && op(b)==SIN) { E t=a; a=b; b=t; }
        int trig=op(a)==op(b)?COS:SIN;
        E u=unary(trig,sub(left(a),left(b))),v=unary(trig,add(left(a),left(b)));
        E l=integral(k,mul(r,u),lo,hi),q=integral(k,mul(r,v),lo,hi);
        return divide(binary(op(b)==SIN?SUB:ADD,l,q),integer(2));
    }
    if(k->kind==BILATERAL && !isint(p,1)) return modulate(k,a,p,lo,hi);
    return 0;
}
/* A complex rate multiplying |m*x+c| has opposite frequencies on the
   two sides of its knot. Split the original integrand, so the same cut
   also applies to translated polynomial weights and delayed signals. */
static bool split_rate721(E f)
{
    E q=exp_arg(f);
    if(q) return depends(q,imag()) && contains_kind(q,ABS) && !modulation(q);
    return (op(f)==MUL || op(f)==DIV) &&
        (split_rate721(left(f)) || split_rate721(right(f)));
}

/* At endpoint h, p(x)*exp((r+i*b)*x+c) has one pole per nonzero
   derivative of p at h. Keep the phase separate so the inverse transform
   sees the translated repeated poles, including on a left ray. */
static E polynomial_ray721(E p,int d,E q,E x,E w,E h,bool right_side)
{
    E b,r=growth721(diff(q,x),&b);
    E growth=right_side?r:neg(r);
    double sign=ray_number(growth);
    if(!sign && !isint(growth,0) && op(growth)!=REAL) {
        sign=cas_strict_sign(growth);
        if(!sign) return fail("Need real decay");
    }
    if(sign>=0) return fail("FT tail diverges");
    if(d>64) return fail("Transform degree");
    E z=sub(mul(imag(),sub(w,b)),r);
    E value=zero();
    if(d && isint(h,0) && moment(p,x)==d)
        value=divide(unary(FACT,integer(d)),cas_pow_int(z,d+1));
    else for(int j=0;j<=d;j++) {
        tick();
        E c=subst(p,x,h);
        if(!isint(c,0)) value=add(value,divide(c,cas_pow_int(z,j+1)));
        if(j<d) p=diff(p,x);
    }
    E scale=mul(ex(subst(q,x,h)),cis(neg(mul(w,h))));
    value=scale_by(scale,right_side?value:neg(value));
    return isfinite(sign)?value:piece(node(LT,growth,zero()),value,node(DIVERGES,0,0));
}

static __attribute__((noinline)) E mixed_ray721(const Kernel *k,E f,E lo,E hi)
{
    E x=k->x,w=k->w;
    if(split_rate721(f)) {
        E result=resolve_cut(k,f,lo,hi,true);
        if(result) return result;
    }
    if(!lo && !hi) return 0;
    E q,p=strip_exp(f,x,&q);
    if(!p && op(f)==DIV) {
        p=strip_exp(left(f),x,&q);
        if(p) p=divide(p,right(f));
    }
    if(!p) return 0;
    E rate=diff(q,x),h=lo?lo:hi;
    bool mixed=depends(rate,imag());
    int d=degree(p,x);
    if(!lo || !hi) {
        if(d>=0 && mixed) return polynomial_ray721(p,d,q,x,w,h,lo!=0);
        /* A complex wave has two rates with different real parts.
           Both must decay. A check on the carrier alone is insufficient. */
        for(int j=0;j<(op(p)==MUL?2:1);j++) {
            E wave=op(p)==MUL?(j?right(p):left(p)):p;
            E poly=op(p)==MUL?(j?left(p):right(p)):one();
            int t=op(wave);
            if(t!=SIN && t!=COS && t!=SINH && t!=COSH) continue;
            E u=left(wave);
            if(!mixed && !depends(u,imag())) continue;
            int deg=degree(poly,x);
            if(deg<0 || degree(u,x)!=1) continue;
            if(t==SIN || t==COS) u=mul(imag(),u);
            E a=polynomial_ray721(poly,deg,add(q,u),x,w,h,lo!=0);
            E b=polynomial_ray721(poly,deg,sub(q,u),x,w,h,lo!=0);
            E value=binary(t==SIN || t==SINH?SUB:ADD,a,b);
            return divide(t==SIN?mul(neg(imag()),value):value,integer(2));
        }
    }
    if(!mixed) return 0;
    E b,r=growth721(rate,&b);
    E real=mul(p,ex(mul(r,x)));
    E value=integral(k,real,lo,hi);
    return scale_by(ex(subst(q,x,zero())),subst(value,w,sub(w,b)));
}

/* The driver for a periodic Dirac train has already separated its
   smooth weight. Remove a modulation before transforming the remaining
   product so the same frequency shifts apply as for ordinary functions. */
E cas_modulated_train(E train,E weight,E x,E w)
{
    Kernel k={.kind=BILATERAL,.x=x,.w=w};
    E a,b,g=tone(weight,x,&a,&b);
    if(g) {
        E y=integral(&k,mul(g,train),0,0);
        return scale_by(b,subst(y,w,sub(w,a)));
    }
    g=take_wave(weight,x,&a);
    if(g) {
        if(op(a)!=POW) return modulate(&k,a,mul(g,train),0,0);
        E y=harmonics(&k,mul(weight,train),0,0);
        if(y) return y;
    }
    return fail("Delta weight");
}

/* Split P/Q, not the individual exponentials of the numerator.  At
   every real pole the intact wave must cancel the whole principal
   part. Only then may we sum its translated cardinal transforms. */
static __attribute__((noinline)) E multipole725(const Kernel *k,E f)
{
    E x=k->x,w=k->w;
    int power_n=1;
    if(op(f)==POW && op(right(f))==NUM && den(right(f))==1) {
        power_n=num(right(f));
        if(power_n<1 || power_n>6) return 0;
        f=left(f);
    }
    if(op(f)!=DIV) return 0;
    E wave=left(f),q=right(f),p=one();
    if(op(wave)==DIV && degree(right(wave),x)>0) {
        q=mul(q,right(wave));
        wave=left(wave);
    }
    if(!contains_kind(wave,SIN) && !contains_kind(wave,COS)) return 0;
    if(op(wave)==MUL) {
        if(degree(left(wave),x)>=0) { p=left(wave); wave=right(wave); }
        else if(degree(right(wave),x)>=0) { p=right(wave); wave=left(wave); }
    }
    int n=degree(q,x);
    if(n<2 || n>12/power_n) return 0;
    /* Reduce 1 +/- cos and cosine powers to the sine lattice. */
    if((op(wave)==ADD || op(wave)==SUB) && isint(left(wave),1) &&
       op(right(wave))==COS) {
        E t=divide(left(right(wave)),integer(2));
        if(op(wave)==ADD) t=add(t,divide(pi(),integer(2)));
        wave=sq(unary(SIN,t));
        p=two(p);
    }
    wave=cas_pow_int(wave,power_n);
    if(op(wave)==POW && op(left(wave))==COS)
        wave=power(unary(SIN,add(left(left(wave)),divide(pi(),integer(2)))),right(wave));
    bool simple=op(wave)==SIN || op(wave)==COS;
    E arg=left(wave),rate=0,guard=zero(),radius=0,center=zero();
    if(simple) {
        if(degree(arg,x)!=1 || depends(arg,imag())) return 0;
        rate=diff(arg,x);
        if(isint(rate,0)) return 0;
    }
    QFrac v;
    /* In (x-h)^2-r^2 keep the two real poles symbolic. Their
       coalescence at r=0 cannot be removed by a single sine. */
    if(simple && isint(p,1) && op(q)==SUB && op(left(q))==POW &&
       isint(right(left(q)),2) && !depends(right(q),x) &&
       isint(diff(left(left(q)),x),1) && !depends(q,imag()) &&
       (contains_kind(right(q),VAR) ||
           contains_kind(subst(left(left(q)),x,zero()),VAR))) {
        center=neg(subst(left(left(q)),x,zero()));
        E u=right(q);
        radius=op(u)==POW && isint(right(u),2)?left(u):
               op(u)==NUM && num(u)>0?unary(SQRT,u):0;
        if(!radius || isint(radius,0)) return 0;
    } else if(!qf_read(cas_pow_int(divide(p,q),power_n),x,&v) ||
              v.q.d<2 || v.p.d>=v.q.d) return 0;
    E sum=zero(),sines=zero();
    bool jump=!radius && v.p.d+1==v.q.d;
    for(int i=0;radius?i<2:v.q.d;i++) {
        tick();
        QPoly d;
        int order=0;
        E h,div;
        if(radius) {
            h=i?radius:neg(radius);
            div=two(radius);
            order=1;
        } else {
            if(!divisor(&v.q,&d) || d.d!=1) return 0;
            h=neg(d.c[0]);
            while(qp_div(&v.q,&v.q,&d)) order++;
            if(!order || (simple && order>1)) return 0;
            div=qp_expr(&v.q,h);
            if(op(div)!=NUM || isint(div,0)) return 0;
        }
        for(int j=order;j;j--) {
            E c=divide(radius?one():qp_expr(&v.p,h),div);
            if(radius && !i) c=neg(c);
            if(!radius && (op(c)!=NUM || !qp_addmul(&v.p,&v.q,0,neg(c)) ||
                          !qp_div(&v.p,&v.p,&d))) return 0;
            if(isint(c,0)) continue;
            E y;
            if(simple) {
                E b=radius?add(subst(arg,x,center),mul(rate,h)):subst(arg,x,h);
                E turns=cas_pi_turns(b);
                if(turns && op(wave)==COS) turns=add(turns,rat(1,2));
                if(turns && cas_exact_den(turns)==1) {
                    if(num(turns)%2) c=neg(c);
                } else if(contains_kind(b,VAR)) {
                    guard=add(guard,sq(unary(op(wave),b)));
                    c=mul(c,op(wave)==SIN?unary(COS,b):neg(unary(SIN,b)));
                } else return 0;
                bool minus=radius?!i:num(h)<0;
                E z=mul(w,minus?neg(h):h);
                y=unary(COS,z);
                sines=cas_add_mul(sines,minus?c:neg(c),unary(SIN,z));
            } else {
                y=cardinal(k,divide(wave,cas_pow_int(sub(x,h),j)),0,0);
                if(!y) return 0;
            }
            sum=add(sum,mul(c,y));
        }
    }
    if(!radius && !qp_zero(&v.p)) return 0;
    if(!simple) return sum;
    sum=cas_add_mul(sum,imag(),sines);
    if(!isint(center,0)) sum=mul(cis(neg(mul(w,center))),sum);
    int sign=cas_strict_sign(rate);
    E a=absolute(w),b=sign?(sign<0?neg(rate):rate):absolute(rate);
    sum=mul(pi(),sum);
    if(sign<0) sum=neg(sum);
    if(!sign) sum=piece(node(LT,rate,zero()),neg(sum),sum);
    E edge=jump?piece(node(EQ,a,b),divide(sum,integer(2)),zero()):zero();
    sum=piece(node(LT,a,b),sum,edge);
    if(!sign && jump) sum=piece(node(EQ,rate,zero()),zero(),sum);
    if(!isint(guard,0)) sum=piece(node(EQ,guard,zero()),sum,node(DIVERGES,0,0));
    if(radius && contains_kind(radius,VAR))
        sum=piece(node(EQ,radius,zero()),node(DIVERGES,0,0),sum);
    if(!sign && radius && op(wave)==SIN && isint(subst(arg,x,zero()),0) &&
       op(radius)==VAR && degree(rate,radius)>=0) sum=piece(node(EQ,rate,zero()),zero(),sum);
    return sum;
}
#endif

static E continuous(const Kernel *k,E f,E lo,E hi)
{
    E x=k->x, w=k->w;
    bool ft=k->kind==BILATERAL;
    E q=exp_arg(f);
#ifdef CAS_GIII
    /* Translate a right-hand tail once, before applying the ordinary
       rules at the origin. This also checks integrability at the cut. */
    if(!ft && !hi && !isint(lo,0) && degree(f,x)<0) {
        E shifted=subst(f,x,add(x,lo));
        return scale_by(ex(neg(mul(w,lo))),integral(k,shifted,zero(),0));
    }
    if(!ft || (lo && hi)) {
        E y=cardinal(k,f,lo,hi);
        if(y) return y;
    }
    if(!hi && (ft?!lo:isint(lo,0))) {
        E value=sinc_integral(f,x,w,!ft);
        if(value) return value;
        if(!ft && (op(f)==MUL || op(f)==DIV)) {
            int base=mark();
            E wave=cas_wave_laplace(f,x,w);
            if(wave) return retain_expr(base,wave);
            rewind_pool(base);
        }
        if(!ft && (op(f)==DIV || op(f)==MUL || op(f)==POW || op(f)==SQRT)) {
            extern E cas_laplace623(E,E,E);
            CasCheckpoint saved=cas_checkpoint();
            value=cas_laplace623(f,x,w);
            scratch_release(saved.mem);
            if(value) return retain_expr(saved.pool,value);
            rewind_pool(saved.pool);
        }
        value=ft?cauchy_power(f,x,w):laplace_rule(f,x,w);
        if(value) return value;
    }
    if(ft) {
        E a,b,r=tone(f,x,&a,&b);
        if(r) return scale_by(b,subst(integral(k,r,lo,hi),w,sub(w,a)));
        if(depends(f,imag()) && (contains_kind(f,EXP) || contains_kind(f,EULER))) {
            E mixed=mixed_ray721(k,f,lo,hi);
            if(mixed) return mixed;
        }
        if(!lo && !hi) {
            E v=shifted_sinc(f,x,w);
            if(v) return v;
            v=cardinal(k,f,lo,hi);
            if(v) return v;
            int saved=mark();
            v=multipole725(k,f);
            if(v) return retain_expr(saved,v);
            rewind_pool(saved);
            if(op(f)==DIV && op(left(f))==MUL) {
                E a=left(left(f)),b=right(left(f));
                if((op(a)==SIN || op(a)==COS) && (op(b)==SIN || op(b)==COS))
                    for(int j=0;j<2;j++) {
                        E u=divide(j?a:b,right(f));
                        E g=multipole725(k,u);
                        E t=j?b:a;
                        /* A conditional cancellation by one factor does
                           not exclude cancellation by the other one. */
                        if(g && !contains_kind(g,DIVERGES) && degree(left(t),x)==1) {
                            E rate=diff(left(t),x);
                            if(depends(rate,imag())) return fail("Need real scale");
                            ray_number(rate);
                            E y=modulated(k,t,rate,subst(left(t),x,zero()),g);
                            return retain_expr(saved,y);
                        }
                        rewind_pool(saved);
                    }
            }
            v=sech_transform(f,x,w);
            if(v) return v;
            if(op(f)==DIV) {
                v=cauchy_numerator(left(f),right(f),x,w);
                if(v) return v;
            }
            if(op(f)==MUL) for(int j=0;j<2;j++) {
                E p=j?right(f):left(f),g=j?left(f):right(f);
                if(op(g)==DIV && !depends(left(g),x)) {
                    v=cauchy_numerator(p,right(g),x,w);
                    if(v) return scale_by(left(g),v);
                }
                if(!moment(p,x) || (exp_arg(g) && degree(exp_arg(g),x)!=2)) {
                    v=centered(p,g,x,w);
                    if(v) return v;
                }
            }
        }
    }
    E ray=fractional_transform(k,f,lo,hi);
    if(ray) return ray;
    if(!hi && (ft?!lo:isint(lo,0))) {
        E value=try_rational(f,x,w,ft);
        if(value) return value;
        if(!ft && op(f)==DIV) {
            E arg,other=strip_exp(left(f),x,&arg);
            if(other) {
                E y=try_rational(divide(other,right(f)),x,sub(w,diff(arg,x)),false);
                if(y) return scale_by(ex(subst(arg,x,zero())),y);
            }
        }
    }
    E mixed=tone_product(k,f,lo,hi);
    if(mixed) return mixed;
    if(op(f)==POW || op(f)==MUL || (ft && op(f)==DIV)) {
        E v=harmonics(k,f,lo,hi);
        if(v) return v;
    }
    if(ft && op(f)==MUL && (op(left(f))==MUL || op(right(f))==MUL)) {
        E a,b,u=strip_exp(f,x,&a);
        E v=u?strip_exp(u,x,&b):0;
        if(v) return integral(k,mul(v,ex(add(a,b))),lo,hi);
        /* The forward Gaussian moment generally has the constant,
           Gaussian and polynomial in different factors. */
        if(!lo && !hi) {
            u=take_exp_degree(f,x,&a,2);
            if(!u && contains_kind(f,ABS)) u=take_exp_degree(f,x,&a,-1);
            if(u && (v=centered(u,ex(a),x,w))) return v;
        }
    }
    if(!ft && op(f)==MUL && (op(left(f))==MUL || op(right(f))==MUL)) {
        E arg=0,other=strip_exp(f,x,&arg);
        if(other) {
            E r=integral(k,other,lo,hi);
            return scale_by(ex(subst(arg,x,zero())),subst(r,w,sub(w,diff(arg,x))));
        }
    }
#endif
    if(op(f)==MUL) {
        E a=left(f), b=right(f);
        if(exp_arg(a) && exp_arg(b))
            return integral(k,ex(add(exp_arg(a),exp_arg(b))),lo,hi);
        if(ft) {
            E r=modulate(k,a,b,lo,hi);
            if(!r) r=modulate(k,b,a,lo,hi);
            if(r) return r;
        }
        int n=moment(a,x);
        if(!n) { b=a; n=moment(right(f),x); }
        if(n && (!lo || !hi) && !(exp_arg(b) && degree(exp_arg(b),x)==1)) {
#ifdef CAS_GIII
            if(ft && !lo && !hi) {
                E direct=fourier_moment(b,x,w,n);
                if(direct) return direct;
                if(sinc_integral(b,x,w,false)) return fail("FT tail diverges");
                if(op(b)==DIV && !depends(left(b),x)) {
                    int d=degree(right(b),x);
                    if(d>0 && n>=d-1) return fail("FT tail diverges");
                }
                if(op(b)==POW && op(right(b))==NUM && den(right(b))==1 &&
                   num(right(b))<0 && degree(left(b),x)==2 &&
                   n>=-2*(int64_t)num(right(b))-1) return fail("FT tail diverges");
            }
            if(!ft && isint(lo,0) && !hi) {
                E direct=laplace_moment(b,x,w,n);
                if(direct) return direct;
            }
            /* Differentiate only after separating knots. A finite
               interval can have a removable pole at DC: differentiating
               the constant value of that branch loses its moment. */
            E y=resolve_cut(k,f,lo,hi,true);
            if(y) return y;
#endif
            /* X(t^n*g(t)) = i^n F^(n) or (-1)^n L^(n). */
            E value=integral(k,b,lo,hi);
            for(int i=0;i<n;i++) {
#ifdef CAS_GIII
                tick();
                if(isint(value,0)) break;
#endif
                value=diff(value,w);
            }
            E scale=ft ? power(imag(),integer(n)) : integer(n%2 ? -1 : 1);
            return scale_by(scale,value);
        }
    }
    if(!lo && !hi) {
        if(q) {
            E r=decay(q,x,w);
            if(r) return r;
            if(degree(q,x)==2) return quadratic(q,x,w,true);
        }
        if(op(f)==DIV && !depends(left(f),x) && degree(right(f),x)==2)
            return mul(left(f),quadratic(right(f),x,w,false));
        if(op(f)==POW && isint(right(f),-1) && degree(left(f),x)==2)
            return quadratic(left(f),x,w,false);
#ifdef CAS_GIII
        E y=resolve_cut(k,f,lo,hi,true);
        if(y) return y;
#endif
        return fail("No convergent FT");
    }
#ifdef CAS_GIII
    E folded=resolve_cut(k,f,lo,hi,true);
    if(folded) return folded;
#endif
    if(!ft && isint(lo,0) && !hi) {
        if(op(f)==SQRT && same(left(f),x))
            return divide(unary(SQRT,pi()),mul(integer(2),power(w,rat(3,2))));
        if(op(f)==DIV && op(right(f))==SQRT && same(left(right(f)),x) &&
           !depends(left(f),x)) return mul(left(f),unary(SQRT,divide(pi(),w)));
        if(op(f)==POW && same(left(f),x) && op(right(f))==NUM &&
           den(right(f))==1 && num(right(f))>=0
#ifndef CAS_GIII
           && num(right(f))<=170
#endif
           )
            return divide(unary(FACT,right(f)),power(w,add(right(f),integer(1))));
    }
    if(ft && lo && hi && !depends(f,x)) {
        E center=divide(add(lo,hi),integer(2));
        E radius=divide(sub(hi,lo),integer(2));
        E sinc=divide(mul(integer(2),unary(SIN,mul(radius,w))),w);
        E value=mul(cis(neg(mul(center,w))),sinc);
        return mul(f,piece(node(EQ,w,integer(0)),sub(hi,lo),value));
    }
    if(ft && lo && hi && (op(f)==COS || op(f)==SIN)) {
        E r=modulate(k,f,integer(1),lo,hi);
        if(r) return r;
    }

    E envelope=integer(1), rate=integer(0), base=f;
    if(q) base=integer(1);
    else if(op(f)==MUL) {
        if((q=exp_arg(left(f)))) base=right(f);
        else if((q=exp_arg(right(f)))) base=left(f);
    }
    if(q) {
        /* A pair of opposite rates can leave just a constant phase. */
        int d=degree(q,x);
        if(d<0 || d>1) return fail("Need linear exp");
        rate=diff(q,x);
        envelope=ex(subst(q,x,integer(0)));
    }
    if(ft && (!lo || !hi)) {
        if(depends(rate,imag())) return fail("Need real decay");
#ifdef CAS_GIII
        double slope=ray_number(rate);
#else
        double slope=numeric(rate,0,0);
#endif
        double growth=0;
        if(op(base)==SINH || op(base)==COSH) {
            E a=diff(left(base),x);
#ifdef CAS_GIII
            if(depends(a,imag())) {
                E phase;
                a=growth721(a,&phase);
                if(!isfinite(ray_number(a))) return fail("Need real decay");
            }
#endif
            growth=fabs(numeric(a,0,0));
        }
        if((!hi && slope+growth>=0) || (!lo && slope-growth<=0))
            return fail("FT tail diverges");
    }
    E z=sub(ft ? mul(imag(),w) : w,rate);
#ifdef CAS_GIII
    if(lo && hi && (op(base)==SINH || op(base)==COSH) && degree(left(base),x)==1) {
        E t=left(base),u=q?add(q,t):t,v=q?sub(q,t):neg(t);
        E a=integral(k,ex(u),lo,hi),b=integral(k,ex(v),lo,hi);
        return divide(binary(op(base)==SINH?SUB:ADD,a,b),integer(2));
    }
    if(!ft && op(base)==MUL) {
        E a=left(base),b=right(base),r=wave_moment(a,b,x,z,lo,hi);
        if(!r) r=wave_moment(b,a,x,z,lo,hi);
        if(r) return scale_by(envelope,r);
    }
    if(!ft && lo && hi && (op(base)==SIN || op(base)==COS)) {
        E r=wave_moment(one(),base,x,z,lo,hi);
        if(r) return scale_by(envelope,r);
    }
    if(ft && lo && hi && depends(rate,imag())) {
        E a=modulation(rate);
        if(a) return scale_by(envelope,subst(integral(k,base,lo,hi),w,sub(w,a)));
    }
    if(!ft && isint(lo,0) && !hi) {
        if(op(base)==LOG && left(base)==x)
            return scale_by(envelope,neg(divide(add(unary(LOG,z),node(EULERG,0,0)),z)));
        E p=0;
        if(op(base)==POW && left(base)==x && !depends(right(base),x))
            p=right(base);
        if(op(base)==SQRT && left(base)==x) p=rat(1,2);
        if(op(base)==DIV && isint(left(base),1) && op(right(base))==SQRT &&
           left(right(base))==x) p=rat(-1,2);
        if(p) {
            if(numeric(p,0,0)<=-1) return fail("Laplace diverges");
            E order=add(p,integer(1));
            return scale_by(envelope,divide(unary(GAMMA_FN,order),power(z,order)));
        }
        if(q) {
            E sine=sinc_integral(base,x,z,true);
            if(sine) return scale_by(envelope,sine);
            E direct=laplace_rule(base,x,z);
            if(!direct) direct=try_rational(base,x,z,false);
            if(direct) return scale_by(envelope,direct);
            if(op(base)==MUL) {
                E l=left(base),r=right(base);
                int n=moment(l,x);
                if(!n) { n=moment(r,x); r=l; }
                if(n) {
                    E t=laplace_moment(r,x,z,n);
                    if(t) return scale_by(envelope,t);
                }
            }
        }
    }
#endif
    E value=scale_by(envelope,weighted(base,x,z,lo,hi));
#ifdef CAS_GIII
    /* Finite windows are entire in the spectral variable. Integrate
       the polynomial alone at z=0, before evaluating any 1/z terms. */
    if(lo && hi && degree(base,x)>=0) {
        double m=numeric(rate,0,0);
        if(ft && isfinite(m) && m!=0) return value;
        E area=depends(base,x)?definite(base,x,lo,hi):mul(base,sub(hi,lo));
        E dc=scale_by(envelope,area);
        if(ft && !depends(rate,imag())) {
            if(!isint(rate,0)) dc=piece(node(EQ,rate,zero()),dc,value);
            return piece(node(EQ,w,zero()),dc,value);
        }
        return piece(node(EQ,z,zero()),dc,value);
    }
#else
    if(ft && lo && hi && isint(rate,0) && degree(base,x)>=0)
        return piece(node(EQ,w,integer(0)),definite(f,x,lo,hi),value);
#endif
    return value;
}

#ifdef CAS_GIII
/* A compact spline may be given as the sum of several nonintegrable
   delayed ramps. Treat their jumps together before splitting the sum.
   For a zero right tail, f=Σ (left-right)_j [x<c_j], including when
   the cuts are symbolic or out of order. Zero left tail as well means
   the common integration origin can be chosen freely for Fourier. */
typedef struct { E at,weight; } Jump;
enum { MAX_JUMPS=24 };
typedef struct {
    E early,late;
    int n;
    Jump items[MAX_JUMPS];
} Pulse;

static bool regular_weight(E f,E x)
{
    tick();
    if(isint(f,0) || degree(f,x)>=0) return true;
    int k=op(f);
    if(k==NEG) return regular_weight(left(f),x);
    if(k>=ADD && k<=MUL)
        return regular_weight(left(f),x) && regular_weight(right(f),x);
    if(k==DIV && !depends(right(f),x)) return regular_weight(left(f),x);
    if(k==SIN || k==COS || k==SINH || k==COSH || k==EXP)
        return degree(left(f),x)==1;
    return false;
}
static bool collect_jumps(Pulse *p,E f,E x,bool minus)
{
    tick();
    int k=op(f);
    if(k==ADD || k==SUB)
        return collect_jumps(p,left(f),x,minus)
            && collect_jumps(p,right(f),x,minus!=(k==SUB));
    if(k==NEG) return collect_jumps(p,left(f),x,!minus);
    E gate=cut_atom(f,x,false),l=f,r=f;
    if(gate) {
        E cond=left(gate),arms=right(gate);
        if(op(cond)<LT || op(cond)>GE || p->n==MAX_JUMPS) return false;
        E d=sub(left(cond),right(cond));
        if(degree(d,x)!=1 || depends(d,imag())) return false;
        E m=diff(d,x);
        if(op(m)!=NUM || !num(m)) return false;
        E c=divide(neg(subst(d,x,zero())),m);
        if(!ray_variable(c) && !isfinite(numeric(c,0,0))) return false;
        l=cas_guarded_subst(f,gate,left(arms));
        r=cas_guarded_subst(f,gate,right(arms));
        if((op(cond)==LT || op(cond)==LE)!=(num(m)>0)) { E t=l;l=r;r=t; }
        if(!regular_weight(l,x) || !regular_weight(r,x)) return false;
        p->items[p->n++]=(Jump){c,minus?sub(r,l):sub(l,r)};
    }
    int sign=minus?SUB:ADD;
    p->early=binary(sign,p->early,l);
    p->late=binary(sign,p->late,r);
    return true;
}

static bool pulse_symbols(E f,E *xs,int *n)
{
    tick();
    int k=op(f);
    if(k==NUM) return true;
    if(k==VAR) {
        for(int i=0;i<*n;i++) if(xs[i]==f) return true;
        if(*n==QF_DIM) return false;
        xs[(*n)++]=f;
        return true;
    }
    return k>=ADD && k<=NEG && pulse_symbols(left(f),xs,n)
        && (k==NEG || pulse_symbols(right(f),xs,n));
}
static bool tail_zero(E f)
{
    E xs[QF_DIM]; int n=0;
    return isint(f,0) || (pulse_symbols(f,xs,&n) && n && qf_multivariate(f,xs,n)==1);
}

/* Consecutive translated truncated powers with binomial coefficients
   form a compact B-spline. The closed expression avoids subtraction of
   nearly equal endpoint poles and keeps its zero-frequency branch. */
static E spline(const Kernel *k,const Pulse *p)
{
    int n=p->n-1;
    E x=k->x,w=k->w,start=p->items[0].at;
    if(n>9 || degree(p->items[0].weight,x)!=n-1) return 0;
    E h=sub(p->items[1].at,start);
    if(op(h)==SUB && op(left(h))==NEG && op(left(left(h)))==SUB) {
        E a=left(left(h));
        if(left(a)==neg(start)) h=right(a);
    }
    E scale=neg(p->items[0].weight),fac=one();
    for(int j=1;j<n;j++) { scale=diff(scale,x); fac=mul(fac,integer(j)); }
    E c=divide(neg(scale),fac);
    if(!scale || depends(scale,x) || isint(scale,0)) return 0;
    bool lap=k->kind==LAPLACE;
    for(int j=0;j<=n;j++) {
        E a=p->items[j].at;
        if(lap && !(numeric(a,0,0)>=0)) return 0;
        if(j>1 && !tail_zero(sub(a,add(start,cas_scale(j,h))))) return 0;
        E want=mul(c,power(sub(x,a),integer(n-1)));
        if(!tail_zero(sub(p->items[j].weight,want))) return 0;
        c=mul(c,rat(j-n,j+1));
    }
    E r=divide(h,integer(2)),m=add(start,cas_scale(n,r));
    E y;
    if(lap) {
        /* A left-anchored exponential difference stays finite even
           with strong damping. expm1 handles the short interval. */
        bool reverse=numeric(h,0,0)<0;
        E width=reverse?neg(h):h;
        E first=reverse?p->items[n].at:start;
        E u=divide(sub(one(),ex(neg(mul(width,w)))),w);
        u=ray_note(u,w,width,one(),-4);
        y=mul(ex(neg(mul(first,w))),cas_pow_int(u,n));
        if(reverse && (n&1)) y=neg(y);
    } else {
        E v=divide(mul(integer(2),unary(SIN,mul(r,w))),w);
        y=mul(cis(neg(mul(m,w))),cas_pow_int(v,n));
    }
    return scale_by(scale,piece(node(EQ,w,zero()),cas_pow_int(h,n),y));
}

/* Group additive impulses before considering a compact pulse. Otherwise
   a preceding delta can cause its two finite edges to be transformed
   as separate semi-infinite functions, losing the removable pole. */
static void separate_impulses(E f,bool minus,E *pulse,E *point)
{
    tick();
    int k=op(f);
    if(k==ADD || k==SUB) {
        separate_impulses(left(f),minus,pulse,point);
        separate_impulses(right(f),minus!=(k==SUB),pulse,point);
    } else {
        E *p=cas_has_signal(f) && contains_kind(f,DIRAC)?point:pulse;
        *p=binary(minus?SUB:ADD,*p,f);
    }
}

static __attribute__((noinline)) E pulse_sum(const Kernel *k,E f)
{
    int saved=mark();
    Pulse p={.early=zero(),.late=zero()};
    bool lap=k->kind==LAPLACE;
    if(!collect_jumps(&p,f,k->x,false) || p.n<2 ||
       !tail_zero(p.late) || (!lap && !tail_zero(p.early))) {
        rewind_pool(saved);
        return 0;
    }
    int before=mark();
    E compact=spline(k,&p);
    if(compact) return retain_expr(saved,compact);
    rewind_pool(before);
    E value=zero();
    for(int j=0;j<p.n;j++) {
        E c=p.items[j].at,g=p.items[j].weight;
        double t=numeric(c,0,0);
        if(isint(g,0) || isint(c,0) || (lap && t<=0)) continue;
        E y=integral(k,g,zero(),c);
        if(lap && !isfinite(t)) y=piece(node(LE,c,zero()),zero(),y);
        value=add(value,y);
    }
    return retain_expr(saved,value);
}
#endif

static E integral(const Kernel *k,E f,E lo,E hi)
{
    tick();
    E x=k->x, l=left(f), r=right(f);
#ifdef CAS_GIII
    if(cas_has_signal(f)) {
        if(k->kind==SERIES && k->mode)
            f=mul(f,unary(k->mode<0?SIN:COS,mul(k->freq,x)));
        if(k->kind==SERIES) return cas_periodic_integral(f,x,lo,hi);
        return cas_signal_integral(f,x,lo,hi,k->w,k->kind==LAPLACE);
    }
#endif
    if(isint(f,0) || (op(f)==REAL && !scalar(f)) || (lo && hi && same(lo,hi)))
        return integer(0);
    switch(op(f)) {
    case PIECE: return piece_integral(k,f,lo,hi);
    case POW:
        if(isint(r,2) && (op(l)==SIN || op(l)==COS)) {
            E second=unary(COS,mul(integer(2),left(l)));
            E terms=binary(op(l)==SIN ? SUB : ADD,integer(1),second);
            return divide(integral(k,terms,lo,hi),integer(2));
        }
        break;
    case ABS:
#ifdef CAS_GIII
        if(k->kind==LAPLACE && !hi && isint(lo,0) && degree(l,x)==1 &&
           !depends(l,imag()) && ray_variable(l)) {
            E a=diff(l,x),b=subst(l,x,zero());
            if(ray_variable(a)) {
                /* The far tail and the clipped triangle have opposite
                   signs exactly when a*b<0. The zero slope lies in
                   the branch with no division by a. */
                E d=absolute(a),c=mul(absolute(b),k->w);
                E u=divide(add(c,d),sq(k->w));
                if(isint(b,0)) return u;
                E v=two(mul(d,ex(divide(mul(b,k->w),a))));
                return piece(node(LT,mul(a,b),zero()),divide(add(sub(c,d),v),sq(k->w)),u);
            }
        }
        if(degree(l,x)>0 && !depends(l,imag())) {
#else
        if(degree(l,x)==1) {
#endif
            E p=piece(node(LT,l,integer(0)),neg(l),l);
            return piece_integral(k,p,lo,hi);
        }
        break;
    case ADD: case SUB:
#ifdef CAS_GIII
        /* Step differences can cancel at infinity. Do not transform
           either half-line before testing that cancellation. */
        if(!hi && ((k->kind==LAPLACE && isint(lo,0))
           || (k->kind==BILATERAL && !lo && !(op(l)==PIECE && op(r)==PIECE)))
           && contains_kind(f,PIECE)) {
            E y=pulse_sum(k,f);
            if(y) return y;
        }

        if(k->kind==BILATERAL && (!lo || !hi) && (op(l)==PIECE || op(r)==PIECE)) {
            E y=resolve_cut(k,f,lo,hi,false);
            if(y) return y;
        }
        /* Reduce before linearity when slow tails or removable poles
           cancel only in the full rational expression. */
        if(!hi && (k->kind==BILATERAL?!lo:isint(lo,0)) &&
           (op(l)==DIV || op(r)==DIV || op(l)==SUB || op(r)==SUB)) {
            E y=try_rational(f,x,k->w,k->kind==BILATERAL);
            if(y) return y;
        }
#endif
        if(k->kind!=SERIES && degree(f,x)>=0 && lo && !isint(lo,0))
            return continuous(k,f,lo,hi);
        return binary(op(f),integral(k,l,lo,hi),integral(k,r,lo,hi));
    case NEG: return neg(integral(k,l,lo,hi));
    case MUL:
        if(!depends(l,x)) return scale_by(l,integral(k,r,lo,hi));
        if(!depends(r,x)) return scale_by(r,integral(k,l,lo,hi));
#ifdef CAS_GIII
        if(k->kind==LAPLACE && !hi && isint(lo,0) && (op(l)==ABS || op(r)==ABS)) {
            E v=op(l)==ABS?l:r,g=v==l?r:l,q=exp_arg(g);
            if(q && degree(q,x)==1 && degree(left(v),x)==1 &&
               ray_variable(diff(left(v),x))) {
                E y=integral(k,v,lo,hi);
                return scale_by(ex(subst(q,x,zero())),subst(y,k->w,sub(k->w,diff(q,x))));
            }
        }
        if((op(l)==SIN || op(l)==COS) && (op(r)==SIN || op(r)==COS)) {
            if(op(l)==COS && op(r)==SIN) { E t=l; l=r; r=t; }
            int trig=op(l)==op(r)?COS:SIN;
            E p=unary(trig,sub(left(l),left(r)));
            E q=unary(trig,add(left(l),left(r)));
            return divide(integral(k,binary(op(r)==SIN?SUB:ADD,p,q),lo,hi),integer(2));
        }
#endif
        if(op(r)==PIECE) { E t=r; r=l; l=t; }
        if(op(l)==PIECE) {
            E pair=right(l);
            E p=piece(left(l),mul(left(pair),r),mul(right(pair),r));
            return integral(k,p,lo,hi);
        }
        break;
    case DIV:
        if(!depends(r,x)) return divide(integral(k,l,lo,hi),r);
        break;
    }
#ifdef CAS_GIII
    E y=resolve_cut(k,f,lo,hi,false);
    if(y) return y;
#endif
    if(k->kind==SERIES) return series_integral(k,f,lo,hi);
    return continuous(k,f,lo,hi);
}

#ifdef CAS_GIII
/* The public forward integral uses the reflected angular inverse at
   scale 2 pi, except that a constant input has no ordinary FT. */
enum { DIRECT_FT = -1 };
static E spectral_line(E,E,E,int);
#endif
E transforms(const char *name,E *a,int n)
{
    if(!strcmp(name,"dft"))
        return n==1 ? dft(a[0],false) : fail("dft(list)");
    if(!strcmp(name,"fourier"))
        return n==4 ? series(a[0],a[1],a[2],a[3]) : fail("fourier(f,x,L,N)");
    int kind=!strcmp(name,"ft") ? BILATERAL :
             !strcmp(name,"laplace") ? LAPLACE : -1;
    if(kind<0) return 0;
    if(n!=3 || op(a[0])==LIST || op(a[1])!=VAR || op(a[2])!=VAR || same(a[1],a[2]) ||
       depends(a[0],a[2])) return fail("Need f(x),x,w");
    Kernel k={.kind=kind,.x=a[1],.w=a[2]};
#ifdef CAS_GIII
    if((op(a[0])==ADD || op(a[0])==SUB) && cas_has_signal(a[0]) &&
       contains_kind(a[0],DIRAC) && (contains_kind(a[0],STEP) || contains_kind(a[0],PIECE))) {
        E p=zero(),d=zero(),lo=kind==LAPLACE?zero():0;
        separate_impulses(a[0],false,&p,&d);
        if(!isint(p,0) && !isint(d,0))
            return add(integral(&k,p,lo,0),integral(&k,d,lo,0));
    }
#endif

    E f=a[0];
#ifdef CAS_GIII
    if(depends(f,imag()) && !cas_has_signal(f)) {
        /* The unscaled angular transform reflects the inverse pole
           kernel and multiplies it by 2 pi. The public wrapper then
           applies the selected convention once. */
        if(kind==BILATERAL && (op(f)==DIV || op(f)==POW || op(f)==ADD || op(f)==SUB)) {
            int saved=mark();
            E r=0;
            if(op(f)!=ADD && op(f)!=SUB) r=spectral_line(f,k.x,neg(k.w),DIRECT_FT);
            else if(degree(f,k.x)<0) {
                E l=left(f),u=right(f);
                if((op(l)==DIV || op(l)==POW) && (op(u)==DIV || op(u)==POW) &&
                   degree(l,k.x)<0 && degree(u,k.x)<0) r=spectral_line(f,k.x,neg(k.w),DIRECT_FT);
            }
            if(r) return retain_expr(saved,r);
            rewind_pool(saved);
        }
        f=real_phase(f,k.x);
    }
#endif
    return integral(&k,f,kind==LAPLACE ? integer(0) : 0,0);
}

#ifdef CAS_GIII
E cas_idft(E seq) { return dft(seq,true); }

/* In the cycles convention an exact delay h produces a phase
   -2*pi*h*w. Remove one factor of pi while h is still symbolic.
   Rounding the quotient can change the half-value at a jump. */
static E pi_factor721(E v)
{
    tick();
    if(op(v)==PI) return one();
    if(isint(v,0)) return v;
    int k=op(v);
    if(k!=MUL && k!=DIV && k!=NEG && k!=ADD && k!=SUB) return 0;
    E a=left(v),b=right(v),u=pi_factor721(a);
    if(k==NEG) return u?neg(u):0;
    if(k==DIV || (k==MUL && u)) return u?binary(k,u,b):0;
    E t=pi_factor721(b);
    if(k==MUL) return t?mul(a,t):0;
    return u && t?binary(k,u,t):0;
}
static E cycle_shift721(E b)
{
    E turns=pi_factor721(b);
    return turns?divide(turns,integer(2)):divide(b,two(pi()));
}

/* With kernel exp(i*r*w*x), a polynomial times exp(i*b*w)
   represents derivatives of delta(x+b/r). Keep these lines out of
   the ordinary forward-transform convergence tests. */
static E spectral_line(E f,E w,E x,int mode)
{
    tick();
    int k=op(f);
    if(k==PIECE && !depends(left(f),w)) {
        E p=right(f),a=left(p),b=right(p);
        if(op(a)!=DIVERGES) a=spectral_line(a,w,x,mode);
        if(!a) return 0;
        if(op(b)!=DIVERGES) b=spectral_line(b,w,x,mode);
        return b?piece(left(f),a,b):0;
    }
    if(k==NEG) {
        E y=spectral_line(left(f),w,x,mode);
        return y?neg(y):0;
    }
    if(k==MUL && !depends(left(f),w)) {
        E a=spectral_line(right(f),w,x,mode);
        return a?mul(left(f),a):0;
    }
    if(k==ADD || k==SUB) {
        E a=spectral_line(left(f),w,x,mode);
        E b=a?spectral_line(right(f),w,x,mode):0;
        return b?binary(k,a,b):0;
    }
    if(k==DIV && !depends(right(f),w)) {
        E a=spectral_line(left(f),w,x,mode);
        return a?divide(a,right(f)):0;
    }
    if((k==SIN || k==COS) && degree(left(f),w)==1 && !depends(f,imag())) {
        E a=spectral_line(cis(left(f)),w,x,mode);
        E b=spectral_line(cis(neg(left(f))),w,x,mode);
        if(!a || !b) return 0;
        return divide(k==SIN?mul(imag(),sub(b,a)):add(a,b),integer(2));
    }
    E tau=two(pi()),b=zero(),phase=one(),g=tone(f,w,&b,&phase);
    E norm=mode==FT_FORWARD || mode==DIRECT_FT?tau:mode==FT_SYMMETRIC?root(tau):one();
    if(!g) g=f;
    else {
        E h,p,v;
        while((v=tone(g,w,&h,&p))) {
            tick();
            g=v; b=add(b,h); phase=mul(phase,p);
        }
    }
    if(g!=f && mode!=DIRECT_FT && (op(g)==ADD || op(g)==SUB ||
       op(g)==NEG || (op(g)==MUL && !depends(left(g),w)))) {
        E v=spectral_line(g,w,x,mode);
        if(!v) return 0;
        E shift=mode==FT_CYCLES?cycle_shift721(b):b;
        return scale_by(phase,subst(v,x,add(x,shift)));
    }
    /* For a repeated pole C/(a+i*b*w)^n use the causal gamma
       kernel on the half-line where a*t/b is positive. Reflection
       for a<0 contributes (-1)^n. */
    E d=right(g),c=left(g);
    int n=op(g)==DIV;
    if(op(g)==POW && cas_exact_den(d)==1 && num(d)<0 && num(d)>=-65) {
        n=-num(d); d=c; c=one();
    } else if(op(g)==DIV && op(d)==POW && cas_exact_den(right(d))==1 &&
              num(right(d))>0 && num(right(d))<=65) {
        n=num(right(d)); d=left(d);
    }
    if(n && depends(c,w) && degree(d,w)==2 && depends(d,imag())) {
        /* A common linear factor of the numerator and quadratic can
           remove a real pole. Deflate only after an exact zero test and
           only when every denominator copy is cancelled. */
        int m=1;
        E u=c;
        if(op(c)==POW && cas_exact_den(right(c))==1) {
            m=num(right(c)); u=left(c);
        }
        if(m>=n && m<2*n && degree(u,w)==1) {
            E slope=diff(u,w);
            if(isint(slope,0)) return 0;
            E h=neg(divide(subst(u,w,zero()),slope));
            if(isint(subst(d,w,h),0)) {
                E s=diff(d,w),a=divide(diff(s,w),integer(2));
                d=add(mul(a,w),cas_sub_mul(subst(s,w,h),a,h));
                c=mul(cas_pow_int(slope,n),cas_pow_int(u,m-n));
            }
        }
    }
    if(n>=2 && depends(c,w) && degree(d,w)==1 && depends(d,imag())) {
        /* A polynomial shorter than the pole order leaves only ordinary
           tails. Taylor-expand at the pole; polynomial parts are excluded. */
        int order=degree(c,w);
        if(order<1 || order>=n) return 0;
        E slope=diff(d,w),pole=neg(divide(subst(d,w,zero()),slope));
        if(mode==FT_CYCLES) b=cycle_shift721(b);
        E target=add(x,b),y=zero();
        for(int j=0;j<=order;j++) {
            tick();
            E h=subst(c,w,pole);
            if(!isint(h,0)) {
                E r=spectral_line(divide(one(),cas_pow_int(d,n-j)),w,target,mode);
                if(!r) return 0;
                y=add(y,mul(h,r));
            }
            if(j<order) c=divide(diff(c,w),mul(integer(j+1),slope));
        }
        return mul(phase,y);
    }
    if(n && !depends(c,w) && degree(d,w)==1) {
        E a=subst(d,w,zero()),slope0=diff(d,w),v=modulation(slope0);
        if(!v && depends(d,imag())) {
            /* Normalize an off-axis pole (w-z)^(-n) to the existing
               signed-ray kernel. Never convert a real pole to a PV. */
            E re,im;
            if(!parts721(slope0,&re,&im,0)) return 0;
            double size=numeric(add(sq(re),sq(im)),0,0);
            if(!isfinite(size) || size<=0) return 0;
            E factor=divide(imag(),slope0);
            a=mul(a,factor); c=mul(c,cas_pow_int(factor,n)); v=one();
        }
        if(!v) return 0;
        if(mode==FT_CYCLES) {
            E turns=cas_pi_turns(v);
            if(turns) {
                v=divide(turns,integer(2));
                b=cycle_shift721(b);
                mode=FT_UNSCALED;
            }
        }
        /* A frequency shift changes only the imaginary part of
           the intercept. Use the real part to choose the ray. */
        E re=a;
        if(depends(a,imag())) {
            E phase;
            re=growth721(a,&phase);
        }
        double r=numeric(re,0,0),s=numeric(v,0,0);
        bool param=!isfinite(r) && contains_kind(re,VAR);
        bool slope=isnan(s) && contains_kind(v,VAR) && !contains_kind(v,INF);
        if((!param && !isfinite(r)) || (!slope && (!isfinite(s) || !s)))
            return fail("Need real slope");
        if(!r) return fail("FT pole");
        E t=add(mode==FT_CYCLES?mul(tau,x):x,b);
        E weight=divide(mul(mode==FT_CYCLES?tau:norm,mul(phase,c)),absolute(v));
        if(n>1) {
            E j=integer(n-1);
            weight=mul(weight,divide(power(divide(t,v),j),unary(FACT,j)));
        }
        E y=mul(weight,ex(neg(mul(divide(a,v),t))));
        /* sign(t/v) = sign(t*v) off the zero-slope branch. Keep the
           signed ratio t/v in the moment, including even pole orders. */
        if(slope) t=mul(v,t);
        else if(s<0) t=neg(t);
        E pos=mul(cas_signal(STEP,t,0),y);
        E back=neg(mul(cas_signal(STEP,neg(t),0),y));
        E ray=param?piece(node(GT,re,zero()),pos,back):(r<0?back:pos);
        E bad=param || slope?node(DIVERGES,0,0):0;
        if(slope) {
            /* The inverse of a constant times a tone is a spectral
               line. In the forward direction preserve the existing
               entry rule above: ordinary constants diverge and a
               surviving complex quotient can still give a line. */
            E dc=bad;
            bool line=mode!=DIRECT_FT;
            if(!line) {
                E flat=op(v)==VAR?cas_guarded_subst(f,v,zero()):
                       divide(op(f)==DIV?left(f):one(),cas_pow_int(a,n));
                if(isint(flat,0)) dc=zero();
                else line=(op(flat)==DIV || op(flat)==POW) && depends(flat,imag());
            }
            if(line) {
                E shift=b;
                if(mode==FT_CYCLES) shift=cycle_shift721(b);
                E delta=cas_signal(DIRAC,add(x,shift),zero());
                dc=divide(mul(mul(norm,mul(phase,c)),delta),cas_pow_int(a,n));
            }
            /* A purely imaginary nonzero intercept is legal for the
               constant branch, even when its real part has vanished. */
            if(param && re!=a) ray=piece(node(EQ,re,zero()),bad,ray);
            ray=piece(node(EQ,v,zero()),dc,ray);
            if(re!=a) return ray;
        }
        return param?piece(node(EQ,re,zero()),bad,ray):ray;
    }
    if(polynomial_order(g,w)<0) return 0;
    int saved=scratch_mark();
    E *coef=cas_dense_poly(g,w,&n);
    bool cycles=mode==FT_CYCLES;
    if(cycles) b=cycle_shift721(b);
    E arg=add(x,b),out=zero();
    for(int j=0;j<=n;j++) if(!isint(coef[j],0)) {
        E a=coef[j],d=integer(j);
        a=op(a)==DIV && right(a)==norm?left(a):mul(norm,a);
        E h=mul(a,power(neg(imag()),d));
        if(cycles) h=divide(h,power(tau,d));
        out=add(out,mul(h,cas_signal(DIRAC,arg,d)));
    }
    scratch_release(saved);
    return mul(phase,out);
}

E cas_ift(E f,E w,E x)
{
    int mode=cas_fourier_mode(),k=op(f);
    if(k==ADD || k==SUB) {
        E a=left(f),b=right(f);
        E l=cas_has_signal(a)?0:spectral_line(a,w,x,mode);
        E r=cas_has_signal(b)?0:spectral_line(b,w,x,mode);
        if(l || r) {
            if(!l) l=cas_ift(a,w,x);
            if(!r) r=cas_ift(b,w,x);
            return cas_guard_op(k,l,r,binary(k,cas_plain(l),cas_plain(r)));
        }
    }
    if(!cas_has_signal(f)) {
        int saved=mark();
        E line=spectral_line(f,w,x,mode);
        if(line) return retain_expr(saved,line);
        rewind_pool(saved);
    }
    /* The inverse is the forward transform evaluated at -x. The
       symmetric and cycles conventions use the same prefactor both
       ways. Reuse parameter replay with this frequency already fixed. */
    E args[]={f,w,x};
    E raw=transforms("ft",args,3);
    E y=cas_guard_call("ft",f,args,3,raw);
    y=cas_guard_at(y,x,neg(x));
    if(mode==FT_SYMMETRIC || mode==FT_CYCLES) return y;
    E tau=two(pi());
    if(mode==FT_FORWARD) return cas_guard_op(MUL,y,tau,subst(raw,x,neg(x)));
    E v=cas_plain(y),q=op(v)==DIV?left(v):v;
    if(op(q)==MUL && isint(left(q),2)) {
        E factor=divide(right(q),pi());
        if(op(factor)!=DIV)
            return cas_guard_op(DIV,y,tau,op(v)==DIV?divide(factor,right(v)):factor);
    }
    return cas_guard_op(DIV,y,tau,divide(v,tau));
}
#endif
