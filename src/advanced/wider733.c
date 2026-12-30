/* Spill exact coefficients which no longer fit in a machine word into
   a bounded temporary row. No per-value storage is added to the pool.
   A failure returns control to the original symbolic evaluator. */
#include "integrate.h"
#include "literal733.h"
enum { DIGITS=112 };
#include "jet_integer712.h"

static void trim(Big *p,int n) {
    while(n && !p->v[n-1]) n--;
    p->n=n;
}
static void small(Big *p,int64_t t) {
    int sign=t<0?-1:1,n=0;
    if(t<0) t=-t;
    while(t) { p->v[n++]=t%BASE; t/=BASE; }
    p->n=sign*n;
}
static bool read_int(Big *p,E f) {
    bool neg=op(f)==NEG;
    if(neg) f=left(f);
    if(integral(f)) small(p,num64(f));
    else {
        E w[28];
        int n=cas_chunks712(f,w);
        if(!n || 4*n>DIGITS) return false;
        for(int i=0;i<n;i++) {
            int64_t h=cas_chunk_value(f,w,i);
            for(int k=0;k<4;k++) { p->v[4*i+k]=h%BASE; h/=BASE; }
        }
        trim(p,4*n);
    }
    if(neg) p->n=-p->n;
    return true;
}
static bool fetch(Big *n,Big *d,E f) {
    bool neg=op(f)==NEG;
    if(neg) f=left(f);
    if(op(f)==NUM) { small(n,num(f)); small(d,den(f)); }
    else if(op(f)==DIV) {
        if(!read_int(n,left(f)) || !read_int(d,right(f)) || !d->n) return false;
    } else {
        if(!read_int(n,f)) return false;
        set(d,1);
    }
    if(neg) n->n=-n->n;
    return true;
}
static bool times(Big *c,const Big *a,const Big *b) {
    int m=size(a),n=size(b);
    if(!n || !m) {set(c,0);return true;}
    if(m+n>DIGITS+1) return false;
    int len=m+n>DIGITS?DIGITS:m+n;
    for(int i=0;i<len;i++) c->v[i]=0;
    for(int i=0;i<m;i++) {
        unsigned carry=0;
        for(int j=0;j<n;j++) {
            unsigned h=a->v[i]*(unsigned)b->v[j]+carry+c->v[i+j];
            c->v[i+j]=h%BASE; carry=h/BASE;
        }
        if(i+n<DIGITS) c->v[i+n]=carry;
        else if(carry) return false;
    }
    trim(c,len);
    if((a->n<0)!=(b->n<0)) c->n=-c->n;
    return true;
}
static bool le(const Big *x,const Big *y) {
    if(x->n!=y->n) return x->n<y->n;
    for(int i=x->n-1;i>=0;i--) if(x->v[i]!=y->v[i]) return x->v[i]<y->v[i];
    return true;
}
/* Non-negative long division. Each leading digit can be overwritten
   with the corresponding quotient digit once copied into the residue. */
/* Supply extra low zero limbs without storing the shifted dividend.
   With extra>0 the first b->n-1 quotient limbs are zero, so that the
   quotient always fits the row even for two full-width mantissas. */
static void shifted_div754(Big *a,const Big *b,Big *r,Big *trial,int extra) {
    tick();
    if(!extra && b->n==1) {set(r,rem(a,b->v[0],true));return;}
    r->n=0;
    int span=a->n+extra;
    for(int i=span-1;i>=0;i--) {
        for(int j=r->n;j>0;j--) r->v[j]=r->v[j-1];
        r->v[0]=i>=extra?a->v[i-extra]:0;
        if(r->n || r->v[0]) r->n++;
        int lo=0,hi=BASE;
        if(le(b,r)) {
            tick();
            while(lo+1<hi) {
                int mid=(lo+hi)/2;
                memcpy(trial,b,sizeof(b->n)+b->n*sizeof(b->v[0]));
                if(scale_by(trial,mid) && le(trial,r)) lo=mid;
                else hi=mid;
            }
            memcpy(trial,b,sizeof(b->n)+b->n*sizeof(b->v[0]));
            scale_by(trial,lo);
            plus(r,trial,true);
        }
        if(i<DIGITS) a->v[i]=lo;
    }
    trim(a,span>DIGITS?DIGITS:span);
}
static void divide_row(Big *a,const Big *b,Big *r,Big *trial) {
    shifted_div754(a,b,r,trial,0);
}
static E reduce(Big *t) {
    Big *x=t,*y=t+1,*r=t+2,*tmp=t+3,*n=t+4,*d=t+5;
    if(!d->n) return 0;
    if(!n->n) return integer(0);
    bool neg=(n->n<0)!=(d->n<0);
    n->n=size(n); d->n=size(d);
    if(d->n>1 || d->v[0]>1) {
        *x=*n; *y=*d;
        while(y->n) {
            divide_row(x,y,r,tmp);
            Big *z=x; x=y; y=r; r=z;
        }
        if(x->n>1 || x->v[0]>1) {
            divide_row(n,x,r,tmp);
            divide_row(d,x,r,tmp);
        }
    }
    if(neg) n->n=-n->n;
    E u=number(n),v=number(d);
    if(isint(v,1)) return u;
    if(integral(u) && integral(v)) return cas_input_ratio713(u,v);
    return node(DIV,u,v);
}
static E large(int k,E a,E b,Big *t) {
    Big *u=t,*v=t+1,*x=t+2,*y=t+3,*n=t+4,*d=t+5;
    if(!fetch(u,v,a) || !fetch(x,y,b)) return 0;
    if(k==DIV) { Big *z=x;x=y;y=z; }
    if(!times(d,v,y)) return 0;
    if(k==MUL || k==DIV) {
        if(!times(n,u,x)) return 0;
    } else if(!times(n,u,y) || !times(u,v,x) || !plus(n,u,k==SUB)) return 0;
    return reduce(t);
}
static bool chunk(E v) {
    if(op(v)==NEG) v=left(v);
    if(op(v)==NUM || op(v)==WIDE || op(v)==BIGLIT) return true;
    if(op(v)==ADD) v=left(v);
    return op(v)==MUL && op(right(v))==WIDE;
}
static bool candidate(E v) {
    if(op(v)==NEG) v=left(v);
    if(op(v)==DIV) return chunk(left(v)) && chunk(right(v));
    return chunk(v);
}
/* Compare n/d and p/q without ever materializing the two cross
   products. The signed carry is floor-divided, so the processed
   residue is always nonnegative. Even at 448 digits the largest
   convolution sum is below 112*BASE^2 per product. */
static int64_t column(const Big *a,const Big *b,int k) {
    int64_t s=0;
    for(int j=k>=b->n?k-b->n+1:0;j<=k && j<a->n;j++)
        s+=(unsigned)a->v[j]*b->v[k-j];
    return s;
}
static int lit_compare738(E a,E b) {
    if(!candidate(a) || !candidate(b)) return 2;
    int mark=scratch_mark(),ans=2;
    Big *v=scratch(4*sizeof(Big));
    Big *n=v,*d=v+1,*p=v+2,*q=v+3;
    if(fetch(n,d,a) && fetch(p,q,b)) {
        int l=(n->n>0)-(n->n<0),r=(p->n>0)-(p->n<0);
        if(d->n<0) l=-l;
        if(q->n<0) r=-r;
        ans=(l>r)-(l<r);
        if(l==r && l) {
            for(int j=0;j<4;j++) v[j].n=size(v+j);
            int end=n->n+q->n;
            if(end<p->n+d->n) end=p->n+d->n;
            int64_t carry=0;
            bool nonzero=false;
            for(int k=0;k<end;k++) {
                tick();
                carry+=column(n,q,k)-column(p,d,k);
                int rem=carry%BASE;
                nonzero|=rem!=0;
                carry=carry/BASE-(rem<0);
            }
            ans=carry<0?-l:nonzero?l:0;
        }
    }
    scratch_release(mark);
    return ans;
}
E lit_combine733(int k,E a,E b) {
    Rate l,r;
    if(lit_read733(a,&l) && lit_read733(b,&r)) {
        E v=lit_eval733(k,l,r);
        if(v) return v;
    } else if(!candidate(a) || !candidate(b)) return 0;
    int m=scratch_mark();
    Big *t=scratch_try(6*sizeof(Big));
    if(!t) return 0;
    E v=large(k,a,b,t);
    scratch_release(m);
    return v;
}

/* A stored exact quotient may contain multiword numerator and
   denominator. Keep the original power if any product is too wide. */
static E exact_power(E f,int n) {
    if(!candidate(f)) return 0;
    int keep=mark();
    E y=integer(1);
    if(n<0) { f=lit_combine733(DIV,y,f); n=-n; }
    while(n && f && y) {
        if(n&1) y=lit_combine733(MUL,y,f);
        if(n>>=1) f=lit_combine733(MUL,f,f);
    }
    if(!f || !y) {rewind_pool(keep); return 0;}
    return retain_expr(keep,y);
}

E lit_power733(E f,int n) {
    return n < -64 || n>64?0:exact_power(f,n);
}

/* Operands use the same bounded rows as exact rational arithmetic.
   The quotient is discarded during Euclid's algorithm. */
static E integer_op(char k,E a,E b,Big *t) {
    Big *x=t,*y=t+1,*r=t+2,*tmp=t+3,*u=t+4,*v=t+5;
    if(!read_int(u,a) || !read_int(v,b)) return fail("Need integer");
    bool neg=u->n<0,mixed=neg!=(v->n<0);
    u->n=size(u);v->n=size(v);
    if(k=='r' || k=='m') {
        if(!v->n) return fail("Divide by zero");
        divide_row(u,v,r,tmp);
        if(k=='m' && mixed && r->n) plus(r,v,true);
        if(neg) r->n=-r->n;
        return number(r);
    }
    if(k=='l' && (!u->n || !v->n)) return integer(0);
    *x=*u;*y=*v;
    while(y->n) {
        divide_row(x,y,r,tmp);
        Big *swap=x;x=y;y=r;r=swap;
    }
    if(k=='g') return number(x);
    divide_row(u,x,r,tmp);
    return times(y,u,v)?number(y):fail("LCM too large");
}
E lit_integer734(char k,E a,E b) {
    int m=scratch_mark();
    Big *t=scratch(6*sizeof(Big));
    E y=integer_op(k,a,b,t);
    scratch_release(m);
    return y;
}

/* Compare a trial root raised to k with the input. A product wider
   than the input row is definitively too large. */
static int compare_power(const Big *x,const Big *root,int k,Big *a,Big *b) {
    const Big *f=root;
    for(int j=1;j<k;j++) {
        if(!times(a,f,root)) return 1;
        Big *old=a;f=a;a=b;b=old;
    }
    return !le(f,x)?1:le(x,f)?0:-1;
}
static bool exact_root(const Big *p,Big *y,int k,Big *a,Big *b) {
    if(!p->n || (p->n==1 && p->v[0]==1)) { *y=*p;return true; }
    y->n=(p->n+k-1)/k;
    memset(y->v,0,y->n*sizeof(y->v[0]));
    for(int j=y->n-1;j>=0;j--) {
        tick();
        int lo=0,hi=BASE;
        while(lo+1<hi) {
            int mid=(lo+hi)/2;
            y->v[j]=mid;
            int cmp=compare_power(p,y,k,a,b);
            if(!cmp) return true;
            if(cmp<0) lo=mid;
            else hi=mid;
        }
        y->v[j]=lo;
    }
    return false;
}
E lit_root734(E input,int k) {
    if(k<2 || k>64 || !candidate(input)) return 0;
    int m=scratch_mark();
    Big *t=scratch_try(6*sizeof(Big));
    if(!t) return 0;
    E r=0;
    if(fetch(t,t+1,input) && t[1].n) {
        bool neg=(t[0].n<0)!=(t[1].n<0);
        t[0].n=size(t);t[1].n=size(t+1);
        if((!neg || k==2 || k%2) &&
           exact_root(t,t+4,k,t+2,t+3) &&
           exact_root(t+1,t+5,k,t+2,t+3)) {
            if(neg && k%2) t[4].n=-t[4].n;
            r=reduce(t);
            if(neg && k==2) r=mul(node(IMAG,0,0),r);
        }
    }
    scratch_release(m);
    return r;
}

/* A power typed as 10^40 stays symbolic on screen. Build its rational
   value only inside the comparison. Limit the visit count as well as
   the depth: a shared subexpression can be a very large expanded tree. */
static E exact_value(E f,int *left_count,int depth) {
    int k=op(f);
    if(k==NUM || k==WIDE || k==BIGLIT) return f;
    if(!depth || --*left_count<0 || k<ADD || k>NEG) return 0;
    E x=exact_value(left(f),left_count,depth-1);
    if(!x) return 0;
    if(k==NEG) return lit_combine733(SUB,integer(0),x);
    E y=right(f);
    if(k==POW)
        return cas_exact_den(y)==1 && num(y) && num(y)>=-1488 && num(y)<=1488?
               exact_power(x,num(y)):0;
    y=exact_value(y,left_count,depth-1);
    return y?lit_combine733(k,x,y):0;
}

static E as_ratio(E a) {
    int budget=48;
    return exact_value(a,&budget,12);
}

/* A polynomial that vanishes near an endpoint may lose all digits
   if its terms are rounded separately, before the endpoint difference. */
E exact_endpoint753(E f) {
    if(op(f)<ADD) return f;
    int m=mark();
    E v=as_ratio(f);
    return retain_expr(m,v?v:f);
}

static int order(E a,E b) {
    if(!a || !b) return 2;
    if(op(a)==NUM && op(b)==NUM) {
        extern int risch_cut_compare(E,E);
        return risch_cut_compare(a,b);
    }
    return lit_compare738(a,b);
}

/* Only use strict monotonicity on a certified real domain. Avoid
   evaluating two very large exponentials or rounding both to one. */
static int monotone(E a,E b) {
    if(!b) return 2;
    int k=op(a);
    E zero=integer(0),one=integer(1);
    if(k!=POW && k!=SQRT && k!=LOG && k!=EXP && k!=ATAN && k!=SINH &&
       k!=TANH && k!=ERF_FN) return 2;
    E x=as_ratio(left(a));
    if(!x) return 2;
    if(k==POW) {
        if(order(x,zero)!=1) return 2;
        E y=as_ratio(right(a));
        if(!y) return 2;
        if(op(b)==POW) {
            E u=as_ratio(left(b)),v=as_ratio(right(b));
            if(order(u,zero)!=1 || !v) return 2;
            if(!order(y,v)) return order(y,zero)*order(x,u);
            if(!order(x,u)) return order(x,one)*order(y,v);
            return 2;
        }
        E t=as_ratio(b);
        if(!order(t,one)) return order(x,one)*order(y,zero);
        if(!order(t,x)) return order(x,one)*order(y,one);
        /* The other root may already have become an exact fraction. */
        if(t && op(y)==NUM && den(y)<=64 && (num(y)==1 || num(y)==-1)) {
            if(order(t,zero)<=0) return 1;
            int c=order(x,exact_power(t,num(y)*den(y)));
            return c==2?2:c*num(y);
        }
        return 2;
    }
    if(k==LOG && order(x,zero)!=1) return 2;
    if(k==SQRT && order(x,zero)<0) return 2;
    if(op(b)==k) {
        E y=as_ratio(left(b));
        if((k==LOG && order(y,zero)!=1) || (k==SQRT && order(y,zero)<0)) return 2;
        return order(x,y);
    }
    if(k==EXP && op(b)==EULER) return order(x,one);
    E y=as_ratio(b);
    if(!y) return 2;
    if(k==SQRT) {
        if(order(y,zero)<0) return 1;
        return order(x,lit_combine733(MUL,y,y));
    }
    if(k==EXP && order(y,zero)<=0) return 1;
    if(!order(y,k==EXP?one:zero)) return order(x,k==LOG?one:zero);
    return 2;
}

int lit_order739(E a,E b) {
    int cmp=order(a,b);
    if(cmp!=2 || op(a)==VAR || op(b)==VAR || op(a)==REAL || op(b)==REAL) return cmp;
    int save=mark();
    if(op(a)==NEG && op(b)==NEG) {
        E tmp=left(a);
        a=left(b); b=tmp;
    }
    E x=as_ratio(a),y=as_ratio(b);
    cmp=order(x,y);
    /* A negative rational usually stores its sign on the numerator
       instead of using NEG on the whole fraction. */
    if(!x && y && op(a)==NEG) {
        cmp=monotone(left(a),lit_combine733(SUB,integer(0),y));
        if(cmp!=2) cmp=-cmp;
    }
    if(!y && x && op(b)==NEG)
        cmp=monotone(left(b),lit_combine733(SUB,integer(0),x));
    if(cmp==2 && !x) cmp=monotone(a,b);
    if(cmp==2 && !y) {
        cmp=monotone(b,a);
        if(cmp!=2) cmp=-cmp;
    }
    rewind_pool(save);
    return cmp;
}

/* Decimal guard digits for differences of rational powers. A row means
   value * BASE^e. Keep extra limbs for carry and alignment. Stream the low
   digits of a product into its carry before keeping the high ones. Track
   lost places through cancellation instead of trusting a tiny residue. */
enum { KEEP754=DIGITS-8 };
typedef struct { Big value; int e,loss; } Float754;

static int max754(int x,int y) { return x>y?x:y; }

static void align754(Float754 *a,int offset) {
    Big *v=&a->value;
    int k=a->e-offset,n=size(v);
    a->e=offset;
    if(!n || n+k<=0) {v->n=0; return;}
    if(k<0) memmove(v->v,v->v-k,(n+k)*sizeof *v->v);
    if(k>0) {
        memmove(v->v+k,v->v,n*sizeof *v->v);
        memset(v->v,0,k*sizeof *v->v);
    }
    v->n=v->n<0?-(n+k):n+k;
}
static void clip754(Float754 *a,int keep) {
    int n=size(&a->value);
    if(n>keep) align754(a,a->e+n-keep);
}
static bool combine754(int op,Float754 *a,Float754 *b,Big *tmp,int keep) {
    Big *v=&a->value,*w=&b->value;
    int loss=max754(a->loss,b->loss)+1;
    int n=size(v),m=size(w);
    if(op==MUL) {
        int skip=n+m-DIGITS;
        if(skip>0) {
            int sign=(v->n<0)!=(w->n<0)?-1:1;
            v->n=n; w->n=m;
            int64_t carry=0;
            for(int i=0;i<n+m;i++) {
                carry+=column(v,w,i);
                if(i>=skip) tmp->v[i-skip]=carry%BASE;
                carry/=BASE;
            }
            trim(tmp,DIGITS);
            tmp->n*=sign;
        } else if(!times(tmp,v,w)) return false;
        *v=*tmp;
        a->e+=b->e+max754(0,skip);
    } else if(op==DIV) {
        if(!m) return false;
        if(n) {
            int shift=keep+m-n;
            bool negative=(v->n<0)!=(w->n<0);
            if(m==1) { align754(a,a->e-shift);shift=0; }
            v->n=size(v);
            w->n=m;
            shifted_div754(v,w,tmp,tmp+1,shift);
            a->e-=shift;
            if(negative) v->n=-v->n;
            a->e-=b->e;
        }
    } else {
        if(!m) return true;
        if(!n) {
            *a=*b;
            if(op==SUB) v->n=-v->n;
            return true;
        }
        int high=max754(a->e+n,b->e+m);
        int offset=max754(high-(DIGITS-1),a->e<b->e?a->e:b->e);
        align754(a,offset);
        align754(b,offset);
        if(!plus(v,w,op==SUB)) return false;
        /* Zero after rounding is inconclusive. The exact evaluator
           handles algebraic identity and exact cancellation. */
        if(!v->n) return false;
        loss+=high-(a->e+size(v));
    }
    clip754(a,keep);
    a->loss=loss;
    return loss<keep-6 && a->e>=-1000000 && a->e<=1000000;
}

/* Bound both the work and the number of simultaneous rows before
   allocating anything. Transcendental or variable terms are handled
   by their ordinary evaluator, even when a sibling is a large power. */
static int rows754(E f,int depth,int *budget) {
    int k=op(f);
    if(!depth || --*budget<0) return 0;
    if(k==NUM || k==WIDE || k==BIGLIT) return 2;
    if(k<ADD || k>NEG) return 0;
    int n=rows754(left(f),depth-1,budget);
    if(!n || k==NEG) return n;
    E y=right(f);
    if(k==POW) return cas_exact_den(y)==1 && num(y)?n:0;
    int m=rows754(y,depth-1,budget);
    return m?max754(n,m+1):0;
}

static bool eval754(E f,Float754 *a,Big *tmp,int keep) {
    tick();
    int k=op(f);
    if(k==NUM || k==WIDE || k==BIGLIT) {
        a->e=a->loss=0;
        if(k==NUM && den(f)!=1) {
            small(&a->value,num(f));
            a[1].loss=a[1].e=0;
            small(&a[1].value,den(f));
            return combine754(DIV,a,a+1,tmp,keep);
        }
        if(!read_int(&a->value,f)) return false;
        clip754(a,keep);
        return true;
    }
    if(!eval754(left(f),a,tmp,keep)) return false;
    if(k==NEG) { a->value.n=-a->value.n;return true; }
    E r=right(f);
    if(k==POW) {
        int power=num(r);
        unsigned n=power<0?0u-(unsigned)power:(unsigned)power;
        a[1]=*a;
        a->e=a->loss=0;
        set(&a->value,1);
        if(power<0) {
            if(!combine754(DIV,a,a+1,tmp,keep)) return false;
            a[1]=*a;
            a->e=a->loss=0;
            set(&a->value,1);
        }
        while(n) {
            if((n&1) && !combine754(MUL,a,a+1,tmp,keep)) return false;
            if((n>>=1) && !combine754(MUL,a+1,a+1,tmp,keep)) return false;
        }
        return true;
    }
    return eval754(r,a+1,tmp,keep) && combine754(k,a,a+1,tmp,keep);
}

double lit_decimal754(E a) {
    enum { DEPTH=16 };
    int mem=scratch_mark(),budget=140;
    int nrows=rows754(a,DEPTH,&budget);
    if(!nrows) return NAN;
    Float754 *w=scratch_try(nrows*sizeof *w+2*sizeof(Big));
    if(!w) return NAN;
    double y=NAN;
    Big *tmp=(Big *)(w+nrows);
    /* Start short for small exact trees. If the measured loss consumes
       the guard digits, discard the trial and reevaluate at full width.
       Do not convert a rounded zero to evidence of exact cancellation. */
    if((budget>=132 && eval754(a,w,tmp,14)) || eval754(a,w,tmp,KEEP754)) {
        Big *v=&w->value;
        int n=size(v),j=n;
        double z=0;
        while(j && n-j<6) z=z*BASE+v->v[--j];
        int shift=w->e+j;
        if(shift>=-90 && shift<80) {
            while(shift<0){ z/=BASE;shift++; }
            while(shift>0){ z*=BASE;shift--; }
            y=v->n<0?-z:z;
        }
    }
    scratch_release(mem);
    return y;
}


/* Retain the signed distance while both operands are exact. Passing
   square=true supplies the numerator of sqrt(a)-b after conjugation.
   No temporary expression may outlive this numerical sample. */
double lit_gap740(E a,E b,bool square) {
    int save=mark();
    E x=as_ratio(a),y=as_ratio(b);
    if(y && square) y=lit_combine733(MUL,y,y);
    E d=x && y?lit_combine733(SUB,x,y):0;
    double v=d?numeric(d,0,0):NAN;
    rewind_pool(save);
    return v;
}
