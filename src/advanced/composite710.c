/* Exact Taylor remainders of centered compositions. Row j stores the
   j-th derivative with respect to t, x=point+scale*t. Integer derivatives
   remain integers by Leibniz' rule. An overflow or a non-integral step
   declines the whole calculation, including all putative zero terms. */
#include "integrate.h"

enum { DIGITS=32, LAST=76 };
#include "jet_integer712.h"
typedef struct {
    E x,point,outer;
    int last,scale,budget;
    Big bin,t,u;
} Work;
static bool multiply(Big *out,const Big *a,const Big *b) {
    int m=size(a),n=size(b);
    out->n=0;
    if(!m || !n) return true;
    if(m+n-1>DIGITS) return false;
    memset(out->v,0,sizeof out->v);
    for(int i=0;i<m;i++) {
        unsigned carry=0;
        for(int j=0;j<n;j++) {
            unsigned z=a->v[i]*(unsigned)b->v[j]+out->v[i+j]+carry;
            out->v[i+j]=z%BASE;carry=z/BASE;
        }
        if(carry) {
            if(i+n==DIGITS) return false;
            out->v[i+n]=carry;
        }
    }
    int k=m+n-1;
    if(k<DIGITS && out->v[k]) k++;
    out->n=(a->n<0)!=(b->n<0)?-k:k;
    return true;
}
static bool accumulate(Work *w,Big *out,const Big *a,const Big *b,bool minus) {
    if(!a->n || !b->n) return true;
    return multiply(&w->t,&w->bin,a) && multiply(&w->u,&w->t,b) && plus(out,&w->u,minus);
}
static bool next(Work *w,int d,int k) {
    return scale_by(&w->bin,d-k) && !rem(&w->bin,k+1,true);
}

/* Multiply series, or divide by a unit series with constant one.
   Division may store the quotient over the original numerator. */
static bool convolution(Work *w,Big *p,const Big *a,const Big *b,bool div) {
    for(int d=0;d<=w->last;d++) {
        tick();
        if(div) p[d]=a[d]; else p[d].n=0;
        set(&w->bin,1);
        for(int k=0;k<=d;k++) {
            if(!div || k)
                if(!accumulate(w,p+d,b+k,(div?p:a)+d-k,div)) return false;
            if(k<d && !next(w,d,k)) return false;
        }
    }
    return true;
}
static bool apply(Work *w,int k,Big *a,E center,bool outer) {
    bool log=k==LOG,exp=k==EXP;
    if(log) {
        if(!isint(center,1)) return false;
    } else if(!isint(center,0)) {
        if(!exp || !outer || op(center)!=NUM) return false;
        w->outer=center;
    }
    int mem=scratch_mark();
    int bytes=(w->last+1)*sizeof(Big);
    Big *p=scratch_try((log || exp)?bytes:2*bytes);
    if(!p) return false;
    Big *q=exp?p:p+w->last+1;
    if(exp) set(p,1);
    if(!exp && !log) set(q,1);
    for(int d=1;d<=w->last;d++) {
        tick();
        if(log) p[d]=a[d];
        set(&w->bin,1);
        for(int j=0;j<d;j++) {
            if(log) {
                if(j && !accumulate(w,p+d,a+j,p+d-j,true)) return false;
            } else {
                if(!accumulate(w,p+d,a+j+1,q+d-1-j,false)) return false;
                if(!exp && !accumulate(w,q+d,a+j+1,p+d-1-j,k==SIN || k==COS || k==TAN))
                    return false;
            }
            if(j+1<d && !next(w,d-1,j)) return false;
        }
    }
    if(k==TAN || k==TANH) {
        if(!convolution(w,p,p,q,true)) return false;
    }
    memcpy(a,k==COS || k==COSH?q:p,bytes);
    scratch_release(mem);
    return true;
}
static bool small(E e) {
    return op(e)==NUM && num(e)>-BASE && num(e)<BASE && den(e)<BASE;
}
static bool store(Big *p,E c) {
    if(!small(c) || den(c)!=1) return false;
    set(p,num(c));
    return true;
}

/* Zero-order arguments stay rational until an actual nonlinear
   composition needs their value. Noninteger derivatives are rejected. */
static E expand(Work *w,E f,Big *a,int depth) {
    if(depth>12 || --w->budget<0) return 0;
    if(f==w->x) { set(a+1,w->scale);return w->point; }
    if(small(f)) return f;
    int k=op(f);
    E b=left(f),c=right(f);
    if(k==NEG) {
        E v=expand(w,b,a,depth+1);
        if(!v) return 0;
        for(int j=1;j<=w->last;j++) a[j].n=-a[j].n;
        return neg(v);
    }
    if(k==EXP || k==LOG || k==SIN || k==COS || k==SINH || k==COSH || k==TAN || k==TANH) {
        E v=expand(w,b,a,depth+1);
        if(!v || !apply(w,k,a,v,!depth)) return 0;
        return integer(k==EXP || k==COS || k==COSH);
    }
    if(k<ADD || k>POW) return 0;
    bool reverse=small(b) && k!=DIV && k!=POW;
    if(reverse) { E t=b;b=c;c=t; }
    E v=expand(w,b,a,depth+1);
    if(!v) return 0;
    if(small(c) && k!=POW) {
        int m=1,d=1;
        if(k==MUL) { m=num(c);d=den(c); }
        if(k==DIV) { if(!num(c)) return 0; m=den(c);d=num(c);if(d<0) {m=-m;d=-d;} }
        if(reverse && k==SUB) m=-1;
        for(int j=1;j<=w->last;j++) {
            if(!scale_by(a+j,m)) return 0;
            if(d!=1 && rem(a+j,d,true)) return 0;
        }
        E val=reverse?binary(k,c,v):binary(k,v,c);
        return small(val)?val:0;
    }
    int mem=scratch_mark(),bytes=(w->last+1)*sizeof(Big);
    Big *u=scratch_try(bytes);
    if(!u) return 0;
    if(k==POW) {
        if(cas_exact_den(c)!=1 || num(c)<1 || num(c)>8 || !store(a,v)) return 0;
        memcpy(u,a,bytes);
        Big *t=scratch_try(bytes);
        if(!t) return 0;
        for(int i=1;i<num(c);i++) {
            if(!convolution(w,t,a,u,false)) return 0;
            memcpy(a,t,bytes);
        }
        v=power(v,c);
    } else {
        E z=expand(w,c,u,depth+1);
        if(!z) return 0;
        if(k==ADD || k==SUB) {
            for(int j=1;j<=w->last;j++) if(!plus(a+j,u+j,k==SUB)) return 0;
        } else {
            if(!store(a,v) || !store(u,z) || (k==DIV && !isint(z,1))) return 0;
            Big *t=scratch_try(bytes);
            if(!t || !convolution(w,t,a,u,k==DIV)) return 0;
            memcpy(a,t,bytes);
        }
        v=binary(k,v,z);
    }
    scratch_release(mem);
    return small(v)?v:0;
}
static bool scan(E f,E x,int *d,int *budget,int depth,int level,bool *nested) {
    if(depth>12 || --*budget<0) return false;
    if(f==x) return true;
    if(small(f)) return true;
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==EXP || k==LOG || k==SIN || k==COS || k==TAN || k==SINH || k==COSH || k==TANH) {
        if(level || (!level && op(a)==POW)) *nested=true;
        return scan(a,x,d,budget,depth+1,level+1,nested);
    }
    if(k<ADD || k>NEG) return false;
    int factor=1;
    if(k==MUL && small(a)) factor=den(a);
    if(k==MUL && small(b)) factor=den(b);
    if(k==DIV && small(b)) factor=num(b)<0?-num(b):num(b);
    if(!factor || factor>(BASE-1)/ *d) return false;
    *d*=factor;
    return scan(a,x,d,budget,depth+1,level,nested) &&
           (!b || scan(b,x,d,budget,depth+1,level,nested));
}

static E result(Work *w,Big *a,int d,bool derivative) {
    if(!a->n) return integer(0);
    Big *b=&w->bin;
    set(b,1);
    for(int j=1;j<=d;j++) for(int pass=0;pass<(derivative?1:2);pass++) {
        int k=pass?j:w->scale;
        if(k==1) continue;
        int u=k,v=rem(a,k,false);
        while(v) { int t=u%v;u=v;v=t; }
        if(rem(a,u,true) || !scale_by(b,k/u)) return 0;
    }
    E nume=number(a),deno=number(b);
    E c=isint(deno,1)?nume:op(nume)==NUM && op(deno)==NUM?
        divide(nume,deno):node(DIV,nume,deno);
    return w->outer?mul(unary(EXP,w->outer),c):c;
}
static E composite(E f,E x,E point,int n,int *order) {
    if((order?(n<0 || n>LAST-2):(n<1 || n>LAST)) || op(x)!=VAR || !small(point)) return 0;
    int scale=1,budget=60;
    bool nested=false;
    if(!scan(f,x,&scale,&budget,0,0,&nested) || !nested) return 0;
    CasCheckpoint cp=cas_checkpoint();
    E c=0;
    for(int extra=2;extra<=8;extra*=2) {
        int last=order?(n+extra>LAST?LAST:n+extra):n;
        Work *w=scratch_try(sizeof *w);
        Big *a=scratch_try((last+1)*sizeof(Big));
        if(!w || !a) break;
        w->x=x; w->point=point; w->last=last; w->scale=scale;w->budget=60;
        if(!expand(w,f,a,0)) break;
        if(!order) { c=result(w,a+n,n,true);break; }
        int j=n+1;
        while(j<=last && !a[j].n) j++;
        if(j<=last) {
            c=result(w,a+j,j,false);
            if(c) *order=j;
            break;
        }
        if(last==LAST) break;
        cas_rewind(cp.mem,cp.pool);
    }
    scratch_release(cp.mem);
    return retain_expr(cp.pool,c);
}


E cas_composite710(E f,E x,E point,int n,int *order) {
    return order?composite(f,x,point,n,order):0;
}
E cas_composite_derivative710(E f,E x,E point,int n) {
    return composite(f,x,point,n,NULL);
}

/* D^n[t^m log(t)^p] = t^(m-n) P_n(log(t)).
   P_{k+1}=(m-k)P_k+P'_k. Ascending updates keep the next
   coefficient intact, so one small integer row is sufficient. */
E cas_logpower710(E logarithm,int m,int p,int n) {
    if(m<-2000 || m>2000 || n<1 || n>128 || p<0 || p>24) return 0;
    int mem=scratch_mark();
    Big *a=scratch_try((p+2)*sizeof(Big));
    if(!a) return 0;
    set(a+p,1);
    for(int i=0;i<n;i++) {
        tick();
        for(int j=0;j<=p;j++) {
            a[p+1]=a[j+1];
            if(!scale_by(a+j,m-i) || (j<p && (!scale_by(a+p+1,j+1) ||
               !plus(a+j,a+p+1,false)))) { scratch_release(mem);return 0; }
        }
    }
    E y=integer(0);
    for(int j=p;j>=0;j--) {
        E v=number(a+j);
        y=add(v,mul(y,logarithm));
    }
    scratch_release(mem);
    return y;
}
