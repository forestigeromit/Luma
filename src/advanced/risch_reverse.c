/* Reverse substitution through a tower of affine square roots.
   Write u=r_0, r_i^2=a_i+b_i*r_(i+1), r_L^2=w(x), z=u^2.
   Invert the tower by polynomial squaring to get w=P(z)/D. For
   f=C w' u^m, a primitive is
       C u^m/D * sum_j 2j P_j z^j/(2j+m).
   We require odd m, so no denominator can vanish. Re-express the
   polynomial in the original tower before returning: expanding powers
   of u directly can lose dozens of digits through cancellation.
   The identities use the actual radicals, never sqrt(v^2)=v. */
#include "integrate.h"

enum { LEVELS=7, LIMBS=20, BASE=1000000000 };
typedef struct { int32_t d[LIMBS]; } Big;
typedef struct { int a,b; E root; } Step;
typedef struct {
    E x,u,w,weight;
    int m,n;
    Step steps[LEVELS];
} Tower;

/* Signed radix digits keep integer arithmetic exact even beyond WIDE.
   Temporary carries are bounded by BASE^2+2*BASE < INT64_MAX.
   An exhausted coefficient buffer rejects the construction. */
static int length_big(const Big *a) {
    int n=LIMBS;
    while(n && !a->d[n-1]) n--;
    return n;
}
static bool axpy(Big *v,const Big *a,int k) {
    int64_t carry=0;
    int n=length_big(a);
    for(int i=0;i<n || carry;i++) {
        if(i==LIMBS) return false;
        int64_t t=v->d[i]+(int64_t)a->d[i]*k+carry;
        v->d[i]=t%BASE;
        carry=t/BASE;
    }
    return true;
}
static bool product_add(Big *v,const Big *a,const Big *b) {
    int n=length_big(a),m=length_big(b);
    for(int i=0;i<n;i++) if(a->d[i]) {
        tick();
        int64_t carry=0;
        for(int j=0;j<m || carry;j++) {
            if(i+j>=LIMBS) return false;
            int64_t t=v->d[i+j]+carry;
            if(j<m) t+=(int64_t)a->d[i]*b->d[j];
            v->d[i+j]=t%BASE;
            carry=t/BASE;
        }
    }
    return true;
}
static int quotient(Big *q,const Big *a,int k) {
    int64_t rem=0;
    for(int i=LIMBS-1;i>=0;i--) {
        int64_t t=rem*BASE+a->d[i];
        if(q) q->d[i]=t/k;
        rem=t%k;
    }
    return (int)rem;
}
static E times_expr(E a,E b) {
    if(isint(a,0) || isint(b,1)) return a;
    if(isint(b,0) || isint(a,1)) return b;
    return node(MUL,a,b);
}
static E plus_expr(E a,E b) {
    return isint(a,0)?b:isint(b,0)?a:node(ADD,a,b);
}
static E render(const Big *a) {
    int n=length_big(a);
    if(!n) return integer(0);
    int sign=a->d[n-1]<0?-1:1;
    Big t={0};
    int carry=0;
    for(int i=0;i<n;i++) {
        int v=sign*a->d[i]+carry;
        carry=v<0?-1:0;
        t.d[i]=v<0?v+BASE:v;
    }
    n=length_big(&t);
    if(n<=2) return integer64(sign*((int64_t)t.d[1]*BASE+t.d[0]));
    E y=cas_radix9((const uint32_t *)t.d,n);
    return sign<0?node(NEG,y,0):y;
}

/* Taylor shift, then separate even and odd powers. The strided slices
   are disjoint, so the entire conversion uses a single coefficient row. */
static bool convert(const Tower *t,Big *c,int stride,int d,int level) {
    if(!d || level==t->n) return true;
    Step s=t->steps[level];
    for(int i=1;i<=d;i++) {
        tick();
        for(int j=d-1;j>=i-1;j--)
            if(!axpy(c+j*stride,c+(j+1)*stride,s.a)) return 0;
    }
    if(s.b!=1) for(int j=1;j<=d;j++)
        for(int i=0;i<j;i++) {
            Big *a=c+j*stride;
            if(!axpy(a,a,s.b-1)) return 0;
        }
    return convert(t,c,2*stride,d/2,level+1) &&
           convert(t,c+stride,2*stride,(d-1)/2,level+1);
}
static E assemble(const Tower *t,const E *c,int stride,int d,int level) {
    if(!d) return *c;
    if(level==t->n) return plus_expr(*c,times_expr(t->w,c[stride]));
    E l=assemble(t,c,2*stride,d/2,level+1);
    E r=assemble(t,c+stride,2*stride,(d-1)/2,level+1);
    return plus_expr(l,times_expr(t->steps[level].root,r));
}

static E polynomial(const Tower *t,E scale) {
    int degree=1<<t->n,d=1;
    E *values=scratch_try((degree+1)*sizeof(E));
    if(!values) return 0;
    int top=scratch_mark();
    Big *p=scratch_try((degree+1)*sizeof(Big));
    if(!p) return 0;
    p[1].d[0]=1;
    Big den={{1}},lcm={{1}};
    for(int i=0;i<t->n;i++) {
        Step step=t->steps[i];
        if(!axpy(p,&den,-step.a) || !axpy(&den,&den,step.b-1)) return 0;
        /* Descend so that p[j] and p[k-j] are still the old entries. */
        for(int k=2*d;k>=0;k--) {
            Big a={0};
            for(int j=k>d?k-d:0;j<=k && j<=d;j++)
                if(!product_add(&a,p+j,p+k-j)) return 0;
            p[k]=a;
        }
        d*=2;
        Big b={0};
        if(!product_add(&b,&den,&den)) return 0;
        den=b;
    }
    for(int j=1;j<=d;j++) if(length_big(p+j)) {
        int k=2*j+t->m;
        if(k<0) k=-k;
        int a=k,b=quotient(NULL,&lcm,k);
        while(b) { int r=a%b; a=b; b=r; }
        if(!axpy(&lcm,&lcm,k/a-1)) return 0;
    }
    memset(p,0,sizeof(Big));
    for(int j=1;j<=d;j++) if(length_big(p+j)) {
        Big q,b={0};
        if(quotient(&q,&lcm,2*j+t->m) || !product_add(&b,p+j,&q) ||
           !axpy(&b,&b,2*j-1)) return 0;
        p[j]=b;
    }
    Big common={0};
    if(!product_add(&common,&lcm,&den)) return 0;
    if(!convert(t,p,1,d,0)) return 0;
    /* Emit one contiguous section at a time. The unconsumed
       coefficients remain live until the last reference is copied. */
    for(int j=d;j>=0;j--) {
        values[j]=render(p+j);
        if(j && !(j%32)) p=scratch_shrink(p,j*sizeof(Big));
    }
    scratch_release(top);
    E y=assemble(t,values,1,d,0);
    E a=times_expr(scale,power(t->u,integer(t->m)));
    return node(DIV,times_expr(a,y),render(&common));
}

static bool small(E v) {
    return cas_exact_den(v)==1 && num(v)>=-64 && num(v)<=64;
}
static bool layer(E f,Step *s) {
    int k=op(f);
    s->a=0; s->b=1;
    if(k==ADD || k==SUB) {
        if(small(left(f))) {
            s->a=num(left(f)); s->b=k==SUB?-1:1; f=right(f);
        } else if(small(right(f))) {
            s->a=num(right(f))*(k==SUB?-1:1); f=left(f);
        } else return false;
    }
    if(op(f)==NEG) { s->b=-s->b; f=left(f); }
    if(op(f)==MUL) {
        if(small(left(f))) { s->b*=num(left(f)); f=right(f); }
        else if(small(right(f))) { s->b*=num(right(f)); f=left(f); }
        else return false;
    }
    s->root=f;
    return s->b && op(f)==SQRT;
}
static bool collect(Tower *t,E f,int sign,int depth) {
    if(depth>16) return false;
    int k=op(f);
    if(k==NEG) { t->weight=neg(t->weight); return collect(t,left(f),sign,depth+1); }
    if(k==MUL || k==DIV)
        return collect(t,left(f),sign,depth+1) &&
               collect(t,right(f),k==MUL?sign:-sign,depth+1);
    E root=f;
    int m=sign;
    if(k==POW && small(right(f))) {
        root=left(f);
        m*=num(right(f));
    }
    if(op(root)==SQRT && depends(root,t->x)) {
        if(t->u || m%2==0) return false;
        t->u=root;
        t->m=m;
    } else t->weight=binary(sign>0?MUL:DIV,t->weight,f);
    return true;
}
static E coefficient(E *f) {
    E c=integer(1);
    for(;;) {
        int k=op(*f);
        if(k==NEG) { c=neg(c); *f=left(*f); }
        else if(k==MUL && op(left(*f))==NUM) { c=mul(c,left(*f)); *f=right(*f); }
        else if((k==MUL || k==DIV) && op(right(*f))==NUM) {
            c=binary(k,c,right(*f)); *f=left(*f);
        } else break;
    }
    return c;
}
/* Check the differentiation vocabulary and bound the size of the
   repeated base before constructing any additional nodes. */
static bool regular(E f,int depth) {
    if(depth>18) return false;
    int k=op(f);
    if(k<ADD) return k==NUM || k==WIDE || k==VAR || k==PI || k==EULER;
    if(k>NEG && !(k>=SIN && k<=LOG)) return false;
    if(k==POW && op(right(f))!=NUM) return false;
    return regular(left(f),depth+1) && (!right(f) || regular(right(f),depth+1));
}
/* Bound the printed tree, including repeated references, and keep
   its depth below the parser limit. A long result is an ordinary miss. */
static bool fits(E f,int *room,int depth) {
    if(depth>72) return false;
    int k=op(f);
    *room-=k==NUM?(den(f)==1?11:24):k==WIDE?20:k<ADD?2:k<=NEG?3:8;
    if(*room<0) return false;
    return k<ADD || (fits(left(f),room,depth+1) &&
                     (!right(f) || fits(right(f),room,depth+1)));
}
static bool has_root(E f,int depth) {
    if(depth>16) return false;
    int k=op(f);
    if(k==MUL || k==DIV)
        return has_root(left(f),depth+1) || has_root(right(f),depth+1);
    if(k==NEG) return has_root(left(f),depth+1);
    return k==SQRT || (k==POW && op(left(f))==SQRT);
}
static E reverse_form(E f,E x) {
    if(!has_root(f,0)) return 0;
    Tower t={.x=x,.weight=integer(1)};
    if(!collect(&t,f,1,0) || !t.u) return 0;
    E w=left(t.u);
    Step step;
    while(layer(w,&step)) {
        if(t.n==LEVELS) return 0;
        t.steps[t.n++]=step;
        w=left(step.root);
    }
    if(!t.n || !regular(w,0)) return 0;
    t.w=w;
    E a=t.weight,b=diff(w,x),scale;
    if(op(b)==NUM && num(b) && !depends(a,x)) scale=divide(a,b);
    else {
        E v=coefficient(&a),u=coefficient(&b);
        if(!same(a,b) || isint(b,0) || op(u)!=NUM || !num(u)) return 0;
        scale=divide(v,u);
    }
    if(op(scale)!=NUM && op(scale)!=WIDE) return 0;
    int room=CAS_INPUT-128;
    E y=polynomial(&t,scale);
    return y && fits(y,&room,0)?y:0;
}
E risch_reverse(E f,E x) {
    CasCheckpoint check_save=cas_checkpoint();
    int save=check_save.pool,mem=check_save.mem;
    E y=reverse_form(f,x);
    scratch_release(mem);
    return retain_expr(save,y);
}
