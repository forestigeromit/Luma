/* Sparse polynomial descent on Y^2=P(x), W=(U+VY)/C.
   Here g=(A+BY)/(Q C^2). Divide A and B by Q exactly, keeping the
   proper remainder for the logarithmic pullback. The degree of A or
   B can be much larger than the degrees of the field generators.
   Store terms x^i Y^r under the key 2*i+r, r=0,1. No gaps are filled.
   Only the two polynomial parts use these keys during reduction. */
#include "risch_surd626.h"

enum { TERMS=96, MAX_POWER=INT32_MAX/2-4*ROOT_DEG };
struct SurdHigh { int n,key[TERMS]; E coeff[TERMS]; };

bool surd_add626(SurdHigh *p,int row,int degree,E a) {
    if(op(a)!=NUM || degree<0 || degree>MAX_POWER) return false;
    if(!num(a)) return true;
    int key=degree*2+row,i=0;
    while(i<p->n && p->key[i]>key) i++;
    if(i<p->n && p->key[i]==key) {
        a=add(a,p->coeff[i]);
        if(op(a)!=NUM) return false;
        if(num(a)) { p->coeff[i]=a; return true; }
        for(p->n--; i<p->n; i++) {
            p->key[i]=p->key[i+1];
            p->coeff[i]=p->coeff[i+1];
        }
    } else {
        if(p->n==TERMS) return false;
        for(int j=p->n++; j>i; j--) {
            p->key[j]=p->key[j-1];
            p->coeff[j]=p->coeff[j-1];
        }
        p->key[i]=key;
        p->coeff[i]=a;
    }
    return true;
}
int surd_degree626(const SurdHigh *p,int row) {
    for(int i=0;i<p->n;i++) if((p->key[i]&1)==row) return p->key[i]/2;
    return -1;
}
E surd_at626(const SurdHigh *p,int row,int degree) {
    int key=degree*2+row;
    for(int i=0;i<p->n && p->key[i]>=key;i++)
        if(p->key[i]==key) return p->coeff[i];
    return integer(0);
}

typedef struct { E a; int degree,row; } Term;
static bool factor(E f,E x,E y,Term *t) {
    tick();
    if(f==y) return ++t->row<=1;
    int k=op(f);
    if(k==NUM) return op(t->a=mul(t->a,f))==NUM;
    if(k==NEG) {
        t->a=neg(t->a);
        return op(t->a)==NUM && factor(left(f),x,y,t);
    }
    if(k==MUL) return factor(left(f),x,y,t) && factor(right(f),x,y,t);
    if(f==x) return ++t->degree<=MAX_POWER;
    if(k!=POW || left(f)!=x || cas_exact_den(right(f))!=1) return false;
    int n=num(right(f));
    if(n<0 || n>MAX_POWER-t->degree) return false;
    t->degree+=n;
    return true;
}
static bool read_terms(SurdHigh *p,E f,E x,E y,Term t) {
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==ADD || k==SUB) {
        if(!read_terms(p,a,x,y,t)) return false;
        if(k==SUB) t.a=neg(t.a);
        return op(t.a)==NUM && read_terms(p,b,x,y,t);
    }
    if(k==NEG) {
        t.a=neg(t.a);
        return op(t.a)==NUM && read_terms(p,a,x,y,t);
    }
    if(k==MUL) {
        Term u=t;
        if(factor(a,x,y,&u)) return read_terms(p,b,x,y,u);
        return factor(b,x,y,&t) && read_terms(p,a,x,y,t);
    }
    if(k==DIV && cas_exact_num(b)) {
        t.a=divide(t.a,b);
        return op(t.a)==NUM && read_terms(p,a,x,y,t);
    }
    return factor(f,x,y,&t) && surd_add626(p,t.row,t.degree,t.a);
}

SurdHigh *surd_split626(E f,E x,E y,const QPoly *c,QPoly *q,QPoly *h,QPoly *r) {
    if(scratch_available()<2*sizeof(SurdHigh)+2800) return NULL;
    SurdHigh *p=scratch_try(sizeof *p);
    int mem=scratch_mark();
    SurdHigh *s=scratch_try(sizeof *s);
    E numerator=op(f)==DIV?left(f):f;
    if(!p || !s || !read_terms(s,numerator,x,y,(Term){integer(1),0,0}) ||
       !s->n || s->key[0]/2<=ROOT_DEG) return NULL;
    if(op(f)==DIV) {
        QFrac b;
        if(!qf_read(right(f),x,&b) || qp_zero(&b.p) || b.q.d) return NULL;
        *q=b.p;
        if(!qp_scale(q,divide(integer(1),b.q.c[0]))) return NULL;
    } else qp_set(q,integer(1));
    if(c->d && (!qp_div(q,q,c) || !qp_div(q,q,c))) return NULL;
    for(int i=0;i<2;i++) {
        qp_set(h+i,integer(0));
        qp_set(r+i,integer(0));
    }
    /* Every iteration emits one new quotient term. Stop if the exact
       quotient gets too dense, regardless of its leading degree. */
    while(s->n) {
        tick();
        int key=s->key[0],i=key/2,row=key&1,d=i-q->d;
        E a=s->coeff[0];
        if(d<0) break;
        a=divide(a,q->c[q->d]);
        if(op(a)!=NUM) return NULL;
        if(d>ROOT_DEG) {
            if(!surd_add626(p,row,d,a)) return NULL;
        } else {
            QPoly u;
            qp_set(&u,a);
            if(!qp_addmul(h+row,&u,d,integer(1))) return NULL;
        }
        for(int j=q->d;j>=0;j--) if(num(q->c[j]) &&
            !surd_add626(s,row,d+j,mul(neg(a),q->c[j]))) return NULL;
        if(s->n && s->key[0]>=key) return NULL;
    }
    for(int i=0;i<s->n;i++) {
        QPoly u;
        qp_set(&u,s->coeff[i]);
        if(!qp_addmul(r+(s->key[i]&1),&u,s->key[i]/2,integer(1))) return NULL;
    }
    scratch_release(mem);
    return p;
}

