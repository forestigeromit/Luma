/* Exact part of a repeated pole in a composite differential extension.
   For B N / Q^(k+1), seek B U / Q^k by coefficient comparison in
   N = Q U' + (Q DB/B - k DQ) U. Also try B U / Q^(k+1) when N has
   its own poles. U may live in a lower extension if its derivative
   satisfies the same identity. The monomials may have arbitrary
   algebraic relations: this is a sufficient condition only. A failed
   comparison can never establish non-elementarity. */
#include "qfield.h"

enum { ROWS=40 };
typedef struct { E key,c[3]; } Row;
typedef struct { E x; int n,budget; Row rows[ROWS]; } System;
typedef struct Factor { E e; bool inverse; const struct Factor *next; } Factor;

bool risch_candidate617(E e,int depth,int *budget) {
    if(!depth || --*budget<0) return false;
    int k=op(e);
    if(k==VAR || k==NUM || k==PI || k==EULER) return true;
    if(k==POW && op(left(e))==NUM && num(left(e))<=0 && op(right(e))!=NUM) return false;
    if(!(k>=ADD && k<=NEG) && !(k>=SIN && k<=SQRT)) return false;
    return risch_candidate617(left(e),depth-1,budget)
        && (!right(e) || risch_candidate617(right(e),depth-1,budget));
}

static bool coefficient(E e,E x) {
    if(e==x || op(e)==VAR || op(e)==NUM || op(e)==PI || op(e)==EULER) return true;
    int k=op(e);
    if(k<ADD || k>NEG) return false;
    if(k==POW && (cas_exact_den(right(e))!=1)) return false;
    return coefficient(left(e),x) && (!right(e) || coefficient(right(e),x));
}

/* Intern unordered products as sorted lists of signed factors. Leave
   inverse sums intact to avoid expanding a common denominator. */
static E insert(E key,E id) {
    return !key || id<=left(key) ? cons(id,key) : cons(left(key),insert(right(key),id));
}

/* An atom found only in N can instead belong to a lower coefficient
   field: its derivative is still checked when verifying the solution. */
static bool present(const System *s,E id) {
    for(int i=0;i<s->n;i++)
        for(E p=s->rows[i].key;p;p=right(p)) if(left(p)==id) return true;
    return false;
}

static bool collect(System *s,int col,E e,bool inverse,const Factor *tail,E key,E c,int depth) {
    tick();
    if(!depth || --s->budget<0) return false;
    int k=op(e);
    if(coefficient(e,s->x)) {
        if(inverse && isint(e,0)) return false;
        c=binary(inverse?DIV:MUL,c,e);
    } else if(k==MUL || k==DIV) {
        Factor next={right(e),inverse!=(k==DIV),tail};
        return collect(s,col,left(e),inverse,&next,key,c,depth-1);
    } else if(k==NEG) {
        return collect(s,col,left(e),inverse,tail,key,neg(c),depth-1);
    } else if(!inverse && (k==ADD || k==SUB)) {
        return collect(s,col,left(e),false,tail,key,c,depth-1)
            && collect(s,col,right(e),false,tail,key,k==ADD?c:neg(c),depth-1);
    } else {
        if(k==POW && cas_exact_den(right(e))>1 &&
           num(right(e))<0 && num(right(e))!=INT32_MIN) {
            e=power(left(e),neg(right(e)));
            inverse=!inverse;
        }
        E id=inverse?node(PAIR,e,0):e;
        if(col==2 && !present(s,id)) c=binary(inverse?DIV:MUL,c,e);
        else key=insert(key,id);
    }
    if(tail) return collect(s,col,tail->e,tail->inverse,tail->next,key,c,depth-1);
    int i=0;
    while(i<s->n && s->rows[i].key!=key) i++;
    if(i==s->n) {
        if(i==ROWS) return false;
        s->rows[i].key=key;
        for(int j=0;j<3;j++) s->rows[i].c[j]=integer(0);
        s->n++;
    }
    E *out=s->rows[i].c+col;
    *out=add(*out,c);
    return true;
}

static bool generators(E f,E *g,int *n) {
    int k=op(f);
    if(k==NUM) return true;
    if(k>=ADD && k<=NEG && (k!=POW || (cas_exact_den(right(f))==1)))
        return generators(left(f),g,n) && (!right(f) || generators(right(f),g,n));
    for(int i=0;i<*n;i++) if(g[i]==f) return true;
    if(*n==QF_DIM) return false;
    g[(*n)++]=f;
    return true;
}

static bool rational(E f,E x,QFrac *r) {
    return rational_parts(f,x,r->p.c,&r->p.d,r->q.c,&r->q.d) && qf_reduce(r);
}

bool risch_identity611(E f,E x) {
    if(op(f)==NUM) return isint(f,0);
    QFrac r;
    if(contains_kind(f,REAL)) return false;
    if(rational(f,x,&r)) return qp_zero(&r.p);
    E g[QF_DIM];
    int n=0;
    return scratch_available()>12000 && generators(f,g,&n) && qf_multivariate(f,g,n)==1;
}

static E recover(System *s) {
    QFrac r;
    /* A row without U' is a one-step elimination. Otherwise use a
       nonzero minor. Only divide by certified nonzero rational functions. */
    int tries=0;
    for(int phase=0;phase<3;phase++) for(int i=0;i<s->n;i++) {
        E *a=s->rows[i].c;
        if(phase<2 && (op(a[1])==NUM)!=(phase==0)) continue;
        for(int j=phase<2?-1:0;j<(phase<2?0:i);j++) {
            E d,p;
            if(j<0) {
                if(!isint(a[0],0)) continue;
                d=a[1]; p=a[2];
            } else {
                E *b=s->rows[j].c;
                if(isint(a[0],0) || isint(b[0],0)) continue;
                d=sub(mul(a[0],b[1]),mul(b[0],a[1]));
                p=sub(mul(a[0],b[2]),mul(b[0],a[2]));
            }
            if(isint(d,0) || isint(p,0)) continue;
            if(++tries>12) return 0;
            if(!rational(d,s->x,&r) || qp_zero(&r.p)) continue;
            d=qf_expr(&r,s->x);
            if(op(p)==DIV && op(d)==DIV && right(p)==right(d)) {
                p=left(p); d=left(d);
            }
            E u=divide(p,d);
            if(rational(u,s->x,&r)) u=qf_expr(&r,s->x);
            else if(op(d)!=NUM) continue;
            return u;
        }
    }
    return 0;
}

static E solve(System *s,E a,E v,E n) {
    E cols[]={a,v,n};
    s->budget=750;
    s->n=0;
    for(int i=0;i<3;i++)
        if(!collect(s,i,cols[i],false,NULL,0,integer(1),36)) return 0;
    if(s->n<2) return 0;
    for(int i=0;i<s->n;i++) for(int j=0;j<3;j++)
        if(contains_kind(s->rows[i].c[j],REAL)) return 0;
    E u=recover(s);
    if(!u || contains_kind(u,REAL)) return 0;
    E du=diff(u,s->x);
    if(contains_kind(du,REAL)) return 0;
    for(int i=0;i<s->n;i++) {
        E *c=s->rows[i].c;
        int saved=mark();
        if(!risch_identity611(sub(add(mul(c[0],du),mul(c[1],u)),c[2]),s->x)) return 0;
        rewind_pool(saved);
    }
    return u;
}

/* Split out a product B of exponentials with known logarithmic derivatives. */
static E split(E f,E x,E *b,E *rate) {
    if(op(f)==MUL) {
        E l=split(left(f),x,b,rate);
        return mul(l,split(right(f),x,b,rate));
    }
    E d;
    if(op(f)==EXP) d=diff(left(f),x);
    else if(op(f)==POW && cas_exact_num(left(f))>0 && depends(right(f),x))
        d=mul(unary(LOG,left(f)),diff(right(f),x));
    else return f;
    *b=mul(*b,f);
    *rate=add(*rate,d);
    return integer(1);
}

/* Remove only literal factors of the existing denominator, without
   expanding the powers in (A'Q^m-m A Q^(m-1) Q')/Q^(2m).
   For each summand inspect a single factored occurrence. */
static E peel(E f,E q,int *n) {
    int k=op(f);
    if(k==POW && left(f)==q && cas_exact_den(right(f))==1 &&
       num(right(f))>0) {
        *n=num(right(f));
        return integer(1);
    }
    if(k!=MUL) return f;
    E a=peel(left(f),q,n);
    if(*n) return mul(a,right(f));
    E b=peel(right(f),q,n);
    return *n?mul(a,b):f;
}
E risch_exact611(E f,E x) {
    if(op(f)!=DIV && op(f)!=MUL) return 0;
    E p=op(f)==DIV?left(f):f, d=op(f)==DIV?right(f):integer(1);
    int budget=240;
    if((op(p)!=ADD && op(p)!=SUB && op(p)!=MUL) || scratch_available()<5600
       || !risch_candidate617(f,26,&budget)) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    System *s=scratch_try(sizeof *s);
    if(!s) return 0;
    s->x=x;
    E y=0,b=integer(1),rate=integer(0),n=split(p,x,&b,&rate);
    E q=d,k=integer(1);
    if(op(d)==POW && cas_exact_den(right(d))==1) {
        q=left(d); k=right(d);
    }
    if((op(n)==ADD || op(n)==SUB) && !coefficient(q,x) && num(k)>1 && depends(q,x)) {
        int i=0,j=0;
        E a=peel(left(n),q,&i),h=peel(right(n),q,&j);
        int common=i<j?i:j;
        if(common>0 && common<num(k)-1) {
            a=mul(a,cas_pow_int(q,i-common));
            h=mul(h,cas_pow_int(q,j-common));
            n=binary(op(n),a,h);
            k=integer(num(k)-common);
            d=power(q,k);
        }
        E m=sub(k,integer(1));
        E u=solve(s,q,sub(mul(q,rate),mul(m,diff(q,x))),n);
        if(u) y=divide(mul(u,b),power(q,m));
    }
    if(!y && !isint(b,1) && (op(n)==ADD || op(n)==SUB)) {
        E v=isint(q,1)?rate:sub(rate,mul(k,divide(diff(q,x),q)));
        E u=solve(s,integer(1),v,n);
        if(u) y=divide(mul(u,b),d);
    }
    scratch_release(mem);
    return retain_expr(saved,y);
}
