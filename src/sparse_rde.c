/* Sparse high-degree Risch equations. Use t=a*x+b, L=log|t| or
   log(t), delta=t*d/dt. For Laurent polynomials U(t),B(t,L), solve
   (delta+delta U)Y=tB. No array is indexed by an input exponent. */
#include "integrate.h"

typedef struct { int x,l; E c; } Term;
typedef struct { int n,cap; Term *a; } Terms;
typedef struct { E t,L; } Basis;
static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool in_range(int64_t n) { return n>=-INT32_MAX && n<=INT32_MAX; }
static bool put(Terms *s,int64_t x,int64_t l,E c) {
    if(!in_range(x) || !in_range(l) || op(c)!=NUM) return false;
    if(isint(c,0)) return true;
    for(int i=0;i<s->n;i++) if(s->a[i].x==x && s->a[i].l==l) {
        E sum=add(s->a[i].c,c);
        if(op(sum)!=NUM) return false;
        if(isint(sum,0)) s->a[i]=s->a[--s->n];
        else s->a[i].c=sum;
        return true;
    }
    if(s->n==s->cap) {
        int cap=s->cap?s->cap*2:4;
        Term *a=scratch_try(cap*sizeof *a);
        if(!a) return false;
        if(s->n) memcpy(a,s->a,s->n*sizeof *a);
        s->a=a; s->cap=cap;
    }
    s->a[s->n++]=(Term){(int)x,(int)l,c};
    return true;
}
static E candidate(E f,E x) {
    if(op(f)<ADD) return 0;
    tick();
    if(op(f)==POW && cas_exact_den(right(f))==1 &&
       (num(right(f))>8 || num(right(f))< -8) && depends(left(f),x)) {
        E u=left(f);
        if(op(u)==LOG) u=left(u);
        if(op(u)==ABS) u=left(u);
        return u;
    }
    E u=candidate(left(f),x);
    return u?u:candidate(right(f),x);
}
static bool expand(Basis *k,E f,Terms *p) {
    tick();
    if(f==k->t) return put(p,1,0,one());
    int kind=op(f);
    if(kind==NUM) return put(p,0,0,f);
    if(kind==LOG && (left(f)==k->t ||
       (op(left(f))==ABS && left(left(f))==k->t))) {
        if(k->L && k->L!=f) return false;
        k->L=f;
        return put(p,0,1,one());
    }
    if(kind<ADD || kind>NEG || !expand(k,left(f),p)) return false;
    if(kind==NEG) {
        for(int i=0;i<p->n;i++) p->a[i].c=neg(p->a[i].c);
        return true;
    }
    if(kind==POW) {
        E e=right(f);
        if(p->n!=1 || cas_exact_den(e)!=1) return false;
        Term a=p->a[0];
        p->n=0;
        return put(p,(int64_t)a.x*num(e),(int64_t)a.l*num(e),power(a.c,e));
    }
    Terms *q=scratch_try(sizeof *q);
    if(!q || !expand(k,right(f),q)) return false;
    if(kind==ADD || kind==SUB) {
        for(int j=0;j<q->n;j++) {
            Term b=q->a[j];
            if(!put(p,b.x,b.l,kind==ADD?b.c:neg(b.c))) return false;
        }
        return true;
    }
    if(kind==DIV && q->n!=1) return false;
    int sign=kind==DIV?-1:1;
    Terms a=*p;
    *p=(Terms){0};
    for(int i=0;i<a.n;i++) for(int j=0;j<q->n;j++) {
        Term u=a.a[i],v=q->a[j];
        if(!put(p,u.x+(int64_t)sign*v.x,u.l+(int64_t)sign*v.l,
                binary(kind,u.c,v.c))) return false;
    }
    return true;
}
static E atom(const Basis *k,Term t) {
    E a=t.x?mul(t.c,power(k->t,integer(t.x))):t.c;
    return t.l?mul(a,power(k->L,integer(t.l))):a;
}
static E sum(const Basis *k,const Term *a,int n) {
    if(!n) return z();
    if(n==1) return atom(k,*a);
    E l=sum(k,a,n/2);
    return add(l,sum(k,a+n/2,n-n/2));
}
static int extreme(const Terms *p,int dir) {
    int i=0;
    for(int j=1;j<p->n;j++) {
        int a=p->a[j].x,b=p->a[i].x;
        if((dir>0?a>b:a<b) || (a==b && p->a[j].l>p->a[i].l)) i=j;
    }
    return i;
}
/* Pull a common exponential out of an expanded sum before testing
   individual terms. Non-elementary components can cancel. */
static E factor(E f,E *phase) {
    int opn=op(f);
    tick();
    if(opn==EXP) { *phase=left(f); return one(); }
    if(opn!=NEG && (opn<ADD || opn>DIV)) return f;
    E a=0,b=0;
    E v=factor(left(f),&a);
    if(!v) return 0;
    if(opn==NEG) { *phase=a; return neg(v); }
    E w=factor(right(f),&b);
    if(!w) return 0;
    if(opn==ADD || opn==SUB) {
        if(a!=b) return 0;
        *phase=a;
    } else if(b) *phase=binary(opn==MUL?ADD:SUB,a?a:z(),b);
    else *phase=a;
    if(opn==DIV && isint(w,0)) return 0;
    return binary(opn,v,w);
}
static E solve(Basis *k,E f,E slope,bool *proved) {
    E u=0;
    f=factor(f,&u);
    if(!f) return 0;
    if(u && isint(u,0)) u=0;
    Terms b={0},g={0},y={0};
    if(!expand(k,f,&b)) return 0;
    if(!b.n) return z();
    for(int i=0;i<b.n;i++) {
        Term *p=b.a+i;
        if(p->x==INT32_MAX || (p->l<0 && (u || p->x!=-1))) return 0;
        p->x++;
        p->c=divide(p->c,slope);
        if(op(p->c)!=NUM) return 0;
    }
    if(u) {
        if(!expand(k,u,&g)) return 0;
        for(int i=0;i<g.n;) {
            Term *p=g.a+i;
            if(p->l) return 0;
            if(!p->x) { *p=g.a[--g.n]; continue; }
            p->c=mul(p->c,integer(p->x));
            if(op(p->c)!=NUM) return 0;
            i++;
        }
        if(!g.n) return 0;
    }
    int dir=1;
    int64_t bound=0;
    Term lead={0};
    if(g.n) {
        /* A rational solution has no poles away from t=0. Compare
           both ends of its Laurent support. If delta U has no terms
           at one end, only the zero mode can have zero derivative. */
        int hi=g.a[extreme(&g,1)].x,lo=g.a[extreme(&g,-1)].x;
        if(hi<0) dir=-1;
        lead=g.a[extreme(&g,dir)];
        int last=b.a[extreme(&b,-dir)].x;
        if(hi>0 && lo<0) bound=(int64_t)last-lo;
        else if((dir>0 && last<0) || (dir<0 && last>0)) bound=last;
    }
    E extra=z();
    while(b.n) {
        tick();
        int j=extreme(&b,dir);
        Term v=b.a[j];
        int64_t n=(int64_t)v.x-lead.x;
        if(g.n && (dir>0?n<bound:n>bound)) { *proved=true; return 0; }
        if(!in_range(n)) return 0;
        if(!g.n && !n) {
            b.a[j]=b.a[--b.n];
            if(v.l==-1) extra=mul(v.c,cas_log_abs(k->L));
            else if(v.l==INT32_MAX ||
                    !put(&y,0,v.l+1,divide(v.c,integer(v.l+1)))) return 0;
            continue;
        }
        E c=divide(v.c,g.n?lead.c:integer((int)n));
        if(!put(&y,n,v.l,c)) return 0;
        if(!put(&b,n,v.l,neg(mul(c,integer((int)n))))) return 0;
        if(v.l && !put(&b,n,v.l-1,neg(mul(c,integer(v.l))))) return 0;
        for(int i=0;i<g.n;i++) if(!put(&b,n+g.a[i].x,v.l,neg(mul(c,g.a[i].c)))) return 0;
    }
    if(!k->L) k->L=cas_log_abs(k->t);
    E answer=add(extra,sum(k,y.a,y.n));
    return u?mul(answer,unary(EXP,u)):answer;
}
E sparse_rde(E f,E x,bool *proved) {
    E t=candidate(f,x);
    if(!t) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    if(op(t)>NEG) t=x;
    E slope=t==x?one():diff(t,x);
    if(op(slope)!=NUM || isint(slope,0)) { t=x; slope=one(); }
    Basis k={t,0};
    E y=solve(&k,f,slope,proved);
    scratch_release(mem);
    return retain_expr(saved,y);
}
