/* Recursive rational Risch equations on a checked differential tower.
   Each level first removes the normal finite poles. On a logarithmic
   level the remaining equations are triangular. On an exponential
   level independent Laurent coefficients satisfy shifted equations.
   A failure of a bounded search is never a negative certificate. */
#include "dfield.h"

static E z(void) { return integer(0); }
static bool zero(E a) { return isint(a,0); }
static E solve(Field *parent,E a,E b,bool *proved);

typedef struct {
    int lo,hi;
    E c[DF_SIZE];
} Series;
static E at(const Series *p,int i) {
    return i<p->lo || i>p->hi?z():p->c[i-p->lo];
}
static bool series(Field *k,E f,Series *p) {
    int mem=scratch_mark();
    Frac *r=scratch(sizeof *r);
    if(!field_expand(k,f,r) || (!k->exp && r->q.d)) return false;
    for(int i=0;i<r->q.d;i++) if(!zero(r->q.c[i])) return false;
    p->lo=-r->q.d;
    p->hi=r->p.d+p->lo;
    for(int i=0;i<=r->p.d;i++)
        p->c[i]=field_calc(k,DIV,r->p.c[i],r->q.c[r->q.d]);
    scratch_release(mem);
    return !k->bad;
}

/* Dy + c h = b for a logarithm t with Dt=h. The normal simple-pole
   parts must be proportional over the constant field. The remaining
   equation must have a rational solution in the preceding field.
   At the bottom, use x itself as an ordinary generator with Dx=1. */
static E parameter(Field *k,E b,E *c,bool *proved) {
    *c=z();
    if(zero(b)) return z();
    Field bottom={.x=var('!'),.t=k->x,.h=integer(1)};
    Field *p=k->lower?k->lower:&bottom;
    int mem=scratch_mark();
    E rest,rb,h,rh;
    E y=field_split(p,b,0,&rest,&rb,proved);
    if(!y || p->bad) return 0;
    E v=field_split(p,k->h,0,&h,&rh,proved);
    if(!v || p->bad) return 0;
    if(zero(rh)) {
        if(!zero(rb)) { *proved=true; return 0; }
        if(k->lower && p->exp && !depends(k->h,p->t)) {
            /* An unrelated exponential cannot affect the constant
               sought for the logarithm. Its nonzero modes still have
               to solve their own differential equations exactly. */
            Series *m=scratch(sizeof *m);
            if(!series(p,rest,m)) return 0;
            for(int i=m->lo;i<=m->hi;i++) if(i && !zero(at(m,i))) {
                E rate=field_calc(p,MUL,integer(i),p->h);
                if(p->bad) return 0;
                E t=solve(p,rate,at(m,i),proved);
                if(!t) return 0;
                y=cas_add_mul(y,t,cas_pow_int(p->t,i));
            }
            E b0=at(m,0);
            scratch_release(mem);
            Field lower=*k;
            lower.lower=p->lower;
            E t=parameter(&lower,b0,c,proved);
            return t && !lower.bad?add(y,t):0;
        }
        /* The logarithm may have been introduced after an unrelated
           generator. A solution with c=0 remains valid, but insufficiency
           of that ansatz cannot exclude solutions with c nonzero. */
        bool ignored=false;
        E t=solve(k,z(),rest,&ignored);
        scratch_release(mem);
        return t?add(y,t):0;
    }
    E r=field_calc(k,DIV,rb,rh);
    if(k->bad) return 0;
    if(op(r)!=NUM) { *proved=true; return 0; }
    *c=r;
    E b0=field_calc(k,SUB,rest,field_calc(k,MUL,h,r));
    if(k->bad) return 0;
    scratch_release(mem);
    E t=solve(k,z(),b0,proved);
    return t?add(cas_sub_mul(y,r,v),t):0;
}
static E mode(Field *k,E a,int n) {
    return field_calc(k,ADD,a,field_calc(k,MUL,integer(n),k->h));
}
static E term(E t,E c,int n) {
    return n==0?c:mul(c,cas_pow_int(t,n));
}

/* If a is a polynomial of positive degree, the leading term of a*y
   determines the leading coefficient of y. A logarithmic generator
   cannot have negative polynomial degrees. For exponentials, a negative
   Laurent part can force termination at the other end as well. */
static E descending(Field *k,const Series *a,const Series *b,bool *proved) {
    int lo=a->lo;
    while(lo<a->hi && zero(at(a,lo))) lo++;
    int base=b->lo;
    while(base<b->hi && zero(at(b,base))) base++;
    int dir=a->hi>0?1:-1, lead=dir>0?a->hi:lo;
    if(!lead || (!k->exp && dir<0)) return 0;
    int first=dir>0?b->hi:base;
    int bound=!k->exp?0:lo<0 && a->hi>0?base-lo: -DF_MAX;
    bool certain=!k->exp || (lo<0 && a->hi>0);
    if(dir<0) bound=DF_MAX;
    /* If a has no constant mode, an additional lowest (or highest)
       nonzero y_n would solve D y_n + n h y_n = 0. For n != 0 that
       would put t^n in the coefficient field, contradicting the
       independence check. Mode zero can be a nonzero constant. */
    if(k->exp && lo>0) { bound=base<0?base:0; certain=true; }
    if(k->exp && a->hi<0) { bound=b->hi>0?b->hi:0; certain=true; }
    if(k->exp && (lo==0 || a->hi==0)) {
        certain=true;
        bound=field_resonance(k,at(a,0),integer(1),dir>0?base:b->hi,dir<0,&certain);
        if(k->bad) return 0;
        if(!certain) bound=dir>0?-DF_MAX:DF_MAX;
    }
    /* The finite recurrence is also useful in one-sided cases where
       determining a possible resonant last degree would require a
       separate logarithmic-derivative problem. */
    E *r=scratch((2*DF_SIZE+1)*sizeof *r);
    r+=DF_SIZE;
    for(int j=-DF_SIZE;j<=DF_SIZE;j++) r[j]=at(b,j);
    E y=z();
    for(int j=first;j>=-DF_SIZE && j<=DF_SIZE;j-=dir) {
        if(zero(r[j])) continue;
        int n=j-lead;
        if(dir*(n-bound)<0) {
            if(certain) *proved=true;
            return 0;
        }
        if(n < -DF_MAX || n>DF_MAX || n+lo < -DF_SIZE || n+a->hi>DF_SIZE) return 0;
        E c=field_calc(k,DIV,r[j],at(a,lead));
        if(k->bad) return 0;
        y=add(y,term(k->t,c,n));
        for(int i=lo;i<=a->hi;i++) if(!zero(at(a,i)))
            r[n+i]=field_calc(k,SUB,r[n+i],field_calc(k,MUL,c,at(a,i)));
        r[n]=field_calc(k,SUB,r[n],field_diff(k,c));
        if(n) {
            int d=k->exp?n:n-1;
            r[d]=field_calc(k,SUB,r[d],field_calc(k,MUL,mode(k,z(),n),c));
        }
        if(k->bad || !zero(r[j])) return 0;
    }
    return y;
}

/* At the outermost level degree zero can have elementary logarithmic
   terms. Pass that one coefficient back to the full integrator. All
   inner solutions must stay in the rational tower. */
static E polynomial(Field *k,E rate,E rhs,E *tail,bool *proved) {
    Series *p=scratch(sizeof *p);
    if(!series(k,rhs,p)) return 0;
    if(depends(rate,k->t)) {
        Series *a=scratch(sizeof *a);
        if(!series(k,rate,a)) return 0;
        return descending(k,a,p,proved);
    }
    E y=z(),next=z();
    int end=p->lo<0?p->lo:0;
    for(int i=p->hi<0?0:p->hi;i>=end;i--) {
        E b=at(p,i);
        if(!k->exp && !zero(next)) {
            E u=field_calc(k,MUL,mode(k,z(),i+1),next);
            b=field_calc(k,SUB,b,u);
            if(k->bad) return 0;
        }
        if(i==0 && tail) { *tail=b; continue; }
        int mem=scratch_mark();
        E c=z(),v;
        if(k->exp) {
            E a=mode(k,rate,i);
            if(k->bad) return 0;
            v=solve(k,a,b,proved);
        } else if(zero(rate)) {
            v=parameter(k,b,&c,proved);
            if(v && !zero(c)) {
                E scale=field_calc(k,DIV,c,integer(i+1));
                y=add(y,term(k->t,scale,i+1));
            }
        } else {
            /* A nonzero rate enters this recursion only as the
               logarithmic derivative of a nonconstant Laurent
               monomial in the higher exponential generators. Shifting
               another exponential mode multiplies that monomial by a
               power of a new independent generator. A homogeneous
               solution in the lower field would make the product a
               constant, contradicting the checked tower. Thus no
               extra degree in this primitive can occur. */
            v=solve(k,rate,b,proved);
        }
        scratch_release(mem);
        if(!v || k->bad) return 0;
        if(!zero(v)) y=add(y,term(k->t,v,i));
        next=v;
    }
    return y;
}
static E solve(Field *parent,E a,E b,bool *proved) {
    tick();
    if(zero(b)) return z();
    Field *k=parent->lower;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E y=0;
    if(!k) {
        int state=rational_rde(a,b,parent->x,&y);
        if(state==2) *proved=true;
        if(state!=1) y=0;
    } else {
        E tail,r;
        if(depends(a,k->t)) {
            int tmp=scratch_mark();
            y=field_pole_rde(k,a,b,proved);
            scratch_release(tmp);
            if(y || *proved || k->bad) return retain_expr(saved,y);
            rewind_pool(saved);
        }
        E u=field_split(k,b,a,&tail,&r,proved);
        if(!u || k->bad) return 0;
        if(!zero(r)) { *proved=true; return 0; }
        E v=polynomial(k,a,tail,NULL,proved);
        if(v && !k->bad) y=add(u,v);
    }
    scratch_release(mem);
    return retain_expr(saved,y);
}
E field_integrate(Field *k,E f,E *tail,bool *proved) {
    E p;
    E u=field_split(k,f,0,&p,NULL,proved);
    if(!u || k->bad) return 0;
    if(zero(p)) { *tail=z(); return u; }
    E v=polynomial(k,z(),p,tail,proved);
    return v && !k->bad?add(u,v):0;
}
