/* Polynomial Risch equations with several constant powers and an
   exponential. Work over the parameter polynomial ring so that a
   disappearing leading coefficient cannot create a spurious pole. */
#include "qfield.h"
#define O integer(1)
#define Z integer(0)
enum { MAX_ORDER=22, FACTORS=6 };
typedef struct {
    E x,p,v,logbase,q[FACTORS],s[FACTORS],vars[QF_DIM];
    int n,k,budget;
} Weight;

static bool coefficients(Weight *w,E f) {
    if(--w->budget<0) return false;
    int k=op(f);
    if(f==w->x || k==NUM) return true;
    E a=left(f),b=right(f);
    if(k==NEG || (k==DIV && cas_exact_num(b)) ||
       (k==POW && cas_exact_den(b)==1 && num(b)>0 && num(b)<=MAX_ORDER))
        return coefficients(w,a);
    if(k>=ADD && k<=MUL) return coefficients(w,a) && coefficients(w,b);
    if(k!=VAR && k!=PI && k!=EULER &&
       !((k==SQRT || k==LOG) && cas_exact_num(a)>0)) return false;
    for(int i=0;i<w->n;i++) if(w->vars[i]==f) return true;
    if(w->n>=QF_DIM) return false;
    w->vars[w->n++]=f;
    return true;
}
static bool polynomial(Weight *w,E f) {
    int d=polynomial_order(f,w->x);
    return d>=0 && d<=MAX_ORDER && coefficients(w,f);
}
static bool collect(Weight *w,E f,bool inv) {
    tick();
    if(--w->budget<0) return false;
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==NEG) { w->p=neg(w->p); return collect(w,a,inv); }
    if(k==MUL || k==DIV) return collect(w,a,inv) && collect(w,b,inv^(k==DIV));
    if(k==EXP || (k==POW && op(a)==EXP && !depends(b,w->x))) {
        if(k==POW) a=mul(left(a),b);
        if(!polynomial(w,a)) return false;
        w->v=binary(inv?SUB:ADD,w->v,a);
        return true;
    }
    if(!inv && polynomial(w,f)) { w->p=mul(w->p,f); return true; }
    if(inv && cas_exact_num(f)) { w->p=divide(w->p,f); return true; }
    if(k==SQRT) b=rat(1,2);
    else if(k!=POW) { a=f; b=O; }
    if(w->k>=FACTORS || !depends(a,w->x) || depends(b,w->x) ||
       !polynomial(w,a) || !coefficients(w,b)) return false;
    w->q[w->k]=a;
    w->s[w->k++]=inv?neg(b):b;
    return true;
}
static bool exact(E a) {
    return !contains_kind(a,REAL) && !contains_kind(a,WIDE);
}
static bool zero(const Weight *w,E f) {
    if(op(f)==NUM) return isint(f,0);
    return w->n && scratch_available()>5200 && qf_multivariate(f,w->vars,w->n)==1;
}
/* Even when b specializes to zero, a=b*z remains valid if z was
   obtained by exact division in Q[parameters]. */
static E quotient(const Weight *w,E a,E b) {
    if(!exact(a) || !exact(b)) return 0;
    if(isint(a,0) || isint(b,1)) return a;
    if(a==b) return O;
    if(op(a)==NUM && cas_exact_num(b)) {
        E h=divide(a,b);
        return op(h)==NUM?h:0;
    }
    return w->n?qf_param_div626(a,b,w->vars,w->n):0;
}
static E *read_poly(E f,E x,int *d) {
    int n=polynomial_order(f,x);
    if(n<0 || n>MAX_ORDER) return NULL;
    E *p=cas_dense_poly(f,x,d);
    for(int j=0;j<=*d;j++) if(!exact(p[j])) return NULL;
    return p;
}
static void keep(int saved,E *r,int n,E *answer) {
    if(mark()<=saved+16) return;
    CasRange live[]={{r,n},{answer,1}};
    cas_retain_ranges(saved,live,2);
}
/* For the integrand P exp(V) prod Q_i^s_i, seek a primitive
      H exp(V) prod Q_i^(s_i+1).
   Its derivative is correct iff D H' + B H = P where D=prod Q_i
   and B/D=V'+sum (s_i+1) Q_i'/Q_i. Build B without dividing by
   the bases. Cancel every top coefficient and check the full tail.
   Any unsolved pivot or possible resonance is inconclusive. */
static E equation(const Weight *w) {
    E d=O,b=diff(w->v,w->x);
    for(int i=0;i<w->k;i++) {
        E a=w->q[i],q=add(w->s[i],O);
        b=cas_add_mul(mul(b,a),mul(q,d),diff(a,w->x));
        d=mul(d,a);
    }
    int u,v,n;
    E *a=read_poly(d,w->x,&u),*c=read_poly(b,w->x,&v),*r=read_poly(w->p,w->x,&n);
    if(!a || !c || !r || u<1 || scratch_available()<5000) return 0;
    int step=v>=u-1?v:u-1;
    if(n<step) return 0;
    int saved=mark();
    E h=Z;
    for(int j=n;j>=step;j--) {
        tick();
        int i=j-step;
        E pivot=v==step?c[v]:Z;
        if(i && step==u-1) pivot=add(pivot,cas_scale(i,a[u]));
        E z=quotient(w,r[j],pivot);
        if(!z || !exact(z)) return 0;
        if(!isint(z,0)) {
            h=cas_add_mul(h,z,cas_pow_int(w->x,i));
            if(i) {
                E y=cas_scale(i,z);
                for(int k=0;k<=u && i+k-1<j;k++)
                    r[i+k-1]=cas_sub_mul(r[i+k-1],y,a[k]);
            }
            for(int k=0;k<=v && i+k<j;k++) r[i+k]=cas_sub_mul(r[i+k],z,c[k]);
        }
        keep(saved,r,j,&h);
        if(scratch_available()<3300) return 0;
    }
    for(int i=0;i<step;i++) if(!zero(w,r[i])) return 0;
    if(isint(h,0)) return 0;
    for(int i=0;i<w->k;i++) h=mul(h,power(w->q[i],add(w->s[i],O)));
    if(!isint(w->v,0)) {
        /* On the logarithmic chart exp(c*t)=U^c, U>0. */
        E e=w->v;
        if(w->logbase && polynomial_order(e,w->x)==1 && isint(subst(e,w->x,Z),0))
            h=mul(h,power(w->logbase,diff(e,w->x)));
        else h=mul(h,unary(EXP,e));
    }
    return exact(h)?h:0;
}

static bool nonnegative(E f) {
    int k=op(f);
    if(k==NUM) return num(f)>=0;
    if(k==ADD || k==MUL) return nonnegative(left(f)) && nonnegative(right(f));
    if(k==POW && cas_exact_den(right(f))==1 && !(num(right(f))&1)) return true;
    return cas_strict_sign(f)>0;
}
static E resonance(E s,int j) {
    E e=add(s,integer(j));
    if(op(e)==VAR) return node(EQ,e,Z);
    if(op(s)==NEG) return node(EQ,left(s),integer(j));
    if((op(s)==ADD || op(s)==SUB) && op(right(s))==NUM)
        return node(EQ,left(s),binary(op(s)==ADD?SUB:ADD,integer(-j),right(s)));
    return node(EQ,s,integer(-j));
}
/* A single Q^s may have a logarithmic resonance. Decompose
   P=Q' sum c_j Q^j by leading coefficients and verify the residual.
   Keep each exceptional exponent, even if s is supplied only later. */
static E pull(const Weight *w) {
    E q=w->q[0],s=w->s[0],dq=diff(q,w->x);
    int d,n;
    E *a=read_poly(q,w->x,&d),*r=read_poly(w->p,w->x,&n);
    if(!a || !r || !d || n<d-1 || (n+1)/d>9) return 0;
    int saved=mark();
    E y=Z;
    for(int i=n;i>=0;i--) {
        tick();
        if(zero(w,r[i])) continue;
        if((i+1)%d || scratch_available()<5100) return 0;
        int mem=scratch_mark(),j=(i+1)/d,m;
        E *p=read_poly(mul(dq,cas_pow_int(q,j-1)),w->x,&m);
        if(!p || m!=i) return 0;
        E c=quotient(w,r[i],p[i]);
        if(!c || !exact(c)) return 0;
        for(int k=0;k<i;k++) r[k]=cas_sub_mul(r[k],c,p[k]);
        E e=add(s,integer(j)),term;
        if(zero(w,e)) term=mul(c,cas_log_abs(q));
        else {
            E h=quotient(w,c,e),u=power(q,e);
            if(h) term=mul(h,u);
            else {
                term=divide(mul(c,u),e);
                if(!nonnegative(s) && !cas_strict_sign(e))
                    term=piece(resonance(s,j),mul(c,cas_log_abs(q)),term);
            }
        }
        y=add(y,term);
        scratch_release(mem);
        keep(saved,r,i,&y);
    }
    return exact(y) && !isint(y,0)?y:0;
}
static E weighted(E f,E x,E logbase) {
    Weight w={.x=x,.logbase=logbase,.p=O,.v=Z,.budget=560};
    if(!collect(&w,f,false) || !w.k || !exact(w.p) || !exact(w.v)) return 0;
    CasCheckpoint saved=cas_checkpoint();
    E y=equation(&w);
    if(y || w.k!=1 || !isint(w.v,0)) return y;
    cas_rewind(saved.mem,saved.pool);
    return pull(&w);
}
/* Search within a powered base first. This avoids selecting cos(x)
   from dt=cos(x) dx when the unknown polynomial is in t=sin(x). */
static E chart(E f,E x,bool inside,int *budget) {
    if(--*budget<0 || op(f)<ADD || !depends(f,x)) return 0;
    int k=op(f);
    E a=left(f),b=right(f);
    if(inside && (k==EXP || k==LOG || k==SIN || k==COS || k==SQRT ||
                  k==ATAN || k==SINH || k==COSH)) {
        if(k==EXP && op(a)==MUL && right(a)==x && cas_exact_den(left(a))==1 &&
           num(left(a))>0) return unary(EXP,x);
        return f;
    }
    if(k==SQRT || (k==POW && !depends(b,x) &&
       (inside || cas_exact_den(b)!=1 || num(b)<0))) return chart(a,x,true,budget);
    if(k>NEG) return 0;
    E u=chart(a,x,inside,budget);
    return u || !b?u:chart(b,x,inside,budget);
}
E risch_weight78(E f,E x) {
    int k=op(f);
    if((k!=MUL && k!=DIV && k!=NEG && k!=POW && k!=SQRT) ||
       (!contains_kind(f,POW) && !contains_kind(f,SQRT) && !contains_kind(f,EXP)) ||
       scratch_available()<7600) return 0;
    CasCheckpoint base=cas_checkpoint();
    E y=weighted(f,x,0);
    if(y) return y;
    cas_rewind(base.mem,base.pool);
    int budget=180;
    E u=chart(f,x,false,&budget);
    if(!u) return 0;
    E t=var('~');
    if(depends(f,t)) return 0;
    extern E risch_pullback76(E,E,E,E,bool);
    E g=risch_pullback76(f,x,u,t,true);
    if(!g || depends(g,x) || scratch_available()<6300) return 0;
    y=weighted(g,t,op(u)==LOG?left(u):0);
    return y?subst(y,t,u):0;
}
