/* Polynomial Risch equations for one exponential or a pair of waves
   with a polynomial phase. Work over the parameter polynomial ring
   first: exact quotients there commute with vanishing leading terms. */
#include "qfield.h"
#define O integer(1)
#define Z integer(0)
enum { ORDER=16 };
extern bool risch_irrational69(E);

typedef struct {
    E x,phase,params[QF_DIM];
    int n,budget,kind;
} Mode;
typedef struct { E s,c; } Pair;

/* Standard constants are formal generators for polynomial identities.
   A nonidentity in that larger ring says nothing about their values. */
static bool constant(Mode *m,E f) {
    if(--m->budget<0) return false;
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==NUM) return true;
    if(k==NEG) return constant(m,a);
    if(k==POW && cas_exact_den(b)==1 && num(b)>0 && num(b)<=ORDER)
        return constant(m,a);
    if(k==DIV && cas_exact_num(b)) return constant(m,a);
    if(k>=ADD && k<=MUL) return constant(m,a) && constant(m,b);
    if(k!=VAR && k!=PI && k!=EULER &&
       !((k==SQRT || k==LOG) && cas_exact_num(a)>0)) return false;
    for(int j=0;j<m->n;j++) if(m->params[j]==f) return true;
    if(m->n==QF_DIM || f==m->x) return false;
    m->params[m->n++]=f;
    return true;
}
static bool polynomial(Mode *m,E f) {
    int d=polynomial_order(f,m->x);
    return d>=0 && d<=ORDER;
}
static bool collect(Mode *m,E f,E scale,Pair *w) {
    tick();
    if(--m->budget<0) return false;
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==NEG) return collect(m,a,neg(scale),w);
    if(k==ADD || k==SUB)
        return collect(m,a,scale,w) && collect(m,b,k==ADD?scale:neg(scale),w);
    if(k==DIV && cas_exact_num(b)) return collect(m,a,divide(scale,b),w);
    if(k==MUL) {
        if(polynomial(m,a)) return collect(m,b,mul(scale,a),w);
        if(polynomial(m,b)) return collect(m,a,mul(scale,b),w);
        return false;
    }
    if(k!=SIN && k!=COS && k!=EXP && k!=SINH && k!=COSH) return false;
    int kind=k==COS?SIN:k==COSH?SINH:k;
    if(m->phase && (m->kind!=kind || m->phase!=a)) return false;
    m->kind=kind;
    m->phase=a;
    E *slot=k==kind?&w->s:&w->c;
    *slot=add(*slot,scale);
    return true;
}
static E *coefficients(Mode *m,E f,int *n) {
    if(!polynomial(m,f)) return NULL;
    E *p=cas_dense_poly(f,m->x,n);
    for(int j=0;j<=*n;j++) if(!constant(m,p[j])) return NULL;
    return p;
}
static E divide_exact(Mode *m,E a,E b) {
    if(isint(a,0) || isint(b,1)) return a;
    if(a==b) return O;
    if(op(a)==NUM && op(b)==NUM) return divide(a,b);
    return qf_param_div626(a,b,m->params,m->n);
}
static E wave(int k,E u,Pair p) {
    E y=mul(p.s,unary(k,u));
    return k==EXP?y:cas_add_mul(y,p.c,unary(k==SIN?COS:COSH,u));
}
static E flat(Mode *m,E u,Pair *p,int n) {
    Pair a={Z,Z};
    for(int i=0;i<=n;i++) {
        E v=divide(cas_pow_int(m->x,i+1),integer(i+1));
        a.s=cas_add_mul(a.s,p[i].s,v);
        a.c=cas_add_mul(a.c,p[i].c,v);
    }
    return wave(m->kind,u,a);
}
/* Remove only factors with certified nonzero sign. The remaining
   condition also covers a compound leading coefficient. */
static E locus(E a) {
    int k=op(a);
    E u=left(a),v=right(a);
    if(k==NEG || (k==POW && cas_exact_num(v)>0)) return locus(u);
    if((k==MUL || k==DIV) && cas_strict_sign(v)) return locus(u);
    if(k==MUL && cas_strict_sign(u)) return locus(v);
    return a;
}
static bool empty(Mode *m,E v) {
    return isint(v,0) || (op(v)!=NUM && isint(qf_param_div626(v,O,m->params,m->n),0));
}
/* Reserve enough space for the whole condition in the diagnostic.
   Counting the fully parenthesized expression is an upper bound. */
static bool fits(E f,int *room) {
    if((*room-=3)<0) return false;
    int k=op(f);
    if(k==NUM) {
        for(int n=num(f); n; n/=10) (*room)--;
        for(int n=den(f); n; n/=10) (*room)--;
        return *room>=0;
    }
    if(k<ADD) return true;
    if(k==SQRT || k==LOG) *room-=4;
    return fits(left(f),room) && (!right(f) || fits(right(f),room));
}
static E condition(E v) {
    int room=62;
    if(!contains_kind(v,VAR) || !fits(v,&room)) return 0;
    return cas_non_elementary_if(node(NE,v,Z));
}
/* On the open set pivot!=0 the triangular solution is unique. Multiply
   the current remainder by pivot at every elimination, so that a final
   nonzero coefficient is a polynomial obstruction even at a symbolic
   pivot. The leading factor in the condition excludes degree loss.
   Do not infer that constants used as formal generators are independent. */
static E obstruction(Mode *m,Pair *r,int n,const E *p,int d) {
    if(n>6 || n-d>2 || scratch_available()<7200) return 0;
    for(int j=0;j<m->n;j++) if(op(m->params[j])!=VAR) return 0;
    E pivot=cas_scale(d,p[d]);
    for(int j=n;j>=d-1;j--) {
        int i=j+1-d;
        Pair h=m->kind==EXP?r[j]:(Pair){r[j].c,m->kind==SIN?neg(r[j].s):r[j].s};
        for(int l=0;l<j;l++) {
            r[l].s=mul(r[l].s,pivot);
            r[l].c=mul(r[l].c,pivot);
        }
        if(i) {
            r[i-1].s=sub(r[i-1].s,cas_scale(i,h.s));
            r[i-1].c=sub(r[i-1].c,cas_scale(i,h.c));
        }
        for(int k=1;k<d;k++) if(!isint(p[k],0)) {
            E v=cas_scale(k,p[k]);
            r[i+k-1].s=cas_sub_mul(r[i+k-1].s,r[j].s,v);
            r[i+k-1].c=cas_sub_mul(r[i+k-1].c,r[j].c,v);
        }
    }
    for(int i=0;i<d-1;i++) for(int j=0;j<2;j++) {
        E v=j?r[i].c:r[i].s;
        if(isint(v,0)) continue;
        E w=qf_param_div626(v,O,m->params,m->n);
        if(!w || isint(w,0)) continue;
        E a=cas_strict_sign(pivot)?O:locus(p[d]);
        E b=cas_strict_sign(w)?O:locus(w);
        return condition(a==b?a:mul(a,b));
    }
    return 0;
}
/* On the two independent Laurent modes exp(+/-iP) (or exp(+/-P))
   Liouville reduction requires rational solutions of Y'+k P'Y=F.
   A finite pole of Y raises its order on differentiation, hence Y
   is polynomial when F is. Its highest degree is deg F - deg P'.
   This proves the obstruction for a nonzero F below that degree.
   Otherwise solve the triangular equations, verifying the entire
   low-degree remainder. Hyperbolic pairs need only one nonzero mode. */
static E solve(Mode *m,E f,bool strict,bool *proved) {
    Pair w={Z,Z};
    if(!collect(m,f,O,&w) || !m->phase) return 0;
    int d,ds,dc;
    E *p=coefficients(m,m->phase,&d),*s=coefficients(m,w.s,&ds),
      *c=coefficients(m,w.c,&dc);
    if(!p || !s || !c || d<2 || empty(m,p[d])) return 0;
    int n=ds>dc?ds:dc;
    E lead=p[d],pivot=cas_scale(d,lead);
    if(n<d-1) {
        if(!cas_strict_sign(s[ds]) && !cas_strict_sign(c[dc])) return 0;
        if(cas_strict_sign(lead)) *proved=true;
        else if(strict && contains_kind(lead,VAR)) {
            E q=locus(lead);
            return condition(q);
        }
        return 0;
    }
    bool single=true,guard=false;
    for(int i=1;i<d;i++) if(!isint(p[i],0)) single=false;
    Pair *r=scratch_try((n+1)*2*sizeof *r);
    if(!r || scratch_available()<4500) return 0;
    Pair *original=r+n+1;
    for(int i=0;i<=n;i++) r[i]=original[i]=(Pair){i<=ds?s[i]:Z,i<=dc?c[i]:Z};
    Pair y={Z,Z};
    for(int j=n;j>=d-1;j--) {
        int i=j+1-d;
        E a=divide_exact(m,r[j].s,pivot),b=divide_exact(m,r[j].c,pivot);
        if(!a || !b) {
            if(!cas_strict_sign(pivot)) {
                if(!single) goto residual;
                guard=true;
            }
            if(!a) a=divide(r[j].s,pivot);
            if(!b) b=divide(r[j].c,pivot);
        }
        if(!isint(a,0) || !isint(b,0)) {
            E t=cas_pow_int(m->x,i);
            Pair h=m->kind==EXP?(Pair){a,Z}:(Pair){b,m->kind==SIN?neg(a):a};
            y.s=cas_add_mul(y.s,h.s,t);
            y.c=cas_add_mul(y.c,h.c,t);
            if(i) {
                r[i-1].s=sub(r[i-1].s,cas_scale(i,h.s));
                r[i-1].c=sub(r[i-1].c,cas_scale(i,h.c));
            }
            for(int k=1;k<d;k++) if(!isint(p[k],0)) {
                E v=cas_scale(k,p[k]);
                r[i+k-1].s=cas_sub_mul(r[i+k-1].s,a,v);
                r[i+k-1].c=cas_sub_mul(r[i+k-1].c,b,v);
            }
        }
    }
    for(int i=0;i<d-1;i++)
        if(!empty(m,r[i].s) || !empty(m,r[i].c)) goto residual;
    E answer=wave(m->kind,m->phase,y);
    if(guard) answer=piece(node(EQ,locus(lead),Z),flat(m,p[0],original,n),answer);
    return answer;
residual:
    return strict && m->n?obstruction(m,original,n,p,d):0;
}

/* x^a P(log R). A nonzero finite zero or pole of R makes L=log R
   transcendental even over C(x,x^a), by its local log monodromy.
   For irrational a, x^(a+1) is therefore an exponential monomial
   over C(x,L). In (x D + a+1)Y=P(L), no finite L-pole is possible.
   The top coefficient of Y is constant and nonzero; the next equation
   has a simple pole from x R'/R away from x=0. A rational coefficient
   cannot differentiate to such a pole, so no Liouville solution exists. */
static E log_atom(E f,E x) {
    if(op(f)==LOG && depends(f,x)) return f;
    if(op(f)<ADD) return 0;
    E t=log_atom(left(f),x);
    return t || !right(f)?t:log_atom(right(f),x);
}
static bool shifted(E f,E x) {
    if(op(f)!=MUL) return false;
    E p=left(f),q=right(f);
    if(op(p)!=POW || left(p)!=x) { E t=p;p=q;q=t; }
    if(op(p)!=POW || left(p)!=x || !risch_irrational69(right(p))) return false;
    E t=log_atom(q,x);
    int d=t?polynomial_order(q,t):0;
    if(d<1 || d>ORDER) return false;
    E *c=cas_dense_poly(q,t,&d);
    if(!d || !cas_exact_num(c[d])) return false;
    for(int j=0;j<=d;j++) if(op(c[j])!=NUM) return false;
    QFrac r;
    QPoly product,base={.d=1,.c={Z,O}};
    if(!qf_read(left(t),x,&r) || qp_zero(&r.p) || !qp_mul(&product,&r.p,&r.q)) return false;
    bool other=false;
    for(int j=0;j<r.p.d;j++) if(!isint(r.p.c[j],0)) other=true;
    for(int j=0;j<r.q.d;j++) if(!isint(r.q.c[j],0)) other=true;
    const QPoly *terms[]={&base,&product};
    return other && qp_common_interval(terms,2)==1;
}
/* Look inside a wave for a change of variable, e.g. t=log(x*x+1)
   or t=sin(x). No parameter may be lost in the differential. */
static bool mode(int k) {
    return k==EXP || k==SIN || k==COS || k==SINH || k==COSH;
}
static bool inner(E u,E x,int *budget) {
    if(--*budget<0) return false;
    int k=op(u);
    if(k<ADD) return u==x || k==NUM || k==PI || k==EULER;
    if(k==NEG || k==LOG || k==SQRT || k==ATAN || mode(k)) return inner(left(u),x,budget);
    if(k==POW && cas_exact_den(right(u))==1 && num(right(u))>0 &&
       num(right(u))<=ORDER) return inner(left(u),x,budget);
    return k>=ADD && k<=DIV && inner(left(u),x,budget) && inner(right(u),x,budget);
}
static E candidate(E f,E x,bool phase,int *budget) {
    if(--*budget<0 || op(f)<ADD || !depends(f,x)) return 0;
    int k=op(f);
    if(mode(k) || k==LOG || k==ATAN || k==SQRT) {
        if(phase) return f;
        return mode(k)?candidate(left(f),x,true,budget):0;
    }
    if(k>NEG && k!=POW) return 0;
    E t=candidate(left(f),x,phase,budget);
    return t || !right(f)?t:candidate(right(f),x,phase,budget);
}
/* Cancel matching factors in f/dt before substituting. This is an
   identity check, not a numeric evaluation or an inverse function. */
typedef struct { E v[24]; int sign[24],n; } Ratio;
static bool factor(Ratio *p,E f,int sign) {
    int k=op(f);
    if(isint(f,1)) return true;
    if(k==MUL || k==DIV) return factor(p,left(f),sign) &&
        factor(p,right(f),k==DIV?-sign:sign);
    if(k==NEG) return factor(p,integer(-1),sign) && factor(p,left(f),sign);
    for(int j=0;j<p->n;j++) if(p->v[j]==f && p->sign[j]==-sign) {
        p->n--;
        p->v[j]=p->v[p->n];
        p->sign[j]=p->sign[p->n];
        return true;
    }
    if(p->n==24 || isint(f,0)) return false;
    p->v[p->n]=f;
    p->sign[p->n++]=sign;
    return true;
}
E risch_pullback76(E f,E x,E u,E t,bool extended) {
    int budget=50;
    if(!inner(u,x,&budget)) return 0;
    if(op(u)==EXP && left(u)==x) {
        /* The input simplifier replaces exp(x)^j by exp(j*x).
           Restore positive powers only, before reading polynomials. */
        for(int j=2;j<=ORDER;j++) {
            E h=unary(EXP,cas_scale(j,x));
            if(depends(f,h)) f=subst(f,h,cas_pow_int(t,j));
        }
    }
    Ratio r={0};
    if(!factor(&r,f,1) || !factor(&r,diff(u,x),-1)) return 0;
    E h=O,residual=O;
    for(int i=0;i<r.n;i++) {
        E a=subst(r.v[i],u,t);
        /* On t=ln U the original real domain already requires U>0.
           A remaining exact U factor therefore equals exp(t). */
        if(extended && op(u)==LOG && depends(a,x))
            a=subst(a,left(u),unary(EXP,t));
        E *slot=&h;
        if(depends(a,x)) {
            if(!extended || polynomial_order(a,x)<0) return 0;
            slot=&residual;
        }
        *slot=r.sign[i]==1?mul(*slot,a):divide(*slot,a);
    }
    /* The derivative and the input may spell rational factors
       differently. Only a proven nonzero constant may remain. */
    if(!isint(residual,1)) {
        QFrac v;
        if(!qf_read(residual,x,&v) || v.p.d || v.q.d || qp_zero(&v.p)) return 0;
        h=mul(h,qf_expr(&v,x));
    }
    return h;
}
E risch_poly76(E f,E x,bool strict,bool *proved) {
    if(scratch_available()<6200) return 0;
    if(contains_kind(f,LOG) && contains_kind(f,POW) && shifted(f,x)) {
        *proved=true;
        return 0;
    }
    if(!contains_kind(f,SIN) && !contains_kind(f,COS) && !contains_kind(f,EXP) &&
       !contains_kind(f,SINH) && !contains_kind(f,COSH)) return 0;
    int budget=130;
    E u=candidate(f,x,false,&budget),t=u?var('~'):x;
    if(u && op(u)==EXP && op(left(u))==MUL && right(left(u))==x &&
       cas_exact_den(left(left(u)))==1 && num(left(left(u)))>0) u=unary(EXP,x);
    if(u && (depends(f,t) || !(f=risch_pullback76(f,x,u,t,false)))) return 0;
    Mode m={.x=t,.budget=850};
    /* A primitive pulls back by the chain rule. Transfer a negative
       decision only through the invertible change t=ln x on x>0. */
    bool allow=!u || (op(u)==LOG && left(u)==x),obstruction=false;
    E y=solve(&m,f,strict && allow,&obstruction);
    *proved=allow && obstruction;
    if(!y || contains_kind(y,REAL) || contains_kind(y,WIDE)) return 0;
    return u?subst(y,t,u):y;
}
