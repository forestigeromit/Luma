/* A vanishing leading coefficient changes the order of a rational
   germ. Keep each possible first denominator coefficient as a separate
   case, rather than dividing by an unproved nonzero parameter.
   The positive coordinate is h, or exp(-|phase(h)|) for a proved pole. */
#include "qfield.h"
#define Z integer(0)
#define O integer(1)
enum { MAX_ORDER=20 };
typedef struct { E p,q; } Ratio;
typedef struct { E x,phase,rate; int direction,work,unit,next; } Local;

static bool parameter(E f,E x) {
    tick();
    if(op(f)==VAR) return f!=x;
    return op(f)>=ADD && (parameter(left(f),x) || parameter(right(f),x));
}
static int pole(E f,E x) {
    tick();
    if(op(f)==NEG) return -pole(left(f),x);
    if(op(f)==EXP) return pole(left(f),x)>0?1:0;
    int mem=scratch_mark(),sign=0;
    QFrac *q=scratch_try(sizeof *q);
    if(q && qf_read(f,x,q) && !qp_zero(&q->p) && !qp_zero(&q->q)) {
        int i=0,j=0;
        while(isint(q->p.c[i],0)) i++;
        while(isint(q->q.c[j],0)) j++;
        if(i<j) sign=(num(q->p.c[i])<0)==(num(q->q.c[j])<0)?1:-1;
    }
    scratch_release(mem);
    return sign;
}
static bool coefficient72(E f) {
    tick();
    int k=op(f);
    if(k<ADD) return k==NUM || k==VAR || k==PI || k==EULER;
    if(k==NEG || k==EXP || k==ABS || k==SIN || k==COS) return coefficient72(left(f));
    if(k==POW) return cas_exact_den(right(f))==1 && num(right(f))>0 && coefficient72(left(f));
    if(k==DIV) return op(right(f))==NUM && coefficient72(left(f));
    return (k==ADD || k==SUB || k==MUL) && coefficient72(left(f)) && coefficient72(right(f));
}
/* Factor a real scalar multiplier out of a pole. If the multiplier
   vanishes, the whole phase is identically zero on the punctured ray. */
static int speed(E f,E x,E *rate) {
    if(!parameter(f,x)) return pole(f,x);
    if(op(f)==NEG) return -speed(left(f),x,rate);
    E a=left(f),b=right(f);
    if(op(f)==DIV && !depends(a,x) && coefficient72(a) && !parameter(b,x)) {
        *rate=a; return pole(divide(O,b),x);
    }
    if(op(f)==MUL) {
        if(depends(a,x)) { E u=a;a=b;b=u; }
        if(!depends(a,x) && coefficient72(a) && !parameter(b,x)) {
            *rate=a; return pole(b,x);
        }
    }
    return 0;
}
static bool convert(E f,Local *l,Ratio *r) {
    tick();
    if(--l->work<0) return false;
    E x=l->x;
    if(!depends(f,x)) {
        if(!coefficient72(f)) return false;
        *r=(Ratio){f,O};
        return true;
    }
    if(f==x) {
        if(l->phase && l->phase!=x) return false;
        l->phase=x; *r=(Ratio){x,O}; return true;
    }
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==EXP) {
        if(l->phase==x) return false;
        if(!l->phase) {
            l->direction=speed(a,x,&l->rate);
            if(!l->direction) return false;
            l->phase=a;
        }
        E c=a==l->phase?O:a==neg(l->phase)?integer(-1):qf_proportion(a,l->phase,x);
        if(!c || op(c)!=NUM || den(c)>MAX_ORDER || num(c)<-MAX_ORDER || num(c)>MAX_ORDER) return false;
        /* Re-read with a finer common exponent if exp(2u) precedes
           exp(-u). No roots or approximate rate comparisons are needed. */
        if(l->unit%den(c)) {
            int a=l->unit,b=den(c);
            while(b) { int t=a%b;a=b;b=t; }
            l->next=l->unit/a*den(c);
            return false;
        }
        int n=-l->direction*num(c)*(l->unit/den(c));
        if(n>MAX_ORDER || n<-MAX_ORDER) return false;
        *r=(Ratio){n>0?cas_pow_int(x,n):O,n<0?cas_pow_int(x,-n):O};
        return true;
    }
    if(k!=ADD && k!=SUB && k!=MUL && k!=DIV && k!=NEG && k!=POW) return false;
    Ratio u,v;
    if(!convert(a,l,&u)) return false;
    if(k==NEG) *r=(Ratio){neg(u.p),u.q};
    else if(k==POW) {
        if(cas_exact_den(b)!=1 || num(b)<-MAX_ORDER || num(b)>MAX_ORDER) return false;
        int n=num(b);
        if(n<0) { u=(Ratio){u.q,u.p}; n=-n; }
        *r=(Ratio){cas_pow_int(u.p,n),cas_pow_int(u.q,n)};
    } else {
        if(!convert(b,l,&v)) return false;
        if(k==DIV) v=(Ratio){v.q,v.p};
        if(k==MUL || k==DIV) *r=(Ratio){mul(u.p,v.p),mul(u.q,v.q)};
        else if(u.q==v.q) *r=(Ratio){binary(k,u.p,v.p),u.q};
        else *r=(Ratio){binary(k,mul(u.p,v.q),mul(v.p,u.q)),mul(u.q,v.q)};
    }
    return true;
}
static E signed_infinity(E c) {
    int s=cas_strict_sign(c);
    E inf=node(INF,0,0);
    if(s) return s>0?inf:neg(inf);
    return piece(node(GT,c,Z),inf,neg(inf));
}
static E quotient(E *p,int d,E *q,int m) {
    /* For fixed denominator order j, only numerator orders <= j
       matter. Backward iteration builds a short, lazy decision tree. */
    int j=0,cases=0;
    while(j<=m && !cas_strict_sign(q[j])) j++;
    if(j>m) j=m;
    E result=node(DIVERGES,0,0);
    for(;j>=0;j--) {
        if(isint(q[j],0)) continue;
        if(++cases>14) return 0;
        E branch=j>d?Z:divide(p[j],q[j]);
        for(int i=j-1<d?j-1:d;i>=0;i--) {
            if(isint(p[i],0)) continue;
            E y=signed_infinity(mul(p[i],q[j]));
            if(cas_strict_sign(p[i])) branch=y;
            else {
                if(++cases>14) return 0;
                branch=piece(node(EQ,p[i],Z),branch,y);
            }
        }
        result=cas_strict_sign(q[j])?branch:piece(node(EQ,q[j],Z),result,branch);
    }
    return result;
}
/* A*exp(H)+B with exp(H) divergent and B of lower order.
   At A=0 evaluate B itself. Also handle B=exp(H+epsilon), where
   the exceptional coefficient is A+1 and the residual is a difference
   of exponentials. No near-equality or sampled growth comparisons. */
static E mixed_ratio(E f,E x) {
    if(op(f)!=DIV || op(left(f))!=NUM || isint(left(f),0)) return 0;
    E q=right(f);
    if(op(q)!=ADD && op(q)!=SUB) return 0;
    E u=left(q),v=right(q),n=left(f);
    if(parameter(v,x)) {
        E w=u; u=v;v=w;
        if(op(q)==SUB) u=neg(u);
    } else if(op(q)==SUB) { u=neg(u); n=neg(n); }
    bool minus=op(u)==NEG;
    if(minus) u=left(u);
    if(op(u)!=MUL || parameter(v,x)) return 0;
    E a=left(u),d=right(u);
    if(depends(a,x)) { E w=a;a=d;d=w; }
    if(op(d)!=EXP || depends(a,x) || !coefficient72(a) || !parameter(a,x)) return 0;
    int growth=pole(left(d),x);
    if(!growth) return 0;
    if(minus) a=neg(a);
    E y=0;
    if((op(v)==SIN || op(v)==COS) && pole(left(v),x)) {
        if(growth<0) return 0;
        y=node(DIVERGES,0,0);
    } else if(op(v)==EXP) {
        if(growth<0) return 0;
        E h=left(v);
        if(pole(h,x)<0) y=signed_infinity(n);
        else if(op(h)==ADD || op(h)==SUB) {
            E b=sub(h,left(d));
            E t=op(b)==NEG?left(b):b;
            if(op(t)!=EXP || pole(left(t),x)>=0) return 0;
            a=add(a,O);
            v=sub(v,d);
        } else return 0;
    } else {
        int mem=scratch_mark();
        QFrac *r=scratch_try(sizeof *r);
        if(!r || !qf_read(v,x,r) || qp_zero(&r->p) || qp_zero(&r->q)) return 0;
        scratch_release(mem);
    }
    if(!y) {
        extern E advanced_limit(E,E,E,int);
        y=advanced_limit(divide(n,v),x,Z,1);
    }
    /* In the rational residual case a decaying exponential is smaller
       than every nonzero rational germ, for all parameter values. */
    return growth<0?y:piece(node(EQ,a,Z),y,Z);
}
static E one_side(E f,E x,E point,int side) {
    bool infinite=op(point)==INF || (op(point)==NEG && op(left(point))==INF);
    E h=side>0?x:neg(x);
    E g=subst(f,x,infinite?divide(O,h):add(point,h));
    Local l={.x=x,.work=80,.unit=1};
    Ratio r;
    while(!convert(g,&l,&r)) {
        if(!l.next || l.next>MAX_ORDER) return mixed_ratio(g,x);
        l=(Local){.x=x,.work=80,.unit=l.next};
    }
    int d=polynomial_order(r.p,x),m=polynomial_order(r.q,x);
    if(d<0 || d>MAX_ORDER || m<0 || m>MAX_ORDER) return 0;
    E *p=cas_dense_poly(r.p,x,&d);
    E *q=cas_dense_poly(r.q,x,&m);
    for(int i=0;i<=m;i++) if(contains_kind(q[i],REAL)) return 0;
    for(int i=0;i<=d;i++) if(contains_kind(p[i],REAL)) return 0;
    E pos=quotient(p,d,q,m);
    if(!pos || !l.rate) return pos;
    int high=d>m?d:m;
    E *u=scratch((high+1)*sizeof(E)),*v=scratch((high+1)*sizeof(E));
    for(int i=0;i<=high;i++) {
        u[high-i]=i<=d?p[i]:Z;
        v[high-i]=i<=m?q[i]:Z;
    }
    E negcase=quotient(u,high,v,high);
    E center=subst(r.q,x,O);
    if(!negcase || !cas_strict_sign(center)) return 0;
    E atzero=divide(subst(r.p,x,O),center);
    return piece(node(EQ,l.rate,Z),atzero,piece(node(GT,l.rate,Z),pos,negcase));
}
static bool infinite(E f) {
    return op(f)==INF || (op(f)==NEG && op(left(f))==INF);
}
static E agree(E a,E b,int *budget) {
    tick();
    if(!a || !b || --*budget<0) return 0;
    if(a==b) return a;
    if(op(a)==DIVERGES || op(b)==DIVERGES) return node(DIVERGES,0,0);
    if(op(a)!=PIECE && op(b)==PIECE) { E c=a;a=b;b=c; }
    if(op(a)==PIECE) {
        bool same=op(b)==PIECE && left(a)==left(b);
        E y=agree(left(right(a)),same?left(right(b)):b,budget);
        E n=agree(right(right(a)),same?right(right(b)):b,budget);
        return y && n?piece(left(a),y,n):0;
    }
    E no=node(DIVERGES,0,0);
    if(infinite(a) || infinite(b)) return no;
    extern bool cas_limit_same710(E,E);
    if(cas_limit_same710(a,b)) return a;
    if(isint(a,0) && op(b)==DIV) b=left(b);
    if(isint(b,0) && op(a)==DIV) a=left(a);
    return piece(node(EQ,a,b),a,no);
}
E cas_param_limit72(E f,E x,E point,int side) {
    if(!depends(f,x) || !parameter(f,x) || !cas_scalar_input(point) ||
       contains_kind(point,IMAG) || contains_kind(f,PIECE) ||
       (!contains_kind(f,DIV) && !contains_kind(f,EXP) && !infinite(point))) return 0;
    if(infinite(point)) side=op(point)==INF?1:-1;
    CasCheckpoint c=cas_checkpoint();
    E a=one_side(f,x,point,side?side:1);
    scratch_release(c.mem);
    if(a && !side) {
        a=retain_expr(c.pool,a);
        E b=one_side(f,x,point,-1);
        int budget=48;
        bool determined=b && op(a)!=DIVERGES && op(b)!=DIVERGES;
        a=agree(a,b,&budget);
        scratch_release(c.mem);
        if(determined && a && op(a)==DIVERGES) return fail("Unequal limits");
    }
    /* All admissible denominator orders can give zero, even when
       none of the leading coefficients is known to be nonzero. Keep
       this common limit rather than discarding the completed proof. */
    if(a && (op(a)==PIECE || isint(a,0))) return retain_expr(c.pool,a);
    rewind_pool(c.pool);
    return 0;
}

/* A branch condition recorded before arithmetic simplification.
   Test only rational germs whose sign is proved. In particular the
   approach point itself need not be in the original domain. */
void cas_limit_domains72(E roots,E x,E point,int side,E original) {
    bool tail=infinite(point);
    if(tail) side=op(point)==INF?1:-1;
    CasCheckpoint c=cas_checkpoint();
    QFrac *q=scratch_try(sizeof *q);
    if(!q) return;
    for(E s=roots;s;s=right(s)) {
        E item=left(s);
        if(op(item)!=PAIR || !depends(left(item),x)) continue;
        /* A surviving radical or log is handled by the existing
           branch analysis, including piecewise and special functions. */
        int fn=isint(right(item),1)?LOG:SQRT;
        if(depends(original,node(fn,left(item),0))) continue;
        for(int ray=-1;ray<=1;ray+=2) {
            if(side && ray!=side) continue;
            E h=ray<0?neg(x):x;
            E v=subst(left(item),x,tail?divide(O,h):add(point,h));
            if(qf_read(v,x,q) && !qp_zero(&q->q)) {
                if(qp_zero(&q->p)) {
                    if(isint(right(item),1)) fail("Limit domain");
                } else {
                    int i=0,j=0;
                    while(i<q->p.d && isint(q->p.c[i],0)) i++;
                    while(j<q->q.d && isint(q->q.c[j],0)) j++;
                    if((num(q->p.c[i])<0)!=(num(q->q.c[j])<0)) fail("Limit domain");
                }
            }
            rewind_pool(c.pool);
        }
    }
    scratch_release(c.mem);
}
