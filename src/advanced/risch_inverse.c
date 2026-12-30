/* Principal inverse circular functions. On an open branch put
   q=R(x), t=asin(q), acos(q) or atan(q). If the rational R'(x)
   cancels exactly, x is algebraic over C(q). Both positive and
   negative certificates then transfer through this local chart.
   No assumption about global invertibility of R is needed. */
#include "qfield.h"
extern E risch_plain(E,E,bool *);
extern E risch_parts(E,E,bool *);

static E angle(E f,E x) {
    int k=op(f);
    if(k<ADD || k>ABS) return 0;
    tick();
    if(k>=ASIN && k<=ATAN && depends(f,x)) return f;
    E a=angle(left(f),x);
    return a || !right(f)?a:angle(right(f),x);
}
/* A=asin(sin u), acos(cos u), or their two cross variants.
   On each open branch dA/du is +1 or -1. Subtract the mean of
   P(A) on the principal interval. Its primitive H(A) can then
   vanish at BOTH endpoints, so the signed pieces join continuously.
   The linear drift restores the mean even after many oscillations. */
static E fold(E f,E a,E x) {
    int k=op(a),w=op(left(a));
    if((k!=ASIN && k!=ACOS) || (w!=SIN && w!=COS)) return 0;
    E u=left(left(a)),du=diff(u,x),t=var('?');
    if(isint(du,0)) return 0;
    E g=subst(f,a,t);
    int n=polynomial_order(g,t);
    if(n<1 || n>ROOT_DEG) return 0;
    E *b=cas_dense_poly(g,t,&n);
    E pi=cas_pi(),r=k==ASIN?mul(rat(1,2),pi):pi;
    E mean=integer(0),h=mean;
    for(int i=0;i<=n;i++) if(!isint(b[i],0)) {
        E p=divide(b[i],du);
        if(depends(p,x)) {
            QFrac v;
            if(!qf_read(p,x,&v) || v.p.d || v.q.d) return 0;
            p=qf_expr(&v,x);
        }
        E c=divide(p,integer(i+1)),v=cas_pow_int(a,i+1);
        if(k==ACOS || !(i%2)) {
            E m=mul(c,cas_pow_int(r,i));
            mean=add(mean,m);
            h=add(h,sub(mul(c,v),mul(m,a)));
        } else h=cas_add_mul(h,c,sub(v,cas_pow_int(r,i+1)));
    }
    E sign=unary(w==SIN?COS:SIN,u);
    if((w==SIN)!=(k==ASIN)) h=neg(h);
    E drift=mul(mean,u);
    return piece(node(LT,sign,integer(0)),sub(drift,h),add(drift,h));
}
/* Construct exact differentials in a Laurent polynomial ring over
   Q(x)(y), t=asin(q) or acos(q), y=sqrt(D), D=1-q^2. Coefficients
   of the input are a+b/y; coefficients of the primitive are h+j*y.
   For atan or log, t' is rational, so the square root may be
   independent of q. In either case preserve the real positive root.
   Store occupied powers only; the order of a power can be large. */
extern E risch_primitive_term(E,E);
extern bool risch_identity611(E,E);
extern E risch_cancel_factor_product(E,E);
enum { ROWS=10 };
typedef struct { int n; E a[2]; } Row;
typedef struct { E x,t,D; int count,budget; Row row[ROWS]; } Series;
typedef struct Next { E f; bool inv; const struct Next *tail; } Next;

/* Count the expanded tree before taking derivatives of shared nodes. */
static bool bounded(E f,int *room) {
    return !f || (--*room>=0 && (op(f)<ADD ||
           (bounded(left(f),room) && bounded(right(f),room))));
}

static bool scalar_term(E f) {
    tick();
    int k=op(f);
    if(k<ADD) return k==NUM || k==VAR || k==PI || k==EULER;
    if(k>NEG || (k==POW && (cas_exact_den(right(f))!=1))) return false;
    return scalar_term(left(f)) && (!right(f) || scalar_term(right(f)));
}

/* Distribute products only over sums containing t or a root. */
static bool collect(Series *s,E f,bool inv,const Next *tail,E c,int n,int e,int depth) {
    tick();
    if(!depth || --s->budget<0) return false;
    E a=left(f),b=right(f);
    int k=op(f),sign=inv?-1:1;
    if(f==s->t) n+=sign;
    else if(k==POW && a==s->t && cas_exact_den(b)==1 &&
            num(b)>=-1000000 && num(b)<=1000000) n+=sign*num(b);
    else if(k==SQRT || (k==POW && cas_exact_den(b)==2 &&
            num(b)>=-31 && num(b)<=31)) {
        if(a!=s->D) {
            if(!scalar_term(a)) return false;
            if(!s->D) s->D=a;
            else if(!risch_identity611(sub(a,s->D),s->x)) return false;
        }
        e+=sign*(k==SQRT?1:num(b));
    } else if(scalar_term(f)) {
        if(inv && isint(f,0)) return false;
        c=binary(inv?DIV:MUL,c,f);
    } else if(k==MUL || k==DIV) {
        Next next={b,inv!=(k==DIV),tail};
        return collect(s,a,inv,&next,c,n,e,depth-1);
    } else if(k==NEG) return collect(s,a,inv,tail,neg(c),n,e,depth-1);
    else if(!inv && (k==ADD || k==SUB))
        return collect(s,a,false,tail,c,n,e,depth-1) &&
               collect(s,b,false,tail,k==ADD?c:neg(c),n,e,depth-1);
    else return false;
    if(tail) return collect(s,tail->f,tail->inv,tail->tail,c,n,e,depth-1);
    int i=0;
    while(i<s->count && s->row[i].n!=n) i++;
    if(i==s->count) {
        if(i==ROWS) return false;
        s->row[s->count++]=(Row){n,{integer(0),integer(0)}};
    }
    int odd=e%2!=0;
    if(e+odd) c=mul(c,power(s->D,integer((e+odd)/2)));
    E *p=s->row[i].a+odd;
    *p=add(*p,c);
    return !contains_kind(*p,REAL);
}

/* Keep factors involving parameters in the coefficient field.
   Reducing the rational part separately avoids introducing apparent
   poles at critical points of q. */
static E separate(E f,E x,E *parameter,bool inv,QFrac *r) {
    tick();
    int k=op(f);
    if(k==MUL || k==DIV) {
        E a=separate(left(f),x,parameter,inv,r);
        return binary(k,a,separate(right(f),x,parameter,inv!=(k==DIV),r));
    }
    if(qf_read(f,x,r)) return f;
    *parameter=binary(inv?DIV:MUL,*parameter,f);
    return integer(1);
}

static E lift(E c,E x,E dq,int n) {
    if(isint(c,0)) return c;
    QFrac r;
    E d=cas_scale(n,dq);
    if(qf_read(divide(c,d),x,&r)) return qf_expr(&r,x);
    E v=risch_cancel_factor_product(c,dq);
    if(v) return divide(v,integer(n));
    E p=integer(1),g=separate(c,x,&p,false,&r);
    if(!qf_read(divide(g,d),x,&r)) return 0;
    return mul(p,qf_expr(&r,x));
}

/* A rational sign on a common open interval. A constant nonzero
   slope already suffices for an affine argument by itself. */
static bool open_branch(E x,E q,E root,bool log,bool affine) {
    QFrac r;
    if(affine && !root) return true;
    if(!qf_read(q,x,&r) || (!r.p.d && !r.q.d)) return false;
    QPoly sign;
    const QPoly *p[2]={&sign,&r.p};
    if(log && !qp_mul(&sign,&r.p,&r.q)) return false;
    if(root && (!qf_read(root,x,&r) || !qp_mul(&r.p,&r.p,&r.q))) return false;
    if((!log || num(sign.c[0])>0) && (!root || num(r.p.c[0])>0)) return true;
    return qp_common_interval(p+!log,log+!!root)==1;
}

/* Single positive power, q polynomial, D square-free. At infinity
   t'=+/-q'/y has nonzero residues, hence t is transcendental over
   C(x,y). Logarithmic derivatives have no positive powers of t.
   If f=b*t^n/y, the coefficient of t^n therefore requires
       D*j'+D'*j/2 = b + c*q'
   for rational j, including the free leading constant at n+1.
   For f=a*t^n with n>1 and a=h' rationally, the same equation
   at n-1 has b=h*q' up to a nonzero constant. With polynomial b,
   j cannot have a finite pole: at a root of D the leading multiplier
   would be 1/2 minus the pole order. Reduce polynomial j from the
   highest degree, then check the residual modulo all multiples c*q'. */
static __attribute__((noinline)) bool gap(const Series *s,E q,E dq) {
    E a=s->row[0].a[0],b=s->row[0].a[1],x=s->x;
    QFrac r;
    if(!qf_read(q,x,&r) || r.q.d || r.p.d<2 || r.p.d>ROOT_DEG/2) return false;
    QPoly p,d,w;
    if(!qp_deriv(&p,&r.p) || !qf_read(s->D,x,&r) || r.q.d ||
       !squarefree_mod(r.p.c,r.p.d) || !qp_deriv(&w,&r.p)) return false;
    d=r.p;
    if(isint(b,0)) {
        if(s->row[0].n<=1 || !qf_read(a,x,&r)) return false;
        E h=rational_int(a,x);
        if(!h || !qf_read(h,x,&r) || !risch_identity611(sub(diff(h,x),a),x)) return false;
        b=mul(h,dq);
    } else if(!isint(a,0)) return false;
    if(!qf_read(b,x,&r) || r.q.d) return false;
    QPoly *v=&r.p;
    while(v->d>=d.d-1) {
        tick();
        int i=v->d-d.d+1;
        E k=mul(integer(2*i+d.d),d.c[d.d]);
        if(op(k)!=NUM) return false;
        E c=divide(neg(v->c[v->d]),k);
        if(!qp_addmul(v,&w,i,c) || (i && !qp_addmul(v,&d,i-1,mul(integer(2*i),c))))
            return false;
    }
    E c=divide(neg(qp_at(v,p.d)),p.c[p.d]);
    return qp_addmul(v,&p,0,c) && !qp_zero(v);
}

static E ladder(E f,E x,E t,bool *proved) {
    int k=op(t);
    E q=left(t),one=integer(1),zero=integer(0);
    bool circle=k==ASIN || k==ACOS,ab=k==LOG && op(q)==ABS;
    if(ab) q=left(q);
    int room=480;
    if(!bounded(f,&room) || !scalar_term(q)) return 0;
    Series s={.x=x,.t=t,.budget=96};
    E H=k==LOG?q:binary(circle?SUB:ADD,one,power(q,integer(2)));
    if(circle) s.D=H;
    if(!collect(&s,f,false,NULL,one,0,0,32)) return 0;
    if(s.count==1 && (!circle || s.row[0].n<1)) return 0;
    int lo=s.row[0].n,hi=lo;
    for(int i=1;i<s.count;i++) {
        int n=s.row[i].n;
        if(n<lo) lo=n;
        if(n>hi) hi=n;
    }
    if(hi-lo>12 || contains_kind(H,REAL)) return 0;
    E dq=diff(q,x);
    if(contains_kind(dq,REAL) || isint(dq,0)) return 0;
    bool affine=op(dq)==NUM;
    if(!open_branch(x,q,circle && affine?0:s.D,k==LOG && !ab,affine)) return 0;
    if(s.count==1) {
        *proved=gap(&s,q,dq);
        return 0;
    }
    E y=s.D?unary(SQRT,s.D):zero,rate=k==ACOS?neg(dq):dq;
    E half=s.D?divide(diff(s.D,x),integer(2)):zero;
    if(contains_kind(half,REAL)) return 0;
    E h=zero,j=zero,out=zero;
    for(int n=lo;n<=hi+1;n++) {
        tick();
        E a=zero,b=zero;
        for(int i=0;i<s.count;i++) if(s.row[i].n==n) {
            a=s.row[i].a[0]; b=s.row[i].a[1];
        }
        /* (h+j*y)'=h'+(D*j'+D'*j/2)/y. The remaining coefficient
           must equal (n+1)*t'*(h_next+j_next*y). Allow one extra
           power for a constant leading coefficient of the primitive.
           The index -1 must close separately because (t^0)'=0. */
        a=sub(a,diff(h,x));
        if(s.D) b=sub(b,add(mul(s.D,diff(j,x)),mul(half,j)));
        if(contains_kind(a,REAL) || contains_kind(b,REAL)) return 0;
        if(n>hi || n==-1) {
            if(!risch_identity611(a,x) || !risch_identity611(b,x)) return 0;
            h=j=zero;
            continue;
        }
        h=lift(circle?b:mul(a,H),x,rate,n+1);
        j=circle?lift(a,x,rate,n+1):
          isint(b,0)?zero:lift(mul(b,H),x,mul(rate,s.D),n+1);
        room=210;
        if(!h || !j || !bounded(h,&room) || !bounded(j,&room) ||
           contains_kind(h,REAL) || contains_kind(j,REAL)) return 0;
        out=add(out,mul(add(h,mul(j,y)),cas_pow_int(t,n+1)));
    }
    return contains_kind(out,REAL)?0:out;
}

E risch_inverse(E f,E x,bool *proved) {
    E a=angle(f,x);
    int kind=op(f);
    if(((kind>=ADD && kind<=DIV) || (a && kind==POW)) && scratch_available()>6200) {
        E t=a?a:risch_primitive_term(f,x);
        if(t) {
            CasCheckpoint check_saved=cas_checkpoint();
            int saved=check_saved.pool,mem=check_saved.mem;
            E ans=ladder(f,x,t,proved);
            scratch_release(mem);
            if(ans || *proved) return retain_expr(saved,ans);
            rewind_pool(saved);
        }
    }
    if(!a) return 0;
    QFrac q;
    E u=left(a);
    if(!qf_read(u,x,&q) || (!q.p.d && !q.q.d)) return fold(f,a,x);
    E v=var('?'),t=var(':'),scale;
    int weight=0;
    E g=cas_pull_factor(f,x,u,v,&scale,&weight);
    if(!g || isint(scale,0)) return 0;
    if(weight) {
        /* For u=a*x^n+b a residual x^k also descends if n divides k. */
        int n=q.p.d;
        if(q.q.d || !n || weight%n) return 0;
        for(int i=1;i<n;i++) if(!isint(q.p.c[i],0)) return 0;
        E monomial=divide(sub(v,q.p.c[0]),q.p.c[n]);
        g=mul(g,power(monomial,integer(weight/n)));
    }
    int k=op(a);
    E z=unary(SIN+k-ASIN,t);
    E root=k==ASIN?unary(COS,t):k==ACOS?unary(SIN,t):divide(integer(1),unary(COS,t));
    E dv=k==ACOS?neg(root):k==ASIN?root:power(root,integer(2));
    g=subst(g,unary(k,v),t);
    if(k!=ATAN) {
        E other=unary(k==ASIN?ACOS:ASIN,v);
        if(depends(g,other)) g=subst(g,other,sub(divide(cas_pi(),integer(2)),t));
    }
    E h=power(v,integer(2)),w=k==ATAN?add(integer(1),h):sub(integer(1),h);
    E radical=unary(SQRT,w);
    if(depends(g,radical)) g=subst(g,radical,root);
    g=mul(subst(g,v,z),dv);
    E y=risch_plain(g,t,proved);
    if(!y && !*proved) y=risch_parts(g,t,proved);
    if(!y) return 0;
    /* Preserve the principal sign of the square root in the answer. */
    y=subst(y,z,u);
    y=subst(y,k==ATAN?unary(COS,t):root,k==ATAN?divide(integer(1),subst(radical,v,u)):
                                                   subst(radical,v,u));
    return mul(scale,subst(y,t,a));
}
