/* Descend P(x) dx/B(x)^k before expanding the k-th power.
   If B=b R(U) and P=U' V(U), it suffices to reduce V/R^k over Q(U).
   The polynomial division test in cas_poly_pull711 is an identity
   test even at zeros of U'. No inverse of U or monotonicity is used. */
#include "qfield.h"
#define Z integer(0)
#define O integer(1)
extern bool cas_poly_pull711(const QFrac *,int,QPoly *,QFrac *);
extern E risch_rational_extra(E,E);

static E delta(E u,E w,int sign) {
    E s=unary(SQRT,sign>0?w:neg(w));
    if(sign>0) return divide(unary(ATAN,divide(u,s)),s);
    return divide(cas_log_abs(divide(sub(u,s),add(u,s))),cas_scale(2,s));
}

/* For a linear outer numerator the coefficients of the reduction
   are central binomial ratios c_j = (2j)!/(4^j j!^2). Sum the
   reciprocals in a finite binder to avoid a tree of k rational
   terms. Each coefficient is evaluated as a ratio before either
   factorial can overflow. */
static bool central_terms(E avoid,int count,E d,E r,E *scale,E *sum) {
    E n=integer(count);
    E j=0;
    for(const char *i="jklmnabcpqrstuvwxyzdfgh";*i;i++) {
        E v=var(*i);
        if(!depends(avoid,v) && lookup(*i)==v) { j=v; break; }
    }
    if(!j) return 0;
    E two=integer(2),b=cas_scale(2,j);
    E central=node(DIV,node(FACT,b,0),node(MUL,node(POW,integer(4),j),
                     node(POW,node(FACT,j,0),two)));
    E term=node(DIV,node(POW,divide(d,r),j),node(MUL,j,central));
    *sum=cas_finite_sum(term,j,O,n);
    *scale=cas_finite_fold(FINITE_PRODUCT,divide(sub(b,O),mul(b,d)),j,O,n);
    return true;
}
static E sq(E a) { return cas_pow_int(a,2); }
/* For Q=a*x^2+b*x+c, t=Q' and D=4ac-b^2 the primitives obey
   F_(j+1)=t/(j*D*Q^j)+2*(2j-1)*a*F_j/(j*D). Factor the common
   product once. Keep its index fresh even with parameter names. */
static E family(E f,E x,int n,E p,E r,E q,E a,E b,E c) {
    E u=cas_scale(2,a),k=divide(p,u),s=cas_sub_mul(r,k,b);
    E t=cas_add_mul(b,u,x),D=sub(cas_scale(4,mul(a,c)),sq(b));
    E h=divide(k,mul(integer(1-n),cas_pow_int(q,n-1)));
    if(isint(s,0)) return h;
    E eq=cas_sub_mul(h,s,divide(t,mul(cas_scale(4*n-2,a),right(f))));
    if(isint(D,0)) return eq;
    E step=divide(D,cas_scale(4,a)),scale,sum;
    if(!central_terms(f,n-1,step,q,&scale,&sum)) return 0;
    E v=mul(s,scale),tail=mul(divide(t,D),sum);
    int sign=cas_strict_sign(D);
    E plus=0,minus=0;
    if(sign>=0) {
        E root=unary(SQRT,D);
        E angle=divide(cas_scale(2,unary(ATAN,divide(t,root))),root);
        plus=cas_add_mul(h,v,add(angle,tail));
    }
    if(sign<=0) {
        E root=unary(SQRT,neg(D));
        E angle=divide(cas_log_abs(divide(sub(t,root),add(t,root))),root);
        minus=cas_add_mul(h,v,add(angle,tail));
    }
    if(sign) return sign>0?plus:minus;
    return piece(node(EQ,D,Z),eq,piece(node(GT,D,Z),plus,minus));
}
E cas_quad_power732(E f,E x) {
    E v=right(f),q=left(v),p=left(f);
    if(cas_exact_den(right(v))!=1) return 0;
    int n=num(right(v)),m,d;
    if(n<8 || n>4096 || polynomial_order(q,x)!=2 || !cas_sum_parameters(f,x)
       || (m=polynomial_order(p,x))<0 || m>1 || contains_kind(f,REAL)
       || contains_kind(f,IMAG) || contains_kind(f,PIECE) || contains_kind(f,INF)) return 0;
    E *g=cas_dense_poly(q,x,&d);
    if(d!=2) return 0;
    E *w=cas_dense_poly(p,x,&m);
    E a=g[2],b=g[1],c=g[0],r=w[0],s=m?w[1]:Z;
    E y=family(f,x,n,s,r,q,a,b,c);
    if(!y || contains_kind(y,REAL)) return 0;
    if(!contains_kind(a,VAR) || cas_strict_sign(a)) return y;
    /* Leading coefficient may vanish. Then the numerator can be
       improper with respect to the new base, so redivide explicitly. */
    E drop=0,constant=0;
    if(!isint(b,0)) {
        E l=cas_add_mul(c,b,x),j=divide(s,b);
        E head=divide(j,mul(integer(2-n),cas_pow_int(l,n-2)));
        E end=divide(cas_sub_mul(r,j,c),mul(integer(1-n),cas_pow_int(l,n-1)));
        drop=divide(add(head,end),b);
    }
    if(!isint(c,0) && (isint(b,0) || (contains_kind(b,VAR) && !cas_strict_sign(b))))
        constant=divide(mul(x,cas_add_mul(r,divide(s,integer(2)),x)),cas_pow_int(c,n));
    if(!drop) drop=constant;
    else if(constant) drop=piece(node(EQ,b,Z),constant,drop);
    return drop?piece(node(EQ,a,Z),drop,y):y;
}
static E compact(QPoly p,int k,E y,E d,E r,bool normalized) {
    if(p.d>1 || num(d)<=0) return 0;
    E m=qp_at(&p,1),c=p.c[0],n=integer(k-1);
    E head=isint(m,0)?Z:divide(neg(m),mul(integer(2*(k-1)),node(POW,r,n)));
    if(isint(c,0)) return head;
    E sum,scale;
    if(!central_terms(y,k-1,d,r,&scale,&sum)) return 0;
    E angle=delta(y,d,1);
    if(normalized) angle=sub(angle,divide(cas_pi(),cas_scale(2,unary(SQRT,d))));
    E tail=add(angle,mul(divide(y,cas_scale(2,d)),sum));
    return add(head,mul(mul(c,scale),tail));
}
/* R(z)=(z+h)^2+D.  Division by R gives one linear remainder per
   order.  Send the constant part to the next order by Hermite
   reduction, keeping the exact rational head separate. */
static E quadratic(QPoly p,const QPoly *q,int k,E u) {
    E h=divide(q->c[1],integer(2)),d=sub(q->c[0],mul(h,h));
    if(op(d)!=NUM || !num(d)) return 0;
    E y=add(u,h),r=qp_expr(q,u),carry=Z,head=Z;
    if(k>=10 && p.d<=1 && num(d)>0) {
        E m=qp_at(&p,1);
        p.c[0]=sub(p.c[0],mul(m,h));
        return compact(p,k,y,d,r,false);
    }
    if(k>32) return 0;
    for(int i=k;i>0;i--) {
        tick();
        QPoly b;
        if(!qp_divrem(&p,q,&b)) return 0;
        E m=qp_at(&p,1),c=add(carry,sub(p.c[0],mul(m,h)));
        E s=divide(m,integer(2));
        if(i==1) {
            if(!isint(s,0)) head=cas_add_mul(head,s,num(d)>0?unary(LOG,r):cas_log_abs(r));
            if(!isint(c,0)) head=cas_add_mul(head,c,delta(y,d,num(d)));
        } else {
            E w=divide(c,cas_scale(2*(i-1),d));
            E top=sub(mul(w,y),divide(s,integer(i-1)));
            if(!isint(top,0)) head=add(head,divide(top,cas_pow_int(r,i-1)));
            carry=cas_scale(2*i-3,w);
            if(contains_kind(carry,REAL)) return 0;
        }
        p=b;
    }
    for(int i=p.d;i>=0;i--) if(!isint(p.c[i],0))
        head=cas_add_mul(head,divide(p.c[i],integer(i+1)),cas_pow_int(u,i+1));
    return head;
}

static E solve(const QFrac *f,int m,int k,E x,E l,E h) {
    QPoly u;
    QFrac g;
    if(m==1) {
        g=*f;
        u=(QPoly){.d=1,.c={Z,O}};
    } else if(!cas_poly_pull711(f,m,&u,&g)) return 0;
    if(l && h) {
        /* When R has no real roots, the composition is regular
           throughout the path, even where U reverses direction. */
        /* At already numerical ends only use a centred quadratic
           with constant numerator. Subtracting two saturated tail
           values can destroy a short interval far from the peak. */
        if(!contains_kind(l,VAR) && !contains_kind(h,VAR) &&
           (!isint(l,0) || g.q.d!=2 || !isint(g.q.c[1],0) || g.p.d)) return 0;
        int count;
        QPoly d;
        if((g.q.d&1) || !qp_deriv(&d,&g.q) ||
           !qp_variation(&g.q,&d,&count) || count) return 0;
    }
    E z=qp_expr(&u,x),v=0;
    if(!l && k>=10 && g.q.d==2 && g.p.d<=1) {
        /* Exact chain rule on re-use; the public projection below
           expands only a complete trace. Keep a monomial pullback
           already represented by the original sparse trace intact. */
        E half=divide(g.q.c[1],integer(2));
        E d=sub(g.q.c[0],mul(half,half));
        if(op(d)==NUM && num(d)>0) {
            if(k>=32 && m>1 && !g.p.d && z==cas_pow_int(x,m) &&
               isint(g.q.c[1],0)) return 0;
            E q=list(g.q.c,3);
            if(!isint(g.p.c[0],0)) {
                E t=cas_poly_trace(q,z,integer(k),Z,x);
                if(!t) return 0;
                v=mul(g.p.c[0],t);
            }
            if(g.p.d) {
                E t=cas_poly_trace(q,z,integer(k),O,x);
                if(!t) return 0;
                t=mul(g.p.c[1],t);
                v=v?add(v,t):t;
            }
        }
    }
    if(!v && g.q.d==2) v=quadratic(g.p,&g.q,k,z);
    if(!v && k*g.q.d<=ROOT_DEG) {
        E form=divide(qp_expr(&g.p,x),cas_pow_int(qp_expr(&g.q,x),k));
        E y=k*g.q.d<=8?rational_int(form,x):0;
        if(!y) y=risch_rational_extra(form,x);
        if(y && !contains_kind(y,ROOTSUM) && !contains_kind(y,POLE_TRACE))
            v=subst(y,x,z);
    }
    if(!v || contains_kind(v,REAL)) return 0;
    return l && h?sub(subst(v,x,h),subst(v,x,l)):v;
}

static E descend(E p,E b,int k,E x,E l,E h) {
    int n=polynomial_order(b,x),d=polynomial_order(p,x);
    bool direct=n==2 && k>=10 && d>=0 && d<=1 && (l || k<32);
    if(!direct && (n<4 || n>ROOT_DEG || n*k<=8 || d<1 || d>ROOT_DEG)) return 0;
    QFrac f,tmp;
    if(!qf_read(p,x,&tmp) || tmp.q.d) return 0;
    f.p=tmp.p;
    if(!qf_read(b,x,&tmp) || tmp.q.d || tmp.p.d!=n) return 0;
    f.q=tmp.p;
    E a=f.q.c[n];
    if(!qp_scale(&f.q,divide(O,a))) return 0;
    for(int m=n/2;m>=(direct?1:2);m--) if(n%m==0 && (f.p.d+1)%m==0) {
        CasCheckpoint cp=cas_checkpoint();
        E v=solve(&f,m,k,x,l,h);
        if(v) {
            E scale=isint(a,1)?O:cas_pow_int(a,k);
            E y=divide(v,scale);
            if(!contains_kind(y,REAL)) return y;
        }
        cas_rewind(cp.mem,cp.pool);
    }
    return 0;
}
E cas_pull_power711(E f,E x,E l,E h) {
    if(op(f)!=DIV || contains_kind(f,REAL) ||
       cas_sum_parameters(f,x) || scratch_available()<5100) return 0;
    E b=right(f);
    int k=1;
    if(op(b)==POW && cas_exact_den(right(b))==1) {
        k=num(right(b));
        if(k<2 || k>4096) return 0;
        b=left(b);
    }
    if(!depends(left(f),x) && k<10) return 0;
    CasCheckpoint cp=cas_checkpoint();
    E v=descend(left(f),b,k,x,l,h);
    scratch_release(cp.mem);
    if(v) return retain_expr(cp.pool,v);
    rewind_pool(cp.pool);
    return 0;
}

/* The complete principal-part trace has additive constant chosen at
   positive infinity. Keep its exact derivative on the stored answer. */
static int quad_order(E args,int *power) {
    if(length(args)!=3) return 0;
    E q=left(args),k=nth(args,1),s=nth(args,2);
    if(op(q)!=LIST || op(left(q))!=NUM || op(k)!=NUM ||
       !isint(k,num(k)) || num(k)<10 || num(k)>4096) return 0;
    int n=length(q)-1,m=n/2;
    if(n<2 || n>ROOT_DEG || n%2 || !isint(nth(q,n),1) ||
       op(nth(q,m))!=NUM || (!isint(s,m-1) && !isint(s,n-1))) return 0;
    for(int i=1;i<n;i++) if(i!=m && !isint(nth(q,i),0)) return 0;
    *power=m;
    return num(k);
}
E cas_trace_quad711(E f) {
    E args=right(left(f)),u=left(left(f));
    int m,k=quad_order(args,&m);
    if(!k) return 0;
    u=cas_pow_int(u,m);
    E q=left(args),h=divide(nth(q,m),integer(2)),d=sub(left(q),mul(h,h));
    if(op(d)!=NUM || num(d)<=0) return 0;
    E y=add(u,h),r=add(cas_pow_int(y,2),d);
    QPoly p={.d=0,.c={O}};
    if(isint(nth(args,2),2*m-1)) p=(QPoly){.d=1,.c={neg(h),O}};
    E v=compact(p,k,y,d,r,true);
    return v?divide(v,integer(m)):0;
}
double cas_quad_value711(E args,double t) {
    int m,n=quad_order(args,&m);
    if(!n) return NAN;
    E q=left(args);
    if(m>1) t=pow(t,m);
    double h=scalar(nth(q,m))*.5,c=scalar(left(q)),d=c-h*h,y=t+h;
    if(!(d>0) || d<1e-7*c) return NAN;
    bool linear=isint(nth(args,2),2*m-1);
    double head=linear?-.5*pow(y*y+d,1-n)/(n-1):0;
    if(linear && h==0) return head/m;
    extern double cas_tail_quad711(double,int);
    double scale=pow(d,.5-n),tail=cas_tail_quad711(y/sqrt(d),n);
    if(!isfinite(scale) || (scale>1 && tail<1e-307)) return NAN;
    return (linear?head+h*(scale*tail):-scale*tail)/m;
}
