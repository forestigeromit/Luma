/* Strict elementary integration on open real intervals. Keep branch
   restrictions until all nested cuts are resolved, then match the
   integration constants at finite one-sided limits. */
#include "qfield.h"

/* On the original real domain ln(u) requires u>0. ln(u^(2k))
   requires only u!=0. Record requirements before reducing powers,
   including reciprocal arguments. Never look into a conditional. */
typedef struct { E positive[8]; int n,room; } LogLaw;
static E log_law(E f,LogLaw *s,bool scan,int depth) {
    if(!depth || --s->room<0) return 0;
    tick();
    CasView w=cas_view(f);
    E a=w.x,b=w.y;
    int k=w.kind;
    if(k==LOG) {
        E t=a,scale=integer(1);
        bool absolute=false;
        for(int j=0;j<8;j++) {
            E u=left(t),n=right(t);
            if(op(t)==ABS) absolute=true;
            else if(op(t)==DIV && isint(u,1)) scale=neg(scale);
            else if(op(t)==SQRT) {
                scale=mul(scale,rat(1,2));
                absolute=false;
            } else if(op(t)==POW && cas_exact_den(n)==1 && num(n)) {
                scale=mul(scale,n);
                absolute|=!(num(n)&1);
            } else break;
            if(op(scale)!=NUM) return 0;
            t=op(t)==DIV?n:u;
        }
        if(scan) {
            if(!absolute && s->n<8) s->positive[s->n++]=t;
            return f;
        }
        if(absolute) {
            if(op(t)==NEG) t=left(t);
            E base=unary(ABS,t);
            for(int j=0;j<s->n;j++) {
                E p=s->positive[j];
                if(p==t || (op(p)==NEG && left(p)==t)) { base=p; break; }
            }
            t=base;
        }
        return t==a && isint(scale,1)?f:mul(scale,unary(LOG,t));
    }
    if(k<ADD || k>NEG) return f;
    E u=log_law(a,s,scan,depth-1);
    if(!u) return 0;
    if(k==NEG) return u==a?f:neg(u);
    E v=log_law(b,s,scan,depth-1);
    if(!v || (k==DIV && isint(v,0)) ||
       (k==POW && isint(u,0) && cas_exact_num(v)<=0)) return 0;
    return u==a && v==b?f:binary(k,u,v);
}

enum Status { UNKNOWN, ELEMENTARY, OBSTRUCTION, EMPTY };
E cas_non_elementary_if(E condition)
{
    static char text[80]="Non-elem if ";
    render_expr(condition,text+12,sizeof text-12);
    return fail(text);
}

/* Exact order on signed rational square roots, including rational
   coefficients pulled out by the parser. A promotion is inconclusive. */
E cas_cut_square(E a,int *sign)
{
    int k=op(a);
    E v;
    if(k==NEG) {
        v=cas_cut_square(left(a),sign);
        if(v) *sign=-*sign;
        return v;
    }
    if(k==NUM) {
        *sign=(num(a)>0)-(num(a)<0);
        v=mul(a,a);
    } else if(k==SQRT && cas_exact_num(left(a))>0) {
        *sign=1;
        v=left(a);
    } else if(k==MUL && op(left(a))==NUM) {
        int s;
        E p=cas_cut_square(left(a),&s),q=cas_cut_square(right(a),sign);
        if(!p || !q) return 0;
        *sign*=s;
        v=mul(p,q);
    } else return 0;
    return op(v)==NUM?v:0;
}
int risch_cut_compare(E a,E b)
{
    if(op(a)==ALG_ROOT) return cas_root_order(a,b);
    if(op(b)==ALG_ROOT) {
        int cmp=cas_root_order(b,a);
        return cmp==2?2:-cmp;
    }
    int s=1,t=1;
    if(op(a)!=NUM || op(b)!=NUM) {
        a=cas_cut_square(a,&s);
        b=cas_cut_square(b,&t);
        if(!a || !b) return 2;
        if(s!=t) return s<t?-1:1;
    }
    int64_t d=(int64_t)num(a)*den(b)-(int64_t)num(b)*den(a);
    return s*((d>0)-(d<0));
}
bool risch_interior(E t,E lo,E hi)
{
    return op(t)==NUM && (!lo || risch_cut_compare(t,lo)==1) && (!hi || risch_cut_compare(t,hi)==-1);
}
/* A nonzero rational function tends to zero or infinity at most
   algebraically. A polynomial zero beats any fixed log power. */
static bool vanishing_product(E p,E f,E x,E c)
{
    if(op(f)==POW && cas_exact_den(right(f))==1 && num(right(f))>0)
        f=left(f);
    if((op(f)!=LOG && op(f)!=ATAN && op(f)!=SIN && op(f)!=COS) ||
       polynomial_order(p,x)<1 || !isint(subst(p,x,c),0)) return false;
    if(op(f)!=LOG) return true;
    E a=left(f);
    QFrac v;
    return qf_read(op(a)==ABS?left(a):a,x,&v) && !qp_zero(&v.p);
}
static E endpoint_raw(E y,E x,E c)
{
    tick();
    if(!depends(y,x)) return y;
    /* A floating cut such as sqrt(2) can make log(abs(c^2-2))
       spuriously finite. Also check the exact specialization. */
    if(isfinite(numeric(y,x,numeric(c,0,0)))) {
        E t=cas_guarded_subst(y,x,c);
        if(isfinite(numeric(t,0,0))) return t;
    }
    E a=left(y),b=right(y);
    int k=op(y);
    if(k==MUL && (vanishing_product(a,b,x,c) || vanishing_product(b,a,x,c)))
        return integer(0);
    if(k==EXP || k==ATAN || k==SIN || k==COS || k==SINH || k==COSH || k==ABS) {
        E v=endpoint_raw(a,x,c);
        return v?unary(k,v):0;
    }
    if(k==NEG || k==ADD || k==SUB || k==MUL || (k==DIV && !depends(b,x))) {
        E v=endpoint_raw(a,x,c);
        if(!v || k==NEG) return v?neg(v):0;
        E w=endpoint_raw(b,x,c);
        return w?binary(k,v,w):0;
    }
    return 0;
}

/* Extract every rational logarithm's order at the cut, using the
   same local parameter D=x-c (or x^2-c^2 for irrational cuts).
   log(abs(R)) = ord_D(R) log(abs(D)) + log(abs(R/D^ord)).
   Opposite logs may cancel only after their coefficients are collected. */
static E local_logs(E y,E x,const QPoly *d,E term,QFrac *z)
{
    tick();
    CasView view_y=cas_view(y);
    int k=view_y.kind;
    E a=view_y.x,b=view_y.y;
    if(k==LOG) {
        if(!qf_read(op(a)==ABS?left(a):a,x,z) || qp_zero(&z->p)) return y;
        int order=0;
        while(qp_div(&z->p,&z->p,d)) order++;
        while(qp_div(&z->q,&z->q,d)) order--;
        if(!order) return y;
        E r=qf_expr(z,x);
        return add(cas_scale(order,term),cas_log_abs(r));
    }
    if(k!=ADD && k!=SUB && k!=MUL && k!=NEG && (k!=DIV || depends(b,x))) return y;
    E u=local_logs(a,x,d,term,z);
    E v=b?local_logs(b,x,d,term,z):0;
    if(u==a && v==b) return y;
    return b?binary(k,u,v):neg(u);
}
static E endpoint(E y,E x,E c)
{
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E t=endpoint_raw(y,x,c);
    if(t) return t;
    rewind_pool(saved);
    QPoly d={1,{neg(c),integer(1)}};
    if(op(c)!=NUM) {
        int sign;
        E v=cas_cut_square(c,&sign);
        if(!v) return 0;
        d=(QPoly){2,{neg(v),integer(0),integer(1)}};
    }
    E term=cas_log_abs(qp_expr(&d,x));
    QFrac *z=scratch(sizeof *z);
    E h=local_logs(y,x,&d,term,z);
    if(polynomial_order(h,term)==1) {
        int n;
        E *p=cas_dense_poly(h,term,&n);
        if(!n || (qf_read(p[1],x,z) && !z->q.d &&
           qp_divrem(&z->p,&d,NULL) && qp_zero(&z->p)))
            t=endpoint_raw(p[0],x,c);
    }
    scratch_release(mem);
    return retain_expr(saved,t);
}

/* A genuine pole of a reduced rational integrand forces a logarithm
   or a negative power in its primitive. Keep local constants independent
   across such a cut. Definite integration checks convergence separately. */
static bool rational_pole(E f,E x,E c)
{
    while(op(f)==NEG || ((op(f)==MUL || op(f)==DIV) && !depends(right(f),x)) ||
          (op(f)==MUL && !depends(left(f),x)))
        f=op(f)==MUL && !depends(left(f),x)?right(f):left(f);
    if(op(f)==DIV && !depends(left(f),x)) f=divide(integer(1),right(f));
    QFrac a;
    if(!qf_read(f,x,&a) || !a.q.d) return false;
    if(op(c)==NUM) {
        E v=a.q.c[a.q.d];
        for(int i=a.q.d-1;i>=0;i--) {
            v=add(mul(v,c),a.q.c[i]);
            if(op(v)!=NUM) return false;
        }
        return isint(v,0);
    }
    int sign;
    E d=cas_cut_square(c,&sign);
    if(!d) return false;
    QPoly q={2,{neg(d),integer(0),integer(1)}};
    return qp_divrem(&a.q,&q,NULL) && qp_zero(&a.q);
}
E cas_piece_join(E p,E u,E v,bool strict)
{
    E condition=left(p),x=left(condition),c=right(condition);
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    bool pole=rational_pole(left(right(p)),x,c) || rational_pole(right(right(p)),x,c);
    cas_rewind(mem,saved);
    if(pole || cas_cut_pole(left(right(p)),x,integer(0),c) ||
       cas_cut_pole(right(right(p)),x,integer(0),c))
        return piece(condition,u,v);
    E l=endpoint(u,x,c),r=endpoint(v,x,c);
    if(!l || !r) {
        if(strict || isfinite(numeric(c,0,0))) return 0;
        l=subst(u,x,c);
        r=subst(v,x,c);
    }
    return piece(condition,u,add(v,sub(l,r)));
}

/* A high-degree factor outside an exponential can dominate the size
   of the entire radical tower. Try its rational logarithmic derivative
   before allocating coordinates for all conjugates. The depth and
   real branch of the original expression have already been checked. */
static int weight_parts(E f) {
    tick();
    int k=op(f);
    if(k==EXP) return 1;
    if(k==POW && cas_exact_den(right(f))>=16) return 2;
    if(k==NEG) return weight_parts(left(f));
    if(k==MUL || k==DIV) return weight_parts(left(f))|weight_parts(right(f));
    return 0;
}

/* Split one real absolute value at its genuine sign changes. For a
   principal square root of P/Q use P*Q=H^2*d, d a positive rational,
   so the result is sqrt(d)*|H/Q|. For |P/Q| use H=P. Repeated
   factors of H*Q do not change sign. Keep denominators with real
   zeros out of this transformation: their cuts may also be poles. */
E risch_signs66(E f,E x,bool residual) {
    int k=op(f);
    QPoly *p=scratch_try(3*sizeof *p);
    if(!p) return 0;
    QFrac *z=scratch_try(sizeof *z);
    if(!z || !qf_read(left(f),x,z) || (!z->p.d && !z->q.d)) return 0;
    if(z->q.d) {
        int roots;
        if(!qp_deriv(p,&z->q) || !qp_variation(&z->q,p,&roots) || roots) return 0;
    }
    QPoly *h=p+1,*s=p+2;
    E scale=integer(1);
    if(k==ABS) *h=z->p;
    else {
        if(!qp_mul(p,&z->p,&z->q) || !qp_desquare(p,h)) return 0;
        if(p->d ? (!residual || !h->d) : (residual || num(p->c[0])<=0)) return 0;
        scale=unary(SQRT,qp_expr(p,x));
    }
    if(!qp_mul(s,h,&z->q) || !qp_desquare(s,p) || s->d>2) return 0;
    E v=mul(scale,divide(qp_expr(h,x),qp_expr(&z->q,x)));
    /* A reduced fraction of denominator two has odd numerator. */
    if(k==POW) v=power(v,integer(num(right(f))));
    E a=s->c[s->d],c=s->c[0];
    if(num(a)<0) v=neg(v);
    if(!s->d) return v;
    if(s->d==1) {
        E t=divide(neg(c),a);
        return op(t)==NUM?piece(node(LT,x,t),neg(v),v):0;
    }
    E b=s->c[1];
    E d=sub(mul(b,b),mul(integer(4),mul(a,c)));
    if(op(d)!=NUM) return 0;
    if(num(d)<=0) return v;
    E l,r;
    if(isint(b,0)) {
        E t=divide(neg(c),a);
        if(op(t)!=NUM) return 0;
        r=unary(SQRT,t); l=neg(r);
    } else {
        E t=unary(SQRT,d),q=mul(integer(2),a);
        if(op(t)!=NUM || op(q)!=NUM) return 0;
        if(num(a)<0) t=neg(t);
        l=divide(sub(neg(b),t),q); r=divide(add(neg(b),t),q);
        if(op(l)!=NUM || op(r)!=NUM) return 0;
    }
    return piece(node(LT,x,l),v,piece(node(LT,x,r),neg(v),v));
}
static E split_square(E f,E x,E *target) {
    tick();
    int k=op(f);
    if(k<ADD || k>ABS) return 0;
    E b=right(f);
    if(k==ABS || k==SQRT || (k==POW && cas_exact_den(b)==2)) {
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        E v=risch_signs66(f,x,false);
        scratch_release(mem);
        if(v && v!=f) { *target=f; return retain_expr(saved,v); }
        rewind_pool(saved);
    }
    E v=split_square(left(f),x,target);
    return !v && b?split_square(b,x,target):v;
}

/* An exact zero survives composition with any of these functions.
   Test the rational argument after stripping the wrappers. */
static bool zero_on_branch(E f,E x,QFrac *z)
{
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==NEG || k==SIN || k==TAN || k==ASIN || k==ATAN || k==SINH ||
       k==TANH || k==ABS || k==SQRT || (k==POW && cas_exact_num(b)>0))
        return zero_on_branch(a,x,z);
    if(k==SUB && isint(b,1) && (op(a)==EXP || op(a)==COS || op(a)==COSH))
        return zero_on_branch(left(a),x,z);
    if(k==MUL || k==DIV)
        return zero_on_branch(a,x,z) || (k==MUL && zero_on_branch(b,x,z));
    extern bool risch_real_zero(E);
    extern bool risch_tangent_zero(E);
    if((k==ADD || k==SUB) && risch_real_zero(f)) return true;
    if(risch_tangent_zero(f)) return true;
    return qf_read(f,x,z) && qp_zero(&z->p);
}

/* A side substitution may make a divisor vanish identically even
   when addition has left it syntactically nonzero, e.g. -(x+1)+x+1.
   Discard only that empty interval before calling any quotient rule. */
static bool vanishing_divisor(E f,E x) {
    int k=op(f);
    if(k<ADD || k>ABS) return false;
    tick();
    E a=left(f),b=right(f);
    if(k==DIV || k==LOG || (k==POW && cas_exact_num(b)<0)) {
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        QFrac *v=scratch_try(sizeof *v);
        bool empty=v && zero_on_branch(k==DIV?b:a,x,v);
        cas_rewind(mem,saved);
        if(empty) return true;
    }
    return vanishing_divisor(a,x) || (b && vanishing_divisor(b,x));
}

/* The general tangent chart may expand O(n) coefficients before
   failing its recurrence. A single high power admits a
   constant-space pole test and a finite-sum primitive. Detect powers
   under sums but always pass the whole expression to the chart. */
static bool large_angle_power(E f) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==MUL || k==DIV || k==ADD || k==SUB)
        return large_angle_power(a) || large_angle_power(b);
    if(k==NEG) return large_angle_power(a);
    if(k!=POW || cas_exact_den(b)!=1 || (num(b)>=-ROOT_DEG && num(b)<=ROOT_DEG)) return false;
    if(op(a)==DIV && isint(left(a),1)) a=right(a);
    if(op(a)==ADD || op(a)==SUB) {
        if(isint(left(a),1) || isint(left(a),-1)) a=right(a);
        else if(isint(right(a),1) || isint(right(a),-1)) a=left(a);
        if(op(a)!=TANH) return false;
    }
    if(op(a)==TAN || op(a)==TANH) return num(b)<-64 || num(b)>64;
    return op(a)==SIN || op(a)==COS || op(a)==SINH || op(a)==COSH;
}
/* A radical amplitude in an oscillating exponential can exhaust
   the unstructured coefficient search before the Laurent pass. */
static bool radical_circle(E f) {
    int k=op(f);
    if(k==EXP) return contains_kind(left(f),SQRT) &&
        (contains_kind(left(f),SIN) || contains_kind(left(f),COS));
    if(k<ADD || k>NEG) return false;
    tick();
    return radical_circle(left(f)) || (right(f) && radical_circle(right(f)));
}
/* Some generic rules expand a large angle power, or discard an
   invalid real branch by simplifying the integrand too early. */
bool cas_branch_priority(E f,E x,bool split) {
    if(large_angle_power(f) || radical_circle(f)) return true;
    if(split) return contains_kind(f,SQRT) || contains_kind(f,LOG) || op(f)==DIV;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    bool empty=!cas_branch_input(f,x,0,0) ||
               ((op(f)==DIV || op(f)==LOG) && vanishing_divisor(f,x));
    cas_rewind(mem,saved);
    if(empty) fail("No real interval");
    return false;
}
extern E risch_algebraic_tangent(E,E,E,E,bool *);
extern E risch_moving_den(E,E,E,E,bool *);
extern E risch_periodic65(E,E);
static E integrate(E f,E x,E lo,E hi,bool top,enum Status *status)
{
    tick();
    *status=UNKNOWN;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E p=split_piece(f,x);
    if(!p) {
        rewind_pool(saved);
        E g=cas_branch_input(f,x,lo,hi);
        if(!g || ((lo || hi || op(g)==LOG || op(g)==DIV) && vanishing_divisor(g,x))) { *status=EMPTY; return 0; }
        E source=g;
        int unchanged=mark(),before;
        g=risch_periodic65(g,x);
        if(!g || (g!=source && !(g=cas_branch_input(g,x,lo,hi)))) { *status=EMPTY; return 0; }
    try_source:
        before=mark();
        bool proved=false;
        E v=0;
        /* Large powers of normal exponential primes can exhaust
           the generic recurrence before it recognizes the prime.
           Test them before any expansion of Q^m. */
        E q=op(g)==DIV?right(g):g;
        extern E risch_log_moment66(E,E,E,E);
        if((v=risch_log_moment66(f,x,lo,hi))) goto finish;
        if((v=risch_trace(g,x,true))) goto finish;
        if((v=risch_join_product(g,x,lo,hi,false))) goto finish;
        bool early=op(q)==POW && (op(left(q))==ADD || op(left(q))==SUB) &&
            (op(right(q))==WIDE || (cas_exact_den(right(q))==1 &&
             (num(right(q))>=2 || num(right(q))<=-2)));
        if(early) {
            v=risch_moving_den(g,x,lo,hi,&proved);
            scratch_release(mem);
            /* For squares and cubes keep the earlier compact quotient
               when it is available. Negative certificates need no
               further Hermite expansion. */
            if(proved || (v && (op(right(q))==WIDE || num(right(q))>=4 ||
                                num(right(q))<=-4))) goto finish;
            early=!v; /* Retry a positive candidate if compact reduction fails. */
            v=0;
            rewind_pool(before);
        }
        bool weight=weight_parts(g)==3;
        bool fast=large_angle_power(g);
        if(fast) {
            v=risch_algebraic_tangent(g,x,lo,hi,&proved);
            scratch_release(mem);
            if(!v) rewind_pool(before);
        }
        if(!v && !proved && weight) v=risch_gain(g,x,lo,hi,&proved);
        /* Fold entire Laurent modes before splitting products and
           sums. Exact trigonometric cancellations can span terms. */
        if(!v && !proved) v=risch_rad_laurent(g,x,lo,hi,&proved);
        extern E risch_circle62(E,E,E,E,bool *);
        bool circle=!v && !proved && radical_circle(g);
        if(circle) {
            cas_rewind(mem,before);
            v=risch_circle62(g,x,lo,hi,&proved);
            scratch_release(mem);
            if(!v) rewind_pool(before);
        }
        if(!v && !proved) v=cas_risch_mode(g,x,&proved,top);
        if(!v && !proved && top) {
            /* A half-angle primitive has independent constants across
               branch zeros. Do not use it for endpoint differences. */
            extern E risch_half614(E,E);
            cas_rewind(mem,before);
            v=risch_half614(g,x);
        }
        if(!v && !proved && top) v=cas_radical_branches(g,x,&proved);
        if(!v && !proved) {
            cas_rewind(mem,before);
            if(!weight) v=risch_gain(g,x,lo,hi,&proved);
            if(!v && !proved && !fast) v=risch_algebraic_tangent(g,x,lo,hi,&proved);
            scratch_release(mem);
        }
        if(!v && !proved) {
            rewind_pool(before);
            E target,u=split_square(g,x,&target);
            if(u) {
                E w=cas_guarded_subst(g,target,u);
                if(w!=g) return integrate(w,x,lo,hi,top,status);
            }
        }
        if(proved && (lo || hi)) {
            extern bool risch_log_witness(E,E,E,E);
            if(!risch_log_witness(g,x,lo,hi)) proved=false;
        }
        if(!v && !proved) {
            extern E risch_single_mode(E,E,E,E,bool *);
            cas_rewind(mem,before);
            v=risch_single_mode(g,x,lo,hi,&proved);
        }
        if(!v && !proved) {
            extern E risch_exp_tangent(E,E,E,E,bool *);
            cas_rewind(mem,before);
            v=risch_exp_tangent(g,x,lo,hi,&proved);
        }
        if(!v && !proved && (op(g)==SQRT || (op(g)>=MUL && op(g)<=NEG))) {
            extern E risch_conic_branch(E,E,E,E,bool *);
            cas_rewind(mem,before);
            v=risch_conic_branch(g,x,lo,hi,&proved);
        }
        if(!v && !proved && !early && (op(g)==DIV || op(g)==POW)) {
            cas_rewind(mem,before);
            v=risch_moving_den(g,x,lo,hi,&proved);
        }
        if(!v && !proved && !circle) {
            cas_rewind(mem,before);
            v=risch_circle62(g,x,lo,hi,&proved);
            scratch_release(mem);
            if(!v) rewind_pool(before);
        }
        if(!v && !proved) v=risch_trace(g,x,false);
    finish:
        if(v) v=cas_guard_primitive(g,x,v);
        /* A quarter-turn shift can separate sin and cos from the
           matching tangent phase. Other exact reductions depend on the
           original grouping of sums. Retry that chart once if the
           reduced form supplied neither a primitive nor a proof. */
        if(!v && !proved && g!=source) {
            cas_rewind(mem,unchanged);
            g=source;
            goto try_source;
        }
        if(!v && !proved) {
            extern E risch_dep66(E,E);
            cas_rewind(mem,before);
            E w=risch_dep66(g,x);
            if(w && w!=g) return integrate(w,x,lo,hi,top,status);
        }
        if(!v && !proved && top && !lo && !hi) {
            extern E risch_domain617(E,E,bool *,bool *);
            bool empty=false;
            cas_rewind(mem,before);
            v=risch_domain617(g,x,&proved,&empty);
            if(!v && !proved && !empty) {
                extern E risch_identity619(E,E,bool *,bool *);
                cas_rewind(mem,before);
                v=risch_identity619(g,x,&proved,&empty);
            }
            if(!v && !proved && !empty) {
                extern E risch_phase619(E,E,bool *,bool *);
                cas_rewind(mem,before);
                v=risch_phase619(g,x,&proved,&empty);
            }
            if(!v && !proved && !empty) {
                extern E risch_hyper619(E,E,bool *,bool *);
                cas_rewind(mem,before);
                v=risch_hyper619(g,x,&proved,&empty);
            }
            if(!v && !proved && !empty) {
                extern E risch_logpole620(E,E,bool *,bool *);
                cas_rewind(mem,before);
                v=risch_logpole620(g,x,&proved,&empty);
            }
            if(!v && !proved && !empty) {
                extern E risch_pull620(E,E,bool *,bool *);
                cas_rewind(mem,before);
                v=risch_pull620(g,x,&proved,&empty);
            }
            if(!v && !proved && !empty) {
                extern E risch_rates620(E,E,bool *,bool *);
                cas_rewind(mem,before);
                v=risch_rates620(g,x,&proved,&empty);
            }
            if(!v && !proved && !empty) {
                extern E risch_extra619(E,E,bool *);
                cas_rewind(mem,before);
                v=risch_extra619(g,x,&proved);
            }
            if(!v && !proved && !empty) {
                extern E risch_fold622(E,E,bool *,bool *);
                cas_rewind(mem,before);
                v=risch_fold622(g,x,&proved,&empty);
            }
            if(empty) { cas_rewind(mem,saved); *status=EMPTY; return 0; }
            if(v) v=cas_guard_primitive(g,x,v);
        }
        if(!v && !proved && top) {
            extern E risch_half621(E,E,bool *);
            cas_rewind(mem,before);
            v=risch_half621(g,x,&proved);
            if(v) v=cas_guard_primitive(g,x,v);
        }
        if(!v && !proved && top) {
            extern E risch_phase622(E,E,bool *);
            cas_rewind(mem,before);
            v=risch_phase622(g,x,&proved);
            if(v) v=cas_guard_primitive(g,x,v);
        }
        if(!v && !proved && top && !lo && !hi) {
            extern E risch_exp622(E,E,bool *);
            cas_rewind(mem,before);
            v=risch_exp622(g,x,&proved);
            if(v) v=cas_guard_primitive(g,x,v);
        }
        if(!v && !proved && top && !lo && !hi) {
            extern E risch_log623(E,E,bool *);
            cas_rewind(mem,before);
            v=risch_log623(g,x,&proved);
            if(v) v=cas_guard_primitive(g,x,v);
        }
        *status=v?ELEMENTARY:proved?OBSTRUCTION:UNKNOWN;
        scratch_release(mem);
        return retain_expr(saved,v);
    }
    if(op(p)!=PIECE) return integrate(p,x,lo,hi,top,status);
    E condition=left(p),cut=right(condition),a=left(right(p)),b=right(right(p));
    int sign;
    if(op(condition)!=LT || left(condition)!=x ||
       (op(cut)!=NUM && !cas_cut_square(cut,&sign))) return 0;
    int below=lo?risch_cut_compare(cut,lo):1,above=hi?risch_cut_compare(hi,cut):1;
    if(below==2 || above==2) return 0;
    if(below<=0) return integrate(b,x,lo,hi,top,status);
    if(above<=0) return integrate(a,x,lo,hi,top,status);
    enum Status l,r;
    E u=integrate(a,x,lo,cut,false,&l);
    E v=integrate(b,x,cut,hi,false,&r);
    if(l==EMPTY) { *status=r; return v; }
    if(r==EMPTY) { *status=l; return u; }
    if(l==OBSTRUCTION && r==OBSTRUCTION) { *status=OBSTRUCTION; return 0; }
    if(top && !lo && !hi) {
        if(l==OBSTRUCTION && v) return cas_non_elementary_if(condition);
        if(r==OBSTRUCTION && u) return cas_non_elementary_if(node(GT,x,cut));
    }
    if(!u || !v) return 0;
    E y=cas_piece_join(p,u,v,true);
    if(!y) return 0;
    *status=ELEMENTARY;
    return retain_expr(saved,y);
}

/* The recursive integral can be called below a nested derivative.
   Keep the large late-stage work arrays out of its live stack. */
static __attribute__((noinline)) E late_integral(E f,E x,E restriction,bool strict,
                                               E lo,E hi,enum Status s,CasCheckpoint cp)
{
    int saved=cp.pool,mem=cp.mem;
    E y=0;
    if(!restriction && s==UNKNOWN && (op(f)==DIV || op(f)==MUL)) {
        extern E risch_tr625(E,E);
        extern bool risch_obstruction625(E,E);
        cas_rewind(mem,saved);
        if(risch_obstruction625(f,x)) s=OBSTRUCTION;
        cas_rewind(mem,saved);
        if(s==UNKNOWN) y=risch_tr625(f,x);
        if(y) return retain_expr(saved,y);
        cas_rewind(mem,saved);
    }
    if(!restriction && s==UNKNOWN && op(f)==DIV && !contains_kind(right(f),ABS)) {
        extern E risch_alg623(E,E,bool *,bool *);
        bool proved=false,empty=false;
        cas_rewind(mem,saved);
        y=risch_alg623(f,x,&proved,&empty);
        scratch_release(mem);
        if(y) return retain_expr(saved,y);
        if(empty) return fail("No real interval");
    }
    /* A sign split may have hidden log(abs(k*x)) on a nonempty arc.
       Use the original input after both real-domain checks. */
    if(!restriction && s==UNKNOWN) {
        extern E risch_exp623(E,E,bool *);
        bool proved=false;
        cas_rewind(mem,saved);
        y=risch_exp623(f,x,&proved);
        if(y) return retain_expr(saved,y);
        if(proved) s=OBSTRUCTION;
    }
    if(!restriction && s==UNKNOWN && op(f)==EXP) {
        extern bool risch_rde624(E,E);
        cas_rewind(mem,saved);
        if(risch_rde624(f,x)) s=OBSTRUCTION;
        cas_rewind(mem,saved);
    }
    if(s==UNKNOWN) {
        extern int risch_hol627(E,E,E,E);
        cas_rewind(mem,saved);
        int test=risch_hol627(f,x,lo,hi);
        cas_rewind(mem,saved);
        if(test<0) return fail("No real interval");
        if(test>0) s=OBSTRUCTION;
    }
    if(!restriction && s==UNKNOWN) {
        extern E risch_pow627(E,E,bool *);
        bool proved=false;
        cas_rewind(mem,saved);
        y=risch_pow627(f,x,&proved);
        scratch_release(mem);
        if(y) return retain_expr(saved,y);
        if(proved) s=OBSTRUCTION;
    }
    if(!restriction && s==UNKNOWN) {
        extern E risch_tower626(E,E,bool *);
        bool proved=false;
        cas_rewind(mem,saved);
        y=risch_tower626(f,x,&proved);
        scratch_release(mem);
        if(y) return retain_expr(saved,y);
        if(proved) s=OBSTRUCTION;
    }
    if(!restriction && s==UNKNOWN) {
        extern E risch_rad625(E,E,bool *);
        bool proved=false;
        cas_rewind(mem,saved);
        y=risch_rad625(f,x,&proved);
        scratch_release(mem);
        if(y) return retain_expr(saved,y);
        if(proved) s=OBSTRUCTION;
    }
    if(restriction && s==UNKNOWN) {
        extern E cas_rad_interval626(E,E,E,E);
        cas_rewind(mem,saved);
        y=cas_rad_interval626(f,x,lo,hi);
        scratch_release(mem);
        if(y) return retain_expr(saved,y);
    }
    if(s==UNKNOWN && (op(f)==EXP || op(f)==MUL)) {
        extern E risch_branch626(E,E,E,E,bool *);
        bool proved=false;
        cas_rewind(mem,saved);
        y=risch_branch626(f,x,lo,hi,&proved);
        scratch_release(mem);
        if(y) return retain_expr(saved,y);
        if(proved) s=OBSTRUCTION;
    }
    if(s==UNKNOWN) {
        extern E cas_rate623(E,E,bool,bool *);
        bool proved=false;
        cas_rewind(mem,saved);
        y=cas_rate623(f,x,strict,&proved);
        scratch_release(mem);
        if(y) return retain_expr(saved,y);
        if(proved) s=OBSTRUCTION;
    }
    /* The legacy command asks only for elementary primitives. For
       int(f,x,condition), check the real interval before considering
       the same special functions as the unrestricted command. */
    if(!strict) {
        cas_rewind(mem,saved);
        /* An exact turn may expose a special-function integral that
           was not visible in the original input. */
        E g=risch_periodic65(f,x);
        if(g && (restriction || g!=f)) {
            y=special_primitive(g,x);
            if(y) return y;
        }
        extern E cas_special619(E,E);
        cas_rewind(mem,saved);
        y=cas_special619(f,x);
        if(y) return y;
    }
    if(!restriction && s==UNKNOWN) {
        extern E risch_poly76(E,E,bool,bool *);
        bool proved=false;
        cas_rewind(mem,saved);
        y=risch_poly76(f,x,strict,&proved);
        scratch_release(mem);
        if(y) return retain_expr(saved,y);
        if(proved) s=OBSTRUCTION;
    }
    if(!restriction && s==UNKNOWN) {
        extern E risch_projection77(E,E);
        cas_rewind(mem,saved);
        y=risch_projection77(f,x);
        scratch_release(mem);
        if(y) return retain_expr(saved,y);
    }
    if(!restriction && s==UNKNOWN) {
        extern E risch_puiseux77(E,E,bool *);
        bool proved=false;
        cas_rewind(mem,saved);
        y=risch_puiseux77(f,x,&proved);
        scratch_release(mem);
        if(y) return retain_expr(saved,y);
        if(proved) s=OBSTRUCTION;
    }
    if(!restriction && s==UNKNOWN) {
        extern E risch_weight78(E,E);
        cas_rewind(mem,saved);
        y=risch_weight78(f,x);
        scratch_release(mem);
        if(y) return retain_expr(saved,y);
    }
    if(!restriction && s==UNKNOWN) {
        extern E risch_paramlog71(E,E,bool,bool *);
        bool generic=false;
        cas_rewind(mem,saved);
        y=risch_paramlog71(f,x,strict,&generic);
        if(y) return retain_expr(saved,y);
        if(generic) return fail("Generic non-elementary");
    }
    if(!restriction && s==UNKNOWN) {
        extern E risch_tower711(E,E);
        cas_rewind(mem,saved);
        y=risch_tower711(f,x);
        scratch_release(mem);
        if(y) return retain_expr(saved,y);
    }
    if(!restriction && s==UNKNOWN && contains_kind(f,LOG) && !contains_kind(f,PIECE)
        && !contains_kind(f,IMAG) && !contains_kind(f,REAL)) {
        LogLaw law={.room=192};
        cas_rewind(mem,saved);
        E t=log_law(f,&law,true,24)?log_law(f,&law,false,24):0;
        if(t && t!=f && !contains_kind(t,REAL) && !vanishing_divisor(t,x)) {
            bool proved=false;
            if(isint(t,0)) return t;
            E value=cas_risch_mode(t,x,&proved,strict);
            scratch_release(mem);
            if(value) return retain_expr(saved,cas_guard_primitive(t,x,value));
            if(proved) s=OBSTRUCTION;
        }
    }
    if(s==OBSTRUCTION) return fail("Non-elementary");
    return fail(strict?"Risch unresolved":"No primitive rule");
}

E cas_branch_integral(E f,E x,E restriction,bool strict)
{
    E lo=0,hi=0;
    if(restriction) {
        CasView view_restriction=cas_view(restriction);
        int k=view_restriction.kind;
        E a=view_restriction.x,b=view_restriction.y;
        E c=a==x?b:a;
        int sign;
        if((k!=LT && k!=GT) || (a!=x && b!=x) ||
           (op(c)!=NUM && !cas_cut_square(c,&sign)))
            return fail("Use x<c or x>c");
        if((a==x)==(k==GT)) lo=a==x?b:a;
        else hi=a==x?b:a;
    }
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    enum Status s;
    if(restriction) {
        extern E cas_zero_base622(E,E,E,E);
        E v=cas_zero_base622(f,x,lo,hi);
        if(v) { scratch_release(mem); return retain_expr(saved,v); }
        cas_rewind(mem,saved);
    }
    if(!strict && restriction) {
        extern E cas_param619(E,E);
        E y=cas_param619(f,x);
        if(y) return y;
        cas_rewind(mem,saved);
    }
    E y=integrate(f,x,lo,hi,true,&s);
    if(y) return y;
    if(s==EMPTY) return fail("No real interval");
    return late_integral(f,x,restriction,strict,lo,hi,s,check_saved);
}
