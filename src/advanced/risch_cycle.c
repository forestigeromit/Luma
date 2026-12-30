/* Rational hyperexponentials over a circle or hyperbola. For an affine
   phase u, the changes t=tan(u/2), t=exp(u) have elementary inverses.
   In these coordinates the equation for R(t)*exp(V(t)) is
                  Y_t + V_t Y = R / Dt .
   V must be nonconstant and rational. Thus exp(V) is transcendental
   over C(t), and a certified obstruction in the equation suffices. */
#include "qfield.h"
extern E cas_circular_pair(E,E,E,E,E*,E*,E*);
extern bool risch_mixed_exponential(E,E,E);
extern bool risch_character_wave(E,E,E);
extern bool field_wave_obstruction(E,E);

typedef struct {
    E x,angle,t,slope,rad,lower;
    bool circle,allow_x,roots,primitives,found,formal;
} Cycle;
static E one(void) { return integer(1); }
static E two(void) { return integer(2); }
static __attribute__((noinline)) bool wave(Cycle *c,E u,bool circle) {
    if(c->angle) return c->circle==circle && u==c->angle;
    if(c->formal) { c->angle=u; c->circle=circle; return true; }
    QFrac r;
    if(!qf_read(u,c->x,&r) || (!r.p.d && !r.q.d)) return false;
    c->angle=u; c->circle=circle;
    if(r.q.d || r.p.d!=1) { c->slope=0; return true; }
    c->slope=divide(r.p.c[1],r.q.c[0]);
    return op(c->slope)==NUM && !isint(c->slope,0);
}
static E convert(Cycle *c,E f) {
    tick();
    int k=op(f);
    if(k==NUM || (c->allow_x && f==c->x)) return f;
    E a=left(f),b=right(f);
    if(c->lower) {
        if(f==c->lower) return c->t;
        if(k<ADD || k>NEG) return 0;
    }
    if(c->primitives && (k==LOG || k==ATAN)) {
        bool absolute=k==LOG && op(a)==ABS;
        E g=convert(c,absolute?left(a):a);
        if(!g || (k==LOG && isint(g,0))) return 0;
        c->found=true;
        return unary(k,absolute?unary(ABS,g):g);
    }
    if(c->roots && (k==SQRT || (k==POW && cas_exact_den(b)==2))) {
        E r=convert(c,a);
        if(!r || (c->rad && c->rad!=r)) return 0;
        c->rad=r;
        return k==SQRT?unary(SQRT,r):power(r,b);
    }
    if(k>=ADD && k<=NEG) {
        if(k==POW && (cas_exact_den(b)!=1)) return 0;
        E l=convert(c,a);
        if(!l) return 0;
        if(k==NEG) return neg(l);
        E r=convert(c,b);
        if(!r || (k==DIV && isint(r,0)) || (k==POW && isint(l,0) && num(r)<0))
            return 0;
        return binary(k,l,r);
    }
    bool circle=k>=SIN && k<=TAN;
    if(!circle && (k<SINH || k>EXP)) return 0;
    if(!wave(c,a,circle)) return 0;
    E t=c->t;
    if(k==EXP) return t;
    E q=power(t,two()),s=circle?mul(two(),t):sub(q,one());
    E v=circle?sub(one(),q):add(one(),q);
    if(k==TAN || k==TANH) return divide(s,v);
    return divide(k==SIN || k==SINH?s:v,circle?add(one(),q):mul(two(),t));
}

/* Both changes of variable have local elementary inverses. Require an
   affine phase and exclude every residual x. The image contains only
   rational operations, logs and atan, so cannot re-enter this chart. */
E risch_cycle_primitive(E f,E x,bool *proved) {
    E t=var('%');
    Cycle c={.x=x,.t=t,.primitives=true};
    E g=convert(&c,f);
    if(!g || !c.found || !c.slope) return 0;
    if(!cas_branch_input(g,t,c.circle?0:integer(0),0)) return 0;
    E dt=c.circle?divide(add(one(),power(t,two())),two()):t;
    E y=cas_risch_mode(divide(g,dt),t,proved,false);
    if(!y) return 0;
    E back=c.circle?unary(TAN,divide(c.angle,two())):unary(EXP,c.angle);
    return divide(subst(y,t,back),c.slope);
}

/* With t=tan(u/2) or exp(u), an affine u makes x a primitive
   extension of the algebraic function field K=C(t,sqrt(R(t))).
   Indeed dx/dt has a simple pole with nonzero residue, also after
   pullback to K. In a polynomial in x, logarithmic derivatives do
   not contribute positive powers. Thus the leading coefficient of
   any elementary integrand must itself integrate elementarily in K:
   if the degree n is positive it has the form Dv + c*Dx. This gives
   an obstruction for arbitrary polynomial amplitudes, not just 1. */
E risch_cycle_root(E f,E x,bool *proved) {
    E t=var('@');
    Cycle c={.x=x,.t=t,.allow_x=true,.roots=true};
    E g=convert(&c,f);
    if(!g || !c.slope || !c.rad) return 0;
    QFrac r;
    QPoly sign,positive={1,{integer(0),one()}};
    const QPoly *conditions[]={&sign,&positive};
    if(!qf_read(c.rad,t,&r) || !qp_mul(&sign,&r.p,&r.q) ||
       qp_common_interval(conditions,c.circle?1:2)!=1) return 0;
    int n=polynomial_order(g,x);
    if(n<0 || n>ROOT_DEG) return 0;
    if(n) {
        E *a=cas_dense_poly(g,x,&n);
        g=a[n];
    }
    E h=c.circle?divide(add(one(),power(t,two())),two()):t;
    E v=divide(g,h);
    E y=algebraic_int(v,t,proved);
    if(!y && !*proved) y=risch_int(v,t,proved);
    if(!y || n) return 0;
    E back=c.circle?unary(TAN,divide(c.angle,two())):unary(EXP,c.angle);
    return divide(subst(y,t,back),c.slope);
}
static bool exponential(E a) {
    return op(a)==EXP || (op(a)==POW && cas_exact_num(left(a))>0 &&
                          !isint(left(a),1) && op(right(a))!=NUM);
}
/* Write z_j=exp(lambda_j V_j), lambda_j=1 or i. V_0 is nonconstant
   rational in x and V_{j+1} is nonconstant rational in z_j. At each
   step no nonzero integral multiple of Dlog(z_j) is a logarithmic
   derivative in the lower field. Indeed, at a normal pole of V_j,
   DV_j has pole order >=2, and at 0 or infinity a pole there survives
   differentiation. A logarithmic derivative has neither property.

   For r(x) H(z_n), n>=1, let a=Dlog(z_n), z=z_{n-1}, A=Dlog(z).
   At an ordinary pole b of H of order m, use s=log(z_n/b), Ds=a.
   The residue is a constant combination of (D/a)^j (r/a), 0<=j<m,
   with a nonzero top coefficient. Now a/A=lambda_n*z*V_n'(z) is
   nonconstant rational over C. Take any zero of order h on P^1.
   At an ordinary zero the pole orders of these terms are h+j(h+1).
   At 0 or infinity they are (j+1)h: cancellation by D at a nonzero
   Laurent order would make an integral multiple of A a logarithmic
   derivative. Thus the residue cannot be a constant.

   A nonconstant Laurent H instead requires
   DY + k*lambda_n*DV_n Y = r for some k!=0. At an ordinary
   prime of z_{n-1}, the pole orders exclude poles of Y. At either
   special place, DV_n has a pole or vanishes, and the induction above
   forbids cancellation of the leading term of DY. Thus Y is independent
   of z_{n-1}, impossible as z V_n'(z) cannot be a nonzero constant.
   A half-angle chart is a Mobius change of z with special places +/-i. */
static bool nested(E f,E x,bool obstruction) {
    QFrac q;
    int depth=0;
    for(;;) {
        tick();
        int saved=mark();
        Cycle c={.x=x,.t=var('@'),.formal=true};
        E h=convert(&c,f);
        if(!h || !c.angle || !qf_read(h,c.t,&q) || (!q.p.d && !q.q.d)) return false;
        f=c.angle;
        rewind_pool(saved);
        depth++;
        if(qf_read(f,x,&q)) return depth>obstruction && (q.p.d || q.q.d);
        /* The same ordinary-pole residue argument applies when the
           last phase is defined over a checked primitive extension.
           A positive-degree polynomial rate has a finite normal zero.
           A Laurent rate without constant term has a zero on P^1. */
        if(obstruction && depth==1) {
            int mem=scratch_mark();
            bool certificate=field_wave_obstruction(f,x);
            cas_rewind(mem,saved);
            if(certificate) return true;
        }
    }
}
bool risch_cycle_ladder(E f,E x) {
    int k=op(f);
    QFrac q;
    while(k==MUL || k==DIV || k==NEG) {
        if(k==NEG) f=left(f);
        else if(qf_read(right(f),x,&q) && !qp_zero(&q.p)) f=left(f);
        else if(k==MUL && qf_read(left(f),x,&q) && !qp_zero(&q.p)) f=right(f);
        else break;
        k=op(f);
    }
    if((k==SIN || k==COS || k==SINH || k==COSH) &&
       risch_character_wave(left(f),one(),x)) return true;
    return nested(f,x,true);
}
/* Prefer a single sine/cosine over a quotient of tangent polynomials.
   Both quotients have canonical monic denominators in Q(t). */
static E recover(Cycle *c,E y,E back) {
    if(op(y)==NUM) return y;
    int saved=mark();
    QFrac r;
    if(!qf_read(y,c->t,&r)) return subst(y,c->t,back);
    E normalized=qf_expr(&r,c->t);
    for(int k=c->circle?SIN:SINH;k<=(c->circle?TAN:TANH);k++) {
        E w=unary(k,c->angle),s=convert(c,w);
        if(!s) continue;
        for(int j=1;j<=2;j++) {
            E u=cas_pow_int(s,j);
            if(qf_read(u,c->t,&r) && normalized==qf_expr(&r,c->t))
                return cas_pow_int(w,j);
        }
    }
    rewind_pool(saved);
    return subst(y,c->t,back);
}
static E solve_cycle(E e,E r,bool invert,E x,bool *proved,E *angle,int weight) {
    Cycle c={.x=x,.t=var('@')};
    E phase=op(e)==EXP?left(e):right(e);
    E u=convert(&c,phase),v=u && c.angle?convert(&c,r):0;
    QFrac a,b;
    bool rational=!v && qf_read(r,x,&b);
    if(rational && u && c.angle) v=one();
    if(!v) {
        c.circle=true;
        u=cas_circular_pair(phase,rational?one():r,x,c.t,&c.angle,&c.slope,&v);
        if(!u) return 0;
    }
    *angle=c.angle;
    if(weight && (rational || !c.slope)) return 0;
    if(!v || !qf_read(u,c.t,&a) || (!rational && !qf_read(v,c.t,&b))) return 0;
    if(qp_zero(&b.p)) return integer(0);
    if(!a.p.d && !a.q.d) {
        if(weight || b.p.d || b.q.d) return 0;
        E value=qf_expr(&a,c.t);
        E factor=op(e)==EXP?unary(EXP,value):power(left(e),value);
        E coeff=qf_expr(&b,c.t);
        return mul(x,invert?divide(coeff,factor):mul(coeff,factor));
    }
    /* In C(x,z), z=exp(lambda*u), lambda=1 or i, u in Q(x)
       nonconstant, consider DY + Y*DV = R(x), V nonconstant in C(z).
       At a normal divisor a pole of DY has order m+1, whereas Y*DV
       has order <=m or >=m+2. Only 0 and infinity are special: a
       nonzero algebraic solution of Dz/z=lambda*Du is impossible.
       There a pole of V dominates; if V is regular its derivative
       vanishes there and a pole of Y would require Dlog(a)=k*lambda*Du
       for nonzero k and rational a. Thus Y is independent of z.
       But DV cannot be independent of z since z*V'(z) cannot be a
       nonzero constant. The same pole argument excludes logarithmic
       derivatives n*DV, as required for the exponential extension. */
    if(!weight && (rational || (!b.p.d && !b.q.d))) { *proved=true; return 0; }
    /* RHS B(z), non-affine rational u. No mixed divisor is special,
       so Y has no finite x poles. At a pole of u of order d, Y must
       even vanish to order d+1: the leading term of D_z+V_z has
       trivial rational kernel. At infinity for deg(u)=n>=1, Y of
       degree m gives degree m+n-1. For n<=0, u'=O(x^-2) so Y has
       degree at most one instead. Both bounds exclude non-polynomial
       u, and for polynomial u only n=1 can work. */
    if(!c.slope) { *proved=true; return 0; }
    if(op(e)!=EXP || !qf_deriv(&a,&a)) return 0;
    E back=c.circle?unary(TAN,divide(c.angle,two())):unary(EXP,c.angle);
    E dt=c.circle?mul(divide(c.slope,two()),add(one(),power(c.t,two()))):mul(c.slope,c.t);
    E rate=qf_expr(&a,c.t),body=qf_expr(&b,c.t),y=0;
    if(invert) rate=neg(rate);
    if(weight) rate=add(rate,divide(integer(weight),dt));
    int status=rational_rde(rate,divide(body,dt),c.t,&y);
    *proved=status==2;
    if(status!=1) return 0;
    y=recover(&c,y,back);
    return invert?divide(y,e):mul(y,e);
}

static E wave_arg(E f) {
    int k=op(f);
    if((k>=SIN && k<=TAN) || (k>=SINH && k<=EXP)) return left(f);
    if(k<ADD || k>NEG) return 0;
    E a=wave_arg(left(f));
    return a || !right(f)?a:wave_arg(right(f));
}
typedef struct { E e,angle; bool inverse; } Mode;
static E strip(E f,bool inverse,Mode *m) {
    if(m->e) return f;
    int k=op(f);
    if(k==NEG) return neg(strip(left(f),inverse,m));
    if(k==MUL || k==DIV) {
        E a=strip(left(f),inverse,m);
        E b=strip(right(f),inverse!=(k==DIV),m);
        return binary(k,a,b);
    }
    if(!exponential(f)) return f;
    E u=wave_arg(k==EXP?left(f):right(f));
    if(!u) return f;
    *m=(Mode){f,u,inverse};
    return one();
}
E risch_cycle_polynomial(E f,E x,bool *proved);
E risch_cycle(E f,E x,bool *proved) {
    Mode m={0};
    E r=strip(f,false,&m);
    if(!m.e) return 0;
    E y=solve_cycle(m.e,r,m.inverse,x,proved,&m.angle,0);
    if(y || *proved) return y;
    E phase=op(m.e)==EXP?left(m.e):right(m.e);
    if(risch_mixed_exponential(phase,r,x)) { *proved=true; return 0; }
    if(m.angle==x) return 0;
    /* u is rational, exp(rational) or log(rational), hence x is
       algebraic over an elementary extension of C(u). A negative
       result in u transfers only if all residual x factors cancel. */
    E u=m.angle,a=op(u)==EXP || op(u)==LOG?left(u):u;
    QFrac q;
    if(!qf_read(a,x,&q) || (!q.p.d && !q.q.d)) return 0;
    /* For u=ln(x), a residual monomial x^k contributes k to
       the logarithmic derivative with respect to u. */
    int weight=0;
    E t=var('~'),scale,g=cas_pull_factor(r,x,u,t,&scale,
                                        op(u)==LOG && a==x?&weight:NULL);
    if(!g || isint(scale,0)) return 0;
    E e=subst(m.e,u,t);
    if(depends(e,x)) return 0;
    y=solve_cycle(e,mul(scale,g),m.inverse,t,proved,&m.angle,weight);
    if(!y && !*proved && op(e)==EXP && op(u)==LOG) {
        E phase=m.inverse?neg(left(e)):left(e);
        if(weight) phase=add(cas_scale(weight,t),phase);
        E v=mul(mul(scale,g),unary(EXP,phase));
        y=risch_cycle_polynomial(v,t,proved);
        return y?subst(y,t,u):0;
    }
    return y?mul(cas_pow_int(x,weight),subst(y,t,u)):0;
}

/* Compute H(y)=dt*(y_t+V_t*y). All coefficients in Q(t) are checked
   after each operation; loss of exactness must never yield a proof. */
static E action(E y,E dt,E dv,E t) {
    QFrac a;
    if(!qf_read(y,t,&a) || !qf_deriv(&a,&a)) return 0;
    return mul(dt,add(qf_expr(&a,t),mul(dv,y)));
}

/* Y_x + U'(x) H(Y) + W'(x) Y = P(x,t),  t=tan(U/2) or exp(U).
   No mixed irreducible polynomial in x and exp(lambda U) is special:
   an algebraic function cannot have this polynomial log derivative.
   The normal pole comparison thus forces Y to be a polynomial in x.
   For m=max(deg U',deg W'), the leading operator a_m H + b_m is
   injective. If a_m is nonzero, its kernel would require V_t to be
   a sum of logarithmic derivatives, impossible for a nonconstant
   rational V. Determine one coefficient at a time in descending
   order; a nonzero residual below degree m is a certificate too. */
E risch_cycle_polynomial(E f,E x,bool *proved) {
    Mode mode={0};
    E p=strip(f,false,&mode);
    if(!mode.e || op(mode.e)!=EXP) return 0;
    E phase=left(mode.e),h=integer(0),t=var('@');
    QFrac *r=scratch(sizeof *r);
    int k=op(phase);
    if(k==ADD || k==SUB) {
        E l=left(phase),b=right(phase);
        if(qf_read(l,x,r)) { h=l; phase=k==SUB?neg(b):b; }
        else if(qf_read(b,x,r)) { h=k==SUB?neg(b):b; phase=l; }
    }
    Cycle c={.x=x,.t=t};
    E v=convert(&c,phase);
    if(!v || !c.angle || !qf_read(v,t,r) || (!r->p.d && !r->q.d) ||
       !qf_deriv(r,r)) return 0;
    E dv=qf_expr(r,t);
    if(mode.inverse) { dv=neg(dv); h=neg(h); }
    E dt=c.circle?divide(add(one(),power(t,two())),two()):t;
    E back=c.circle?unary(TAN,divide(c.angle,two())):unary(EXP,c.angle);
    QPoly *u=scratch(2*sizeof *u),*w=u+1;
    if(!qf_read(c.angle,x,r) || r->q.d || !qp_deriv(u,&r->p) ||
       !qf_read(h,x,r) || r->q.d || !qp_deriv(w,&r->p)) return 0;
    c.allow_x=true;
    E g=convert(&c,p);
    if(!g) return 0;
    int n=polynomial_order(g,x);
    if(n<0 || n>ROOT_DEG) return 0;
    E *rhs=cas_dense_poly(g,x,&n);
    int m=u->d>w->d?u->d:w->d;
    E a=qp_at(u,m),b=qp_at(w,m),out=integer(0);
    for(int i=n;i>=0;i--) {
        if(!qf_read(rhs[i],t,r)) return 0;
        if(qp_zero(&r->p)) continue;
        if(i<m) { *proved=true; return 0; }
        E top=qf_expr(r,t),y=0,hy=0;
        if(isint(a,0)) {
            y=divide(top,b);
            hy=action(y,dt,dv,t);
        } else {
            E scale=mul(a,dt);
            int status=rational_rde(add(dv,divide(b,scale)),divide(top,scale),t,&y);
            if(status!=1) { *proved=status==2; return 0; }
            hy=divide(cas_sub_mul(top,b,y),a);
        }
        if(!hy || !qf_read(hy,t,r)) return 0;
        hy=qf_expr(r,t);
        int j=i-m;
        for(int s=0;s<m;s++) {
            E term=add(mul(qp_at(u,s),hy),mul(qp_at(w,s),y));
            rhs[j+s]=sub(rhs[j+s],term);
        }
        if(j) rhs[j-1]=sub(rhs[j-1],cas_scale(j,y));
        out=add(out,mul(cas_pow_int(x,j),recover(&c,y,back)));
    }
    return mode.inverse?divide(out,mode.e):mul(out,mode.e);
}

/* With z=exp(lambda U), K=C(x,z), and L=log(R), a nonconstant
   rational R(x) gives a primitive extension. Indeed if DY=R'/R in
   K, normal z-poles of Y are excluded and each nonconstant Laurent
   mode would solve Dlog(a)=k*lambda*DU in C(x), impossible. R'/R
   itself has simple poles in x, so cannot be a rational derivative.
   For R a single sine/cosine/tangent or hyperbolic counterpart,
   R'/R already has an ordinary simple z-pole.

   For E=exp(V L), DV nonzero in K, the log derivative of E has
   positive degree in L. No power of E is a log derivative's argument
   in K(L), and a solution of DY + (DV L + V DL)Y = P(L) has no finite
   L-poles. Descend by degree using exact identities in K only. */
typedef struct { E mode,base,v; bool inverse; } LogPower;
static E remove_power(E f,E x,LogPower *m,bool inverse) {
    if(m->mode) return f;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==NEG) return neg(remove_power(a,x,m,inverse));
    if(k==MUL || k==DIV) {
        E l=remove_power(a,x,m,inverse);
        E r=remove_power(b,x,m,inverse!=(k==DIV));
        return binary(k,l,r);
    }
    if(k==EXP && op(a)==MUL) {
        b=right(a); a=left(a);
        if(op(b)==LOG) { E tmp=a; a=b; b=tmp; }
        if(op(a)!=LOG) return f;
        a=left(a);
    } else if(k!=POW) return f;
    if(!depends(a,x) || !depends(b,x)) return f;
    *m=(LogPower){f,a,b,inverse};
    return one();
}
static int coefficient_status(Cycle *c,E f) {
    E a=convert(c,f);
    return a?qf_bivariate(a,c->x,c->t):0;
}
static bool log_basis(Cycle *c,E base) {
    int k=op(base);
    if((k>=SIN && k<=TAN) || (k>=SINH && k<=TANH))
        return convert(c,base) && c->slope;
    QFrac q;
    if(k==ADD && (op(left(base))==LOG || op(left(base))==EXP ||
                  op(right(base))==LOG || op(right(base))==EXP)) {
        E a=left(base),b=right(base);
        if(op(a)!=LOG && op(a)!=EXP) { E tmp=a; a=b; b=tmp; }
        /* A translated generator has a nonzero ordinary zero. Require
           both summands positive on a right-hand tail. */
        if((op(a)!=LOG && op(a)!=EXP) || !qf_read(b,c->x,&q) ||
           num(q.p.c[q.p.d])<=0 || !qf_read(left(a),c->x,&q) ||
           (!q.p.d && !q.q.d)) return false;
        if(op(a)==LOG && (q.p.d<=q.q.d || num(q.p.c[q.p.d])<=0)) return false;
        c->lower=a;
        return true;
    }
    /* For T=log(Q(x)) or atan(Q(x)), DT has a simple pole. Hence
       T is primitive, T=0 is normal and DT/T has a simple T-pole.
       This proves log(T) primitive over C(x,T). Require T>0 on an
       open interval before admitting variable powers of this base. */
    if(k==LOG || k==ATAN) {
        if(k==LOG && op(left(base))==LOG) {
            E u=base;
            while(op(u)==LOG) u=left(u);
            if(!qf_read(u,c->x,&q) || q.p.d<=q.q.d || num(q.p.c[q.p.d])<=0)
                return false;
            c->lower=base;
            return true;
        }
        if(!qf_read(left(base),c->x,&q) || (!q.p.d && !q.q.d)) return false;
        if(k==LOG && !qp_addmul(&q.p,&q.q,0,integer(-1))) return false;
        QPoly sign;
        const QPoly *positive[]={&sign};
        if(!qp_mul(&sign,&q.p,&q.q) || qp_common_interval(positive,1)!=1 ||
           !qf_read(diff(base,c->x),c->x,&q) || !q.q.d ||
           !squarefree_mod(q.q.c,q.q.d)) return false;
        c->lower=base;
        return true;
    }
    if(!qf_read(base,c->x,&q) || (!q.p.d && !q.q.d)) return false;
    /* Positive at one of the two infinities, or at the origin. */
    return (q.p.d+q.q.d)%2 || num(q.p.c[q.p.d])>0 ||
           (num(q.p.c[0]) && num(q.q.c[0]) &&
            ((num(q.p.c[0])>0)==(num(q.q.c[0])>0)));
}
E risch_log_power(E f,E x,bool *proved) {
    LogPower m={0};
    E r=remove_power(f,x,&m,false);
    if(!m.mode) return 0;
    if(!m.inverse && op(m.mode)==POW && op(f)==MUL && diff(m.mode,x)==f)
        return m.mode;
    /* R^log(T) = T^log(R) on a positive branch. Choose the
       higher logarithm as the outer primitive. */
    if(op(m.v)==LOG && left(m.v)==unary(LOG,m.base)) {
        m.base=left(m.v);
        m.v=m.base;
    }
    Cycle c={.x=x,.t=var('@'),.allow_x=true};
    E l=unary(LOG,m.base),w=var('$');
    if(op(l)!=LOG || !log_basis(&c,m.base)) return 0;
    E v=m.inverse?neg(m.v):m.v;
    QFrac q;
    if(!c.angle && qf_read(r,x,&q) && !qp_zero(&q.p)) {
        /* A nonconstant V from a pure exponential tower is independent
           of these logs (descend Laurent constant terms at each step).
           The ladder derivative is nonzero. No positive L-degree is
           possible on the right, so no rational solution exists. */
        if((!c.lower || op(c.lower)!=EXP) && nested(m.v,x,false)) {
            *proved=true;
            return 0;
        }
        if(c.lower && op(left(c.lower))==LOG &&
           ((qf_read(m.v,x,&q) && (q.p.d || q.q.d)) ||
            m.v==c.lower || m.v==left(c.lower))) {
            *proved=true;
            return 0;
        }
        /* z=R^P with P rational nonconstant is exponential over
           C(x,log R). For R^z the RDE has a nonzero linear z-rate
           and constant RHS. At ordinary primes and at 0 it admits
           no poles, and at infinity no polynomial solution. */
        if(!c.lower && op(m.v)==POW && left(m.v)==m.base &&
           qf_read(right(m.v),x,&q) && (q.p.d || q.q.d)) {
            *proved=true;
            return 0;
        }
    }
    if(coefficient_status(&c,v)!=2) return 0;
    E dv=diff(v,x),dl=divide(diff(m.base,x),m.base);
    if(coefficient_status(&c,dv)!=2 || coefficient_status(&c,dl)!=2) return 0;
    E rhs=subst(r,l,w);
    int n=polynomial_order(rhs,w);
    if(n<0 || n>ROOT_DEG) return 0;
    E *b=cas_dense_poly(rhs,w,&n);
    for(int i=0;i<=n;i++) if(!coefficient_status(&c,b[i])) return 0;
    if(!c.angle && !c.lower) return 0;
    E out=integer(0);
    for(int i=n;i>=0;i--) {
        int status=coefficient_status(&c,b[i]);
        if(!status) return 0;
        if(status==1) continue;
        if(!i) { *proved=true; return 0; }
        E y=divide(b[i],dv);
        if(coefficient_status(&c,y)!=2) return 0;
        b[i-1]=sub(b[i-1],add(diff(y,x),mul(y,mul(v,dl))));
        if(i>1) b[i-2]=sub(b[i-2],mul(integer(i-1),mul(dl,y)));
        out=cas_add_mul(out,y,cas_pow_int(l,i-1));
    }
    return m.inverse?divide(out,m.mode):mul(out,m.mode);
}
