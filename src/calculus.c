#include "integrate.h"
#ifdef CAS_GIII
#include "qfield.h"
#define risch_int cas_risch
#endif

static E one(void) { return integer(1); }
static E two(void) { return integer(2); }
static E sq(E a) { return power(a,two()); }
static E root(E a) { return unary(SQRT,a); }
static E logabs(E a) { return cas_log_abs(a); }

#ifdef CAS_GIII
static E entry_diff(E f,E x) {
    tick();
    if(op(f)==SUBSCRIPT) {
        if(depends(right(f),x)) return fail("Variable index");
        return cas_pick(entry_diff(left(f),x),right(f),false);
    }
    if(op(f)!=LIST) return diff(f,x);
    int n=length(f),m=scratch_mark();
    E *row=scratch(n*sizeof *row);
    for(int i=0;i<n;i++,f=right(f)) row[i]=entry_diff(left(f),x);
    E y=list(row,n);
    scratch_release(m);
    return y;
}
#endif
E diff(E f,E x) {
    tick();
#ifdef CAS_GIII
    if(op(f)==NO_SOLUTION || op(f)==NO_REAL || op(f)==DIVERGES || op(f)==NO_DIAG) return f;
#endif
    if(x==f) return one();
    if(!depends(f,x)) return integer(0);
    E a=left(f),b=right(f),m;
    int k=op(f);
#ifdef CAS_GIII
    if(k==PIECE) {
        E y=cas_read_moment(a,b,x);
        if(y) return y;
    }
    /* If g=u*h, D(g |u|)=(Dg+h Du)|u| also holds at u=0.
       Avoid the spurious division by |u| from differentiating it alone. */
    if(k==MUL && (op(a)==ABS || op(b)==ABS)) {
        E v=op(a)==ABS?a:b,u=left(v),g=v==a?b:a;
        if(depends(u,x) && !contains_kind(u,IMAG)) {
            extern E risch_cancel_factor_product(E,E);
            E h=g==u?one():risch_cancel_factor_product(g,u);
            if(h) return mul(add(diff(g,x),mul(h,diff(u,x))),v);
        }
    }
    if(k==SUBSCRIPT) return entry_diff(f,x);
    if(k==POLE_TRACE) return pole_trace_diff(f,x);
    if(k==SUB && op(a)==POLE_TRACE) {
        E y=pole_trace_diff(f,x);
        if(y) return y;
    }
    if(k==PSI720) {
        if(depends(a,x)) return fail("Variable psi order");
        return mul(diff(b,x),binary(k,add(a,one()),b));
    }
    if(k==GAMMA_FN) return mul(diff(a,x),mul(f,binary(PSI720,integer(0),a)));
    if(k==LOG && (op(a)==GAMMA_FN || (op(a)==ABS && op(left(a))==GAMMA_FN))) {
        E z=left(op(a)==ABS?left(a):a);
        return mul(diff(z,x),binary(PSI720,integer(0),z));
    }
    if(k==GAMMA_STAR){
        if(depends(a,x)) return fail("Variable gamma order");
        return neg(mul(diff(b,x),mul(a,node(k,add(a,integer(1)),b))));
    }
    if(k==GAMMA_UPPER){
        if(depends(a,x)) return fail("Variable gamma order");
        E g=mul(power(b,sub(a,integer(1))),unary(EXP,neg(b)));
        return neg(mul(diff(b,x),g));
    }
    if(k==RAY_VALUE) return diff(a,x);
    if(k==SUM_MOMENT) return cas_moment_diff(b,x);
    if(k==MUL && op(b)==FINITE_SUM) {
        E y=cas_log_moment_diff(a,b,x);
        if(y) return y;
    }
    if(k==FINITE_PRODUCT) return cas_product_diff(f,x);
    if(k==FINITE_SUM) {
        E bound=right(b);
        if(depends(bound,x)) return fail("Variable sum bounds");
        if(op(a)==MUL || op(a)==NEG) {
            int saved=mark();
            E y=cas_odd_diff(f,x);
            if(y) return retain_expr(saved,y);
            rewind_pool(saved);
            y=cas_sec_derivative(f,x);
            if(y) return y;
            rewind_pool(saved);
            y=cas_wave_derivative(f,x);
            if(y) return retain_expr(saved,y);
            rewind_pool(saved);
            y=cas_mode_derivative(a,left(b),bound,x);
            if(y) return cas_finite_sum(y,left(b),left(bound),right(bound));
            rewind_pool(saved);
        }
        return cas_finite_sum(diff(a,x),left(b),left(bound),right(bound));
    }
#endif
    if(k==ROOTSUM) return root_log_diff(f,x);
    if(k==PIECE) return piece(a,diff(left(b),x),diff(right(b),x));
    E u=diff(a,x);
#ifdef CAS_GIII
    if(k==DIRAC || k==STEP)
        return mul(u,cas_signal(DIRAC,a,k==STEP?integer(0):add(b,one())));
    if(k>=ERF_FN && k<=GAMMA_FN) return special_derivative(k,a,u);
#endif
    switch(k) {
    case ADD:case SUB:return binary(k,u,diff(b,x));
    case NEG:return neg(u);
    case MUL:return add(mul(u,b),mul(a,diff(b,x)));
    case DIV:
        if(!depends(b,x)) return divide(u,b);
        return divide(sub(mul(u,b),mul(a,diff(b,x))),sq(b));
    case POW:
        if(!depends(b,x)) return mul(mul(b,power(a,sub(b,one()))),u);
        return mul(f,add(mul(diff(b,x),unary(LOG,a)),divide(mul(b,u),a)));
    case SIN:m=unary(COS,a); break;
    case COS:m=neg(unary(SIN,a)); break;
    case TAN:m=divide(one(),sq(unary(COS,a))); break;
    case ASIN:case ACOS:
        m=divide(integer(k==ACOS?-1:1),root(sub(one(),sq(a)))); break;
    case ATAN:m=divide(one(),add(one(),sq(a))); break;
    case SINH:m=unary(COSH,a); break;
    case COSH:m=unary(SINH,a); break;
    case TANH:m=divide(one(),sq(unary(COSH,a))); break;
    case EXP:m=f; break;
    case LOG:
        if(op(a)==ABS) return divide(diff(left(a),x),left(a));
        return divide(u,a);
    case SQRT:return divide(u,mul(two(),f));
    case ABS:m=divide(a,f); break;
    default:return fail("No derivative rule");
    }
    return mul(m,u);
}

static E slope(E u,E x) {
    if(!depends(u,x)) return 0;
    E d=diff(u,x);
    return isint(d,0)||depends(d,x)?0:d;
}
static E first_piece(E f,E x) {
    tick();
    if(op(f)<ADD) return 0;
    if(op(f)==PIECE && depends(left(f),x)) return f;
    E p=first_piece(left(f),x);
    return p?p:first_piece(right(f),x);
}
/* Lift a variable-dependent branch out of a larger expression. Normalise
   affine comparisons and symmetric intervals before integrating or taking
   limits. A single changed point has no effect on either operation. */
E split_piece(E f,E x) {
    E p=first_piece(f,x);
    if(!p) return 0;
    E c=left(p),u=left(c),v=right(c),arms=right(p);
#ifdef CAS_GIII
    /* A branch can still be excluded by the surrounding interval. */
    E a=cas_guarded_subst(f,p,left(arms)), b=cas_guarded_subst(f,p,right(arms));
#else
    E a=subst(f,p,left(arms)), b=subst(f,p,right(arms));
#endif
    int k=op(c);
    if(k<EQ || k>NE) return fail("Need comparison");
    if(!depends(u,x)) {
        E tmp=u; u=v; v=tmp;
        if(k>=LT && k<=GE) k=k<=LE?k+2:k-2;
    }
    bool less=k==LT || k==LE;
    if(depends(v,x)) { u=sub(u,v); v=integer(0); }
    if((op(u)==ABS || (op(u)==POW && isint(right(u),2))) && left(u)==x) {
        if(k==EQ || k==NE) return k==EQ?b:a;
        double r=numeric(v,0,0);
        if(isnan(r)) return fail("Need numeric cut");
        if(!less) { E tmp=a; a=b; b=tmp; }
        if(r<=0) return b;
        if(op(u)==POW) v=root(v);
        return piece(node(LT,x,neg(v)),b,piece(node(LT,x,v),a,b));
    }
    if(u!=x) {
        E m=slope(u,x);
        double d=m?numeric(m,0,0):NAN;
        if(!isfinite(d)||!d) return fail("Need linear cut");
        if(d<0) less=!less;
        v=divide(sub(v,subst(u,x,integer(0))),m);
    }
    if(k==EQ || k==NE) return k==EQ?b:a;
    return piece(node(LT,x,v),less?a:b,less?b:a);
}
static E simple(int k,E a) {
    switch(k) {
    case EXP:return unary(EXP,a);
    case SIN:return neg(unary(COS,a));
    case COS:return unary(SIN,a);
    case TAN:return neg(logabs(unary(COS,a)));
    case SINH:return unary(COSH,a);
    case COSH:return unary(SINH,a);
    case TANH:return unary(LOG,unary(COSH,a));
    case SQRT:return mul(rat(2,3),power(a,rat(3,2)));
    case LOG:return sub(mul(a,unary(LOG,a)),a);
    case ABS:return divide(mul(a,unary(ABS,a)),two());
    case ASIN:case ACOS:
        return binary(k==ASIN?ADD:SUB,mul(a,unary(k,a)),root(sub(one(),sq(a))));
    case ATAN:return sub(mul(a,unary(ATAN,a)),divide(unary(LOG,add(one(),sq(a))),two()));
    default:return 0;
    }
}
static E powprim(E a,E b) {
    if(isint(b,-1)) return logabs(a);
    E n=add(b,one());
    E y=divide(power(a,n),n);
#ifdef CAS_GIII
    if(contains_kind(b,VAR)) {
        E t=op(b)==NEG?node(EQ,left(b),one()):node(EQ,b,integer(-1));
        return piece(t,logabs(a),y);
    }
#endif
    return y;
}
#ifdef CAS_GIII
/* If the only x dependence is through u=d*x+c, the integrand
   specializes to f(0) when d=0. Evaluate that arm lazily: an offset
   in a denominator can vanish on an inactive parameter branch. */
static E affine_result(E f,E x,E d,E y) {
    if(contains_kind(d,VAR)) {
        E v=cas_guarded_subst(f,x,integer(0));
        if(!(op(v)==DIV && isint(right(v),0))) {
            E z=op(v)==DIV && isint(left(v),1)?divide(x,right(v)):mul(v,x);
            return piece(node(EQ,d,integer(0)),z,y);
        }
    }
    return y;
}
#else
#define affine_result(f,x,d,y) (y)
#endif
/* Return a primitive or 0. Only recurse on smaller terms, except for
   integration by parts where a separate fuel counter limits growth. */
static E primitive(E f,E x,int fuel) {
    tick();
    if(!depends(f,x)) return mul(f,x);
    if(f==x) return divide(sq(x),two());
    E a=left(f),b=right(f),u,v;
    int k=op(f);
#ifdef CAS_GIII
    if(k==PSI720 && cas_exact_den(a)==1 && num(a)>=0){
        E d=slope(b,x);
        if(d && cas_strict_sign(d)) {
            E y=num(a)?binary(k,sub(a,one()),b):logabs(unary(GAMMA_FN,b));
            return divide(y,d);
        }
    }
#endif
    if(k==SQRT && a==sub(one(),sq(x)))
        return divide(add(mul(x,f),unary(ASIN,x)),two());
    if(k==NEG) { u=primitive(a,x,fuel); return u?neg(u):0; }
    if(k==ADD||k==SUB) {
        u=primitive(a,x,fuel); v=primitive(b,x,fuel);
        return u&&v?binary(k,u,v):0;
    }
    if(k==PIECE) {
        u=primitive(left(b),x,fuel); v=primitive(right(b),x,fuel);
        if(!u||!v) return 0;
        if(depends(a,x)) {
            if(op(a)!=LT || left(a)!=x || depends(right(a),x)) return 0;
#ifdef CAS_GIII
            return cas_piece_join(f,u,v,false);
#else
            E c=right(a);
            v=add(v,sub(subst(u,x,c),subst(v,x,c)));
#endif
        }
        return piece(a,u,v);
    }
    if(k==MUL || k==DIV) {
        if(!depends(b,x)) {
            u=primitive(a,x,fuel);
            return u?binary(k,u,b):0;
        }
        if(k==MUL && !depends(a,x)) {
            u=primitive(b,x,fuel);
            return u?mul(a,u):0;
        }
    }
    if((k==DIV || k==POW || k==MUL) && (u=trig_int(f,x))) return u;
    if(k==DIV) {
        E d=diff(b,x);
        if(!isint(d,0) && !depends(d,x) && !depends(a,x))
            return affine_result(f,x,d,mul(divide(a,d),logabs(b)));
        if(a==d) return logabs(b);
        if(op(d)==MUL && right(d)==a && !depends(left(d),x))
            return divide(logabs(b),left(d));
        if(!depends(a,x)) {
            if(b==add(one(),sq(x)) || b==add(sq(x),one())) return mul(a,unary(ATAN,x));
            if(op(b)==ADD && (left(b)==sq(x) || right(b)==sq(x))) {
                E c=left(b)==sq(x)?right(b):left(b);
                if(!depends(c,x) && numeric(c,0,0)>0) {
                    E r=root(c);
                    return mul(divide(a,r),unary(ATAN,divide(x,r)));
                }
            }
#ifdef CAS_GIII
            if((op(b)==ADD || op(b)==SUB) && (left(b)==sq(x) ||
               (op(b)==ADD && right(b)==sq(x)))) {
                E t=left(b)==sq(x)?right(b):left(b);
                if(op(t)==POW && isint(right(t),2) && contains_kind(left(t),VAR) &&
                   !depends(t,x)) {
                    E c=left(t);
                    E y=op(b)==ADD?divide(unary(ATAN,divide(x,c)),c)
                        :divide(logabs(divide(sub(x,c),add(x,c))),mul(two(),c));
                    return mul(a,piece(node(EQ,c,integer(0)),neg(divide(one(),x)),y));
                }
            }
#endif
            if(b==root(sub(one(),sq(x)))) return mul(a,unary(ASIN,x));
            if(op(b)==POW && !depends(right(b),x) && (d=slope(left(b),x)))
                return affine_result(f,x,d,mul(a,divide(powprim(left(b),neg(right(b))),d)));
            if(op(b)==SQRT && (d=slope(left(b),x))) return affine_result(f,x,d,divide(mul(mul(two(),a),b),d));
        }
        return rational_int(f,x);
    }
    if(k==MUL) {
        if((u=rational_int(f,x))) return u;
        for(int i=0;i<2;i++) {
            E g=i?a:b, h=i?b:a;
            if(op(g)==NEG || (op(g)==DIV && !depends(right(g),x))) {
                u=primitive(mul(left(g),h),x,fuel);
                return !u?0:op(g)==NEG?neg(u):divide(u,right(g));
            }
            E z=op(g)==POW ? powprim(left(g),right(g)) : simple(op(g),left(g));
            if(z && !depends(right(g),x)) {
                E d=diff(left(g),x);
                if(d==h) return z;
                if(op(d)==MUL && right(d)==h && !depends(left(d),x)) return divide(z,left(d));
            }
            if(fuel && (op(g)==EXP||op(g)==SIN||op(g)==COS) &&
               (h==x || (op(h)==POW && left(h)==x && op(right(h))==NUM &&
                den(right(h))==1 && num(right(h))>0 && num(right(h))<=8)) &&
               slope(left(g),x)) {
                u=primitive(g,x,0);
                if(u) {
                    v=primitive(mul(diff(h,x),u),x,fuel-1);
                    if(v) return sub(mul(h,u),v);
                }
            }
        }
        if(op(b)==ADD || op(b)==SUB)
            return primitive(binary(op(b),mul(a,left(b)),mul(a,right(b))),x,fuel);
        if(op(a)==ADD || op(a)==SUB)
            return primitive(binary(op(a),mul(left(a),b),mul(right(a),b)),x,fuel);
        return 0;
    }
    if(k==POW) {
        if(!depends(b,x) && (u=slope(a,x))) return affine_result(f,x,u,divide(powprim(a,b),u));
        if(!depends(a,x) && (u=slope(b,x))) {
            E y=divide(f,mul(u,unary(LOG,a)));
#ifdef CAS_GIII
            if(contains_kind(a,VAR)) y=piece(node(EQ,a,one()),x,y);
#endif
            return affine_result(f,x,u,y);
        }
        if(isint(b,2) && (op(a)==SIN || op(a)==COS) && (u=slope(left(a),x))) {
            E w=divide(unary(SIN,mul(two(),left(a))),cas_scale(4,u));
            return binary(op(a)==SIN?SUB:ADD,divide(x,two()),w);
        }
        if(isint(b,4) && (op(a)==SIN || op(a)==COS) && (u=slope(left(a),x))) {
            E w=divide(unary(SIN,mul(two(),left(a))),cas_scale(4,u));
            E z=divide(unary(SIN,cas_scale(4,left(a))),cas_scale(32,u));
            return add(binary(op(a)==SIN?SUB:ADD,mul(rat(3,8),x),w),z);
        }
        return rational_int(f,x);
    }
    u=simple(k,a);
    if(u && (v=slope(a,x))) {
        E y=divide(u,v);
        /* Oscillatory and exponential phases are handled after
           parts and branch joining by cas_guard_primitive. */
        if(k==SQRT || k==ABS || (k>=ASIN && k<=ATAN))
            y=affine_result(f,x,v,y);
        return y;
    }
    return 0;
}

bool contains_kind(E f,int kind) {
    tick();
#ifdef CAS_GIII
    if(kind!=LIST) while(op(f)==LIST) {
        if(contains_kind(left(f),kind)) return true;
        f=right(f);
    }
#endif
    return op(f)==kind || (op(f)>=ADD &&
           (contains_kind(left(f),kind) || contains_kind(right(f),kind)));
}
static bool extension(E f) {
    if(op(f)<ADD) return false;
    tick();
    return op(f)==EXP || op(f)==LOG || extension(left(f)) || extension(right(f));
}
static E antiderivative(E f,E x,bool *proved,E lo,E hi) {
    *proved=false;
#ifdef CAS_GIII
    int sl,sh;
    if(lo && hi && ((op(lo)!=NUM && !cas_cut_square(lo,&sl)) ||
                     (op(hi)!=NUM && !cas_cut_square(hi,&sh)))) lo=hi=0;
    if(!lo && !hi && (op(f)==MUL || op(f)==DIV)) {
        E h=cas_log_moment_primitive(f,x);
        if(h) return h;
    }
    E joined=risch_join_product(f,x,lo,hi,lo && hi);
    if(joined) return joined;
#endif
    if(op(f)==LOG && slope(left(f),x)) return primitive(f,x,8);
    if(op(f)==MUL && extension(f) && (contains_kind(f,SIN) || contains_kind(f,COS))) {
        E t=trig_int(f,x);
        if(t) return t;
    }
    if(extension(f) && op(f)!=PIECE) {
        E r=risch_int(f,x,proved);
        if(r || *proved) return r;
        if(op(f)==ADD || op(f)==SUB) {
            bool unused;
            E a=antiderivative(left(f),x,&unused,lo,hi);
            E b=antiderivative(right(f),x,&unused,lo,hi);
            return a&&b?binary(op(f),a,b):0;
        }
    }
    E result=primitive(f,x,8);
    if(!result && !extension(f)) return risch_int(f,x,proved);
    return result;
}
static void check_zero(E f,E x,double l,double h) {
    if(!depends(f,x)) return;
    if(op(f)==EXP || op(f)==COSH) return;
    if(op(f)==MUL) {
        check_zero(left(f),x,l,h); check_zero(right(f),x,l,h); return;
    }
    if(op(f)==POW && numeric(right(f),0,0)>0) {
        check_zero(left(f),x,l,h); return;
    }
    if(op(f)==ABS) { check_zero(left(f),x,l,h); return; }
    if((op(f)==SIN || op(f)==COS) && slope(left(f),x)) {
        double p=numeric(cas_pi(),0,0);
        double a=numeric(left(f),x,l)/p,b=numeric(left(f),x,h)/p;
        double shift=op(f)==COS?0.5:0;
        if(ceil(fmin(a,b)-shift)<=floor(fmax(a,b)-shift)) fail("Pole in interval");
        return;
    }
    if(polynomial_zero_in(f,x,l,h)) fail("Pole in interval");
    E d=diff(f,x);
    double a=numeric(f,x,l),b=numeric(f,x,h);
    if((a==0 && isfinite(l)) || (b==0 && isfinite(h)) ||
       ((a<0 && b>0)||(a>0 && b<0))) fail("Pole in interval");
    if(depends(d,x)) {
        E m=slope(d,x);
        if(!m) return;
        double c=-numeric(d,x,0)/numeric(m,0,0);
        if(c>l && c<h && numeric(f,x,c)*a<=0) fail("Pole in interval");
    }
}
/* Endpoints alone do not describe the real domain of a conic. Check
   the vertex as well, including a double zero under a reciprocal root. */
static void conic_domain(E f,E x,double l,double h,bool bounded,bool inverse) {
    E p[9],q[9];
    int saved=mark(),m,n;
    if(rational_parts(f,x,p,&m,q,&n) && !n && m==2) {
        double c=-0.5*scalar(p[1])/scalar(p[2]);
        if(c>=l && c<=h) {
            E d=sub(mul(integer(4),mul(p[2],p[0])),sq(p[1]));
            double v=scalar(d)/(4*scalar(p[2])*scalar(q[0]));
            if(bounded ? fabs(v)>1 : v<0) fail("Outside real domain");
            if(inverse && v==0) fail("Pole in interval");
        }
    }
    rewind_pool(saved);
}
#ifdef CAS_GIII
/* At a root of order r the reciprocal of P^(p/q) has an
   integrable singularity precisely when r*p<q. Repeated gcd with
   the derivative lowers all multiplicities together. */
static void reciprocal_power(E f,E d,E x,double l,double h) {
    int saved=mark();
    QFrac r;
    QPoly dp;
    if(qf_read(f,x,&r) && !r.q.d && !qp_zero(&r.p)) {
        int k=1;
        while(r.p.d && (int64_t)k*num(d)<den(d)) {
            if(!qp_deriv(&dp,&r.p) || !qp_gcd(&r.p,&r.p,&dp)) break;
            k++;
        }
        if(r.p.d) check_zero(qp_expr(&r.p,x),x,l,h);
    } else check_zero(f,x,l,h);
    rewind_pool(saved);
}
/* A denominator may have two distinct, integrable algebraic edges.
   A fractional affine factor that vanishes only at one endpoint
   cannot create an interior pole. Keep the usual test on every
   other factor. At a shared edge the exponents must be checked
   together rather than granting each a separate allowance. */
static int affine_edge(E f,E x,double l,double h)
{
    E b=right(f);
    if(op(f)!=SQRT && !(op(f)==POW && cas_exact_num(b)>0 && num(b)<den(b))) return 0;
    E a=left(f);
    if(polynomial_order(a,x)!=1) return 0;
    double u=numeric(a,x,l),v=numeric(a,x,h);
    if(!u && v>0) return 1;
    if(!v && u>0) return 2;
    return 0;
}
static void product_poles(E a,E b,E x,double l,double h)
{
    int s=affine_edge(a,x,l,h),t=affine_edge(b,x,l,h);
    if(s && s==t) {
        E p=op(a)==SQRT?rat(1,2):right(a),q=op(b)==SQRT?rat(1,2):right(b);
        if((int64_t)num(p)*den(q)>=(int64_t)den(p)*(den(q)-num(q))) fail("Pole in interval");
    }
    if(!s) check_zero(a,x,l,h);
    if(!t) check_zero(b,x,l,h);
}
#endif
static void poles(E f,E x,double l,double h) {
    if(!depends(f,x) || op(f)==PIECE) return;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==DIV && op(b)!=SQRT) {
        /* A differentiable numerator vanishing at the unique simple
           zero of an affine denominator gives a removable singularity. */
        bool removable=false;
        if(depends(a,x) && depends(b,x)) {
            E m=slope(b,x);
            if(m) {
                double cut=-numeric(b,x,0)/numeric(m,0,0);
                removable=isfinite(cut) && numeric(a,x,cut)==0 &&
                          isfinite(numeric(diff(a,x),x,cut));
            }
        }
        if(!removable) {
#ifdef CAS_GIII
            if(op(b)==MUL) product_poles(left(b),right(b),x,l,h);
            else if(op(b)==POW && cas_exact_num(right(b))>0 &&
               num(right(b))<den(right(b))) reciprocal_power(left(b),right(b),x,l,h);
            else
#endif
            check_zero(b,x,l,h);
        }
    }
    if(k==DIV && op(b)==SQRT && !depends(a,x))
        conic_domain(left(b),x,l,h,false,true);
    if(k==TAN) check_zero(unary(COS,a),x,l,h);
    if(k==POW && numeric(b,0,0)<=-1) check_zero(a,x,l,h);
#ifdef CAS_GIII
    if(k==POW && cas_exact_num(b)<0 && num(b)>-den(b))
        reciprocal_power(a,neg(b),x,l,h);
#endif
    if(k==LOG || k==SQRT || k==ASIN || k==ACOS ||
       (k==POW && op(b)==NUM && den(b)%2==0)) {
        double u=numeric(a,x,l),v=numeric(a,x,h);
        conic_domain(a,x,l,h,k==ASIN || k==ACOS,k==POW && scalar(b)<=-0.5);
        if(k==ASIN || k==ACOS) {
            if(fabs(u)>1 || fabs(v)>1) fail("Outside real domain");
        } else if(u<0 || v<0) fail("Outside real domain");
    }
    if(left(f)) poles(left(f),x,l,h);
    if(right(f)) poles(right(f),x,l,h);
}
#ifdef CAS_GIII
/* Positive floors and decaying even powers have no real poles.
   Accept only constant multiples of these profiles, not a variable
   numerator that may supply a symbolic substitution. */
static bool steep(E f,E x,bool finite){
    CasView v=cas_view(f);
    if(finite && v.kind==ADD && !depends(v.x,x)) v=cas_view(v.y);
    bool rational=v.kind==DIV;
    if(rational || v.kind==MUL){
        if(depends(v.x,x)) return false;
        v=cas_view(v.y);
    }
    if(rational){
        if(v.kind!=ADD || !(numeric(v.x,0,0)>0)) return false;
        v=cas_view(v.y);
    }else{
        if(v.kind!=EXP || op(v.x)!=NEG) return false;
        v=cas_view(left(v.x));
    }
    if(v.kind==MUL && numeric(v.x,0,0)>0) v=cas_view(v.y);
    if(v.kind!=POW || (cas_exact_num(v.y)&1)) return false;
    if(isint(v.y,2)){
        v=cas_view(v.x);
        if((v.kind!=ADD && v.kind!=SUB) || depends(v.y,x)) return false;
        v=cas_view(v.x);
    }
    return v.kind==POW && cas_exact_den(v.y)==1 && num(v.y)>64 &&
        polynomial_order(v.x,x)==1 && !cas_sum_parameters(f,x);
}
#endif
E definite(E f,E x,E lo,E hi) {
#ifdef CAS_GIII
    return cas_definite_checked(f,x,lo,hi,0);
}
E cas_definite_checked(E f,E x,E lo,E hi,E checked) {
#endif
    tick();
    double l=numeric(lo,0,0), h=numeric(hi,0,0);
    if(lo==hi) return integer(0);
    if(h<l) return neg(definite(f,x,hi,lo));
#ifdef CAS_GIII
    E dirichlet=special_definite(f,x,lo,hi);
    if(dirichlet) return dirichlet;
#endif
    E lifted=split_piece(f,x);
    if(lifted && op(lifted)!=PIECE) return definite(lifted,x,lo,hi);
    if(lifted) {
        f=lifted;
        E cond=left(f), pair=right(f);
        if(left(cond)==x && op(cond)>=LT && op(cond)<=GE && !depends(right(cond),x)) {
            E c=right(cond),a=left(pair),b=right(pair);
            double cut=numeric(c,0,0);
#ifdef CAS_GIII
            if(isnan(cut) || isnan(l) || isnan(h)) return fail("Need numeric cut");
#endif
            if(op(cond)>=GT) { E t=a; a=b; b=t; }
            if(h<=cut) return definite(a,x,lo,hi);
            if(l>=cut) return definite(b,x,lo,hi);
            if(isfinite(cut)) return add(definite(a,x,lo,c),definite(b,x,c,hi));
        }
        return fail("Need numeric cut");
    }
#ifdef CAS_GIII
    extern E cas_principal_interval(E,E,E,E);
    E on_branches=cas_principal_interval(f,x,lo,hi);
    if(on_branches) return on_branches;
    E regular=checked?checked:cas_power_interval(f,x,lo,hi,false);
    extern bool cas_edge733(E,E,E,E);
    if(!regular && cas_edge733(f,x,lo,hi)) regular=integer(3);
    if(!regular)
#endif
        if(!isnan(l)&&!isnan(h)) poles(f,x,l,h);
    if(op(f)==EXP && left(f)==neg(sq(x)) && (isinf(l)||isinf(h))) {
        E g=root(cas_pi());
        if(isinf(l) && isinf(h)) return g;
        if(isint(lo,0)||isint(hi,0)) return divide(g,two());
    }
#ifdef CAS_GIII
    if(l<h && steep(f,x,isfinite(l) && isfinite(h)))
        return cas_quad_bounds(f,x,l,h,lo,hi);
#endif
    bool proved;
    E F=antiderivative(f,x,&proved,lo,hi);
#ifdef CAS_GIII
    if(isint(regular,3) && (!F || contains_kind(F,ROOTSUM) ||
       !isfinite(numeric(F,x,l)) || !isfinite(numeric(F,x,h)))) {
        extern E cas_edge_weight733(E,E,E,E);
        return quadrature(cas_edge_weight733(f,x,lo,hi),x,l,h);
    }
    /* Keep an outside parameter out of scalar quadrature and
       re-use the same branch checks for the normalized integral. */
    if(!F && isfinite(l) && isfinite(h) && cas_sum_parameters(f,x)) {
        E p=op(f)==DIV?left(f):f;
        if(op(p)==MUL) {
            E c=left(p),g=right(p);
            if(depends(c,x)) { E t=c;c=g;g=t; }
            if(!depends(c,x) && cas_sum_parameters(c,x)) {
                if(op(f)==DIV) g=divide(g,right(f));
                if(!cas_sum_parameters(g,x)) return mul(c,definite(g,x,lo,hi));
            }
        }
    }
    if(regular && isint(regular,2) && (!F || contains_kind(F,ROOTSUM) ||
       !isfinite(numeric(F,x,l)) || !isfinite(numeric(F,x,h)))) {
        E v=cas_power_interval(f,x,lo,hi,true);
        if(v) return v;
    }
#endif
    if(F) {
#ifdef CAS_GIII
        if(contains_kind(F,ATAN) && !contains_kind(F,IMAG)) {
            F=cas_angle_primitive730(f,x,F,isfinite(l) && isfinite(h));
        }
        extern bool cas_local_jump(E,E,E,E);
        if(isfinite(l) && isfinite(h) && !contains_kind(F,PIECE) &&
           (contains_kind(f,ABS) || contains_kind(f,SQRT) || contains_kind(f,POW)) &&
           (contains_kind(F,ABS) || contains_kind(F,SQRT) || contains_kind(F,POW)) &&
           cas_local_jump(F,x,lo,hi)) {
            if(regular && isint(regular,2)) {
                E v=cas_power_interval(f,x,lo,hi,true);
                if(v) return v;
            }
            return cas_quad_bounds(f,x,l,h,lo,hi);
        }
#endif
        if(!contains_kind(lo,INF) && !contains_kind(hi,INF) && cas_sum_parameters(f,x)
           && (contains_kind(f,EXP) || contains_kind(f,SIN) || contains_kind(f,COS)))
            F=cas_guard_primitive(f,x,F);
        /* Algebraic root sums are local primitives. Avoid branch jumps
           at finite endpoints by integrating the original real function. */
        if((contains_kind(F,ROOTSUM) ||
            (contains_kind(F,TAN) && !contains_kind(f,TAN))) && !isnan(l) && !isnan(h))
            return cas_quad_bounds(f,x,l,h,lo,hi);
        if(isinf(h)||isinf(l)) {
            if(op(F)==ATAN && left(F)==x) {
                E p=divide(cas_pi(),two());
                return sub(isinf(h)?p:subst(F,x,hi),isinf(l)?neg(p):subst(F,x,lo));
            }
            if((op(f)==POW && left(f)==x && numeric(right(f),0,0)<-1) ||
               (op(f)==DIV && !depends(left(f),x) && op(right(f))==POW &&
                left(right(f))==x && numeric(right(right(f)),0,0)>1))
                return sub(isinf(h)?integer(0):subst(F,x,hi),isinf(l)?integer(0):subst(F,x,lo));
            if(op(f)==EXP && slope(left(f),x)) {
                double m=numeric(diff(left(f),x),0,0);
                if((isinf(h)&&!(m<0)) || (isinf(l)&&!(m>0))) fail("Diverges");
                return sub(isinf(h)?integer(0):subst(F,x,hi),isinf(l)?integer(0):subst(F,x,lo));
            }
            return cas_quad_bounds(f,x,l,h,lo,hi);
        }
        if(isfinite(l)&&isfinite(h)) {
            double p=numeric(F,x,l),q=numeric(F,x,h);
            /* An exact polynomial power is regular on every finite
               rational interval even when a double overflows. */
            if((isinf(p)||isinf(q)) && !(op(f)==POW && left(f)==x &&
               cas_exact_den(right(f))==1 && num(right(f))>0 &&
               op(lo)==NUM && op(hi)==NUM)) fail("Improper integral");
        }
        return sub(subst(F,x,hi),subst(F,x,lo));
    }
    if(isnan(l)||isnan(h)) return fail("No integral rule");
#ifdef CAS_GIII
    return cas_quad_bounds(f,x,l,h,lo,hi);
#else
    return quadrature(f,x,l,h);
#endif
}

E calculus(E f,E x) {
#ifdef CAS_GIII
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
#endif
    E p=split_piece(f,x);
    bool proved;
#ifdef CAS_GIII
    if(!p) {
        extern E cas_param619(E,E);
        E v=cas_param619(f,x);
        if(v) return v;
        cas_rewind(mem,saved);
    }
    if(cas_branch_priority(f,x,p!=0)) {
        cas_rewind(mem,saved);
        return cas_branch_integral(f,x,0,false);
    }
    E quick=p?0:risch_trace(f,x,true);
    if(quick) return quick;
#endif
    E r=antiderivative(p?p:f,x,&proved,0,0);
#ifdef CAS_GIII
    if(!r && !proved && !p) r=risch_trace(f,x,false);
    if(r) return cas_guard_primitive(f,x,r);
    if(!r) {
        E special=special_primitive(f,x);
        if(special) return special;
        if(proved) {
            extern E cas_special619(E,E);
            cas_rewind(mem,saved);
            special=cas_special619(f,x);
            if(special) return special;
        }
        if(!proved && !p && (contains_kind(f,SQRT) || contains_kind(f,ABS))) {
            extern E risch_real_primitive(E,E);
            r=risch_real_primitive(f,x);
            if(r) return cas_guard_primitive(f,x,r);
        }
    }
    /* Discard unsuccessful fast reductions before the full elementary
       search. Only the original integrand must survive this boundary. */
    if(!proved) {
        cas_rewind(mem,saved);
        return cas_branch_integral(f,x,0,false);
    }
#endif
    if(proved) return fail("Non-elementary");
    return r?r:fail("No primitive rule");
}
