/* Integrate u^p log(u)^m over an affine coordinate. For d=u' and
   P_m(Z) the polynomial solving P'_m+(p+1)P_m=Z^m, a primitive
   equals u^(p+1) P_m(log u)/d. The resonant p=-1 specialization is
   logarithmic. Treat d=0 separately before either division. */
#include "qfield.h"
#ifdef CAS_GIII
static E log_term(E l,E m,E q,E j) {
    E r=sub(m,j);
    E a=mul(power(integer(-1),j),node(FACT,m,0));
    E b=mul(node(FACT,r,0),power(q,add(j,integer(1))));
    return divide(mul(a,power(l,r)),b);
}
/* Adjacent powers cancel exactly after differentiation. Recover the
   survivor before expanding factorials or rounding two large tails.
   Rebuild and compare the complete summand, including the index. */
E cas_log_moment_diff(E a,E b,E x) {
    /* A unit exponent is absent in both natural input and a copied
       primitive. Verify the same summand with q=1 in that case. */
    E u=op(a)==POW?left(a):a,q=op(a)==POW?right(a):integer(1);
    E pair=right(b),j=left(pair);
    E m=right(right(pair)),body=left(b);
    if(cas_exact_den(m)!=1 || num(m)<1 || !isint(left(right(pair)),0)
       || op(body)!=DIV || depends(q,x) || depends(a,j)) return 0;
    E l=left(right(left(body)));
    if(op(l)!=LOG || (left(l)!=u && !(op(left(l))==ABS && left(left(l))==u))) return 0;
    if(log_term(l,m,q,j)!=body) return 0;
    return mul(diff(u,x),mul(power(u,sub(q,integer(1))),power(l,m)));
}
/* The product dT/dx is the affine slope divided by every preceding
   coordinate. Keep each original logarithm, including ln(abs(T)).
   The nearest outer log can supply a positive integral moment. */
enum { LOGS=8 };
typedef struct {
    E x,c,v[LOGS+1],p[LOGS+1];
    int n;
    bool inverse;
} Chain;

static void chain(Chain *s,E f) {
    tick();
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==MUL || k==DIV || k==NEG) {
        chain(s,a);
        if(b) chain(s,b);
        return;
    }
    if(k==POW || k==SQRT) f=a;
    int n=0;
    E t=f;
    while(op(t)==LOG && n<=LOGS) {
        n++;
        t=left(t);
        if(op(t)==ABS) t=left(t);
    }
    if(n<=s->n || n>LOGS || !depends(t,s->x)) return;
    s->n=n;
    s->v[0]=f;
    for(int i=1;i<=n;i++) {
        E u=left(s->v[i-1]);
        s->v[i]=op(u)==ABS?left(u):u;
    }
}

static bool factors(Chain *s,E f,bool inverse) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    for(int i=0;i<=s->n;i++) if(f==s->v[i] || ((k==POW || k==SQRT) && a==s->v[i])) {
        E p=f==s->v[i]?integer(1):k==SQRT?rat(1,2):b;
        if(s->p[i] || depends(p,s->x)) return false;
        s->p[i]=inverse?neg(p):p;
        if(!i) s->inverse=inverse;
        return true;
    }
    /* When u=d*x the factor 1/x supplies d/u. Its exceptional
       slope d=0 is rejected by the logarithm's own domain check. */
    E u=s->v[s->n];
    if(inverse && f==s->x && !s->p[s->n] &&
       isint(cas_guarded_subst(u,f,integer(0)),0)) {
        s->p[s->n]=integer(-1);
        s->c=mul(s->c,diff(u,f));
        return true;
    }
    if(k==MUL || k==DIV)
        return factors(s,a,inverse) && factors(s,b,inverse!=(k==DIV));
    if(k==NEG) {
        s->c=neg(s->c);
        return factors(s,a,inverse);
    }
    if(depends(f,s->x) || (inverse && isint(f,0))) return false;
    s->c=inverse?divide(s->c,f):mul(s->c,f);
    return true;
}

/* Constant input after setting the affine slope to zero. Test inner
   logarithms first, and guard a vanishing logarithmic denominator. */
static E constant(const Chain *s,E f) {
    E z=integer(0),bad=node(NO_REAL,0,0);
    E a=cas_guarded_subst(f,s->x,z);
    if(op(a)==DIV && isint(right(a),0)) return bad;
    E y=mul(a,s->x);
    if(op(s->p[0])!=NUM || (den(s->p[0])%2 && (s->inverse || num(s->p[0])<0))) {
        E t=cas_guarded_subst(s->v[0],s->x,z);
        E p=s->p[0];
        E ok=node(s->inverse?EQ:GE,s->inverse && op(p)==NEG?left(p):p,z);
        y=piece(node(EQ,t,z),piece(ok,y,bad),y);
    }
    for(int i=0;i<=s->n;i++) {
        E p=s->p[i];
        if(op(p)==NUM && !(den(p)%2)) {
            E v=cas_guarded_subst(s->v[i],s->x,z);
            bool positive=num(p)<0 || (!i && s->inverse);
            y=piece(node(positive?GT:GE,v,z),y,bad);
        }
        if(i==s->n) break;
        E u=cas_guarded_subst(left(s->v[i]),s->x,z);
        y=piece(node(GT,u,z),y,bad);
    }
    return y;
}

/* Integral of u^(p+shift) log(u)^m with respect to u. */
static E basis(E f,E u,E p,E l,E m,int shift) {
    E z=integer(0),one=integer(1),step=integer(shift+1);
    E q=add(p,step);
    if(!l) l=cas_log_abs(u);
    E y=m?divide(power(l,add(m,one)),add(m,one)):l;
    if(!isint(q,0)) {
        E r=power(u,q);
        if(!m) r=divide(r,q);
        else {
            E v=divide(one,q);
            if(num(m)<=6) for(int j=1;j<=num(m);j++) {
                E t=integer(j);
                v=divide(sub(power(l,t),mul(t,v)),q);
            } else {
                E j=0;
                for(int c='j';c<='z';c++) {
                    E t=var(c);
                    if(!depends(f,t)) { j=t;break; }
                }
                if(!j) return 0;
                v=cas_finite_sum(log_term(l,m,q,j),j,z,m);
            }
            r=mul(r,v);
        }
        E test=op(p)==NEG?node(EQ,left(p),step):node(EQ,p,neg(step));
        y=contains_kind(p,VAR)?piece(test,y,r):r;
    }
    return y;
}
static E log_chain(E f,E x,E lo,E hi) {
    int k=op(f);
    if(k!=POW && k!=MUL && k!=DIV && k!=NEG) return 0;
    E z=integer(0),one=integer(1);
    Chain s={.x=x,.c=one};
    chain(&s,f);
    if(!s.n || !cas_sum_parameters(f,x) || contains_kind(f,IMAG) ||
       contains_kind(f,PIECE) || contains_kind(f,INF) || polynomial_order(s.v[s.n],x)!=1 ||
       !factors(&s,f,false) || !s.p[0]) return 0;
    E m=s.p[0];
    bool moment=cas_exact_den(m)==1 && num(m)>0;
    int index=moment;
    for(int i=index+1;i<=s.n;i++) if(!isint(s.p[i],-1)) return 0;
    E u=s.v[index],p=s.p[index]?s.p[index]:z;
    E d=diff(s.v[s.n],x);
    if(depends(d,x)) return 0;
    if(isint(d,0)) return constant(&s,f);
    E y=basis(f,u,p,moment?s.v[0]:0,moment?m:0,0);
    if(!y) return 0;
    if(s.c!=d) y=divide(mul(s.c,y),d);
    /* On a half-line, the affine argument either grows without
       bound or attains its supremum at the finite endpoint. */
    int levels=s.n+(op(s.p[0])==NUM && !(den(s.p[0])%2));
    if((!lo != !hi) && levels<=3 && cas_sum_parameters(s.v[s.n],x) &&
       !contains_kind(s.v[0],ABS)) {
        E edge=cas_guarded_subst(s.v[s.n],x,lo?lo:hi);
        E threshold=levels==1?z:levels==2?one:node(EULER,0,0);
        E higher=node(GT,edge,threshold),up=node(lo?GT:LT,d,z);
        E room=piece(higher,one,z),rise=piece(up,one,z);
        if(!isint(room,1) && !isint(rise,1)) {
            if(isint(room,0) && levels==s.n && contains_kind(d,VAR))
                return piece(up,y,node(NO_REAL,0,0));
            E ok=isint(room,0)?up:isint(rise,0)?higher:node(EQ,piece(up,one,room),one);
            y=piece(ok,y,node(NO_REAL,0,0));
        }
    }
    return contains_kind(d,VAR)?piece(node(EQ,d,z),constant(&s,f),y):y;
}
/* Separate one affine power and an optional logarithmic moment
   from a polynomial coefficient. Never move a radical across a
   product, or replace a signed affine coordinate by its modulus. */
typedef struct { E x,u,p,l,m,base; bool inverse; } Weight;
static E separate(Weight *w,E f,bool inverse) {
    tick();
    E a=left(f),b=right(f),x=w->x;
    if(!depends(f,x)) return f;
    int k=op(f);
    if(k==MUL || k==DIV) {
        E s=separate(w,a,inverse);
        E t=s?separate(w,b,inverse!=(k==DIV)):0;
        return (!t || (k==DIV && depends(t,x)))?0:binary(k,s,t);
    }
    if(k==NEG) {
        E t=separate(w,a,inverse);
        return t?neg(t):0;
    }
    E v=k==POW || k==SQRT?a:f;
    E p=k==POW?b:k==SQRT?rat(1,2):integer(1);
    if(depends(p,x)) return 0;
    /* A terminating half-integer is exact in binary as well. */
    if(op(p)==REAL) {
        double d=2*scalar(p);
        if(fabs(d)>65535 || floor(d)!=d || !((int)d%2)) return 0;
        p=rat((int)d,2);
        f=power(v,p);
    }
    if(op(v)==LOG) {
        if(inverse || w->l || cas_exact_den(p)!=1 || num(p)<1) return 0;
        w->l=v; w->m=p;
        v=left(v);
        if(op(v)==ABS) v=left(v);
    } else {
        if(!inverse && cas_exact_den(p)==1 && num(p)>0) return f;
        /* Combine a Laurent monomial with a parameter power of x.
           Integral shifts preserve the real branch. Do not merge
           unrelated radicals or move an affine zero across a pole. */
        if(w->base && v==x && w->u==x &&
           ((cas_exact_den(p)==1) || (cas_exact_den(w->p)==1))) {
            w->p=inverse?sub(w->p,p):add(w->p,p);
            return integer(1);
        }
        if(w->base || (op(p)!=NUM && !contains_kind(p,VAR))) return 0;
        w->p=inverse?neg(p):p;
        w->inverse=inverse;
        w->base=f;
    }
    if((w->u && w->u!=v) || polynomial_order(v,x)!=1) return 0;
    w->u=v;
    return integer(1);
}

static E flat_weight(const Weight *w,E b,E poly) {
    E z=integer(0),bad=node(NO_REAL,0,0),p=w->p;
    E y=poly;
    if(w->base) {
        E v=cas_guarded_subst(w->base,w->x,z);
        y=w->inverse?node(DIV,y,v):mul(y,v);
    }
    if(w->l) {
        E t=cas_guarded_subst(w->l,w->x,z);
        y=mul(y,power(t,w->m));
    }
    if(op(p)==NUM && !(den(p)%2))
        y=piece(node(num(p)<0 || w->inverse?GT:GE,b,z),y,bad);
    if(w->l) return piece(node(op(left(w->l))==ABS?NE:GT,b,z),y,bad);
    /* At b=0 the denominator of 1/b^p is defined only for p=0.
       For a direct power retain the calculator's 0^0 convention. */
    if(op(p)!=NUM)
        return piece(node(EQ,b,z),piece(node(EQ,p,z),poly,
                     w->inverse?bad:piece(node(GT,p,z),z,bad)),y);
    if((den(p)%2) && (w->inverse || num(p)<0)) return piece(node(EQ,b,z),bad,y);
    return y;
}

/* Existence of a positive affine argument on the open interval. */
static E positive_side(E u,E x,E a,E lo,E hi) {
    E one=integer(1),z=integer(0);
    E rise=lo?node(GT,cas_guarded_subst(u,x,lo),z):node(LT,a,z);
    E fall=hi?node(GT,cas_guarded_subst(u,x,hi),z):node(GT,a,z);
    return piece(rise,one,piece(fall,one,z));
}

/* A negative constant base remains admissible for odd denominators.
   Until the exponent is known, keep the real-domain predicate separate
   from the displayed formula so parameter substitutions commute. */
E cas_weight_guard67(E f,E x,E restriction) {
    if(op(f)!=MUL && op(f)!=DIV && op(f)!=NEG) return 0;
    Weight w={.x=x};
    E poly=separate(&w,f,false);
    if(!poly || !w.base || !contains_kind(w.p,VAR) || polynomial_order(poly,x)<1 ||
       (w.l && op(left(w.l))!=ABS)) return 0;
    E z=integer(0),one=integer(1),a=diff(w.u,x);
    E ok=one;
    if(restriction) {
        E l=left(restriction),r=right(restriction),edge=l==x?r:l;
        bool lower=(l==x)==(op(restriction)==GT);
        ok=positive_side(w.u,x,a,lower?edge:0,lower?0:edge);
    }
    if(!cas_strict_sign(a)) {
        E b=cas_guarded_subst(w.u,x,z);
        E good=piece(node(GE,b,z),one,z);
        ok=piece(node(EQ,a,z),good,ok);
    }
    return isint(ok,1)?0:node(PAIR,w.p,ok);
}
static E weighted(E f,E x,E lo,E hi) {
    int k=op(f);
    if(k!=MUL && k!=DIV && k!=NEG) return 0;
    E z=integer(0),one=integer(1);
    Weight w={.x=x,.p=z};
    E poly=separate(&w,f,false);
    if(!poly || !w.u || (!cas_sum_parameters(w.u,x) && !cas_sum_parameters(w.p,x)) ||
       (cas_exact_den(w.p)==1 && !w.m) ||
       contains_kind(f,IMAG) || contains_kind(f,LIST) || contains_kind(f,PIECE) ||
       contains_kind(f,INF)) return 0;
    int n=polynomial_order(poly,x);
    if(n<1 || n>ROOT_DEG) return 0;
    E a=diff(w.u,x),b=cas_guarded_subst(w.u,x,z);
    if(depends(a,x)) return 0;
    E *coef=cas_dense_poly(poly,x,&n);
    E flat=0;
    if(!cas_strict_sign(a)) {
        E r=z;
        for(int i=n;i>=0;i--) r=add(mul(x,r),divide(coef[i],integer(i+1)));
        flat=flat_weight(&w,b,mul(x,r));
        if(isint(a,0)) return flat;
    }
    E y=z;
    /* A fixed non-integral power has no resonance. Solve the triangular
       system u R' + (p+1) a R = P directly in x to avoid translation. */
    if(!w.m && op(w.p)==NUM) {
        E r=z;
        for(int i=n;i>=0;i--) {
            E j=integer(i+1);
            r=divide(cas_sub_mul(coef[i],mul(j,b),r),mul(a,add(w.p,j)));
            y=add(mul(x,y),r);
        }
        y=mul(y,power(w.u,add(w.p,one)));
    } else {
        /* P((u-b)/a) in ascending powers of u. Computing each coefficient
           directly avoids an exponentially large unsimplified expression
           for dense input. Every denominator p+j+1 has its own resonance. */
        for(int j=0;j<=n;j++) {
            E c=z;
            int64_t choose=1;
            for(int i=j;i<=n;i++) {
                if(i>j) {
                    if(isint(b,0)) break;
                    choose=choose*i/(i-j);
                }
                if(isint(coef[i],0)) continue;
                E t=mul(coef[i],integer64(choose));
                if(i>j) t=mul(t,power(neg(b),integer(i-j)));
                c=add(c,divide(t,cas_pow_int(a,i)));
            }
            if(isint(c,0)) continue;
            E v=basis(f,w.u,w.p,w.l,w.m,j);
            if(!v) return 0;
            y=cas_add_mul(y,c,v);
        }
        y=divide(y,a);
    }
    if((lo || hi) && ((w.l && op(left(w.l))!=ABS) ||
       (op(w.p)==NUM && !(den(w.p)%2)))) {
        E ok=positive_side(w.u,x,a,lo,hi);
        y=piece(node(EQ,ok,one),y,node(NO_REAL,0,0));
    }
    return flat?piece(node(EQ,a,z),flat,y):y;
}
/* A finite polynomial in a parameter power, optionally multiplied
   by a logarithmic moment. Each degree has its own exceptional
   exponent. Substitution must eliminate the original variable. */
static E composite_atom(E f,E x,bool phases) {
    tick();
    int k=op(f);
    if(k<ADD || !depends(f,x)) return 0;
    if(phases && (k==SIN || k==COS || k==SINH || k==COSH || k==EXP))
        return f;
    if(!phases && k==POW && left(f)==x && !depends(right(f),x) &&
       cas_sum_parameters(right(f),x)) return f;
    if(k>NEG) return 0;
    E u=composite_atom(left(f),x,phases);
    return u || k==NEG?u:composite_atom(right(f),x,phases);
}
static E polynomial_moment(E f,E x,E t,E atom) {
    Weight w={.x=x,.p=integer(0)};
    E h=separate(&w,subst(f,atom,t),false);
    if(!h || (w.u && w.u!=x) || w.base || depends(h,x)) return 0;
    int n=polynomial_order(h,t);
    if(n<(w.l?1:2) || n>8) return 0;
    E *c=cas_dense_poly(h,t,&n);
    E y=integer(0);
    for(int j=0;j<=n;j++) if(!isint(c[j],0)) {
        E p=cas_scale(j,right(atom));
        E v=basis(f,x,p,w.l,w.m,0);
        if(!v) return 0;
        y=cas_add_mul(y,c[j],v);
    }
    return y;
}
/* Match dU exactly, then use the affine phase recurrence in U.
   No frequency or inverse of U is assumed to be nonzero. */
extern E risch_coeff_extra(E,E);
E risch_composite614(E f,E x) {
    if((op(f)!=MUL && op(f)!=DIV && op(f)!=POW) ||
       !contains_kind(f,POW) || !cas_sum_parameters(f,x) ||
       contains_kind(f,PIECE) || contains_kind(f,IMAG) ||
       contains_kind(f,INF) || contains_kind(f,LIST)) return 0;
    E t=var('~');
    if(x==t || depends(f,t)) return 0;
    E atom=composite_atom(f,x,false);
    if(atom) return polynomial_moment(f,x,t,atom);
    atom=composite_atom(f,x,true);
    if(!atom) return 0;
    E u=left(atom);
    for(int i=0;i<12 && op(u)>=ADD && op(u)<=NEG;i++) {
        if(op(u)==POW) {
            E h=cas_pull_rational(f,x,u,t);
            if(!h || op(h)!=MUL) return 0;
            E wave=left(h),p=right(h);
            if(op(wave)!=op(atom)) { wave=right(h); p=left(h); }
            int n=polynomial_order(p,t);
            if(op(wave)!=op(atom) || n<0 || n>ROOT_DEG ||
               polynomial_order(left(wave),t)!=1) return 0;
            E y=risch_coeff_extra(h,t);
            return y?subst(cas_guard_primitive(h,t,y),t,u):0;
        }
        if(op(u)==NEG || !depends(right(u),x)) u=left(u);
        else if(!depends(left(u),x)) u=right(u);
        else return 0;
    }
    return 0;
}
E risch_log_moment66(E f,E x,E lo,E hi) {
    E y=log_chain(f,x,lo,hi);
    if(y) return y;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    y=weighted(f,x,lo,hi);
    scratch_release(mem);
    if(!y) rewind_pool(saved);
    return y;
}
E cas_log_moment_primitive(E f,E x) {
    return risch_log_moment66(f,x,0,0);
}
/* The signs that decide convergence may still be parameters. Stay
   on a known positive interval for powers, never compare a NaN endpoint.
   Exact signed infinity is the value of a divergent positive integral. */
E cas_param_interval(E f,E x,E lo,E hi) {
    int k=op(f);
    bool inv=k==DIV && isint(left(f),1) && op(right(f))==POW;
    if(k!=EXP && k!=POW && !inv) return 0;
    E a=inv?right(f):f;
    E p=k==EXP?left(f):right(a);
    if(k!=EXP && (left(a)!=x || depends(p,x))) return 0;
    if(k==EXP && polynomial_order(p,x)!=1) return 0;
    if(!cas_sum_parameters(p,x) || contains_kind(p,IMAG) ||
       contains_kind(p,INF) || contains_kind(p,PIECE)) return 0;
    E z=integer(0),one=integer(1),inf=node(INF,0,0);
    bool left_inf=op(lo)==NEG && left(lo)==inf;
    if(k==EXP) {
        E d=diff(p,x);
        if(!contains_kind(d,VAR)) return 0;
        if(hi==inf || left_inf) {
            if(hi==inf && left_inf) return inf;
            E v=divide(subst(f,x,left_inf?hi:lo),d);
            int sign=left_inf?GT:LT;
            E c=op(d)==NEG?node(left_inf?LT:GT,left(d),z):node(sign,d,z);
            return piece(c,left_inf?v:neg(v),inf);
        }
        E y=divide(sub(subst(f,x,hi),subst(f,x,lo)),d);
        return piece(node(EQ,d,z),mul(subst(f,x,z),sub(hi,lo)),y);
    }
    if(!contains_kind(p,VAR)) return 0;
    if(op(p)==NEG) { p=left(p);inv=!inv; }
    bool from_zero=isint(lo,0) || (op(lo)==REAL && scalar(lo)==0);
    if((!from_zero && cas_strict_sign(lo)!=1) ||
       (hi!=inf && cas_strict_sign(hi)!=1)) return 0;
    E cut=integer(inv?1:-1),q=inv?sub(one,p):add(p,one);
    if(from_zero && hi==inf) return inf;
    if(from_zero)
        return piece(node(inv?LT:GT,p,cut),divide(power(hi,q),q),inf);
    if(hi==inf)
        return piece(node(inv?GT:LT,p,cut),neg(divide(power(lo,q),q)),inf);
    E y=divide(sub(power(hi,q),power(lo,q)),q);
    return piece(node(EQ,p,cut),unary(LOG,divide(hi,lo)),y);
}
#endif
