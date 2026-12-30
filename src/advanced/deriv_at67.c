/* A derivative at a point has a value only if the ordinary derivative
   exists there. Do not select the derivative of a lone point branch. */
#include "integrate.h"

extern E advanced_limit(E f,E x,E point,int side);

static bool zero_at(E f)
{
    return isint(f,0) || (op(f)==REAL && !scalar(f)) || wave_zero(f);
}

/* Smooth branches use the ordinary symbolic derivative. At a possible
   junction, keep the whole function until the two sides can be tested. */
static bool contact(E f,E x,E p)
{
    int k=op(f);
    if(k<ADD) return false;
    tick();
    E a=left(f),b=right(f);
    if(k==PIECE) {
        E c=subst(a,x,p);
        if(depends(a,x)) {
            E gap=op(c)>=EQ && op(c)<=NE?sub(left(c),right(c)):c;
            if(zero_at(gap)) return true;
        }
        double pick=numeric(c,0,0);
        return isfinite(pick) && contact(pick?left(b):right(b),x,p);
    }
    if(k>FACT && k!=STEP) return false;
    if(contact(a,x,p) || (b && contact(b,x,p))) return true;
    if(k==DIV) {
        if(zero_at(subst(b,x,p))) fail("Undefined at point");
    } else if(k==POW && op(b)==NUM && (den(b)>1 || num(b)<0)) {
        E u=subst(a,x,p);
        if(zero_at(u)) {
            if(num(b)<0) fail("Undefined at point");
            return true;
        }
        if(!(den(b)%2) && numeric(u,0,0)<0) fail("No real interval");
    } else if(k==LOG || k==SQRT || k==ABS || k==STEP || k==ASIN || k==ACOS || k==TAN) {
        E u=subst(a,x,p);
        if(k==TAN) {
            if(zero_at(unary(COS,u))) fail("Undefined at point");
        } else if(k==ASIN || k==ACOS) {
            E gap=sub(integer(1),power(u,integer(2)));
            if(numeric(gap,0,0)<0) fail("No real interval");
            if(zero_at(gap)) return true;
        } else {
            if((k==SQRT || k==LOG) && numeric(u,0,0)<0) fail("No real interval");
            if(zero_at(u)) {
                if(k==LOG) fail("Undefined at point");
                if(k==SQRT && polynomial_order(a,x)==1 && cas_strict_sign(diff(a,x)))
                    fail("Limit domain");
                return true;
            }
        }
    }
    return false;
}

/* Ordinary one-sided values, not the distributional derivative of H. */
static E jumps(E f)
{
    if(op(f)<ADD) return f;
    tick();
    E a=jumps(left(f)),b=right(f)?jumps(right(f)):0;
    if(op(f)==STEP) {
        E z=integer(0);
        return piece(node(GT,a,z),integer(1),piece(node(LT,a,z),z,rat(1,2)));
    }
    return a==left(f) && b==right(f)?f:node(op(f),a,b);
}

static E at_contact(E f,E x,E p,int order)
{
    E center=subst(f,x,p),h=sub(x,p);
    if(contains_kind(f,STEP)) f=jumps(f);
    int saved=mark();
    /* Each new centre is the last verified derivative. In a punctured
       neighbourhood we can differentiate the branch expressions as usual.
       Merely checking a Taylor coefficient would miss oscillating slopes. */
    for(int i=0;i<order;i++) {
        E q=divide(sub(f,center),h);
        E value=advanced_limit(q,x,p,0);
        if(contains_kind(value,INF)) return fail("Not differentiable");
        if(i+1==order) return value;
        f=diff(f,x);
        center=value;
        if(isint(f,0) && isint(center,0)) return center;
        if(mark()-saved>96) {
            E pair=retain_expr(saved,node(PAIR,f,center));
            f=left(pair); center=right(pair);
        }
    }
    return center;
}

/* A polynomial or entire branch can be tested at a symbolic join too.
   This preserves the exceptional point when a graph or at() later supplies
   the coordinate. Equality puts only one branch in the punctured interval. */
static bool entire(E f,E x)
{
    if(f==x || !depends(f,x)) return true;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==ADD || k==SUB || k==MUL) return entire(a,x) && entire(b,x);
    if(k==DIV && !depends(b,x)) return entire(a,x);
    if(k==NEG || k==SIN || k==COS || k==SINH || k==COSH || k==EXP ||
       (k==POW && cas_exact_den(b)==1 && num(b)>=0)) return entire(a,x);
    return false;
}

static E regular(E f,E x,E p,E d)
{
    if(!num(d)) return subst(f,x,p);
    E args[]={f,x,d};
    return subst(analysis("diff",args,3),x,p);
}

static E moving_join(E f,E x,E p,E d)
{
    E c=left(f),b=right(f),a=left(b),v=right(b),cut;
    int k=op(c);
    if(k<EQ || k>NE) return 0;
    if(left(c)==x) cut=right(c);
    else if(right(c)==x) cut=left(c);
    else {
        E gap=sub(left(c),right(c));
        if(polynomial_order(gap,x)!=1) return 0;
        E m=diff(gap,x);
        if(op(m)!=NUM || !num(m)) return 0;
        cut=divide(neg(subst(gap,x,integer(0))),m);
    }
    if(depends(cut,x)) return 0;
    E hit=node(EQ,p,cut);
    double known=p==cut?1:numeric(hit,0,0);
    if(known==0) return 0;
    E outside=k==EQ?v:k==NE?a:f;
    if(!entire(a,x) || !entire(v,x)) {
        if(!isnan(known)) return 0;
        /* Removable singularities such as the continued sinc function
           need the actual quotient, even for an equality-only branch. */
        E center=at_contact(f,x,cut,num(d));
        return piece(hit,center,regular(outside,x,p,d));
    }
    E invalid=node(NO_REAL,0,0),conditions=0;
    for(int i=0;;i++) {
        tick();
        E u=subst(a,x,cut),w=subst(v,x,cut);
        if(!zero_at(sub(u,w))) {
            E same=node(EQ,u,w);
            double yes=numeric(same,0,0);
            if(yes==0) {
                if(known==1) return fail("Not differentiable");
                return piece(hit,invalid,regular(outside,x,p,d));
            }
            if(isnan(yes)) conditions=cons(same,conditions);
        }
        if(i==num(d) || k==EQ || k==NE || a==v || (isint(a,0) && isint(v,0))) break;
        a=diff(a,x); v=diff(v,x);
    }
    E result=regular(outside,x,p,d);
    if(!conditions) return result;
    E at_cut=result;
    for(;conditions;conditions=right(conditions))
        at_cut=piece(left(conditions),at_cut,invalid);
    return known==1?at_cut:piece(hit,at_cut,result);
}

E cas_deriv_at(E *a,int n)
{
    if(n!=3 && n!=4) return fail("Check arguments");
    E f=a[0],x=a[1],p=a[2],d=n==4?a[3]:integer(1);
    if(op(x)!=VAR) return fail("Need free variable");
    if(cas_exact_den(d)!=1 || num(d)<0) return fail("Need integer order");
    if(contains_kind(p,INF) || contains_kind(p,IMAG)) return fail("Need real point");
    if(!num(d)) return subst(f,x,p);
    if(op(f)==ABS && op(left(f))==POW && op(right(left(f)))==NUM &&
       den(right(left(f)))==1 && !(num(right(left(f)))%2)) f=left(f);
    if(op(f)!=PIECE && op(f)>=ADD && op(f)<=NEG && contains_kind(p,VAR)) {
        E q=op(left(f))==PIECE?left(f):right(f);
        if(op(q)==PIECE && depends(left(q),x)) {
            E arms=right(q);
            f=piece(left(q),cas_guarded_subst(f,q,left(arms)),
                            cas_guarded_subst(f,q,right(arms)));
        }
    }
    if(op(f)==PIECE && depends(left(f),x)) {
        E r=moving_join(f,x,p,d);
        if(r) return r;
    }
    if(contact(f,x,p)) return at_contact(f,x,p,num(d));
    if(op(f)==POW) {
        E value=cas_at_dynamic712(f,x,p,num(d));
        if(value) return value;
    }
    if(op(f)==STEP && depends(left(f),x)) {
        E value=subst(left(f),x,p),z=integer(0);
        return piece(node(EQ,value,z),node(NO_REAL,0,0),z);
    }
    if(contains_kind(p,VAR) && contains_kind(f,STEP)) {
        /* A symbolic moving point needs ordinary slopes on both sides,
           never an impulse. Check the isolated H(0)=1/2 value as well. */
        E h=node(STEP,x,0),z=integer(0);
        if(depends(f,h)) {
            E a=subst(f,h,z),b=subst(f,h,integer(1));
            if(entire(a,x) && entire(b,x)) {
                E sides=piece(node(LT,x,z),a,b);
                E out=op(sides)==PIECE?moving_join(sides,x,p,d):0;
                if(!out) out=regular(sides,x,p,d);
                E center=subst(f,x,z),limit=subst(a,x,z);
                if(zero_at(sub(center,limit))) return out;
                return piece(node(EQ,p,z),
                    piece(node(EQ,center,limit),out,node(NO_REAL,0,0)),out);
            }
        }
        return fail("Point unresolved");
    }
    if(num(d)>=5) {
        extern E cas_high_inverse713(E,E,int,E);
        E direct=cas_high_quad712(f,x,num(d),p);
        if(!direct) direct=cas_high_inverse713(f,x,num(d),p);
        if(!direct) direct=cas_polyjet713(f,x,num(d),p,false);
        if(!direct) direct=cas_weighted713(f,x,num(d),p,false);
        if(direct) return direct;
    }
    if(num(d)>=7) {
        extern E cas_composite_derivative710(E,E,E,int);
        E direct=cas_at_tan712(f,x,p,num(d));
        if(!direct) direct=cas_composite_derivative710(f,x,p,num(d));
        if(direct) return direct;
        if(isint(p,0) && left(f)==x && num(d)<=512) {
            int n=num(d),k=op(f);
            if(k==ATAN || k==ERF_FN || k==ERFI_FN || k==SINT) {
                if(!(n&1)) return integer(0);
                int m=(n-1)/2;
                E u=unary(FACT,integer(n-1));
                if(k==SINT) u=divide(integer(1),d);
                else if(k!=ATAN) {
                    E v=unary(FACT,integer(m));
                    if(op(u)==NUM && op(v)==NUM) u=divide(u,v);
                    else u=node(DIV,u,v);
                    u=mul(u,divide(integer(2),unary(SQRT,cas_pi())));
                }
                return k!=ERFI_FN && (m&1)?neg(u):u;
            }
        }
    }
    E value=regular(f,x,p,d);
    if(op(f)==DIV && depends(right(f),x) && !contains_kind(value,DIV) &&
       !contains_kind(value,POW)) {
        E denominator=subst(right(f),x,p);
        if(contains_kind(denominator,VAR))
            value=piece(node(EQ,denominator,integer(0)),node(NO_REAL,0,0),value);
    }
    return value;
}
