/* Interior Abel limits with one real order parameter. Write x=exp(-t)
   and L=-log(t), t -> 0+. Each nonzero germ is c*t^(a*p+b)*L^j.
   Split the order axis only where a comparison changes. Critical points
   have their own pass because at integer order a logarithm can appear. */
#include "integrate.h"

#define Z integer(0)
#define O integer(1)

typedef struct { E a,b; } Line;
typedef struct { Line order; E c,logs; int sign; } Term;
typedef struct { E x,p,lo,hi,split; int work,axis; bool pole,used; } Local;
typedef struct { E p,d; int first; } Tail;

static Line line(E b){return (Line){Z,b};}
static Line plus(Line a,Line b,int op)
{
    return (Line){binary(op,a.a,b.a),binary(op,a.b,b.b)};
}
static Line scale(Line q,E a){return (Line){mul(q.a,a),mul(q.b,a)};}
static bool exact(Line q){return op(q.a)==NUM && op(q.b)==NUM;}
static int sign(E a){return (num(a)>0)-(num(a)<0);}
static int compare(E a,E b)
{
    int64_t l=(int64_t)num(a)*den(b),r=(int64_t)num(b)*den(a);
    return (l>r)-(l<r);
}
static E expr(Local *s,Line q)
{
    if(isint(q.a,0)) return q.b;
    if(isint(q.a,-1)) return sub(q.b,s->p);
    E v=mul(q.a,s->p);
    return num(q.b)<0?sub(v,neg(q.b)):add(v,q.b);
}
static bool affine(Local *s,E v,Line *q)
{
    int k=op(v);
    if(k==NUM){ *q=line(v);return true; }
    if(k==REAL){
        /* No decimal reconstruction: only dyadics equal to the stored
           REAL are accepted, e.g. 0.5 and 1.25. */
        double c=scalar(v);
        for(int d=1;d<=65536 && fabs(c)<1.e8;d*=2,c*=2)
            if(c==(int)c){*q=line(rat((int)c,d));return exact(*q);}
        return false;
    }
    if(k==VAR && v!=s->x && (!s->p || s->p==v)){
        s->p=v;*q=(Line){O,Z};return true;
    }
    if(--s->work<0 || k<ADD || k>NEG || k==POW) return false;
    Line a,b;
    if(!affine(s,left(v),&a)) return false;
    if(k==NEG) *q=scale(a,integer(-1));
    else {
        if(!affine(s,right(v),&b)) return false;
        if(k==ADD || k==SUB) *q=plus(a,b,k);
        else if(k==MUL && isint(a.a,0)) *q=scale(b,a.b);
        else if(isint(b.a,0) && !isint(b.b,0)) *q=scale(a,k==MUL?b.b:divide(O,b.b));
        else return false;
    }
    return exact(*q);
}

/* Bounds are open unless lo==hi, which represents the single point.
   No floating comparison is used to classify a near-integer exponent. */
static bool direction(Local *s,Line q,int *d)
{
    if(!exact(q)) return false;
    if(isint(q.a,0)){ *d=sign(q.b);return true; }
    E cut=divide(neg(q.b),q.a);
    if(op(cut)!=NUM) return false;
    if(s->lo && s->hi==s->lo) *d=compare(s->lo,cut)*sign(q.a);
    else if(s->lo && compare(s->lo,cut)>=0) *d=sign(q.a);
    else if(s->hi && compare(s->hi,cut)<=0) *d=-sign(q.a);
    else {s->split=cut;return false;}
    return true;
}

/* Four coordinates with the same positive vanishing scale t:
   x=exp(-t), x=-exp(-t), x=t, or x=1-exp(-t). Only identify bases
   that are exactly exp(-d*t) for d>0 in the chosen coordinate. */
enum { POS=1,NEGATIVE=-1,LINEAR=0,EXPONENTIAL=2 };
static E degree(E f,E x,int axis)
{
    if(axis==EXPONENTIAL){
        if(op(f)!=EXP) return 0;
        E h=left(f);
        if(op(h)==NEG && left(h)==x) return O;
        if(op(h)==MUL && right(h)==x && cas_exact_num(left(h))<0)
            return neg(left(h));
        return 0;
    }
    bool negated=op(f)==NEG;
    if(negated) f=left(f);
    E d=O;
    if(op(f)==POW){ d=right(f);f=left(f); }
    else if(op(f)==SQRT){ d=rat(1,2);f=left(f); }
    if(op(d)!=NUM || num(d)<=0 || num(d)>256 || den(d)>256) return 0;
    if(axis==NEGATIVE)
        return f==x && den(d)==1 && negated==(num(d)%2!=0)?d:0;
    if(negated) return 0;
    if(axis==LINEAR) return op(f)==SUB && isint(left(f),1) && right(f)==x?d:0;
    return f==x?d:0;
}
static bool tail(E f,E x,int axis,Tail *t)
{
    /* Enter only a genuine open-disk branch, never its values at a
       single endpoint or a continuation beyond the convergence disk. */
    E cond=0;
    if(op(f)==PIECE){
        cond=left(f);f=left(right(f));
        if(op(cond)!=LT || !isint(right(cond),1)) return false;
    }
    if(op(f)!=FINITE_SUM) return false;
    E body=left(f),args=right(f),k=left(args),bounds=right(args);
    E m=left(bounds),a=left(body),b=right(body);
    if(cond){
        E guard=left(cond);
        if(op(guard)==ABS) guard=left(guard);
        E q=left(a);
        if(guard!=q && !(op(left(cond))==ABS && op(q)==NEG && guard==left(q))) return false;
    }
    if(op(right(bounds))!=INF || cas_exact_den(m)!=1 || num(m)<1 || num(m)>64 ||
       op(body)!=DIV || op(a)!=POW || right(a)!=k || op(b)!=POW ||
       left(b)!=k || depends(right(b),k) || depends(right(b),x)) return false;
    *t=(Tail){right(b),degree(left(a),x,axis),num(m)};
    return t->d!=0;
}
static E prefix(E p,int m,int n)
{
    E v=Z;
    for(int i=m;i<n;i++) v=add(v,divide(O,power(integer(i),p)));
    return v;
}
static E endpoint_value(Tail t,E p)
{
    /* This expression is used only on the p>1 branch. */
    return sub(unary(ZETA_FN,p),prefix(p,1,t.first));
}
static bool set(Term *u,E c,int sg,Line q,E logs)
{
    if(!exact(q) || !c || op(c)==REAL || op(logs)!=NUM) return false;
    *u=(Term){q,c,logs,sg};
    return true;
}
static bool constant(Term *u,E c,int sg){return set(u,c,sg,line(Z),Z);}

/* For r=p-1<0 the singular term is Gamma(-r)*(d*t)^r. For
   0<r<1 it is the first correction to the finite sum, by integrating
   the same estimate at order p-1. At r=1 that correction is -d*t*L.
   Subtracting tails at different dilations cancels the finite part
   without ever requiring zeta(p) when the endpoint sum diverges. */
static bool series(Local *s,Tail a,Term *u,E other,bool center)
{
    Line p;
    if(!affine(s,a.p,&p)) return false;
    s->used=true;
    Line r=plus(p,line(O),SUB);
    int d;
    if(!direction(s,r,&d)) return false;
    E w=expr(s,r),b=other;
    if(!d){
        if(center){ s->pole=true;return false; }
        if(!b) return set(u,O,1,line(Z),O);
        return constant(u,unary(LOG,divide(b,a.d)),compare(b,a.d));
    }
    if(d>0){
        if(!b && !center) return constant(u,endpoint_value(a,expr(s,p)),1);
        if(center && a.first>1) return constant(u,neg(prefix(a.p,1,a.first)),-1);
        int h;
        if(!direction(s,plus(r,line(O),SUB),&h)) return false;
        if(h>=0){
            E c=b?sub(b,a.d):neg(a.d);
            return set(u,h?mul(c,endpoint_value(a,w)):c,sign(c),line(O),integer(!h));
        }
    }
    E g=unary(GAMMA_FN,expr(s,scale(r,integer(-1))));
    E c=power(a.d,w);
    if(b) c=sub(c,power(b,w));
    return set(u,mul(g,c),b?compare(b,a.d):-d,r,Z);
}
static bool difference(Local *s,Tail a,E v,Term *u)
{
    if(op(v)==ZETA_FN && left(v)==a.p) return series(s,a,u,0,true);
    Tail b;
    if(!tail(v,s->x,s->axis,&b) || a.p!=b.p) return false;
    if(a.d==b.d){
        Line p;
        if(!affine(s,a.p,&p)) return false;
        s->used=true;
        if(a.first==b.first) return constant(u,Z,0);
        bool pos=a.first<b.first;
        E c=prefix(a.p,pos?a.first:b.first,pos?b.first:a.first);
        return constant(u,pos?c:neg(c),pos?1:-1);
    }
    return a.first==b.first && series(s,a,u,b.d,false);
}

/* If the complete first moment was subtracted as well, the remainder
   starts at min(p-1,2). A correction in 1-x^d, rather than -log(x^d),
   contributes -d^2*zeta(p-1)/2 to the second coefficient. */
static bool second(Local *s,E f,Term *u)
{
    E a=left(f),b=right(f);
    if(op(f)==ADD && op(a)==MUL){ E h=b;b=a;a=h; }
    if(op(a)!=SUB || op(b)!=MUL) return false;
    E t=left(b),v=right(b);
    if(op(t)==ZETA_FN){ E h=v;v=t;t=h; }
    Tail g;
    if(op(v)!=ZETA_FN || !tail(left(a),s->x,s->axis,&g) || g.first!=1 ||
       op(right(a))!=ZETA_FN || left(right(a))!=g.p) return false;
    bool log=op(t)==LOG;
    if(log){
        if(op(f)!=SUB || degree(left(t),s->x,s->axis)!=g.d) return false;
    } else if(op(f)!=ADD || op(t)!=SUB || !isint(left(t),1) ||
              degree(right(t),s->x,s->axis)!=g.d) return false;
    Line p,r,h;
    if(!affine(s,g.p,&p) || !affine(s,left(v),&h)) return false;
    r=plus(p,line(O),SUB);
    if(r.a!=h.a || r.b!=h.b) return false;
    s->used=true;
    int d,e,j;
    Line w=plus(r,line(O),SUB);
    if(!direction(s,r,&d) || !direction(s,w,&e)) return false;
    if(!d || !e){s->pole=true;return false;}
    if(!direction(s,plus(w,line(O),SUB),&j)) return false;
    if(j<0){
        E c=mul(unary(GAMMA_FN,expr(s,scale(r,integer(-1)))),power(g.d,expr(s,r)));
        return set(u,c,d*e,r,Z);
    }
    E c=divide(mul(g.d,g.d),integer(2));
    if(j>0){
        E h2=unary(ZETA_FN,expr(s,w));
        if(!log) h2=sub(h2,v);
        c=mul(c,h2);
    }
    return set(u,c,1,line(integer(2)),integer(!j));
}

/* Nonzero gamma factors can be cancelled on their proven open cell.
   Use the recurrence before substituting large negative orders. */
static E ratio(Local *s,E a,E b)
{
    E g=op(a)==MUL?left(a):a,h=op(b)==MUL?left(b):b;
    if(op(g)!=GAMMA_FN || op(h)!=GAMMA_FN) return divide(a,b);
    Line l,r;
    if(!affine(s,left(g),&l) || !affine(s,left(h),&r) || l.a!=r.a) return divide(a,b);
    E diff=sub(l.b,r.b);
    if(cas_exact_den(diff)!=1 || num(diff)<-4 || num(diff)>4) return divide(a,b);
    E c=g==a?O:right(a),d=h==b?O:right(b);
    E v=divide(c,d);
    Line exponent;
    if(op(c)==POW && op(d)==POW && right(c)==right(d) &&
       cas_exact_num(left(c))>0 && cas_exact_num(left(d))>0)
        v=power(divide(left(c),left(d)),right(c));
    else if(isint(c,1) && op(d)==POW && cas_exact_num(left(d))>0 &&
            affine(s,right(d),&exponent))
        v=power(left(d),expr(s,scale(exponent,integer(-1))));
    if(!num(diff)) return v;
    Line base=num(diff)>0?r:l;
    for(int j=0;j<(num(diff)>0?num(diff):-num(diff));j++){
        E t=expr(s,plus(base,line(integer(j)),ADD));
        v=num(diff)>0?mul(v,t):divide(v,t);
    }
    return v;
}

static bool product(Local *s,Term *u,Term *v,int k)
{
    if(k==DIV && !v->sign) return false;
    Line q=plus(u->order,v->order,k==MUL?ADD:SUB);
    E logs=binary(k==MUL?ADD:SUB,u->logs,v->logs);
    return set(u,k==MUL?mul(u->c,v->c):ratio(s,u->c,v->c),u->sign*v->sign,q,logs);
}
static bool sum(Local *s,Term *u,Term *v,int k)
{
    if(k==SUB){v->c=neg(v->c);v->sign=-v->sign;}
    if(isint(u->c,0)){*u=*v;return true;}
    if(isint(v->c,0)) return true;
    int d;
    if(!direction(s,plus(u->order,v->order,SUB),&d)) return false;
    if(!d) d=compare(v->logs,u->logs);
    if(d){ if(d>0) *u=*v;return true; }
    E c=add(u->c,v->c);
    if(isint(c,0)) return false; /* need another term */
    int sg=u->sign==v->sign?u->sign:cas_strict_sign(c);
    return set(u,c,sg,u->order,u->logs);
}
static bool raise_germ(Local *s,Term *u,E b)
{
    Line q;
    if(!u->sign || !affine(s,b,&q)) return false;
    if(isint(q.a,0)){
        if(u->sign<0 && den(q.b)!=1) return false;
        if(num(q.b)<-128 || num(q.b)>128) return false;
        int sg=u->sign<0 && num(q.b)%2?-1:1;
        return set(u,power(u->c,q.b),sg,scale(u->order,q.b),mul(u->logs,q.b));
    }
    if(!isint(u->order.a,0) || !isint(u->logs,0) || u->sign<0) return false;
    return set(u,power(u->c,b),1,scale(q,u->order.b),Z);
}
static bool read_germ(Local *s,E f,Term *u,int depth)
{
    tick();
    if(!depth || --s->work<0) return false;
    int k=op(f);
    if(k==NUM) return constant(u,f,sign(f));
    E a=left(f),b=right(f),d=degree(f,s->x,s->axis);
    if(d) return constant(u,O,1);
    if(s->axis==NEGATIVE){
        if(f==s->x) return constant(u,integer(-1),-1);
        E h=k==LOG?a:f;
        if(op(h)==ADD && ((isint(left(h),1) && right(h)==s->x) ||
           (isint(right(h),1) && left(h)==s->x)))
            return k==LOG?set(u,integer(-1),-1,line(Z),O):set(u,O,1,line(O),Z);
    }
    if(s->axis==EXPONENTIAL || s->axis==LINEAR){
        if(f==s->x) return set(u,O,1,line(O),Z);
        if(k==LOG && a==s->x) return set(u,integer(-1),-1,line(Z),O);
    }
    if(k==SUB && isint(a,1) && (d=degree(b,s->x,s->axis)))
        return set(u,d,1,line(O),Z);
    if(k==SUB && isint(b,1) && (d=degree(a,s->x,s->axis)))
        return set(u,neg(d),-1,line(O),Z);
    if(k==LOG && (d=degree(a,s->x,s->axis))) return set(u,neg(d),-1,line(O),Z);
    if(k==LOG && op(a)==SUB && isint(left(a),1) && degree(right(a),s->x,s->axis))
        return set(u,integer(-1),-1,line(Z),O);
    Tail t;
    if(tail(f,s->x,s->axis,&t)) return series(s,t,u,0,false);
    if(k==ADD || k==SUB){
        if(second(s,f,u)) return true;
        if(s->split || s->pole) return false;
    }
    if(k==SUB){
        if(tail(a,s->x,s->axis,&t)){
            if(difference(s,t,b,u)) return true;
            if(s->split || s->pole) return false;
        } else if(tail(b,s->x,s->axis,&t)){
            if(difference(s,t,a,u)){
                u->c=neg(u->c);u->sign=-u->sign;return true;
            }
            if(s->split || s->pole) return false;
        }
    }
    if((k<ADD || k>NEG) && k!=ABS && k!=SQRT) return false;
    if(!read_germ(s,a,u,depth-1)) return false;
    if(k==POW || k==SQRT) return raise_germ(s,u,k==SQRT?rat(1,2):b);
    if(k==NEG || k==ABS){
        if(k==ABS && !u->sign) return false;
        if(k==NEG || u->sign<0){u->c=neg(u->c);u->sign=-u->sign;}
        return true;
    }
    Term v;
    if(!read_germ(s,b,&v,depth-1)) return false;
    return k==ADD || k==SUB?sum(s,u,&v,k):product(s,u,&v,k);
}
static E evaluate(Local *s,E f)
{
    Term u;int d;
    if(!read_germ(s,f,&u,24)) return s->pole?node(DIVERGES,0,0):0;
    if(!s->used || !direction(s,u.order,&d)) return 0;
    if(!d) d=-sign(u.logs);
    if(d>0 || isint(u.c,0)) return Z;
    if(!d) return u.c;
    if(!u.sign) return 0;
    E inf=node(INF,0,0);
    return u.sign<0?neg(inf):inf;
}

enum { MAX_CUTS=10 };
typedef struct { E cut,below,at; } Boundary;
static E partition(E f,E x,int axis)
{
    Boundary ends[MAX_CUTS];
    int n=0;
    E p=0,lo=0,hi=0;
    for(int steps=0;steps<72;steps++){
        int start=mark();
        Local s={.x=x,.p=p,.lo=lo,.hi=hi,.work=110,.axis=axis};
        E y=evaluate(&s,f);
        p=s.p;
        if(s.split){
            hi=retain_expr(start,s.split);
            continue;
        }
        if(!y) return 0;
        if(lo && lo==hi){
            if(op(y)!=DIVERGES && depends(y,p)) y=subst(y,p,lo);
            ends[n-1].at=retain_expr(start,y);
            hi=0;
            continue;
        }
        y=retain_expr(start,y);
        if(!hi){
            while(n){
                Boundary e=ends[--n];
                if(e.at==e.below) y=piece(node(LE,p,e.cut),e.below,y);
                else if(e.at==y) y=piece(node(LT,p,e.cut),e.below,y);
                else y=piece(node(LT,p,e.cut),e.below,piece(node(EQ,p,e.cut),e.at,y));
            }
            return y;
        }
        if(n==MAX_CUTS || !p) return 0;
        ends[n++]=(Boundary){hi,y,0};
        lo=hi;
    }
    return 0;
}
/* Two independently variable orders in a single binary operation.
   Below the threshold the smaller order dominates, including the
   logarithmic case p=1. On the diagonal the dilation still matters. */
static E independent(E f,E x,int axis)
{
    int k=op(f);
    Tail a,b;
    if(k<ADD || k>DIV || !tail(left(f),x,axis,&a) || !tail(right(f),x,axis,&b) ||
       op(a.p)!=VAR || op(b.p)!=VAR || a.p==b.p) return 0;
    E p=a.p,q=b.p,inf=node(INF,0,0);
    E finite_pair=binary(k,endpoint_value(a,p),endpoint_value(b,q)),y=inf;
    if(k==DIV || k==SUB){
        E equal;
        if(k==DIV) equal=power(divide(a.d,b.d),sub(p,O));
        else {
            int m=a.first,n=b.first;
            E h=m<n?prefix(p,m,n):neg(prefix(p,n,m));
            if(a.d==b.d) equal=h;
            else {
                E sign=compare(a.d,b.d)<0?inf:neg(inf);
                equal=piece(node(LT,p,O),sign,add(h,unary(LOG,divide(b.d,a.d))));
            }
        }
        y=piece(node(LT,p,q),inf,piece(node(EQ,p,q),equal,k==DIV?Z:neg(inf)));
    }
    return piece(node(GT,p,O),piece(node(GT,q,O),finite_pair,k==DIV?Z:k==SUB?neg(inf):inf),y);
}

E cas_limit_order711(E f,E x,E at,int side)
{
    if(!contains_kind(f,FINITE_SUM) || contains_kind(f,IMAG)) return 0;
    int axis;
    if(side==-1 && isint(at,1)) axis=POS;
    else if(side==1 && isint(at,-1)) axis=NEGATIVE;
    else if(side==1 && isint(at,0)) axis=contains_kind(f,EXP)?EXPONENTIAL:LINEAR;
    else return 0;
    int saved=mark();
    E y=independent(f,x,axis);
    if(!y) y=partition(f,x,axis);
    if(y) return retain_expr(saved,y);
    rewind_pool(saved);return 0;
}
