/* A single complex unknown is two real coordinates. Retain norms as
   nonnegative auxiliary radii until their linear equations are known.
   In particular, squaring a negative radius must not create roots. */
#include "integrate.h"

extern E cas_exact_cx629(E);
extern int cas_polynomial_pair(E *,E *,int,E **,int);
extern bool cas_solve_value(E,CasRoot *);

typedef struct { E a,b; } Parts;
typedef struct {
    E x,u,v,r[2],arg[2],sq[2],guard[2];
    int nr,budget;
} Context;

static E zero(void){return integer(0);}
static E one(void){return integer(1);}
static bool nil(E a){return isint(a,0);}
static E square(E a){return power(a,integer(2));}
static E norm2(Parts z){return add(square(z.a),square(z.b));}
static E none(void){return fail("No solution");}
static E many(void){return fail("Infinite solutions");}
static E scalar_pair(Parts z)
{
    if(nil(z.b)) return z.a;
    E i=node(IMAG,0,0);
    bool sign=op(z.b)==NEG || (op(z.b)==NUM && num(z.b)<0);
    E w=sign?neg(z.b):z.b;
    E t=op(w)==NUM && num(w)==1?divide(i,integer(den(w))):mul(w,i);
    return sign?sub(z.a,t):add(z.a,t);
}
static Parts product(Parts a,Parts b)
{
    return (Parts){sub(mul(a.a,b.a),mul(a.b,b.b)),add(mul(a.a,b.b),mul(a.b,b.a))};
}
static bool quotient(Parts *z,Parts a,Parts b)
{
    E d=norm2(b);
    if(contains_kind(d,VAR) || !(numeric(d,0,0)>0)) return false;
    b.b=neg(b.b);
    Parts w=product(a,b);
    *z=(Parts){divide(w.a,d),divide(w.b,d)};
    return true;
}

/* Only scalar output and projections use the following reductions.
   Solver equations retain their original branches, including log(exp z).
   The sign of each coordinate is certified without rounded comparisons. */
static E positive_part(E t)
{
    if(op(t)==COSH) return t;
    int s=cas_strict_sign(op(t)==SINH || op(t)==TANH?left(t):t);
    return s<0?neg(t):s>0?t:unary(ABS,t);
}
/* The exact unit-circle inputs often arrive as sqrt(k)/d. Squaring
   that short quotient first preserves a rational radius and phase. */
static E leg_square(E t)
{
    E a=left(t),b=right(t);
    if(op(t)==NEG) { t=a;a=left(t);b=right(t); }
    if(op(t)==DIV && op(a)==SQRT && op(left(a))==NUM && op(b)==NUM)
        return divide(left(a),square(b));
    if(op(t)==MUL && op(b)==SQRT && op(left(b))==NUM && op(a)==NUM)
        return mul(square(a),left(b));
    return square(t);
}
static E radius(Parts p)
{
    if(nil(p.a)) return positive_part(p.b);
    if(nil(p.b)) return positive_part(p.a);
    if(contains_kind(p.a,PI) && contains_kind(p.b,PI)) {
        E a=cas_pi_turns(p.a),b=cas_pi_turns(p.b);
        if(op(a)==NUM && op(b)==NUM) {
            E d=add(square(a),square(b));
            if(op(d)==NUM) return mul(unary(SQRT,d),cas_pi());
        }
    }
    return unary(SQRT,add(leg_square(p.a),leg_square(p.b)));
}
static E pi_fraction(int n,int d)
{
    if(!n) return zero();
    E v=divide(cas_scale(n<0?-n:n,cas_pi()),integer(d));
    return n<0?neg(v):v;
}
static bool principal(Parts *z,Parts p)
{
    int a=cas_strict_sign(p.a),b=cas_strict_sign(p.b);
    if((!a && !nil(p.a)) || (!b && !nil(p.b)) || (!a && !b)) return false;
    E phase;
    if(!b) phase=a<0?cas_pi():zero();
    else if(!a) phase=pi_fraction(b,2);
    else {
        E x=a<0?neg(p.a):p.a,y=b<0?neg(p.b):p.b;
        E u=leg_square(x),v=leg_square(y);
        int n=x==y?3:0;
        if(op(u)==NUM && op(v)==NUM) {
            if(cas_scale(3,u)==v) n=4;
            if(cas_scale(3,v)==u) n=2;
        }
        if(n) {
            if(a<0) n=12-n;
            int d=n%3?2:3;
            phase=pi_fraction(b*n/d,12/d);
        } else {
            phase=unary(ATAN,divide(y,x));
            if(a<0) phase=sub(cas_pi(),phase);
            if(b<0) phase=neg(phase);
        }
    }
    E mag=radius(p);
    E r=op(mag)==SQRT?divide(unary(LOG,left(mag)),integer(2)):unary(LOG,mag);
    *z=(Parts){r,phase};
    return true;
}
static bool split(Context *,E,Parts *,int);
static bool elementary(Context *s,E f,Parts *z,int depth)
{
    int k=op(f);
    E a=left(f);
    Parts p;
    if(!split(s,a,&p,depth+1)) return false;
    if(k==LOG) return principal(z,p);
    if(k==EXP) {
        E r=unary(EXP,p.a);
        *z=(Parts){mul(r,unary(COS,p.b)),mul(r,unary(SIN,p.b))};
        return true;
    }
    if(!nil(p.a)) return false;
    E b=p.b;
    if(k==SIN || k==TAN || k==SINH || k==TANH)
        *z=(Parts){zero(),unary(k==SIN?SINH:k==TAN?TANH:k==SINH?SIN:TAN,b)};
    else *z=(Parts){unary(k==COS?COSH:COS,b),zero()};
    return true;
}
static bool split(Context *s,E f,Parts *z,int depth)
{
    tick();
    if(depth>24 || --s->budget<0 || scratch_available()<1024) return false;
    if(f==s->x){*z=(Parts){s->u,s->v};return true;}
    int k=op(f);
    if(k==IMAG){*z=(Parts){zero(),one()};return true;}
    if(k==NUM || k==REAL || k==WIDE || k==BIGLIT || k==PI || k==EULER || k==EULERG){
        *z=(Parts){f,zero()};return true;
    }
    if(k==VAR || k==INF) return false;
    E a=left(f),b=right(f);
    if((s->x || k!=ABS) && !contains_kind(f,VAR) && !contains_kind(f,IMAG) && isfinite(numeric(f,0,0))){
        *z=(Parts){f,zero()};return true;
    }
    if(!s->x) {
        if(k==ABS && op(a)==SQRT) {
            Parts t;
            if(!split(s,left(a),&t,depth+1)) return false;
            *z=(Parts){unary(SQRT,radius(t)),zero()};
            return true;
        }
        if((k==LOG || k==ABS) && op(a)==EXP) {
            Parts t;
            if(!split(s,left(a),&t,depth+1)) return false;
            if(k==ABS) { *z=(Parts){unary(EXP,t.a),zero()}; return true; }
            E turn=cas_pi_turns(t.b);
            if(op(turn)!=NUM) return false;
            int64_t d=den(turn),n=num(turn)%(2*d);
            if(n<=-d) n+=2*d;
            if(n>d) n-=2*d;
            *z=(Parts){t.a,pi_fraction(n,d)};
            return true;
        }
        if(k==LOG || k==EXP || k==SIN || k==COS || k==TAN ||
           k==SINH || k==COSH || k==TANH)
            return elementary(s,f,z,depth);
    }
    if((k<ADD || k>NEG) && k!=CONJ_FN && k!=RE_FN && k!=IM_FN && k!=ABS && k!=SQRT)
        return false;
    Parts p,q;
    bool squared=k==POW && op(a)==ABS && cas_exact_den(b)==1 && num(b)>0 && !(num(b)%2);
    if(!split(s,squared?left(a):a,&p,depth+1)) return false;
    if(k==NEG){*z=(Parts){neg(p.a),neg(p.b)};return true;}
    if(k==CONJ_FN){*z=(Parts){p.a,neg(p.b)};return true;}
    if(k==RE_FN || k==IM_FN){*z=(Parts){k==RE_FN?p.a:p.b,zero()};return true;}
    if(k==ABS || squared){
        if(!s->x && k==ABS) { *z=(Parts){radius(p),zero()};return true; }
        E d=norm2(p);
        if(squared) d=power(d,integer(num(b)/2));
        else if(!contains_kind(d,VAR)) d=unary(SQRT,d);
        else {
            if(!s->x) return false;
            int j=0;
            while(j<s->nr && s->arg[j]!=a) j++;
            if(j==2) return false;
            if(j==s->nr){
                s->nr++;
                s->arg[j]=a;s->sq[j]=d;s->r[j]=var(j?'s':'r');
            }
            d=s->r[j];
        }
        *z=(Parts){d,zero()};return true;
    }
    if(k==SQRT){
        if(contains_kind(f,VAR)) return false;
        int sign=cas_strict_sign(p.b);
        if(!sign && !nil(p.b)) return false;
        E d=unary(SQRT,norm2(p));
        E r=unary(SQRT,mul(rat(1,2),add(d,p.a)));
        E i=unary(SQRT,mul(rat(1,2),sub(d,p.a)));
        *z=(Parts){r,sign<0?neg(i):i};return true;
    }
    if(k==POW){
        if(cas_exact_den(b)!=1 || num(b)<-16 || num(b)>16) return false;
        int n=num(b);
        Parts val={one(),zero()};
        if(n<0){if(!quotient(&p,val,p)) return false;n=-n;}
        while(n){
            if(n&1) val=product(val,p);
            if((n/=2)) p=product(p,p);
        }
        *z=val;return true;
    }
    if(!split(s,b,&q,depth+1)) return false;
    if(!s->x && k==DIV && nil(q.b) && cas_strict_sign(q.a)) {
        *z=(Parts){divide(p.a,q.a),divide(p.b,q.a)}; return true;
    }
    if(k==DIV) return quotient(z,p,q);
    if(k==MUL) *z=product(p,q);
    else *z=(Parts){binary(k,p.a,q.a),binary(k,p.b,q.b)};
    return true;
}

/* A single final scalar may have a principal complex value even when
   there is no explicit i in the input (for example ln(-1)). Do not
   introduce that branch in real integration, limits or csolve itself. */
E cas_scalar713(E f)
{
    int k=op(f);
    if(k<ADD || k>ABS) return f;
    if(k!=LOG && k!=ABS && k!=SIN && k!=COS && k!=TAN &&
       k!=SINH && k!=COSH && k!=TANH &&
       (k>NEG || (!contains_kind(f,LOG) && !contains_kind(f,ABS)))) return f;
    if(!contains_kind(f,IMAG) && !contains_kind(f,LOG) && !(k==ABS && contains_kind(f,PI))) return f;
    if(contains_kind(f,VAR) || contains_kind(f,REAL) || contains_kind(f,INF) || contains_kind(f,LIST) ||
       contains_kind(f,PIECE)) return f;
    CasCheckpoint save=cas_checkpoint();
    Context s={.budget=72};
    Parts p;
    E y=0;
    if(split(&s,f,&p,0)) {
        E t=cas_pi_turns(p.b);
        if(op(t)==NUM && num(t) && num(t)!=INT32_MIN && den(t)>1) {
            E phase=divide(mul(node(IMAG,0,0),cas_scale(num(t)<0?-num(t):num(t),cas_pi())),
                           integer(den(t)));
            y=num(t)<0?sub(p.a,phase):add(p.a,phase);
        } else y=scalar_pair(p);
    }
    scratch_release(save.mem);
    if(y && y!=f && !contains_kind(y,REAL)) return retain_expr(save.pool,y);
    rewind_pool(save.pool);
    return f;
}

E cas_part79(int k,E a)
{
    int op_a=op(a);
    /* Real odd-denominator powers are already reduced by power().
       The other rational powers of -1 use the principal argument. */
    if(op_a==POW && isint(left(a),-1) && op(right(a))==NUM && !(den(right(a))%2)){
        E angle=mul(cas_pi(),right(a));
        if(k==RE_FN || k==IM_FN) return unary(k==RE_FN?COS:SIN,angle);
        return power(integer(-1),neg(right(a)));
    }
    if(op_a==RE_FN || op_a==IM_FN || op_a==ABS) return k==IM_FN?zero():a;
    if(op_a==CONJ_FN){
        if(k==CONJ_FN) return left(a);
        E t=cas_part79(k,left(a));
        return k==IM_FN?neg(t):t;
    }
    if(contains_kind(a,VAR)) return node(k,a,0);
    CasCheckpoint save=cas_checkpoint();
    Context s={.budget=100};
    Parts p;
    E y=0;
    if(split(&s,cas_exact_cx629(a),&p,0))
        y=k==RE_FN?p.a:k==IM_FN?p.b:scalar_pair((Parts){p.a,neg(p.b)});
    scratch_release(save.mem);
    if(y) return retain_expr(save.pool,y);
    rewind_pool(save.pool);
    return node(k,a,0);
}

/* A single residual quadratic can have a real point, a curve, or no
   real points. The complex algebraic dimension cannot distinguish
   these three cases. Coefficients are [u²,uv,v²,u,v,1]. */
typedef struct { E t[6]; } Conic;
static bool conic(E f,E u,E v,Conic *p)
{
    int base=scratch_mark(),d=polynomial_order(f,u);
    if(d<0 || d>2) return false;
    E *a=cas_dense_poly(f,u,&d);
    for(int i=0;i<6;i++) p->t[i]=zero();
    for(int i=0;i<=d;i++){
        int m=polynomial_order(a[i],v);
        if(m<0 || i+m>2) return false;
        E *c=cas_dense_poly(a[i],v,&m);
        for(int j=0;j<=m;j++){
            if(op(c[j])!=NUM) return false;
            p->t[i+j==2?j:i+j?3+j:5]=c[j];
        }
    }
    scratch_release(base);
    return true;
}
static int first(const Conic *q)
{
    int i=0;
    while(i<6 && nil(q->t[i])) i++;
    return i;
}
static bool proportional(const Conic *p,const Conic *q,int i)
{
    for(int j=i+1;j<6;j++){
        E a=mul(p->t[j],q->t[i]),b=mul(q->t[j],p->t[i]);
        if(op(a)!=NUM || op(b)!=NUM || a!=b) return false;
    }
    return true;
}
static E at2(E f,const Context *s,E u,E v)
{
    return subst(subst(f,s->u,u),s->v,v);
}
static int allowed(const Context *s,E u,E v)
{
    for(int i=0;i<s->nr;i++) if(s->guard[i]){
        E y=at2(s->guard[i],s,u,v);
        if(nil(y)) continue;
        int t=cas_strict_sign(y);
        if(!t) return 0;
        if(t<0) return -1;
    }
    return 1;
}
static E singleton(const Context *s,E u,E v)
{
    int ok=allowed(s,u,v);
    if(!ok) return 0;
    return ok<0?none():cons(scalar_pair((Parts){u,v}),0);
}
/* Test the sign on a branch with no common zero of the norm and
   its proposed affine value. Such a zero would also be a stationary
   point of the squared equation, impossible on a smooth conic. */
static E branch(const Context *s,E u,E v)
{
    int ok=allowed(s,u,v);
    return !ok?0:ok<0?none():many();
}
/* On a surviving line a radius may be positive on one half only.
   Intersect its affine inequalities before deciding the dimension. */
static E line(const Context *s,const Conic *p,E other)
{
    const E *q=p->t;
    E t=var('t'),u=t,v=t;
    if(!nil(q[3])) u=divide(neg(add(mul(q[4],t),q[5])),q[3]);
    else v=divide(neg(q[5]),q[4]);
    if(other){
        E g=at2(other,s,u,v);
        int d=polynomial_order(g,t);
        if(d<0 || d>8) return 0;
        int base=scratch_mark();
        E c=cas_dense_poly(g,t,&d)[0];
        scratch_release(base);
        if(d) return 0; /* a finite intersection goes to the pair solver */
        if(op(c)!=NUM) return 0;
        if(!nil(c)) return none();
    }
    E lo=0,hi=0;
    for(int i=0;i<s->nr;i++){
        E g=at2(s->guard[i],s,u,v);
        E a=diff(g,t),b=subst(g,t,zero());
        if(op(a)!=NUM || op(b)!=NUM) return 0;
        if(nil(a)){
            if(num(b)<0) return none();
            continue;
        }
        E x=divide(neg(b),a);
        if(op(x)!=NUM) return 0;
        E *bound=num(a)>0?&lo:&hi;
        if(!*bound) *bound=x;
        else {
            E delta=sub(x,*bound);
            if(op(delta)!=NUM) return 0;
            if((num(delta)>0)==(num(a)>0)) *bound=x;
        }
    }
    if(lo && hi){
        E diff=sub(hi,lo);
        if(op(diff)!=NUM) return 0;
        if(num(diff)<0) return none();
        if(nil(diff)) return singleton(s,subst(u,t,lo),subst(v,t,lo));
    }
    return many();
}
static E single(const Context *s,const Conic *p)
{
    const E *q=p->t;
    int i=first(p);
    if(i==5) return none();
    if(i==6) return many();
    if(i>=3) return line(s,p,0);
    E a=q[0],b=q[1],c=q[2],d=q[3],e=q[4],f=q[5];
    E det=sub(cas_scale(4,mul(a,c)),square(b));
    if(op(det)!=NUM) return 0;
    if(num(det)<0) return many();
    if(num(det)>0){
        E u=divide(sub(mul(b,e),cas_scale(2,mul(c,d))),det);
        E v=divide(sub(mul(b,d),cas_scale(2,mul(a,e))),det);
        E h=add(cas_scale(2,f),add(mul(d,u),mul(e,v)));
        if(op(h)!=NUM) return 0;
        if(nil(h)) return singleton(s,u,v);
        if((num(h)>0)==(num(a)>0)) return none();
        return branch(s,u,v);
    }
    bool swap=nil(a);
    if(swap){a=c;d=q[4];e=q[3];}
    E k=cas_scale(2,sub(cas_scale(2,mul(a,e)),mul(b,d)));
    E disc=sub(square(d),cas_scale(4,mul(a,f)));
    if(op(k)!=NUM || op(disc)!=NUM) return 0;
    if(!nil(k)){
        E v=divide(disc,k),u=divide(neg(add(mul(b,v),d)),cas_scale(2,a));
        return swap?branch(s,v,u):branch(s,u,v);
    }
    if(num(disc)<0) return none();
    if(!s->nr) return many();
    /* Parallel lines, possibly coincident. The radius can vary on
       a repeated line, in which case a whole ray survives. */
    if(s->nr!=1) return 0;
    E t=swap?s->u:s->v;
    for(int j=0;j<2;j++){
        E root=unary(SQRT,disc);
        E u=divide(sub(j?root:neg(root),add(mul(b,t),d)),cas_scale(2,a));
        E g=at2(s->guard[0],s,swap?t:u,swap?u:t);
        E slope=diff(g,t);
        if(op(slope)!=NUM) return 0;
        if(!nil(slope)) return many();
        g=subst(g,t,zero());
        if(nil(g) || cas_strict_sign(g)>0) return many();
        if(!cas_strict_sign(g)) return 0;
    }
    return none();
}

/* The existing polynomial solver works over the algebraic closure.
   A non-real coordinate cannot be the real or imaginary part of z.
   A tiny unresolved imaginary component is not rounded to zero. */
static int real_coordinate(E v)
{
    if(isfinite(numeric(v,0,0))) return 1;
    CasRoot w;
    if(!cas_solve_value(v,&w)) return 0;
    if(fabs(w.y)>1e-10*fabs(w.x)) return -1;
    return 0;
}
static E points(const Context *s,E *f)
{
    E vars[]={s->u,s->v},*rows;
    int count=cas_polynomial_pair(f,vars,2,&rows,2);
    if(!count) return 0;
    E result=0;
    for(int i=count-1;i>=0;i--){
        E u=rows[2*i],v=rows[2*i+1];
        int a=real_coordinate(u),b=real_coordinate(v);
        if(a<0 || b<0) continue;
        if(!a || !b) return 0;
        int ok=allowed(s,u,v);
        if(!ok) return 0;
        if(ok>0) result=cons(scalar_pair((Parts){u,v}),result);
    }
    return result?result:none();
}

/* Triangle and reverse triangle inequalities are sharp for a pair
   of equally scaled distances. The equality case is a segment or a
   ray, and the coincident-focus case reduces to a circle. */
static E distances(const Context *s,E a,E m)
{
    if(op(a)!=NUM || op(m)!=NUM || nil(m)) return 0;
    Conic p[2];
    E x[2],y[2];
    for(int j=0;j<2;j++){
        if(!conic(s->sq[j],s->u,s->v,p+j)) return 0;
        E *q=p[j].t;
        if(num(q[0])<=0 || !nil(q[1]) || q[2]!=q[0]) return 0;
        E r=add(square(q[3]),square(q[4]));
        if(op(r)!=NUM || r!=cas_scale(4,mul(q[0],q[5]))) return 0;
        x[j]=divide(neg(q[3]),cas_scale(2,q[0]));
        y[j]=divide(neg(q[4]),cas_scale(2,q[0]));
    }
    E scale=p[0].t[0];
    if(mul(square(m),p[1].t[0])!=scale) return 0;
    E d=add(square(sub(x[0],x[1])),square(sub(y[0],y[1])));
    E gap=sub(square(a),mul(scale,d));
    if(op(gap)!=NUM) return 0;
    if(num(m)>0) return num(gap)<=0?many():none();
    if(num(a)<0 || num(gap)<0) return none();
    if(nil(a) && nil(d)) return cons(scalar_pair((Parts){x[0],y[0]}),0);
    return many();
}

/* Eliminate one or two radii by constant pivots only. Expressions
   involving a product of radii or a variable pivot stay undecided. */
static bool eliminate(Context *s,E *f)
{
    if(!s->nr) return true;
    E row[2][2];
    for(int i=0;i<2;i++) for(int j=0;j<s->nr;j++){
        E r=s->r[j];
        if(polynomial_order(f[i],r)>1) return false;
        E a=diff(f[i],r);
        if(op(a)!=NUM) return false;
        row[i][j]=a;
        f[i]=subst(f[i],r,zero());
    }
    if(nil(row[0][0])){
        if(nil(row[1][0])) return false;
        for(int j=0;j<s->nr;j++){
            E tmp=row[0][j];row[0][j]=row[1][j];row[1][j]=tmp;
        }
        E tmp=f[0];f[0]=f[1];f[1]=tmp;
    }
    E a=divide(neg(f[0]),row[0][0]);
    E b=add(f[1],mul(a,row[1][0]));
    if(s->nr==2){
        E m=divide(neg(row[0][1]),row[0][0]);
        E d=add(row[1][1],mul(m,row[1][0]));
        if(op(m)!=NUM || op(d)!=NUM) return false;
        if(nil(d)){
            /* |A|=m|B|. With a negative ratio both must vanish. */
            if(nil(b)){
                E y=distances(s,a,m);
                if(y){f[0]=y;f[1]=0;return true;}
            }
            if(!nil(a) || nil(m)) return false;
            if(num(m)>0){
                f[0]=sub(s->sq[0],mul(square(m),s->sq[1]));
                f[1]=b;
            } else {
                if(!nil(b)) return false;
                f[0]=s->sq[0];f[1]=s->sq[1];
            }
            s->nr=0;
            return true;
        }
        b=divide(neg(b),d);
        a=add(a,mul(m,b));
        f[1]=sub(s->sq[1],square(b));
    } else f[1]=b;
    f[0]=sub(s->sq[0],square(a));
    int n=0;
    for(int i=0;i<s->nr;i++){
        E y=i?b:a;
        if(contains_kind(y,VAR)){
            Conic g;
            if(!conic(y,s->u,s->v,&g) || first(&g)<3) return false;
            s->guard[n++]=y;
        } else if(!nil(y)){
            int sign=cas_strict_sign(y);
            if(sign<0) none();
            if(!sign) return false;
        }
    }
    s->nr=n;
    return true;
}

/* z^p = ±conj(z)^q. If p!=q a nonzero solution has unit
   modulus, so the remaining equation is z^(p+q)=±1. */
static E unit_roots(E f,E x)
{
    if(op(f)!=SUB && op(f)!=ADD) return 0;
    E items[]={left(f),right(f)};
    int degree[2]={1,1};
    bool conjugate[2]={false,false},negative=op(f)==ADD;
    for(int j=0;j<2;j++){
        E a=items[j];
        if(op(a)==NEG){negative=!negative;a=left(a);}
        if(op(a)==CONJ_FN){conjugate[j]=true;a=left(a);}
        if(op(a)==POW && cas_exact_den(right(a))==1){
            degree[j]=num(right(a));
            if(degree[j]<1 || degree[j]>32) return 0;
            a=left(a);
        }
        if(op(a)==CONJ_FN){conjugate[j]=!conjugate[j];a=left(a);}
        if(a!=x) return 0;
    }
    if(conjugate[0]==conjugate[1]) return 0;
    if(degree[0]==degree[1]) return many();
    int n=degree[0]+degree[1];
    E *values=scratch(n*sizeof(E));
    extern bool cas_power_fibre(E,int,E *);
    if(!cas_power_fibre(integer(negative?-1:1),n,values)) return 0;
    return cons(zero(),list(values,n));
}

/* Affine equations with rational slopes need no polynomial projection,
   even when the right hand sides contain radicals or pi. */
static E affine(const Context *s,E *f)
{
    E a[2],b[2],c[2];
    for(int i=0;i<2;i++){
        if(polynomial_order(f[i],s->u)>1 || polynomial_order(f[i],s->v)>1) return 0;
        a[i]=diff(f[i],s->u);b[i]=diff(f[i],s->v);
        if(op(a[i])!=NUM || op(b[i])!=NUM) return 0;
        c[i]=neg(at2(f[i],s,zero(),zero()));
    }
    E det=sub(mul(a[0],b[1]),mul(a[1],b[0]));
    if(nil(det) || op(det)!=NUM) return 0;
    E u=divide(sub(mul(c[0],b[1]),mul(c[1],b[0])),det);
    E v=divide(sub(mul(a[0],c[1]),mul(a[1],c[0])),det);
    return singleton(s,u,v);
}

static E solve_parts(Context *s,E expression)
{
    Parts z;
    E roots=unit_roots(expression,s->x);
    if(roots) return roots;
    /* A nonzero constant over a denominator cannot equal a finite
       value at a pole. Clearing this denominator adds no candidate. */
    if(op(expression)==SUB || op(expression)==ADD){
        for(int j=0;j<2;j++){
            E q=j?right(expression):left(expression);
            E t=j?left(expression):right(expression);
            if(op(q)!=DIV || !depends(right(q),s->x) || depends(left(q),s->x)) continue;
            Parts w;
            if(!split(s,left(q),&w,0) || cas_strict_sign(norm2(w))!=1) return 0;
            expression=binary(op(expression),left(q),mul(t,right(q)));
            break;
        }
    }
    if(op(expression)==POW && op(left(expression))==ABS &&
       cas_exact_den(right(expression))==1 && num(right(expression))>0) expression=left(expression);
    if(op(expression)==ABS) expression=left(expression);
    if(!split(s,expression,&z,0)) return 0;
    E f[]={z.a,z.b};
    if(!eliminate(s,f)) return 0;
    if(!f[1]) return f[0];
    E direct=affine(s,f);
    if(direct) return direct;
    Conic p[2];
    int lead[2];
    for(int i=0;i<2;i++){
        int base=scratch_mark();
        bool small=conic(f[i],s->u,s->v,p+i);
        scratch_release(base);
        lead[i]=small?first(p+i):-1;
        if(lead[i]==5) return none();
        if(lead[i]<0){
            int d=polynomial_order(f[i],s->u),e=polynomial_order(f[i],s->v);
            if(d<0 || e<0 || d>8 || e>8) return 0;
        }
    }
    if(lead[0]==6 || lead[1]==6 || (lead[0]>=0 && lead[0]==lead[1] &&
       proportional(p,p+1,lead[0]))){
        int j=lead[0]==6?1:0;
        if(lead[j]<0 || (s->nr>1 && (lead[j]<3 || lead[j]==6))) return 0;
        return single(s,p+j);
    }
    for(int j=0;j<2;j++) if(lead[j]==3 || lead[j]==4){
        E y=line(s,p+j,f[1-j]);
        if(y) return y;
        break;
    }
    return points(s,f);
}

E cas_csolve_parts79(E f,E x)
{
    if(op(x)!=VAR || (!contains_kind(f,CONJ_FN) && !contains_kind(f,RE_FN) &&
       !contains_kind(f,IM_FN) && !contains_kind(f,ABS))) return 0;
    CasCheckpoint save=cas_checkpoint();
    Context s={.x=x,.u=var('u'),.v=var('v'),.budget=180};
    E y=solve_parts(&s,f);
    scratch_release(save.mem);
    if(y) return retain_expr(save.pool,y);
    rewind_pool(save.pool);
    return 0;
}
