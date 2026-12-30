/* Rational differentials in one fractional linear generator. On each
   real interval use the principal even root or the signed odd root.
   All coefficient identities and cancellation tests are exact. */
#include "qfield.h"

typedef struct {
    E x,u,t,X,T,Y;
    int n;
    bool mixed,transcendental;
    QFrac base;
} Field;

static bool exact(E a) { return op(a)==NUM; }
static bool zero(E a) { return isint(a,0); }
static E one(void) { return integer(1); }
static E exponent(E f)
{
    if(op(f)==SQRT) return rat(1,2);
    return op(f)==POW && exact(right(f)) ? right(f) : 0;
}

/* Flatten nested powers only when signs and the real domain survive.
   In particular sqrt(y^2) is not y on the negative half-line. */
static E radix(E f,E *power_out)
{
    E p=exponent(f),u=left(f),q;
    while((q=exponent(u))) {
        if(!(den(p)&1) && !(num(q)&1)) return 0;
        E r=mul(p,q);
        if(!exact(r) || ((den(r)&1) && (!(den(p)&1) || !(den(q)&1)))) return 0;
        p=r;
        u=left(u);
    }
    *power_out=p;
    return u;
}

/* Verify perfect powers with bounded integer arithmetic. */
static int perfect_root(int a,int n)
{
    if(a==1 || n==1) return a;
    int lo=2,hi=a<46340?a:46340;
    while(lo<=hi) {
        int m=(lo+hi)/2,v=1,j=0;
        while(j<n && v<=a/m) { v*=m; j++; }
        if(j<n) hi=m-1;
        else if(v<a) lo=m+1;
        else return m;
    }
    return 0;
}

/* v^sign = w*u, w rational. */
static E ratio(E v,const Field *s,int *sign)
{
    if(v==s->u) return one();
    QFrac q,r;
    if(!qf_read(v,s->x,&q) || q.p.d>1 || q.q.d>1) return 0;
    if(!qf_op(&r,DIV,&q,&s->base) || r.p.d || r.q.d) {
        if(!qf_op(&r,MUL,&q,&s->base) || r.p.d || r.q.d) return 0;
        *sign=-1;
    }
    E w=r.p.c[0];
    if(zero(w)) return 0;
    return *sign<0 ? divide(one(),w) : w;
}

static E root(E w,int d)
{
    if(!w || !exact(w)) return 0;
    bool minus=num(w)<0;
    if(minus && !(d&1)) return 0;
    if(minus) w=neg(w);
    if(!exact(w) || zero(w)) return 0;
    int a=perfect_root(num(w),d),b=perfect_root(den(w),d);
    return a && b ? rat(minus?-a:a,b) : 0;
}

/* A rescaling of u must preserve all previous roots. For w = z^g
   and g=gcd(n,m), choose n*k = g mod m. Then u'=z^(n*k)*u keeps
   u/u' an n-th power and makes v^sign/u' an m-th power, including
   the sign constraint when one of the denominators is even. */
static bool join(Field *s,E v,int m)
{
    if(!s->u) {
        s->u=v; s->n=m;
        if(!qf_read(v,s->x,&s->base)) return false;
        if(s->mixed && m==2 && s->base.p.d==2 && !s->base.q.d) return true;
        return s->base.p.d<=1 && s->base.q.d<=1 && (s->base.p.d || s->base.q.d);
    }
    if(s->base.p.d==2) return m==2 && v==s->u;
    int n=s->n,g=n,b=m,sign=1;
    while(b) { int r=g%b; g=b; b=r; }
    s->n=n/g*m;
    if(s->n>ROOT_DEG) return false;
    E w=ratio(v,s,&sign);
    if(!w || !exact(w)) return false;
    if(root(w,m)) return true;
    if(!root(w,n)) {
        E z=root(w,g);
        if(!z) return false;
        int k=1;
        while((n*k-g)%m) k++;
        if(2*k>m/g) k-=m/g;
        w=power(z,integer(n*k));
    }
    if(!exact(w) || !qp_scale(&s->base.p,w)) return false;
    s->u=qf_expr(&s->base,s->x);
    return true;
}

static bool scan(E f,Field *s,int depth)
{
    tick();
    if(f==s->x || exact(f)) return true;
    if(depth>16) return false;
    E p=exponent(f);
    if(p && den(p)>1) {
        E v=radix(f,&p);
        return v && den(p)<=ROOT_DEG && num(p)>=-ROOT_DEG && num(p)<=ROOT_DEG &&
               join(s,v,den(p));
    }
    int k=op(f);
    if(s->mixed && k>=SIN && k<=LOG) {
        s->transcendental=true;
        return scan(left(f),s,depth+1);
    }
    if(k<ADD || k>NEG || (k==POW && (!p || num(p)<-ROOT_DEG || num(p)>ROOT_DEG))) return false;
    return scan(left(f),s,depth+1) && (!right(f) || scan(right(f),s,depth+1));
}

/* Cancel rational expressions inside transformed function arguments,
   e.g. x+sqrt(x^2+1) when this is the Euler parameter itself. */
static E normal(E f,E t)
{
    if(f==t || exact(f)) return f;
    int saved=mark();
    QFrac q;
    if(qf_read(f,t,&q) && q.p.d<=8 && q.q.d<=8) return qf_expr(&q,t);
    rewind_pool(saved);
    return f;
}

static E convert(E f,const Field *s)
{
    tick();
    if(f==s->u) return s->T;
    if(f==s->x) return s->X;
    if(exact(f)) return f;
    E p=exponent(f);
    if(p && den(p)>1) {
        E v=radix(f,&p);
        int sign=1;
        E c=root(ratio(v,s,&sign),den(p));
        if(!c) return 0;
        int k=sign*num(p)*(s->n/den(p));
        if(k< -ROOT_DEG || k>ROOT_DEG) return 0;
        c=power(c,integer(sign*num(p)));
        return exact(c) ? mul(c,cas_pow_int(s->Y,k)) : 0;
    }
    E a=convert(left(f),s),b=right(f);
    if(!a || (b && !(b=convert(b,s)))) return 0;
    if(s->mixed) {
        int k=op(f);
        if(k>=SIN && k<=LOG) {
            a=normal(a,s->t);
            if(k==LOG && exact(a) && num(a)<=0) return 0;
            return unary(k,a);
        }
        if((k==DIV && zero(b)) || (k==POW && zero(a) && num(b)<0)) return 0;
        return b ? binary(k,a,b) : neg(a);
    }
    /* Delay division until the rational parser checks the denominator. */
    return node(op(f),a,b);
}

static E primitive(const QFrac *p,E t)
{
    E g=qf_expr(p,t),a=0;
    if(p->p.d<=8 && p->q.d<=8) a=risch_base(g,t);
    if(!a) a=tower_search(g,t);
    return a;
}

/* For affine u the Jacobian is k*t^(n-1). Divide the shifted numerator
   directly, so only the proper fraction needs to fit the degree bound. */
static E affine(QFrac *r,int n,E k,E t)
{
    E a[2*ROOT_DEG],sum=integer(0),high=sum;
    int d=r->p.d+n-1,m=r->q.d;
    if(!qp_scale(&r->p,k)) return 0;
    for(int i=0;i<=d;i++) a[i]=i<n-1 ? integer(0) : r->p.c[i-n+1];
    for(int i=d;i>=m;i--) if(!zero(a[i])) {
        E j=integer(i-m+1),c=divide(a[i],j);
        if(!exact(c)) return 0;
        E *part=i>=ROOT_DEG ? &high : &sum;
        *part=add(*part,mul(c,power(t,j)));
        for(int l=0;l<m;l++) {
            E *v=&a[i-m+l];
            if(!exact(*v=sub(*v,mul(a[i],r->q.c[l])))) return 0;
        }
    }
    sum=add(high,sum);
    if(!m) return sum;
    r->p.d=d<m?d:m-1;
    for(int i=0;i<=r->p.d;i++) r->p.c[i]=a[i];
    while(r->p.d && zero(r->p.c[r->p.d])) r->p.d--;
    E y=primitive(r,t);
    return y ? add(sum,y) : 0;
}

/* Hermite reduction specialized to the inverse Mobius map. Find
   B = P/Q mod H by extended Euclid and K=(P-BQ)/H. Since
   x+d/c = det/(c*H), we have
   (P/Q) dx = d((x+d/c)B) - (det/c)(B'Q+KH')/(HQ) dt.
   This avoids constructing H^2*Q and solving a much larger system. */
static E mobius(const QFrac *g,const QPoly *H,E t,E shift,E scale)
{
    QPoly *v=scratch_try(9*sizeof *v);
    if(!v) return 0;
    QPoly *a=v,*b=a+1,*u=b+1,*w=u+1,*q=w+1,*z=q+1,*B=z+1,*K=B+1;
    QPoly *Q=K+1;
    *Q=g->q;
    int m=0;
    while(Q->d>=H->d && qp_div(Q,Q,H)) m++;
    if(H->d+Q->d>ROOT_DEG || (m && zero(H->c[0]))) return 0;
    *a=*H; *b=*Q;
    qp_set(u,integer(0)); qp_set(w,one());
    while(b->d) {
        if(!qp_divrem(a,b,q) || qp_zero(a) || !qp_mul(z,q,w) ||
           !qp_addmul(u,z,0,integer(-1))) return 0;
        QPoly *p=a; a=b; b=p;
        p=u; u=w; w=p;
    }
    QFrac r;
    r.p=g->p;
    if(!qp_scale(w,divide(one(),b->c[0])) || !qp_mul(&r.q,H,Q)) return 0;
    E y0=0;
    for(int j=m;j>=0;j--) {
        *a=r.p;
        if(!qp_divrem(a,H,NULL) || !qp_mul(B,w,a) || !qp_divrem(B,H,NULL) ||
           !qp_mul(z,B,Q) || !qp_addmul(&r.p,z,0,integer(-1)) || !qp_div(K,&r.p,H)) return 0;
        if(j==m) {
            if(qp_zero(B) || !qp_scale(B,rat(1,m+1)) || !qp_deriv(u,B) ||
               !qp_deriv(b,H) || !qp_mul(&r.p,u,Q) || !qp_mul(z,b,K) ||
               !qp_addmul(&r.p,z,0,one())) return 0;
            y0=qp_expr(B,t);
        } else {
            /* For each remaining H^(j+2), subtract d(Z/H^(j+1))
               with Z=t*B/(a*n*(j+1)). Use t*H'=n*(H-a) to reduce
               the next numerator without forming high products. */
            E c=divide(one(),H->c[0]);
            qp_set(z,integer(0));
            if(!qp_scale(B,c) || !qp_addmul(z,B,1,rat(1,H->d*(j+1))) ||
               !qp_deriv(u,z) || !qp_addmul(B,u,0,integer(-1)) ||
               !qp_mul(&r.p,Q,B) || !qp_addmul(&r.p,K,0,one())) return 0;
            y0=sub(mul(divide(shift,scale),y0),qp_expr(z,t));
        }
    }
    /* The t^(n-1) from the Jacobian may have removed a pole at zero. */
    if(zero(r.p.c[0]) && zero(r.q.c[0])) {
        int d=0;
        while(d<r.p.d && d<r.q.d && zero(r.p.c[d]) && zero(r.q.c[d])) d++;
        for(int i=d;i<=r.p.d;i++) r.p.c[i-d]=r.p.c[i];
        for(int i=d;i<=r.q.d;i++) r.q.c[i-d]=r.q.c[i];
        r.p.d-=d; r.q.d-=d;
    }
    E y=primitive(&r,t);
    return y ? sub(mul(shift,y0),mul(scale,y)) : 0;
}

typedef struct { E a,c,d,det,H,J; } Map;

static bool fractional(Field *s,Map *m)
{
    const QPoly *p=&s->base.p,*q=&s->base.q;
    if(p->d>1 || q->d>1) return false;
    E a=qp_at(p,1),b=p->c[0],c=qp_at(q,1),d=q->c[0];
    E det=sub(mul(a,d),mul(b,c));
    if(!exact(det) || zero(det)) return false;
    /* T=t^n, x=(d*T-b)/(a-c*T), dx/dt=n*det*t^(n-1)/(a-c*T)^2. */
    E n=integer(s->n),t=s->Y=s->t,T=s->T=power(t,n);
    E H=cas_sub_mul(a,c,T);
    s->X=divide(sub(mul(d,T),b),H);
    E J=divide(mul(mul(n,det),power(t,integer(s->n-1))),power(H,integer(2)));
    *m=(Map){a,c,d,det,H,J};
    return true;
}

static E solve(E f,Field *s)
{
    Map m;
    if(!scan(f,s,0) || s->n<2 || !fractional(s,&m)) return 0;
    E a=m.a,c=m.c,d=m.d,det=m.det,H=m.H,J=m.J,t=s->t,n=integer(s->n);
    E g=convert(f,s);
    if(!g) return 0;
    E back=power(s->u,rat(1,s->n)),y=0;
    QFrac r,h;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    if(!zero(c) && s->n>4 && qf_read(g,t,&r) && qf_read(H,t,&h))
        y=mobius(&r,&h.p,t,add(s->x,divide(d,c)),divide(det,c));
    scratch_release(mem);
    if(y) return subst(y,t,back);
    if(qf_read(node(MUL,g,J),t,&r)) y=primitive(&r,t);
    scratch_release(mem);
    if(y) return subst(y,t,back);
    rewind_pool(saved);
    /* When the square of H is too large, integrate by parts using
       x+d/c=det/(c*H). The remaining denominator needs just one H. */
    if(!qf_read(g,t,&r)) return 0;
    if(zero(c)) {
        y=affine(&r,s->n,divide(mul(n,d),a),t);
        return y ? subst(y,t,back) : 0;
    }
    if(!qf_deriv(&h,&r)) return 0;
    E v=mul(add(s->x,divide(d,c)),qf_expr(&r,t));
    if(!qf_read(H,t,&r) || !qf_op(&h,DIV,&h,&r)) return 0;
    y=primitive(&h,t);
    return y ? subst(cas_sub_mul(v,divide(det,c),y),t,back) : 0;
}

static bool approximate(E f)
{
    tick();
    return op(f)==REAL || (op(f)>=ADD && (approximate(left(f)) || approximate(right(f))));
}

E puiseux_int(E f,E x)
{
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Field s={.x=x,.t=var('9'),.n=1};
    E y=solve(f,&s);
    scratch_release(mem);
    if(!y || approximate(y)) { rewind_pool(saved); return 0; }
    return y;
}

/* Rational inverse for the real branch Y=sqrt(A x^2+B x+C). When
   A is a square, t=Y+sqrt(A)*(x+h) never vanishes off a double root.
   Otherwise a rational point (p,c) gives t=(x-p)/(Y+c), where c>=0.
   On the interior Y>0 both maps have nonzero Jacobian. */
static E conic(Field *s,E *back)
{
    const E *a=s->base.p.c;
    E A=a[2],B=a[1],C=a[0],two=integer(2),t=s->t,r=power(t,two);
    E h=divide(B,mul(two,A)),D=cas_sub_mul(C,A,power(h,two));
    if(!exact(h) || !exact(D) || zero(D) || (num(A)<0 && num(D)<0)) return 0;
    E c=root(A,2),R=unary(SQRT,s->u),J;
    if(c) {
        *back=cas_add_mul(R,c,add(s->x,h));
        s->X=sub(divide(sub(r,D),mul(mul(two,c),t)),h);
        s->Y=divide(add(r,D),mul(two,t));
        J=divide(s->Y,mul(c,t));
    } else {
        E p=neg(h);
        for(int i=0;i<=9 && !c;i++) {
            if(i) p=integer(i%2?i/2:-i/2);
            E q=cas_add_mul(C,p,add(B,mul(A,p)));
            if(exact(q)) c=zero(q) ? q : root(q,2);
        }
        if(!c) {
            E z=root(divide(neg(D),A),2);
            if(!z) return 0;
            p=sub(z,h);
            c=integer(0);
        }
        E w=mul(A,r),H=sub(one(),w),M=cas_add_mul(B,mul(two,A),p);
        *back=divide(sub(s->x,p),add(R,c));
        s->Y=divide(add(mul(c,add(one(),w)),mul(M,t)),H);
        s->X=cas_add_mul(p,t,add(s->Y,c));
        J=divide(mul(two,s->Y),H);
    }
    s->T=power(s->Y,two);
    return J;
}

/* Collect the rational factors with dx/dt before exposing the transformed
   differential to the transcendental tower. */
static E attach(E g,E J,E t)
{
    while(op(g)==MUL || op(g)==DIV) {
        QFrac p;
        E a=left(g),b=right(g);
        if(qf_read(b,t,&p)) {
            if(op(g)==DIV && qp_zero(&p.p)) return 0;
            J=binary(op(g),J,b);
            g=a;
        } else if(qf_read(a,t,&p)) {
            J=mul(J,a);
            if(op(g)==DIV) return divide(normal(J,t),b);
            g=b;
        } else break;
    }
    return mul(normal(J,t),g);
}

E puiseux_pullback(E f,E x,E t,E *back)
{
    if(!back || t==x || op(t)!=VAR || depends(f,t)) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Field s={.x=x,.t=t,.n=1,.mixed=true};
    E y=0,T=0,J=0;
    if(scan(f,&s,0) && s.transcendental && s.n>1) {
        Map m;
        if(fractional(&s,&m)) {
            T=power(s.u,rat(1,s.n));
            J=m.J;
        } else if(s.base.p.d==2) J=conic(&s,&T);
        if(J) {
            E g=convert(f,&s);
            if(g) y=attach(g,J,t);
        }
    }
    scratch_release(mem);
    if(!y || approximate(y) || approximate(T) || depends(y,x)) {
        rewind_pool(saved);
        return 0;
    }
    *back=T;
    return y;
}
