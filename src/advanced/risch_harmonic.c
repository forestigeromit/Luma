/* Risch equation for R(x) times a sine or cosine of
       v(x) + b log F(tan(phi(x)/2)).
   The rational functions R, v and phi have real rational coefficients.
   F is real rational, nonconstant, and b is a nonzero real constant
   with rational square. Absolute values do not change the derivative.

   Put w=exp(-i phi), W=exp(i v) F^(i b). Over C(x), w is an exponential
   monomial with no special primes except w itself. Otherwise a rational
   logarithmic derivative would equal a nonzero rational derivative.
   F has an ordinary zero or pole: a real rational function supported
   at w=0,infinity alone is constant (conjugation swaps the two).
   Dlog W has a nonintegral residue there even after multiplication by
   a nonzero integer. Thus W is a further exponential monomial.
   Liouville and trace at W^1 require a rational Y(x,w) satisfying
       DY + (i Dv + i b Dlog F) Y = R.
   The conjugate mode is then automatic.

   A pole of Y at an ordinary prime cannot cancel, by its integer
   order versus the imaginary residue. At an ordinary zero or pole of
   F, Y must vanish. Hence Y is Laurent. A nonzero upper positive or
   lower negative extreme j forces Dlog a_j=-i D(v-j phi) plus a real
   constant multiple of Dphi from the order of F. The same rational
   derivative argument forces that order to vanish and v-j phi to be
   constant. Both extremes cannot occur. Conjugating if necessary gives
   j=N>0 and a_N constant. At infinity, descending from N-1 to 1 gives constants
   (a rational solution of Da+i k Dphi a=c Dphi, k!=0, is constant).
   A required ordinary zero fixes a_0, so R/Dphi must also be constant.

   Normalize R=Dphi. For F=f/g in w let S=fg, H=w(f'g-fg').
   Compare ALL coefficients of
       S (N Y - w Y') - i b H Y = -i S .
   Only the diagonal entry at N vanishes. The first nonzero H term
   then fixes y_N. Inexact coefficients or resource limits prove
   nothing. The reduced equation also constructs the primitive. */
#include "qfield.h"

extern E risch_primitive_term(E,E);
extern E risch_circle_chart(E,E,E *);
extern E risch_coefficient_square(E);

typedef struct { E r,i; } Gauss;
extern bool risch_resonance(int,E,E,const QFrac *,const Gauss *,const Gauss *,int);
typedef struct { Gauss a,b; } Coef; /* a + b times the real radical */
typedef struct { E rate,square; bool irrational; } Field;
typedef struct {
    E phi,offset,log,scale,rotation;
    Field k;
    int mode,kind;
} Phase;

static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool good(Gauss x) { return op(x.r)==NUM && op(x.i)==NUM; }
static bool zero(Gauss x) { return isint(x.r,0) && isint(x.i,0); }
static Gauss gzero(void) { return (Gauss){z(),z()}; }
static Gauss rotate(Gauss x) { return (Gauss){neg(x.i),x.r}; }
static Gauss times(Gauss x,E c) {
    return (Gauss){mul(x.r,c),mul(x.i,c)};
}
static Gauss plus(Gauss x,Gauss y) {
    return (Gauss){add(x.r,y.r),add(x.i,y.i)};
}
static Gauss product(Gauss x,Gauss y) {
    return (Gauss){sub(mul(x.r,y.r),mul(x.i,y.i)),
                   add(mul(x.r,y.i),mul(x.i,y.r))};
}
static bool inverse(Gauss x,Gauss *v) {
    E d=add(mul(x.r,x.r),mul(x.i,x.i));
    if(op(d)!=NUM || !num(d)) return false;
    *v=(Gauss){divide(x.r,d),divide(neg(x.i),d)};
    return good(*v);
}
static Coef scaled(Coef t,Gauss g) {
    return (Coef){product(t.a,g),product(t.b,g)};
}
static Coef rate(Coef t,const Field *k) {
    if(k->irrational) return (Coef){times(t.b,k->square),t.a};
    return (Coef){times(t.a,k->rate),gzero()};
}
static bool valid(Coef t) { return good(t.a) && good(t.b); }

/* Homogenize using tan(phi/2)=-i(1-w)/(1+w). Starting from
   (1+w)^d, each step divides by 1+w then multiplies by 1-w. */
static bool transform(const QPoly *p,Gauss *f,int d) {
    E v[ROOT_DEG+1];
    int64_t bin=1;
    for(int i=0;i<=d;i++) {
        v[i]=integer((int)bin);
        f[i]=gzero();
        bin=bin*(d-i)/(i+1);
    }
    for(int j=0;j<=p->d;j++) {
        tick();
        E c=(j%4==1 || j%4==2)?neg(p->c[j]):p->c[j];
        E prev=z();
        for(int i=0;i<=d;i++) {
            if(!isint(c,0)) {
                E *dest=(j&1)?&f[i].i:&f[i].r;
                E a=mul(c,v[i]);
                if(op(a)!=NUM || op(*dest=add(*dest,a))!=NUM) return false;
            }
            E next=sub(v[i],prev);
            v[i]=sub(next,prev);
            prev=next;
        }
    }
    return true;
}
static bool coefficients(const QFrac *f,int d,Gauss *s,Gauss *h) {
    int mem=scratch_mark();
    Gauss *a=scratch_try(2*(d+1)*sizeof *a);
    if(!a) return false;
    Gauss *b=a+d+1;
    if(!transform(&f->p,a,d) || !transform(&f->q,b,d)) return false;
    for(int j=0;j<=2*d;j++) {
        Gauss v=gzero(),r=gzero();
        tick();
        for(int k=j>d?j-d:0;k<=d && k<=j;k++) {
            Gauss t=product(a[k],b[j-k]);
            if(!good(t)) return false;
            v=plus(v,t);
            r=plus(r,times(t,integer(2*k-j)));
            if(!good(v) || !good(r)) return false;
        }
        s[j]=v;
        h[j]=r;
    }
    scratch_release(mem);
    return true;
}
/* A nonzero residual modulo a split prime is a certificate. All
   pivots through n-1 are units, and a surviving coefficient of H
   would force y_n to be integral at this prime as well. The first
   surviving H coefficient need not be the first in characteristic 0.
   A zero residual proves nothing. Only the last d+1 terms are live. */
static int modinv(int a,int p) {
    int t=1;
    for(int j=p-2;j;j>>=1) {
        if(j&1) t=t*a%p;
        a=a*a%p;
    }
    return t;
}
static int reduce(E a,int p) {
    int d=den(a)%p;
    if(!d) return -1;
    return ((num(a)%p+p)%p)*modinv(d,p)%p;
}
static int image(Gauss a,int p,int i) {
    int r=reduce(a.r,p),s=reduce(a.i,p);
    return r<0 || s<0?-1:(r+s*i)%p;
}
static bool obstruction(const Phase *phase,const Gauss *s,const Gauss *h,int d,
                        int p,int i,int *a) {
    int n=phase->mode;
    if(p<=n) return false;
    int *c=a+d+1,*y=c+d+1;
    int b=reduce(phase->k.irrational?phase->k.square:phase->k.rate,p);
    if(b<=0) return false;
    if(phase->k.irrational) {
        int t=1;
        while(t<=p/2 && t*t%p!=b) t++;
        if(t>p/2) return false;
        b=t;
    }
    bool unit=false;
    for(int r=0;r<=d;r++) {
        a[r]=image(s[r],p,i);
        int v=image(h[r],p,i);
        if(a[r]<0 || v<0) return false;
        c[r]=v*(i*b%p)%p;
        if(c[r]) unit=true;
    }
    if(!a[0] || !unit) return false;
    bool fixed=false;
    for(int j=0;j<=n+d;j++) {
        tick();
        int t=j<=d?-i*a[j]%p:0;
        for(int r=j>n?j-n:1;r<=d && r<=j;r++) {
            int m=j-r;
            if(m==n && !fixed) continue;
            int v=((m-n)*a[r]+c[r])%p;
            t=(t+v*y[m%(d+1)])%p;
        }
        if(j<n) y[j%(d+1)]=t*modinv((n-j)*a[0]%p,p)%p;
        else if(j>n && !fixed && c[j-n]) {
            y[n%(d+1)]=-t*modinv(c[j-n],p)%p;
            fixed=true;
        } else if(t) return true;
    }
    return false;
}
static bool inconsistent(const Phase *phase,const Gauss *s,const Gauss *h,int d) {
    static const int primes[][2]={{12289,1479},{13313,258},{15361,3968},
                                  {18433,6531},{19457,8155},{23297,7328}};
    if(phase->mode>200000/d) return false;
    int mem=scratch_mark();
    int *a=scratch_try(3*(d+1)*sizeof *a);
    if(!a) return false;
    bool proved=false;
    for(unsigned j=0;j<sizeof primes/sizeof primes[0] && !proved;j++)
        proved=obstruction(phase,s,h,d,primes[j][0],primes[j][1],a);
    scratch_release(mem);
    return proved;
}
/* 0 means inconclusive, 1 constructed, -1 inconsistent. */
static int solve(const Phase *phase,const Gauss *s,const Gauss *h,int d,Coef *y) {
    int n=phase->mode;
    const Field *k=&phase->k;
    Gauss inv;
    if(!inverse(s[0],&inv)) return 0;
    bool fixed=false;
    for(int j=0;j<=n+d;j++) {
        tick();
        Gauss rhs=j<=d?times(rotate(s[j]),integer(-1)):gzero();
        Coef t={rhs,gzero()};
        for(int r=j>n?j-n:1;r<=d && r<=j;r++) {
            int m=j-r;
            if(m==n && !fixed) continue;
            if(m<n && !zero(s[r])) {
                Gauss g=times(s[r],integer(m-n));
                if(!good(g)) return 0;
                Coef u=scaled(y[m],g);
                if(!valid(u)) return 0;
                t.a=plus(t.a,u.a); t.b=plus(t.b,u.b);
            }
            if(!zero(h[r])) {
                Coef u=rate(y[m],k);
                if(!valid(u)) return 0;
                u=scaled(u,rotate(h[r]));
                if(!valid(u)) return 0;
                t.a=plus(t.a,u.a); t.b=plus(t.b,u.b);
            }
            if(!valid(t)) return 0;
        }
        if(j<n) {
            Gauss g=times(inv,rat(1,n-j));
            if(!good(g) || !valid(y[j]=scaled(t,g))) return 0;
        } else if(j>n && !fixed && !zero(h[j-n])) {
            Gauss g;
            if(!inverse(h[j-n],&g)) return 0;
            g=times(rotate(g),divide(one(),k->square));
            Coef u=rate(t,k);
            if(!good(g) || !valid(u) || !valid(y[n]=scaled(u,g))) return 0;
            fixed=true;
        } else if(!zero(t.a) || !zero(t.b)) return -1;
    }
    return fixed?1:0;
}
static E tangent(E f) {
    int k=op(f);
    tick();
    if(k==TAN) return f;
    if(k<ADD || k>NEG) return 0;
    E a=tangent(left(f));
    return a || !right(f)?a:tangent(right(f));
}
static E chart(E u,E x,QFrac *f) {
    E t=var('~'),p=0;
    if(t==x) return 0;
    if(op(u)==ABS) u=left(u);
    E a=tangent(u);
    if(a && qf_read(subst(u,a,t),t,f)) {
        p=mul(integer(2),left(a));
    } else {
        E g=risch_circle_chart(u,t,&p);
        if(!g || !qf_read(g,t,f)) return 0;
    }
    return f->p.d || f->q.d?p:0;
}
static E component(E a,E b,E scale) {
    return isint(b,0)?a:cas_add_mul(a,b,scale);
}
static E primitive(const Phase *p,const Coef *y) {
    E base=cas_add_mul(p->offset,p->k.rate,p->log),out=z();
    for(int i=0;i<=p->mode;i++) {
        if(zero(y[i].a) && zero(y[i].b)) continue;
        E t=add(mul(integer(p->mode-i),p->phi),base);
        if(i && p->rotation) t=sub(t,cas_scale(i,p->rotation));
        E r=component(y[i].a.r,y[i].b.r,p->k.rate);
        E s=component(y[i].a.i,y[i].b.i,p->k.rate);
        if(!isint(r,0)) out=cas_add_mul(out,r,unary(p->kind,t));
        if(!isint(s,0)) out=add(out,p->kind==SIN?mul(s,unary(COS,t)):
                                                   mul(neg(s),unary(SIN,t)));
    }
    return mul(p->scale,out);
}
static bool perfect(int n) {
    int k=(int)sqrt((double)n);
    return (int64_t)k*k==n;
}

/* With t=tan(theta), test P(t)*cos(theta)^d = A cos(d theta)
   + B sin(d theta). Return the direction (A,B) as small integers
   up to a nonzero multiplier. Check every binomial coefficient. */
static bool direction(const QPoly *p,int d,int *a,int *b) {
    E x=p->c[0],y=divide(qp_at(p,1),integer(d));
    if(op(y)!=NUM || (isint(x,0) && isint(y,0))) return false;
    int64_t bin=d;
    for(int j=2;j<=d;j++) {
        bin=bin*(d-j+1)/j;
        E v=mul(integer((j&2)?-(int)bin:(int)bin),(j&1)?y:x);
        if(op(v)!=NUM || !isint(sub(v,qp_at(p,j)),0)) return false;
    }
    if(isint(x,0)) { *a=0; *b=1; return true; }
    E t=divide(y,x);
    if(op(t)!=NUM) return false;
    *a=den(t); *b=num(t);
    return true;
}

/* For directions (A,B),(C,D), put alpha=arg(C-i D).
   F is proportional to tan(d theta+alpha)+(AC+BD)/(BC-AD).
   Keep the actual log in the answer so the constant factor and
   branch are preserved. Only use this fallback for construction. */
static __attribute__((noinline)) E rotated(Phase *p,QFrac *q,int d,Gauss *s,Gauss *h) {
    int a,b,c,e;
    if(p->mode%d || p->mode/d>2*ROOT_DEG ||
       !direction(&q->p,d,&a,&b) || !direction(&q->q,d,&c,&e)) return 0;
    int64_t dot=(int64_t)a*c+(int64_t)b*e,det=(int64_t)b*c-(int64_t)a*e;
    if(!det) return 0;
    E shift=divide(integer64(dot),integer64(det));
    if(op(shift)!=NUM) return 0;
    qp_set(&q->q,one());
    q->p.d=1; q->p.c[0]=shift; q->p.c[1]=one();
    if(!coefficients(q,1,s,h)) return 0;
    p->mode/=d;
    Coef *y=scratch_try((p->mode+1)*sizeof *y);
    if(!y || solve(p,s,h,2,y)!=1) return 0;
    p->rotation=c?mul(integer(2),unary(ATAN,neg(rat(e,c)))):cas_pi();
    p->phi=cas_scale(d,p->phi);
    p->scale=divide(p->scale,integer(d));
    return op(p->scale)==NUM?primitive(p,y):0;
}

extern E risch_mobile(E,E,E,E,E,QFrac *,bool *);
static E harmonic(int kind,E angle,E weight,E x,bool *proved,E *amp) {
    E l=risch_primitive_term(angle,x),t=var('~');
    if(!l || op(l)!=LOG || x==t) return 0;
    QFrac *q=scratch_try(6*sizeof *q);
    if(!q) return 0;
    E phi=chart(left(l),x,q);
    E g=subst(angle,l,t);
    int degree=polynomial_order(g,t);
    if(degree!=1) return 0;
    E *line=cas_dense_poly(g,t,&degree);
    if(!line || degree!=1) return 0;
    E b=line[1],sq=risch_coefficient_square(b);
    /* The modular obstruction only needs b itself if it is rational. */
    if(op(b)==NUM) {
        if(!num(b)) return 0;
    } else if(!sq || (perfect(num(sq)) && perfect(den(sq)))) return 0;
    if(!phi) {
        E k=risch_mobile(l,line[0],b,weight,x,q,proved);
        if(!k) return 0;
        if(amp) *amp=mul(k,angle);
        return mul(k,kind==SIN?neg(unary(COS,angle)):unary(SIN,angle));
    }
    /* q[0]=F, q[1]=phi, q[2]=v, q[3]=Dphi, q[4]=R, q[5]=ratio. */
    if(!qf_read(phi,x,q+1) || !qf_read(line[0],x,q+2) ||
       !qf_deriv(q+3,q+1) || qp_zero(&q[3].p) ||
       !qf_read(weight,x,q+4) || qp_zero(&q[4].p) ||
       !qf_deriv(q+5,q+2) || !qf_op(q+5,DIV,q+5,q+3)) return 0;
    E shift=q[5].p.c[0];
    if(q[5].p.d || q[5].q.d || den(shift)!=1 || (num(shift)>=-1 && num(shift)<=1)) {
        *proved=true;
        return 0;
    }
    int n=num(shift);
    if(!qf_op(q+5,DIV,q+4,q+3)) return 0;
    if(q[5].p.d || q[5].q.d) { *proved=true; return 0; }
    int d=q->p.d>q->q.d?q->p.d:q->q.d;
    Gauss *s=scratch_try(2*(2*d+1)*sizeof *s);
    if(!s) return 0;
    Gauss *h=s+2*d+1;
    bool exact=coefficients(q,d,s,h);
    if(exact && zero(s[0])) { *proved=true; return 0; }
    if((n>3 || n< -3) && risch_resonance(n,b,sq,exact?NULL:q,s,h,2*d)) {
        *proved=true;
        return 0;
    }
    if(!sq || n>=23297 || n<= -23297) return 0;
    Phase p={.kind=kind,.phi=phi,.log=l,.scale=q[5].p.c[0]};
    if(!qp_scale(&q[1].p,shift) || !qf_op(q+2,SUB,q+2,q+1) ||
       q[2].p.d || q[2].q.d) return 0;
    p.offset=q[2].p.c[0];
    if(n<0) {
        n=-n; b=neg(b); p.offset=neg(p.offset);
        if(p.kind==SIN) p.scale=neg(p.scale);
    }
    p.k=(Field){b,sq,op(b)!=NUM};
    p.mode=n;
    if(!exact) return rotated(&p,q,d,s,h);
    if(n>3 && inconsistent(&p,s,h,2*d)) { *proved=true; return 0; }
    if(n>2*ROOT_DEG) return rotated(&p,q,d,s,h);
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Coef *y=scratch_try((n+1)*sizeof *y);
    if(!y) return 0;
    int status=solve(&p,s,h,2*d,y);
    if(status<0) { *proved=true; return 0; }
    if(status==1) return primitive(&p,y);
    rewind_pool(saved);
    scratch_release(mem);
    return rotated(&p,q,d,s,h);
}
typedef struct { E angle; int s,c; } Powers;

/* Remove factors with one and the same argument. Keep denominators
   intact. The remaining multiplier must pass qf_read below. */
static E collect(E f,Powers *w) {
    tick();
    int k=op(f);
    if(k==MUL || k==DIV || k==NEG) {
        E a=collect(left(f),w);
        if(k==NEG) return a==left(f)?f:neg(a);
        E b=k==MUL?collect(right(f),w):right(f);
        return a==left(f) && b==right(f)?f:binary(k,a,b);
    }
    E a=k==POW?left(f):f;
    if(op(a)!=SIN && op(a)!=COS) return f;
    if(w->angle && w->angle!=left(a)) return f;
    E p=k==POW?right(f):one();
    if(cas_exact_den(p)!=1 || num(p)<1 || num(p)>30-w->s-w->c) return f;
    w->angle=left(a);
    if(op(a)==SIN) w->s+=num(p);
    else w->c+=num(p);
    return one();
}
/* Coefficients of (1-X)^s (1+X)^(n-s), including the phase i^(-s).
   With n<=30 all sums fit in signed 32 bits. */
void risch_mode_weights(int *bin,int s,int n) {
    bin[0]=s%4>=2?-1:1;
    for(int r=1;r<=n/2;r++) bin[r]=0;
    for(int j=0;j<n;j++)
        for(int r=n/2;r;r--) bin[r]+=j<s?-bin[r-1]:bin[r-1];
}
/* Distinct nonconstant powers of W are independent in the
   Liouville equation. Every mode must be elementary. */
static E expansion(E f,E x,bool *proved) {
    Powers w={0};
    E weight=collect(f,&w),p=w.angle;
    int n=w.s+w.c;
    if(!n || op(risch_primitive_term(p,x))!=LOG) return 0;
    int kind=(w.s&1)?SIN:COS;
    if(n==1) return harmonic(kind,p,weight,x,proved,NULL);
    int bin[16];
    risch_mode_weights(bin,w.s,n);
    E sum=z(),amp=0;
    bool missing=false;
    for(int j=0;2*j<n;j++) {
        if(!bin[j]) continue;
        int k=n-2*j,mem=scratch_mark(),saved=mark();
        E y=harmonic(kind,cas_scale(k,p),weight,x,proved,&amp);
        scratch_release(mem);
        if(amp && y) {
            E pair=retain_expr(saved,node(PAIR,y,amp));
            y=left(pair); amp=right(pair);
        } else y=retain_expr(saved,y);
        if(*proved) return 0;
        if(!y) missing=true;
        if(!missing) sum=cas_add_mul(sum,rat(bin[j],1<<(n-1)),y);
    }
    if(missing) return 0;
    if(!(n&1) && bin[n/2]) {
        E c=amp?amp:rational_int(weight,x);
        if(!c) return 0;
        sum=cas_add_mul(sum,rat(bin[n/2],1<<n),c);
    }
    return sum;
}
static E rational_part(E f,E x) {
    QFrac q;
    return qf_read(f,x,&q)?rational_int(f,x):0;
}
static E combination(E f,E x,bool *proved,int depth) {
    int mem=scratch_mark(),saved=mark(),k=op(f);
    E y=0;
    if((k==ADD || k==SUB) && depth>0) {
        /* Two obstructions may cancel. In contrast, adding an
           elementary term cannot remove a proved obstruction. */
        bool u=false,v=false;
        E l=left(f),r=right(f);
        E a=combination(l,x,&u,depth-1);
        E b=combination(r,x,&v,depth-1);
        if((a || u) && !b && !v) b=rational_part(r,x);
        if((b || v) && !a && !u) a=rational_part(l,x);
        if(a && b) y=binary(k,a,b);
        else if((a && v) || (b && u)) *proved=true;
        /* sin(p) +/- cos(p) only scales the two isolated modes by
           nonzero constants. Both proofs here came from harmonic. */
        else if(u && v && left(l)==left(r) &&
                ((op(l)==SIN && op(r)==COS) || (op(l)==COS && op(r)==SIN)))
            *proved=true;
    } else y=expansion(f,x,proved);
    scratch_release(mem);
    return retain_expr(saved,y);
}
E risch_log_harmonic(E f,E x,bool *proved) {
    return combination(f,x,proved,8);
}
