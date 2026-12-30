/* The real and imaginary parts of an exponential Risch equation.
   For u in Q(x), u nonconstant, seek A sin(u)+B cos(u) with
     A' - u' B = P,   B' + u' A = Q.
   The two conjugate modes in exp(i u) must be reduced together. */
#include "qfield.h"
#include "wave.h"

/* A zero phase means the entire subtree is a scalar. Validate phase
   and coefficients in the caller's field before drawing any
   conclusion from rank. expcurve.c can also read algebraic scalars. */
bool wave_collect(E f,E x,Wave *w,bool algebraic) {
    tick();
    int k=op(f);
    w->u=0;
    if(f==x || k==NUM) return true;
    E a=left(f),b=right(f);
    if(k==SIN || k==COS) {
        bool minus=op(a)==NEG;
        w->u=minus?left(a):a;
        w->s=integer(k==COS?0:minus?-1:1);
        w->c=integer(k==COS);
        return true;
    }
    if(algebraic && k==SQRT) return true;
    if(k<ADD || k>NEG || !wave_collect(a,x,w,algebraic)) return false;
    if(k==POW) return !w->u && op(b)==NUM && (algebraic || den(b)==1);
    if(k==NEG) {
        if(w->u) { w->s=neg(w->s); w->c=neg(w->c); }
        return true;
    }
    Wave other;
    if(!wave_collect(b,x,&other,algebraic)) return false;
    if(!w->u && !other.u) return true;
    if(k==ADD || k==SUB) {
        if(w->u!=other.u) return false;
        w->s=binary(k,w->s,other.s);
        w->c=binary(k,w->c,other.c);
        return true;
    }
    if(other.u) {
        if(w->u || k!=MUL) return false;
        *w=other; b=a;
    }
    w->s=binary(k,w->s,b);
    w->c=binary(k,w->c,b);
    return true;
}

/* For exp(v)*(P sin(u)+Q cos(u)), solve over Q(x)[i]:
     (A+iB)' + (v'+i u') (A+iB) = P+iQ.
   Use real polynomials throughout. Every finite pole of v'+i u'
   has order >=2, including at complex roots after cancellation.
   Hence a pole of A+iB of order k forces a pole of order >=k+1
   on the right. This also holds for its conjugate. */
typedef struct {
    QFrac a,b;
    QPoly N,J,M,F,G,D,H,S,K,L,T;
} Work;
static int max(int a,int b) { return a>b?a:b; }
static int degree(const QPoly *p) { return qp_zero(p)?-100:p->d; }
static E z(void) { return integer(0); }

/* Express a pair of reduced fractions over their least common
   denominator. The input fractions are available for reuse. */
static bool pair(Work *w,QPoly *p,QPoly *q,QPoly *d) {
    QFrac *a=&w->a,*b=&w->b;
    QPoly *g=&w->K,*h=&w->L;
    return qp_gcd(g,&a->q,&b->q) && qp_div(h,&b->q,g) &&
        qp_mul(p,&a->p,h) && qp_mul(d,&a->q,h) &&
        qp_div(h,&a->q,g) && qp_mul(q,&b->p,h);
}
static E coefficient(QFrac *r,const E *y,int d,const QPoly *h,E x) {
    while(d && isint(y[2*d],0)) d--;
    r->p.d=d;
    for(int i=0;i<=d;i++) r->p.c[i]=y[2*i];
    r->q=*h;
    if(!qf_reduce(r)) return 0;
    E p=z();
    for(int i=r->p.d;i>=0;i--) {
        E c=r->p.c[i];
        bool minus=num(c)<0;
        E t=mul(minus?neg(c):c,cas_pow_int(x,i));
        p=minus?sub(p,t):add(p,t);
    }
    return divide(p,qp_expr(&r->q,x));
}
static int terms(const QPoly *p) {
    int t=0;
    for(int i=0;i<=p->d;i++) t+=!isint(p->c[i],0);
    return t;
}
/* A common multiple also gives a valid bound. If the numerator
   overflows a Euclidean remainder sequence, keep the original fraction. */
static bool read_rhs(E f,E x,QFrac *r) {
    if(qf_read(f,x,r)) return true;
    return rational_parts(f,x,r->p.c,&r->p.d,r->q.c,&r->q.d) && !qp_zero(&r->q);
}
/* Write u=R+sum c log L+sum b atan T. The residues of i*Du are
   imaginary for logs and real for atan. At roots of 1+T^2 the
   latter have magnitude |b|*multiplicity/2. Thus exp(i*u) is
   transcendental if R is nonconstant or the log rate is nonzero.
   For a pure atan phase only use a constructive solution.

   A positive integral residue could hide a pole of the unknown
   coefficient. Shift Y to G*Y and the rate to rate-G'/G, choosing
   G so no such residue remains. The old polynomial solve then works
   unchanged except for a possible resonance deg(G) at infinity. */
typedef struct { E rational,logs,angles,bound; } Phase;
static bool decompose(Phase *p,E u,E x,E c) {
    tick();
    if(op(c)!=NUM) return false;
    CasView view_u=cas_view(u);
    int k=view_u.kind;
    E a=view_u.x,b=view_u.y;
    if(k==NEG) return decompose(p,a,x,neg(c));
    if(k==ADD || k==SUB)
        return decompose(p,a,x,c) && decompose(p,b,x,k==SUB?neg(c):c);
    if(k==MUL && op(a)==NUM) return decompose(p,b,x,mul(c,a));
    if((k==MUL || k==DIV) && op(b)==NUM)
        return decompose(p,a,x,binary(k,c,b));
    QFrac r;
    if(k!=LOG && k!=ATAN) {
        if(!qf_read(u,x,&r)) return false;
        p->rational=cas_add_mul(p->rational,c,u);
        return true;
    }
    if(k==LOG && op(a)==ABS) a=left(a);
    if(!qf_read(a,x,&r)) return false;
    E t=mul(c,k==LOG?divide(diff(a,x),a):diff(u,x));
    if(k==LOG) p->logs=add(p->logs,t);
    else {
        p->angles=add(p->angles,t);
        E m=rat(max(r.p.d,r.q.d),2);
        p->bound=cas_add_mul(p->bound,unary(ABS,c),m);
        if(op(p->bound)!=NUM) return false;
    }
    return true;
}
static bool phase(Work *w,Wave *a,E x,QPoly *g,bool *unique,bool irrational) {
    Phase p={z(),z(),z(),z()};
    QFrac q;
    if(!decompose(&p,a->u,x,integer(1)) || !qf_read(p.rational,x,&q)) return false;
    *unique=q.p.d || q.q.d;
    if(!qf_read(p.logs,x,&q)) return false;
    *unique|=!qp_zero(&q.p);
    if(!qf_read(p.angles,x,&q)) return false;
    int n=num(p.bound)/den(p.bound);
    if(irrational && !qp_zero(&q.p)) {
        /* Atan residues are rational before multiplying by the real
           irrational scale. No nonzero integer can be a residue. */
        *unique=true;
        n=0;
    }
    if(q.q.d && n) {
        if(n>ROOT_DEG/q.q.d) return false;
        for(int i=0;i<n;i++) if(!qp_mul(g,g,&q.q)) return false;
        E t=qp_expr(g,x);
        a->s=mul(a->s,t);
        a->c=mul(a->c,t);
        q.q=*g;
        if(!qp_deriv(&q.p,g) || !qf_reduce(&q) ||
           !qf_op(&w->a,SUB,&w->a,&q)) return false;
    }
    return qf_read(add(diff(p.rational,x),add(p.logs,p.angles)),x,&w->b);
}
/* Work in Q[w], w^2=-q. Descending coefficient comparison needs
   only O(d) space. For h=max(deg K-1, deg(L+wT)), the coefficient
   of y_j in row j+h is j*K_(h+1)+L_h+w*T_h. It has at most one
   exceptional index. Keep one affine free parameter at that index,
   determine it from a lower equation and check EVERY remaining row.
   Arithmetic outside exact NUM only makes this method inconclusive. */
typedef struct { E r,i; } PairQ;
typedef struct { PairQ a,b; } AffineQ;
static bool good(PairQ v) { return op(v.r)==NUM && op(v.i)==NUM; }
static bool empty(PairQ v) { return isint(v.r,0) && isint(v.i,0); }
static PairQ psub(PairQ a,PairQ b) {
    return (PairQ){sub(a.r,b.r),sub(a.i,b.i)};
}
static PairQ times(PairQ a,PairQ b,E q) {
    return (PairQ){sub(mul(a.r,b.r),mul(q,mul(a.i,b.i))),
                   add(mul(a.r,b.i),mul(a.i,b.r))};
}
static bool reciprocal(PairQ *out,PairQ v,E q) {
    E d=add(mul(v.r,v.r),mul(q,mul(v.i,v.i)));
    if(op(d)!=NUM || !num(d)) return false;
    *out=(PairQ){divide(v.r,d),divide(neg(v.i),d)};
    return good(*out);
}
static E convolution(const QPoly *a,const QPoly *b,int r) {
    E u=z();
    for(int j=max(0,r-b->d);j<=r && j<=a->d;j++) {
        E p=mul(a->c[j],b->c[r-j]);
        if(op(p)!=NUM || op(u=add(u,p))!=NUM) return 0;
    }
    return u;
}
static int descending(const Work *w,int d,E q,E *y) {
    int h=max(w->K.d-1,max(degree(&w->L),degree(&w->T)));
    if(h<0) return 0;
    if(max(degree(&w->F),degree(&w->G))+w->M.d>d+h) return 2;
    AffineQ *v=scratch_try((d+1)*sizeof *v);
    if(!v) return 0;
    PairQ null={z(),z()},lambda=null;
    bool fixed=false;
    for(int row=d+h;row>=0;row--) {
        tick();
        int j=row-h;
        PairQ a={convolution(&w->F,&w->M,row),convolution(&w->G,&w->M,row)};
        if(!a.r || !a.i) return 0;
        PairQ b=null;
        for(int m=max(j+1,0);m<=d && m<=row+1;m++) {
            int i=row-m;
            PairQ c={add(mul(integer(m),qp_at(&w->K,i+1)),qp_at(&w->L,i)),
                     qp_at(&w->T,i)};
            if(!good(c)) return 0;
            if(empty(c)) continue;
            PairQ u=times(c,v[m].a,q),s=times(c,v[m].b,q);
            if(!good(u) || !good(s)) return 0;
            a=psub(a,u); b=psub(b,s);
            if(!good(a) || !good(b)) return 0;
        }
        PairQ inv;
        if(j>=0) {
            PairQ c={add(mul(integer(j),qp_at(&w->K,h+1)),qp_at(&w->L,h)),
                     qp_at(&w->T,h)};
            if(!good(c)) return 0;
            if(empty(c)) {
                if(!empty(a)) return 2;
                v[j]=(AffineQ){null,{integer(1),z()}};
            } else {
                if(!reciprocal(&inv,c,q)) return 0;
                v[j]=(AffineQ){times(inv,a,q),times(inv,b,q)};
                if(!good(v[j].a) || !good(v[j].b)) return 0;
            }
        } else if(empty(b)) {
            if(!empty(a)) return 2;
        } else if(!fixed) {
            if(!reciprocal(&inv,b,q)) return 0;
            lambda=times(psub(null,a),inv,q);
            if(!good(lambda)) return 0;
            fixed=true;
        } else {
            PairQ r=times(lambda,b,q);
            if(!good(r)) return 0;
            PairQ check={add(r.r,a.r),add(r.i,a.i)};
            if(!good(check)) return 0;
            if(!empty(check)) return 2;
        }
    }
    for(int j=0;j<=d;j++) {
        PairQ b=times(lambda,v[j].b,q);
        if(!good(b)) return 0;
        PairQ r=psub(v[j].a,psub(null,b));
        if(!good(r)) return 0;
        y[2*j]=r.r; y[2*j+1]=r.i;
    }
    return 1;
}
/* Fallback for rational coefficient growth beyond the recurrence. */
static int dense(Work *w,int d,int cols,E *y) {
    if(cols>34 || !qp_mul(&w->F,&w->M,&w->F) || !qp_mul(&w->G,&w->M,&w->G))
        return false;
    int last=max(w->K.d-1,max(w->L.d,w->T.d))+d;
    int rows=2*(max(last,max(w->F.d,w->G.d))+1);
    E (*a)[cols+1]=scratch_try(rows*(cols+1)*sizeof(E));
    if(!a) return false;
    for(int j=0;j<=d;j++) {
        for(int i=0;i<=max(w->K.d-1,w->L.d);i++) {
            E b=mul(integer(j),qp_at(&w->K,i+1));
            E c=add(b,qp_at(&w->L,i));
            if(op(c)!=NUM) return false;
            int row=2*(i+j);
            a[row][2*j]=a[row+1][2*j+1]=c;
        }
        if(j) {
            E c=cas_scale(j,w->K.c[0]);
            if(op(c)!=NUM) return false;
            a[2*j-2][2*j]=a[2*j-1][2*j+1]=c;
        }
        for(int i=0;i<=w->T.d;i++) {
            int row=2*(i+j);
            E c=neg(w->T.c[i]);
            if(op(c)!=NUM) return false;
            a[row][2*j+1]=c;
            a[row+1][2*j]=w->T.c[i];
        }
    }
    for(int i=0;i<=w->F.d;i++) a[2*i][cols]=w->F.c[i];
    for(int i=0;i<=w->G.d;i++) a[2*i+1][cols]=w->G.c[i];
    int count=terms(&w->K)+terms(&w->L)+terms(&w->T);
    return cols>=14 && count>=4 ? bigsolve(&a[0][0],rows,cols,y)
                                 : exact_solve(&a[0][0],rows,cols,y);
}
static bool solve(Work *w,E v,Wave wave,E x,E *sine,E *cosine,E q,bool *proved,
                  const QPoly *gauge) {
    bool unique=true;
    int resonance=0;
    QPoly g;
    qp_set(&g,integer(1));
    if(!qf_read(v,x,&w->a)) return false;
    if(gauge) {
        /* Both inputs are rates after correcting the finite poles.
           At infinity the leading term z*x^m can cancel in Z'+a*Z
           if a ~ -m/x. Its real part alone bounds any such m>0. */
        g=*gauge;
        if(!qf_read(wave.u,x,&w->b)) return false;
        if(w->a.p.d+1==w->a.q.d) {
            E c=w->a.p.c[w->a.p.d]; /* qf_read made the denominator monic */
            if(den(c)==1 && num(c)<0) {
                if(num(c)<-ROOT_DEG) return false;
                resonance=-num(c);
            }
        }
    } else if(!qf_deriv(&w->a,&w->a)) return false;
    else if(qf_read(wave.u,x,&w->b)) {
        if(!qf_deriv(&w->b,&w->b)) return false;
    } else if(!phase(w,&wave,x,&g,&unique,!isint(q,1))) return false;
    if(qp_zero(&w->b.p) || !pair(w,&w->N,&w->J,&w->M) ||
       !read_rhs(wave.s,x,&w->a) || !read_rhs(wave.c,x,&w->b) ||
       !pair(w,&w->F,&w->G,&w->D)) return false;
    /* H=gcd(D,D'), S=D/H. For A=Y/H, B=Z/H, multiply by M D:
       K Y' + L Y - T Z = M F, K Z' + L Z + T Y = M G,
       K=M S, L=N S - M*(D'/H-S'), T=J S. */
    QPoly *t=&w->a.p,*u=&w->a.q;
    if(!qp_deriv(t,&w->D) || !qp_gcd(&w->H,&w->D,t) ||
       !qp_div(&w->S,&w->D,&w->H) || !qp_div(t,t,&w->H) ||
       !qp_deriv(u,&w->S) || !qp_addmul(t,u,0,integer(-1)) ||
       !qp_mul(t,t,&w->M) || !qp_mul(&w->L,&w->S,&w->N) ||
       !qp_addmul(&w->L,t,0,integer(-1)) ||
       !qp_mul(&w->T,&w->S,&w->J) || !qp_mul(&w->K,&w->M,&w->S)) return false;
    /* Include constants and the exceptional leading degree, if any. */
    int rate=max(degree(&w->N),degree(&w->J))-w->M.d;
    int rhs=max(degree(&w->F),degree(&w->G))-w->D.d;
    int d=w->H.d+max(max(g.d,resonance),rate>=0?rhs-rate:rhs+1);
    int cols=2*(d+1);
    if(d>ROOT_DEG) return false;
    E *y=scratch(cols*sizeof(E));
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    int status=descending(w,d,q,y);
    scratch_release(mem);
    if(!status) {
        rewind_pool(saved);
        if(!isint(q,1)) return false;
        status=dense(w,d,cols,y);
    }
    if(status==2 && unique) *proved=true;
    if(status!=1 || (g.d && !qp_mul(&w->H,&w->H,&g))) return false;
    *sine=coefficient(&w->a,y,d,&w->H,x);
    *cosine=coefficient(&w->b,y+1,d,&w->H,x);
    return *sine && *cosine;
}
extern E risch_coefficient_square(E);
static bool square_int(int n) {
    int k=(int)sqrt((double)n);
    return (int64_t)k*k==n;
}
/* Extract a constant real scale with nonsquare rational square.
   The rest of the phase must still pass exact rational checks. */
E wave_scale(E *phase,E x) {
    E u=*phase,c=integer(1);
    for(;;) {
        CasView view_u=cas_view(u);
        int k=view_u.kind;
        E a=view_u.x,b=view_u.y;
        if(k==NEG) { c=neg(c); u=a; }
        else if(k==MUL && !depends(a,x)) { c=mul(c,a); u=b; }
        else if((k==MUL || k==DIV) && !depends(b,x)) { c=binary(k,c,b); u=a; }
        else break;
    }
    if(op(c)==NUM) return integer(1);
    E q=risch_coefficient_square(c);
    if(!q || (square_int(num(q)) && square_int(den(q)))) return integer(1);
    *phase=u;
    return c;
}
bool wave_mode(E v,E phase,E sine,E cosine,E x,E *a,E *b,bool *proved) {
    int mem=scratch_mark();
    E c=wave_scale(&phase,x);
    if(!isint(c,1)) {
        /* Q(i*c) has basis 1,i*c. Since c is real irrational, i is
           independent over this field. Split the right side into
           two independent equations, then recombine their solutions. */
        E q=risch_coefficient_square(c);
        *a=z(); *b=z();
        for(int k=0;k<2;k++) {
            E f=k?cosine:sine,r,j;
            if(isint(f,0)) continue;
            Wave w={phase,f,z()};
            bool ok=solve(scratch(sizeof(Work)),v,w,x,&r,&j,q,proved,NULL);
            scratch_release(mem);
            if(!ok) return false;
            *a=add(*a,k?neg(mul(c,j)):r);
            *b=add(*b,k?r:mul(c,j));
        }
        return true;
    }
    Wave w={phase,sine,cosine};
    bool ok=solve(scratch(sizeof(Work)),v,w,x,a,b,integer(1),proved,NULL);
    scratch_release(mem);
    return ok;
}
#ifdef CAS_GIII
E risch_wave_rates(E rate,Wave w,E x,const QPoly *gauge,bool *proved) {
    E u=w.u,a,b;
    w.u=diff(u,x);
    if(!solve(scratch(sizeof(Work)),rate,w,x,&a,&b,integer(1),proved,gauge))
        return 0;
    return add(mul(a,unary(SIN,u)),mul(b,unary(COS,u)));
}
#endif
bool wave_pair(E phase,E sine,E cosine,E x,E *a,E *b,bool *proved) {
    return wave_mode(z(),phase,sine,cosine,x,a,b,proved);
}
E wave_rde(E f,E x,bool *proved) {
    Wave v;
    E a,b,h=z();
    if(op(f)==MUL && (op(left(f))==EXP || op(right(f))==EXP)) {
        bool l=op(left(f))==EXP;
        h=left(l?left(f):right(f));
        f=l?right(f):left(f);
    }
    if(!wave_collect(f,x,&v,false) || !v.u) return 0;
    /* The harmonic reducer combines the rational exponential modes. */
    QFrac r;
    if(!isint(h,0) && qf_read(v.u,x,&r)) return 0;
    if(!wave_mode(h,v.u,v.s,v.c,x,&a,&b,proved)) return 0;
    return mul(unary(EXP,h),add(mul(a,unary(SIN,v.u)),mul(b,unary(COS,v.u))));
}
