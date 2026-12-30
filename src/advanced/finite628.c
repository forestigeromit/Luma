/* Exact logarithmic moments on a finite interval.

   u=x^n, or u=sin(c*x)^2 on a quarter wave, reduces the integrand to
   u^(a-1) (1-u)^(b-1) times a homogeneous polynomial in log u, log(1-u).
   Differentiate Beta(a,b) under the integral only for a,b>0. On the
   boundary, first cancel the pole as described in moments(). */
#include "integrate.h"

enum { ORDER=4 };
static E z(void) { return integer(0); }
static E o(void) { return integer(1); }

typedef struct {
    E x,h,n,rate,units,scale;
    bool wave;
    int order;
    E terms[ORDER+1]; /* indexed by the exponent of log x or log sin */
} Moment;
typedef struct { E p,q; } Powers;

/* Count *whole* quarter waves. Every factor has to have the same
   frequency and original real domain. Only absolute values and even
   integral powers are allowed to hide a change of sign. */
static bool wave_atom(Moment *m,Powers *w,int k,E u,E d,bool absolute) {
    if(cas_degrees()) {
        if(op(u)!=MUL || left(u)!=cas_pi() || op(right(u))!=DIV ||
           !isint(right(right(u)),180)) return false;
        u=left(right(u));
    }
    E rate=o();
    if(op(u)==MUL) {
        rate=left(u); u=right(u);
        if(rate==m->x) { E t=rate; rate=u; u=t; }
    } else if(op(u)==DIV && cas_exact_num(right(u))>0) {
        rate=divide(o(),right(u)); u=left(u);
    }
    if(u!=m->x || cas_exact_num(rate)<=0 || (m->rate && m->rate!=rate)) return false;
    m->rate=rate;
    E quarter=cas_degrees()?integer(90):divide(cas_pi(),integer(2));
    E count=divide(mul(rate,m->h),quarter);
    if(cas_exact_den(count)!=1 || num(count)<1 ||
       (!absolute && num(count)>(k==SIN?2:1))) return false;
    m->units=count;
    if(k!=COS) w->p=add(w->p,d);
    if(k!=SIN) w->q=binary(k==TAN?SUB:ADD,w->q,d);
    return true;
}

/* Parameter exponents can be arbitrary real polynomials. Avoid
   removing a domain restriction from e.g. ln(a) or a denominator. */
static bool real_power(E f,E x) {
    tick();
    int k=op(f);
    if(k==NEG) return real_power(left(f),x);
    if(k==ADD || k==SUB || k==MUL)
        return real_power(left(f),x) && real_power(right(f),x);
    if(k==DIV) return cas_exact_num(right(f)) && real_power(left(f),x);
    return k==NUM || (k==VAR && f!=x);
}

/* Positive monomials in the two endpoint factors. Nested real powers
   are combined only after their bases have been checked. */
static bool shape(Moment *m,Powers *w,E f,E d,bool absolute) {
    tick();
    int k=op(f);
    E u=left(f),v=right(f);
    if(isint(f,1)) return true;
    if(k==ABS) return shape(m,w,u,d,true);
    if(k==MUL || k==DIV)
        return shape(m,w,u,d,absolute) && shape(m,w,v,k==MUL?d:neg(d),absolute);
    if(k==SQRT || k==POW) {
        E power=k==SQRT?rat(1,2):v;
        if(!real_power(power,m->x)) return false;
        bool integral=cas_exact_den(power)==1;
        return shape(m,w,u,mul(d,power),integral && (absolute || num(power)%2==0));
    }
    if(m->wave)
        return (k==SIN || k==COS || k==TAN) && wave_atom(m,w,k,u,d,absolute);
    if(f==m->x) { w->p=add(w->p,d); return true; }
    if(k!=SUB || !isint(u,1)) return false;
    E n=v==m->x?o():0;
    if(left(v)==m->x) {
        if(op(v)==SQRT) n=rat(1,2);
        if(op(v)==POW && cas_exact_num(right(v))>0) n=right(v);
    }
    if(!n || (m->n && m->n!=n)) return false;
    m->n=n;
    w->q=add(w->q,d);
    return true;
}

/* log(A*B) and log(A/B) are expanded here, on the certified interval
   only. log(tan x) thus needs no separate integral table. */
static bool factors(Moment *m,Powers *w,E f,bool inverse) {
    tick();
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==NEG) { m->scale=neg(m->scale); return factors(m,w,a,inverse); }
    if(k==MUL || k==DIV)
        return factors(m,w,a,inverse) && factors(m,w,b,inverse!=(k==DIV));
    if(k==NUM) {
        m->scale=binary(inverse?DIV:MUL,m->scale,f);
        return op(m->scale)==NUM;
    }
    int j=1;
    if(k==POW && op(a)==LOG && cas_exact_den(b)==1) { f=a; j=num(b); }
    if(op(f)!=LOG) return shape(m,w,f,integer(inverse?-1:1),false);
    Powers t={z(),z()};
    if(inverse || j<=0 || j>ORDER-m->order ||
       !shape(m,&t,left(f),o(),false) || op(t.p)!=NUM || op(t.q)!=NUM) return false;
    while(j--) {
        m->order++;
        for(int i=m->order;i>=0;--i) {
            E q=i==m->order?z():mul(t.q,m->terms[i]);
            m->terms[i]=i?cas_add_mul(q,t.p,m->terms[i-1]):q;
            if(op(m->terms[i])!=NUM) return false;
        }
    }
    return true;
}

static int choose(int n,int r) {
    int c=1;
    for(int i=1;i<=r;++i) c=c*(n-i+1)/i;
    return c;
}

/* For a free exponent and a positive integral second argument,
   expand only the *finite* binomial; no gamma poles or formal 0/0. */
static E polynomial(E a,E b,int r,E c) {
    if(cas_exact_den(b)!=1 || num(b)<1 || num(b)>9) return 0;
    bool symbolic=contains_kind(a,VAR);
    if(!symbolic && cas_exact_num(a)<=0) return 0;
    int fact=1,n=num(b)-1;
    for(int i=1;i<=r;i++) fact*=-i;
    E sum=z();
    for(int k=0;k<=n;++k) {
        E v=divide(integer(choose(n,k)),cas_pow_int(add(a,integer(k)),r+1));
        sum=binary(k%2?SUB:ADD,sum,v);
    }
    E coeff=cas_scale(fact,c),v=mul(coeff,sum);
    if(!symbolic) return contains_kind(v,REAL)?0:v;
    if(op(coeff)!=NUM || isint(coeff,0)) return 0;
    E inf=node(INF,0,0);
    return piece(node(GT,a,z()),v,num(coeff)<0?neg(inf):inf);
}

/* Rational coefficients in 1,L,L^2,L^3,L^4,P,PL,PL^2,P^2,Z,ZL,
   L=ln 2, P=pi^2, Z=zeta(3). Every product has weight <=4 and
   at least one factor always comes from a log derivative, i.e.
   1,L,P,Z,P^2. P*P is the only non-additive index pair. */
enum { P=5, PP=8, Z=9, SIZE=11 };
typedef struct { E c[SIZE]; } Form;

static bool combine(Form *r,const Form *f,const Form *g,E c) {
    for(int i=0;i<SIZE;i++) if(f->c[i] && !isint(f->c[i],0)) {
        E s=mul(c,f->c[i]);
        for(int j=0;j<SIZE;j++) if(g->c[j] && !isint(g->c[j],0)) {
            int k=i==P && j==P?PP:i+j;
            if(k>=SIZE) return false;
            r->c[k]=cas_add_mul(r->c[k]?r->c[k]:z(),s,g->c[j]);
            if(op(r->c[k])!=NUM) return false;
        }
    }
    return true;
}

/* Twice the argument is an integer. The Euler constant cancels out
   of first derivatives of log Beta and is omitted. */
static bool psi(Form *f,int n,int r) {
    E harmonic=z();
    for(int k=2-n%2;k<n;k+=2) {
        harmonic=add(harmonic,cas_pow_int(rat(2,k),r));
        if(op(harmonic)!=NUM) return false;
    }
    if(r==1) {
        f->c[0]=harmonic;
        if(n%2) f->c[1]=integer(-2);
    } else {
        int factor=r==2?1:r==3?-2:6;
        f->c[0]=cas_scale(-factor,harmonic);
        f->c[r==2?P:r==3?Z:PP]=rat(factor*(n%2?(1<<r)-1:1),r==2?6:r==3?1:90);
    }
    return op(f->c[0])==NUM;
}

static E evaluate(const Form *f) {
    E result=z();
    for(int i=0;i<SIZE;i++) if(f->c[i] && !isint(f->c[i],0)) {
        int l=i<5?i:i<8?i-5:i==10;
        E v=i==PP?cas_pow_int(cas_pi(),4):i>=Z?zeta_integer(3):
            i>=P?cas_pow_int(cas_pi(),2):o();
        if(l) v=mul(v,cas_pow_int(unary(LOG,integer(2)),l));
        E c=f->c[i];
        result=binary(num(c)<0?SUB:ADD,result,divide(cas_scale(num(c)<0?-num(c):num(c),v),integer(den(c))));
    }
    return result;
}

static int idx(int i,int j) { return (i+j)*(i+j+1)/2+i; }

/* Normalized derivatives D_ij = d_a^i d_b^j B / B.
   Differentiate B'=B*(log B)' by Leibniz' rule. Mixed derivatives
   of log B come only from -log Gamma(a+b). */
static E moments(const Moment *m,int a,int b) {
    int r=m->order;
    /* If a=0, log(1-u)^j (j>0) removes the pole. Use
       B(a,b)=(1+b/a) B(a+1,b); b B(1,b)=1 so differentiation
       in b kills the singular part. Use symmetry at b=0. */
    bool flip=b<=0;
    if(flip) { int swap=a; a=b; b=swap; }
    bool pole=!a, shift=a<0;
    if(a<=0) {
        if((pole && r>=ORDER) || b<=0 || !isint(m->terms[flip?0:r],0)) return 0;
        a+=2;
    }
    int n=r+pole;
    Form *d=scratch_try((size_t)(idx(n,0)+1)*sizeof(Form));
    if(!d) return 0;
    d[0].c[0]=o();
    Form g[3][ORDER]={0};
    for(int k=1;k<=n;k++) {
        tick();
        Form t={0};
        if(!psi(&g[0][k-1],a,k) || !psi(&g[1][k-1],b,k) || !psi(&t,a+b,k)) return 0;
        for(int h=0;h<3;h++)
            if(!combine(&g[h][k-1],&t,d,integer(-1))) return 0;
        for(int i=0;i<=k;i++) {
            int j=k-i;
            for(int u=i?1:0;u<=i;u++)
                for(int v=i?0:1;v<=j;v++) {
                    int c=i?choose(i-1,u-1)*choose(j,v):choose(j-1,v-1);
                    Form *l=&g[u?(v?2:0):1][u+v-1];
                    if(!combine(&d[idx(i,j)],l,&d[idx(i-u,j-v)],integer(c))) return 0;
                }
        }
    }
    Form result={0};
    for(int i=0;i<=r;i++) {
        E scale=m->terms[flip?r-i:i];
        if(isint(scale,0)) continue;
        int j=r-i;
        if(!combine(&result,d,&d[idx(i,j)],scale)) return 0;
        if(shift) {
            /* At a=-1/2, differentiate 1+b/a directly: the kth
               derivative of 1/a here is -2^(k+1)*k!. The factor
               log(1-u)^j (j>0) makes all these moments convergent. */
            int q=-2;
            for(int k=0;k<=i;k++) {
                E c=cas_scale(q*choose(i,k),scale);
                if(!combine(&result,d,&d[idx(i-k,j)],mul(c,rat(b,2))) ||
                   !combine(&result,d,&d[idx(i-k,j-1)],cas_scale(j,c))) return 0;
                q*=2*(k+1);
            }
        }
        if(pole) {
            E c=divide(scale,integer(i+1));
            if(!combine(&result,d,&d[idx(i+1,j)],mul(c,rat(b,2))) ||
               !combine(&result,d,&d[idx(i+1,j-1)],cas_scale(j,c))) return 0;
        }
    }
    E c=o();
    while(a>2) { a-=2; c=mul(c,rat(a,a+b)); }
    while(b>2) { b-=2; c=mul(c,rat(b,a+b)); }
    if(op(c)!=NUM) return 0;
    E base=a+b==2?cas_pi():integer(a+b==3?2:1);
    if(m->wave && cas_degrees()) base=divide(cas_scale(180,base),cas_pi());
    return mul(mul(m->scale,c),mul(base,evaluate(&result)));
}

static E finite_logs(E f,E x,E hi) {
    Moment m={.x=x,.h=hi,.scale=o(),.wave=!isint(hi,1)};
    m.terms[0]=o();
    Powers w={z(),z()};
    if(!factors(&m,&w,f,false) || !m.order) return 0;
    E a=add(w.p,o()),b=add(w.q,o());
    int r=m.order;
    if(m.wave) {
        if(!m.rate) return 0;
        /* Bounds already include the frequency and the number of
           quarters. Each log(sin) or log(cos) contributes another 1/2. */
        a=divide(a,integer(2)); b=divide(b,integer(2));
        E length=divide(m.units,m.rate);
        m.scale=mul(mul(m.scale,length),rat(1,2<<r));
        if(op(f)==LOG && r==1 && isint(w.p,0) && isint(w.q,0))
            return mul(neg(add(m.terms[0],m.terms[1])),mul(hi,unary(LOG,integer(2))));
    } else {
        if(!m.n) return 0; /* retain the one-endpoint rules */
        if(r==1 && isint(m.n,1) && cas_exact_num(a)>0 && cas_exact_num(b)>0) {
            /* Keep the established first-derivative presentation. */
            extern E cas_improper_finite618(E,E,E,E);
            E v=cas_improper_finite618(f,x,z(),hi);
            if(v) return v;
        }
        a=divide(a,m.n);
        m.scale=divide(m.scale,m.n);
        for(int i=1;i<=r;i++)
            m.terms[i]=divide(m.terms[i],cas_pow_int(m.n,i));
    }
    E s=cas_scale(2,a),t=cas_scale(2,b);
    if(cas_exact_den(s)==1 && cas_exact_den(t)==1 &&
       num(s)>=-1 && num(t)>=-1 && num(s)<=32 && num(t)<=32) {
        if(!m.wave && num(s)>=0 && num(t)>=0 && (!num(s) || !num(t))) {
            extern E cas_bound_moment(E,E,E,E);
            E old=cas_bound_moment(f,x,z(),hi);
            if(old) return old;
        }
        E value;
        if(num(s)<=0 && num(t)<=0) {
            /* 1/(u*(1-u)) = 1/u + 1/(1-u). Both must converge. */
            E left_part=moments(&m,num(s),num(t)+2);
            E right_part=moments(&m,num(s)+2,num(t));
            value=left_part && right_part?add(left_part,right_part):0;
        } else value=moments(&m,num(s),num(t));
        if(value && !contains_kind(value,REAL)) return value;
    }
    /* A single logarithm direction suffices for a free exponent.
       Interchanging endpoints exchanges a,b. */
    if(m.wave && cas_degrees()) m.scale=divide(cas_scale(180,m.scale),cas_pi());
    for(int i=1;i<r;i++) if(!isint(m.terms[i],0)) return 0;
    if(isint(m.terms[0],0)) return polynomial(a,b,r,mul(m.scale,m.terms[r]));
    if(isint(m.terms[r],0)) return polynomial(b,a,r,mul(m.scale,m.terms[0]));
    return 0;
}

E cas_finite628(E f,E x,E lo,E hi) {
    if(!isint(lo,0) || op(hi)==INF || contains_kind(hi,VAR) || !contains_kind(f,LOG) ||
       (!isint(hi,1) && !contains_kind(f,SIN) && !contains_kind(f,COS) &&
        !contains_kind(f,TAN))) return 0;
    CasCheckpoint frame=cas_checkpoint();
    E y=finite_logs(f,x,hi);
    scratch_release(frame.mem);
    return retain_expr(frame.pool,y);
}
