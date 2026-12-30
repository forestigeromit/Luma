/* Exact local partial fractions without expanding the denominator.
   At a linear factor use T=z+h. At a quadratic factor write
   T=(z+h)^2+D, y=z+h. A T-adic digit is respectively a scalar
   or A+B y. Multiplication in this basis uses y^2=T-D. */
#include "qfield.h"
#include "literal733.h"

#define Z integer(0)
#define O integer(1)
enum { FACTORS=10, ORDER=24, TOTAL=96 };
typedef struct { E h,d; int n; } Block;
typedef struct { Block b[FACTORS]; int count,degree; E scale; } Chart;
static E sq(E a) { return cas_pow_int(a,2); }
static bool number(E a) { return op(a)==NUM || op(a)==WIDE; }

/* d=0 as a handle denotes a linear factor. A repeated root is
   just a linear divisor of twice the order. Merge identical factors
   before inversion, and reject a non-unit at any remaining overlap. */
static bool insert(Chart *c,E a,E b,E lead,int n) {
    int deg=lead?2:1,power=n;
    if(n<1 || n>ORDER || c->degree+n*deg>TOTAL) return false;
    if(!lead) lead=b;
    if(!number(lead) || isint(lead,0)) return false;
    E h=divide(deg==2?b:a,lead),d=0;
    if(deg==2) {
        h=divide(h,integer(2));
        d=sub(divide(a,lead),sq(h));
        if(!number(d)) return false;
        if(isint(d,0)) { d=0; n*=2; }
    }
    if(!number(h) || n>ORDER) return false;
    c->degree+=n*(d?2:1);
    if(!isint(lead,1)) {
        E k=cas_pow_int(lead,power);
        if(!number(k) || !number(c->scale=mul(c->scale,k))) return false;
    }
    for(int i=0;i<c->count;i++) if(c->b[i].h==h && c->b[i].d==d)
        return (c->b[i].n+=n)<=ORDER;
    if(c->count>=FACTORS) return false;
    c->b[c->count++]=(Block){h,d,n};
    return true;
}

/* Small arithmetic uses the normal constructors. The slow path
   cross-cancels wide integers before multiplying; zero as a handle
   means overflow, never an actual coefficient. */
static E lit_op(int k,E a,E b) {
    if(!a || !b) return 0;
    if(op(a)==NUM && op(b)==NUM) {
        if(k==DIV && !num(b)) return 0;
        E v=binary(k,a,b);
        if(op(v)!=REAL) return v;
    }
    return lit_combine733(k,a,b);
}
static E plus(E a,E b) { return lit_op(ADD,a,b); }
static E minus(E a,E b) { return lit_op(SUB,a,b); }
static E times(E a,E b) { return lit_op(MUL,a,b); }
static E over(E a,E b) { return lit_op(DIV,a,b); }
static E reduce_digit(E a,E b,E c) { return minus(a,times(b,c)); }
static E grow_digit(E a,E b,E c) { return plus(a,times(b,c)); }
/* P(y-h) mod T^n by Horner. Start with a single nonzero
   coefficient for a monomial numerator of arbitrarily large shift
   within this chart. No polynomial of degree deg(denominator) is built. */
static bool digits(E *r,const Block *b,const E *p,int degree,int shift) {
    int saved=mark();
    for(int j=0;j<2*b->n;j++) r[j]=Z;
    for(int i=degree;i>=-shift;i--) {
        tick();
        E v=i<0?Z:p[i];
        for(int j=2*(b->n-1);j>=0;j-=2) {
            E a=r[j],w=r[j+1];
            E k=j?r[j-(b->d?1:2)]:v;
            E t=reduce_digit(k,b->h,a);
            if(b->d) {
                t=reduce_digit(t,b->d,w);
                if(!(r[j+1]=reduce_digit(a,b->h,w))) return false;
            }
            if(!t) return false;
            r[j]=t;
        }
        cas_retain_many(saved,r,2*b->n);
    }
    return true;
}
/* Divide successive digits by one coprime factor A+B y+C T.
   Its inverse mod T is (A-B y)/(A^2+D B^2). The B*y term
   contributes a carry to the next digit. At a linear pole use
   the ordinary series division by A+B T+C T^2. */
static bool cancel(E *r,const Block *b,const Block *q) {
    E h=minus(q->h,b->h),a=h,w=O;
    if(!h) return false;
    if(q->d) {
        a=plus(times(h,h),q->d);
        if(b->d) a=minus(a,b->d);
        w=times(integer(2),h);
    }
    if(!a || !w) return false;
    E e=b->d?times(b->d,w):Z;
    E norm=b->d?grow_digit(times(a,a),e,w):a;
    if(!norm || isint(norm,0)) return false;
    int saved=mark();
    for(int k=0;k<q->n;k++) {
        tick();
        for(int j=0;j<2*b->n;j+=2) {
            E t=r[j],v=r[j+1];
            if(j) {
                t=reduce_digit(t,w,r[j-(b->d?1:2)]);
                if(q->d) {
                    if(b->d) { t=minus(t,r[j-2]);v=minus(v,r[j-1]); }
                    else if(j>=4) t=minus(t,r[j-4]);
                }
            }
            if(b->d) {
                E u=grow_digit(times(a,t),e,v);
                v=reduce_digit(times(a,v),w,t);
                if(!(r[j+1]=over(v,norm))) return false;
                t=u;
            }
            if(!(r[j]=over(t,norm))) return false;
        }
        cas_retain_many(saved,r,2*b->n);
    }
    return true;
}
/* Extract a leading minus across a complete block.  For a sum or
   difference both terms change sign. Never strip a denominator. */
E cas_flip732(E f) {
    int k=op(f);
    if(k==NEG) return left(f);
    if(number(f)) return num64(f)<0?neg(f):0;
    if(k!=ADD && k!=SUB && k!=DIV && k!=MUL) return 0;
    E t=cas_flip732(left(f));
    if(!t) return 0;
    E b=right(f);
    if(k==ADD) return sub(t,b);
    if(k==SUB) return add(t,b);
    if(k==DIV && integral(t) && integral(b)) return node(DIV,t,b);
    return binary(k,t,b);
}
static E join(E a,E b) {
    E t=cas_flip732(b);
    return t?sub(a,t):add(a,b);
}
/* One Hermite pass from the highest pole down. The real atan is
   normalized at +infinity when re-projecting a stored trace. */
static E primitive(E *r,const Block *b,E z,bool normalized) {
    E y=z?add(z,b->h):0,d=b->d,q=z && d?add(sq(y),d):y;
    E h=Z,carry=Z;
    for(int j=b->n-1;j>=0;j--) {
        tick();
        int i=2*(b->n-1-j);
        E v=plus(r[i],carry),w=r[i+1];
        if(!v) return 0;
        if(!j) {
            if(!z) return v;
            if(!d) return isint(v,0)?h:cas_add_mul(h,v,cas_log_abs(y));
            if(!isint(w,0)) {
                E k=over(w,integer(2));
                if(!k) return 0;
                h=cas_add_mul(h,k,num64(d)>0?unary(LOG,q):cas_log_abs(q));
            }
            if(!isint(v,0)) {
                E s=unary(SQRT,num64(d)>0?d:neg(d)),a;
                if(num64(d)>0) {
                    a=unary(ATAN,divide(y,s));
                    if(normalized) a=sub(a,divide(cas_pi(),integer(2)));
                } else a=divide(cas_log_abs(divide(sub(y,s),add(y,s))),integer(2));
                E k;
                if(number(s)) k=over(v,s);
                else if(op(s)==SQRT && number(v) && number(left(s))) {
                    E f=over(v,left(s));
                    k=f?mul(f,s):0;
                } else k=divide(v,s);
                if(!k) return 0;
                h=join(h,mul(k,a));
            }
            return h;
        }
        E t;
        if(d) {
            E m=over(v,times(integer(2*j),d)),k=over(w,integer(2*j));
            carry=times(integer(2*j-1),m);
            if(!k || !carry) return 0;
            if(!z) continue;
            t=sub(mul(m,y),k);
        } else t=over(v,integer(-j));
        if(!t) return 0;
        if(!isint(t,0)) {
            E u=op(t)==MUL?left(t):t;
            bool minus=op(t)==NEG || (number(u) && num64(u)<0);
            E a=divide(minus?neg(t):t,cas_pow_int(q,j));
            h=minus?sub(h,a):add(h,a);
        }
    }
    return 0;
}
static E reduce(const Chart *c,E z,const E *p,int degree,int shift,bool normalized) {
    if(c->count<2 || degree+shift>=c->degree || scratch_available()<6500) return 0;
    E y=Z;
    E term[FACTORS]={0};
    for(int i=0;i<c->count;i++) {
        const Block *b=c->b+i;
        if(!z && (!b->d || num64(b->d)<0)) continue;
        E r[2*ORDER];
        CasCheckpoint start=cas_checkpoint();
        if(!digits(r,b,p,degree,shift)) return 0;
        for(int j=0;j<c->count;j++) if(j!=i && !cancel(r,b,c->b+j)) return 0;
        E a=primitive(r,b,z,normalized);
        if(!a || contains_kind(a,REAL) || scratch_available()<3800) return 0;
        if(z) y=retain_expr(start.pool,join(y,a));
        else {
            /* atan((x+h)/sqrt(D))-pi/2 contributes -pi at -infinity.
               Keep the Hermite coefficient exact through the final
               recurrence. The other blocks have no constant jump. */
            int j=0;
            for(;j<i;j++) if(term[j]) {
                E d=c->b[j].d;
                E ratio=b->d==d?O:unary(SQRT,divide(b->d,d));
                if(!number(ratio) || isint(ratio,0)) continue;
                a=plus(term[j],over(a,ratio));
                if(!a) return 0;
                break;
            }
            term[j]=retain_expr(start.pool,a);
        }
    }
    if(!z) {
        double offset=0,norm=0;
        for(int j=0;j<c->count;j++) if(term[j]) {
            double u=numeric(term[j],0,0)/sqrt(scalar(c->b[j].d));
            offset-=u; norm+=fabs(u);
        }
        if(norm>1e5*fabs(offset)) return 0;
        double v=3.14159265358979323846*offset/scalar(c->scale);
        return isfinite(v)?real(v):0;
    }
    y=divide(y,c->scale);
    return contains_kind(y,REAL)?0:y;
}
static E grouped(E args,E z) {
    E rows=left(args),s=nth(args,2);
    if(cas_gap_marker(rows) || op(left(rows))!=LIST ||
       (op(s)!=LIST && (cas_exact_den(s)!=1 || num(s)<0 || num(s)>=TOTAL))) return 0;
    Chart c={.scale=O};
    for(E w=rows;w;w=right(w)) {
        E v=left(w);
        int n=length(v);
        if(n<3 || n>4 || cas_exact_den(left(v))!=1 ||
           !insert(&c,nth(v,1),nth(v,2),n==4?nth(v,3):0,num(left(v)))) return 0;
    }
    if(op(s)!=LIST) {
        E p=O;
        return reduce(&c,z,&p,0,num(s),true);
    }
    /* A product numerator uses rows [multiplicity, c0, ..., cd].
       Only expand this proper, bounded polynomial, never Q. */
    int d=0,saved=mark();
    E *p=scratch(c.degree*sizeof(E));
    p[0]=O;
    for(E u=s;u;u=right(u)) {
        E a=left(u);
        int k=length(a)-2;
        if(k<1 || cas_exact_den(left(a))!=1 || num(left(a))<1 ||
           num(left(a))>(c.degree-1-d)/k) return 0;
        for(int j=0;j<num(left(a));j++) {
            tick();
            for(int i=d+k;i>=0;i--) {
                E t=Z,h=right(a);
                for(int r=0;r<=i && r<=k;r++,h=right(h))
                    if(i-r<=d) t=cas_add_mul(t,left(h),p[i-r]);
                if(!number(t)) return 0;
                p[i]=t;
            }
            d+=k;
            cas_retain_many(saved,p,d+1);
        }
    }
    return reduce(&c,z,p,d,0,true);
}
E cas_trace_blocks732(E f) {
    return grouped(right(left(f)),left(left(f)));
}
double cas_trace_offset734(E args) {
    CasCheckpoint cp=cas_checkpoint();
    E v=grouped(args,0);
    double c=v?scalar(v):NAN;
    cas_rewind(cp.mem,cp.pool);
    return c;
}

/* A product of explicit rational factors also works before a trace
   exists. For symbolic endpoints require a global real-domain proof
   on every original factor, before any cancellation. */
static bool factors(Chart *c,E f,E x,bool bounds) {
    if(op(f)==MUL) return factors(c,left(f),x,bounds) && factors(c,right(f),x,bounds);
    int n=1;
    if(op(f)==POW) {
        if(cas_exact_den(right(f))!=1) return false;
        n=num(right(f));
        f=left(f);
    }
    int d=polynomial_order(f,x);
    if(d<1 || d>2 || n<1 || n>ORDER) return false;
    E *b=cas_dense_poly(f,x,&d);
    if(d<1 || !number(b[0]) || !number(b[1]) || (d==2 && !number(b[2]))) return false;
    if(bounds && (d!=2 || cas_strict_sign(sub(cas_scale(4,mul(b[0],b[2])),sq(b[1])))!=1))
        return false;
    return insert(c,b[0],b[1],d==2?b[2]:0,n);
}
E cas_blocks732(E f,E x,bool bounds) {
    E p=left(f),q=right(f);
    if(op(q)!=MUL || contains_kind(q,DIV) ||
       contains_kind(p,DIV) || cas_sum_parameters(f,x)) return 0;
    int m=polynomial_order(q,x);
    if(m<12 || m>TOTAL) return 0;
    bool monomial=!bounds && op(p)!=ADD && op(p)!=SUB;
    if(monomial && (m<24 || !(isint(p,1) || p==x ||
       (op(p)==POW && left(p)==x && cas_exact_den(right(p))==1)))) return 0;
    Chart c={.scale=O};
    int d=polynomial_order(p,x);
    if(d<0 || d>31 || d>=m || !factors(&c,q,x,bounds)) return 0;
    /* Large proper monomials already have a compact trace. Once its
       local factors are known, skip dense division and the general
       differential field search. Expansion stays in the display pass. */
    if(monomial) return c.count>=2?risch_trace(f,x,false):0;
    E *a=cas_dense_poly(p,x,&d);
    for(int i=0;i<=d;i++) if(!number(a[i])) return 0;
    return reduce(&c,x,a,d,0,false);
}

/* Do not round an exact endpoint merely because a rational partial
   sum has a denominator outside the native rational range. This
   evaluator is confined to the elementary primitive built above. */
static E endpoint(E y,E x,E v) {
    if(y==x) return v;
    int k=op(y);
    if(k<ADD) return y;
    E l=endpoint(left(y),x,v);
    E r=right(y)?endpoint(right(y),x,v):0;
    E a=r?binary(k,l,r):unary(k,l);
    return op(a)==REAL?node(k,l,r):a;
}
E cas_blocks_interval732(E y,E x,E lo,E hi) {
    E a=contains_kind(lo,REAL)?subst(y,x,lo):endpoint(y,x,lo);
    E b=contains_kind(hi,REAL)?subst(y,x,hi):endpoint(y,x,hi);
    return sub(b,a);
}

/* A proper fraction P/Q^n may have several elementary residues even
   when P is not an exact rational derivative.  Factor only the small
   base, checking each divisor before using its local expansion. */
E cas_power_blocks755(E p,E base,E x,int n) {
    extern int rational_factor(const E *,int,E *);
    if(n<2 || n>ORDER || scratch_available()<7500) return 0;
    QFrac q;
    /* Long local expansions compete with the result tree in a small
       workspace. Leave the original compact path available there. */
    if(!qf_read(base,x,&q) || q.q.d || !isint(q.q.c[0],1) ||
       q.p.d<3 || n*q.p.d>TOTAL ||
       (n*q.p.d>64 && scratch_available()<28000)) return 0;
    Chart c={.scale=O};
    while(q.p.d>2) {
        tick();
        q.q.d=rational_factor(q.p.c,q.p.d,q.q.c);
        if(!q.q.d || !qp_div(&q.p,&q.p,&q.q) ||
           !insert(&c,q.q.c[0],q.q.c[1],q.q.d==2?q.q.c[2]:0,n)) return 0;
    }
    if(!insert(&c,q.p.c[0],q.p.c[1],q.p.d==2?q.p.c[2]:0,n)) return 0;
    int d;
    E *a=cas_dense_poly(p,x,&d);
    for(int i=0;i<=d;i++) if(!number(a[i])) return 0;
    return reduce(&c,x,a,d,0,false);
}
