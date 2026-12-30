/* A nonzero holomorphic differential on the smooth projective
   normalization of an algebraic curve has no elementary primitive.
   In Liouville's formula the exact part cannot have any poles, as a
   derivative there would have order <= -2. Taking logarithms with
   Q-independent coefficients, zero residues imply each logarithmic
   argument has trivial divisor; all terms would vanish.

   If e is a local ramification index, dx has order e-1 over finite
   points and -e-1 at infinity. Accumulate the finite denominator
   losses divided by e, retaining shared factors and multiplicities.
   They must be strictly below 1 at EVERY root. At infinity the net
   pole weight of the denominator must be strictly above 1. Neither
   estimate requires algebraic independence of the generators. */
#include "qfield.h"

#define O integer(1)
#define M integer(-1)
#define Z integer(0)
enum { NFACT=12, SIGNS=5, ALTS=2 };
typedef struct { QPoly n,u,v; } Choice;
typedef struct { QPoly p; E w; } Factor;
typedef struct {
    E x,growth;
    int n,steps,ns,choices;
    bool nested;
    Choice *either[ALTS];
    Factor a[NFACT];
    QPoly sign[SIGNS];
} Cover;
typedef struct { QPoly p,c;E e; } Term;

static bool poly(E f,E x,QPoly *p) {
    int d=polynomial_order(f,x);
    QFrac r;
    if(d<0 || d>ROOT_DEG || !qf_read(f,x,&r) || r.q.d ||
       !isint(r.q.c[0],1) || qp_zero(&r.p)) return false;
    *p=r.p;
    return true;
}
static bool put(Cover *s,const QPoly *p,E w) {
    if(op(w)!=NUM) return false;
    if(!p->d || isint(w,0)) return true;
    int i=0;
    while(i<s->n && s->a[i].p.d) i++;
    if(i==NFACT) return false;
    if(i==s->n) s->n++;
    s->a[i]=(Factor){*p,w};
    return true;
}
/* Split into a gcd-free basis, with one rational weight per support.
   For a repeated polynomial P, P/gcd(P,P') is square-free. Then
   splitting overlaps strictly decreases the sum of the degrees. */
static bool finite_test(Cover *s) {
    QPoly g,t;
    for(int i=0;i<s->n;i++) {
        Factor *a=s->a+i;
        if(a->p.d<2 || squarefree_mod(a->p.c,a->p.d)) continue;
        if(!qp_deriv(&t,&a->p) || !qp_gcd(&g,&a->p,&t)) return false;
        if(g.d && (!qp_div(&a->p,&a->p,&g) || !put(s,&g,a->w))) return false;
    }
    for(;;) {
        bool split=false;
        for(int i=0;i<s->n && !split;i++) for(int j=0;j<i;j++) {
            Factor *a=s->a+i,*b=s->a+j;
            if(!a->p.d || !b->p.d) continue;
            tick();
            if(scratch_available()<2048 || !qp_gcd(&g,&a->p,&b->p)) return false;
            if(!g.d) continue;
            E w=add(a->w,b->w);
            if(!qp_div(&a->p,&a->p,&g) || !qp_div(&b->p,&b->p,&g) ||
               !put(s,&g,w)) return false;
            split=true;break;
        }
        if(!split) break;
    }
    for(int i=0;i<s->n;i++) {
        E w=s->a[i].w;
        if(s->a[i].p.d && num(w)>=den(w)) return false;
    }
    return true;
}
static bool positive(Cover *s,const QPoly *p,bool flip) {
    if(!p->d && (num(p->c[0])<0)==flip) return true;
    QPoly q=*p;
    if(flip && !qp_scale(&q,M)) return false;
    for(int i=0;i<s->ns;i++) if(q.d==s->sign[i].d &&
        !memcmp(q.c,s->sign[i].c,(q.d+1)*sizeof(E))) return true;
    if(s->ns==SIGNS) return false;
    s->sign[s->ns++]=q;
    return true;
}
static int domain(const Cover *s) {
    const QPoly *p[SIGNS];
    bool plus=true,minus=true;
    for(int i=0;i<s->ns;i++) {
        p[i]=s->sign+i;
        int d=p[i]->d;
        bool neg=num(p[i]->c[d])<0;
        if(neg) plus=false;
        if(neg!=(d%2!=0)) minus=false;
    }
    if(plus || minus) return 1;
    return qp_common_interval(p,s->ns);
}
static E exponent(E f) {
    if(op(f)==SQRT) return rat(1,2);
    if(op(f)!=POW) return 0;
    E a=right(f);
    return cas_exact_num(a) && den(a)<=512 && num(a)>=-512 && num(a)<=512?a:0;
}
/* A term C(x) P(x)^a, a>0. Its sign away from zeros is the sign
   of C, except when both numerator and denominator of a are odd. */
static bool term(Cover *s,E f,E c,Term *t) {
    if(op(f)==NEG) { f=left(f); c=neg(c); }
    qp_set(&t->c,c);
    if(op(f)==MUL) {
        E l=left(f),r=right(f);
        if(!poly(l,s->x,&t->c)) {
            if(!poly(r,s->x,&t->c)) return false;
            r=l;
        }
        if(!qp_scale(&t->c,c)) return false;
        f=r;
    }
    E a=exponent(f);
    t->e=a?a:O;
    if(num(t->e)<=0 || !poly(a?left(f):f,s->x,&t->p)) return false;
    return (den(t->e)&1) || positive(s,&t->p,false);
}
static bool raised(QPoly *p,const Term *t,int m,bool flip,int *order) {
    int n=m/den(t->e)*num(t->e);
    if(n>ROOT_DEG || n*t->p.d+m*t->c.d>ROOT_DEG) return false;
    *order=n*t->p.d+m*t->c.d;
    qp_set(p,flip && (m&1)?M:O);
    for(int j=0;j<n;j++) if(!qp_mul(p,p,&t->p)) return false;
    for(int j=0;j<m;j++) if(!qp_mul(p,p,&t->c)) return false;
    return true;
}
static bool sign_poly(QPoly *p,const Term *t) {
    *p=t->c;
    return !(num(t->e)&den(t->e)&1) || qp_mul(p,p,&t->p);
}
static int sign_cell(Cover *s) {
    int ns=s->ns;
    bool unknown=false;
    for(int mask=0;mask<(1<<s->choices);mask++) {
        s->ns=ns;
        for(int j=0;j<s->choices;j++) {
            Choice *z=s->either[j];
            bool v=mask&(1<<j);
            if(!positive(s,&z->n,v) || !positive(s,v?&z->v:&z->u,false)) return -1;
        }
        int m=mark();
        int yes=domain(s);
        rewind_pool(m);
        if(yes==1) return 1;
        if(yes<0) unknown=true;
    }
    return unknown?-1:0;
}
static int gcd(int a,int b) {
    while(b) { int c=a%b; a=b;b=c; }
    return a;
}
/* S=U+V, U=c P^a, V=d Q^b. For m=lcm(den(a),den(b)),
   N=U^m-(-V)^m is a product of m integral conjugate factors,
   possibly repeated. Thus ord(S)<=ord(N) at finite points.
   At infinity every factor has pole weight <= k/m, so S has
   pole weight >= deg N-(m-1)k/m. This includes leading cancellation. */
static bool nested(Cover *s,E f,E w) {
    if(op(f)!=ADD && op(f)!=SUB) return false;
    Term u,v;
    if(!term(s,left(f),O,&u) || !term(s,right(f),op(f)==ADD?O:M,&v)) return false;
    int a=den(u.e),b=den(v.e),m=(a/gcd(a,b))*b;
    if(m<2 || m>ROOT_DEG) return false;
    int i,j;
    QPoly n,t;
    if(!raised(&n,&u,m,false,&i) || !raised(&t,&v,m,true,&j) ||
       !qp_addmul(&n,&t,0,M) || qp_zero(&n)) return false;
    if(!(den(w)&1)) {
        if(m&1) {
            /* Odd powers preserve the order U>-V. */
            if(!positive(s,&n,false)) return false;
        } else {
            /* N>0 means the sign of the sum is that of U, N<0
               that of V. N=0 is an isolated point. */
            QPoly l,r;
            if(!sign_poly(&l,&u) || !sign_poly(&r,&v)) return false;
            if(l.d || r.d) {
                if(s->choices==ALTS) return false;
                Choice *z=scratch_try(sizeof *z);
                if(!z) return false;
                *z=(Choice){n,l,r};
                s->either[s->choices++]=z;
            } else {
                bool u_neg=num(l.c[0])<0,v_neg=num(r.c[0])<0;
                if(u_neg && v_neg) return false;
                if(u_neg!=v_neg && !positive(s,&n,u_neg)) return false;
            }
        }
    }
    int k=i>j?i:j;
    E weight=num(w)>0?rat(m*n.d-(m-1)*k,m):rat(k,m);
    s->growth=cas_add_mul(s->growth,weight,w);
    s->nested=true;
    return op(s->growth)==NUM && (num(w)<0 || put(s,&n,w));
}
static bool factor(Cover *s,E f,bool inv) {
    if(--s->steps<0) return false;
    tick();
    if(op(f)==MUL || op(f)==DIV)
        return factor(s,left(f),inv) && factor(s,right(f),inv!=(op(f)==DIV));
    if(op(f)==NEG) return factor(s,left(f),inv);
    if(cas_exact_num(f)) return true;
    E e=exponent(f),w=e?e:O;
    E base=e?left(f):f;
    if(!inv) w=neg(w);
    if(op(w)!=NUM) return false;
    QPoly p;
    if(!poly(base,s->x,&p)) return nested(s,base,w);
    if(!(den(w)&1) && !positive(s,&p,false)) return false;
    s->growth=add(s->growth,cas_scale(p.d,w));
    return op(s->growth)==NUM && put(s,&p,w);
}
/* 1 holomorphic obstruction, -1 no real open arc, 0 undecided. */
int risch_hol627(E f,E x,E lo,E hi) {
    if((op(f)!=DIV && op(f)!=MUL && op(f)!=POW) || op(x)!=VAR ||
       (lo && hi) || scratch_available()<7800 ||
       (!contains_kind(f,SQRT) && !contains_kind(f,POW))) return 0;
    Cover *s=scratch_try(sizeof *s);
    if(!s) return 0;
    s->x=x;s->growth=Z;s->steps=40;
    if(!factor(s,f,false) || (!s->nested && s->n<2) || num(s->growth)<=den(s->growth)) return 0;
    if(lo || hi) {
        E at=lo?lo:hi;
        QPoly line={.d=1,.c={Z,lo?O:M}};
        if(op(at)==NUM) {
            line.c[0]=lo?neg(at):at;
            if(op(line.c[0])!=NUM || !positive(s,&line,false)) return 0;
        } else {
            int sign;
            E square=cas_cut_square(at,&sign);
            if(!square || !sign || !cas_exact_num(neg(square))) return 0;
            QPoly b={.d=2,.c={neg(square),Z,O}};
            if((sign>0)==(lo!=0)) {
                if(!positive(s,&line,false) || !positive(s,&b,false)) return 0;
            } else {
                /* Outside the two cuts require the specified sign
                   of x; between them either sign is admissible. */
                if(s->choices==ALTS) return 0;
                Choice *z=scratch_try(sizeof *z);
                if(!z) return 0;
                z->n=b; z->u=line; qp_set(&z->v,O);
                s->either[s->choices++]=z;
            }
        }
    }
    if(!finite_test(s)) return 0;
    int real=sign_cell(s);
    return real==1?1:!real?-1:0;
}

