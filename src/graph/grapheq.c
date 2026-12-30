/* GrafEq-style relation plotting. See J. Tupper, SIGGRAPH 2001, sections
   8-11 and 14, https://www.dgp.toronto.edu/papers/jtupper_SIGGRAPH2001.pdf

   A pixel denotes a closed rectangle. Test the whole rectangle before
   looking for a witness inside it. Only use an intermediate-value argument
   on a known continuous branch. Unresolved pixels are counted separately.
   The calculator uses binary64 and OpenLibm, two interval components and a
   bounded subpixel pass. These are numerical enclosures, not certified
   directed-rounding bounds for arbitrary transcendental expressions. */
#include "graph.h"
#include "qfield.h"

typedef struct { double lo,hi; } Range;
/* One register per reachable node in the CAS DAG, in topological order.
   n=0 means nowhere defined. cut means partial domain or possible jump. */
typedef struct {
    Range part[2];
    uint8_t n,cut,k,a,b,c,axes,parity;
} Reg;
enum { TRIG_SIZE=64 };
typedef struct { double arg,value; int kind; } Trig;
typedef struct {
    Reg *r;
    Range *slope;
    Trig *cache;
    int count,relation,extra,deep,quota,cross;
    const Graph *mixed;
    E lhs,rhs;
    const Range *clip;
} Program;

enum { GX=240, GY, SQUARE, FIXED, UNIT, PROJECT, MAX_REG=255 };
_Static_assert(MAX_REG<256,"Graph register indices must fit in one byte");
static const double pi=3.14159265358979323846;
static double smaller(double a,double b) { return a<b?a:b; }
static double larger(double a,double b) { return a>b?a:b; }
static Range point(double x) { return (Range){x,x}; }
static bool has_zero(Range a) { return a.lo<=0 && a.hi>=0; }
static bool extremum(int k) { return k==MIN_FN || k==MAX_FN; }

/* Widen nonzero finite endpoints by a few ulps. Preserve structural zeros
   at extrema, e.g. the minimum of x^2 on a box straddling x=0. */
static double upper(double x) {
    union { double d; uint64_t u; } t={x};
    uint64_t mag=t.u & UINT64_C(0x7fffffffffffffff);
    if(!mag || mag>=UINT64_C(0x7ff0000000000000)) return x;
    if(t.u>>63) t.u-=mag<4?mag:4;
    else if(mag>=UINT64_C(0x7feffffffffffffc)) return INFINITY;
    else t.u+=4;
    return t.d;
}
static Range widen(double lo,double hi) { return (Range){-upper(-lo),upper(hi)}; }
static void put(Reg *z,Range a) {
    if(a.lo>a.hi) return;
    if(isnan(a.lo)||isnan(a.hi)) { a=(Range){-INFINITY,INFINITY}; z->cut=1; }
    if(!z->n) { z->n=1; z->part[0]=a; return; }
    Range l=z->part[0];
    z->cut=1;
    if(z->n==1 && (l.hi<a.lo || a.hi<l.lo)) {
        z->part[0]=l.lo<a.lo?l:a;
        z->part[1]=l.lo<a.lo?a:l;
        z->n=2;
        return;
    }
    /* Merge an overlapping component into the proper branch, keeping gaps
       intact. If there are three disjoint pieces, retain the wider gap. */
    if(z->n==2) {
        Range h=z->part[1];
        if(a.hi<h.lo && (a.lo<=l.hi || a.lo-l.hi<=h.lo-a.hi)) {
            z->part[0]=(Range){smaller(l.lo,a.lo),larger(l.hi,a.hi)};
            return;
        }
        if(a.lo>l.hi) {
            z->part[1]=(Range){smaller(h.lo,a.lo),larger(h.hi,a.hi)};
            return;
        }
    }
    /* cut prevents invoking continuity across a gap lost in the hull. */
    z->part[0]=(Range){smaller(l.lo,a.lo),larger(z->part[z->n-1].hi,a.hi)};
    z->n=1;
}
static Range absolute(Range a) {
    if(a.lo>=0) return a;
    if(a.hi<=0) return (Range){-a.hi,-a.lo};
    return (Range){0,larger(-a.lo,a.hi)};
}
static Range product(Range a,Range b) {
    if(a.lo==a.hi) {
        if(a.lo==0) return point(0);
        if(a.lo==1) return b;
        return a.lo<0?widen(a.lo*b.hi,a.lo*b.lo):widen(a.lo*b.lo,a.lo*b.hi);
    }
    if(b.lo==b.hi) return product(b,a);
    double ll=a.lo*b.lo,lh=a.lo*b.hi,hl=a.hi*b.lo,hh=a.hi*b.hi;
    /* Zero times an infinite endpoint is a limiting zero. */
    if(isnan(ll)) ll=0;
    if(isnan(lh)) lh=0;
    if(isnan(hl)) hl=0;
    if(isnan(hh)) hh=0;
    return widen(smaller(smaller(ll,lh),smaller(hl,hh)),
                 larger(larger(ll,lh),larger(hl,hh)));
}
static void quotient(Reg *z,Range a,Range b) {
    if(!has_zero(b)) {
        put(z,product(a,widen(1/b.hi,1/b.lo)));
        return;
    }
    z->cut=1;
    if(b.lo<0) put(z,product(a,widen(-INFINITY,1/b.lo)));
    if(b.hi>0) put(z,product(a,widen(1/b.hi,INFINITY)));
}

/* Integer and fixed rational exponents get a parity tag during compilation.
   On the negative half-axis, a reduced odd denominator has a real branch. */
enum { NONNEG=0, EVEN=1, ODD=2, MIXED=3 };
static double magpow(double x,double p) {
    if(p==1) return x;
    if(p==2) return x*x;
    if(p==3) return x*x*x;
    if(p==0.5) return sqrt(x);
    return pow(x,p);
}
static void exponent(Reg *z,Range a,Range b) {
    if(z->c==MIXED) {
        /* Distinct exponents can have distinct real branches on x<0.
           Refine the condition before trusting either sign. */
        if(a.lo<0) { z->cut=1; put(z,(Range){-INFINITY,INFINITY}); return; }
        z->c=NONNEG;
    }
    if(b.lo==b.hi || z->c!=NONNEG) {
        double p=fabs(b.lo+(b.hi-b.lo)*0.5);
        if(p==0) {
            if(a.lo==0 && a.hi==0) return;
            if(has_zero(a)) z->cut=1;
            put(z,point(1));
            return;
        }
        if(z->c==NONNEG && a.lo<0) {
            if(a.hi<0) return;
            a.lo=0; z->cut=1;
        }
        if(z->c==EVEN) a=absolute(a);
        double l=magpow(fabs(a.lo),p),h=magpow(fabs(a.hi),p);
        Range v=widen(a.lo<0?-l:l,a.hi<0?-h:h);
        if(b.lo<0) quotient(z,point(1),v);
        else put(z,v);
        return;
    }
    if(a.hi<0 || (a.hi==0 && b.hi<=0)) return;
    if(a.lo<0 || (a.lo==0 && b.lo<=0)) { a.lo=0; z->cut=1; }
    double ll=pow(a.lo,b.lo),lh=pow(a.lo,b.hi),hl=pow(a.hi,b.lo),hh=pow(a.hi,b.hi);
    put(z,widen(smaller(smaller(ll,lh),smaller(hl,hh)),
                larger(larger(ll,lh),larger(hl,hh))));
}

/* Adjacent cells re-use endpoints. Cache only exact argument matches,
   especially useful for software floating point on SuperH. */
static double trig(Trig *cache,int k,double x) {
    Trig *item=NULL;
    if(cache) {
        union { double d; uint32_t word[2]; } u={x};
        uint32_t h=u.word[0]^u.word[1];
        h^=h>>16; h^=h>>8;
        item=&cache[(h+k)&(TRIG_SIZE-1)];
        if(item->kind==k && item->arg==x) return item->value;
    }
    double result=k==TAN?tan(x):k==SIN?sin(x):cos(x);
    if(item) *item=(Trig){x,result,k};
    return result;
}
/* sin extrema, cos extrema and tan poles all occur at offset+k*pi.
   For large arguments the phase test loses precision, so keep both extrema. */
static void circular(Reg *z,Range a,Trig *cache) {
    if(fabs(a.lo)>1e12 || fabs(a.hi)>1e12 || a.hi-a.lo>=2*pi) {
        if(z->k==TAN) { z->cut=1; put(z,(Range){-INFINITY,INFINITY}); }
        else put(z,(Range){-1,1});
        return;
    }
    double l=trig(cache,z->k,a.lo),h=a.hi==a.lo?l:trig(cache,z->k,a.hi);

    double offset=z->k==COS?0:pi/2;
    double first=ceil(-upper((offset-a.lo)*(1/pi)));
    double last=floor(upper((a.hi-offset)*(1/pi)));
    if(z->k==TAN) {
        if(first>last) put(z,widen(l,h));
        else {
            z->cut=1;
            if(first<last) put(z,(Range){-INFINITY,INFINITY});
            else {
                put(z,widen(-INFINITY,h));
                put(z,widen(l,INFINITY));
            }
        }
        return;
    }
    Range v=widen(smaller(l,h),larger(l,h));
    v.lo=larger(v.lo,-1); v.hi=smaller(v.hi,1);
    if(first<=last && a.lo!=a.hi) {
        if(first<last || fmod(first,2)!=0) v.lo=-1;
        if(first<last || fmod(first,2)==0) v.hi=1;
    }
    put(z,v);
}
static double factorial(double x) {
    double f=1;
    while(x>1) f*=x--;
    return f;
}
static void unary_range(Reg *z,Range a,Trig *cache) {
    double l=a.lo,h=a.hi;
    switch(z->k) {
    case NEG: put(z,(Range){-h,-l}); break;
    case ABS: put(z,absolute(a)); break;
    case SQUARE:
        a=absolute(a); put(z,widen(a.lo*a.lo,a.hi*a.hi)); break;
    case SIN: case COS: case TAN: circular(z,a,cache); break;
    case ASIN: case ACOS:
        if(h<-1 || l>1) break;
        if(l<-1) { l=-1; z->cut=1; }
        if(h>1) { h=1; z->cut=1; }
        put(z,z->k==ASIN?widen(asin(l),asin(h)):widen(acos(h),acos(l)));
        break;
    case ATAN: put(z,widen(atan(l),atan(h))); break;
    case SINH: put(z,widen(sinh(l),sinh(h))); break;
    case COSH: {
        a=absolute(a);
        Range v=widen(cosh(a.lo),cosh(a.hi));
        v.lo=larger(v.lo,1);
        put(z,v); break;
    }
    case TANH: put(z,widen(tanh(l),tanh(h))); break;
    case EXP: {
        double high=exp(h);
        /* Complete underflow cannot be a witnessed root of exp(x). */
        if(high==0) { z->cut=1; high=0x1p-1022; }
        put(z,widen(exp(l),high));
        break;
    }
    case LOG:
        if(h<=0) break;
        if(l<=0) z->cut=1;
        put(z,widen(l<=0?-INFINITY:log(l),log(h)));
        break;
    case SQRT:
        if(h<0) break;
        if(l<0) { l=0; z->cut=1; }
        put(z,widen(sqrt(l),sqrt(h)));
        break;
    case STEP:
        if(l<0) put(z,point(0));
        if(has_zero(a)) put(z,point(.5));
        if(h>0) put(z,point(1));
        break;
    case FACT:
        if(l!=h) z->cut=1;
        l=ceil(larger(0,l)); h=floor(smaller(170,h));
        if(l<=h) put(z,h<=18?(Range){factorial(l),factorial(h)}:
                             widen(factorial(l),factorial(h)));
        break;
    }
}

enum { OUT,IN,MAYBE };
static int compare(int k,Range a,Range b) {
    if(k==GT) return compare(LT,b,a);
    if(k==GE) return compare(LE,b,a);
    if(k==LT) return a.hi<b.lo?IN:a.lo>=b.hi?OUT:MAYBE;
    if(k==LE) return a.hi<=b.lo?IN:a.lo>b.hi?OUT:MAYBE;
    if(a.hi<b.lo || b.hi<a.lo) return k==EQ?OUT:IN;
    if(a.lo==a.hi && b.lo==b.hi) return k==EQ?IN:OUT;
    return MAYBE;
}
static void binary_range(Reg *z,Range a,Range b) {
    switch(z->k) {
    case ADD: put(z,widen(a.lo+b.lo,a.hi+b.hi)); break;
    case SUB: put(z,widen(a.lo-b.hi,a.hi-b.lo)); break;
    case MUL: put(z,product(a,b)); break;
    case DIV: quotient(z,a,b); break;
    case POW: exponent(z,a,b); break;
    default: {
        int t=compare(z->k,a,b);
        if(t==MAYBE) { z->cut=1; put(z,(Range){0,1}); }
        else put(z,point(t));
    }}
}
static void evaluate(Reg *r,Reg *z,Range x,Range y,Trig *cache) {
    if(z->k==FIXED) return;
    z->n=z->cut=0;
    if(z->k==GX || z->k==GY) {
        z->n=1; z->part[0]=z->k==GX?x:y;
        return;
    }
    Reg *a=r+z->a,*b=r+z->b;
    if(!a->n) return;
    z->cut=a->cut;
    if(z->k==PIECE) {
        Range condition=a->part[0];
        bool yes=condition.lo!=0 || condition.hi!=0 || a->n>1;
        bool no=has_zero(condition) || (a->n>1 && has_zero(a->part[1]));
        z->parity=yes && no?MIXED:(yes?b:r+z->c)->parity;
        if(yes && no) z->cut=1;
        for(int i=0;i<2;i++) {
            if(i?!no:!yes) continue;
            Reg *branch=i?r+z->c:b;
            z->cut|=branch->cut;
            for(int j=0;j<branch->n;j++) put(z,branch->part[j]);
        }
        return;
    }
    if(z->k==PROJECT) {
        /* Inverse compositions have the identity enclosure, restricted
           to the inner domain. Keep undefined points and jumps. */
        z->cut=b->cut;
        for(int i=0;i<b->n;i++) {
            Range v=b->part[i];
            if(a->k==ASIN || a->k==ACOS) {
                if(v.lo>1 || v.hi< -1) continue;
                if(v.lo< -1) { v.lo=-1; z->cut=1; }
                if(v.hi>1) { v.hi=1; z->cut=1; }
            }
            if(a->k==LOG || a->k==SQRT) {
                if(v.hi<0 || (a->k==LOG && v.hi==0)) continue;
                if(v.lo<0 || (a->k==LOG && v.lo==0)) { v.lo=0; z->cut=1; }
            }
            put(z,v);
        }
        return;
    }
    if(z->k==UNIT) {
        /* Identity values still inherit the domains of both terms. */
        if(b->n) {
            z->cut=a->k==EXP?(r[a->a].cut|r[b->a].cut):(a->cut|b->cut);
            put(z,point(1));
        }
        return;
    }
    if(extremum(z->k)) {
        /* Both operands must exist, even if only one can attain the
           extremum. Each endpoint is selected, never rounded anew.
           Do not bridge a gap belonging to either input branch. */
        if(!b->n) return;
        z->cut|=b->cut;
        bool low=z->k==MIN_FN;
        for(int i=0;i<a->n;i++) for(int j=0;j<b->n;j++) {
            Range u=a->part[i],v=b->part[j];
            put(z,low?(Range){smaller(u.lo,v.lo),smaller(u.hi,v.hi)}:
                      (Range){larger(u.lo,v.lo),larger(u.hi,v.hi)});
        }
        return;
    }
    if(z->k==NEG || z->k>=SIN) {
        for(int i=0;i<a->n;i++) unary_range(z,a->part[i],cache);
        return;
    }
    if(!b->n) return;
    z->cut|=b->cut;
    /* Keep the denominator's domain checks above, including division
       by zero at an isolated point. Only cancel identical registers. */
    Reg *copy=NULL;
    if(z->k==MUL) {
        if(a->k==DIV && a->b==z->b) copy=r+a->a;
        else if(b->k==DIV && b->b==z->a) copy=r+b->a;
    } else if(z->k==DIV && b->k==DIV && b->a==b->b) copy=a;
    if(copy) {
        for(int i=0;i<copy->n;i++) put(z,copy->part[i]);
        return;
    }
    if(z->k==POW) {
        if(b->k==PIECE && b->parity==MIXED) {
            for(int i=0;i<2;i++) {
                Reg *v=r+(i?b->c:b->b);
                z->c=v->parity;
                for(int j=0;j<a->n;j++) for(int k=0;k<v->n;k++)
                    exponent(z,a->part[j],v->part[k]);
            }
            return;
        }
        z->c=b->parity;
    }
    if(z->k==SUB) {
        /* Discard common summands only after checking their domains.
           The inherited cut flag still rules out an IVT across a hole. */
        /* A common strictly monotone function preserves the sign
           comparison on its domain. Only discard it at the root. */
        if(z->c && a->k==b->k && (a->k==LOG || a->k==SQRT ||
                                  a->k==ASIN || a->k==ACOS)) {
            bool decreasing=a->k==ACOS;
            Reg *l=r+a->a,*h=r+b->a;
            a=decreasing?h:l;
            b=decreasing?l:h;
        }
        if(a->k==PROJECT && (r+a->b==b || (b->k==PROJECT && a->b==b->b))) a=b;
        if(b->k==PROJECT && r+b->b==a) b=a;
        if(a->k==SQUARE && b->k==SQUARE && a->a==b->a) a=b;
        else if(a->k==ADD && b->k==ADD && a->a==b->a) {
            a=r+a->b; b=r+b->b;
        } else if(a->k==ADD && b->k==ADD && a->b==b->b) {
            a=r+a->a; b=r+b->a;
        } else if(a->k==ADD && (r+a->a==b || r+a->b==b)) {
            a=r+(r+a->a==b?a->b:a->a); b=r;
        } else if(b->k==ADD && (r+b->a==a || r+b->b==a)) {
            b=r+(r+b->a==a?b->b:b->a); a=r;
        }
    }
    if(a==b && z->k!=POW && z->k!=ADD) {
        if(z->k==DIV && has_zero(a->part[0])) {
            if(a->n==1 && a->part[0].lo==a->part[0].hi) return;
            z->cut=1;
        }
        put(z,point(z->k==DIV || z->k==EQ || z->k==LE || z->k==GE));
        return;
    }
    for(int i=0;i<a->n;i++) for(int j=0;j<b->n;j++)
        binary_range(z,a->part[i],b->part[j]);
}

/* CAS handles need not be consecutive (saved variables may own most of
   the pool). Sort only reachable handles; children precede their parents. */
static int slot(E *ids,int *n,E id) {
    for(int j=0;j<*n;j++) if(ids[j]==id) return j;
    if(*n==MAX_REG) return fail("Implicit size");
    ids[*n]=id;
    return (*n)++;
}
/* Compile-time tags for an exact p/q, or (p/q)*pi. A zero denominator
   means "no tag". Never infer a rational by fitting a rounded real. */
typedef struct { int p,q; bool angle; } Rational;
static Rational reduced(int64_t a,int64_t b,bool angle) {
    if(!b) return (Rational){0};
    if(b<0) { a=-a; b=-b; }
    int64_t m=a<0?-a:a,n=b;
    while(n) { int64_t t=m%n; m=n; n=t; }
    a/=m; b/=m;
    if(a< -INT32_MAX || a>INT32_MAX || b>INT32_MAX) return (Rational){0};
    return (Rational){(int)a,(int)b,angle && a!=0};
}
static int exact_sqrt(int p) {
    int i=(int)sqrt(p);
    return i*i==p?i:-1;
}
static Rational exact_constant(int k,Rational a,Rational b) {
    if(!a.q) return (Rational){0};
    if(k==NEG || k==ABS) {
        if(k==NEG || a.p<0) a.p=-a.p;
        return a;
    }
    if(k==SQRT && !a.angle && a.p>=0) {
        int m=exact_sqrt(a.p),n=exact_sqrt(a.q);
        if(m>=0 && n>0) return (Rational){m,n,false};
    }
    if(k==SQUARE) { k=MUL; b=a; }
    if(!b.q) return (Rational){0};
    int64_t p=a.p,q=a.q,m=b.p,n=b.q;
    if(extremum(k) && (a.angle==b.angle || !p || !m))
        return (p*n<m*q)==(k==MIN_FN)?a:b;
    if(k==ADD || k==SUB) {
        if(a.angle!=b.angle && p && m) return (Rational){0};
        return reduced(p*n+(k==ADD?m:-m)*q,q*n,a.angle || b.angle);
    }
    if(k==MUL && !(a.angle && b.angle)) return reduced(p*m,q*n,a.angle || b.angle);
    if(k==DIV && (!b.angle || a.angle)) return reduced(p*n,q*m,a.angle && !b.angle);
    if(k==POW && !a.angle && !b.angle && n==1 && m>=-31 && m<=31 && (m>0 || p)) {
        Rational r={1,1,false};
        if(m<0) { p=a.q; q=a.p; m=-m; }
        for(int j=0;j<m && r.q;j++) r=reduced(r.p*p,r.q*q,false);
        return r;
    }
    return (Rational){0};
}
static void set_parity(Reg *z,Rational t) {
    Range v=z->part[0];
    if(!t.angle && t.q%2) z->parity=t.p%2?ODD:EVEN;
    else if(v.lo==v.hi && fabs(v.lo)<=INT32_MAX && v.lo==floor(v.lo))
        z->parity=((int)v.lo%2)?ODD:EVEN;
}
static void fold_constant(Reg *z,Rational *tags,int i) {
    Rational a=tags[z->a],b=tags[z->b];
    if(!z->n || z->cut) return;
    tags[i]=exact_constant(z->k,a,b);
    Rational t=tags[i];
    if(t.q && !t.angle) {
        double value=(double)t.p/t.q;
        z->part[0]=(t.q&(t.q-1))?widen(value,value):point(value);
    }
}
/* A tighter enclosure for total polynomials of degree at most two.
   In half-pixel coordinates X,Y the form is
   A X^2 + B XY + C Y^2 + D X + E Y + N/Q.
   Keep the constant separate: a very thin strip can then use a large
   denominator without inflating the other five coefficients. */
typedef struct {
    int d,e,n,q;
    uint8_t phase,accept;
    int8_t level;
    bool dense;
    const int *ticks;
} Phase;
typedef struct { int d,e,n,q; } Linear;
typedef struct {
    Linear cut,arm[2];
    uint8_t side[2],accept[2];
    bool both;
} Split;
typedef struct {
    union {
        struct { int a,b,c,d,e,n,q,det,u,v,vertex,accept,hole,horizontal; };
        Split split;
    };
    int dx,dy,clip;
    Phase phase;
    union { Phase alt; Linear axis; };
    int joint,shift;
    double spacing;
} Conic;
static const uint8_t masks[]={2,1,3,4,6,5}; /* = < <= > >= != */
static int sign_flag(int64_t z) { return z<0?1:z>0?4:2; }
static E dyadic(double v) {
    double t=v*65536;
    return fabs(t)<=INT32_MAX && t==(int)t?rat((int)t,65536):0;
}

static bool screen_form(const Graph *g,Conic *z,E *p,E denominator,int swap,int rel) {
    E u=dyadic(g->cx),v=dyadic(g->cy),l=dyadic(2*g->scale);
    if(!u || !v || !l || num(l)<=0) return false;
    /* Move integral pans to the tile to avoid adding a large offset
       to a narrow rational level. Do not infer an integer by proximity. */
    E h=mul(u,l),k=mul(v,l);
    int dx=0,dy=0;
    if(cas_exact_den(h)==1 && num(h)>=-60 && num(h)<=60) { dx=num(h); u=integer(0); }
    if(cas_exact_den(k)==1 && num(k)>=-60 && num(k)<=60) { dy=num(k); v=integer(0); }
    E a=p[swap?6:2],b=p[4],c=p[swap?2:6],d=p[swap?3:1],e=p[swap?1:3];
    E f=add(p[0],add(mul(u,add(d,add(mul(a,u),mul(b,v)))),
                      mul(v,cas_add_mul(e,c,v))));
    d=mul(l,add(d,add(mul(a,add(u,u)),mul(b,v))));
    e=mul(l,add(e,add(mul(c,add(v,v)),mul(b,u))));
    E coef[]={a,b,c,d,e};
    int common=1;
    for(int j=0;j<5;j++) {
        if(op(coef[j])!=NUM) return false;
        int h=common,k=den(coef[j]);
        while(k) { int r=h%k; h=k; k=r; }
        int t=den(coef[j])/h;
        if(common>INT32_MAX/t) return false;
        common*=t;
    }
    if(num(denominator)<0) common=-common;
    f=mul(integer(common),mul(l,mul(l,f)));
    if(op(f)!=NUM) return false;
    /* |X|,|Y|<=189. Corner magnitudes before the constant are at
       most 108000 M, edge discriminants at most 180000 M^2, and the
       stationary numerator at most 3 Q M^3 + 5 |N| M^2. The selected
       M keeps all signed products below 2^63, including for tiny N/Q. */
    int limit=den(f)<=1024?8192:128;
    int w[5];
    /* Homogeneous lines can have a large common scale, notably
       after two exponential or hyperbolic arguments are compared. */
    int64_t unit=1;
    if(!num(f) && !num(a) && !num(b) && !num(c)) {
        int64_t m=(int64_t)num(d)*(common/den(d)),n=(int64_t)num(e)*(common/den(e));
        if(m>=-limit && m<=limit && n>=-limit && n<=limit) m=n=0;
        while(n) { int64_t t=m%n; m=n; n=t; }
        if(m) unit=m<0?-m:m;
    }
    for(int j=0;j<5;j++) {
        int64_t k=(int64_t)num(coef[j])*(common/den(coef[j]))/unit;
        if(k>limit || k< -limit) return false;
        w[j]=(int)k;
    }

    *z=(Conic){.a=w[0],.b=w[1],.c=w[2],.d=w[3],.e=w[4],
               .n=num(f),.q=den(f),.accept=masks[rel-EQ],.dx=dx,.dy=dy};
    z->det=4*z->a*z->c-z->b*z->b;
    /* In screen units corner, edge and vertex values have denominators
       bounded by q times max(1,4|a|,4|c|,det). Convert a lower bound
       on their nonzero magnitudes back to the original units. */
    int h0=z->a<0?-z->a:z->a,h1=z->c<0?-z->c:z->c;
    int bound=4*(h0>h1?h0:h1);
    if(bound<z->det) bound=z->det;
    if(!bound) bound=1;
    double mag=upper((double)bound*z->q);
    mag=upper(mag*fabs((double)common));
    mag=upper(mag*fabs((double)num(denominator)));
    mag=upper(mag*upper(4*g->scale*g->scale));
    z->spacing=-upper(-1/mag);
    if(z->det>0) {
        z->u=z->b*z->e-2*z->c*z->d;
        z->v=z->b*z->d-2*z->a*z->e;
        int64_t k=(int64_t)z->c*z->d*z->d-(int64_t)z->b*z->d*z->e+
                  (int64_t)z->a*z->e*z->e;
        z->vertex=sign_flag((int64_t)z->det*z->n-k*z->q);
    }
    return true;
}
/* Extremal values occur at corners, stationary points on the four
   edges or an interior vertex. A flat critical line always reaches
   an edge. Each sign below is evaluated without a rounded division. */
static int edge(const Conic *z,int a,int b,int c,int l,int r,bool corners) {
    int mask=0;
    if(corners) {
        mask=sign_flag((int64_t)((a*l+b)*l+c)*z->q+z->n) |
             sign_flag((int64_t)((a*r+b)*r+c)*z->q+z->n);
    }
    int lo=2*a*l+b,hi=2*a*r+b;
    if((lo<0 && hi>0) || (lo>0 && hi<0)) {
        int64_t t=((int64_t)4*a*c-(int64_t)b*b)*z->q+(int64_t)4*a*z->n;
        mask|=sign_flag(a<0?-t:t);
    }
    return mask;
}
/* Exact periodic intervals. The screen phase in quarter turns is
     (d X + e Y + n) / q, X,Y in half-pixel units.
   Sine changes sign every two quarter turns. Tangent has period two
   but the odd integers are poles, not additional zeros. A nonconstant
   affine form attains every intermediate phase on a closed tile. */
static int phase_box(const Phase *z,int l,int r,int b,int t,const Phase *hole) {
    int lo=z->d*(z->d<0?r:l)+z->e*(z->e<0?t:b)+z->n;
    int hi=z->d*(z->d<0?l:r)+z->e*(z->e<0?b:t)+z->n;
    if(z->ticks) {
        lo=z->ticks[lo>>1];
        hi=z->ticks[hi>>1];
    }
    int half=z->phase==TAN?z->q:2*z->q,period=2*half;
    int u=lo%period,width=hi-lo;
    if(u<0) u+=period;
    if(hole) {
        /* tan(U)=tan(V): the lattice U-V=k*pi may meet only at a
           corner. Reject that point if U is an odd quarter turn.
           On a nontrivial segment independent U and V guarantee a
           nonpole, even when a whole edge attains the extreme. */
        if(width<period-u && u) return OUT;
        if(!z->d || !z->e || width>period || (u && width>period-u)) return MAYBE;
        for(int i=0;i<2;i++) if(!((i?hi:lo)%period)) {
            int x=(z->d<0)^i?r:l,y=(z->e<0)^i?t:b;
            int v=hole->d*x+hole->e*y+hole->n;
            if((v-hole->q)%(2*hole->q)) return MAYBE;
        }
        return OUT;
    }
    int signs;
    if(z->level) {
        int extremum=z->level>0?z->q:3*z->q;
        signs=z->level>0?1:4;
        if(!width && extremum==u) signs=2;
        else if(width>=(extremum>=u?extremum-u:extremum+period-u)) signs|=2;
    } else if(!width && (!u || u==half)) {
        if(u && z->phase==TAN) return OUT;
        signs=2;
    } else {
        int next=u<half?half-u:period-u;
        signs=u<half?4:1;
        if(width>next) signs|=5;
        if(!u || width>=period-u ||
           (z->phase!=TAN && u<=half && width>=half-u)) signs|=2;
    }
    if(!z->accept) return signs; /* exact factor signs for PHASE_PRODUCT */
    if(!(signs&z->accept)) return OUT;
    return signs&~z->accept?MAYBE:IN;
}
/* Two affine phases have a common zero iff two members of their
   zero-line families meet inside the SAME closed box. Phase shifts
   for cosine are already in n. Tangent poles are never zero lines.
   |d|,|e|,|n| <= 2^20; the products below fit in signed 64 bits. */
enum { PHASE_PAIR=3,LEVEL_UNION,LEVEL_MEET,LEVEL_SITES,LEVEL_SPLIT,SPLIT_UNION,PHASE_PRODUCT,LEVEL_BRANCH };
static bool few_lines(const Phase *z) {
    int d=z->d,e=z->e;
    return (d<0?-d:d)+(e<0?-e:e)<=4*z->q;
}
static int phase_first(const Phase *z,int l,int r,int b,int t,int *last) {
    int lo=z->d*(z->d<0?r:l)+z->e*(z->e<0?t:b);
    *last=z->d*(z->d<0?l:r)+z->e*(z->e<0?b:t);
    int step=2*z->q,delta=-(lo+z->n)%step;
    return lo+(delta<0?delta+step:delta);
}
static int phase_pair(const Phase *a,const Phase *v,int l,int r,int b,int t) {
    int h,k,i=phase_first(a,l,r,b,t,&h),j=phase_first(v,l,r,b,t,&k);
    if(i>h || j>k) return OUT;
    /* Force subdivision on large tiles; few_lines guarantees at most
       five candidates for each family on the final pixel. */
    if(h-i>8*a->q || k-j>8*v->q) return MAYBE;
    int64_t det=(int64_t)a->d*v->e-(int64_t)a->e*v->d;
    for(int64_t u=i;u<=h;u+=2*a->q) for(int64_t w=j;w<=k;w+=2*v->q) {
        int64_t x=u*v->e-w*a->e,y=w*a->d-u*v->d;
        /* For parallel nonconstant forms, x=y=0 means identical
           lines, each already known to cross this box. */
        if(det<0 ? (x<=l*det && x>=r*det && y<=b*det && y>=t*det)
                 : (x>=l*det && x<=r*det && y>=b*det && y<=t*det)) return MAYBE;
    }
    return OUT;
}
static int split_box(const Split *,int,int,int,int);
static int branch_signs(const Conic *,int,int,int,int);
static int conic_box(const Conic *z,int l,int r,int b,int t) {
    tick();
    if(z->phase.phase) {
        if(z->joint==PHASE_PAIR) return phase_pair(&z->phase,&z->alt,l,r,b,t);
        int a=phase_box(&z->phase,l,r,b,t,z->joint==2?&z->alt:NULL);
        if(z->joint==2 || !z->alt.phase) return a;
        int v=phase_box(&z->alt,l,r,b,t,NULL);
        if(z->joint==PHASE_PRODUCT) {
            /* Nonparallel zero lines. If one factor changes sign, an
               interior zero segment has a point off all zero lines of
               the other factor: both product signs occur nearby. Else
               the nonzero signs hold throughout the open rectangle.
               A zero on either closed edge is a product zero. */
            int signs=(a|v)&2;
            if(a&v&5) signs|=4;
            if(((a<<2)|(a>>2))&v&5) signs|=1;
            if(!(signs&z->accept)) return OUT;
            return signs&~z->accept?MAYBE:IN;
        }
        if(z->joint==1) return a==OUT || v==OUT?OUT:a==IN?v:a;
        if(a==IN) return IN;
        return v==OUT?a:v;
    }
    l+=z->dx; r+=z->dx; b+=z->dy; t+=z->dy;
    if(z->joint==LEVEL_SPLIT || z->joint==SPLIT_UNION) return split_box(&z->split,l,r,b,t);
    if(z->joint==LEVEL_SITES) {
        if(2*l<=z->u && z->u<=2*r && 2*b<=z->v && z->v<=2*t) return MAYBE;
        return 2*l<=z->d && z->d<=2*r && 2*b<=z->e && z->e<=2*t?MAYBE:OUT;
    }
    int signs=0;
    if(z->joint==LEVEL_BRANCH) signs=branch_signs(z,l,r,b,t);
    else for(int i=0;i<2;i++) {
        int y=i?t:b,x=i?r:l;
        signs|=edge(z,z->a,z->b*y+z->d,(z->c*y+z->e)*y,l,r,true);
        signs|=edge(z,z->c,z->b*x+z->e,(z->a*x+z->d)*x,b,t,false);
    }
    int64_t d=z->det;
    if(d>0 && l*d<=z->u && z->u<=r*d && b*d<=z->v && z->v<=t*d)
        signs|=z->vertex;
    if(z->hole && (signs==3 || signs==6)) {
        /* Only a single endpoint can realize zero in this affine case.
           For signs {-,0} it maximizes the form, otherwise minimizes. */
        int slope=z->horizontal?z->e:z->d;
        bool upper=(signs==3)==(slope>0);
        int end=z->horizontal?(upper?t:b):(upper?r:l);
        if(end-(z->horizontal?z->dy:z->dx)==z->hole) return OUT;
    }
    if(z->shift && (signs&2)) signs=(signs&5)|z->shift;
    if(signs==5) signs|=2; /* connected image, so both signs imply zero */
    if(!(signs&z->accept)) return OUT;
    return signs&~z->accept?MAYBE:IN;
}
typedef struct { E x; int remaining; bool two; } Variables;

/* Accept only a total polynomial. In particular, cancelling
   a variable denominator or replacing u^0 could fill a hole at u=0.
   Small dyadic literals such as 0.25 can be lifted without rounding. */
static E polynomial_node(E f,Variables *v,int depth,int *degree) {
    if(--v->remaining<0) return 0;
    *degree=0;
    int k=op(f);
    if(k==NUM) return f;
    if(k==VAR) {
        *degree=1;
        if(!v->x) v->x=f;
        if(v->x==f) return f;
        /* Kronecker substitution Y=X^3. The total-degree check below
           guarantees distinct slots 0,1,2,3,4,6 for the six monomials. */
        v->two=true;
        return node(POW,v->x,integer(3));
    }
    if(k==REAL) return dyadic(scalar(f));
    E b=right(f);
    if(depth>=15 || k<ADD || k>NEG ||
       (k==POW && !(isint(b,1) || isint(b,2))) ||
       (k==DIV && op(b)!=NUM && op(b)!=REAL)) return 0;
    int m,n=0;
    E u=polynomial_node(left(f),v,depth+1,&m);
    if(!u) return 0;
    E w=b?polynomial_node(b,v,depth+1,&n):0;
    if(b && !w) return 0;
    *degree=k==POW?m*num(b):k==MUL?m+n:m>n?m:n;
    return u==left(f) && w==b?f:node(k,u,w);
}

/* A*x^2+B*x+C has the sign of A times ((x+h)^2-d).
   Isolating the square removes dependency on two copies of x and
   exposes exact tangencies, including at closed pixel boundaries. */
static bool center_quadratic(const Graph *g,Conic *z,E *lhs,E *rhs,int rel,bool pair) {
    /* Keep this optional prepass small. Larger inputs retain the
       original enclosure and interval derivative path. */
    int start=mark(),m,n,degree;
    Variables vars={.remaining=48};
    E p[ROOT_DEG+1],q[ROOT_DEG+1];
    E f=polynomial_node(*rhs?node(SUB,*lhs,*rhs):*lhs,&vars,0,&degree);
    E x=vars.x?vars.x:pair?g->u:0;
    if(f && x && (!vars.two || degree<=2) && rational_parts(f,x,p,&m,q,&n) && !n) {
        /* One-axis comparisons need exact endpoints too. A rounded
           interval for 18*X<1 otherwise includes the column whose
           left edge is precisely 1/18 at the default scale. */
        if(degree<=2) {
            for(int i=m+1;i<=6;i++) p[i]=integer(0);
            bool ready=screen_form(g,z,p,q[0],x!=g->u,rel);
            if(ready || vars.two || pair) {
                rewind_pool(start);
                return ready;
            }
            /* Retain the one-variable centering fallback for views
               or coefficients outside the exact screen chart. */
        }
        if(m!=2) { rewind_pool(start); return false; }
        E h=divide(p[1],mul(integer(2),p[2]));
        E d=sub(mul(h,h),divide(p[0],p[2]));
        if(op(h)==NUM && op(d)==NUM) {
            E u=node(ADD,x,h),form=node(MUL,u,u);
            /* Exact linear factors retain endpoint zeroes at either
               root instead of widening the final subtraction. */
            if(num(d)>0) {
                int i=exact_sqrt(num(d)),j=exact_sqrt(den(d));
                if(i>=0 && j>0) {
                    E a=rat(i,j);
                    E lo=add(h,a),hi=sub(h,a);
                    if(op(lo)==NUM && op(hi)==NUM) {
                        form=node(MUL,node(ADD,x,lo),node(ADD,x,hi));
                        d=integer(0);
                    }
                }
            }
            bool positive=(num(p[2])<0)==(num(q[0])<0);
            *lhs=positive?form:d;
            *rhs=positive?d:form;
            return false;
        }
    }
    rewind_pool(start);
    return false;
}
/* P(X)/Q(X)=Y with Q linear and Q dividing P exactly. A line may
   touch a closed tile at just one corner, so retain the removed point
   instead of plotting the cancelled rational function everywhere. */
static bool line_with_hole(const Graph *g,Conic *z,E lhs,E rhs) {
    if(op(rhs)==DIV) { E t=lhs; lhs=rhs; rhs=t; }
    if(op(lhs)!=DIV || (rhs!=g->u && rhs!=g->v)) return false;
    Variables vars={.remaining=24};
    int d;
    E v=polynomial_node(right(lhs),&vars,0,&d);
    if(!v || d!=1 || vars.two || vars.x==rhs) return false;
    E u=polynomial_node(left(lhs),&vars,0,&d);
    if(!u || d!=2 || vars.two) return false;
    QPoly p,q,line;
    if(!rational_parts(node(DIV,u,v),vars.x,p.c,&p.d,q.c,&q.d) ||
       p.d!=2 || q.d!=1 || !qp_div(&line,&p,&q)) return false;
    bool swap=rhs==g->u;
    E f[7]={neg(line.c[0]),neg(line.c[1]),integer(0),integer(1)};
    f[4]=f[6]=f[2];
    if(!screen_form(g,z,f,f[3],swap,EQ)) return false;
    E root=divide(neg(q.c[0]),q.c[1]);
    E h=mul(dyadic(2*g->scale),sub(root,dyadic(swap?g->cy:g->cx)));
    if(op(h)!=NUM) return false;
    if(den(h)==1) {
        z->hole=num(h);
        z->horizontal=swap;
    }
    return true;
}
/* Extract exactly one pi from every summand. The total-polynomial
   check below rejects remaining pi factors and variable denominators. */
static E strip_pi(E f,int depth) {
    int k=op(f);
    if(k==PI) return integer(1);
    if(depth==12 || k<ADD || k>NEG || k==POW) return 0;
    E l=left(f),r=right(f),a=strip_pi(l,depth+1);
    if(k==MUL && !a) {
        a=strip_pi(r,depth+1);
        return a?node(MUL,l,a):0;
    }
    if(!a) return 0;
    if(k==ADD || k==SUB) {
        r=strip_pi(r,depth+1);
        if(!r) return 0;
    }
    return node(k,a,r);
}

static bool integer_phase(const Graph *g,Phase *z,E f,int level,int rel,E a,E b,E bias) {
    E x=dyadic(g->cx),y=dyadic(g->cy),s=dyadic(g->scale);
    if(!x || !y || !s || num(s)<=0) return false;
    E c=mul(integer(2),add(bias,add(mul(a,x),mul(b,y))));
    if(op(f)==COS) c=add(c,integer(1));
    E vct[]={divide(a,s),divide(b,s),c};
    int common=1,w[3];
    for(int i=0;i<3;i++) {
        if(op(vct[i])!=NUM) return false;
        int h=den(vct[i]),k=common;
        while(k) { int t=h%k; h=k; k=t; }
        int t=den(vct[i])/h;
        if(common>(1<<25)/t) return false;
        common*=t;
    }
    /* Keep all phase differences and periods within signed 32 bits. */
    for(int i=0;i<3;i++) {
        int64_t a=(int64_t)num(vct[i])*(common/den(vct[i]));
        if(a< -(1<<20) || a>(1<<20)) return false;
        w[i]=(int)a;
    }
    int radius=(w[0]<0?-w[0]:w[0])+(w[1]<0?-w[1]:w[1]);
    *z=(Phase){.phase=op(f),.level=level,.d=w[0],.e=w[1],.n=w[2],
               .q=common,.accept=masks[rel-EQ],.dense=!level && radius>common};
    return true;
}

/* A pan by an integer pixel count stores count/scale. Recover
   that count only if it round-trips through the identical division. */
static double pan_position(double x,double scale) {
    double u=x*scale,v=floor(u+0.5);
    return v/scale==x?v:u;
}
/* For general zoom factors (e.g. 8/3), a common exact denominator
   for the viewport need not fit. An affine phase still has only a
   small, discrete set of extrema on all possible screen tiles. With
   (a,b)=unit*(d,e) and odd half-pixel edges X,Y, all extrema are at
   projections d*X+e*Y of the same parity. Tabulate quarter turns once:
   2*k is the boundary k, 2*k+1 the open interval (k,k+1). This keeps
   corner contacts and strict inequalities distinct. Only use this for
   tests of signs, never for intersecting two zero-line families. */
static bool screen_phase(const Graph *g,Phase *z,E f,int level,int rel,E a,E b,E bias,bool extra_pi) {
    if(op(a)!=NUM || op(b)!=NUM || op(bias)!=NUM) return false;
    int64_t x=(int64_t)num(a)*den(b),y=(int64_t)num(b)*den(a);
    int64_t h=x<0?-x:x,k=y<0?-y:y;
    while(k) { int64_t t=h%k; h=k; k=t; }
    if(!h) return false;
    int64_t u=x/h,v=y/h;
    enum { MAX_PROJECTION=1024 };
    if(u< -MAX_PROJECTION || u>MAX_PROJECTION || v< -MAX_PROJECTION || v>MAX_PROJECTION)
        return false;
    int d=u,e=v,m=(GW+1)*(d<0?-d:d)+(GH+1)*(e<0?-e:e);
    if(m>MAX_PROJECTION) return false;
    double unit=(double)h/((double)den(a)*den(b));
    double factor=extra_pi?pi:1;
    double step=unit*factor/g->scale;
    double offset=2*(d*pan_position(g->cx,g->scale)+e*pan_position(g->cy,g->scale));
    double shift=2*scalar(bias)*factor+(op(f)==COS);
    /* A distant pan can span many times more pixels than phase turns.
       Only the latter is converted to int. Keep enough binary64 bits
       for every integer half-pixel projection before scaling. */
    if(!(step>0) || !isfinite(offset) || fabs(offset)>0x1p48 ||
       !(step*(m+fabs(offset))+fabs(shift)<1e8)) return false;
    int *ticks=scratch_try((m+1)*sizeof(int));
    if(!ticks) return false;
    for(int i=0;i<=m;i++) {
        double value=step*((2*i-m)+offset)+shift;
        int base=(int)value;
        ticks[i]=2*base+(value>base)-(value<base);
    }
    *z=(Phase){.phase=op(f),.level=level,.d=d,.e=e,.n=m,.q=2,
               .accept=masks[rel-EQ],.ticks=ticks,
               .dense=!level && step*((d<0?-d:d)+(e<0?-e:e))>upper(1)};
    return true;
}

static __attribute__((noinline)) bool phase_form(const Graph *g,Phase *z,
    E f,int level,int rel,bool endpoint) {
    E arg=strip_pi(left(f),0);
    if(!arg) return false;
    /* In degree mode a formula containing pi has a second factor
       from converting the angle to radians. Factor it out only if
       every summand shares it, and keep it in the screen projection.
       Such phases never enter the integer-lattice intersection code. */
    bool extra_pi=endpoint && contains_kind(arg,PI);
    if(extra_pi && !(arg=strip_pi(arg,0))) return false;
    Variables v={.remaining=40};
    int d,m,n;
    E u=polynomial_node(arg,&v,0,&d),p[ROOT_DEG+1],q[ROOT_DEG+1];
    if(!u || d!=1 || !v.x || !rational_parts(u,v.x,p,&m,q,&n) || n || m>3)
        return false;
    for(int i=m+1;i<=3;i++) p[i]=integer(0);
    E a=divide(p[v.x==g->u?1:3],q[0]),b=divide(p[v.x==g->u?3:1],q[0]);
    E bias=divide(p[0],q[0]);
    if(!extra_pi && integer_phase(g,z,f,level,rel,a,b,bias)) return true;
    return endpoint && screen_phase(g,z,f,level,rel,a,b,bias,extra_pi);
}

/* Expose repeated zeros before phase identities or comparisons are
   compiled. Only strip operations with exactly the same zero set. */
static E zero_base(E a) {
    while(op(a)==ABS || (op(a)==POW && op(right(a))==NUM &&
          num(right(a))>0 && den(right(a))==1) ||
          (op(a)==MUL && left(a)==right(a))) a=left(a);
    return a;
}
static bool nonnegative(E u) {
    E t=right(u);
    return op(u)==ABS || (op(u)==MUL && left(u)==t) ||
           (op(u)==POW && cas_exact_den(t)==1 && num(t)>0 && !(num(t)%2));
}
static E phase_delta(E a,E b) {
    if((op(a)==ADD || op(a)==SUB) && left(a)==b)
        return op(a)==ADD?right(a):node(NEG,right(a),0);
    if((op(b)==ADD || op(b)==SUB) && left(b)==a)
        return op(b)==SUB?right(b):node(NEG,right(b),0);
    return node(SUB,a,b);
}
/* Correlated level sets. Each Q has a connected image on a closed
   tile. For two levels of one Q, open/closed strip membership follows
   exactly from testing its range against both bounds. In contrast,
   two arbitrary ranges need not attain their zeros at the same point. */
static int reverse_order(int rel) {
    return rel==EQ || rel==NE?rel:rel<GT?rel+2:rel-2;
}
static Rational scaled_constant(const Conic *a,int k) {
    return reduced((int64_t)a->n*k,a->q,false);
}
static Rational coordinate(const Conic *a,const Conic *b,int m,int n,int d) {
    Rational l=scaled_constant(a,m),r=scaled_constant(b,n);
    return exact_constant(DIV,exact_constant(SUB,l,r),(Rational){d,1,false});
}
/* For rY^2+lY+v on integer endpoints, every candidate extremum
   before adding v is an integer multiple of 1/(4|r|). When the
   exact rational v overflows, keep a representative in the SAME
   open gap, but only if an outward enclosure lies strictly inside.
   Never round a possible contact to an equality. */
static Range fraction_box(Rational a) {
    double v=(double)a.p/a.q;
    return widen(v,v);
}
static Rational between_levels(Rational t,Rational u,Rational c,int r) {
    int scale=r?4*(r<0?-r:r):1;
    Range a=product(fraction_box(t),fraction_box(u)),b=fraction_box(c);
    Range z=product(widen(a.lo+b.lo,a.hi+b.hi),point(scale));
    double n=floor(z.lo);
    if(fabs(n)>1000000000 || !(z.lo>n && z.hi<n+1)) return (Rational){0};
    return reduced(2*(int)n+1,2*scale,false);
}
/* A pair of conics with an axis-parallel radical axis, or a conic
   intersected with an axis-parallel line. Eliminate that coordinate.
   Keep the original interval path if any rational would overflow. */
static bool axis_meet(Conic *a,Conic *b) {
    int k=b->a || b->b || b->c;
    if(k && (a->a!=b->a || a->b!=b->b || a->c!=b->c)) return false;
    int d=b->d-k*a->d,e=b->e-k*a->e;
    if((d!=0)==(e!=0)) return false;
    Rational t=coordinate(b,a,1,k,d?d:e);
    if(!t.q) return false;
    int m=d?a->a:a->c,n=d?a->d:a->e;
    /* t is the negative of the fixed screen coordinate. */
    Rational u=reduced((int64_t)m*t.p-(int64_t)n*t.q,t.q,false);
    if(!u.q) return false;
    int r=d?a->c:a->a;
    Rational c=scaled_constant(a,1),v=exact_constant(ADD,exact_constant(MUL,t,u),c);
    if(!c.q) return false;
    if(!v.q) v=between_levels(t,u,c,r);
    int64_t h=(int64_t)a->b*t.p;
    if(!v.q || h%t.q) return false;
    int64_t l=(int64_t)(d?a->e:a->d)-h/t.q;
    int bound=v.q<=1024?8192:128;
    if(l>bound || l< -bound || r>bound || r< -bound) return false;
    *b=(Conic){.d=!!d,.e=!!e,.n=t.p,.q=t.q,.dx=a->dx,.dy=a->dy,.accept=2};
    *a=(Conic){.a=e?r:0,.c=d?r:0,.d=e?(int)l:0,.e=d?(int)l:0,
        .n=v.p,.q=v.q,.dx=b->dx,.dy=b->dy,.accept=2};
    return true;
}
/* Compare the positive fractions p/q and r/s without cross products.
   The discriminant can exceed 64 bits even for nearly tangent inputs. */
static int compare_fracs(int64_t p,int64_t q,int64_t r,int64_t s) {
    int direction=1;
    for(;;) {
        int64_t a=p/q,b=r/s;
        if(a!=b) return a>b?direction:-direction;
        p%=q; r%=s;
        if(!p || !r) return p?direction:r?-direction:0;
        a=p; p=q; q=a; a=r; r=s; s=a;
        direction=-direction;
    }
}
/* Find each real root's position relative to every possible integer
   screen edge. Encode an integer t as 2t and (t,t+1) as 2t+1.
   Positive leading coefficient, |t| <= 192. No rounded roots. */
static int locate(int64_t a,int64_t b,int64_t c,int side) {
    int l=-192,r=192;
    while(r-l>1) {
        int t=(l+r)/2;
        int64_t slope=2*a*t+b,value=(a*t+b)*t+c;
        if(a) {
            if(!side) value=slope;
            else value=side*slope<=0?-side:side*value;
        }
        if(!value) return 2*t;
        if(value<0) l=t; else r=t;
    }
    return 2*l+1;
}
/* Substitute Y=-(u X+w)/v (or interchange X,Y). Return 0/1/2
   distinct real roots, 3 for a shared line, -1 on overflow risk. */
static int project(const Conic *z,int flip,int64_t u,int64_t v,int64_t w,int *out) {
    int a=flip?z->c:z->a,c=flip?z->a:z->c,d=flip?z->e:z->d,e=flip?z->d:z->e;
    int64_t h=(a*v*v-z->b*u*v+c*u*u)*z->q;
    int64_t k=(d*v*v-e*u*v+2*c*u*w-z->b*v*w)*z->q;
    int64_t m=(c*w*w-e*v*w)*z->q+z->n*v*v;
    /* Each term before addition is bounded by 2*10^18. For Horner
       evaluation 2*10^14*192^2+4*10^15*192+10^18 fits in 63 bits. */
    const int64_t limit=200000000000000LL;
    if(h>limit || h< -limit || k>20*limit || k< -20*limit ||
       m>5000*limit || m< -5000*limit) return -1;
    if(h<0 || (!h && k<0)) { h=-h; k=-k; m=-m; }
    int sign=0;
    if(!h) { if(!k) return m?0:3; }
    else {
        int64_t t=k<0?-k:k;
        sign=m<0?1:!t?(m?-1:0):!m?1:compare_fracs(t,4*h,m,t);
        if(sign<0) return 0;
    }
    out[0]=locate(h,k,m,-sign);
    out[1]=sign?locate(h,k,m,sign):out[0];
    return 1+sign;
}
/* A conic and an oblique line, or conics with proportional quadratic
   parts. Their radical axis is a line. Project onto both axes and
   pair roots by the slope of the line, avoiding spurious pairings. */
static __attribute__((noinline)) bool oblique(Conic *out,const Conic *other) {
    const Conic *a=out,*b=other;
    if(!(a->a || a->b || a->c)) { a=other; b=out; }
    int r=a->a?a->a:a->b?a->b:a->c,s=a->a?b->a:a->b?b->b:b->c;
    if(!r || r*b->a!=s*a->a || r*b->b!=s*a->b || r*b->c!=s*a->c) return false;
    int d=r*b->d-s*a->d,e=r*b->e-s*a->e;
    if(!d || !e) return false;
    int g=d<0?-d:d,h=e<0?-e:e;
    while(h) { int t=g%h; g=h; h=t; }
    d/=g; e/=g;
    Rational c=coordinate(b,a,r,s,g);
    if(!c.q) return false;
    int64_t u=(int64_t)d*c.q,v=(int64_t)e*c.q,w=c.p;
    /* Check a bound on individual substitution products before any
       multiplication. The loose limits only select the fast path. */
    int64_t m=u<0?-u:u;
    if(v>m || v< -m) m=v<0?-v:v;
    int64_t n=a->n;
    const int64_t limit=1000000000000000000LL;
    if(m>INT32_MAX || (n && m*m>limit/(n<0?-n:n))) return false;
    if(w>m || w< -m) m=w<0?-w:w;
    int64_t coeff=(a->a<0?-a->a:a->a)+(a->b<0?-a->b:a->b)+(a->c<0?-a->c:a->c)+
                  (a->d<0?-a->d:a->d)+(a->e<0?-a->e:a->e);
    if(m*m>limit/(coeff*a->q)) return false;
    int x[2],y[2],count=project(a,0,u,v,w,x);
    if(count<0) return false;
    if(!count) { out->accept=0; return true; }
    if(count==3) {
        if(d>128 || d< -128 || e>128 || e< -128) return false;
        *out=(Conic){.d=d,.e=e,.n=c.p,.q=c.q,.dx=a->dx,.dy=a->dy,.accept=2};
        return true;
    }
    if(project(a,1,v,u,w,y)!=count) return false;
    int reverse=(d<0)==(e<0);
    out->joint=LEVEL_SITES;
    out->u=x[0]; out->v=y[reverse];
    out->d=x[1]; out->e=y[!reverse];
    return true;
}
static bool combine_levels(Conic *a,Conic *b,int rel,bool meet) {
    if(rel==EQ && !meet) { a->joint=LEVEL_UNION; return true; }
    bool first=a->a || a->b || a->c || a->d || a->e;
    bool second=b->a || b->b || b->c || b->d || b->e;
    if(!first || !second) {
        /* Constant factors arise, for instance, when comparing two
           squares with the same translation direction. */
        int n=first?b->n:a->n;
        if(!first) *a=*b;
        int mask=masks[(n<0?reverse_order(rel):rel)-EQ];
        if(meet) a->accept=n?0:2;
        else a->accept=n?mask:(mask&2?7:0);
        return true;
    }
    /* The zero set of a nonzero polynomial has empty interior. */
    if(rel==NE) { a->accept=7; return true; }
    if(meet && !(a->a || a->b || a->c || b->a || b->b || b->c)) {
        /* Two affine equations: keep a singleton at an edge/corner in
           every closed pixel that touches it. */
        int d=a->d*b->e-b->d*a->e;
        if(d) {
            Rational x=coordinate(a,b,b->e,a->e,d);
            Rational y=coordinate(b,a,a->d,b->d,d);
            if(!x.q || !y.q) return false;
            a->d=b->e=1; a->e=b->d=0;
            a->n=x.p; a->q=x.q; b->n=y.p; b->q=y.q;
            a->joint=LEVEL_MEET;
            return true;
        }
    }
    if(meet) {
        bool x=!(a->b || a->c || a->e || b->a || b->b || b->d);
        bool y=!(b->b || b->c || b->e || a->a || a->b || a->d);
        bool quad=a->a || a->b || a->c;
        if(x || y || (quad?axis_meet(a,b):axis_meet(b,a))) {
            a->joint=LEVEL_MEET;
            return true;
        }
        if(oblique(a,b)) return true;
    }
    int u[]={a->a,a->b,a->c,a->d,a->e},v[]={b->a,b->b,b->c,b->d,b->e};
    int i=0;
    while(i<5 && !u[i] && !v[i]) i++;
    if(i==5 || !u[i] || !v[i]) return false;
    int m=u[i],n=v[i];
    for(int j=i+1;j<5;j++) if(u[j]*n!=v[j]*m) return false;
    Rational l=reduced(a->n,(int64_t)a->q*m,false);
    Rational r=reduced(b->n,(int64_t)b->q*n,false);
    if(!l.q || !r.q) return false;
    int64_t p=(int64_t)l.p*r.q,q=(int64_t)r.p*l.q;
    if(meet) {
        if(p!=q) a->accept=0;
        return true;
    }
    /* Make the common leading coefficient positive in both factors,
       reversing the product comparison if just one sign changes. */
    if((m<0)!=(n<0)) rel=reverse_order(rel);
    if(p==q) {
        int mask=masks[rel-EQ];
        a->accept=(mask&2) | (mask&4?5:0);
        return true;
    }
    int flip=reverse_order(rel);
    a->accept=masks[((m>0)==(p>q)?flip:rel)-EQ];
    b->accept=masks[((n>0)==(q>p)?flip:rel)-EQ];
    a->joint=rel<GT?LEVEL_MEET:LEVEL_UNION;
    return true;
}
static E squared(E f) {
    if((op(f)==POW && isint(right(f),2)) ||
       (op(f)==MUL && left(f)==right(f))) return left(f);
    return 0;
}
/* A decimal perturbation can be smaller than every nonzero extremum
   of Q on EVERY tile. Its only effect is then to move zero-valued
   extrema strictly up or down. No nearby value is declared equal. */
static bool displaced(const Graph *g,Conic *z,Conic *other,E a,E b,
                      int rel,bool meet,bool squares) {
    if((op(a)==ADD || op(a)==SUB) && left(a)==b) {
        E t=a; a=b; b=t;
        if(squares) rel=reverse_order(rel);
    }
    if((op(b)!=ADD && op(b)!=SUB) || left(b)!=a || op(right(b))!=REAL) return false;
    double step=scalar(right(b))*(op(b)==ADD?1:-1);
    E zero=0;
    if(!step || !center_quadratic(g,z,&a,&zero,EQ,true) ||
       !(fabs(step)<z->spacing)) return false;
    if(meet) { z->accept=0; return true; }
    int flip=reverse_order(rel),shift=step>0?4:1;
    if(squares) {
        /* Q^2-(Q+h)^2 = -2h(Q+h/2). Half the offset lies in
           the same strict gap. */
        z->shift=shift;
        z->accept=masks[(step>0?flip:rel)-EQ];
        return true;
    }
    *other=*z;
    other->shift=shift;
    if(rel==NE) {
        if(z->a || z->b || z->c || z->d || z->e || z->n) z->accept=7;
        else z->accept=0;
        return true;
    }
    z->accept=masks[(step>0?rel:flip)-EQ];
    other->accept=masks[(step>0?flip:rel)-EQ];
    z->joint=rel==EQ || rel>=GT?LEVEL_UNION:LEVEL_MEET;
    return true;
}
static bool levels(const Graph *g,Conic *z,Conic *other,E lhs,E rhs,int rel) {
    int saved=mark();
    bool meet=false;
    E a,b,zero=0;
    if(!rhs || isint(rhs,0)) {
        meet=rel==EQ && op(lhs)==ADD && nonnegative(left(lhs)) && nonnegative(right(lhs));
        if(!meet && op(lhs)!=MUL) return false;
        a=left(lhs); b=right(lhs);
        if(rel==EQ) { a=zero_base(a); b=zero_base(b); }
    } else {
        /* A^2-B^2 factors before expansion. The constant term of a
           small displacement squared may otherwise lose exactness. */
        E u=squared(lhs),v=squared(rhs);
        if(op(lhs)==ABS && op(rhs)==ABS) { u=left(lhs); v=left(rhs); }
        if(op(lhs)==NUM) {
            E h=lhs; lhs=rhs; rhs=h;
            u=v; v=0; rel=reverse_order(rel);
        }
        if(op(rhs)==NUM && num(rhs)>=0) {
            if(op(lhs)==ABS) { u=left(lhs); v=rhs; }
            else if(u) {
                int n=exact_sqrt(num(rhs)),d=exact_sqrt(den(rhs));
                if(n>=0 && d>0) v=rat(n,d);
            }
        }
        if(!u || !v) return false;
        if(displaced(g,z,other,u,v,rel,false,true)) {
            rewind_pool(saved);
            return true;
        }
        a=node(SUB,u,v); b=node(ADD,u,v);
    }
    bool ok=displaced(g,z,other,a,b,rel,meet,false) ||
            (center_quadratic(g,z,&a,&zero,EQ,true) &&
            center_quadratic(g,other,&b,&zero,EQ,true) &&
            combine_levels(z,other,rel,meet));
    rewind_pool(saved);
    if(!ok) *z=(Conic){0};
    return ok;
}

/* A tile cut by a line consists of two open sides and the closed
   segment between them. On each part an affine function has a
   connected image. Find the signs attained on the segment from
   its endpoints, then extend each *nonzero* sign into an adjacent
   side. Zero on the segment alone is not a witness on an open side. */
static int64_t line_value(const Linear *p,int x,int y) {
    return (int64_t)(p->d*x+p->e*y)*p->q+p->n;
}
/* At the crossing of gate values u,v, the branch has the sign of
   a |v| + b |u|. Compare positive ratios without wide products. */
static int crossing(int64_t u,int64_t v,int64_t a,int64_t b) {
    if(!a) return sign_flag(b);
    if(!b || (a<0)==(b<0)) return sign_flag(a);
    int t=compare_fracs(a<0?-a:a,u<0?-u:u,b<0?-b:b,v<0?-v:v);
    return sign_flag(a<0?-t:t);
}
/* One branch of an indefinite conic. Where A-B <= 0, the signed
   distance difference is below the positive level. On the cut itself
   the quadratic is strictly negative. Thus clipping cannot add a zero
   or positive extremum. On a straddling edge retain a stationary
   point only if its interpolated A-B is positive. */
static int branch_edge(const Conic *z,int a,int b,int c,int l,int r,int64_t u,int64_t v) {
    if(u>0 && v>0) return edge(z,a,b,c,l,r,true);
    if(u<=0 && v<=0) return 1;
    int x=u>0?l:r;
    int signs=1|sign_flag((int64_t)((a*x+b)*x+c)*z->q+z->n);
    int s=2*a*l+b,t=2*a*r+b;
    if(s>0 && t<0 && crossing(s,t,u,v)==4) signs|=edge(z,a,b,c,l,r,false);
    return signs;
}
static int branch_signs(const Conic *z,int l,int r,int b,int t) {
    int signs=0;
    for(int i=0;i<2;i++) {
        int y=i?t:b,x=i?r:l;
        signs|=branch_edge(z,z->a,z->b*y+z->d,(z->c*y+z->e)*y,l,r,
                           line_value(&z->axis,l,y),line_value(&z->axis,r,y));
        signs|=branch_edge(z,z->c,z->b*x+z->e,(z->a*x+z->d)*x,b,t,
                           line_value(&z->axis,x,b),line_value(&z->axis,x,t));
    }
    return signs;
}
static int split_box(const Split *s,int l,int r,int b,int t) {
    int64_t gate[4];
    int active=0;
    for(int i=0;i<4;i++) {
        gate[i]=line_value(&s->cut,i==1 || i==2?r:l,i<2?b:t);
        active|=sign_flag(gate[i]);
    }
    if(active==5) active=7;
    int result=OUT;
    for(int j=0;j<2;j++) {
        int side=active&s->side[j];
        if(!side) continue;
        int signs[3]={0};
        int64_t z[4];
        for(int i=0;i<4;i++) {
            z[i]=line_value(s->arm+j,i==1 || i==2?r:l,i<2?b:t);
            signs[gate[i]<0?0:gate[i]>0?2:1]|=sign_flag(z[i]);
        }
        if(active==7) for(int i=0;i<4;i++) {
            int k=(i+1)&3;
            if((gate[i]<0 && gate[k]>0) || (gate[i]>0 && gate[k]<0))
                signs[1]|=crossing(gate[i],gate[k],z[i],z[k]);
        }
        int values=0;
        for(int i=0;i<3;i++) if(side&(1<<i)) {
            int m=signs[i]|(signs[1]&5);
            values|=m==5?7:m;
        }
        if(s->both) {
            /* Both domain bounds must hold somewhere on the same
               connected equality segment. The quantity being bounded
               is the same on both tests. */
            if(!(values&s->accept[j])) return OUT;
            if(j) return MAYBE;
        } else if(values&s->accept[j]) {
            if(side==active && !(values&~s->accept[j])) return IN;
            result=MAYBE;
        }
    }
    return result;
}

/* The common screen conversion preserves signs and the integer pan.
   Reject any non-total expression, in particular variable divisors. */
static bool linear_form(const Graph *g,Conic *z,E f,Linear *out) {
    E rhs=0;
    if(!center_quadratic(g,z,&f,&rhs,EQ,true) || z->a || z->b || z->c)
        return false;
    *out=(Linear){z->d,z->e,z->n,z->q};
    return true;
}
/* A scalar must be exact: in particular, never infer equality with
   the focal separation by rounding two nearly equal distances. */
static E focal_number(E f) {
    bool minus=op(f)==NEG;
    if(minus) f=left(f);
    E t=op(f)==NUM?f:op(f)==REAL?dyadic(scalar(f)):0;
    return minus && t?neg(t):t;
}
/* A signed square retains the side of zero. In particular
   sqrt(2) is an exact threshold for foci one diagonal apart. */
static E focal_level(E f) {
    E t=op(f)==NEG?left(f):f;
    if(op(t)==SQRT) {
        E h=focal_number(left(t));
        if(!h || num(h)<0) return 0;
        return t==f?h:neg(h);
    }
    E a=focal_number(f);
    if(!a) return 0;
    E h=mul(a,a);
    if(op(h)!=NUM) return 0;
    return num(a)<0?neg(h):h;
}
/* Quadratic coefficients use the same Kronecker slots as screen_form.
   All arithmetic in the definiteness and minimum tests stays in Q.
   A promoted intermediate invalidates the certificate. */
typedef struct { E c[7],x,y,height2; } Focus;
static E focal_op(int k,E a,E b) {
    if(!a || !b || (k==DIV && !num(b))) return 0;
    E t=binary(k,a,b);
    return op(t)==NUM?t:0;
}
static E det2(E a,E b,E c,E d) {
    return focal_op(SUB,focal_op(MUL,a,b),focal_op(MUL,c,d));
}
static bool distance_ratio(E f) {
    return op(f)==DIV && op(left(f))==SQRT && op(right(f))==SQRT;
}
static bool distance_root(E f) {
    return op(f)==SQRT || ((op(f)==MUL || op(f)==DIV) &&
        (op(left(f))==SQRT || (op(f)==MUL && op(right(f))==SQRT)));
}
static __attribute__((noinline)) bool focus(const Graph *g,E f,Focus *out) {
    E scale=integer(1);
    if(op(f)!=SQRT) {
        E a=left(f),b=right(f);
        if(op(f)==MUL && op(b)==SQRT) { E t=a; a=b; b=t; }
        scale=focal_level(b);
        if(!scale || num(scale)<=0) return false;
        if(op(f)==DIV) scale=focal_op(DIV,integer(1),scale);
        f=a;
    }
    if(op(f)!=SQRT) return false;
    Variables vars={.remaining=48};
    int degree,m,n;
    E expr=polynomial_node(left(f),&vars,0,&degree);
    E p[ROOT_DEG+1],q[ROOT_DEG+1];
    if(!expr || !vars.two || degree!=2 ||
       !rational_parts(expr,vars.x,p,&m,q,&n) || n || m!=6) return false;
    if(vars.x!=g->u) {
        E t=p[1]; p[1]=p[3]; p[3]=t;
        t=p[2]; p[2]=p[6]; p[6]=t;
    }
    E *c=out->c;
    scale=focal_op(DIV,scale,q[0]);
    for(int i=0;i<7;i++) if(!(c[i]=focal_op(MUL,p[i],scale))) return false;
    /* The gradient at the centre vanishes. The Hessian must be
       positive definite. Twice the minimum is nonnegative, allowing
       foci at a common height above the plane. */
    E a=focal_op(ADD,c[2],c[2]),b=c[4],e=focal_op(ADD,c[6],c[6]);
    E det=det2(a,e,b,b);
    if(!det || num(a)<=0 || num(det)<=0) return false;
    out->x=focal_op(DIV,det2(b,c[3],e,c[1]),det);
    out->y=focal_op(DIV,det2(b,c[1],a,c[3]),det);
    E twice=focal_op(ADD,focal_op(MUL,c[1],out->x),focal_op(MUL,c[3],out->y));
    out->height2=focal_op(ADD,twice,focal_op(ADD,c[0],c[0]));
    return out->height2 && num(out->height2)>=0;
}
static bool metric_difference(const Graph *g,Conic *z,Focus *a,const Focus *b,E h,int rel) {
    for(int i=0;i<7;i++)
        if(!(a->c[i]=focal_op(SUB,a->c[i],focal_op(MUL,h,b->c[i])))) return false;
    return screen_form(g,z,a->c,integer(1),false,rel);
}
/* Comparing weighted distances at level zero permits different
   metrics. For a ratio, distinct foci ensure that the omitted point
   B=0 has A>0: every pixel containing it also has valid points with
   the same strict sign. Avoid cancellation at a shared centre. */
static bool apollonius(const Graph *g,Conic *z,E lhs,E rhs,int rel) {
    bool ratio=distance_ratio(lhs);
    E h=integer(1);
    if(ratio) {
        h=focal_level(rhs);
        if(!h || num(h)<0) return false;
        rhs=right(lhs); lhs=left(lhs);
    }
    Focus a,b;
    if(!focus(g,lhs,&a) || !focus(g,rhs,&b)) return false;
    if(ratio && !num(a.height2) && !num(b.height2) && a.x==b.x && a.y==b.y) return false;
    return metric_difference(g,z,&a,&b,h,rel);
}
/* S and D denote the sum and signed difference of distances. For
   a common positive definite inner product, displacement v from
   the first focus, f the vector between foci,
   and h = level^2, a single quadratic is
     (S^2-h)(D^2-h)/4 = (v.f + (h-|f|^2)/2)^2 - h |v|^2.
   Since |D| <= |f| <= S the sign of the other factor is known.
   At equality in the triangle inequality, clip the supporting
   line to the permitted focal segment or rays. */
static __attribute__((noinline)) bool focal_form(const Graph *g,Conic *z,E lhs,E rhs,int rel) {
    if(distance_ratio(rhs))
        return apollonius(g,z,rhs,lhs,reverse_order(rel));
    if(distance_ratio(lhs) || (distance_root(lhs) && distance_root(rhs)))
        return apollonius(g,z,lhs,rhs,rel);
    E h=focal_level(rhs);
    if(!h) {
        h=focal_level(lhs);
        if(!h) return false;
        lhs=rhs; rel=reverse_order(rel);
    }
    bool both=op(lhs)==ABS;
    if(both) lhs=left(lhs);
    bool sum=op(lhs)==ADD;
    if(!sum && op(lhs)!=SUB) return false;
    E a=left(lhs),b=right(lhs);
    if(num(h)<0) {
        if(sum || both) return false;
        E e=a; a=b; b=e; h=neg(h); rel=reverse_order(rel);
    }
    Focus A,B;
    if(!focus(g,a,&A) || !focus(g,b,&B)) return false;
    int mask=masks[rel-EQ],inside=sum?4:1;
    if(!sum && !num(h)) {
        if(both) {
            if((mask&6)==6 || !(mask&6)) {
                z->q=1; z->accept=mask&6?7:0;
                return true;
            }
            rel=mask&2?EQ:NE;
        }
        return metric_difference(g,z,&A,&B,integer(1),rel);
    }
    if(A.height2!=B.height2 || A.c[2]!=B.c[2] || A.c[4]!=B.c[4] || A.c[6]!=B.c[6]) return false;
    /* Half the linear coefficient difference is the metric dual of
       the focal displacement. Its pairing with (dx,dy) gives |f|^2. */
    E x=A.x,y=A.y,dx=focal_op(SUB,B.x,x),dy=focal_op(SUB,B.y,y);
    E two=integer(2);
    E p=focal_op(DIV,focal_op(SUB,A.c[1],B.c[1]),two);
    E q=focal_op(DIV,focal_op(SUB,A.c[3],B.c[3]),two);
    E d=focal_op(ADD,focal_op(MUL,p,dx),focal_op(MUL,q,dy));
    if(!d) return false;
    E gap=sub(h,d);
    if(op(gap)!=NUM) return false;
    if((sum && num(gap)<0) || (!sum && num(gap)>0)) {
        z->q=1; z->accept=mask&inside?7:0;
        return true;
    }
    E u=sub(g->u,x),v=sub(g->v,y),dot=add(mul(p,u),mul(q,v));
    if(!num(gap) && num(d)) {
        /* Every tile has positive area, so it also contains points
           off the line. Only a request for equality needs clipping. */
        /* The focal line misses the drawing plane at positive height. */
        if(num(A.height2) || (mask&inside) || !(mask&2)) {
            z->q=1; z->accept=mask&inside?7:0;
            return true;
        }
        Split s={.side={2,2},.accept={sum?6:3,sum?3:6},.both=sum};
        if(!sum && !both) s.side[0]=0;
        if(!linear_form(g,z,sub(mul(dy,u),mul(dx,v)),&s.cut) ||
           !linear_form(g,z,dot,s.arm) ||
           !linear_form(g,z,sub(dot,d),s.arm+1)) return false;
        z->split=s; z->joint=LEVEL_SPLIT;
        return true;
    }
    E *c=A.c;
    if(num(h)) {
        E t=focal_op(DIV,focal_op(ADD,focal_op(SUB,A.c[0],B.c[0]),h),two);
        E r=focal_op(ADD,p,p),s=focal_op(ADD,q,q);
        c[0]=det2(t,t,h,c[0]); c[1]=det2(r,t,h,c[1]); c[2]=det2(p,p,h,c[2]);
        c[3]=det2(s,t,h,c[3]); c[4]=det2(r,q,h,c[4]); c[6]=det2(q,q,h,c[6]);
        for(int i=0;i<7;i++) if(!c[i]) return false;
        if(sum) rel=reverse_order(rel);
    }
    Linear side;
    bool branch=!sum && !both;
    if(branch && !linear_form(g,z,sub(add(dot,dot),d),&side)) return false;
    if(!screen_form(g,z,c,integer(1),false,rel)) return false;
    if(branch) { z->joint=LEVEL_BRANCH; z->axis=side; }
    return true;
}
static bool focal_pair(E f) {
    if(op(f)==ABS) f=left(f);
    return ((op(f)==ADD || op(f)==SUB) && distance_root(left(f)) && distance_root(right(f))) ||
           distance_ratio(f);
}
/* With the other line fixed, moving an offset can change the signs
   only at a corner or where the other line crosses a box edge. All
   such coordinates have denominators dividing q*|d| or q*|e|. Keep
   the offset in its original OPEN gap, proved by interval arithmetic.
   An offset near a possible equality falls back to normal refinement. */
static bool offset_form(const Graph *g,Conic *z,E f,Linear *out,
                        const Linear *fixed,int count) {
    if(op(f)==SUB && isint(right(f),0)) f=left(f);
    if((op(f)!=ADD && op(f)!=SUB) || op(right(f))!=REAL) return false;
    Linear a,b;
    E u=left(f);
    if(!linear_form(g,z,u,&a) || (!a.d && !a.e) ||
       !linear_form(g,z,node(ADD,u,integer(1)),&b) || a.d!=b.d || a.e!=b.e)
        return false;
    int scale=1;
    for(int i=0;i<count;i++) for(int j=0;j<2;j++) {
        int d=j?fixed[i].d:fixed[i].e;
        if(!d) continue;
        int64_t width=(int64_t)(d<0?-d:d)*fixed[i].q;
        if(width>1000000000) return false;
        int m=(int)width,n=scale;
        while(n) { int r=m%n; m=n; n=r; }
        if(width*(scale/m)>1000000000) return false;
        scale=(int)width*(scale/m);
    }
    Range x=fraction_box((Rational){a.n,a.q,false});
    Range y=fraction_box((Rational){b.n,b.q,false});
    double step=scalar(right(f))*(op(f)==SUB?-1:1);
    Range v=product(point(step),widen(y.lo-x.hi,y.hi-x.lo));
    v=product(point(scale),widen(x.lo+v.lo,x.hi+v.hi));
    double h=floor(v.lo);
    if(!(fabs(h)<1000000000 && v.lo>h && v.hi<h+1)) return false;
    *out=(Linear){a.d,a.e,2*(int)h+1,2*scale};
    return true;
}
/* Reduce to (gate in S1 and P in T1) or (gate in S2 and Q in T2).
   Sign masks use bits 1,2,4 for negative, zero and positive values.
   The second arm can be absent. */
static bool split_form(const Graph *g,Conic *z,E lhs,E rhs,int rel) {
    int a=op(lhs),b=op(rhs);
    if(b==PIECE || (a!=PIECE && (b==ABS || b==DIV) && a!=ABS && a!=DIV)) {
        E tmp=lhs; lhs=rhs; rhs=tmp;
        a=op(lhs); b=op(rhs);
        rel=reverse_order(rel);
    }
    E zero=integer(0),one=integer(1);
    if(!rhs) rhs=zero;
    E gate,p,q=0,u=left(lhs),v=right(lhs);
    int target=masks[rel-EQ];
    Split s={.side={7,0},.accept={target,target}};
    if(a==PIECE && op(u)>=EQ && op(u)<=NE) {
        gate=node(SUB,left(u),right(u));
        s.side[0]=masks[op(u)-EQ]; s.side[1]=7^s.side[0];
        p=node(SUB,left(v),rhs); q=node(SUB,right(v),rhs);
    } else if(a==ABS && b!=ABS) {
        gate=u;
        s.side[0]=6; s.side[1]=1;
        p=node(SUB,u,rhs); q=node(SUB,node(NEG,u,0),rhs);
    } else if(a==DIV && (depends(v,g->u) || depends(v,g->v))) {
        gate=v;
        E reduced=0;
        if(u==v) reduced=one;
        if(squared(u)==v) reduced=v;
        if(op(u)==MUL && (left(u)==v || right(u)==v))
            reduced=left(u)==v?right(u):left(u);
        if(op(u)==SUB && (op(v)==ADD || op(v)==SUB)) {
            E h=squared(left(u)),k=squared(right(u));
            if(h && k && left(v)==h && right(v)==k)
                reduced=node(op(v)==ADD?SUB:ADD,h,k);
        }
        if(reduced) {
            p=node(SUB,reduced,rhs);
            s.side[0]=5; /* keep the removed line excluded */
        } else {
            p=q=isint(rhs,0)?u:node(SUB,u,node(MUL,rhs,v));
            if(isint(rhs,1) && (op(v)==ADD || op(v)==SUB) && left(v)==u &&
               op(right(v))==REAL && scalar(right(v))!=0)
                p=q=integer((scalar(right(v))>0)==(op(v)==ADD)?-1:1);
            s.side[0]=4; s.side[1]=1;
            s.accept[1]=masks[reverse_order(rel)-EQ];
        }
    } else if(a==b && (a==LOG || a==SQRT)) {
        /* Checking just the smaller argument suffices for both. */
        gate=node(SUB,u,left(rhs));
        p=left(rhs); q=u;
        s.side[0]=target&6; s.side[1]=target&1;
        s.accept[0]=s.accept[1]=a==LOG?4:6;
    } else if(a==b && (a==ASIN || a==ACOS) && rel==EQ) {
        gate=node(SUB,u,left(rhs));
        p=node(ADD,u,one); q=node(SUB,u,one);
        s.side[0]=s.side[1]=2;
        s.accept[0]=6; s.accept[1]=3; s.both=true;
    } else if((a==LOG && isint(rhs,0)) ||
              (a==SQRT && op(rhs)==NUM && num(rhs)>=0)) {
        gate=u; s.side[0]=a==LOG?4:6;
        p=node(SUB,u,a==LOG?one:node(MUL,rhs,rhs));
    } else return false;
    bool fixed=linear_form(g,z,gate,&s.cut);
    if(!linear_form(g,z,p,s.arm) &&
       !(fixed && offset_form(g,z,p,s.arm,&s.cut,1))) return false;
    if(q==p) s.arm[1]=s.arm[0];
    else if(q && !linear_form(g,z,q,s.arm+1) &&
            !(fixed && offset_form(g,z,q,s.arm+1,&s.cut,1))) return false;
    if(!fixed && !offset_form(g,z,gate,&s.cut,s.arm,q?2:1)) return false;
    z->split=s;
    z->joint=LEVEL_SPLIT;
    return true;
}

/* Correlated linear quotients. Multiplying an inequality by an
   unknown denominator can reverse its sense or create solutions on
   a pole. Split each sign region into at most two intersections of
   half-planes. These are evaluated on the very same closed tile.
   The two existing conic slots suffice, even at a common pole. */
static bool nonzero_line(Linear u) { return u.d || u.e || u.n; }
static void opposite_sides(Split *s,Linear u,Linear v,int zero) {
    *s=(Split){.cut=u,.arm={v,v},.side={1,4},.accept={4|zero,1|zero}};
}
static __attribute__((noinline)) bool quotients(const Graph *g,Conic *z,Conic *other,
                                                E a,E b,int rel) {
    if(op(a)==NUM && op(b)!=NUM) { E h=a; a=b; b=h; rel=reverse_order(rel); }
    bool plus=isint(b,0) && op(a)==ADD;
    if(plus) { b=right(a); a=left(a); }
    E u=left(a),v=right(a),c=left(b),d=right(b);
    Linear x,y,l,m;
    int mask=masks[rel-EQ];
    enum { RECIP, SWAP, NORM, RATIO, ENDPOINT } kind=ENDPOINT;
    bool sum=op(a)==DIV && op(v)==ADD;
    if(op(a)==DIV && op(b)==DIV) {
        if(v==d) {
            E f=node(DIV,node(plus?ADD:SUB,u,c),v);
            return split_form(g,z,f,integer(0),rel);
        }
        kind=SWAP;
        if(u!=d || v!=c) {
            if(op(u)!=NUM || op(c)!=NUM || !num(u) || !num(c)) return false;
            u=node(DIV,v,u); v=node(DIV,d,c);
            if(plus) v=node(NEG,v,0);
            kind=RECIP;
        }
    } else if(plus) {
        if(!nonnegative(a) || !nonnegative(b)) return false;
        u=a; v=b;
    } else if(sum && (left(v)==u || right(v)==u) &&
              nonnegative(u) && nonnegative(left(v)==u?right(v):left(v))) {
        /* For P,Q >= 0, levels 0 and 1 of P/(P+Q) require a zero
           of exactly one of P,Q. Half compares their magnitudes. */
        v=left(v)==u?right(v):left(v);
        if(isint(b,1)) { E h=u; u=v; v=h; mask=masks[reverse_order(rel)-EQ]; }
        else if(op(b)==NUM && num(b)==1 && den(b)==2) kind=NORM;
        else if(!isint(b,0)) return false;
    } else if(sum && isint(b,0) && op(u)==SUB &&
              ((left(u)==left(v) && right(u)==right(v)) ||
               (left(u)==right(v) && right(u)==left(v)))) {
        v=right(u); u=left(u); kind=NORM;
    } else if(isint(b,1) && (op(a)==DIV || (nonnegative(a) && op(u)==DIV)))
        kind=RATIO;
    else return false;
    if(kind==ENDPOINT) {
        if(!linear_form(g,z,zero_base(u),&x) || !linear_form(g,z,zero_base(v),&y))
            return false;
        z->split=(Split){.cut=x,.arm={y,y},.side={2,5},
            .accept={plus?(mask&2)|(mask&4?5:0):(mask&2?5:0),mask&4?7:0}};
        z->joint=LEVEL_SPLIT;
        return true;
    }
    if(kind==NORM || kind==RATIO) {
        /* Compare magnitudes through a common increasing function,
           retaining the denominator's excluded set. */
        if(kind==RATIO && op(a)!=DIV) { v=right(u); u=left(u); }
        else {
            if(!(squared(u) && squared(v)) && !(op(u)==ABS && op(v)==ABS) &&
               !(op(u)==POW && op(v)==POW && right(u)==right(v) && nonnegative(u)))
                return false;
            u=left(u); v=left(v);
        }
    }
    if(rel==LT || rel==LE) {
        E h=u; u=v; v=h;
        if(kind==RATIO) kind=NORM; /* |U|<|V| already excludes V=0 */
    }
    if(!linear_form(g,z,u,&x) || !linear_form(g,z,v,&y)) return false;
    if(kind==SWAP && plus) {
        /* U/V+V/U has the sign of U/V, excluding both axes. */
        z->split=(Split){.cut=y,.arm={x,x},.side={4,1},
            .accept={mask&5,masks[reverse_order(rel)-EQ]&5}};
        z->joint=LEVEL_SPLIT;
        return true;
    }
    if(!linear_form(g,z,node(SUB,v,u),&l) ||
       (kind!=RECIP && !linear_form(g,z,node(ADD,v,u),&m))) return false;
    if(rel==NE) {
        /* A finite union of proper lines has no interior. */
        bool ok=nonzero_line(l) && (kind==RECIP || nonzero_line(m)) &&
                (kind>=NORM || nonzero_line(x)) && (kind==NORM || nonzero_line(y));
        *z=(Conic){.q=1,.accept=ok?7:0};
        return true;
    }
    z->joint=LEVEL_SPLIT;
    if(rel==EQ) {
        z->split=(Split){.cut=x,.arm={l,kind!=RECIP?m:l},.side={5,kind!=RECIP?5:0},
                         .accept={2,2}};
        return true;
    }
    int zero=mask&2;
    if(kind==NORM) {
        /* |U|>|V| iff (V-U)(V+U)<0. The second arm restores
           equality on V=U but never restores the common pole. */
        opposite_sides(&z->split,l,m,zero);
        if(!zero) return true;
        other->split=(Split){.cut=x,.arm={l,l},.side={5,0},.accept={2,0}};
    } else if(kind==SWAP || kind==RATIO) {
        /* U/V > V/U iff U/V>1 or -1<U/V<0. For |U/V|>1
           the second alternative is U/V < -1 instead. */
        opposite_sides(&z->split,y,l,zero);
        opposite_sides(&other->split,kind==SWAP?x:y,m,zero);
    } else {
        /* 1/U > 1/V iff U>0>V, 0<U<V, or U<V<0.
           For >= allow equality only inside a nonzero half-axis. */
        z->split=(Split){.cut=x,.arm={y,l},.side={4,4},.accept={1,4|zero}};
        other->split=(Split){.cut=y,.arm={l,l},.side={1,0},.accept={4|zero,0}};
    }
    other->dx=z->dx; other->dy=z->dy;
    other->joint=LEVEL_SPLIT;
    z->joint=SPLIT_UNION;
    return true;
}

/* If exactly one constant arm passes, preserve the full condition
   including its domain. This finds even an isolated equality branch
   on a nonlinear curve without probing for a point on that curve. */
static int arm_test(E f,E h,int rel) {
    int sign=1;
    if(op(f)==NEG) { f=left(f); sign=-1; }
    if(op(f)!=NUM || op(h)!=NUM) return -1;
    int64_t d=(int64_t)sign*num(f)*den(h)-(int64_t)num(h)*den(f);
    return !!(sign_flag(d)&masks[rel-EQ]);
}

/* A positive factor can be removed only if it contributes no domain
   restriction. Unknown functions, arbitrary divisors and nonpositive
   powers deliberately fail this conservative test. */
static bool total(E f,int depth) {
    int k=op(f);
    if(k<ADD) return true;
    if(!depth) return false;
    E a=left(f),b=right(f);
    if(k==ADD || k==SUB || k==MUL || extremum(k))
        return total(a,depth-1) && total(b,depth-1);
    if(k==POW && cas_exact_den(b)==1 && num(b)>0) return total(a,depth-1);
    return (k==NEG || k==ABS || k==SIN || k==COS || k==EXP ||
            k==SINH || k==COSH || k==TANH || k==ATAN) && total(a,depth-1);
}
static bool positive(E f) {
    return (op(f)==EXP || op(f)==COSH) && total(left(f),10);
}
static bool opposite(E a,E b) {
    if((op(a)==NEG && left(a)==b) || (op(b)==NEG && left(b)==a)) return true;
    if(op(a)!=MUL || op(b)!=MUL || right(a)!=right(b)) return false;
    E c=left(a),d=left(b);
    return op(c)==NUM && op(d)==NUM && den(c)==den(d) && num(c)==-(int64_t)num(d);
}
/* Express products and ratios of exponentials by their exponents.
   Raw arithmetic retains both input domains, even for equal exponents.
   The conjugate hyperbolic sums avoid subtracting two huge values. */
static E exponent_of(E f,int depth) {
    if(op(f)==EXP) return left(f);
    if(isint(f,1)) return integer(0);
    if(!depth) return 0;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==MUL || k==DIV || k==POW) {
        E u=exponent_of(a,depth-1);
        if(!u) return 0;
        if(k==POW) return node(MUL,u,b);
        E v=exponent_of(b,depth-1);
        if(v && k==MUL && opposite(u,v)) return node(SUB,u,u);
        return v?node(k==MUL?ADD:SUB,u,v):0;
    }
    if(k==ADD || k==SUB) {
        if(k==ADD && op(a)==SINH) { E t=a; a=b; b=t; }
        if(op(a)==COSH && op(b)==SINH && left(a)==left(b))
            return k==ADD?left(a):node(NEG,left(a),0);
    }
    return 0;
}
/* Pull a comparison with zero back through a real rational power.
   Each candidate sign of the base contributes exactly one image sign
   or is out of domain. This avoids both rounded-to-zero magnitudes
   and reciprocal poles produced by numerical underflow. */
static int power_mask(E e,int mask) {
    int p=num(e),q=den(e);
    int result=mask&4;
    if(p>0) result|=mask&2;
    if(q%2 && (mask&(p%2?1:4))) result|=1;
    return result;
}
/* A sign proof on the term's own domain, never permission to drop
   the term. This lets a monotone comparison reach the exact conic
   enclosure even when two almost coincident radicands share variables.
   Return 0 for unknown, 1 for nonnegative and 2 for strictly positive. */
static int lower_sign(E f,int depth) {
    int k=op(f);
    if(k==NUM) return num(f)<0?0:1+(num(f)>0);
    if(k==EXP || k==COSH) return 2;
    if(k==SQRT || nonnegative(f)) return 1;
    if(!depth || (k!=ADD && k!=MUL)) return 0;
    int a=lower_sign(left(f),depth-1),b=lower_sign(right(f),depth-1);
    if(!a || !b) return 0;
    return k==ADD?(a>b?a:b):(a<b?a:b);
}
static E unwrap_level(E f) {
    int k=op(f);
    E u=left(f);
    if((k==LOG && op(u)==EXP) || (k==TAN && op(u)==ATAN)) return left(u);
    E root=k==SQRT?squared(u):0;
    if(root) return node(ABS,root,0);
    return f;
}
/* Return zero for a residual relation or a constant sign mask
   (1 for empty, 7 for the full viewport). */
static __attribute__((noinline)) int stable_relation(E *lhs,E *rhs,int *relation) {
    E a=*lhs,b=*rhs?*rhs:integer(0);
    int rel=*relation;
    for(int i=0;i<12;i++) {
        if(op(a)==op(b) && (op(a)==LOG || op(a)==SQRT)) {
            int need=op(a)==LOG?2:1;
            if(lower_sign(left(a),5)>=need && lower_sign(left(b),5)>=need) {
                a=left(a); b=left(b); continue;
            }
        }
        a=unwrap_level(a); b=unwrap_level(b);
        if(isint(a,0) || (op(a)==ABS && op(b)==SQRT)) {
            E t=a; a=b; b=t; rel=reverse_order(rel);
        }
        CasView view_a=cas_view(a);
        int k=view_a.kind;
        E u=view_a.x,v=view_a.y;
        if(isint(b,0)) {
            int mask=masks[rel-EQ];
            if(k==POW && op(v)==NUM) mask=power_mask(v,mask);
            else if(k==ABS || (k==MUL && u==v)) mask=power_mask(integer(2),mask);
            else if(k==DIV && op(u)==NUM && num(u)) {
                if(num(u)<0) mask=masks[reverse_order(rel)-EQ];
                mask&=5;
                u=v;
            } else if((k==MUL || k==DIV) && positive(v)) { a=u; continue; }
            else if(k==MUL && positive(u)) { a=v; continue; }
            else if(k==EXP || k==COSH) mask=(mask&4)?7:0;
            else if(k==SINH || k==TANH || k==ATAN) { a=u; continue; }
            else if(k==DIV && (op(u)==POW || op(v)==POW)) {
                E h=op(u)==POW?right(u):integer(1),j=op(v)==POW?right(v):integer(1);
                E t=op(u)==POW?left(u):u;
                if(t!=(op(v)==POW?left(v):v) || op(h)!=NUM || op(j)!=NUM) break;
                /* Retain only allowed signs of the common base.
                   In particular the denominator may never vanish. */
                mask=(power_mask(j,4)&power_mask(h,mask)) |
                     (power_mask(j,1)&power_mask(h,masks[reverse_order(rel)-EQ]));
                u=t;
            }
            else if(k==NEG) { a=u; rel=reverse_order(rel); continue; }
            else if(k==SUB) { a=u; b=v; continue; }
            else break;
            if(!mask) return 1;
            if(mask==7) {
                if(total(u,10)) return 7;
                /* A tautology is true only where its base exists. */
                a=b=u; rel=EQ; break;
            }
            rel=EQ;
            while(masks[rel-EQ]!=mask) rel++;
            a=u;
            continue;
        }
        /* Remove a common offset before squaring a small displacement.
           The offset itself must have no holes anywhere on the screen. */
        if((k==ADD || k==SUB) && k==op(b)) {
            if(v==right(b) && total(v,5)) { a=u; b=left(b); continue; }
            if(u==left(b) && total(u,5)) {
                a=v; b=right(b);
                if(k==SUB) rel=reverse_order(rel);
                continue;
            }
        }
        if(k==SQRT && op(b)==ABS &&
           (rel==EQ || rel==GT || rel==GE || lower_sign(u,5))) {
            /* U >= V^2 already forces U into the domain of sqrt.
               For <, <= and != the independent sign proof is required. */
            a=u; b=node(MUL,left(b),left(b)); continue;
        }
        if((isint(b,1) || isint(b,-1)) && op(u)==TANH &&
           ((k==MUL && op(v)==TANH) || (k==POW && cas_exact_num(v)>0 && den(v)%2)) &&
           total(a,10)) return masks[rel-EQ]&(num(b)>0?1:4)?7:1;
        if((k==COSH && isint(b,1)) || (op(b)==COSH && isint(a,1))) {
            /* cosh(t)-1 has exactly the sign of |t|. */
            if(k!=COSH) { rel=reverse_order(rel); u=left(b); }
            a=node(ABS,u,0); b=integer(0); continue;
        }
        int saved=mark();
        E l=exponent_of(a,8),r=l?exponent_of(b,8):0;
        if(l && r) { a=l; b=r; continue; }
        rewind_pool(saved);
        if(k==op(b) && (k==SINH || k==TANH || k==ATAN)) {
            a=u; b=left(b); continue;
        }
        if(k==op(b) && (k==COSH || (k==POW && op(v)==NUM && v==right(b)
               && num(v)>0 && den(v)%2))) {
            a=u; b=left(b);
            if(k==COSH || !(num(v)%2)) {
                if(op(a)==MUL && op(b)==MUL && left(a)==left(b) &&
                   op(left(a))==NUM && num(left(a))) { a=right(a); b=right(b); }
                a=node(ABS,a,0); b=node(ABS,b,0);
            }
            continue;
        }
        if((k==COSH && op(b)==SINH) || (k==SINH && op(b)==COSH)) {
            if(u==left(b) || opposite(u,left(b))) {
                if(k==SINH) rel=reverse_order(rel);
                a=node(EXP,node(NEG,u,0),0); b=integer(0); continue;
            }
        }
        break;
    }
    *lhs=a; *rhs=b; *relation=rel;
    return 0;
}

/* Fold a pair of products with the same two arguments into one
   phase. In contrast to paired_squares below there is no second
   factor to preserve a discarded argument's domain, so only cancel
   a shared phase when both original arguments are everywhere real. */
static E addition(E f) {
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E l=view_f.x,r=view_f.y;
    if((k!=ADD && k!=SUB) || op(l)!=MUL || op(r)!=MUL) return f;
    E a=left(l),b=right(l),c=left(r),d=right(r);
    int s=op(a)>=SINH?SINH:SIN;
    if(op(a)==s+1 && op(b)==s) { E t=a; a=b; b=t; }
    E u=left(a),v=left(b);
    if(left(c)!=u || op(c)==op(a)) { E t=c; c=d; d=t; }
    if(left(c)!=u || left(d)!=v || (op(a)!=s && op(a)!=s+1) ||
       (op(b)!=s && op(b)!=s+1) || op(a)+op(c)!=2*s+1 || op(b)+op(d)!=2*s+1)
        return f;
    bool even=op(a)==op(b);
    bool minus=(k==SUB) != (even && s==SIN);
    E t=minus && total(u,6) && total(v,6)?phase_delta(u,v):node(minus?SUB:ADD,u,v);
    E y=node(s+even,t,0);
    return even && op(a)==s && k==SUB?node(NEG,y,0):y;
}
static E double_angle(E f) {
    if(op(f)!=MUL) return 0;
    E a=left(f),b=right(f),u=left(a);
    if(u!=left(b)) return 0;
    if(op(a)==COS || op(a)==COSH) { E t=a; a=b; b=t; }
    if((op(a)!=SIN && op(a)!=SINH) || op(b)!=op(a)+1) return 0;
    return node(op(a),node(ADD,u,u),0);
}

/* Keep both input domains in the sum phase. The difference phase
   can thus discard a common, possibly unbounded, summand safely.
   sin^2 U - sin^2 V = sin(U+V) sin(U-V)
   cos^2 U - sin^2 V = cos(U+V) cos(U-V).
   Complements give the sums at level one, and odd signs transfer
   to the comparison instead of introducing a rounded negation. */
static void paired_squares(E *lhs,E *rhs,int *rel) {
    E a=*lhs,b=*rhs;
    bool flipped=op(a)==NUM;
    if(flipped) { E t=a; a=b; b=t; }
    bool sum=isint(b,1) && op(a)==ADD;
    bool hyper=isint(b,1) && op(a)==SUB;
    if(sum || hyper || ((!b || isint(b,0)) && op(a)==SUB)) { b=right(a); a=left(a); }
    E u=squared(a),v=squared(b);
    int k=op(u),h=op(v);
    if(hyper && k==COSH && h==SINH) {
        *lhs=node(ABS,left(u),0); *rhs=node(ABS,left(v),0);
    } else {
        if(hyper || (k!=SIN && k!=COS) || (h!=SIN && h!=COS)) return;
        int func=((k==h)!=sum)?SIN:COS;
        E p=left(u),q=left(v);
        E plus=node(func,node(ADD,p,q),0);
        E minus=node(func,phase_delta(p,q),0);
        *lhs=node(MUL,plus,minus); *rhs=integer(0);
        if(k!=func) *rel=reverse_order(*rel);
    }
    if(flipped) *rel=reverse_order(*rel);
}

/* Correlated ranges cannot be compared as independent boxes. For
   instance, max(r,t)<r is impossible even where the two boxes overlap.
   Compare the original arguments, retaining both domains. A tautology
   becomes a self-comparison so an undefined operand still leaves a hole.
   Apply before splitting polar sectors or Cartesian pixel rectangles. */
static int compare_extrema(E *lhs,E *rhs,int rel) {
    /* For c>0, min(A,B)+c and A+c have the same comparison
       with B. Likewise for max(A,B)-c. Isolate the affine boundary
       before rounding can change a pixel touching only at a corner. */
    for(int i=0;i<2;i++) {
        E *p=i?rhs:lhs,h=i?*lhs:*rhs;
        int k=op(*p);
        if(k!=ADD && k!=SUB) continue;
        E m=left(*p),c=right(*p);
        if(!extremum(op(m)) || op(c)!=NUM || !num(c) ||
           ((num(c)>0)==(k==ADD))!=(op(m)==MIN_FN)) continue;
        E u=left(m),v=right(m);
        if(h==u || h==v) *p=node(k,h==u?v:u,c);
    }
    E a=*lhs,b=*rhs?*rhs:integer(0);
    if(extremum(op(b)) && (a==left(b) || a==right(b))) {
        E swap=a; a=b; b=swap;
        rel=reverse_order(rel);
    }
    if(!extremum(op(a))) return rel;
    E u=left(a),v=right(a);
    bool pair=extremum(op(b)) && ((u==left(b) && v==right(b)) ||
                                  (v==left(b) && u==right(b)));
    bool low=op(a)==MIN_FN;
    if(!pair && b!=u && b!=v) return rel;
    if(pair && op(a)==op(b)) {
        *lhs=*rhs=a; return rel;
    }
    if(rel==(low?GT:LT)) { *lhs=integer(0); *rhs=integer(1); return EQ; }
    if(rel==(low?LE:GE)) { *lhs=*rhs=a; return EQ; }
    if(pair) {
        *lhs=u; *rhs=v;
        return rel==EQ || rel==(low?GE:LE)?EQ:NE;
    }
    *lhs=b==u?v:u; *rhs=b;
    if(rel==EQ) return low?GE:LE;
    if(rel==NE) return low?LT:GT;
    return rel;
}

enum { NEGATIVE=3, POSITIVE=4, CUT=5 };
#include "complex_interval713.h"
static Program registers(const Graph *g,E lhs,E rhs,int rel,bool raw,bool mixed);
static Program compile(const Graph *g,Conic *z,Conic *other) {
    E root=g->f[0],lhs=root,rhs=0;
    int rel=op(root);
    if(rel>=EQ && rel<=NE) { lhs=left(root); rhs=right(root); }
    else rel=EQ;
    if(g->complex_values) {
        lhs=ci_flat(lhs);rhs=ci_flat(rhs);
        if(ci_needed(lhs) || ci_needed(rhs)) {
            if(g->kind!=G_IPOLAR && (focal_pair(lhs) || focal_pair(rhs))) {
                int save=mark();
                bool ready=focal_form(g,z,lhs,rhs?rhs:integer(0),rel);
                rewind_pool(save);
                if(ready) return (Program){0};
                *z=(Conic){0};
            }
            if(op(lhs)==ADD && isint(rhs,1)) paired_squares(&lhs,&rhs,&rel);
            lhs=addition(lhs);
            if(op(lhs)==SIN && op(left(lhs))==SUB) {
                E a=left(left(lhs)),b=right(left(lhs));
                if(op(a)==LOG && op(b)==ADD && left(b)==a &&
                   op(left(a))==SUB && op(left(left(a)))==NEG &&
                   ci_positive(left(left(left(a))),8) && cas_exact_num(right(left(a)))>0)
                    lhs=node(SIN,phase_delta(a,b),0);
            }
            if(ci_needed(lhs) || ci_needed(rhs)) return registers(g,lhs,rhs,rel,false,true);

        }
    }
    rel=compare_extrema(&lhs,&rhs,rel);
    if(g->kind==G_IPOLAR) return registers(g,lhs,rhs,rel,false,false);
    if(focal_pair(lhs) || focal_pair(rhs) ||
       (distance_root(lhs) && distance_root(rhs))) {
        int save=mark();
        bool ready=focal_form(g,z,lhs,rhs?rhs:integer(0),rel);
        rewind_pool(save);
        if(ready) return (Program){0};
        *z=(Conic){0};
    }
    if(op(lhs)==PIECE || op(rhs)==PIECE) {
        bool flip=op(rhs)==PIECE;
        E term=flip?rhs:lhs,h=flip?lhs:rhs?rhs:integer(0);
        E gate=left(term),pair=right(term);
        int cmp=flip?reverse_order(rel):rel;
        int a=arm_test(left(pair),h,cmp),b=arm_test(right(pair),h,cmp);
        if(a>=0 && b>=0 && a!=b && op(gate)>=EQ && op(gate)<=NE) {
            rel=a?op(gate):EQ+NE-op(gate);
            lhs=left(gate); rhs=right(gate);
        } else if(rel==EQ && ((op(gate)==EQ && b==0) || (op(gate)==NE && a==0))) {
            /* Only the equality arm can contribute. Intersect its
               level set with the gate, even for a quadratic arm. */
            int save=mark();
            E p=left(gate),q=right(gate),f=op(gate)==EQ?left(pair):right(pair);
            bool ok=center_quadratic(g,z,&p,&q,EQ,true) &&
                    center_quadratic(g,other,&f,&h,EQ,true) &&
                    combine_levels(z,other,EQ,true);
            rewind_pool(save);
            if(ok) return (Program){0};
            *z=(Conic){0};
        }
    }
    lhs=addition(lhs); rhs=addition(rhs);
    /* Keep both sides on the same scale. Only double a known
       numeric level, never replace one copy of a repeated product. */
    E doubled;
    if((!rhs || op(rhs)==NUM) && (doubled=double_angle(lhs))) {
        lhs=doubled;
        if(rhs) rhs=mul(integer(2),rhs);
    } else if(op(lhs)==NUM && (doubled=double_angle(rhs))) {
        rhs=mul(integer(2),lhs); lhs=doubled;
        rel=reverse_order(rel);
    }
    paired_squares(&lhs,&rhs,&rel);
    int constant=stable_relation(&lhs,&rhs,&rel);
    if(constant) {
        z->q=1;
        z->accept=constant;
        return (Program){0};
    }
    if(op(lhs)==DIV || op(rhs)==DIV || (op(lhs)==ADD && isint(rhs,0)) ||
       (nonnegative(lhs) && isint(rhs,1)) || (nonnegative(rhs) && isint(lhs,1))) {
        int save=mark();
        bool ready=quotients(g,z,other,lhs,rhs,rel);
        rewind_pool(save);
        if(ready) return (Program){0};
        *z=(Conic){0};
        *other=(Conic){0};
    }
    /* A nonnegative function <= 0 is equivalent to its zero set. */
    if(rel==GE && isint(lhs,0)) { lhs=rhs; rhs=0; rel=LE; }
    if(rel==LE && (!rhs || isint(rhs,0))) {
        if(nonnegative(lhs) || (op(lhs)==ADD && nonnegative(left(lhs)) &&
            nonnegative(right(lhs)))) rel=EQ;
    }
    if(rel==EQ) {
        if(isint(lhs,0) && rhs) { lhs=rhs; rhs=0; }
        if(!rhs || isint(rhs,0)) lhs=zero_base(lhs);
    }
    int clip=0;
    /* Expose a top-level comparison without simplifying its domain.
       For example tanh(x)-1=0 must retain the open upper range edge. */
    if(!rhs || isint(rhs,0)) {
        if(op(lhs)==SUB) { rhs=right(lhs); lhs=left(lhs); }
        else if(op(lhs)==ADD && op(right(lhs))==NUM) {
            rhs=neg(right(lhs)); lhs=left(lhs);
        }
    }
    if(op(lhs)==PIECE || op(rhs)==PIECE || op(lhs)==ABS || op(rhs)==ABS ||
       op(lhs)==DIV || op(rhs)==DIV || op(lhs)==LOG || op(lhs)==SQRT ||
       op(lhs)==ASIN || op(lhs)==ACOS) {
        int save=mark();
        bool ready=split_form(g,z,lhs,rhs,rel);
        rewind_pool(save);
        if(ready) return (Program){0};
        *z=(Conic){0};
    }
    if(rhs && op(rhs)>=SIN && op(rhs)<=SQRT &&
       (op(lhs)==NUM || op(lhs)==NEG || lhs==g->u || lhs==g->v)) {
        E t=lhs; lhs=rhs; rhs=t;
        if(rel>=LT && rel<=GE) rel=rel<GT?rel+2:rel-2;
    }
    if(op(rhs)==NEG && op(left(rhs))==NUM) rhs=neg(left(rhs));
    /* At zero the boundary of sqrt's domain is the entire solution.
       For a variable right side keep its nonnegative half-axis. */
    if(op(lhs)==SQRT) {
        if(!rhs || isint(rhs,0)) {
            if(rel!=LT) {
                lhs=left(lhs);
                if(rel==LE) rel=EQ;
                if(rel==NE) rel=GT;
            }
        } else if((rel==EQ && (rhs==g->u || rhs==g->v)) ||
                  ((rel==EQ || rel==GT || rel==GE) && cas_exact_num(rhs)>0)) {
            clip=rhs==g->u?1:rhs==g->v?2:0;
            lhs=left(lhs);
            rhs=node(MUL,rhs,rhs);
        }
    }
    if(!rhs || isint(rhs,0)) {
        int k=op(lhs);
        if(k==ATAN || k==SINH || k==TANH || (k==ASIN && rel==EQ)) lhs=left(lhs);
        if((k==LOG && (rel==EQ || rel==GT || rel==GE)) || (k==ACOS && rel==EQ)) {
            lhs=left(lhs);
            rhs=integer(1);
        }
    }
    if(isint(rhs,1) && (op(lhs)==EXP || (op(lhs)==COSH && rel==EQ))) {
        lhs=left(lhs); rhs=0;
    }
    if(op(lhs)>=SIN && op(lhs)<=TAN && (!rhs || isint(rhs,0) ||
       (op(lhs)!=TAN && (isint(rhs,1) || isint(rhs,-1))))) {
        int save=mark();
        bool ready=phase_form(g,&z->phase,lhs,rhs?num(rhs):0,rel,true);
        rewind_pool(save);
        if(ready) return (Program){0};
    }
    if(rel==EQ && (!rhs || isint(rhs,0)) && (op(lhs)==ADD || op(lhs)==MUL)) {
        int meet=op(lhs)==ADD;
        E a=zero_base(left(lhs)),b=zero_base(right(lhs));
        if(op(a)>=SIN && op(a)<=(meet?TAN:COS) && op(b)>=SIN &&
           op(b)<=(meet?TAN:COS) && (!meet || (nonnegative(left(lhs)) &&
           nonnegative(right(lhs))))) {
            int saved=mark(),mem=scratch_mark();
            bool ready=phase_form(g,&z->phase,a,0,EQ,!meet) && phase_form(g,&z->alt,b,0,EQ,!meet);
            rewind_pool(saved);
            bool coupled=meet && ((z->phase.d && z->alt.d) || (z->phase.e && z->alt.e));
            if(ready && (!coupled || (few_lines(&z->phase) && few_lines(&z->alt)))) {
                z->joint=coupled?PHASE_PAIR:meet;
                return (Program){0};
            }
            scratch_release(mem);
            *z=(Conic){0};
        }
    }
    if(rhs && lhs!=rhs && op(lhs)==TAN && op(rhs)==TAN) {
        E u=left(lhs),v=left(rhs);
        if(rel==EQ) {
            int saved=mark();
            E a=node(TAN,node(SUB,u,v),0);
            bool ready=phase_form(g,&z->phase,a,0,EQ,false) && phase_form(g,&z->alt,lhs,0,EQ,false);
            rewind_pool(saved);
            if(ready && (int64_t)z->phase.d*z->alt.e!=(int64_t)z->phase.e*z->alt.d) {
                z->joint=2;
                return (Program){0};
            }
        }
        if(((op(u)==ADD || op(u)==SUB) && left(u)==v) ||
           ((op(v)==ADD || op(v)==SUB) && left(v)==u)) {
            /* The denominator retains both domains after cancellation. */
            E d=node(MUL,node(COS,u,0),node(COS,v,0));
            lhs=node(DIV,node(SIN,phase_delta(u,v),0),d);
            rhs=0;
        }
    } else if(rhs && rel==EQ && (op(lhs)==TAN || op(rhs)==TAN)) {
        E f=op(lhs)==TAN?lhs:rhs,h=op(lhs)==TAN?rhs:lhs;
        if((depends(h,g->u) || depends(h,g->v)) &&
           ((h!=g->u && h!=g->v) || depends(f,h)) &&
           (depends(f,g->u) || depends(f,g->v))) {
            /* A finite h has atan(h) strictly between the poles.
               Lift the comparison to a continuous phase. */
            lhs=node(SIN,node(SUB,left(f),node(ATAN,h,0)),0);
            rhs=0;
        }
    }
    /* For nearly coincident waves, subtract the phases before interval
       evaluation. Neither summand is discarded: a missing argument still
       excludes the point. For exact phases take the union of two lattices. */
    if(rhs && lhs!=rhs && (op(lhs)==SIN || op(lhs)==COS) && op(lhs)==op(rhs)) {
        E u=left(lhs),v=left(rhs),two=integer(2);
        E p=op(lhs)==SIN?u:v,q=op(lhs)==SIN?v:u;
        E diff=phase_delta(p,q),sum=node(ADD,u,v);
        /* Keep the shared argument on the other factor so its domain
           is still tested when the phase difference is constant. */
        if((op(u)==NEG && left(u)==v) || (op(v)==NEG && left(v)==u))
            sum=integer(0);
        E a=node(SIN,node(DIV,diff,two),0);
        E b=node(op(lhs)==SIN?COS:SIN,node(DIV,sum,two),0);
        lhs=node(MUL,a,b); rhs=0;
    }
    if((!rhs || isint(rhs,0)) && op(lhs)==MUL) {
        E a=left(lhs),b=right(lhs);
        if(op(a)>=SIN && op(a)<=COS && op(b)>=SIN && op(b)<=COS) {
            int saved=mark(),mem=scratch_mark();
            bool ok=phase_form(g,&z->phase,a,0,EQ,true) && phase_form(g,&z->alt,b,0,EQ,true);
            rewind_pool(saved);
            if(ok && rel==EQ) return (Program){0};
            if(ok && (int64_t)z->phase.d*z->alt.e!=(int64_t)z->phase.e*z->alt.d) {
                z->joint=PHASE_PRODUCT;
                z->accept=masks[rel-EQ];
                z->phase.accept=z->alt.accept=0;
                return (Program){0};
            }
            scratch_release(mem);
            *z=(Conic){0};
        }
    }
    /* Compare arguments of a common strictly increasing function.
       Their shared domain is all real numbers. This also handles
       simultaneous saturation or overflow at opposite screen edges. */
    while(rhs && op(lhs)==op(rhs) && (op(lhs)==EXP || op(lhs)==TANH ||
          op(lhs)==SINH || op(lhs)==ATAN)) {
        lhs=left(lhs); rhs=left(rhs);
    }
    /* Replace extremal levels by the zeroes of a half-angle. The
       transformed function changes sign through every tangent point. */
    if((op(lhs)==SIN || op(lhs)==COS) &&
       ((isint(rhs,1) && (rel==EQ || rel==GE)) ||
        (isint(rhs,-1) && (rel==EQ || rel==LE)))) {
        E a=left(lhs),two=integer(2);
        if(op(lhs)==SIN) a=node(num(rhs)>0?SUB:ADD,a,node(DIV,cas_pi(),two));
        lhs=node(op(lhs)==COS && num(rhs)<0?COS:SIN,node(DIV,a,two),0);
        rel=EQ; rhs=0;
    }
    /* Multiplication by Q cannot introduce a pole as a solution of
       P/Q=R if P is a nonzero constant. Arithmetic stays unsimplified
       so holes in R and Q are preserved. */
    if(rel==EQ && rhs) {
        int base=mark();
        bool line=line_with_hole(g,z,lhs,rhs);
        rewind_pool(base);
        if(line) return (Program){0};
        E q=op(lhs)==DIV?lhs:rhs,r=q==lhs?rhs:lhs;
        if(op(q)==DIV && op(left(q))==NUM && num(left(q)) &&
           (r==g->u || r==g->v)) {
            E a=left(q),b=node(MUL,r,right(q));
            bool exact=center_quadratic(g,z,&a,&b,EQ,false);
            rewind_pool(base);
            if(exact) return (Program){0};
        }
    }
    if(rel==EQ && (!rhs || isint(rhs,0))) lhs=zero_base(lhs);
    if(!clip && levels(g,z,other,lhs,rhs,rel)) return (Program){0};
    if((!rhs || isint(rhs,0)) && op(lhs)==MUL) {
        E a=left(lhs),b=right(lhs),gap=0;
        if(rel==EQ) { a=zero_base(a); b=zero_base(b); }
        /* 4ab = (a+b)^2 - (a-b)^2. A shared term cancels from the
           gap, so an arbitrarily thin strip can use the zero crossing
           of a+b. Neither factor disappears from the domain test. */
        if((op(a)==ADD || op(a)==SUB) && left(a)==b) gap=right(a);
        if((op(b)==ADD || op(b)==SUB) && left(b)==a) gap=right(b);
        if((op(a)==ADD || op(a)==SUB) && op(b)==op(a) && left(a)==left(b))
            gap=node(SUB,right(a),right(b));
        if(gap && !depends(gap,g->u) && !depends(gap,g->v)) {
            lhs=node(ABS,node(ADD,a,b),0);
            rhs=node(ABS,gap,0);
        } else if(rel==EQ && (a!=left(lhs) || b!=right(lhs))) lhs=node(MUL,a,b);
    }
    /* The extrema of two independent absolute values may touch
       exactly on a tile corner. Compare their squares as a single
       exact quadratic before rounded interval evaluation. */
    if(op(lhs)==ABS && op(rhs)==ABS) {
        int saved=mark();
        E a=node(MUL,left(lhs),left(lhs)),b=node(MUL,left(rhs),left(rhs));
        bool exact=center_quadratic(g,z,&a,&b,rel,true);
        rewind_pool(saved);
        if(exact) return (Program){0};
        *z=(Conic){0};
    }
    if((!clip || !(clip==1?g->cx:g->cy)) && center_quadratic(g,z,&lhs,&rhs,rel,false)) {
        z->clip=clip;
        return (Program){0};
    }
    z->clip=clip;
    return registers(g,lhs,rhs,rel,false,false);
}

/* Split register compilation from the relation rewrites: coordinate
   sampling requires the value and domain of the original expression. */
static Program registers(const Graph *g,E lhs,E rhs,int rel,bool raw,bool mixed) {
    E ids[MAX_REG]={0};
    int n=1;
    slot(ids,&n,lhs); slot(ids,&n,rhs);
    for(int i=1;i<n;i++) {
        if(raw && n>60) return (Program){0};
        E id=ids[i],b=right(id);
        slot(ids,&n,left(id));
        if(op(id)==PIECE) { slot(ids,&n,left(b)); slot(ids,&n,right(b)); }
        else slot(ids,&n,b);
    }
    for(int i=2;i<n;i++) {
        E id=ids[i]; int j=i;
        while(ids[j-1]>id) { ids[j]=ids[j-1]; j--; }
        ids[j]=id;
    }
    Reg *r=raw?scratch_try((n+1)*sizeof *r):scratch((n+1)*sizeof *r);
    if(!r) return (Program){0};
    bool use_trig=false,overlap=false,polynomial=true;
    int saved=scratch_mark(),cost=n+3;
    Rational *tags=raw?scratch_try((n+1)*sizeof *tags):scratch((n+1)*sizeof *tags);
    if(!tags) return (Program){0};
    tags[0]=(Rational){0,1,false};
    r[0].k=FIXED; r[0].n=1; r[0].part[0]=point(0);
    for(int i=1;i<=n;i++) {
        Reg *z=&r[i];
        E id=i==n?0:ids[i],a=id?left(id):lhs,b=id?right(id):rhs;
        z->k=id?op(id):SUB;
        if(id && (id==g->u || id==g->v)) {
            z->k=id==g->u?GX:GY;
            z->axes=id==g->u?1:2;
            continue;
        }
        if(mixed && z->k==IMAG) {
            z->k=FIXED;z->n=1;z->part[1]=point(1);
            continue;
        }
        if(z->k==NUM || z->k==REAL || z->k==WIDE || z->k==BIGLIT || z->k==PI || z->k==EULER) {
            double val=z->k==PI?pi:z->k==EULER?2.718281828459045:scalar(id);
            if(z->k==PI) tags[i]=(Rational){1,1,true};
            if(z->k==NUM) tags[i]=(Rational){num(id),den(id),false};
            if(z->k==REAL && fabs(val)<=INT32_MAX && val==floor(val))
                tags[i]=(Rational){(int)val,1,false};
            z->k=FIXED; z->n=1; z->part[0]=point(val);
            set_parity(z,tags[i]);
            continue;
        }
        if(z->k<ADD || (z->k>PIECE && z->k!=STEP && !extremum(z->k) &&
           !(mixed && z->k>=CONJ_FN && z->k<=IM_FN))) {
            if(raw) return (Program){0};
            fail("Implicit term");
        }
        if(z->k==PIECE) { z->c=slot(ids,&n,right(b)); b=left(b); }
        z->a=slot(ids,&n,a); z->b=slot(ids,&n,b);
        if(z->k==MUL && a==b) z->k=SQUARE;
        Reg *ra=r+z->a,*rb=r+z->b;
        z->axes=ra->axes|rb->axes;
        if(z->k>=ADD && z->k<=MUL && (ra->axes&rb->axes)) overlap=true;
        if(z->k==PIECE) z->axes|=r[z->c].axes;
        if(z->k==POW && rb->k==FIXED && rb->n==1 && !rb->cut) {
            Range exp=rb->part[0];
            if(exp.lo==2 && exp.hi==2 && (!mixed || ci_zero(rb->part[1]))) z->k=SQUARE;
        }
        /* Do not mistake tan(pi/2) for an enormous finite constant, or
           a tiny rounded sin(k*pi) for evidence that a root is absent. */
        Rational angle=tags[z->a];
        if(z->k>=SIN && z->k<=TAN && angle.angle && 2%angle.q==0) {
            int quadrant=(angle.p%4*(2/angle.q)+8)%4;
            if(z->k!=TAN || quadrant%2==0) {
                static const int sine[]={0,1,0,-1};
                int v=sine[(quadrant+(z->k==COS))%4];
                tags[i]=(Rational){v,1,false};
                z->n=1; z->part[0]=point(v);
                set_parity(z,tags[i]);
            }
            z->k=FIXED;
            continue;
        }
        if(mixed) {
            if(id && ra->k==FIXED && rb->k==FIXED && (z->k!=PIECE || r[z->c].k==FIXED)) {
                CasRoot t;
                if(graph_complex713(id,g->u,g->v,0,0,&t)) {
                    z->part[0]=point(t.x);z->part[1]=point(t.y);z->n=1;
                    if(!t.y) {
                        tags[i]=exact_constant(z->k,tags[z->a],tags[z->b]);
                        set_parity(z,tags[i]);
                    }
                }
                z->k=FIXED;
            }
            if((z->k==EXP && ra->k==LOG) || (z->k==SQUARE && ra->k==SQRT) ||
               (z->k==SIN && ra->k==ASIN) || (z->k==COS && ra->k==ACOS)) {
                z->k=PROJECT;z->b=ra->a;
            }
            if(z->k>=SIN && z->k<=TAN) use_trig=true;
            if(z->k==POW || (z->k>=SIN && z->k<=SQRT)) cost+=12;
            continue;
        }
        if(ra->k==FIXED && rb->k==FIXED &&
            (z->k!=PIECE || r[z->c].k==FIXED)) {
            evaluate(r,z,point(0),point(0),NULL);
            fold_constant(z,tags,i);
            if(z->n==1 && !z->cut) set_parity(z,tags[i]);
            z->c=z->k;  /* retain the elementary range after folding */
            z->k=FIXED;
        }
        if(z->axes && z->k!=ADD && z->k!=SUB && z->k!=MUL &&
           z->k!=SQUARE && z->k!=NEG &&
           !(z->k==POW && rb->k==FIXED && rb->n==1 &&
             rb->part[0].lo==3 && rb->part[0].hi==3)) polynomial=false;
        if((z->k==ADD || z->k==SUB) && ra->k==SQUARE && rb->k==SQUARE) {
            Reg *u=r+ra->a,*v=r+rb->a;
            if(u->a==v->a && ((z->k==ADD && ((u->k==SIN && v->k==COS) ||
               (u->k==COS && v->k==SIN))) ||
               (z->k==SUB && u->k==COSH && v->k==SINH))) z->k=UNIT;
        }
        if(z->k==MUL && ra->k==EXP && rb->k==EXP) {
            Reg *u=r+ra->a,*v=r+rb->a;
            if((u->k==NEG && u->a==rb->a) || (v->k==NEG && v->a==ra->a))
                z->k=UNIT;
            if(u->k==MUL && v->k==MUL && u->b==v->b) {
                Rational l=tags[u->a],h=tags[v->a];
                if(l.q && l.q==h.q && l.p==-h.p && l.angle==h.angle) z->k=UNIT;
            }
        }
        if((z->k==LOG && ra->k==EXP) || (z->k==EXP && ra->k==LOG) ||
           (z->k==SQUARE && ra->k==SQRT) || (z->k==SIN && ra->k==ASIN) ||
           (z->k==COS && ra->k==ACOS) || (z->k==TAN && ra->k==ATAN)) {
            z->k=PROJECT;
            z->b=ra->a;
        }
        if(z->k>=SIN && z->k<=TAN) use_trig=true;
        if(z->k==POW || (z->k>=SIN && z->k<=SQRT)) cost+=12;
    }
    scratch_release(saved);
    if(raw) return (Program){.r=r,.count=r[n].a};
    Trig *cache=use_trig?scratch_try(TRIG_SIZE*sizeof *cache):NULL;
    int deep=g->detail?480000/cost:0;
    if(deep>16384) deep=16384;
    if(mixed) return (Program){r,NULL,cache,n,rel,90000/(n+3),deep,0,0,g,lhs,rhs,NULL};
    Range *slope=overlap && polynomial?scratch_try((n+1)*sizeof *slope):NULL;
    Reg *u=r+r[n].a,*v=r+r[n].b;
    if(r[n].k==SUB) r[n].c=1;
    bool vanishes=u->k==SQUARE || u->k==ABS ||
        (u->k==POW && r[u->b].k==FIXED && r[u->b].n==1 &&
         !r[u->b].cut && r[u->b].part[0].lo>0);
    int cross=(rel==EQ || rel==LT || rel==LE) && vanishes &&
        v->k==FIXED && v->n==1 && !v->cut && v->part[0].lo>0?u->a:0;
    return (Program){r,slope,cache,n,rel,90000/(n+3),deep,0,cross,NULL,0,0,NULL};
}

struct GraphRange { Reg *r; int last; bool mixed; };
GraphRange *graph_range_code(const Graph *g,E f) {
    if(g->complex_values) f=ci_flat(f);
    bool mixed=g->complex_values && ci_needed(f);
    Program p=registers(g,f,0,EQ,true,mixed);
    if(!p.r) return NULL;
    GraphRange *s=scratch_try(sizeof *s);
    if(s) *s=(GraphRange){p.r,p.count,mixed};
    return s;
}
/* 0: empty domain, 1: continuous range, 2: possible cut, 3: disjoint. */
int graph_range(GraphRange *p,double u0,double u1,double v0,double v1,double *lo,double *hi) {
    tick();
    Reg *r=p->r,*z=r+p->last;
    if(p->mixed) {
        for(int i=1;i<=p->last;i++)
            ci_eval(r,r+i,(Range){u0,u1},(Range){v0,v1},NULL);
        if(!z->n || !has_zero(z->part[1])) return 0;
        *lo=z->part[0].lo;*hi=z->part[0].hi;
        return z->cut || !ci_zero(z->part[1])?2:1;
    }
    for(int i=1;i<=p->last;i++) evaluate(r,r+i,(Range){u0,u1},(Range){v0,v1},NULL);
    if(!z->n) return 0;
    *lo=z->part[0].lo; *hi=z->part[z->n-1].hi;
    return z->n>1?3:z->cut?2:1;
}

/* For a path spanning < half a pixel per sample the interval test
   cannot add a visible chord. Bound the derivative on the whole
   parameter range once. Never use this shortcut for a cut, complex
   branch or a domain boundary. Keep every original sample. */
bool graph_fine_path(GraphRange *p,const Graph *g,int steps) {
    double lo,hi;
    bool cart=g->kind==G_CART;
    double a=cart?g->cx-GW*.5/g->scale:g->u0;
    double b=cart?g->cx+GW*.5/g->scale:g->u1;
    if(p->mixed || !(b>a) || g->scale>1e6 ||
       graph_range(p,a,b,0,0,&lo,&hi)!=1) return false;
    Reg *r=p->r;
    double d=0;
    for(int i=1;i<=p->last;i++) {
        Reg *s=r+i;
        int k=s->k;
        if(s->cut || s->n!=1 || !(fabs(s->part[0].lo)<1e6 && fabs(s->part[0].hi)<1e6))
            return false;
        if(k==GX) d=1;
        else if(k==FIXED) d=0;
        else {
            Reg *u=r+s->a,*v=r+s->b;
            d=u->part[1].lo;
            if(k==ADD || k==SUB) d+=v->part[1].lo;
            else if(k==MUL) d=d*v->part[1].hi+u->part[1].hi*v->part[1].lo;
            else if(k==SQUARE) d*=2*u->part[1].hi;
            else if(k!=SIN && k!=COS && k!=NEG && k!=ABS && k!=ATAN && k!=TANH)
                return false;
        }
        s->part[1]=(Range){d,larger(fabs(s->part[0].lo),fabs(s->part[0].hi))};
    }
    if(g->kind==G_POLAR) d+=p->r[p->last].part[1].hi;
    return d*(b-a)*g->scale<.45*steps;
}

/* Strict range edges survive saturation and underflow. An elementary
   function may round to a value that it never actually takes. */
static int original_op(Reg *a) { return a->k==FIXED?a->c:a->k; }
static bool above(Reg *r,Reg *a,Reg *b) {
    if((b->k==ABS || b->k==SQUARE) && r[b->a].k==TANH && a->part[0].lo>=1) return true;
    if(original_op(a)==EXP && b->part[b->n-1].hi<=0) return true;
    if(original_op(a)==TANH && b->part[b->n-1].hi<=-1) return true;
    return original_op(b)==TANH && a->part[0].lo>=1;
}

/* Classify lhs-rhs on a box. Two disjoint ranges straddling zero do
   not, by themselves, imply a solution: e.g. 1/x=0 near its pole. */
static int probe(Program *p,Range x,Range y) {
    tick();
    if(p->mixed) return ci_probe(p,x,y,false);
    Reg *r=p->r;
    for(int i=1;i<=p->count;i++) evaluate(r,&r[i],x,y,p->cache);
    Reg *z=r+p->count;
    if(!z->n) return OUT;
    Reg *a=r+z->a,*b=r+z->b;
    /* Underflow creates a conservative cut for nested expressions.
       As a direct operand exp is continuous if its input is, and the
       strict endpoint check below excludes zero. */
    if((original_op(a)==EXP && !r[a->a].cut && !b->cut) ||
       (original_op(b)==EXP && !r[b->a].cut && !a->cut)) z->cut=0;
    bool greater=above(r,a,b);
    if(greater || above(r,b,a)) {
        if(!z->cut && p->relation==EQ) return greater?POSITIVE:NEGATIVE;
        int t=compare(p->relation,point(greater?1:-1),point(0));
        return t==IN && z->cut?CUT:t;
    }
    if(p->relation==EQ && !z->cut) {
        Range v=z->part[0];
        if(v.lo>0) return POSITIVE;
        if(v.hi<0) return NEGATIVE;
        return v.lo==v.hi?IN:MAYBE;
    }
    for(int j=0;j<z->n;j++) {
        int t=compare(p->relation,z->part[j],point(0));
        if(t!=OUT) return z->cut?CUT:t;
    }
    return OUT;
}
static bool excluded(int t) { return t==OUT || t==NEGATIVE || t==POSITIVE; }

/* A dependency check for smooth polynomials. Interval evaluation alone
   treats (x+1)^2 and x*x as independent values. Bound the change from
   the box centre by interval partial derivatives over the *whole* box.
   A missing derivative simply disables this optional exclusion test. */
static double spread(Program *p,int axis,double radius) {
    Range *d=p->slope;
    for(int i=1;i<=p->count;i++) {
        Reg *z=p->r+i;
        if(!(z->axes&axis)) { d[i]=point(0); continue; }
        if(z->cut || z->n!=1) return INFINITY;
        Range u=d[z->a],v=d[z->b],a=p->r[z->a].part[0];
        switch(z->k) {
        case GX: case GY: d[i]=point(1); break;
        case NEG: d[i]=(Range){-u.hi,-u.lo}; break;
        case SUB: d[i]=widen(u.lo-v.hi,u.hi-v.lo); break;
        case MUL:
            u=product(u,p->r[z->b].part[0]);
            v=product(v,a);
            /* fall through */
        case ADD: d[i]=widen(u.lo+v.lo,u.hi+v.hi); break;
        case SQUARE: d[i]=product(u,widen(2*a.lo,2*a.hi)); break;
        case POW: {
            Reg *b=p->r+z->b;
            if(b->k!=FIXED || b->part[0].lo!=3 || b->part[0].hi!=3) return INFINITY;
            a=absolute(a);
            d[i]=product(u,widen(3*a.lo*a.lo,3*a.hi*a.hi));
            break;
        }
        default: return INFINITY;
        }
        if(!isfinite(d[i].lo) || !isfinite(d[i].hi)) return INFINITY;
    }
    return upper(absolute(d[p->count]).hi*radius);
}

/* An entire branch of piece(x=c,...,...) can live on one vertical
   line. Refine at the actual threshold, not just dyadic midpoints.
   Looking for affine zeroes also locates isolated sums of squares. */
static int thresholds(Program *p,Range x,Range y,double *mx,double *my) {
    int found=0;
    for(int i=1;i<=p->count;i++) {
        Reg *z=p->r+i;
        if(z->k!=SUB && z->k!=ADD && !extremum(z->k) &&
           !(z->k>=EQ && z->k<=NE)) continue;
        Reg *a=p->r+z->a,*b=p->r+z->b;
        if(a->k==FIXED) { Reg *t=a; a=b; b=t; }
        if((a->k!=GX && a->k!=GY) || b->k!=FIXED || b->cut || b->n!=1) continue;
        Range v=b->part[0];
        if(v.lo!=v.hi) continue;
        double c=z->k==ADD?-v.lo:v.lo;
        if(a->k==GX && c>=x.lo && c<=x.hi) { *mx=c; found|=1; }
        if(a->k==GY && c>=y.lo && c<=y.hi) { *my=c; found|=2; }
    }
    return found;
}
static bool witness(Program *p,Range x,Range y) {
    int t=probe(p,x,y);
    if(t==IN) return true;
    if(t!=MAYBE || p->relation!=EQ) return false;
    int sign=0;
    for(int i=0;i<4;i++) {
        t=probe(p,point(i&1?x.hi:x.lo),point(i&2?y.hi:y.lo));
        if(t==IN) return true;
        if(t==NEGATIVE || t==POSITIVE) {
            if(sign && sign!=t) return true;
            sign=t;
        }
    }
    return false;
}
/* A jump at c does not rule out a steep curve on either side.
   Search three disjoint subsets for a witness. The tiny excluded
   neighbourhoods are retained by the ordinary refinement below. */
static bool side_witness(Program *p,Range x,Range y,double c,bool vertical) {
    Range v=vertical?x:y;
    for(int i=0;i<3;i++) {
        Range t=i==0?point(c):i==1?(Range){v.lo,c?-upper(-c):-0x1p-1022}:
                                   (Range){c?upper(c):0x1p-1022,v.hi};
        if(t.lo<=t.hi && witness(p,vertical?t:x,vertical?y:t)) return true;
    }
    return false;
}

/* Bounded subpixel refinement, depth first. Stop at the first witness.
   If the current box straddles a domain boundary, a witness at a single
   defined point is still valid, but a sign change across it is not. */
static int refine(Program *p,Range x,Range y,int state,int depth) {
    double mx=(x.lo+x.hi)*0.5,my=(y.lo+y.hi)*0.5;
    int axes=p->r[p->count].axes;
    /* An unbroken phase spanning pi contains a zero of sin, cos
       or tan, including when the wave itself contains a pole. For
       a sum of squares require two independent coordinates. */
    Reg *r=p->r,*root=r+p->count,*u=r+root->a,*q=r+root->b;
    int waves[2]={0,0},count=0;
    Range span[2]={{INFINITY,-INFINITY},{INFINITY,-INFINITY}};
    if(!p->mixed && !depth && p->relation==EQ && q->k==FIXED && q->n==1 && !q->cut &&
       q->part[0].lo==0 && q->part[0].hi==0) {
        if(u->k>=SIN && u->k<=TAN) { count=1; waves[0]=root->a; }
        if(u->k==ADD) {
            Reg *a=r+u->a,*b=r+u->b;
            if(a->k==SQUARE && b->k==SQUARE && !(a->axes&b->axes)) {
                count=2; waves[0]=a->a; waves[1]=b->a;
            }
        }
        for(int i=0;i<count;i++) {
            Reg *f=r+waves[i],*a=r+f->a;
            if(f->k<SIN || f->k>TAN || a->n!=1 || a->cut) count=0;
        }
    }
    if(state==CUT && p->mixed) {
        if(ci_probe(p,x,y,true)==IN) return IN;
        if(!depth) { int t=ci_split(p,x,y); if(t!=CUT) return t; }
    }
    if(state==MAYBE && p->slope) {
        double a=(axes&1)?spread(p,1,upper(larger(x.hi-mx,mx-x.lo))):0;
        double b=(axes&2)?spread(p,2,upper(larger(y.hi-my,my-y.lo))):0;
        if(isfinite(a+b)) {
            int t=probe(p,point(mx),point(my));
            if(t==IN) return IN;
            Reg *z=p->r+p->count;
            if(z->n==1 && !z->cut && absolute(z->part[0]).lo>upper(a+b)) return OUT;
        }
    }
    if(!depth) {
        int hit=thresholds(p,x,y,&mx,&my);
        if(p->mixed && state==CUT && ci_find(p,x,y,mx,my)) return IN;
        if(state==CUT && !p->clip && axes==3 &&
           (((hit&1) && side_witness(p,x,y,mx,true)) ||
            ((hit&2) && side_witness(p,x,y,my,false)))) return IN;
        if(mx==x.lo || mx==x.hi) mx=(x.lo+x.hi)*.5;
        if(my==y.lo || my==y.hi) my=(y.lo+y.hi)*.5;
    }
    /* For a partial domain try integer witnesses explicitly. They are
       often the only defined points, e.g. for a factorial. */
    if(state==CUT && ceil(x.lo)<=x.hi && ceil(y.lo)<=y.hi &&
       probe(p,point(ceil(x.lo)),point(ceil(y.lo)))==IN) return IN;
    int sign=0,both=0;
    for(int i=0;i<5;i++) {
        if(axes!=3 && (i==2 || i==3)) continue;
        int t=probe(p,point(i==4?mx:i&1?x.hi:x.lo),
                      point(i==4?my:i==1||i==2?y.hi:y.lo));
        if(t==IN) return IN;
        for(int k=0;k<count;k++) {
            Reg *v=r+r[waves[k]].a;
            if(v->n==1 && !v->cut) {
                span[k].lo=smaller(span[k].lo,upper(v->part[0].hi));
                span[k].hi=larger(span[k].hi,-upper(-v->part[0].lo));
            }
        }
        /* In a thin band U^2 < c the sampled values of U^2 may all
           exceed c. Opposite signs of continuous U witness a point
           below c. For equality we still need the opposite side. */
        if(state==MAYBE && p->cross) {
            Reg *u=p->r+p->cross;
            if(u->n && !u->cut) {
                Range v=u->part[0];
                both|=v.lo>0?1:v.hi<0?2:0;
            }
            if(both==3) {
                if(p->relation!=EQ || sign==POSITIVE) return IN;
                sign=NEGATIVE;
            }
        }
        if(state==MAYBE && (t==NEGATIVE || t==POSITIVE)) {
            if(sign && sign!=t) return IN;
            sign=t;
        }
    }
    if(count) {
        int k=0;
        for(;k<count;k++) {
            Range v=span[k];
            double d=r[waves[k]].k==COS?pi/2:0;
            if(v.hi-v.lo>upper(pi)) continue;
            if(v.lo>v.hi || fabs(v.lo)>1e12 || fabs(v.hi)>1e12 ||
               ceil(upper((v.lo-d)/pi))>floor(-upper((d-v.hi)/pi))) break;
        }
        if(k==count) return IN;
    }
    if(!axes) return state;
    int children=axes==3?4:2;
    /* A one-variable relation is tested once per strip, leaving room
       for deeper binary subdivision even in the normal view. */
    if(depth<(axes==3?2:8) && p->extra>=children) p->extra-=children;
    else if(depth<(axes==3?7:13) && p->deep>=children && p->quota>=children) {
        /* Detail has a separate reserve, so a hard first pixel cannot
           consume the ordinary budget of every later pixel. */
        p->deep-=children; p->quota-=children;
    } else return state;
    int result=OUT;
    for(int i=0;i<children;i++) {
        int bits=axes==2?i*2:i;
        Range a=axes==2?x:bits&1?(Range){mx,x.hi}:(Range){x.lo,mx};
        Range b=axes==1?y:bits&2?(Range){my,y.hi}:(Range){y.lo,my};
        int t=probe(p,a,b);
        if(excluded(t)) continue;
        if(t!=IN) t=refine(p,a,b,t,depth+1);
        if(t==IN) return IN;
        if(t==MAYBE || (t==CUT && result==OUT)) result=t;
    }
    return state==CUT && result==MAYBE?CUT:result;
}

/* If one coordinate is an independent ordinate, certify whole arcs
   of a wave at once. Its usual interval enclosure is an outer bound.
   Values attained between two phase samples on a continuous interval
   give an INNER bound by the IVT. Split this bound at tangent poles:
   an interval on each side is attained, but no sign test spans a pole.
   Unclassified pixels still use the original GrafEq refinement. */
typedef struct {
    int axis,term,phase,ratio,rel,n;
    Range inner[4];
} Wave;
static Wave wave_form(Program *p) {
    Reg *r=p->r,*z=r+p->count;
    for(int swap=0;swap<2;swap++) {
        int v=swap?z->a:z->b,t=swap?z->b:z->a;
        int axis=r[v].k==GY?1:r[v].k==GX?2:0;
        if(!axis || r[t].axes!=axis) continue;
        int u=t,q=0,k=p->relation;
        if(k==EQ && r[t].k==DIV) {
            q=r[t].a; u=r[t].b;
            if(r[q].k!=FIXED || r[q].cut || r[q].n!=1 || has_zero(r[q].part[0])) continue;
        }
        if(r[u].k<SIN || r[u].k>TAN) continue;
        if(swap && k>=LT && k<=GE) k=k<GT?k+2:k-2;
        return (Wave){.axis=axis,.term=t,.phase=u,.ratio=q,.rel=k};
    }
    return (Wave){0};
}
static void arcs(Wave *w,Program *p,Range v) {
    Reg *r=p->r;
    int k=r[w->phase].k,f=r[w->phase].a;
    for(int i=1;i<=f;i++) evaluate(r,r+i,v,v,p->cache);
    if(r[f].n!=1 || r[f].cut) return;
    double a=INFINITY,b=-INFINITY;
    for(int j=0;j<3;j++) {
        Range t=point(!j?v.lo:j==1?v.hi:has_zero(v)?0:(v.lo+v.hi)*.5);
        for(int i=1;i<=f;i++) evaluate(r,r+i,t,t,p->cache);
        if(r[f].n!=1 || r[f].cut) continue;
        Range u=r[f].part[0];
        a=smaller(a,upper(u.hi));
        b=larger(b,-upper(-u.lo));
    }
    if(!(a<b) || !isfinite(a) || !isfinite(b)) return;
    if(b-a>upper(k==TAN?pi:2*pi)) {
        w->inner[w->n++]=k==TAN?(Range){-INFINITY,INFINITY}:(Range){-1,1};
        return;
    }
    if(fabs(a)>1e12 || fabs(b)>1e12) return;
    double l=trig(p->cache,k,a),h=trig(p->cache,k,b);
    double offset=k==COS?0:pi*.5;
    double first=ceil(upper((a-offset)/pi));
    double last=floor(-upper((offset-b)/pi));
    if(k==TAN) {
        if(first<=last) {
            w->inner[w->n++]=(Range){upper(l),INFINITY};
            w->inner[w->n++]=(Range){-INFINITY,-upper(-h)};
        } else if(upper(l)<-upper(-h))
            w->inner[w->n++]=(Range){upper(l),-upper(-h)};
    } else {
        double low=upper(smaller(l,h)),high=-upper(-larger(l,h));
        if(first<=last) {
            if(first<last || fmod(first,2)!=0) low=-1;
            if(first<last || fmod(first,2)==0) high=1;
        }
        if(low<=high) w->inner[w->n++]=(Range){low,high};
    }
}
static bool arc_hit(const Wave *w,Range y,Reg *r) {
    for(int i=0;i<w->n;i++) {
        Range t=w->inner[i];
        if(!w->ratio) {
            if(compare(w->rel,t,y)!=OUT) return true;
        } else {
            /* q/W = y iff W*y = q when q!=0. Use strict bounds on
               corner products; at a witness W cannot be zero. */
            Range a=r[w->ratio].part[0];
            int signs=0;
            for(int j=0;j<4;j++) {
                double m=(j&1?t.lo:t.hi)*(j&2?y.lo:y.hi);
                if(upper(m)<a.lo) signs|=1;
                if(-upper(-m)>a.hi) signs|=2;
            }
            if(signs==3) return true;
        }
    }
    return false;
}
static int strip(Program *p,Wave *w,const Graph *g,Range x,Range y,double step,int index) {
    Range v=w->axis==1?x:y;
    Reg outer=p->r[w->term];
    if(!outer.n) return 0;
    w->n=0;
    arcs(w,p,v);
    if(!w->n && outer.cut) {
        /* Test the closed domain edge, then seek witnesses strictly
           on either side of a pole or log singularity. The excluded
           neighbourhood stays in the ordinary interval fallback. */
        double mid=has_zero(v)?0:(v.lo+v.hi)*.5,mx=mid,my=mid;
        thresholds(p,x,y,&mx,&my);
        mid=w->axis==1?mx:my;
        for(int i=0;i<2;i++) {
            int before=w->n;
            Range side=i?(Range){mid,v.hi}:(Range){v.lo,mid};
            if(side.lo>=side.hi) continue;
            arcs(w,p,side);
            if(w->n==before) {
                double d=(side.hi-side.lo)*0x1p-16;
                if(i) side.lo+=d; else side.hi-=d;
                arcs(w,p,side);
            }
        }
    }
    int unknown=0;
    for(int i=0;i<(w->axis==1?GH:GW);i++) {
        int j=w->axis==1?GH/2-i:i-GW/2;
        double c=w->axis==1?g->cy:g->cx;
        Range t={c+(j-.5)*step,c+(j+.5)*step};
        if(compare(w->rel,outer.part[0],t)==OUT &&
           (outer.n==1 || compare(w->rel,outer.part[1],t)==OUT)) continue;
        if(!arc_hit(w,t,p->r)) {
            Range a=w->axis==1?x:t,b=w->axis==1?t:y;
            int s=probe(p,a,b);
            if(excluded(s)) continue;
            if(s!=IN) {
                p->quota=256;
                s=refine(p,a,b,s,0);
                if(s==MAYBE || s==CUT) unknown++;
                if(s!=IN && s!=MAYBE) continue;
            }
        }
        if(w->axis==1) graph_pixel(index,i,0); else graph_pixel(i,index,0);
    }
    return unknown;
}

/* GrafEq works on closed boxes, so a line through a pixel corner can
   light three parallel diagonals. Only for a proved total affine equality,
   keep the closest pixel of each column (or row for a steep line).
   Keep interval exclusion and all other relations unchanged. */
typedef struct { double a,b,c,half; } Stroke;
static __attribute__((noinline)) Stroke line_stroke(const Graph *g) {
    Stroke s={0};
    E f=g->f[0];
    if(!g->thin || op(f)!=EQ) return s;
    int saved=mark(),degree,m,n;
    Variables vars={.remaining=48};
    E lhs=left(f),rhs=right(f);
    if(g->complex_values) { lhs=ci_flat(lhs);rhs=ci_flat(rhs); }
    if(compare_extrema(&lhs,&rhs,EQ)!=EQ) return s;
    E t=polynomial_node(node(SUB,lhs,rhs),&vars,0,&degree);
    if(t && vars.two && degree==1) {
        E p[ROOT_DEG+1],q[ROOT_DEG+1];
        if(rational_parts(t,vars.x,p,&m,q,&n) && m==3 && !n && num(q[0])) {
            double a=scalar(p[vars.x==g->u?1:3]),b=scalar(p[vars.x==g->u?3:1]);
            double c=(a*g->cx+b*g->cy+scalar(p[0]))*g->scale;
            if(a && b && isfinite(c)) s=(Stroke){a,b,c,.5*fmax(fabs(a),fabs(b))};
        }
    }
    rewind_pool(saved);
    return s;
}

/* A screen tile is a Cartesian box, not a rectangle in (r,theta).
   Split at the horizontal axis before bounding the angles. The extreme
   angles of each half occur at corners. Test both sides of the seam
   separately so that e.g. theta=pi never crosses the positive x ray. */
static int sector(const Graph *g,Program *p,Range x,Range y,bool leaf) {
    Range a=absolute(x),b=absolute(y);
    Range r=widen(sqrt(a.lo*a.lo+b.lo*b.lo),sqrt(a.hi*a.hi+b.hi*b.hi));
    int axes=p->r[p->count].axes;
    bool full=g->v1-g->v0>=2*pi;
    if(full && !(axes&2)) {
        int t=probe(p,r,point(g->v0));
        if(excluded(t)) return OUT;
        if(leaf && t!=IN) {
            p->quota=128;
            return refine(p,r,point(g->v0),t,0);
        }
        return t;
    }
    bool origin=!r.lo;
    int result=OUT;
    for(int side=0;side<(origin?1:2);side++) {
        Range h=side?(Range){-y.hi,-y.lo}:y;
        if(!origin && h.hi<0) continue;
        double lo=g->v0,hi=g->v1;
        if(!origin) {
            if(h.lo<=0) h.lo=0;
            if(h.hi==0) h.hi=0;
            lo=atan2(x.hi<0?h.hi:h.lo,x.hi);
            hi=atan2(x.lo<0?h.lo:h.hi,x.lo);
            if(side) { double t=lo;lo=-hi;hi=-t; }
            double turn=2*pi*floor((g->v0-lo)/(2*pi));
            lo+=turn; hi+=turn;
        }
        for(int j=0;j<(origin?1:2);j++,lo+=2*pi,hi+=2*pi) {
            Range theta={larger(g->v0,-upper(-lo)),smaller(g->v1,upper(hi))};
            if(theta.lo>theta.hi) continue;
            int t=probe(p,r,theta);
            if(excluded(t)) continue;
            if(t==IN && (leaf || (full && !origin && (side?y.hi<0:y.lo>0)
                                 && lo>=g->v0 && hi<=g->v1))) return IN;
            if(leaf && t!=IN) {
                p->quota=64;
                Range clip[2]={x,y};
                if(p->mixed && t==CUT) p->clip=clip;
                t=refine(p,r,theta,t,0);
                p->clip=NULL;
                if(excluded(t)) continue;
                if(t==IN) return IN;
            }
            if(t!=CUT || result==OUT) result=t==CUT?CUT:MAYBE;
        }
    }
    return result;
}

/* Restrict the independent radius/angle enclosures to subpixels when
   both coordinates occur. This avoids false intersections from the
   corners of their Cartesian product, especially at the pole. */
static int polar_box(const Graph *g,Program *p,Range x,Range y,bool pixel) {
    bool split=pixel && (p->r[p->count].axes==3 || g->v1-g->v0<2*pi);
    int t=sector(g,p,x,y,pixel && !split);
    if(!split || t==IN || excluded(t)) return t;
    double u=(x.lo+x.hi)*.5,v=(y.lo+y.hi)*.5;
    int result=OUT;
    for(int i=0;i<4;i++) {
        Range a=i&1?(Range){u,x.hi}:(Range){x.lo,u};
        Range b=i&2?(Range){v,y.hi}:(Range){y.lo,v};
        int s=sector(g,p,a,b,true);
        if(s==IN) return IN;
        if(!excluded(s) && (s!=CUT || result==OUT)) result=s;
    }
    return result;
}

int graph_implicit(const Graph *g) {
    int saved=scratch_mark();
    /* A second sign region need not provide any periodic phase. */
    Conic form={0},other={0};
    bool polar=g->kind==G_IPOLAR;
    Stroke stroke=polar?(Stroke){0}:line_stroke(g);
    Program p=compile(g,&form,&other);
    /* Integer half-open tile bounds, each covering whole pixels. At most
       three pending siblings per level, with seven levels on a 128px LCD. */
    typedef struct { uint8_t l,r,t,b; } Tile;
    Tile stack[1+3*7]={{0,GW,0,GH}};
    /* An axis absent from the DAG cannot alter a witness. Classify
       the entire row or column once, with the same closed pixel boxes. */
    Wave wave={0};
    if(!polar && p.r && !p.mixed && !form.clip) wave=wave_form(&p);
    int axes=polar?3:wave.axis?wave.axis:p.r?p.r[p.count].axes:3;
    if(!p.r && form.phase.phase) {
        axes=!!(form.phase.d || form.alt.d)+2*!!(form.phase.e || form.alt.e);
        /* A phase varying by strictly more than pi per pixel has an
           interior zero line and both signs in EVERY pixel. This also
           suffices for a union or a product of nonparallel waves, but
           never proves a coupled intersection or a shared pole. */
        if((!form.joint || form.joint==PHASE_PRODUCT) && (form.phase.dense || form.alt.dense))
            axes=0;
    } else if(!p.r && !form.joint && !form.clip && !form.hole && !stroke.half)
        axes=(form.a || form.b || form.d)+2*(form.b || form.c || form.e);
    int n=1,uncertain=0;
    double step=1/g->scale;
    while(n) {
        Tile q=stack[--n];
        Range x,y;
        int t;
        bool partial=false;
        if(!p.r) {
            int l=2*q.l-GW-1,r=2*q.r-GW-1,b=GH-2*q.b+1,h=GH-2*q.t+1;
            if(form.clip==1) { if(r<0) continue; if(l<0) { partial=true; l=0; } }
            if(form.clip==2) { if(h<0) continue; if(b<0) { partial=true; b=0; } }
            t=conic_box(&form,l,r,b,h);
            if(form.joint==LEVEL_MEET && t!=OUT) {
                int v=conic_box(&other,l,r,b,h);
                if(t==IN || v==OUT) t=v;
            } else if((form.joint==LEVEL_UNION || form.joint==SPLIT_UNION) && t!=IN) {
                int v=conic_box(&other,l,r,b,h);
                if(t==OUT || v==IN) t=v;
            }
        } else {
            x=(Range){g->cx+(q.l-GW/2-0.5)*step,g->cx+(q.r-GW/2-0.5)*step};
            y=(Range){g->cy+(GH/2-q.b+0.5)*step,g->cy+(GH/2-q.t+0.5)*step};
            if(form.clip) {
                Range *v=form.clip==1?&x:&y;
                if(v->hi<0) continue;
                if(v->lo<0) { partial=true; v->lo=0; }
            }
            t=polar?polar_box(g,&p,x,y,q.r-q.l==1 && q.b-q.t==1):probe(&p,x,y);
        }
        if(partial && t==IN && (q.r-q.l>1 || q.b-q.t>1)) t=MAYBE;
        if(excluded(t)) continue;
        bool pixel=(!(axes&1) || q.r-q.l==1) && (!(axes&2) || q.b-q.t==1);
        if(pixel && stroke.half) {
            double v=stroke.a*(q.l-GW/2)+stroke.b*(GH/2-q.t)+stroke.c;
            if(v< -stroke.half || v>=stroke.half) continue;
        }
        if(t==IN || (!p.r && pixel)) {
            for(int j=q.t;j<q.b;j++) graph_line(q.l,j,q.r-1,j);
            continue;
        }
        if(pixel && wave.axis) {
            uncertain+=strip(&p,&wave,g,x,y,step,wave.axis==1?q.l:q.t);
            continue;
        }
        if(pixel) {
            p.quota=256;
            if(!polar) t=refine(&p,x,y,t,0);
            if(t==MAYBE || t==CUT) uncertain+=(q.b-q.t)*(q.r-q.l);
            /* On a monochrome LCD retain continuous candidates (tangencies,
               isolated roots), but never join across an unresolved jump. */
            if(t==IN || t==MAYBE)
                for(int j=q.t;j<q.b;j++) graph_line(q.l,j,q.r-1,j);
            continue;
        }
        int m=axes&1?(q.l+q.r)/2:q.l,h=axes&2?(q.t+q.b)/2:q.t;
        stack[n++]=(Tile){m,q.r,h,q.b};
        if(q.t<h) stack[n++]=(Tile){m,q.r,q.t,h};
        if(q.l<m) stack[n++]=(Tile){q.l,m,h,q.b};
        if(q.l<m && q.t<h) stack[n++]=(Tile){q.l,m,q.t,h};
    }
    scratch_release(saved);
    return uncertain;
}
