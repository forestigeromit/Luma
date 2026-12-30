/* Necessary strict sign conditions for an open real branch. This runs
   before strict integration, on the parsed expression. Never infer
   non-elementarity from a missing domain or an arithmetic limitation. */
#include "qfield.h"

enum { MAX_SIGNS=5 };
typedef struct {
    E x; int n; const QPoly *p[MAX_SIGNS]; QPoly *line[2];
    E bound[2]; bool empty;
    const QPoly *either[2*MAX_SIGNS];
    int pairs;
} Signs;

/* Compare normalized rational endpoints without promoting to REAL.
   Products of signed 31-bit numerators and positive denominators fit. */
static bool before(E a,E b) {
    return (int64_t)num(a)*den(b)<(int64_t)num(b)*den(a);
}
/* Does |u| <= 1 hold on every real interval? For a non-strict
   outer constraint the equality points must also be isolated.
   A nonconstant rational phase guarantees this for sin and cos. */
static bool at_most_one(E u,E x,bool allow_equality) {
    int k=op(u);
    if(k==ABS || k==NEG) return at_most_one(left(u),x,allow_equality);
    if(k==POW && cas_exact_num(right(u))>0)
        return at_most_one(left(u),x,allow_equality);
    if(k==TANH) return true;
    if(k==DIV && isint(left(u),1) && op(right(u))==COSH)
        u=right(u);
    else if(k!=SIN && k!=COS) return false;
    if(allow_equality) return true;
    QFrac q;
    return qf_read(left(u),x,&q) && (q.p.d || q.q.d);
}
/* Weak signs suffice to exclude a logarithm of a nonpositive sum.
   Zero is harmless in either sign class. Unknown terms give no sign. */
static int log_sign(E f) {
    tick();
    int k=op(f);
    if(k==NUM) return num(f)<0?-1:1;
    if(k==PI || k==EULER || k==EXP || k==COSH || k==ABS || k==SQRT) return 1;
    E a=left(f),b=right(f);
    if(k==SUB && op(a)==NUM && num(a)<=den(a) &&
       (op(b)==COSH || (op(b)==EXP && log_sign(left(b))>0))) return -1;
    if(k==NEG) return -log_sign(a);
    if(k==ATAN || k==TANH || k==SINH) return log_sign(a);
    if(k==POW && op(b)==NUM && !(num(b)%2)) return 1;
    if(k<ADD || k>DIV) return 0;
    int l=log_sign(a);
    if(!l) return 0;
    int r=log_sign(b);
    if(k==MUL || k==DIV) return l*r;
    if(k==SUB) r=-r;
    return l==r?l:0;
}
extern E risch_primitive_term(E,E);
/* For negative exponential terms apply exp(p)>=1+p, or the
   stronger 1+p+p^2/2 if p>=0. Bound sin and tanh in either
   direction by |p| if its sign is known. This retains correlations
   lost by replacing each wave by 1. Build exact unevaluated nodes. */
static E envelope(E f,bool lower,bool *used,E positive) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==ADD || k==SUB || k==NEG) {
        E u=envelope(a,lower!=(k==NEG),used,positive);
        E v=k==NEG?0:envelope(b,lower!=(k==SUB),used,positive);
        return a==u && b==v?f:node(k,u,v);
    }
    if(k==MUL && op(a)==NUM) {
        E v=envelope(b,lower!=(num(a)<0),used,positive);
        return v==b?f:node(k,a,v);
    }
    if(lower && (k==EXP || k==COSH)) {
        *used=true;
        E t=integer(1);
        if(k==EXP) {
            t=node(ADD,t,a);
            if(a!=positive && log_sign(a)<=0) return t;
        }
        E two=integer(2);
        return node(ADD,t,node(DIV,node(POW,a,two),two));
    }
    if(k==SIN || k==TANH) {
        int sign=a==positive?1:positive && op(positive)==NEG && left(positive)==a?-1:log_sign(a);
        if(sign) return lower==(sign<0)?a:node(NEG,a,0);
    }
    return f;
}
/* A free primitive can only enlarge the domain. */
static bool nonpositive_rational(E g,E l,E x,const Signs *s) {
    E z=x;
    if(l) {
        z=var('~');
        if(z==x) return false;
        g=subst(g,l,z);
    }
    QFrac q;
    QPoly sign;
    if(!qf_read(g,z,&q) || !qp_mul(&sign,&q.p,&q.q)) return false;
    const QPoly *conditions[3]={&sign};
    int count=1;
    /* Keep known interval endpoints only for a polynomial in x,
       never for a substituted free log or arctangent. */
    if(s && !l) for(int i=0;i<2;i++)
        if(s->line[i]) conditions[count++]=s->line[i];
    return qp_common_interval(conditions,count)==0;
}
extern E risch_circle_chart(E,E,E *);
/* Sufficient for |p|<pi/2. For example atan(x)^2/2 is bounded
   by pi^2/8, strictly below pi/2. Use only rational comparisons. */
static bool central(E p,E x) {
    if(at_most_one(p,x,true) || op(p)==ATAN) return true;
    if(op(p)==NUM) return before(integer(-1),p) && before(p,integer(1));
    if(op(p)==NEG) return central(left(p),x);
    E a=left(p),b=right(p);
    /* Exact rational bounds cover additive phases as well. */
    if(op(p)==ADD || op(p)==SUB) {
        E l=risch_primitive_term(p,x),h=rat(3,2);
        return nonpositive_rational(node(SUB,p,h),l,x,NULL) &&
               nonpositive_rational(node(SUB,node(NEG,p,0),h),l,x,NULL);
    }
    if(op(p)==DIV && op(b)!=NUM) {
        E g=node(SUB,node(POW,p,integer(2)),integer(1));
        return nonpositive_rational(g,risch_primitive_term(p,x),x,NULL);
    }
    if(op(p)==DIV && op(b)==NUM && num(b)) {
        E t=a;
        a=divide(integer(1),b);
        b=t;
    } else if(op(p)!=MUL) return false;
    return op(a)==NUM && 2*(int64_t)num(a)<=den(a) && -2*(int64_t)num(a)<=den(a) &&
           op(b)==POW && isint(right(b),2) && op(left(b))==ATAN;
}
/* P/Q>0 needs either both signs positive or both negative.
   In a half-angle chart their product can have a much larger
   degree and intermediate coefficients. Keep the tests separate. */
static bool sign_pair_empty(QFrac q,const QPoly *a,const QPoly *b) {
    const QPoly *p[4]={&q.p,&q.q};
    int n=2;
    if(a) p[n++]=a;
    if(b) p[n++]=b;
    if(qp_common_interval(p,n)!=0) return false;
    E minus=integer(-1);
    return qp_scale(&q.p,minus) && qp_scale(&q.q,minus) && qp_common_interval(p,n)==0;
}
static bool no_sign_pair(E f,E t,const QPoly *box) {
    QFrac q;
    return qf_read(f,t,&q) && sign_pair_empty(q,box,NULL);
}

/* Bound a rational phase by eliminating strict violations on the
   actual x interval. Never narrow the enclosure on an inconclusive
   query. The finite initial window is only a search bound. */
enum { SCALE=1000000, QUARTER=1570796, WINDOW=256*SCALE };
static bool phase_leq(const QFrac *q,const Signs *s,bool negative,int value,int scale) {
    tick();
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    QFrac v=*q;
    bool ok=(!negative || qp_scale(&v.p,integer(-1))) &&
            qp_addmul(&v.p,&v.q,0,rat(-value,scale)) &&
            sign_pair_empty(v,s?s->line[0]:NULL,s?s->line[1]:NULL);
    cas_rewind(mem,saved);
    return ok;
}
static int phase_upper(const QFrac *q,const Signs *s,bool negative) {
    int lo=-WINDOW,hi=WINDOW;
    /* A large trial bound may itself overflow exact coefficients. */
    while(!phase_leq(q,s,negative,hi,SCALE)) {
        if(hi<=SCALE) return WINDOW+1;
        hi/=2;
    }
    while(hi-lo>1) {
        int mid=lo+(hi-lo)/2;
        if(phase_leq(q,s,negative,mid,SCALE)) hi=mid;
        else lo=mid;
    }
    return hi;
}
/* Refine nonintegral endpoints by up to three decimal places.
   The current upper endpoint is already certified, so a failed
   comparison can only reduce precision. Return nanoradians. */
static int64_t refine(const QFrac *q,const Signs *s,bool negative,int hi) {
    int scale=SCALE;
    while(scale<1000000000 && hi%scale && hi<INT32_MAX/10 && hi>1-INT32_MAX/10) {
        scale*=10; hi*=10;
        int lo=hi-10;
        while(hi-lo>1) {
            int mid=lo+(hi-lo)/2;
            if(phase_leq(q,s,negative,mid,scale)) hi=mid;
            else lo=mid;
        }
    }
    return (int64_t)hi*(1000000000/scale);
}
/* Use nanoradians for local angles and 10^-12 radian bounds for
   quadrant shifts. The two adjacent integers bounding pi/2 at both
   scales follow by alternating sums through terms 10 and 11 of
   pi/4 = 4 atan(1/5) - atan(1/239).
   The sine series through degree 15 has alternating tail <1 unit.
   In its recurrence round d^2/S down first to avoid overflow, then
   round each term down. The propagated error is <3 units per term:
   3*(1.58^2/6) + 1.58/6 + 1 < 3. The first term is exact.
   All products fit in signed 64 bits, even for SH. */
enum { WAVE_SCALE=1000000000, HALF_PI=1570796326 };
static int sine_bound(int d,bool upper) {
    if(d<0) d=0;
    if(d>HALF_PI) return upper?WAVE_SCALE:WAVE_SCALE-24;
    int64_t d2=(int64_t)d*d/WAVE_SCALE;
    int term=d,sum=d;
    for(int i=2;i<=14;i+=2) {
        term=(int)(term*d2/((int64_t)i*(i+1)*WAVE_SCALE));
        sum+=i%4==2?-term:term;
    }
    if(upper) return sum>=WAVE_SCALE-24?WAVE_SCALE:sum+24;
    return sum<24?0:sum-24;
}
/* On [a,b] the sign of the chart variable is constant. Horner
   interval evaluation can certify strict signs without constructing
   Sturm products. Inexact coefficients yield no certificate. */
static int box_sign(const QPoly *p,E a,E b) {
    E lo=p->c[p->d],hi=lo;
    if(num(a)<0 && num(b)>0) return 0;
    for(int i=p->d-1;i>=0;--i) {
        if(num(b)<=0) { E t=lo; lo=hi; hi=t; }
        E u=mul(lo,num(lo)<0?b:a),v=mul(hi,num(hi)<0?a:b);
        if(op(u)!=NUM || op(v)!=NUM) return 0;
        lo=add(u,p->c[i]); hi=add(v,p->c[i]);
        if(op(lo)!=NUM || op(hi)!=NUM) return 0;
    }
    return num(lo)>0?1:num(hi)<0?-1:0;
}
/* In each closed quadrant enclose the wave by monotonicity.
   Tangent poles give open rays, never an interval joining their
   two sides. E handle zero denotes an absent endpoint. */
static bool quadrant_empty(const QFrac *g,int wave,int k,int l,int h) {
    if(wave==COS) k++;
    k=(k%4+4)%4;
    int sl=sine_bound(l,false),sh=sine_bound(h,true);
    int cl=sine_bound(HALF_PI-h,false),ch=sine_bound(HALF_PI+1-l,true);
    E a,b;
    if(wave==TAN) {
        if(k%2) {
            a=sl?rat(-ch,sl):0;
            b=rat(-cl,sh);
        } else {
            a=rat(sl,ch);
            b=cl?rat(sh,cl):0;
        }
        /* The tangent has an exact bound at the midpoint
           in the enclosing quadrant, independent of sine rounding. */
        E mid=integer(k%2?-1:1);
        if(l>HALF_PI/2 && (!a || before(a,mid))) a=mid;
        if(h<=HALF_PI/2 && (!b || before(mid,b))) b=mid;
    } else {
        int lo=k%2?cl:sl,hi=k%2?ch:sh;
        a=rat(k>=2?-hi:lo,WAVE_SCALE);
        b=rat(k>=2?-lo:hi,WAVE_SCALE);
    }
    /* Small outward dyadic endpoints keep higher degree Sturm
       products compact. Skip the rounding for linear inequalities. */
    if(g->p.d>1 || g->q.d>1) {
        if(a) {
            int64_t m=((int64_t)num(a)*32-(num(a)<0?den(a)-1:0))/den(a);
            if(m>=-INT32_MAX && m<=INT32_MAX) a=rat((int)m,32);
        }
        if(b) {
            int64_t m=((int64_t)num(b)*32+(num(b)>0?den(b)-1:0))/den(b);
            if(m>=-INT32_MAX && m<=INT32_MAX) b=rat((int)m,32);
        }
    }
    if(a && b && !before(a,b)) return false;
    if(a && b && (g->p.d>1 || g->q.d>1) &&
       box_sign(&g->p,a,b)*box_sign(&g->q,a,b)<0) return true;
    QPoly left={.d=1,.c={a?neg(a):0,integer(1)}};
    QPoly right={.d=1,.c={b,integer(-1)}};
    return sign_pair_empty(*g,a?&left:NULL,b?&right:NULL);
}
/* Purely syntactic substitution. Do not simplify a large rational
   expression in the wave variable before qf_read checks exactness. */
static E wave_variable(E f,E wave,E t) {
    if(f==wave) return t;
    if(op(f)<ADD) return f;
    E a=wave_variable(left(f),wave,t),b=right(f);
    return node(op(f),a,b?wave_variable(b,wave,t):0);
}
static bool bounded_circle(E f,E chart,E t,E phase,E x,const Signs *s) {
    QFrac q,g;
    if(!qf_read(phase,x,&q) || (!q.p.d && !q.q.d)) return false;
    if(q.p.d>q.q.d && (!s || !s->line[0] || !s->line[1])) return false;
    int hi=phase_upper(&q,s,false);
    if(hi>WINDOW) return false;
    int lo=-phase_upper(&q,s,true);
    if(lo< -WINDOW || hi<lo || hi-lo>5*QUARTER) return false;
    /* Prefer the original wave to keep the rational sign tests
       linear for affine offsets. Use the half-angle chart for a
       mixture of sine, cosine and tangent at the same phase. */
    int wave=0;
    for(int k=SIN;k<=TAN;k++) if(depends(f,node(k,phase,0))) {
        if(wave) { wave=0; break; }
        wave=k;
    }
    int64_t lower_bound=-refine(&q,s,true,-lo),upper_bound=refine(&q,s,false,hi);
    if(wave) chart=wave_variable(f,node(wave,phase,0),t);
    else {
        wave=TAN;
        lower_bound=(lower_bound-1)/2;
        upper_bound=(upper_bound+1)/2;
        lo=(lo-1)/2;
        hi=(hi+1)/2;
    }
    if(!qf_read(chart,t,&g)) return false;
    /* Integer division truncates toward zero. Two extra neighbours
       cover both truncation and the sub-unit uncertainty of pi/2. */
    bool seen=false;
    for(int k=lo/QUARTER-2;k<=hi/QUARTER+2;k++) {
        /* A nonconstant rational phase takes the value zero only
           at isolated points. Use only the adjoining open quadrant. */
        if((k<0 && lo>=0) || (k>=0 && hi<=0)) continue;
        const int64_t q=1570796326794LL;
        int64_t lower=lower_bound*1000-k*(q+(k>0));
        int64_t upper=upper_bound*1000-k*(q+(k<0));
        if(upper<0 || lower>q) continue;
        int l=lower<0?0:(int)(lower/1000);
        int h=upper>q?HALF_PI+1:(int)((upper+999)/1000);
        int saved=mark();
        bool empty=quadrant_empty(&g,wave,k,l,h);
        rewind_pool(saved);
        if(!empty) return false;
        seen=true;
    }
    return seen;
}
static bool circle_empty(E f,E x,const Signs *s) {
    E t=var('~'),p;
    E g=risch_circle_chart(f,t,&p);
    if(!g) return false;
    /* The direct tangent coordinate keeps powers small when
       no sine or cosine remains in the resulting expression. */
    E a=node(TAN,p,0);
    if(depends(f,a) && no_sign_pair(wave_variable(f,a,t),t,NULL)) return true;
    if(bounded_circle(f,g,t,p,x,s)) return true;
    if(!central(p,x)) return no_sign_pair(g,t,NULL);
    /* Restrict tan(p/2) to (-1,1), (0,1), or (-1,0). Excluding
       the endpoint zero is safe for a strict positivity test. */
    int sign=log_sign(p);
    if(!sign && s) {
        if(nonpositive_rational(node(NEG,p,0),0,x,s)) sign=1;
        else if(nonpositive_rational(p,0,x,s)) sign=-1;
    }
    QPoly box={.d=2,.c={integer(!sign),integer(sign),integer(-1)}};
    return no_sign_pair(g,t,&box);
}
/* A second phase, rational prefactor or shift prevents the one-variable circle
   chart from accepting the entire argument.  Split only mixed trees.
   Signs here are weak, so multiplication and division stay valid on
   every open component on which the original expression is defined.
   An inconclusive subtest never excludes a branch. */
static int sign_axes(E f,E x,E *phase) {
    tick();
    int k=op(f);
    if(f==x) return 1;
    if(k==SIN || k==COS || k==TAN) {
        if(!*phase) *phase=left(f);
        return left(f)==*phase?2:3;
    }
    if(k==NEG || k==POW) return sign_axes(left(f),x,phase);
    if(k<ADD || k>DIV) return 0;
    int a=sign_axes(left(f),x,phase);
    return a|sign_axes(right(f),x,phase);
}
static int sign_fields(E f,E x) {
    E phase=0;
    return sign_axes(f,x,&phase);
}
/* For opposite weak signs, try separating the two moduli at 1.
   If |a|>=1 and |b|<=1, a+b retains the weak sign of a. Both
   estimates must hold on the entire allowed branch. */
static bool dominant(E a,E b,int sign,E x,const Signs *s) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E one=integer(1);
    if(sign>0) { a=node(NEG,a,0); b=node(NEG,b,0); }
    bool ok=circle_empty(node(ADD,a,one),x,s) && circle_empty(node(SUB,b,one),x,s);
    cas_rewind(mem,saved);
    return ok;
}
/* Correlated arguments on a single monotone arc. The rational
   enclosures lie strictly inside the poles of tan. Compare u-v
   directly: their individual ranges need not be disjoint. */
static int arc(const QFrac *q,const Signs *s) {
    int sign=phase_leq(q,s,true,0,1)?1:phase_leq(q,s,false,0,1)?-1:0;
    if(!sign) return 0;
    if(phase_leq(q,s,sign<0,3,2)) return sign;
    if(phase_leq(q,s,sign>0,-8,5) && phase_leq(q,s,sign<0,3,1)) return 2*sign;
    return 0;
}
static int wave_difference(E f,E x,const Signs *s) {
    int h=op(left(f));
    if(h<SIN || h>TAN || h!=op(right(f)) || (op(f)==ADD && h==COS)) return 0;
    E u=left(left(f)),v=left(right(f));
    if(op(f)==ADD) v=node(NEG,v,0);
    int mem=scratch_mark(),d=0;
    QFrac *q=scratch_try(sizeof *q);
    int a=q && qf_read(u,x,q)?arc(q,s):0;
    if(a && qf_read(v,x,q) && arc(q,s)==a && qf_read(node(SUB,u,v),x,q)) {
        int sign=h==TAN?1:h==COS?(a>0?-1:1):(a==1 || a==-1?1:-1);
        if(phase_leq(q,s,false,0,1)) d=-sign;
        else if(phase_leq(q,s,true,0,1)) d=sign;
    }
    scratch_release(mem);
    return d;
}
static int branch_sign(E f,E x,const Signs *s,int depth) {
    if(!depth) return 0;
    int sign=log_sign(f);
    if(sign) return sign;
    int fields=sign_fields(f,x);
    if(!fields) return 0;
    if(fields==3) {
        int k=op(f);
        if(k==NEG) return -branch_sign(left(f),x,s,depth-1);
        if(k<ADD || k>DIV) return 0;
        int a=branch_sign(left(f),x,s,depth-1);
        if(!a) return 0;
        int b=branch_sign(right(f),x,s,depth-1);
        if(k==MUL || k==DIV) return a*b;
        if(k==SUB) b=-b;
        if(a==b) return a;
        if(!b || sign_fields(left(f),x)!=2 || sign_fields(right(f),x)!=2) return 0;
        int saved=mark();
        E r=k==SUB?node(NEG,right(f),0):right(f);
        int d=dominant(left(f),r,a,x,s)?a:dominant(r,left(f),b,x,s)?b:0;
        if(!d) d=wave_difference(f,x,s);
        rewind_pool(saved);
        return d;
    }
    /* Prove the absence of one strict sign using exact arithmetic.
       Reclaim the chart before trying its opposite. */
    for(int j=-1;j<=1;j+=2) {
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        E g=j<0?f:node(NEG,f,0);
        bool excluded=fields==1?nonpositive_rational(g,0,x,s):circle_empty(g,x,s);
        cas_rewind(mem,saved);
        if(excluded) return j;
    }
    return 0;
}
static bool nonpositive_on(E f,E x,E positive,const Signs *s) {
    if(log_sign(f)<0) return true;
    if(op(f)<ADD || op(f)>TAN) return false;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    bool used=false;
    E g=envelope(f,false,&used,positive);
    bool blocked=used && nonpositive_rational(g,risch_primitive_term(g,x),x,s);
    if(!blocked && op(f)==SUB && op(right(f))==EXP) {
        E p=left(right(f));
        blocked=nonpositive_rational(sub(left(f),add(integer(1),p)),risch_primitive_term(p,x),x,s);
    }
    if(!blocked) blocked=circle_empty(f,x,s);
    cas_rewind(mem,saved);
    if(!blocked && sign_fields(f,x)==3) blocked=branch_sign(f,x,s,10)<0;
    return blocked;
}
bool risch_log_nonpositive(E f,E x) {
    return nonpositive_on(f,x,0,NULL);
}
/* Replace additive bounded waves by an upper bound only as a
   necessary condition for a positive log argument. Reverse the
   inequality on the right side of a subtraction. */
static E wave_bound(E f,E x,bool lower) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==ADD || k==SUB) {
        E p=wave_bound(a,x,lower),q=wave_bound(b,x,lower!=(k==SUB));
        if(a==p && b==q) return f;
        E z=binary(k,p,q);
        return op(z)==REAL?f:z;
    }
    if(k==NEG) return neg(wave_bound(a,x,!lower));
    E w=k==MUL && op(a)==NUM?b:f;
    if(!at_most_one(w,x,true)) return f;
    E bound=w==f?integer(1):unary(ABS,a);
    return lower?neg(bound):bound;
}
/* |sin(t^n)| and |tanh(t^n)| are bounded by min(1,|t|^n)
   and hence by |t| for n>=1. Thus t +/- wave > 0 requires t>0. */
static bool dominated(E wave,E t) {
    int k=op(wave);
    if(k!=SIN && k!=TANH) return false;
    E p=left(wave);
    if(op(p)==POW && op(right(p))==NUM && num(right(p))>=den(right(p))) p=left(p);
    return p==t;
}
static E log_bound(E f,E x) {
    int k=op(f);
    if(k!=ADD && k!=SUB) return f;
    E a=left(f),b=right(f);
    if(dominated(b,a)) return a;
    if(dominated(a,b)) return k==ADD?b:neg(b);
    return wave_bound(f,x,false);
}
/* Odd powers preserve both strict and weak inequalities on R.
   For a sum or difference of two products choose a common odd m
   and compare U^m with (+/-V)^m instead. Negative exponents are
   allowed wherever the original powers are defined. Leave all
   arithmetic to the exact rational reader, including constants. */
static int odd_lcm(int a,int b) {
    int u=a,v=b;
    while(v) { int t=u%v; u=v; v=t; }
    if(!u) return 0;
    int64_t m=(int64_t)(a/u)*b;
    return m<=INT32_MAX?(int)m:0;
}
static int odd_order(E f) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==NEG) return odd_order(a);
    if(k==MUL || k==DIV) return odd_lcm(odd_order(a),odd_order(b));
    if(k!=POW || op(b)!=NUM || !(den(b)%2)) return 1;
    return den(b);
}
static E odd_power(E f,int m) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==NUM && den(f)==1 && num(f)>=-1 && num(f)<=1) return f;
    if(k==NEG) return node(NEG,odd_power(a,m),0);
    if(k==MUL || k==DIV) return node(k,odd_power(a,m),odd_power(b,m));
    if(k==POW && op(b)==NUM && !(m%den(b))) {
        /* Check the bound before multiplication. This also avoids
           an unbounded SH GCC 13 treg-combine pass on a 64-bit test. */
        int e=num(b),k=m/den(b);
        if(e && k<=ROOT_DEG && e<=ROOT_DEG/k && e>=-ROOT_DEG/k) {
            int n=e*k;
            return n==1?a:node(POW,a,integer(n));
        }
    }
    return node(POW,f,integer(m));
}
static E odd_comparison(E f) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==ADD || k==SUB) {
        int m=odd_lcm(odd_order(a),odd_order(b));
        return m>1?node(k,odd_power(a,m),odd_power(b,m)):f;
    }
    /* Across products and quotients only the signs and zero sets
       of the factors matter. Each can use its own odd power. */
    if(k==MUL || k==DIV || k==NEG) {
        E u=odd_comparison(a),v=b?odd_comparison(b):0;
        return u==a && v==b?f:node(k,u,v);
    }
    return k==POW && cas_exact_den(b)>1 && den(b)%2?odd_power(f,den(b)):f;
}
/* More general polynomial factors can have mixed coefficient signs.
   If opposite signs have no common open cell, the rational factor
   is nonnegative wherever the previous restrictions hold. */
static bool nonpos_tail(const QPoly *,int);
static __attribute__((noinline)) bool positive_factor(const Signs *s,E f) {
    QFrac q;
    QPoly p;
    if(!qf_read(f,s->x,&q) || qp_zero(&q.p) || !qp_mul(&p,&q.p,&q.q)) return false;
    if(!qp_scale(&p,integer(-1))) return false;
    if(p.d>=2 && !(p.d%2) && nonpos_tail(&p,2)) {
        q.p=p;
        for(int j=1;j<p.d;j+=2)
            if(op(q.p.c[j]=neg(q.p.c[j]))!=NUM) return false;
        if(nonpos_tail(&q.p,2)) return true;
    }
    if(s->n>=MAX_SIGNS) return false;
    const QPoly *v[MAX_SIGNS];
    for(int j=0;j<s->n;j++) v[j]=s->p[j];
    v[s->n]=&p;
    return qp_common_interval(v,s->n+1)==0;
}
/* On open real intervals positive and negative odd powers, including
   reduced odd-denominator powers with odd numerator, preserve sign.
   For a weak sign condition discard a nonnegative factor only after
   proving it cannot vanish on an interval. A square of a zero
   polynomial or a piecewise zero function cannot be discarded. */
static bool remove_positive(E f,const Signs *s,bool strict) {
    extern bool risch_nonzero_rational(E,E);
    int sign=log_sign(f);
    if(!sign && (op(f)==ADD || op(f)==SUB)) {
        int saved=mark();
        bool positive=positive_factor(s,f);
        rewind_pool(saved);
        return positive;
    }
    if(sign<=0) return false;
    if(strict || op(f)==EXP || op(f)==COSH) return true;
    if(op(f)==SQRT || op(f)==ABS || op(f)==POW) f=left(f);
    return risch_nonzero_rational(f,s->x);
}
static E sign_core(E f,const Signs *s,bool strict) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==POW && op(b)==NUM && num(b)%2 && den(b)%2) return sign_core(a,s,strict);
    if(k==MUL || k==DIV) {
        if(remove_positive(b,s,strict)) return sign_core(a,s,strict);
        if(remove_positive(a,s,strict)) return sign_core(b,s,strict);
    } else if(k!=NEG) return f;
    E u=sign_core(a,s,strict),v=b?sign_core(b,s,strict):0;
    return u==a && v==b?f:node(k,u,v);
}
extern E risch_log_sign_argument(E);
static void require_positive(Signs *s,E arg,bool log) {
    if(log) arg=risch_log_sign_argument(arg);
    if(op(arg)==NUM || op(arg)==REAL) {
        if(scalar(arg)<0 || (log && !scalar(arg))) s->empty=true;
        return;
    }
    if(log) {
        /* Earlier strict inequalities may already fix a half-axis. */
        E pos=s->bound[1] && num(s->bound[1])>=0?s->x:
              s->bound[0] && num(s->bound[0])<=0?neg(s->x):0;
        if(nonpositive_on(arg,s->x,pos,s)) { s->empty=true; return; }
        E bound=log_bound(arg,s->x);
        if(bound!=arg) {
            arg=bound;
            if(isint(arg,0) || nonpositive_on(arg,s->x,pos,s)) { s->empty=true; return; }
        }
    }
    if(op(arg)==NEG) {
        int k=op(left(arg));
        if(k==EXP || k==COSH || (log && (k==SQRT || k==ABS))) {
            s->empty=true;
            return;
        }
    }
    if(op(arg)==LOG) {
        if(at_most_one(left(arg),s->x,log)) { s->empty=true; return; }
        arg=node(SUB,left(arg),integer(1));
    }
    if(op(arg)==ATAN) arg=left(arg);
    if(s->n==MAX_SIGNS || !depends(arg,s->x)) return;
    QFrac v;
    if(!qf_read(odd_comparison(arg),s->x,&v)) return;
    if(qp_zero(&v.p)) {
        if(log) s->empty=true;
        return;
    }
    /* P/Q and P*Q have the same sign wherever Q!=0. A nonzero
       polynomial has only isolated zeros and cannot supply a branch. */
    QPoly a;
    if(!qp_mul(&a,&v.p,&v.q)) return;
    if(a.d>2) {
        QPoly d=a,h;
        if(qp_desquare(&d,&h)) a=d;
    }
    if(!a.d) {
        if(num(a.c[0])<0) s->empty=true;
        return;
    }
    /* A strict half-line a*x+b>0 only constrains one end. Retain
       the tightest endpoint of each kind for nonlinear sign queries. */
    int which=-1;
    if(a.d==1) {
        E root=divide(neg(a.c[0]),a.c[1]);
        if(op(root)==NUM) {
            which=num(a.c[1])>0;
            E old=s->bound[which];
            if(old && !(which?before(old,root):before(root,old))) return;
            s->bound[which]=root;
            if(s->bound[0] && s->bound[1] && !before(s->bound[1],s->bound[0]))
                s->empty=true;
            if(s->line[which]) { *s->line[which]=a; return; }
        }
    }
    for(int j=0;j<s->n;j++) if(s->p[j]->d==a.d &&
       !memcmp(s->p[j]->c,a.c,(a.d+1)*sizeof(E))) return;
    QPoly *stored=scratch_try(sizeof *stored);
    if(stored) {
        *stored=a;
        s->p[s->n++]=stored;
        if(which>=0) s->line[which]=stored;
    }
}
static bool varying_power(E e,E x) {
    QFrac q;
    return qf_read(e,x,&q) && (q.p.d || q.q.d);
}
static void check_denominator(E f,E x) {
    int k=op(f);
    if(k!=ADD && k!=SUB) return;
    E a=left(f),b=right(f),d=right(a);
    if(op(a)!=POW || op(b)!=POW || d!=right(b) || op(d)!=NUM ||
       !(den(d)%2) || ((num(d)%2!=0)!=(k==ADD))) return;
    QFrac q;
    if(qf_read(add(left(a),left(b)),x,&q) && qp_zero(&q.p)) fail("Divide by zero");
}
/* Write an additive expression as U+B sqrt(P), peeling one
   principal square root. Remaining factors are tested only if
   rational. Reassociation is needed for x+sqrt(x^2+1)-1. */
static E peel(E f,E *b,E *p) {
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,d=view_f.y;
    if(k==SQRT || (k==POW && op(d)==NUM && num(d)==1 && den(d)==2)) {
        *b=integer(1); *p=a;
        return integer(0);
    }
    if(k<ADD || k>NEG || k==POW) return 0;
    tick();
    E u=peel(a,b,p);
    if(u) {
        if(k==NEG) *b=node(NEG,*b,0);
        if(k==MUL || k==DIV) *b=node(k,*b,d);
        return node(k,u,d);
    }
    if(k==NEG || k==DIV) return 0;
    u=peel(d,b,p);
    if(!u) return 0;
    if(k==SUB) *b=node(NEG,*b,0);
    if(k==MUL) *b=node(MUL,a,*b);
    return node(k,a,u);
}
static bool sign_polynomial(QPoly *p,E f,E x,bool strict) {
    QFrac q;
    if(!qf_read(f,x,&q) || !qp_mul(p,&q.p,&q.q)) return false;
    if(qp_zero(p)) qp_set(p,integer(strict?-1:1));
    return true;
}
static void either(Signs *s,const QPoly *a,const QPoly *b) {
    if((!a->d && num(a->c[0])>0) || (!b->d && num(b->c[0])>0)) return;
    if(!a->d && !b->d) { s->empty=true; return; }
    if(s->n>=MAX_SIGNS) return;
    if(!a->d || !b->d) {
        s->p[s->n++]=a->d?a:b;
    } else if(s->pairs<MAX_SIGNS) {
        s->either[2*s->pairs]=a;
        s->either[2*s->pairs+1]=b;
        s->pairs++;
    }
}
/* For B>=0 we need U>=0 OR D=B^2 P-U^2>=0. For B<0
   we need U>=0 AND -D>=0. For logs make U,D,-D strict,
   leaving B weak. Only a polynomial identically zero can vanish
   on an open cell. Keep both alternatives until all the other
   factors have supplied their interval constraints. */
static void radical_sign(Signs *s,E arg,bool log) {
    int kind=op(arg);
    if(s->n==MAX_SIGNS || kind<ADD || kind>NEG || kind==POW) return;
    /* On every regular interval A/B and A*B have identical signs.
       Keep the original denominator for the recursive domain checks.
       peel also distributes a rational factor over a radical sum. */
    if(kind==DIV) arg=node(MUL,left(arg),right(arg));
    QPoly *r=NULL;
    E two=integer(2);
    for(int j=0;j<7;j++) {
        E b,p,u=peel(arg,&b,&p);
        if(!u) return;
        if(!r) r=scratch_try(4*sizeof *r);
        if(!r || !sign_polynomial(r,b,s->x,false) ||
           !sign_polynomial(r+1,u,s->x,log)) return;
        E d=node(SUB,node(MUL,node(POW,b,two),p),node(POW,u,two));
        if(sign_polynomial(r+2,d,s->x,log) &&
           sign_polynomial(r+3,node(NEG,d,0),s->x,log)) {
            either(s,r,r+1);
            either(s,r,r+3);
            if(r->d || num(r->c[0])>0) either(s,r+1,r+2);
            return;
        }
        /* D may contain another radical. For fixed negative B,
           U+B sqrt(P) >= 0 requires U>=0 AND -D>=0. For fixed
           positive B and a known negative U we need D>=0. A
           vanishing U is a negative sign only for strict tests.
           Keep only necessary conditions and never square a
           comparison of unknown orientation. */
        if(r->d) return;
        if(num(r->c[0])<0) {
            require_positive(s,u,log);
            arg=node(NEG,d,0);
        } else if(!r[1].d && num(r[1].c[0])<0) arg=d;
        else return;
        if(s->empty || s->n>=MAX_SIGNS) return;
    }
}
/* Eager real operands only. A conditional arm may be inactive,
   and a sum index can take discrete values even on an open branch. */
static __attribute__((noinline)) bool varying_polynomial623(E b,E x) {
    CasCheckpoint saved=cas_checkpoint();
    QFrac q;
    bool varies=qf_read(b,x,&q) && !q.q.d && q.p.d>0;
    cas_rewind(saved.mem,saved.pool);
    return varies;
}
bool cas_empty_constant623(E f,E x) {
    int k=op(f);
    if(k<ADD || k>ABS) return false;
    tick();
    E a=left(f),b=right(f);
    if((k==ASIN || k==ACOS) && op(a)==NUM &&
       (num(a)>den(a) || num(a)<-den(a))) return true;
    if(k==POW && op(b)!=NUM && cas_exact_num(a)<0) {
        extern bool risch_irrational69(E);
        if(risch_irrational69(b) || b==x) return true;
        if(depends(b,x) && polynomial_order(b,x)>0 && !cas_sum_parameters(b,x)) {
            if(varying_polynomial623(b,x)) return true;
        }
    }
    return cas_empty_constant623(a,x) || (b && cas_empty_constant623(b,x));
}
static void collect(E f,Signs *s) {
    int k=op(f);
    if(s->empty || k<ADD || k>ABS) return;
    tick();
    E a=left(f),b=right(f);
    if(k==SQRT || k==LOG || (k==POW && op(b)==NUM && !(den(b)%2))) {
        /* Normalize only the sign condition. Visit the original
           children below to retain every nested domain restriction. */
        E a=sign_core(left(f),s,k==LOG);
        require_positive(s,a,k==LOG);
        /* A - sqrt(P) >= 0 requires A >= 0 and A^2 >= P. On a
           strict branch both inequalities are strict. Conversely,
           sqrt(P) - A can be squared when A is known nonnegative. */
        if(op(a)==SUB && (op(right(a))==SQRT ||
           (op(left(a))==SQRT && op(right(a))==NUM && num(right(a))>=0))) {
            E u=left(a),v=right(a);
            if(op(v)==SQRT) {
                require_positive(s,u,k==LOG);
                E t=node(SUB,node(POW,u,integer(2)),left(v));
                require_positive(s,t,k==LOG);
                if(op(left(v))>=ADD) radical_sign(s,t,k==LOG);
            } else if(op(u)==SQRT && op(v)==NUM && num(v)>=0) {
                require_positive(s,node(SUB,left(u),node(POW,v,integer(2))),k==LOG);
            }
        } else {
            int mem=scratch_mark(),saved=mark(),count=s->n+s->pairs;
            radical_sign(s,a,k==LOG);
            if(s->n+s->pairs==count) {
                cas_rewind(mem,saved);
            }
        }
    }
    extern bool risch_irrational69(E);
    if(k==POW && depends(a,s->x) &&
       (risch_irrational69(b) || (depends(b,s->x) && varying_power(b,s->x))))
        require_positive(s,a,false);
    if(k==ASIN || k==ACOS)
        require_positive(s,node(SUB,integer(1),node(POW,a,integer(2))),false);
    if(k==DIV) {
        if(isint(b,0)) s->empty=true;
        check_denominator(b,s->x);
    }
    if(k==POW && isint(a,0) && cas_exact_num(b)<0) s->empty=true;
    collect(a,s);
    if(b) collect(b,s);
}
/* Strict inequalities only need the open cells. If a quadratic splits
   over Q, its two simple roots reverse the sign. A repeated root or a
   pair of complex roots leaves the leading sign unchanged on every
   open cell. Verify integer square roots exactly before using them. */
static int simple_roots(const QPoly *p,E *roots) {
    if(!p->d) return num(p->c[0])?0:-1;
    E a=p->c[p->d];
    if(p->d==1) {
        roots[0]=divide(neg(p->c[0]),a);
        return op(roots[0])==NUM?1:-1;
    }
    if(p->d!=2) return -1;
    E h=divide(neg(p->c[1]),mul(integer(2),a));
    if(op(h)!=NUM) return -1;
    E d=sub(mul(h,h),divide(p->c[0],a));
    if(op(d)!=NUM) return -1;
    if(num(d)<=0) return 0;
    int u=(int)sqrt(num(d)),v=(int)sqrt(den(d));
    if(u*u!=num(d) || v*v!=den(d)) return -1;
    E radius=rat(u,v);
    roots[0]=sub(h,radius);
    roots[1]=add(h,radius);
    return op(roots[0])==NUM && op(roots[1])==NUM?2:-1;
}
typedef struct { E value; unsigned char flip; } Boundary;
/* Scan from right to left, crossing tied boundaries simultaneously.
   If some factors were skipped, only an empty intersection of the
   remaining conditions is conclusive. */
static int rational_cells(const Signs *s) {
    Boundary sorted[2*MAX_SIGNS];
    int count=0,negative=0,open=0;
    for(int j=0;j<s->n;j++) {
        E roots[2];
        const QPoly *p=s->p[j];
        int n=simple_roots(p,roots);
        if(n<0) { open=-1; continue; }
        if(num(p->c[p->d])<0) negative|=1<<j;
        for(int k=0;k<n;k++) {
            int i=count++;
            while(i && before(roots[k],sorted[i-1].value)) {
                sorted[i]=sorted[i-1];
                i--;
            }
            sorted[i]=(Boundary){roots[k],1<<j};
        }
    }
    while(negative && count) {
        E x=sorted[count-1].value;
        do { negative^=sorted[--count].flip; }
        while(count && sorted[count-1].value==x);
    }
    return negative?1:open;
}
/* On either unbounded component, leading coefficients suffice. Each
   bounded component of R minus the zeros of S=product p_i contains
   a zero of S' (Rolle). Remove roots shared with S. At the remaining
   roots of T the product of (1+sign(p_i)) is positive exactly on the
   required cells. Expand it into Sturm-Tarski sign queries:
       sum_{T(t)=0} sign(g(t)) = Var(T, (T' g) mod T).
   Everything is in Q[x]. A failed operation is inconclusive. */
static int empty_domain(const Signs *s) {
    unsigned both=3;
    QPoly all,t,g,u,v,dt;
    qp_set(&all,integer(1));
    for(int j=0;j<s->n;j++) {
        const QPoly *p=s->p[j];
        bool positive=num(p->c[p->d])>0;
        if(!positive) both&=~1u;
        if(positive==(p->d%2!=0)) both&=~2u;
        if(!qp_mul(&all,&all,p)) return -1;
    }
    if(both) return 0;
    if(!qp_deriv(&t,&all) || !qp_gcd(&g,&all,&t) ||
       !qp_div(&t,&t,&g) || !qp_deriv(&dt,&t)) return -1;
    if(!t.d) return true;
    int sum=0;
    for(int mask=0;mask<(1<<s->n);mask++) {
        int saved=mark(),variation;
        u=dt;
        for(int j=0;j<s->n;j++) if(mask&(1<<j)) {
            if(!qp_mul(&v,&u,s->p[j]) || !qp_divrem(&v,&t,NULL)) return -1;
            u=v;
        }
        if(!qp_variation(&t,&u,&variation)) return -1;
        sum+=variation;
        rewind_pool(saved);
    }
    return sum==0;
}
static int empty_cell(const Signs *s) {
    int base=mark();
    int empty=rational_cells(s);
    rewind_pool(base);
    if(empty<0) empty=empty_domain(s);
    rewind_pool(base);
    return empty;
}
int qp_common_interval(const QPoly *const *polys,int n) {
    if(n<0 || n>MAX_SIGNS) return -1;
    Signs s={.n=n};
    for(int i=0;i<n;i++) {
        if(qp_zero(polys[i])) return 0;
        s.p[i]=polys[i];
    }
    int empty=empty_cell(&s);
    return empty<0?-1:!empty;
}
/* On an interval (a,b) substitute x=(a+b*t)/(1+t), t>0.
   For a ray use a+t or b-t. Clear the positive denominator.
   A nonpositive coefficient vector proves the claim. Where signs
   mix, split at t=1 using 1+t and 1/(1+t). The recursion is bounded
   and works at multiple roots; overflow is inconclusive. */
static bool nonpos_tail(const QPoly *p,int depth) {
    tick();
    if(num(p->c[0])>0 || num(p->c[p->d])>0) return false;
    bool positive=false;
    for(int i=1;i<p->d;i++) if(num(p->c[i])>0) positive=true;
    if(!positive) return true;
    if(!depth) return false;
    int mark0=mark();
    QPoly q;
    for(int k=0;k<2;k++) {
        for(int i=0;i<=p->d;i++) q.c[i]=p->c[k?p->d-i:i];
        q.d=p->d;
        for(int j=q.d;j>0;j--)
            for(int i=j-1;i<q.d;i++)
                if(op(q.c[i]=add(q.c[i],q.c[i+1]))!=NUM) return false;
        while(q.d && isint(q.c[q.d],0)) q.d--;
        if(!nonpos_tail(&q,depth-1)) return false;
        rewind_pool(mark0);
    }
    return true;
}
static bool nonpos_on(const QPoly *p,E lo,E hi) {
    QPoly h,q,r,x;
    qp_set(&x,lo?lo:hi);
    x.c[1]=lo?(hi?hi:integer(1)):integer(-1);
    x.d=!isint(x.c[1],0);
    qp_set(&h,integer(1));
    qp_set(&q,p->c[p->d]);
    for(int j=p->d;j>0;j--) {
        if(lo && hi) {
            r=h;
            if(!qp_addmul(&h,&r,1,integer(1))) return false;
        }
        if(!qp_mul(&q,&q,&x) || !qp_addmul(&q,&h,0,p->c[j-1])) return false;
    }
    return nonpos_tail(&q,6);
}
static bool excluded(const Signs *s) {
    E lo=0,hi=0;
    for(int i=0;i<s->n;i++) {
        const QPoly *p=s->p[i];
        if(p->d!=1) continue;
        E x=divide(neg(p->c[0]),p->c[1]);
        if(op(x)!=NUM) continue;
        if(num(p->c[1])>0) {
            if(!lo || before(lo,x)) lo=x;
        } else if(!hi || before(x,hi)) hi=x;
    }
    if(lo && hi && !before(lo,hi)) return true;
    for(int i=0;i<s->n;i++) {
        const QPoly *p=s->p[i];
        if(p->d<2 || p->d>8) continue;
        int saved=mark();
        bool no=lo || hi?nonpos_on(p,lo,hi):
            nonpos_on(p,integer(0),0) && nonpos_on(p,0,integer(0));
        rewind_pool(saved);
        if(no) return true;
    }
    return false;
}
/* A failed branch test is inconclusive. A disjunction excludes a
   real interval only if both alternatives have empty open cells. */
static int alternatives(Signs *s,int i) {
    if(i>=s->pairs || s->n==MAX_SIGNS) {
        int saved=mark();
        bool no=excluded(s);
        rewind_pool(saved);
        return no?1:empty_cell(s);
    }
    int j=s->n++;
    s->p[j]=s->either[2*i];
    int a=alternatives(s,i+1);
    s->p[j]=s->either[2*i+1];
    int b=a>0?alternatives(s,i+1):a;
    s->n--;
    return b;
}
static bool domain(E f,E x,E low,E high,E side) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    Signs s={.x=x};
    if(side) require_positive(&s,side,true);
    if(low) require_positive(&s,low,true);
    if(high) require_positive(&s,high,true);
    collect(f,&s);
    int base=mark();
    int empty=s.empty?1:empty_cell(&s);
    if(empty<0 && s.n>1 && excluded(&s)) empty=1;
    if(empty<=0 && s.pairs && alternatives(&s,0)>0) empty=1;
    /* Large intermediate coefficients may exceed the budget. A contradiction
       already present in a pair is sufficient, even when the full product
       was inconclusive. Reuse the temporary pool between attempts. */
    if(empty<0 && s.n>2) for(int i=1;i<s.n && empty<0;i++) {
        for(int j=0;j<i;j++) {
            rewind_pool(base);
            Signs pair={.n=2,.p={s.p[i],s.p[j]}};
            if(empty_domain(&pair)>0) { empty=1; break; }
        }
    }
    cas_rewind(mem,saved);
    return empty<=0;
}
void cas_real_domain(E f,E x) {
    if(!domain(f,x,0,0,0)) fail("No real interval");
}

/* On each sign of x, comparison with a radical reduces to one
   rational polynomial inequality. Retain a branch if either survives. */
static bool open_branch(E f,E x,E lo,E hi) {
    E a=lo?sub(x,lo):0,b=hi?sub(hi,x):0;
    bool l=lo && op(lo)!=NUM,r=hi && op(hi)!=NUM;
    if(!l && !r) return domain(f,x,a,b,0);
    E z=power(x,integer(2));
    int s=0,t=0;
    E u=l?cas_cut_square(lo,&s):0,v=r?cas_cut_square(hi,&t):0;
    if((l && !u) || (r && !v)) return true;
    if(s<=0 && domain(f,x,l?sub(u,z):a,r?(t<0?sub(z,v):0):b,neg(x))) return true;
    return t>=0 && domain(f,x,l?(s>0?sub(z,u):0):a,r?sub(v,z):b,x);
}

/* On an explicitly requested open half-line, take out the absolute
   value only after an exact sign check. For a rational radicand U/V
   write U*V=H^2*D, so sqrt(U/V)=|H/V| sqrt(D). */
typedef struct { QPoly line[2]; int count; } Interval;
static E on_side(E f,E a,E x,const Interval *interval) {
    int k=op(f);
    QFrac z;
    if(!qf_read(a,x,&z) || qp_zero(&z.p)) return 0;
    QPoly d,h,sign;
    if(k==ABS) h=z.p;
    else if(!qp_mul(&d,&z.p,&z.q) || !qp_desquare(&d,&h) ||
            (!h.d && !z.q.d)) return 0;
    if(!qp_mul(&sign,&h,&z.q)) return 0;
    const QPoly *p[]={&sign,&d,NULL,NULL};
    int n=k==ABS?1:2;
    for(int i=0;i<interval->count;i++) p[n++]=&interval->line[i];
    bool negative=qp_common_interval(p,n)==0;
    if(!negative && (!qp_scale(&sign,integer(-1)) || qp_common_interval(p,n)!=0))
        return 0;
    E v=divide(qp_expr(&h,x),qp_expr(&z.q,x));
    if(negative) v=neg(v);
    if(k==ABS) return v;
    E value=mul(v,unary(SQRT,qp_expr(&d,x)));
    return k==SQRT?value:power(value,integer(num(right(f))));
}
static E rewrite(E f,E x,const Interval *line) {
    int k=op(f);
    if(k<ADD || k>ABS) return f;
    tick();
    int saved=mark();
    E a=left(f),b=right(f);
    if(k==ABS || k==SQRT || (k==POW && cas_exact_den(b)==2)) {
        E changed=on_side(f,a,x,line);
        if(changed) return retain_expr(saved,changed);
        rewind_pool(saved);
    }
    E u=rewrite(a,x,line),v=b?rewrite(b,x,line):0;
    if(u==a && v==b) return f;
    /* Let the enclosing division guard see the zero before divide()
       rationalizes 1/sqrt(0). Only the current branch is empty. */
    if(k==SQRT && isint(u,0)) return u;
    if((k==SQRT || k==LOG || (k==POW && op(v)==NUM && !(den(v)%2))) &&
       op(u)==NUM && num(u)<=0) return node(k,u,v);
    if(k==DIV && isint(v,0)) return node(k,u,v);
    return b?binary(k,u,v):unary(k,u);
}
E cas_branch_input(E f,E x,E lo,E hi) {
    int saved=mark();
    if(!open_branch(f,x,lo,hi)) { rewind_pool(saved); return 0; }
    if(!lo && !hi) return f;
    Interval region={0};
    int sign;
    if(lo && op(lo)!=NUM && cas_cut_square(lo,&sign) && sign>0)
        region.line[region.count++]=(QPoly){1,{integer(0),integer(1)}};
    if(hi && op(hi)!=NUM && cas_cut_square(hi,&sign) && sign<0)
        region.line[region.count++]=(QPoly){1,{integer(0),integer(-1)}};
    if(op(lo)==NUM) region.line[region.count++]=(QPoly){1,{neg(lo),integer(1)}};
    if(op(hi)==NUM) region.line[region.count++]=(QPoly){1,{hi,integer(-1)}};
    E g=region.count?rewrite(f,x,&region):f;
    if(g!=f && !open_branch(g,x,lo,hi)) g=0;
    return retain_expr(saved,g);
}
