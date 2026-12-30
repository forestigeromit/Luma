/* Answer projection only. An ALG_ROOT carries the square-free defining
   polynomial and an open isolating arc. Select a formula by its proved
   position among the distinct real roots, never by closest double.
   Do not invoke the general root solver's numerical fallback here. */
#include "qfield.h"

extern E cas_root_radical(E);
extern int rational_factor(const E *,int,E *);
extern bool cas_primary_split(QPoly *,QPoly *);
#define O integer(1)
#define Z integer(0)
#define T integer(2)

/* Retain an operation if folding it would round an exact coefficient. */
static E exact(int k,E a,E b)
{
    E u=binary(k,a,b);
    return contains_kind(u,REAL)?node(k,a,b):u;
}
static E plus(E a,E b) { return exact(ADD,a,b); }
static E minus(E a,E b) { return exact(SUB,a,b); }
static E times(E a,E b) { return exact(MUL,a,b); }
static E over(E a,E b) { return exact(DIV,a,b); }
static E twice(E a) { return times(T,a); }
static E sq(E a) { return times(a,a); }
static E root(E a) { return unary(SQRT,a); }

/* y=x+h satisfies y^3+3 p y-2 q=0. For three real roots the angle
   is strictly between 0 and pi/3. The increasing order is therefore
   cos(t+2pi/3), cos(t-2pi/3), cos(t). With one real root use the
   better conditioned cube root and the product identity uv=-p. */
static E cubic(E *a,int count,int i)
{
    E h=over(a[2],times(integer(3),a[3]));
    E c=over(a[1],a[3]),d=over(a[0],a[3]),hh=sq(h);
    E p=minus(over(c,integer(3)),hh);
    E q=minus(over(minus(times(h,c),d),T),times(hh,h));
    if(count==3) {
        E s=root(neg(p));
        if(isint(s,0)) return 0;
        E r=over(q,times(neg(p),s)),angle;
        /* Pasting a long formula may round an argument near either
           endpoint out of the real domain, also in a quartic resolvent. */
        if(!(fabs(numeric(r,0,0)) < 1.-1e-12)) return 0;
        if(r==rat(1,2) || r==rat(-1,2)) {
            int j=r==rat(1,2)?1:2;
            angle=times(rat(i==0?6+j:i==1?6-j:j,9),cas_pi());
        } else {
            E t=unary(ACOS,r);
            if(i<2) t=exact(i?SUB:ADD,t,twice(cas_pi()));
            angle=over(t,integer(3));
        }
        return minus(times(twice(s),unary(COS,angle)),h);
    }
    if(count!=1) return 0;
    if(q==Z) return neg(h);
    E disc=plus(sq(q),times(p,sq(p)));
    bool negative=numeric(q,0,0)<0;
    E t=plus(negative?neg(q):q,root(disc));
    if(!(numeric(t,0,0)>0)) return 0;
    E u=exact(POW,t,rat(1,3));
    if(isint(u,0)) return 0;
    E y=cas_exact_num(p)<0?plus(u,over(neg(p),u)):minus(u,over(p,u));
    return minus(negative?neg(y):y,h);
}

/* The quartic logarithm projection also needs the largest real
   root of this resolvent. The root count comes from a Sturm chain. */
E cas_cubic_last621(E *a,int count) { return cubic(a,count,count-1); }

/* y=x+h satisfies y^4+p y^2+q y+r=0. For q!=0, the resolvent roots
   are squared sums of the three pairings of the four distinct roots.
   If all four are real, the largest pairs the two smallest roots.
   Otherwise one pairing gives a positive real m and the other two
   are nonreal. The sign of q identifies the real quadratic factor. */
static E quartic(E *a,int count,int i)
{
    if(count!=2 && count!=4) return 0;
    E h=over(a[3],times(integer(4),a[4])),hh=sq(h);
    E b=over(a[2],a[4]),c=over(a[1],a[4]),d=over(a[0],a[4]);
    E p=minus(b,times(integer(6),hh));
    E q=minus(c,times(twice(h),minus(b,twice(twice(hh)))));
    E r=plus(minus(d,times(h,c)),times(hh,minus(b,times(integer(3),hh))));
    if(q==Z) {
        E mid=over(neg(p),T),s=root(minus(sq(mid),r));
        E u=root(exact(!i || i==count-1?ADD:SUB,mid,s));
        return minus(i<count/2?neg(u):u,h);
    }
    int sign=cas_strict_sign(q);
    if(!sign) return 0;
    E g[]={neg(sq(q)),minus(sq(p),twice(twice(r))),twice(p),O};
    E m=0,w[3];
    /* A positive rational resolvent root may be used directly in
       the two-real-root case. For four roots prove it is maximal. */
    if(op(g[0])==NUM && op(g[1])==NUM && op(g[2])==NUM && rational_factor(g,3,w)==1) {
        E t=divide(neg(w[0]),w[1]);
        if(cas_exact_num(t)>0 && (count==2 ||
           (cas_strict_sign(plus(times(integer(3),t),g[2]))>0 &&
            cas_strict_sign(plus(times(t,plus(times(integer(3),t),twice(g[2]))),g[1]))>0)))
            m=t;
    }
    if(!m) m=cubic(g,count-1,count-2);
    if(!m || !(numeric(m,0,0)>0)) return 0;
    bool right_pair=count==4?i>=2:sign<0;
    E s=root(m),v=over(twice(sign<0?neg(q):q),s),u=neg(plus(m,twice(p)));
    E center=right_pair?s:neg(s),offset=root(exact(right_pair==(sign>0)?SUB:ADD,u,v));
    return minus(over(exact(i%2?ADD:SUB,center,offset),T),h);
}

static E choose(QPoly *,E,int,int,int);

static int compare(E u,E b)
{
    if(op(b)==INF) return -1;
    if(op(b)==NEG && op(left(b))==INF) return 1;
    if(op(b)!=NUM) return 2;
    if(op(u)==ALG_ROOT) return cas_root_order(u,b);
    if(op(u)!=NUM) return 2;
    int64_t t=(int64_t)num(u)*den(b)-(int64_t)den(u)*num(b);
    return (t>0)-(t<0);
}

/* Each root of a verified rational divisor is a root of the input.
   The one strictly inside the original arc is necessarily the target.
   Do not accept a rational root lying on a subdivision boundary. */
static E match(QPoly *p,E target,int fuel)
{
    E roots[ROOT_DEG];
    int n=cas_isolate_simple(p,roots);
    for(int i=0;i<n;i++) {
        E u=roots[i];
        if(compare(u,cas_root_edge(target,false))==1 &&
           compare(u,cas_root_edge(target,true))==-1)
            return choose(p,u,n,i,fuel);
    }
    return 0;
}

/* Odd powers preserve order on R. Even powers duplicate exactly
   the positive roots, in reverse order on the negative half-line. */
static E composition(QPoly *p,int count,int i,int fuel)
{
    int d=p->d;
    for(int k=d;k>1;k--) if(!(d%k)) {
        int j=1;
        while(j<d && (j%k==0 || p->c[j]==Z)) j++;
        if(j<d) continue;
        QPoly q;
        q.d=d/k;
        for(j=0;j<=q.d;j++) q.c[j]=p->c[j*k];
        E v[ROOT_DEG];
        int n=cas_isolate_simple(&q,v);
        if(n<=0) return 0;
        int index=i;
        bool minus=false;
        if(k%2) {
            if(n!=count) return 0;
        } else {
            int m=n;
            while(m>0 && compare(v[m-1],Z)==1) m--;
            if(count!=2*(n-m)) return 0;
            minus=i<count/2;
            index=m+(minus?count/2-i-1:i-count/2);
        }
        E w=choose(&q,v[index],n,index,fuel);
        if(!w) return 0;
        E u=exact(POW,w,rat(1,k));
        return minus?neg(u):u;
    }
    return 0;
}

/* Only roots outside the turning points lift to real conjugate
   pairs for b>0. The Sturm rank uses exact square-root comparisons
   and the square-free hypothesis excludes equality at a turn. */
static E reciprocal(QPoly *p,int count,int i,int fuel)
{
    extern E cas_reciprocal730(const E *,int,E *);
    extern int risch_cut_compare(E,E);
    if((p->d&1) || p->d<6 || p->d>ROOT_DEG) return 0;
    int m=p->d/2;
    QPoly q;
    q.d=m;
    E b=cas_reciprocal730(p->c,m,q.c);
    if(!b) return 0;
    for(int j=0;j<=m;j++) if(op(q.c[j])!=NUM) return 0;
    E v[ROOT_DEG];
    int n=cas_isolate_simple(&q,v);
    if(n<=0) return 0;
    int index;
    bool upper;
    if(cas_exact_num(b)<0) {
        /* t=x+b/x increases separately on both half-lines. */
        if(count!=2*n) return 0;
        upper=i>=n;
        index=i%n;
    } else {
        /* t=x+b/x increases outside [-sqrt(b),sqrt(b)] and
           decreases inside. Each eligible t gives two x values. */
        E edge=root(times(integer(4),b));
        int l=0,r=0;
        while(l<n && risch_cut_compare(v[l],neg(edge))==-1) l++;
        while(r<n-l && risch_cut_compare(v[n-1-r],edge)==1) r++;
        if(count!=2*(l+r)) return 0;
        if(i<2*l) {
            upper=i>=l;
            index=upper?2*l-1-i:i;
        } else {
            i-=2*l;
            upper=i>=r;
            index=upper?n-2*r+i:n-1-i;
        }
    }
    E w=choose(&q,v[index],n,index,fuel);
    if(!w) return 0;
    E h=over(w,T);
    return exact(upper?ADD:SUB,h,root(minus(sq(h),b)));
}

/* Translation preserves each real rank. Recover the power pattern
   before trying divisors. A square-free polynomial can acquire just
   one zero at the new origin. Remove it and adjust only the ranks on
   its right, using the original isolating interval for comparison. */
static E centered(QPoly *p,E u,int count,int i,int fuel)
{
    extern E cas_center71(const E *,int,E **);
    extern E cas_dickson_rank71(const E *,int,int,int);
    int d=p->d;
    if(p->c[d-1]==Z) return cas_dickson_rank71(p->c,d,count,i);
    E *v,h=cas_center71(p->c,d,&v);
    if(!h || op(h)!=NUM) return 0;
    for(int j=0;j<=d;j++) if(op(v[j])!=NUM) return 0;
    E y=cas_dickson_rank71(v,d,count,i);
    if(!y) {
        if(v[0]==Z) {
            int side=compare(u,h);
            if(side==2 || v[1]==Z) return 0;
            if(!side) return h;
            i-=side>0;
            count--;
            v++; d--;
            if(i<0 || i>=count) return 0;
        }
        QPoly q;
        q.d=d;
        memcpy(q.c,v,(d+1)*sizeof(E));
        y=composition(&q,count,i,fuel);
        if(!y) y=reciprocal(&q,count,i,fuel);
    }
    return y?plus(h,y):0;
}

static E choose(QPoly *p,E u,int count,int i,int fuel)
{
    if(op(u)==NUM) return u;
    if(!fuel || i<0 || i>=count || scratch_available()<4096) return 0;
    E y=cas_root_radical(u);
    if(y!=u) return y;
    int d=p->d;
    if(d<2) return 0;
    extern E cas_projective_rank732(const E *,int,int,int);
    if(d>4 && (y=cas_projective_rank732(p->c,d,count,i))) return y;
    if(d>4 && p->c[0]!=Z && (y=composition(p,count,i,fuel-1))) return y;
    if(d>4) {
        CasCheckpoint cp=cas_checkpoint();
        y=centered(p,u,count,i,fuel-1);
        scratch_release(cp.mem);
        if(y) return retain_expr(cp.pool,y);
        rewind_pool(cp.pool);
    }
    if(p->c[0]==Z) {
        p->d--;
        memmove(p->c,p->c+1,d*sizeof(E));
        return match(p,u,fuel-1);
    }
    if(d>2 && d<=12) {
        QPoly t,q=*p;
        t.d=rational_factor(p->c,d,t.c);
        bool split=t.d>0 && t.d<d && qp_div(&q,p,&t);
        if(!split && d>=6) {
            q=*p;
            split=cas_primary_split(&q,&t);
        }
        if(split) {
            y=match(&t,u,fuel-1);
            if(!y) y=match(&q,u,fuel-1);
            if(y) return y;
        }
    }
    if(d>4) return reciprocal(p,count,i,fuel-1);
    if(d==2 && count==2) {
        E h=over(neg(p->c[1]),twice(p->c[2]));
        E v=root(minus(sq(h),over(p->c[0],p->c[2])));
        return exact(i?ADD:SUB,h,v);
    }
    if(d==3) return cubic(p->c,count,i);
    if(d==4) return quartic(p->c,count,i);
    return 0;
}

E cas_root_explicit620(E a)
{
    if(op(a)!=ALG_ROOT || scratch_available()<6144) return 0;
    CasCheckpoint cp=cas_checkpoint();
    QPoly p;
    E c=left(a);
    p.d=length(c)-1;
    if(p.d<1 || p.d>ROOT_DEG) return 0;
    for(int j=0;j<=p.d;j++,c=right(c)) {
        p.c[j]=left(c);
        if(op(p.c[j])!=NUM) return 0;
    }
    int i=cas_exact_num(left(right(a)));
    if(i<0) i=-i;
    E roots[ROOT_DEG];
    int n=cas_isolate_simple(&p,roots);
    E result=0;
    if(i>0 && i<=n && roots[i-1]==a) result=choose(&p,a,n,i-1,5);
    if(result) {
        /* Reject badly conditioned numeric representations, even
           after the algebraic branch and its rank have been proved. */
        double v=numeric(result,0,0),x=numeric(a,0,0);
        if(!isfinite(v) || fabs(v-x)>2e-11*fmax(1.,fabs(x)) ||
           contains_kind(result,IMAG) || contains_kind(result,REAL)) result=0;
    }
    scratch_release(cp.mem);
    return retain_expr(cp.pool,result);
}
