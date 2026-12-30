/* A proper even rational logarithmic sum tends to zero at +infinity.
   Thus F(t) is minus the integral from t to infinity, taken in the
   principal value sense at simple real poles. Split at t=1 and replace
   t by 1/u on the outer ray. In both parts v=u^2, W=1-v^2,
   X=b+h*v/W, |h|=|a|. No expanded high-degree arrays or complex zeros. */
#include "integrate.h"

typedef struct {
    double u;      /* chart coordinate */
    double root;   /* signed, nonzero value X at a pole */
} Cut;
typedef struct {
    int64_t n,e;
    int m,l;
    double c,d,h,b,coef[ROOT_DEG+1];
    bool outer;
    int panels;
    double total,norm;
} Chart;

static double ipow(double y,int64_t k) {
    double r=pow(fabs(y),(double)k);
    return y<0 && (k&1)?-r:r;
}
/* Only the sign is needed during isolation. Keep the leading power
   scaled out at large arguments, including when its exponent is odd. */
static double reciprocal(const Chart *g,double x) {
    return 1+(g->c?g->c*ipow(1/x,g->n-g->e):0)+g->d*ipow(1/x,g->n);
}
static double poly(const Chart *g,double x) {
    if(fabs(x)>2) return (x<0 && (g->n&1)?-1:1)*reciprocal(g,x);
    return ipow(x,g->n)+(g->c?g->c*ipow(x,g->e):0)+g->d;
}

/* On each signed half-axis the trinomial has at most one critical
   point away from zero. Bisect in X rather than in the chart so
   exact unit roots stay exact even at high orders. */
static int cuts(const Chart *g,Cut *list) {
    int count=0;
    for(int sign=-1;sign<=1;sign+=2) {
        double c=ipow(sign,g->n-g->e)*g->c;
        double crit=c<0?pow(-c*g->e/g->n,1./(g->n-g->e)):0;
        double max=2+fabs(g->c)+fabs(g->d);
        double edge[]={0,crit,max};
        double y[]={0,1,crit,0,0};
        for(int i=0;i<2;i++) {
            double lo=edge[i],hi=edge[i+1];
            if(lo>=hi) continue;
            double val=poly(g,sign*lo),other=poly(g,sign*hi);
            if(crit && !i && fabs(other)<1e-8*fabs(g->d)) return -1;
            if(isnan(val) || isnan(other)) return -1;
            if((val<0)==(other<0)) continue;
            for(int j=0;j<100;j++) {
                double mid=(lo+hi)*.5;
                if(mid==lo || mid==hi) break;
                double p=poly(g,sign*mid);
                if(!p) { lo=hi=mid; break; }
                if((val<0)==(p<0)) lo=mid; else hi=mid;
            }
            double r=(lo+hi)*.5;
            if(lo<=1 && hi>=1 && !poly(g,sign)) r=1;
            /* A non-unit root closer than one ulp to the transition
               cannot be certified by a binary64 bisection. */
            if(g->n>1000000000000LL && (r!=1 || poly(g,sign))) return -1;
            y[3+i]=r;
        }
        for(int i=0;i<5;i++) {
            if(i && !y[i]) continue;
            double x=sign*y[i],z=(x-g->b)/g->h;
            if(z<0) continue;
            double u=sqrt(2*z/(1+hypot(1,2*z)));
            if(u>=1) return -1;
            int j=0;
            while(j<count && list[j].u<u) j++;
            if(j<count && list[j].u==u) {
                if(i>=3) list[j].root=x;
                continue;
            }
            memmove(list+j+1,list+j,(count-j)*sizeof *list);
            list[j]=(Cut){u,i>=3?x:0};
            count++;
        }
    }
    return count;
}

/* Do not form W^m and X^n individually when they approach
   0 and infinity at the same time at the end of a chart. */
static double denominator(const Chart *g,double x,double w) {
    if(fabs(x)>2)
        return ipow(w*x,g->m)*reciprocal(g,x)/ipow(1/x,g->n-g->m);
    return poly(g,x)*pow(w,g->m);
}

/* When H(X0)=0 use X-X0 directly. Multiplying out H before
   subtracting the pole would lose all digits near the origin. */
static double sample(const Chart *g,Cut cut,double du) {
    double u=cut.u+du,v=u*u,w=(1-u)*(1+u)*(1+v);
    if(w<=0) return 0;
    double x=g->b+g->h*v/w;
    double base=cut.root,d;
    if(base) {
        double z=cut.u*cut.u;
        double rel=g->h*du*(u+cut.u)*(1+v*z)/(w*(1-z*z)*base);
        if(fabs(rel)<.1 && fabs(g->n*rel)<80) {
            double h=log1p(rel);
            d=ipow(base,g->n)*expm1(g->n*h);
            if(g->c) d+=g->c*ipow(base,g->e)*expm1(g->e*h);
            d*=pow(w,g->m);
        } else d=denominator(g,x,w);
    } else d=denominator(g,x,w);
    if(isinf(d)) return 0;
    double c=0,norm=0;
    for(int i=g->l;i>=0;i--) {
        double k=g->coef[g->outer?g->l-i:i];
        c=c*v+k;
        norm=norm*v+fabs(k);
    }
    if(norm>1e8*fabs(c)) return NAN;
    if(g->outer) c*=pow(v,2*g->m-3-g->l);
    else if(g->m&1) c=-c;
    return c*(1+v*v)/d;
}

/* Cluster nodes at each transition. For a pole integrate symmetric
   pairs together so the omitted singular logs cancel exactly. */
static double rule(Chart *g,Cut at,double span,bool pair,double a,double b) {
    static const double x[]={.1834346424956498,.525532409916329,
                             .7966664774136267,.9602898564975363};
    static const double w[]={.362683783378362,.3137066458778873,
                             .2223810344533745,.1012285362903763};
    double sum=0;
    for(int i=0;i<8;i++) {
        tick();
        double v=.5*((a+b)+(b-a)*(i&1?x[i/2]:-x[i/2]));
        double h=span*v*v*v*v;
        double y=sample(g,at,h);
        if(pair) y+=sample(g,at,-h);
        sum+=w[i/2]*y*fabs(h)/v;
    }
    return 2*(b-a)*sum;
}
static bool part(Chart *g,Cut at,double span,bool pair) {
    if(!span) return true;
    int path=1;
    double a=0,b=1;
    for(;;) {
        if(++g->panels>1200) return false;
        double m=(a+b)*.5;
        double whole=rule(g,at,span,pair,a,b);
        double two=rule(g,at,span,pair,a,m)+rule(g,at,span,pair,m,b);
        if(!isfinite(two) || !isfinite(whole)) return false;
        if(fabs(whole-two)>1e-12+2e-11*fabs(two)) {
            if(path>>26) return false;
            path*=2; b=m; continue;
        }
        g->total+=two; g->norm+=fabs(two);
        while(path&1) {
            if(path==1) return true;
            path>>=1;
            a-=b-a;
        }
        path++;
        double d=b-a;
        a=b; b+=d;
    }
}
static bool arc(Chart *g,double low,double high) {
    if(low==high) return true;
    Cut c[12];
    int n=cuts(g,c+1);
    if(n<0) return false;
    int j=0;
    Cut start={low,0};
    for(int i=0;i<n;i++) {
        Cut r=c[i+1];
        if(r.root && !r.u && !low) start=r;
        if(r.root && r.u && (fabs(r.u-low)<1e-9 || fabs(r.u-high)<1e-9)) return false;
        if(r.u>low && r.u<high) c[++j]=r;
    }
    c[0]=start; c[++j]=(Cut){high,0};
    double a=low;
    for(int i=1;i<=j;i++) {
        double h=0;
        if(c[i].root) {
            double l=c[i].u-c[i-1].u,r=c[i+1].u-c[i].u;
            h=.375*(l<r?l:r);
        }
        double b=c[i].u-h;
        Cut first={a,!a?start.root:0},last={b,0};
        if(!part(g,first,(b-a)*.5,false) || !part(g,last,(a-b)*.5,false) ||
           !part(g,c[i],h,true)) return false;
        a=c[i].u+h;
    }
    return true;
}

double cas_sparse_chart_value(E p,E q,double t) {
    E h=left(q),r=nth(q,1);
    int64_t n=num64(left(h)),e=num64(nth(h,1)),m=n-num64(left(r));
    if(m>64 || !isfinite(t)) return NAN;
    Chart g={.n=n,.e=e,.m=(int)m,.c=scalar(nth(h,2)),.d=scalar(nth(h,3)),
        .h=scalar(nth(r,1)),.b=scalar(nth(r,2)),.l=length(p)-1};
    if(!g.d || (g.c && e>64) || fabs(g.h)<1e-5 || fabs(g.b)>1e4) return NAN;
    for(int i=0;p;p=right(p)) g.coef[i++]=scalar(left(p));
    g.outer=true;
    if(!arc(&g,0,t>1?1/t:1) || (t< -1 && !arc(&g,-1/t,1))) return NAN;
    g.outer=false;
    g.h=-g.h;
    if(t<1 && !arc(&g,t>0?t:0,1)) return NAN;
    if(t<0 && !arc(&g,0,t< -1?1:-t)) return NAN;
    return isfinite(g.total) && g.norm<200*(1+fabs(g.total))?-g.total:NAN;
}
