/* Evaluate graph coordinates with complex intermediate values.
   A real coordinate is accepted only when its imaginary part is zero.
   In particular, tiny literal imaginary offsets are not a tolerance. */
#include "graph.h"
#include "integrate.h"
typedef CasRoot Z;
typedef struct Binding {
    const struct Binding *next;
    E key;
    double value;
} Binding;
static const double quarter=1.57079632679489661923;
extern bool cas_complex_unary629(int,Z,Z *);
extern bool cas_complex_special629(int,Z,Z *);
extern bool cas_cpow629(Z,Z,Z *);
extern double numeric_pair(E,E,double,E,double);

static bool valid(Z a) { return isfinite(a.x) && isfinite(a.y); }
static Z product(Z a,Z b) {
    return (Z){a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x};
}
static bool quotient(Z a,Z b,Z *out) {
    if(!b.x && !b.y) return false;
    double h=fmax(fabs(b.x),fabs(b.y));
    double u=b.x/h,v=b.y/h,d=u*u+v*v;
    double x=a.x/h,y=a.y/h;
    *out=(Z){(x*u+y*v)/d,(y*u-x*v)/d};
    return valid(*out);
}
static bool exponent(Z a,Z b,E power,Z *out) {
    if(!a.x && !a.y && (b.y || b.x<=0)) return false;
    if(!a.y && !b.y) {
        if(a.x>=0 || b.x==floor(b.x)) {
            *out=(Z){pow(a.x,b.x),0}; return valid(*out);
        }
        if(op(power)==NUM && (den(power)&1)) {
            double r=pow(-a.x,b.x);
            *out=(Z){num(power)%2?-r:r,0}; return valid(*out);
        }
        if(fabs(b.x)<1e7 && 2*b.x==floor(2*b.x)) {
            *out=(Z){0,cas_unit720(((int)(2*b.x))&3).y*pow(-a.x,b.x)};
            return valid(*out);
        }
    }
    if(!b.y && b.x==floor(b.x) && fabs(b.x)<2147483648.) {
        int n=(int)fabs(b.x);
        if(b.x<0 && !quotient((Z){1,0},a,&a)) return false;
        Z v={1,0};
        while(n) {
            if(n&1) v=product(v,a);
            if(n>>=1) a=product(a,a);
        }
        *out=v;return valid(v);
    }
    if(!a.y && a.x>0) return cas_wave720(EXP,product((Z){log(a.x),0},b),out);
    return cas_cpow629(a,b,out);
}

static bool eval(E f,const Binding *env,Z *out,int *quota);
/* Index the chosen cell before evaluating it. Nested matrices and lists
   may contain other cells which are undefined at the current point. */
static E selection(E f,const Binding *env,int *quota) {
    if(!f || op(f)!=SUBSCRIPT) return f;
    tick();
    Z z;
    if(!eval(right(f),env,&z,quota) || z.y || z.x<1 ||
       z.x>9007199254740991. || z.x!=floor(z.x)) return 0;
    E base=selection(left(f),env,quota);
    if(op(base)==SOLUTION_TABLE) return cas_solution_pick(base,(int64_t)z.x);
    if(op(base)!=LIST || z.x>UINT16_MAX) return 0;
    return selection(nth(base,(int)z.x-1),env,quota);
}
static bool fold(E f,const Binding *env,Z *out,int *quota) {
    E t=right(f),range=right(t);
    Binding j={env,left(t),0};
    Z lo,hi;
    if(!eval(left(range),env,&lo,quota) || !eval(right(range),env,&hi,quota) ||
       lo.y || hi.y || fabs(lo.x)>=0x1p53 || fabs(hi.x)>=0x1p53 ||
       lo.x!=floor(lo.x) || hi.x!=floor(hi.x) || hi.x-lo.x>=*quota) return false;
    bool add=op(f)==FINITE_SUM;
    Z z={add?0:1,0};
    for(j.value=lo.x;j.value<=hi.x;j.value++) {
        Z v;
        if(!eval(left(f),&j,&v,quota)) return false;
        z=add?(Z){z.x+v.x,z.y+v.y}:product(z,v);
        if(!valid(z)) return false;
    }
    *out=z;return true;
}

static bool eval(E f,const Binding *env,Z *out,int *quota) {
    if(!f || --*quota<0) return false;
    int k=op(f);
    if(k<ADD) {
        if(k==VAR) {
            while(env && env->key!=f) env=env->next;
            if(!env) return false;
            *out=(Z){env->value,0};
        } else if(k==IMAG) *out=(Z){0,1};
        else if(k==PI) *out=(Z){2*quarter,0};
        else if(k==EULER) *out=(Z){2.7182818284590452354,0};
        else if(k==NUM || k==WIDE || k==REAL || k==BIGLIT) *out=(Z){scalar(f),0};
        else return false;
        return valid(*out);
    }
    tick();
    if(k==FINITE_SUM || k==FINITE_PRODUCT) return fold(f,env,out,quota);
    if(k==SUBSCRIPT) {
        int saved=mark();
        bool ok=eval(selection(f,env,quota),env,out,quota);
        if(mark()!=saved) rewind_pool(saved);
        return ok;
    }
    if(k==ROOTSUM || (k>=SUM_MOMENT && k<=SUBSCRIPT && k!=STEP && k!=DIRAC) || k==EULERG) {
        const Binding *a=env->next;
        if(!a) return false;
        *out=(Z){numeric_pair(f,env->key,env->value,a->key,a->value),0};
        return valid(*out);
    }
    E l=left(f),r=right(f);
    Z a,b={0,0};
    /* A round trip can leave a false, nonzero imaginary residue.
       Cancel only identities whose domain can be checked here. */
    if((k==SIN && op(l)==ASIN) || (k==COS && op(l)==ACOS))
        return eval(left(l),env,out,quota);
    if(k==EXP && op(l)==LOG) {
        if(!eval(left(l),env,out,quota)) return false;
        return out->x || out->y;
    }
    if(k==LOG && op(l)==EXP) {
        if(!eval(left(l),env,&a,quota)) return false;
        if(a.y>-2*quarter && a.y<=2*quarter) { *out=a; return true; }
        return cas_wave720(EXP,a,&b) && cas_wave720(LOG,b,out);
    }
    if(k==POW && op(l)==SQRT && op(r)==NUM && den(r)==1 && num(r)==2)
        return eval(left(l),env,out,quota);
    if(!eval(l,env,&a,quota)) return false;
    if(k==PIECE) return !a.y && eval(a.x?left(r):right(r),env,out,quota);
    if(r && !eval(r,env,&b,quota)) return false;
    if(k==PSI720) return !a.y && cas_complex_psi720(a.x,b,r,out);
    if(k==ADD) *out=(Z){a.x+b.x,a.y+b.y};
    else if(k==SUB) *out=(Z){a.x-b.x,a.y-b.y};
    else if(k==MUL) *out=product(a,b);
    else if(k==NEG) *out=(Z){-a.x,-a.y};
    else if(k==DIV) return quotient(a,b,out);
    else if(k==POW) return exponent(a,b,r,out);
    else if((k>=SIN && k<=ABS) || (k>=ERF_FN && k<=ZETA_FN) ||
            (k>=CONJ_FN && k<=IM_FN)) return cas_wave720(k,a,out);
    else {
        if(a.y || b.y) return false;
        *out=(Z){apply_real(k,a.x,b.x),0};
    }
    return valid(*out);
}
bool graph_complex713(E f,E x,E y,double u,double v,Z *out) {
    int quota=16384;
    Binding a={NULL,y,v},b={&a,x,u};
    return eval(f,&b,out,&quota);
}
bool graph_real713(E f,E x,E y,double u,double v,double *out) {
    Z z;
    if(!graph_complex713(f,x,y,u,v,&z) || z.y!=0) return false;
    *out=z.x;
    return true;
}

bool graph_needs_complex713(E f) {
    while(f) {
        int k=op(f);
        if(k==IMAG || (k>=CONJ_FN && k<=IM_FN) || k==LOG || k==SQRT ||
           k==ASIN || k==ACOS || (k==POW && !(cas_exact_den(right(f))&1))) return true;
        if(k<ADD || k==ALG_ROOT) return false;
        if(graph_needs_complex713(left(f))) return true;
        f=right(f);
    }
    return false;
}
