/* Match ordinary integrals of differences of meromorphic kernels.
   At a common centre r, a normalized primitive is
   log|x-r| + R(m*(x-r)) for a simple pole, and
   -1/(x-r) + m*R(m*(x-r)) for a double pole.
   The shared singular term is discarded ONLY after its coefficient
   has been proved zero over Q. Never join two divergent sides. */
#include "integrate.h"
enum { LINE=1, EXP_DEN, EXPTOP, EXP_OVER, COS_OVER };
typedef struct { int k,order; E m,r,res; } Atom;
static E z(void){return integer(0);}
static E one(void){return integer(1);}
static E lnabs(E a){return unary(LOG,unary(ABS,a));}
static E gamma0(void){return node(EULERG,0,0);}
static bool zero(E u){return isint(u,0);}
static bool affine(E t,E x,E *m,E *r){
    if(polynomial_order(t,x)!=1) return false;
    E p=diff(t,x),q=subst(t,x,z());
    if(!cas_exact_num(p) || op(q)!=NUM) return false;
    *m=p;*r=divide(neg(q),p);
    return op(*r)==NUM;
}
static bool read_atom(E f,E x,Atom *t){
    E c=one();
    while(op(f)==NEG || (op(f)==MUL && cas_exact_num(left(f)))){
        if(op(f)==NEG){c=neg(c);f=left(f);}
        else {c=mul(c,left(f));f=right(f);}
    }
    if(op(f)!=DIV) return false;
    E p=left(f),q=right(f),u=q;
    if(op(p)==NEG){p=left(p);c=neg(c);}
    if(op(p)==MUL && cas_exact_num(left(p))){c=mul(c,left(p));p=right(p);}
    if(cas_exact_num(p)){c=mul(c,p);p=one();}
    int k=LINE;
    t->order=1;
    if(op(q)==POW && isint(right(q),2)) {t->order=2;u=q=left(q);}
    if(op(q)==LOG){k=LOG;u=sub(left(q),one());}
    else if(op(q)==SIN || op(q)==SINH || op(q)==TAN || op(q)==TANH){
        k=op(q);u=left(q);
        if((k==SIN && op(p)==COS && left(p)==u) ||
           (k==SINH && op(p)==COSH && left(p)==u)){
            if(t->order!=1) return false;
            k=k==SIN?TAN:TANH;p=one();
        }
    }else if(op(q)==SUB && (op(left(q))==EXP || op(right(q))==EXP)){
        E a=left(q),b=right(q);
        if(isint(a,1)){a=b;b=one();c=neg(c);}
        if(op(a)!=EXP || !isint(b,1)) return false;
        u=left(a);k=EXP_DEN;
        if(p==a){k=EXPTOP;p=one();}
    }
    if(t->order==2 && (k==LOG || k==EXP_DEN || k==EXPTOP)) return false;
    if(!affine(u,x,&t->m,&t->r)) return false;
    if(!isint(p,1)){
        E m,r;
        if(k!=LINE || t->order!=1 || (op(p)!=EXP && op(p)!=COS) ||
           !affine(left(p),x,&m,&r) || !zero(sub(t->r,r))) return false;
        c=mul(c,divide(m,t->m)); t->m=m;
        k=op(p)==EXP?EXP_OVER:COS_OVER;
    }
    t->res=divide(c,t->m);
    if(t->order==2 && (op(t->res)==NUM || op(t->res)==WIDE)) t->res=divide(t->res,t->m);
    t->k=k;
    return cas_exact_num(t->res)!=0 || op(t->res)==WIDE;
}
/* At a short endpoint evaluate the regular part of u^order H(u)
   by series division before integrating. All non-entire generators
   below have their nearest other singularity at distance >=1. */
static void local(const Atom *a,double scale,double *out){
    if(a->k==LINE) return;
    int k=a->k;
    double c[19]={1},d[19]={1},fact=1;
    double m=scalar(a->m),u=m/scale,t=u;
    for(int i=1;i<=18;i++){
        fact/=i;
        double cosine=i%2?0:(i&2?-fact:fact);
        double ch=i%2?0:fact;
        double p=0;
        if(k==EXP_OVER || k==EXPTOP) p=fact;
        if(k==COS_OVER || k==TAN) p=cosine;
        if(k==TANH) p=ch;
        if(k==LOG) d[i]=(i%2?-1.:1.)/(i+1);
        if(k==SIN || k==TAN) d[i]=cosine/(i+1);
        if(k==SINH || k==TANH) d[i]=ch/(i+1);
        if(k==EXP_DEN || k==EXPTOP) d[i]=fact/(i+1);
        for(int j=1;j<=i;j++) p-=d[j]*c[i-j];
        c[i]=p;
        if(i<a->order) continue;
        if(a->order==2){
            p=0;
            for(int j=0;j<=i;j++) p+=c[j]*c[i-j];
            p*=m;
        }
        out[i+1-a->order]=t*p/(i+1-a->order);t*=u;
    }
}
/* Subtract coefficients first. For equal opposite endpoints all even
   powers cancel exactly, and common Taylor terms must cancel before
   rounding the complete primitive. */
static double nearby(const Atom *a,const Atom *b,double lo,double hi,double scale){
    double p[19]={0},q[19]={0};
    local(a,scale,p);
    local(b,scale,q);
    double l=lo*scale,h=hi*scale,odd=0,even=0,dodd=0,deven=0;
    for(int i=18;i>=2;i-=2){
        dodd=dodd*(l*l)+odd;
        deven=deven*(l*l)+even;
        odd=odd*(h*h)+(p[i-1]-q[i-1]);
        even=even*(h*h)+(p[i]-q[i]);
    }
    return (h-l)*(odd+(h+l)*(even+(l*l)*deven+l*dodd));
}

static E edge(const Atom *t,E end){
    int k=t->k;
    bool ray=op(end)==INF || (op(end)==NEG && op(left(end))==INF);
    if(ray){
        bool plus=(op(end)==INF)==(num(t->m)>0);
        if(t->order==2) return 0;
        if(k==SINH) return unary(LOG,divide(integer(2),unary(ABS,t->m)));
        if(k==COS_OVER || (k==EXP_OVER && !plus) ||
           (k==EXP_DEN && plus) || (k==EXPTOP && !plus))
            return neg(lnabs(t->m));
        return 0;
    }
    E u=mul(t->m,sub(end,t->r));
    if(op(u)==REAL) return 0;
    double h=numeric(u,0,0);
    if(!isfinite(h)) return 0;
    if((k==SIN || k==TAN) && fabs(h)>=3.14159265358979) return 0;
    if(k==LOG && h< -1) return 0;
    if(k==LINE) return z();
    if(zero(u)) return k==LOG || k==EXP_OVER || k==COS_OVER?gamma0():z();
    if(t->order==2){
        E v=(k==SIN || k==TAN)?divide(unary(COS,u),unary(SIN,u)):divide(one(),unary(TANH,u));
        if(k==TAN) v=add(v,u);
        if(k==TANH) v=sub(v,u);
        return mul(t->m,sub(divide(one(),u),v));
    }
    if(k==LOG || k==EXP_OVER || k==COS_OVER){
        if(k==LOG && isint(u,-1)) return z();
        if(k==LOG && h<=-1) return 0;
        E a=k==COS_OVER?unary(ABS,u):k==LOG?unary(LOG,add(one(),u)):u;
        return sub(unary(k==COS_OVER?CINT:EINT,a),lnabs(u));
    }
    if(h<0 && (k==SIN || k==SINH || k==TAN || k==TANH)) u=neg(u);
    E a;
    if(k==SIN || k==SINH){
        a=cas_scale(2,unary(k==SIN?TAN:TANH,mul(rat(1,2),u)));
    }else if(k==TAN || k==TANH) a=unary(k==TAN?SIN:SINH,u);
    else if(k==EXP_DEN) a=sub(one(),unary(EXP,neg(u)));
    else if(k==EXPTOP) a=sub(unary(EXP,u),one());
    else return 0;
    return unary(LOG,divide(a,u));
}
static E combined(const Atom *a,const Atom *b,E end){
    E l=edge(a,end);
    if(!l) return 0;
    E h=edge(b,end);
    return h?sub(l,h):0;
}
static E pair(E f,E x,E lo,E hi){
    Atom a,b;
    if(!read_atom(left(f),x,&a) || !read_atom(right(f),x,&b) ||
       a.order!=b.order || !zero(sub(a.r,b.r)) ||
       !zero(binary(op(f),a.res,b.res))) return 0;
    bool ray=contains_kind(lo,INF) || contains_kind(hi,INF);
    if(ray && (a.k==LINE || b.k==LINE)) return 0;
    if(!ray && op(lo)==NUM && op(hi)==NUM){
        double low=numeric(sub(lo,a.r),0,0),high=numeric(sub(hi,a.r),0,0);
        double m=fmax(fabs(scalar(a.m)),fabs(scalar(b.m)));
        if(m*fmax(fabs(low),fabs(high))<.0625)
            return real(scalar(a.res)*nearby(&a,&b,low,high,m));
    }
    E l=combined(&a,&b,lo);
    if(!l) return 0;
    E h=combined(&a,&b,hi);
    return h?mul(a.res,sub(h,l)):0;
}
E cas_paired77(E f,E x,E lo,E hi){
    if((op(f)!=ADD && op(f)!=SUB) || !contains_kind(f,DIV) || cas_degrees() ||
       contains_kind(f,REAL) || contains_kind(f,IMAG) || cas_sum_parameters(f,x) ||
       contains_kind(lo,VAR) || contains_kind(hi,VAR)) return 0;
    CasCheckpoint cp=cas_checkpoint();
    E y=pair(f,x,lo,hi);
    scratch_release(cp.mem);
    return retain_expr(cp.pool,y);
}

