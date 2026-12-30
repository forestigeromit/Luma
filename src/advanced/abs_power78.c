/* Two real singularities. On the positive axis set u=x^n before
   splitting at a. Never add analytic continuations of divergent
   pieces. Keep the coalescence a=0 outside all separate tests. */
#include "integrate.h"
#define Z integer(0)
#define O integer(1)
#define INFV node(INF,0,0)
static bool zero(E u){return isint(u,0) || (op(u)==REAL && !scalar(u));}
static E mag(E u){return unary(ABS,u);}
static E choose(int k,E u,E v,E y,E n){return piece(node(k,u,v),y,n);}
static E pos(E u,E y){return choose(GT,u,Z,y,INFV);}
static E eq0(E u,E y,E n){return choose(EQ,u,Z,y,n);}
static E gamma_of(E u){
    return numeric(u,0,0)<=0?node(GAMMA_FN,u,0):unary(GAMMA_FN,u);
}
static E beta(E u,E v,E total){
    if(isint(u,1)) return divide(O,v);
    if(isint(v,1)) return divide(O,u);
    if(isint(total,1)) return divide(cas_pi(),unary(SIN,mul(cas_pi(),u)));
    return divide(mul(gamma_of(u),gamma_of(v)),gamma_of(total));
}
static E weight(E c,E y){
    if(!y || isint(c,1)) return y;
    if(contains_kind(c,VAR)) return eq0(c,Z,node(MUL,c,y));
    return mul(c,y);
}

/* Preserve the affine bases so a cut can coincide exactly with a
   translated bound. A nonconstant denominator changes the exponent,
   never the real branch of the base. */
typedef struct {E base,p;bool absolute;} Term;
typedef struct {E x,c,rate,arg;int count;Term t[2];} Model;
static bool read_product(Model *m,E f,bool bottom){
    tick();
    if(!depends(f,m->x)){
        m->c=binary(bottom?DIV:MUL,m->c,f);
        return true;
    }
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==NEG){m->c=neg(m->c);return read_product(m,a,bottom);}
    if(k==MUL || k==DIV)
        return read_product(m,a,bottom) && read_product(m,b,bottom!=(k==DIV));
    if(k==EXP && !m->arg){
        E coeff=integer(bottom?1:-1);
        f=a;
        while(op(f)==MUL || op(f)==DIV || op(f)==NEG){
            a=left(f);b=right(f);
            if(op(f)==NEG){coeff=neg(coeff);f=a;continue;}
            if(op(f)==MUL && depends(b,m->x)){E t=a;a=b;b=t;}
            if(op(f)==DIV && depends(b,m->x) && !depends(a,m->x)){
                coeff=mul(coeff,a);
                f=op(b)==POW?node(POW,left(b),neg(right(b))):node(POW,b,integer(-1));
                break;
            }
            if(depends(b,m->x)) return false;
            coeff=binary(op(f),coeff,b);
            f=a;
        }
        m->rate=coeff;m->arg=f;
        return true;
    }
    E p=O;
    if(k==POW && !depends(b,m->x)){p=b;f=a;}
    else if(k==SQRT){p=rat(1,2);f=a;}
    if(bottom) p=neg(p);
    bool absolute=op(f)==ABS;
    if(absolute) f=left(f);
    for(int i=0;i<m->count;i++){
        Term *t=m->t+i;
        if(t->base==f && t->absolute==absolute){
            t->p=add(t->p,p);return true;
        }
    }
    if(m->count==2) return false;
    m->t[m->count++]=(Term){f,p,absolute};
    return true;
}
static E center(E f,E x,bool reflect){
    if(f==x) return Z;
    E a=left(f),b=right(f);
    if(op(f)==ADD){
        if(b==x){E t=a;a=b;b=t;}
        return a==x && !depends(b,x)?neg(b):0;
    }
    if(op(f)!=SUB) return 0;
    if(a==x && !depends(b,x)) return b;
    if(reflect && b==x && !depends(a,x)) return a;
    return 0;
}
static E order(E f,E u){
    if(f==u) return O;
    if(left(f)!=u) return 0;
    if(op(f)==SQRT) return rat(1,2);
    return op(f)==POW?right(f):0;
}

/* Whole line or the segment from one centre to the other. There are
   three independent pieces on the line, all with the same scale. */
static E two_centres(Model *m,E lo,E hi){
    if(m->count!=2 || !m->t[0].absolute || !m->t[1].absolute || m->arg) return 0;
    E a=center(m->t[0].base,m->x,true),b=center(m->t[1].base,m->x,true);
    if(!a || !b) return 0;
    bool whole=op(hi)==INF && op(lo)==NEG && op(left(lo))==INF;
    if(!whole && !((lo==a && hi==b) || (lo==b && hi==a))) return 0;
    E s=add(m->t[0].p,O),t=add(m->t[1].p,O),d=sub(a,b);
    E e=add(add(m->t[0].p,m->t[1].p),O),h=neg(e),y=INFV;
    if(!(numeric(s,0,0)<=0 || numeric(t,0,0)<=0 ||
        (whole && numeric(h,0,0)<=0) || zero(d))){
        E r=beta(s,t,add(e,O));
        if(whole) r=add(r,add(beta(s,h,sub(O,t)),beta(t,h,sub(O,s))));
        y=mul(power(mag(d),neg(h)),r);
        if(whole) y=pos(h,y);
        y=pos(s,pos(t,y));
    }
    if(whole) return eq0(d,INFV,y);
    return eq0(d,Z,choose(LT,lo,hi,y,neg(y)));
}

enum {RAY,LEFT_CELL,RIGHT_CELL};
/* I = integral u^(s-1) |u-a|^p du. When a<0 the internal
   singularity is absent. For a>0 map each side to (0,1). */
static E undamped(E s,E p,E a,int cell){
    E t=add(p,O),h=neg(add(s,p));
    bool origin=cell!=RIGHT_CELL,tail=cell!=LEFT_CELL;
    if((cell==RAY && numeric(p,0,0)>=0) ||
       (origin && numeric(s,0,0)<=0) || (tail && numeric(h,0,0)<=0) || zero(a))
        return INFV;
    E u=power(mag(a),neg(h)),plus=INFV;
    if(!(numeric(t,0,0)<=0 || (tail && numeric(s,0,0)>=1))){
        E g=origin?beta(s,t,sub(O,h)):Z;
        if(tail) g=add(g,beta(h,t,sub(O,s)));
        plus=pos(t,mul(u,g));
    }
    E y=plus;
    if(cell==RAY){
        E minus=mul(u,beta(s,h,neg(p)));
        y=eq0(a,INFV,choose(GT,a,Z,plus,minus));
    }
    if(tail) y=pos(h,y);
    return origin?pos(s,y):y;
}

/* A zero monomial order leaves a constant |1-a|^p. All nonzero
   multiples of a pure power diverge on the complete half-axis. */
static E constant(E d,E p,E plain){
    return eq0(d,choose(GT,p,Z,Z,choose(LT,p,Z,node(NO_REAL,0,0),plain)),plain);
}
static E scaled(E y,E n,E u){
    if(!y || op(y)==INF || (isint(n,1) && isint(u,1))) return y;
    if(op(y)==PIECE){
        E arms=right(y);
        return piece(left(y),scaled(left(arms),n,u),scaled(right(arms),n,u));
    }
    return divide(mul(u,y),n);
}
/* A finite binomial expansion about one of the two centres leaves
   gamma moments. UPPER allows nonpositive orders: its lower bound
   is strictly positive. LOWER is entire in the signed rate b. */
enum {COMPLETE,LOWER,UPPER};
typedef struct { E s,p,a,b,k; bool centered; } Decay;
static E moment(int type,E order,E k,E b,E d){
    E r=divide(order,k);
    if(type==LOWER){
        E t=mul(b,power(d,k));
        E w=mul(gamma_of(r),node(GAMMA_STAR,r,t));
        return divide(mul(power(d,order),w),k);
    }
    E g=type==COMPLETE?gamma_of(r):node(GAMMA_UPPER,r,mul(b,power(d,k)));
    return divide(g,mul(k,power(b,r)));
}
static E complete(E order,E k,E b){
    if(numeric(order,0,0)<=0) return INFV;
    return pos(order,moment(COMPLETE,order,k,b,Z));
}
static E expand_at(const Decay *d,bool shifted,int j,bool inner){
    E a=d->a,b=d->b,k=d->k;
    E start=shifted?add(d->p,O):d->s;
    E whole=Z,shorter=Z;
    bool opposite=shifted!=d->centered;
    bool split=inner && (shifted || d->centered || (j&1));
    bool upper=(shifted && !inner) || (!shifted && d->centered && inner);
    int bin=1;
    for(int i=0;i<=j;i++){
        E u=add(start,integer(i));
        E factor=cas_scale(bin,cas_pow_int(shifted?a:neg(a),j-i));
        /* For an odd centred term, complete minus lower is the
           upper tail. Never subtract two nearly equal gamma values. */
        bool odd=shifted && d->centered && inner && (i&1);
        E main=moment(upper || odd?UPPER:COMPLETE,u,k,b,shifted && !inner?neg(a):a);
        whole=cas_add_mul(whole,factor,main);
        if(split && !odd){
            E local=moment(LOWER,u,k,opposite?neg(b):b,a);
            shorter=cas_add_mul(shorter,shifted && (i&1)?neg(factor):factor,local);
        }
        bin=bin*(j-i)/(i+1);
    }
    if(shifted){
        E value=add(whole,shorter);
        return opposite?mul(unary(EXP,neg(mul(b,a))),value):value;
    }
    if(!d->centered) return sub(whole,cas_scale(2,shorter));
    E y=mul(unary(EXP,mul(b,a)),whole);
    if(!inner) return y;
    E z=mul(unary(EXP,neg(mul(b,a))),shorter);
    return j&1?sub(y,z):add(y,z);
}
static bool small(E j){
    return cas_exact_den(j)==1 && num(j)>=0 && num(j)<=6;
}
static E damped(const Decay *d){
    E s=d->s,p=d->p,a=d->a,b=d->b,k=d->k,t=add(p,O),j=sub(s,O);
    if(!(numeric(k,0,0)>0) || !isfinite(numeric(k,0,0))) return 0;
    if(numeric(b,0,0)<0) return INFV;
    if(zero(b)) return undamped(s,p,a,RAY);
    E both=complete(add(s,p),k,b),y=both;
    if(!zero(a)){
        E side=INFV;
        if(!(numeric(s,0,0)<=0)){
            bool shift=small(j) && (d->centered || isint(k,1));
            bool plain=small(p) && (!d->centered || isint(k,1));
            /* Opposite centres introduce alternating terms of size
               (b |a|^k)^j in the far tail. Keep high orders only
               when the displacement is bounded or all terms agree
               in sign. Apply this to symbolic rates as well. */
            double c=numeric(a,0,0);
            bool close=numeric(b,0,0)*pow(fabs(c),numeric(k,0,0))<=6;
            if(shift && num(j)>2 && !close && !(d->centered && c>=0)) shift=false;
            if(plain && num(p)>2 && !close && d->centered && !(c<=0)) plain=false;
            if(!shift && !plain) return 0;
            if(shift && plain) shift=d->centered;
            int degree=num(shift?j:p);
            E inner=INFV,outer=INFV;
            if(!(c<0 || numeric(t,0,0)<=0))
                inner=pos(t,expand_at(d,shift,degree,true));
            if(!(c>0)) outer=expand_at(d,shift,degree,false);
            side=pos(s,choose(GT,a,Z,inner,outer));
        }
        y=eq0(a,both,side);
    }
    if(contains_kind(b,VAR)){
        E plain=undamped(s,p,a,RAY);
        return choose(GT,b,Z,y,eq0(b,plain,INFV));
    }
    return y;
}
/* t=1/u gives t^(r-1) |1-a*t|^j exp(-b*t^k).
   Expand about t=0. This avoids dividing by a in the even case. */
static E reciprocal(E r,int j,E a,E b,E k){
    if(numeric(b,0,0)<=0 || numeric(r,0,0)<=0) return INFV;
    E value=Z,inside=Z;
    bool cross=(j&1) && !(numeric(a,0,0)<=0);
    int bin=1;
    for(int i=0;i<=j;i++){
        E shape=add(r,integer(i)),factor=cas_scale(bin,cas_pow_int(neg(a),i));
        value=cas_add_mul(value,factor,moment(COMPLETE,shape,k,b,Z));
        if(cross) inside=cas_add_mul(inside,factor,moment(LOWER,shape,k,b,divide(O,a)));
        bin=bin*(j-i)/(i+1);
    }
    if(cross) value=choose(GT,a,Z,sub(cas_scale(2,inside),value),value);
    return pos(b,pos(r,value));
}
static E exponential(Model *m,Term base,Term hole,E n,E s,E a){
    E arg=m->arg;
    E u=op(arg)==POW || op(arg)==SQRT?left(arg):arg;
    bool centered=op(u)==ABS && left(u)==hole.base;
    if(!centered && u!=base.base) return 0;
    E k=order(arg,u);
    if(!k || depends(k,m->x)) return 0;
    if(!centered) k=k==n?O:divide(k,n);
    if(!centered && numeric(k,0,0)<0 && small(hole.p))
        return reciprocal(neg(add(s,hole.p)),num(hole.p),a,m->rate,neg(k));
    return damped(&(Decay){s,hole.p,a,m->rate,k,centered});
}

/* Factor |m*x^n-c|^p without assuming a symbolic slope is
   nonzero. The slope-zero branch is handled outside this chart. */
static E unpack(E f,E x,E *m,E *c){
    E u=left(f),v=right(f);
    if(op(f)!=ADD && op(f)!=SUB) return 0;
    if(depends(v,x)){E t=v;v=u;u=t;}
    if(depends(v,x)) return 0;
    *c=op(f)==ADD?neg(v):v;
    *m=O;
    if(op(u)==NEG){*m=integer(-1);u=left(u);}
    if(op(u)==MUL){
        E a=left(u),b=right(u);
        if(depends(a,x)){E t=a;a=b;b=t;}
        if(depends(a,x)) return 0;
        *m=mul(*m,a);u=b;
    }
    E n=order(u,x);
    return n && !depends(n,x)?n:0;
}
static E solve(Model *m,E lo,E hi){
    if(m->arg && m->count==1 && !m->t[0].absolute){
        E a=m->arg;
        if(op(a)==POW || op(a)==SQRT) a=left(a);
        if(op(a)==ABS) m->t[m->count++]=(Term){left(a),Z,true};
    }
    E both=two_centres(m,lo,hi);
    if(both) return both;
    bool ray=op(hi)==INF,mirror=op(lo)==NEG && op(left(lo))==INF;
    if(mirror && (ray || m->arg)) return 0;
    if(m->count==1 && !m->arg && zero(lo) && ray && m->t[0].base==m->x &&
       contains_kind(m->c,ABS)) return INFV;
    for(int i=0;i<m->count;i++){
        Term hole=m->t[i],base=m->count==1?(Term){m->x,Z,false}:m->t[1-i];
        if(!hole.absolute) continue;
        E q=base.p,p=hole.p,x=m->x,n=O,u=O,c;
        E shift=center(base.base,x,base.absolute);
        int cell=RAY;
        if(!shift) continue;
        if(mirror || !zero(shift)){
            E r=center(hole.base,x,true);
            if(!r) continue;
            if(mirror){
                if(!base.absolute || shift!=hi) continue;
                c=sub(shift,r);
            }else{
                if(shift!=lo || !ray) continue;
                c=sub(r,shift);
            }
        }else{
            n=unpack(hole.base,x,&u,&c);
            if(!n || zero(u) || (m->arg && !isint(u,1))) continue;
            if(!zero(lo) || !ray){
                E bound=ray?lo:hi;
                if((!ray && !zero(lo)) || !(numeric(bound,0,0)>0) ||
                   !isint(u,1) || power(bound,n)!=c) continue;
                cell=ray?RIGHT_CELL:LEFT_CELL;
            }
        }
        if(m->arg && cell!=RAY) continue;
        E fixed=INFV;
        if(cell!=RAY && (zero(n) || contains_kind(n,VAR))){
            /* A symbolic order can match a fixed cut only at 1. */
            if(!isint(c,1)) continue;
            E g=cell==LEFT_CELL?add(q,O):neg(add(q,O));
            if(!(numeric(g,0,0)<=0)) fixed=pos(g,divide(O,g));
        }
        if(zero(n)) return m->arg?0:constant(sub(u,c),p,fixed);
        E s=divide(add(q,O),n),a=divide(c,u),y;
        if(m->arg) y=exponential(m,base,hole,n,s,a);
        else if(cell==RAY) y=undamped(s,p,a,RAY);
        else{
            /* Negative n interchanges zero and infinity. */
            E l=undamped(s,p,a,cell);
            E h=undamped(s,p,a,cell==LEFT_CELL?RIGHT_CELL:LEFT_CELL);
            y=choose(GT,n,Z,l,h);
        }
        if(!y) continue;
        y=scaled(y,mag(n),power(mag(u),p));
        if(contains_kind(n,VAR)) y=eq0(n,constant(sub(u,c),p,fixed),y);
        if(contains_kind(u,VAR)) y=eq0(u,constant(c,p,INFV),y);
        return y;
    }
    return 0;
}

E cas_abs_power78(E f,E x,E lo,E hi){
    if(contains_kind(f,PIECE) || contains_kind(f,DIRAC) || contains_kind(f,IMAG) ||
       contains_kind(f,INF) || contains_kind(lo,IMAG) || contains_kind(hi,IMAG)) return 0;
    Model m={.x=x,.c=O};
    if(!read_product(&m,f,false)) return 0;
    return weight(m.c,solve(&m,lo,hi));
}
