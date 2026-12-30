/* Sufficient identities for finite one-sided limits. No numeric
   comparison: failure here means that agreement has not been proved. */
#include "qfield.h"
#define O integer(1)
#define Z integer(0)
enum { NEGATIVE=1, ZERO=2, POSITIVE=4, EITHER=7 };
static int opposite(int s) {
    return ((s&1)<<2)|(s&2)|((s&4)>>2);
}
static int add_sign(int a,int b) {
    if(a==ZERO) return b;
    if(b==ZERO) return a;
    if((a&POSITIVE && b&NEGATIVE) || (a&NEGATIVE && b&POSITIVE)) return EITHER;
    return ((a|b)&~ZERO) | (a&b&ZERO);
}
static int mul_sign(int a,int b) {
    return ((a|b)&ZERO) | (a&POSITIVE?b&~ZERO:0) | (a&NEGATIVE?opposite(b)&~ZERO:0);
}
/* Exact n*pi/12 values on the principal inverse branches. Squaring
   the scale times a single square root identifies the magnitude. */
static E special_turn(int k,E f) {
    bool minus=op(f)==NEG;
    if(minus) f=left(f);
    E scale=O;
    if(op(f)==DIV && cas_exact_num(right(f))) {
        scale=divide(O,right(f));f=left(f);
    } else if(op(f)==MUL && op(left(f))==NUM) {
        scale=left(f);f=right(f);
    }
    E q;
    if(op(f)==NUM) { scale=mul(scale,f);q=O; }
    else if(op(f)==SQRT && op(left(f))==NUM) q=left(f);
    else return 0;
    if(op(scale)!=NUM) return 0;
    if(num(scale)<0) minus=!minus;
    q=mul(q,mul(scale,scale));
    if(op(q)!=NUM) return 0;
    int n=k==ATAN?(isint(q,3)?4:isint(q,1)?3:q==rat(1,3)?2:0):
        isint(q,1)?6:q==rat(3,4)?4:q==rat(1,2)?3:q==rat(1,4)?2:0;
    if(!n && !isint(q,0)) return 0;
    if(minus) n=-n;
    return rat(k==ACOS?6-n:n,12);
}
static bool unit(E f) {
    if(op(f)==NUM) return num(f)>=-den(f) && num(f)<=den(f);
    if(op(f)==SIN || op(f)==COS || op(f)==TANH) return true;
    if(op(f)==SQRT && op(left(f))==NUM) return num(left(f))<=den(left(f));
    return special_turn(ASIN,f)!=0;
}
/* A zero mask rejects the input, not just a particular simplification.
   For example ln(a*b)=ln(a)+ln(b) needs both arguments positive.
   Likewise cancelling a/a is not valid when the parameter can vanish. */
static int domain(E f,int *budget,int depth) {
    if(--*budget<0 || !depth) return 0;
    tick();
    int k=op(f);
    if(k==NUM) return num(f)>0?POSITIVE:num(f)<0?NEGATIVE:ZERO;
    if(k==PI || k==EULER) return POSITIVE;
    if(k==VAR) return EITHER;
    if(k<ADD || k>ABS || (k>=EQ && k<=NE)) return 0;
    E a=left(f),b=right(f);
    int p=domain(a,budget,depth-1);
    if(!p) return 0;
    if(k==NEG) return opposite(p);
    if(k>=ADD && k<=DIV) {
        int r=domain(b,budget,depth-1);
        if(!r || (k==DIV && (r&ZERO))) return 0;
        return k==ADD?add_sign(p,r):k==SUB?add_sign(p,opposite(r)):mul_sign(p,r);
    }
    if(k==POW) {
        if(op(b)!=NUM || (num(b)<=0 && (p&ZERO)) || (!(den(b)&1) && (p&NEGATIVE))) return 0;
        if(!num(b)) return POSITIVE;
        return num(b)&1?p:(p&ZERO)|POSITIVE;
    }
    if(k==SQRT && (p&NEGATIVE)) return 0;
    if(k==SQRT || k==ABS) return p==ZERO?ZERO:(p&ZERO)|POSITIVE;
    if(k==EXP || k==COSH) return POSITIVE;
    if(k==ATAN || k==SINH || k==TANH) return p;
    if(k==LOG) return p==POSITIVE?EITHER:0;
    if(k==ACOS || k==ASIN) return unit(a)?EITHER:0;
    if(k==TAN) {
        if(op(a)==ATAN || op(a)==NUM) return EITHER;
        E t=cas_pi_turns(a);
        return op(t)==NUM && den(t)!=2?EITHER:0;
    }
    return k==SIN || k==COS?EITHER:0;
}

/* Represent an unwrapped angle as k*pi/2 + atan(t), 0<=t<infinity.
   Carry across a right angle exactly, including when a*b==1. Merely
   comparing tangents would mistake a jump of pi for equality. */
typedef struct { int k; E t; } Angle;
static bool accumulate(Angle *v,E t,int n) {
    if(n< -24 || n>24) return false;
    if(n<0) { n=-n; t=neg(t); }
    if(isint(t,0)) return true;
    int offset=num(t)<0?-1:0;
    if(offset) t=divide(integer(-1),t);
    if(op(t)!=NUM) return false;
    while(n--) {
        E c=sub(O,mul(v->t,t)),s=add(v->t,t);
        if(op(c)!=NUM || op(s)!=NUM) return false;
        v->k+=offset+(num(c)<=0);
        v->t=num(c)>0?divide(s,c):divide(neg(c),s);
        if(op(v->t)!=NUM) return false;
    }
    return true;
}
static bool angle(Angle *v,E f,E c) {
    if(op(c)!=NUM) return false;
    int k=op(f);
    E a=left(f),b=right(f);
    if(isint(f,0)) return true;
    if(k==NEG) return angle(v,a,neg(c));
    if(k==ADD || k==SUB) return angle(v,a,c) && angle(v,b,k==ADD?c:neg(c));
    if(k==MUL && op(a)==NUM) return angle(v,b,mul(c,a));
    if(k==MUL && op(b)==NUM) return angle(v,a,mul(c,b));
    if(k==DIV && cas_exact_num(b)) return angle(v,a,divide(c,b));
    if(k==PI) {
        E p=cas_scale(4,c);
        if(cas_exact_den(p)!=1 || num(p)<-512 || num(p)>512) return false;
        v->k+=num(p)/2;
        return accumulate(v,O,num(p)%2);
    }
    if(den(c)!=1 || op(a)!=NUM) return false;
    if(k==ATAN) return accumulate(v,a,num(c));
    if(k==ASIN || k==ACOS) {
        if(num(c)<-24 || num(c)>24) return false;
        E h=sub(O,mul(a,a));
        if(op(h)!=NUM || num(h)<0) return false;
        if(k==ACOS) { v->k+=num(c); c=neg(c); }
        if(isint(h,0)) { v->k+=num(c)*num(a);return true; }
        E d=unary(SQRT,h);
        if(op(d)!=NUM) return false;
        E t=divide(a,d);
        return op(t)==NUM && accumulate(v,t,num(c));
    }
    return false;
}

/* Represent circular functions by rational functions of tan(u/2),
   exponential functions by Laurent monomials in exp(u). Identity in
   the independent variables implies identity at their true phases.
   At the omitted half-angle chart point both circular functions extend
   by continuity; all original divisions were checked above. */
enum { ATOM=0, TURN=1, RATE=2 };
typedef struct {
    E key[QF_DIM],var[QF_DIM];
    int kind[QF_DIM],denom[QF_DIM],n,budget;
    bool again;
} Field;
static int common(int a,int b) {
    int x=a,y=b;
    while(y) { int r=x%y; x=y;y=r; }
    return a/x*b;
}
static E symbol(Field *v,int kind,E key,E coeff,int *power_out) {
    if(!key || op(coeff)!=NUM || den(coeff)>256) return 0;
    int i=0;
    while(i<v->n && (v->key[i]!=key || v->kind[i]!=kind)) i++;
    if(i==v->n) {
        if(i==QF_DIM) return 0;
        v->n++;
        v->key[i]=key; v->kind[i]=kind;
        v->var[i]=var('A'+i); v->denom[i]=den(coeff);
    }
    int n=common(v->denom[i],den(coeff));
    if(n>256) return 0;
    if(n!=v->denom[i]) { v->again=true; v->denom[i]=n; }
    int64_t p=(int64_t)num(coeff)*(n/den(coeff));
    if(p< -16 || p>16) return 0;
    if(power_out) *power_out=(int)p;
    return v->var[i];
}
static E atom(Field *v,E f) { return symbol(v,ATOM,f,O,NULL); }
static E rewrite(Field *,E);
static E op2(int k,E a,E b) {
    if(!a || !b) return 0;
    if(k==DIV && isint(b,0)) return 0;
    if(op(a)==NUM && op(b)==NUM) {
        E t=binary(k,a,b);
        return op(t)==NUM?t:0;
    }
    if(k==MUL || k==DIV) {
        if(isint(b,1) || isint(a,0)) return a;
        if(k==MUL && (isint(a,1) || isint(b,0))) return b;
    } else {
        if(isint(b,0)) return a;
        if(isint(a,0)) return k==ADD?b:neg(b);
    }
    return node(k,a,b);
}
static E sum(E a,E b) { return op2(ADD,a,b); }
static E product(E a,E b) { return op2(MUL,a,b); }
static E square(E a) { return a?node(POW,a,integer(2)):0; }
static E raise(E a,int n) { return !a?0:!n?O:n==1?a:node(POW,a,integer(n)); }
typedef struct { E c,s,d; } Turn;
static bool compose(Turn *a,const Turn *b) {
    E p=op2(SUB,product(a->c,b->c),product(a->s,b->s));
    E q=sum(product(a->s,b->c),product(a->c,b->s));
    E d=product(a->d,b->d);
    *a=(Turn){p,q,d};
    return p && q && d;
}
static bool phase(Field *v,E f,E c,int type,Turn *out) {
    if(--v->budget<0 || op(c)!=NUM) return false;
    if(isint(f,0) || isint(c,0)) return true;
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==NEG) return phase(v,a,neg(c),type,out);
    if(k==ADD || k==SUB)
        return phase(v,a,c,type,out) && phase(v,b,k==ADD?c:neg(c),type,out);
    if(k==MUL && op(a)==NUM) return phase(v,b,mul(c,a),type,out);
    if(k==MUL && op(b)==NUM) return phase(v,a,mul(c,b),type,out);
    if(k==DIV && cas_exact_num(b)) return phase(v,a,divide(c,b),type,out);
    if(k==NUM) { c=mul(c,f); f=O; if(op(c)!=NUM) return false; }
    if(k==PI && type==TURN) {
        /* Reduce modulo pi/2 to [-pi/4,pi/4], keeping signs. */
        int64_t r=(int64_t)num(c)*4,d=den(c);
        if(d>256) return false;
        int q=(int)((r%(8*d)+(r<0?-d:d))/(2*d));
        if(q%4) {
            int j=(q%4+4)%4;
            Turn t={integer(j==2?-1:0),integer(j==1?1:j==3?-1:0),O};
            if(!compose(out,&t)) return false;
        }
        c=rat((int)((int64_t)num(c)%(2*d)*2-q*d),2*(int)d);
        if(op(c)!=NUM) return false;
        if(!num(c)) return true;
    }
    if(k==LOG && type==RATE && den(c)==1 && num(c)>=-16 && num(c)<=16) {
        out->c=product(out->c,raise(rewrite(v,a),num(c)));
        return out->c!=0;
    }
    /* Preserve parity without expanding a very high multiple. */
    if(num(c)>8 || num(c)<-8 || den(c)>256) {
        bool negative=num(c)<0;
        f=node(MUL,negative?neg(c):c,f);
        c=integer(negative?-1:1);
    }
    int p;
    E t=symbol(v,type,f,c,&p);
    if(!t) return false;
    if(type==RATE) { out->c=product(out->c,raise(t,p)); return out->c!=0; }
    if(p< -8 || p>8) return false;
    Turn w={op2(SUB,O,square(t)),product(integer(p<0?-2:2),t),sum(O,square(t))};
    for(int n=p<0?-p:p;n;n>>=1) {
        if((n&1) && !compose(out,&w)) return false;
        if(n>1 && !compose(&w,&w)) return false;
    }
    return true;
}
static E log_integer(Field *v,int n) {
    E r=Z;
    for(int d=2;d<=127 && d<=n/d;d++) {
        int m=0;
        while(n%d==0) { n/=d; m++; }
        if(m) r=sum(r,product(integer(m),atom(v,node(LOG,integer(d),0))));
    }
    return n>1?sum(r,atom(v,node(LOG,integer(n),0))):r;
}
static bool positive(E a) {
    int budget=100;
    return domain(a,&budget,18)==POSITIVE;
}
static E logarithm(Field *v,E f) {
    if(--v->budget<0) return 0;
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==NUM && num(f)>0)
        return op2(SUB,log_integer(v,num(f)),log_integer(v,den(f)));
    if(k==EULER) return O;
    if(k==EXP) return rewrite(v,a);
    if(k==SQRT) return product(rat(1,2),logarithm(v,a));
    if(k==POW && positive(a)) return product(b,logarithm(v,a));
    if((k==MUL || k==DIV) && positive(a) && positive(b)) {
        E u=logarithm(v,a),w=logarithm(v,b);
        return op2(k==MUL?ADD:SUB,u,w);
    }
    return atom(v,node(LOG,f,0));
}
/* Capture minus signs even when the parser pushed the sign into a
   scalar factor. Do not use the sign of an unassigned parameter. */
static E unsigned_argument(E f,bool *flip) {
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==NEG) { *flip=!*flip; return unsigned_argument(a,flip); }
    if(k==NUM && num(f)<0) { *flip=!*flip; return neg(f); }
    if(k==SUB && a>b) { *flip=!*flip; return node(SUB,b,a); }
    if(k==MUL || k==DIV) {
        E l=unsigned_argument(a,flip),r=unsigned_argument(b,flip);
        if(k==MUL && isint(l,1)) return r;
        if(isint(r,1)) return l;
        return node(k,l,r);
    }
    return f;
}
static E rewrite(Field *v,E f) {
    tick();
    if(--v->budget<0 || scratch_available()<3000) return 0;
    int k=op(f);
    E a=left(f),b=right(f);
    if(k==NUM) return f;
    if(k==NEG) return product(integer(-1),rewrite(v,a));
    if(k>=ADD && k<=DIV) {
        E l=rewrite(v,a),r=rewrite(v,b);
        return op2(k,l,r);
    }
    if((k==SQRT || k==POW) && (op(a)==EXP || op(a)==EULER)) {
        Turn t={O,Z,O};
        return phase(v,op(a)==EULER?O:left(a),k==SQRT?rat(1,2):b,RATE,&t)?t.c:0;
    }
    if(k==SQRT && (op(a)==ADD || op(a)==MUL) && left(a)>right(a))
        return atom(v,node(SQRT,node(op(a),right(a),left(a)),0));
    if(k==POW && cas_exact_den(b)==1 && num(b)>=-16 && num(b)<=16)
        return raise(rewrite(v,a),num(b));
    if(k==LOG) return logarithm(v,a);
    if(k==ABS || k==ATAN || k==ASIN || k==ACOS) {
        E q=k==ABS?0:special_turn(k,a);
        if(q) return product(q,atom(v,cas_pi()));
        bool flip=false;
        E u=unsigned_argument(a,&flip);
        if(k==ABS && positive(u)) return rewrite(v,u);
        E h=atom(v,node(k==ACOS?ASIN:k,u,0));
        if(!h) return 0;
        if(k!=ABS && flip) h=neg(h);
        return k==ACOS?op2(SUB,product(rat(1,2),atom(v,cas_pi())),h):h;
    }
    if(k==TAN && op(a)==ATAN) return rewrite(v,left(a));
    if(k==SIN || k==COS || k==TAN) {
        int inner=op(a);
        E u=left(a);
        if((inner==ASIN || inner==ACOS) && k!=TAN) {
            if((k==SIN)==(inner==ASIN)) return rewrite(v,u);
            return rewrite(v,unary(SQRT,sub(O,mul(u,u))));
        }
        if(inner==ATAN) {
            E r=unary(SQRT,add(O,mul(u,u)));
            return op2(DIV,k==SIN?rewrite(v,u):O,rewrite(v,r));
        }
        Turn t={O,Z,O};
        if(!phase(v,a,O,TURN,&t)) return 0;
        return op2(DIV,k==COS?t.c:t.s,k==TAN?t.c:t.d);
    }
    if(k==EULER || k==EXP || k==SINH || k==COSH || k==TANH) {
        Turn t={O,Z,O};
        if(!phase(v,k==EULER?O:a,O,RATE,&t)) return 0;
        if(k==EULER || k==EXP) return t.c;
        E r=op2(DIV,O,t.c);
        if(k==TANH) return op2(DIV,op2(SUB,t.c,r),sum(t.c,r));
        return product(rat(1,2),op2(k==COSH?ADD:SUB,t.c,r));
    }
    return atom(v,f);
}
static bool identities(E a,E b) {
    int budget=200;
    if(!domain(a,&budget,26) || !domain(b,&budget,26)) return false;
    if(contains_kind(a,ATAN) || contains_kind(b,ATAN) ||
       contains_kind(a,ASIN) || contains_kind(b,ASIN) ||
       contains_kind(a,ACOS) || contains_kind(b,ACOS)) {
        Angle v={0,Z};
        if(angle(&v,a,O) && angle(&v,b,integer(-1)) && !v.k && isint(v.t,0)) return true;
    }
    Field v={0};
    for(int j=0;j<2;j++) {
        v.budget=320; v.again=false;
        E l=rewrite(&v,a),r=rewrite(&v,b);
        if(!l || !r) return false;
        if(v.again) continue;
        if(l==r) return true;
        return v.n && scratch_available()>4700 &&
               qf_multivariate(node(SUB,l,r),v.var,v.n)==1;
    }
    return false;
}
bool cas_limit_identity710(E a,E b) {
    if(!a || !b || scratch_available()<6200) return false;
    CasCheckpoint c=cas_checkpoint();
    bool equal=identities(a,b);
    cas_rewind(c.mem,c.pool);
    return equal;
}
