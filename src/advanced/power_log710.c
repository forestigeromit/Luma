/* Products of powers of T, log T, log log T, ... with T -> +inf.
   An exponent which may vanish passes control to the slower scale. */
#include "qfield.h"
#define O integer(1)
#define Z integer(0)
enum { LEVELS=7 };
typedef struct { E x; int dir,side,work; bool log; } Local;
typedef struct { E c,p[LEVELS]; } Growth;

static E signed_result(E c,int k) {
    if(!k) return Z;
    E inf=node(INF,0,0);
    if(k==1) return inf;
    if(k==-1) return neg(inf);
    return piece(node(GT,c,Z),inf,piece(node(LT,c,Z),neg(inf),Z));
}
static bool product(Local *loc,E f,Growth *g) {
    tick();
    if(--loc->work<0) return false;
    g->c=O;
    for(int i=0;i<LEVELS;i++) g->p[i]=Z;
    if(!depends(f,loc->x)) {
        if(contains_kind(f,IMAG) || contains_kind(f,INF)) return false;
        g->c=f; return true;
    }
    if(f==loc->x) {
        g->c=integer(loc->side);
        g->p[0]=integer(loc->dir);
        return true;
    }
    E a=left(f),b=right(f);
    int k=op(f);
    if(k!=LOG && k!=ABS && k!=NEG && k!=MUL && k!=DIV && k!=POW) return false;
    if(!product(loc,a,g)) return false;
    if(k==NEG) { g->c=neg(g->c); return true; }
    if(k==ABS) { g->c=unary(ABS,g->c); return true; }
    if(k==LOG) {
        if(!isint(g->c,1)) return false;
        int j=-1;
        for(int i=0;i<LEVELS;i++) if(!isint(g->p[i],0)) {
            if(j>=0) return false;
            j=i;
        }
        if(j<0 || j==LEVELS-1) return false;
        g->c=g->p[j]; g->p[j]=Z; g->p[j+1]=O;
        loc->log=true;
        return true;
    }
    if(k==POW) {
        if(depends(b,loc->x) || contains_kind(b,IMAG) || contains_kind(b,INF)) return false;
        if(!isint(g->c,1)) {
            if(!cas_strict_sign(g->c) || (cas_strict_sign(g->c)<0 &&
              (op(b)!=NUM || !(den(b)&1)))) return false;
            g->c=power(g->c,b);
        }
        for(int i=0;i<LEVELS;i++) if(!isint(g->p[i],0)) g->p[i]=mul(g->p[i],b);
        return true;
    }
    Growth h;
    if(!product(loc,b,&h) || (k==DIV && !cas_strict_sign(h.c))) return false;
    g->c=binary(k,g->c,h.c);
    for(int i=0;i<LEVELS;i++) g->p[i]=binary(k==MUL?ADD:SUB,g->p[i],h.p[i]);
    return true;
}
static E outcome(Growth *g) {
    E tail=g->c;
    int s=cas_strict_sign(tail);
    if(!s && !contains_kind(tail,VAR)) return 0;
    E inf=signed_result(tail,s?s:2);
    for(int i=LEVELS-1;i>=0;i--) {
        E p=g->p[i];
        if(isint(p,0)) continue;
        int sign=cas_strict_sign(p);
        if(sign) { tail=sign<0?Z:inf; continue; }
        if(!contains_kind(p,VAR)) return 0;
        bool inv=op(p)==NEG;
        if(inv) p=left(p);
        tail=piece(node(inv?LT:GT,p,Z),inf,piece(node(inv?GT:LT,p,Z),Z,tail));
    }
    return tail;
}
E cas_power_log710(E f,E x,E at,int side) {
    if(!contains_kind(f,LOG) || !contains_kind(f,POW) || !cas_sum_parameters(f,x)) return 0;
    bool zero=isint(at,0);
    if(!zero && op(at)!=INF && !(op(at)==NEG && op(left(at))==INF)) return 0;
    Local loc={x,zero?-1:1,zero?(side?side:1):op(at)==INF?1:-1,100,false};
    Growth g;
    if(!product(&loc,f,&g) || !loc.log) return 0;
    E y=outcome(&g);
    if(y && zero && !side) {
        loc.side=-1;loc.work=100;
        if(!product(&loc,f,&g) || y!=outcome(&g)) return 0;
    }
    return y;
}
