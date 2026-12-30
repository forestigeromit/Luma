/* Opposite weights on a real conic. For t=R+sS, c=R-sS, h=t*c,
       R^2 = S^2 + h,  S=kx+b:  (R/(sk)) D log(t) = 1,
       R^2 = kx+a, S^2 = kx+b:  (2RS/(sk)) D log(t) = 1.
   Keep t and c as separate coordinates instead of dividing by t.
   Their weights are +1 and -1 even on a collapsed sheet with h=0.
   A polynomial differential with a log-power twist then separates
   into scalar constant-coefficient equations in log(t). */
#include "qfield.h"

typedef struct {
    E x,t,c,h,r,s,k,mid,up,down,p,axis;
    int nr,ns,logs;
} Chart;
static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static E two(void) { return integer(2); }
static bool whole(E v) { return cas_exact_den(v)==1; }

static bool chart(Chart *u,E t) {
    int kind=op(t);
    if(kind!=ADD && kind!=SUB) return false;
    E x=u->x,r=left(t),v=right(t),sign=integer(kind==ADD?1:-1);
    if(op(r)!=SQRT && op(v)==SQRT && kind==ADD) { E e=r; r=v; v=e; }
    if(op(r)!=SQRT) return false;
    bool pair=op(v)==SQRT;
    E a=left(r),b=pair?left(v):v;
    int m=polynomial_order(b,x),n=pair?m:2*(m>15?0:m);
    if(m<1 || m>15 || polynomial_order(a,x)!=n) return false;
    /* For a higher-degree coordinate U=P(x), first check that the
       residual R^2-S^2 is constant, then descend the full weight
       through U. Neither substitution may leave arbitrary x terms. */
    E *A=cas_dense_poly(a,x,&n),*B=cas_dense_poly(b,x,&m);
    if(m<=0 || n!=(pair?m:2*m)) return false;
    E k=m>1?one():B[1],h;
    if(!cas_strict_sign(k)) return false;
    if(m>1) {
        int d;
        cas_dense_poly(sub(a,pair?b:power(b,two())),x,&d);
        if(d) return false;
        u->axis=pair?sub(b,B[0]):b;
    }
    if(pair) {
        if(m==1 && A[1]!=k) return false;
        u->s=v;
        h=sub(A[0],B[0]);
        u->mid=divide(neg(add(A[0],B[0])),mul(two(),k));
        u->up=u->down=divide(rat(1,4),k);
        k=divide(k,two());
    } else {
        if(m==1 && (A[2]!=mul(k,k) || A[1]!=mul(two(),mul(k,B[0])))) return false;
        h=sub(A[0],power(B[0],two()));
        u->mid=m>1?z():divide(neg(B[0]),k);
        u->up=divide(sign,mul(two(),k));
        u->down=neg(u->up);
    }
    u->k=mul(sign,k);
    u->t=t; u->c=sign==one()?sub(r,v):add(r,v);
    u->h=h; u->r=r;
    return true;
}

/* Look only in multiplicative factors, never promote a nested power
   across a square root. */
static bool locate(Chart *u,E f,int depth) {
    if(!depth) return false;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==NEG) return locate(u,a,depth-1);
    if(k==MUL || k==DIV) return locate(u,a,depth-1) || locate(u,b,depth-1);
    if(k==POW && op(a)==LOG) a=left(a);
    return (k==POW || k==SQRT || k==LOG) && chart(u,a);
}

static E strip(Chart *u,E f,int dir,int depth) {
    if(!depth) return 0;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==NEG || k==MUL || k==DIV) {
        E p=strip(u,a,dir,depth-1);
        if(!p) return 0;
        if(k==NEG) return neg(p);
        E q=strip(u,b,k==DIV?-dir:dir,depth-1);
        return !q || (k==DIV && depends(q,u->x))?0:binary(k,p,q);
    }
    E base=k==POW || k==SQRT?a:f;
    E e=k==POW?b:k==SQRT?rat(1,2):one();
    if(base==u->t) {
        if(u->p || depends(e,u->x)) return 0;
        u->p=dir<0?neg(e):e;
        return one();
    }
    bool log=op(base)==LOG && left(base)==u->t;
    if(f==u->r || f==u->s) { base=f; e=one(); }
    if(base==u->r || base==u->s || log) {
        if(!whole(e) || num(e)<-31 || num(e)>31) return 0;
        int d=dir*num(e);
        if(log) {
            if(d<0 || d>12-u->logs) return 0;
            u->logs+=d;
        } else if(base==u->r) u->nr+=d;
        else u->ns+=d;
        return one();
    }
    return f;
}

/* Multiply in C[t,c]/(tc-h); indices below zero encode powers of c. */
static void step(E *p,E *q,int n,int d,E up,E mid,E down,E h) {
    E hh=d==2?mul(h,h):h;
    for(int j=-n-d;j<=n+d;j++) q[j]=z();
    for(int j=-n;j<=n;j++) if(!isint(p[j],0)) {
        tick();
        E a=mul(up,p[j]),b=mul(down,p[j]);
        if(j<0) a=mul(a,j<=-d?hh:h);
        if(j>0) b=mul(b,j>=d?hh:h);
        q[j+d]=add(q[j+d],a);
        q[j]=cas_add_mul(q[j],mid,p[j]);
        q[j-d]=add(q[j-d],b);
    }
    memcpy(p-n-d,q-n-d,(2*(n+d)+1)*sizeof(E));
}
static E moment(Chart *u,E a) {
    int m=u->logs;
    E w=0;
    if(m) w=unary(LOG,u->t);
    else if(op(a)!=NUM || isint(a,0)) {
        w=cas_log_abs(u->t);
        if(!cas_strict_sign(u->h))
            w=piece(node(EQ,u->t,z()),neg(cas_log_abs(u->c)),w);
    }
    E v=0;
    if(w) v=divide(cas_pow_int(w,m+1),integer(m+1));
    if(isint(a,0)) return v;
    E p=divide(one(),a);
    for(int i=1;i<=m;i++) p=divide(sub(cas_pow_int(w,i),cas_scale(i,p)),a);
    return op(a)==NUM?p:piece(node(EQ,a,z()),v,p);
}
E risch_conic610(E f,E x) {
    Chart u={.x=x,.nr=1};
    if(!locate(&u,f,24) || contains_kind(f,REAL)) return 0;
    if(u.s) u.ns=1;
    E g=strip(&u,f,1,24);
    if(!g || u.nr<0 || u.ns<0) return 0;
    if(!u.p) u.p=z();
    /* In the difference of two nonnegative square roots the sign
       of t equals the sign of h. Do not admit a logarithm or even
       root on an empty real interval. */
    extern bool risch_irrational69(E);
    if(u.s && op(u.t)==SUB && cas_strict_sign(u.h)<0 &&
       (u.logs || (op(u.p)==NUM && den(u.p)%2==0) || risch_irrational69(u.p)))
        return fail("No real interval");
    if(u.axis) {
        E t=var('%'),scale;
        if(t==x || depends(f,t)) return 0;
        g=cas_pull_factor(g,x,u.axis,t,&scale,NULL);
        if(!g || depends(g,x)) return 0;
        x=t;
        g=mul(g,scale);
    }
    int n=polynomial_order(g,x),d=u.s?2:1;
    if(n<0 || n>31 || d*n+u.nr+u.ns>31) return 0;
    int r=d*n+u.nr+u.ns;
    E *p=scratch_try((4*r+2)*sizeof(E));
    if(!p) return 0;
    p+=r;
    E *q=p+2*r+1,*P=cas_dense_poly(g,x,&n);
    p[0]=P[n]; r=0;
    while(n) {
        step(p,q,r,d,u.up,u.mid,u.down,u.h);
        p[0]=add(p[0],P[--n]);
        r+=d;
    }
    E half=rat(1,2);
    for(int j=0;j<u.nr+u.ns;j++) {
        E a=half,b=half;
        if(j>=u.nr) {
            if(op(u.t)==SUB) a=neg(a);
            else b=neg(b);
        }
        step(p,q,r++,1,a,z(),b,u.h);
    }
    E out=z();
    for(int j=-r;j<=r;j++) if(!isint(p[j],0)) {
        E b=power(j<0?u.c:u.t,integer(j<0?-j:j));
        E m=moment(&u,add(u.p,integer(j)));
        out=cas_add_mul(out,mul(p[j],b),m);
    }
    out=divide(mul(power(u.t,u.p),out),u.k);
    return contains_kind(out,REAL)?0:out;
}

