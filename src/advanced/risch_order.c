/* Local orders for real products at a change of sign.  A cut is a
   simple root of the polynomial D.  For r in Q(x) count powers of D
   exactly and certify that the remaining numerator and denominator
   are units.  The signs below are two-sided signs of *nonzero limits*
   only.  A missing sign can never justify cancellation in a sum. */
#include "qfield.h"

typedef struct { E x,h,u; QPoly d; QFrac r; } Local;
extern int risch_cut_compare(E,E);

/* D need not be irreducible for an isolated real root.  Require a
   coprime residual even if one of its other roots is irrelevant. */
static int split(Local *s,QPoly *p,int *sign) {
    if(qp_zero(p)) return -1;
    int n=0;
    while(p->d>=s->d.d) {
        tick();
        QPoly t=*p;
        if(!qp_divrem(&t,&s->d,p)) return -1;
        if(!qp_zero(&t)) { *p=t;break; }
        n++;
    }
    *sign=0;
    if(!p->d) *sign=num(p->c[0])<0?-1:1;
    else {
        QPoly g;
        if(!qp_gcd(&g,&s->d,p) || g.d) return -1;
        if(p->d==1) {
            E c=sub(divide(neg(p->c[0]),p->c[1]),s->h);
            int j=op(c)==NUM?risch_cut_compare(s->u,c):2;
            if(j!=2) *sign=num(p->c[1])<0?-j:j;
        }
    }
    return n;
}

static E order(Local *s,E f,int *sign) {
    tick();
    int k=op(f),a=0,b=0;
    *sign=0;
    if(k==PI || k==EULER) { *sign=1;return integer(0); }
    if(qf_read(f,s->x,&s->r)) {
        int m=split(s,&s->r.p,&a),n=split(s,&s->r.q,&b);
        if(m<0 || n<0) return 0;
        if(!m && !n) *sign=a*b;
        return integer(m-n);
    }
    E l=left(f),r=right(f);
    if(k==EXP || k==COSH) {
        if(polynomial_order(l,s->x)<0 || !qf_read(l,s->x,&s->r) || s->r.q.d) return 0;
        *sign=1;return integer(0);
    }
    if(k!=ABS && k!=SQRT && (k<ADD || k>NEG)) return 0;
    E u=order(s,l,&a);
    if(!u) return 0;
    if(k==ABS || k==NEG) {
        *sign=k==NEG?-a:isint(u,0);
        return u;
    }
    if(k==SQRT || k==POW) {
        E e=k==SQRT?rat(1,2):r;
        if(op(e)!=NUM || !num(e)) return 0;
        if(isint(u,0)) {
            if(!(den(e)%2) && a<0) return 0;
            *sign=!(den(e)%2) || !(num(e)%2)?1:a;
        }
        u=mul(u,e);
        return op(u)==NUM?u:0;
    }
    E v=order(s,r,&b);
    if(!v) return 0;
    if(k==ADD || k==SUB) {
        /* Unequal orders cannot cancel. At equal order zero require
           known, matching signs of both summands on every branch. */
        if(k==SUB) b=-b;
        int cmp=risch_cut_compare(u,v);
        if(cmp==2 || (!cmp && (!a || a!=b))) return 0;
        *sign=cmp>0?b:a;
        return cmp>0?v:u;
    }
    *sign=a*b;
    u=k==DIV?sub(u,v):add(u,v);
    return op(u)==NUM?u:0;
}

bool cas_cut_pole(E f,E x,E h,E u) {
    int pos=mark(),mem=scratch_mark(),sign;
    Local *s=scratch_try(sizeof *s);
    bool pole=false;
    if(!s) return false;
    s->x=x;s->h=h;s->u=u;
    if(op(u)==NUM) {
        E v=add(h,u);
        if(op(v)!=NUM) goto done;
        s->d=(QPoly){1,{neg(v),integer(1)}};
    } else if(op(u)==ALG_ROOT && isint(h,0)) {
        s->d.d=-1;
        for(E p=left(u);p;p=right(p)) {
            if(s->d.d>=ROOT_DEG || op(left(p))!=NUM) goto done;
            s->d.c[++s->d.d]=left(p);
        }
        if(s->d.d<1) goto done;
    } else {
        E d=cas_cut_square(u,&sign);
        if(!d) goto done;
        E v=sub(mul(h,h),d),b=cas_scale(-2,h);
        if(op(v)!=NUM || op(b)!=NUM) goto done;
        s->d=(QPoly){2,{v,b,integer(1)}};
    }
    E t=order(s,f,&sign);
    pole=t && num(t)<=-den(t);
done:
    cas_rewind(mem,pos);
    return pole;
}

