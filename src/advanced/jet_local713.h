/* Translate exact polynomial coefficients to a common local scale. */
#include "jet_ratio713.h"
#define O integer(1)
#define Z integer(0)
enum { DEG=18 };

typedef struct {
    int d,m;
    int c[DEG+1];  /* coefficient of t^j in Q(p+t), times m */
} Local;

static bool translate(Local *q,E f,E x,E p)
{
    int d=polynomial_order(f,x);
    if(d<0 || d>DEG) return false;
    int space=scratch_mark();
    E *c=cas_dense_poly(f,x,&d);
    if(!isint(p,0)) {
        for(int i=1;i<=d;i++) {
            tick();
            for(int j=d-1;j>=i-1;j--) {
                c[j]=add(c[j],mul(p,c[j+1]));
                if(op(c[j])!=NUM) return false;
            }
        }
    }
    q->d=d; q->m=1;
    for(int j=0;j<=d;j++)
        if(!lcm(c[j],&q->m)) return false;
    for(int j=0;j<=d;j++) {
        int t=scaled(c[j],q->m);
        if(t<=-BASE || t>=BASE) return false;
        q->c[j]=t;
    }
    scratch_release(space);
    return true;
}

