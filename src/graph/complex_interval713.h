/* Rectangular complex enclosures for GrafEq. In this execution mode
   part[0] and part[1] enclose Re and Im. A nonzero width in Im is never
   interpreted as evidence of a real value. Each operand of a relation
   must pass the real-axis test separately. */
static bool ci_zero(Range a) { return a.lo==0 && a.hi==0; }
static Range ci_all(void) { return (Range){-INFINITY,INFINITY}; }
static Range ci_neg(Range a) { return (Range){-a.hi,-a.lo}; }
static Range ci_add(Range a,Range b) {
    if(ci_zero(b)) return a;
    if(ci_zero(a)) return b;
    return widen(a.lo+b.lo,a.hi+b.hi);
}
static Range ci_sub(Range a,Range b) { return ci_add(a,ci_neg(b)); }
static Range ci_join(Range a,Range b) {
    return (Range){smaller(a.lo,b.lo),larger(a.hi,b.hi)};
}
static Range ci_square(Range a) {
    a=absolute(a);
    return widen(a.lo*a.lo,a.hi*a.hi);
}
static Range ci_norm(Range x,Range y) {
    x=absolute(x); y=absolute(y);
    if(!y.hi) return x;
    if(!x.hi) return y;
    return widen(hypot(x.lo,y.lo),hypot(x.hi,y.hi));
}
static Range ci_real(Reg *z,int k,Range x,Trig *cache) {
    Reg t={.k=k};
    unary_range(&t,x,cache);
    z->cut|=t.cut;
    if(!t.n || t.part[0].lo==INFINITY || t.part[t.n-1].hi==-INFINITY) {
        z->n=0;return point(0);
    }
    if(!isfinite(t.part[0].lo) || !isfinite(t.part[t.n-1].hi)) z->cut=1;
    return t.n==1?t.part[0]:ci_join(t.part[0],t.part[1]);
}
static Range ci_ratio(Reg *z,Range x,Range y) {
    if(has_zero(y)) {
        if(ci_zero(y)) z->n=0;
        z->cut=1;
        return ci_zero(x)?point(0):ci_all();
    }
    return product(x,widen(1/y.hi,1/y.lo));
}
static Range ci_arg(Reg *z,Range x,Range y) {
    if(ci_zero(y) && x.lo>=0) return point(0);
    if(ci_zero(y) && x.hi<0) return point(pi);
    if((x.lo<0 && y.lo<0 && y.hi>=0) || (has_zero(x) && has_zero(y))) {
        z->cut=1;
        return (Range){-pi,pi};
    }
    double lo=pi,hi=-pi;
    for(int j=0;j<4;j++) {
        double v=j&1?y.lo:y.hi;
        double a=atan2(v?v:0.,j&2?x.lo:x.hi);
        lo=smaller(lo,a);hi=larger(hi,a);
    }
    return widen(lo,hi);
}
static Range ci_signed(Reg *z,Range v,Range y) {
    if(y.hi<0) return ci_neg(v);
    if(y.lo>=0) return v;
    z->cut=1;
    return (Range){-v.hi,v.hi};
}
static void ci_sqrt(Reg *z,Range x,Range y) {
    if(ci_zero(y)) {
        z->part[0]=widen(sqrt(larger(0,x.lo)),sqrt(larger(0,x.hi)));
        z->part[1]=widen(sqrt(larger(0,-x.hi)),sqrt(larger(0,-x.lo)));
        return;
    }
    Range t=ci_norm(x,y);
    for(int i=0;i<2;i++) {
        Range m=i?ci_sub(t,x):ci_add(t,x);
        m=widen(sqrt(larger(0,m.lo*.5)),sqrt(larger(0,m.hi*.5)));
        z->part[i]=i?ci_signed(z,m,y):m;
    }
}
static void ci_inverse(Reg *z,int k,Range x,Range y) {
    Range a=ci_add(x,point(1)),b=ci_sub(x,point(1));
    Range p=ci_norm(a,y),q=ci_norm(b,y);
    if(k==ATAN) {
        /* atan(z) = arg(1-|z|^2+2i Re z)/2
                   + i (log|z+i|-log|z-i|)/2. */
        Range t=ci_sub(point(1),ci_add(ci_square(x),ci_square(y)));
        Range v=ci_arg(z,t,ci_add(x,x));
        z->part[0]=product(v,point(.5));
        p=ci_real(z,LOG,ci_norm(x,ci_add(y,point(1))),NULL);
        q=ci_real(z,LOG,ci_norm(x,ci_sub(y,point(1))),NULL);
        z->part[1]=product(ci_sub(p,q),point(.5));
        return;
    }
    Range h=product(ci_add(p,q),point(.5));
    h.lo=larger(1,h.lo); h.hi=larger(1,h.hi);
    Range u=ci_ratio(z,x,h);
    u.lo=larger(-1,u.lo);u.hi=smaller(1,u.hi);
    z->part[0]=ci_real(z,k,u,NULL);
    double l=acosh(h.lo),r=acosh(h.hi);
    Range v=ci_signed(z,widen(l,r),y);
    z->part[1]=k==ACOS?ci_neg(v):v;
}
static void ci_unary(Reg *z,int k,Range x,Range y,Trig *cache) {
    Range *u=z->part,*v=u+1;
    if(k==NEG) { *u=ci_neg(x);*v=ci_neg(y);return; }
    if(k==CONJ_FN) { *u=x;*v=ci_neg(y);return; }
    if(k==RE_FN || k==IM_FN) { *u=k==RE_FN?x:y;return; }
    if(k==ABS) { *u=ci_norm(x,y);return; }
    if(k==SQRT) { ci_sqrt(z,x,y);return; }
    if(k==LOG) {
        *u=ci_real(z,LOG,ci_norm(x,y),cache);
        *v=ci_arg(z,x,y);
        return;
    }
    if(k==STEP || k==FACT) {
        if(!has_zero(y)) { z->n=0;return; }
        if(!ci_zero(y)) z->cut=1;
        *u=ci_real(z,k,x,cache);
        return;
    }
    if(ci_zero(y) && ((k!=ASIN && k!=ACOS) || (x.lo>=-1 && x.hi<=1))) {
        *u=ci_real(z,k,x,cache);return;
    }
    if(k>=ASIN && k<=ATAN) { ci_inverse(z,k,x,y);return; }
    if(k==EXP) {
        Range m=ci_real(z,EXP,x,cache);
        *u=product(m,ci_real(z,COS,y,cache));
        *v=product(m,ci_real(z,SIN,y,cache));
        return;
    }
    bool hyper=k==SINH || k==COSH || k==TANH;
    Range a=hyper?y:x,b=hyper?x:y;
    Range s=ci_real(z,SIN,a,cache),c=ci_real(z,COS,a,cache);
    Range h=ci_real(z,SINH,b,cache),d=ci_real(z,COSH,b,cache);
    if(k==TAN || k==TANH) {
        Range t=ci_add(ci_square(c),ci_square(h));
        *u=ci_ratio(z,product(s,c),t);
        *v=ci_ratio(z,product(h,d),t);
        if(hyper) { Range t=*u;*u=*v;*v=t; }
    } else if(k==SIN) { *u=product(s,d);*v=product(c,h); }
    else if(k==COS) { *u=product(c,d);*v=ci_neg(product(s,h)); }
    else if(k==SINH) { *u=product(c,h);*v=product(s,d); }
    else if(k==COSH) { *u=product(c,d);*v=product(s,h); }
    else z->n=0;
}
static void ci_mul(Range *a,Range x,Range y,Range u,Range v) {
    a[0]=ci_sub(product(x,u),product(y,v));
    a[1]=ci_add(product(x,v),product(y,u));
}
static void ci_pow(Reg *z,Reg *a,Reg *b,Trig *cache) {
    Range x=a->part[0],y=a->part[1],u=b->part[0],v=b->part[1];
    if(ci_zero(v) && u.lo==u.hi && u.lo==.5) { ci_sqrt(z,x,y);return; }
    if(ci_zero(v) && ci_zero(y) && (x.lo>=0 || b->parity==ODD || b->parity==EVEN)) {
        Reg t={.c=b->parity};
        exponent(&t,x,u);
        z->n=t.n>0;z->cut|=t.cut;
        if(t.n) z->part[0]=t.n==1?t.part[0]:ci_join(t.part[0],t.part[1]);
        return;
    }
    if(ci_zero(v) && u.lo==u.hi && fabs(u.lo)<32768 && floor(u.lo)==u.lo) {
        int n=(int)fabs(u.lo);
        if(!n && has_zero(x) && has_zero(y)) {
            z->cut=1;
            if(ci_zero(x) && ci_zero(y)) z->n=0;
        }
        z->part[0]=point(1);
        Range w[2]={x,y};
        while(n) {
            if(n&1) ci_mul(z->part,z->part[0],z->part[1],w[0],w[1]);
            n>>=1;
            if(n) ci_mul(w,w[0],w[1],w[0],w[1]);
        }
        if(u.lo<0) {
            Range d=ci_add(ci_square(z->part[0]),ci_square(z->part[1]));
            z->part[0]=ci_ratio(z,z->part[0],d);
            z->part[1]=ci_ratio(z,ci_neg(z->part[1]),d);
        }
        return;
    }
    if(has_zero(x) && has_zero(y)) {
        z->cut=1;
        if(ci_zero(x) && ci_zero(y)) {
            if(u.hi<=0 || !has_zero(v)) z->n=0;
            return;
        }
    }
    Range m=ci_real(z,LOG,ci_norm(x,y),cache),t=ci_arg(z,x,y);
    Range r[2];
    ci_mul(r,u,v,m,t);
    ci_unary(z,EXP,r[0],r[1],cache);
    if(has_zero(x) && has_zero(y) && u.hi>0 && has_zero(v)) {
        z->part[0]=ci_join(z->part[0],point(0));
        z->part[1]=ci_join(z->part[1],point(0));
    }
}

/* Exact structural correlation. A conjugate product is a real norm
   even on a box where independent interval products would overlap zero. */
static bool ci_opposite(Reg *r,Reg *a,Reg *b) {
    if((a->k==NEG && r+a->a==b) || (b->k==NEG && r+b->a==a)) return true;
    return a->k==FIXED && b->k==FIXED && a->n && b->n &&
           a->part[0].lo==-b->part[0].lo && a->part[1].lo==-b->part[1].lo;
}
static bool ci_pair(Reg *r,Reg *a,Reg *b) {
    /* Entire functions and the two tangents commute with conjugation
       wherever defined. Their arguments need not be real. */
    if(a->k==b->k && ((a->k>=SIN && a->k<=TAN) || (a->k>=SINH && a->k<=EXP))) {
        a=r+a->a;b=r+b->a;
    }
    if(ci_zero(a->part[0]) && ci_zero(b->part[0])) {
        if(ci_opposite(r,a,b)) return true;
        if(a->k==MUL && b->k==MUL && ((a->b==b->b && ci_opposite(r,r+a->a,r+b->a)) ||
           (a->a==b->a && ci_opposite(r,r+a->b,r+b->b)))) return true;
    }
    if((a->k==CONJ_FN && r+a->a==b) || (b->k==CONJ_FN && r+b->a==a)) return true;
    if(a->k==SUB) { Reg *t=a;a=b;b=t; }
    if(a->k==ADD && b->k==SUB && a->a==b->a && a->b==b->b &&
       ci_zero(r[a->a].part[1]) && ci_zero(r[a->b].part[0])) return true;
    return false;
}
/* cos(i*z)=cosh(z) and cosh(i*z)=cos(z). Do not let two
   independent enclosures erase their exact cancellation. */
static bool ci_cosine(Reg *r,Reg *a,Reg *b) {
    if(!((a->k==COS && b->k==COSH) || (a->k==COSH && b->k==COS))) return false;
    Reg *u=r+a->a;
    if(u->k!=MUL) return false;
    Reg *c=u->a==b->a?r+u->b:u->b==b->a?r+u->a:NULL;
    return c && c->k==FIXED && c->n && ci_zero(c->part[0]) &&
           c->part[1].lo==c->part[1].hi && fabs(c->part[1].lo)==1;
}
static void ci_eval(Reg *r,Reg *z,Range x,Range y,Trig *cache) {
    int k=z->k;
    if(k==FIXED) return;
    z->cut=0;z->n=1;
    z->part[0]=z->part[1]=point(0);
    if(k==GX || k==GY) { z->part[0]=k==GX?x:y;return; }
    Reg *a=r+z->a,*b=r+z->b;
    Range *v=z->part;
    if(!a->n) { z->n=0;return; }
    z->cut=a->cut;
    Range l=a->part[0],m=a->part[1];
    if(k==PROJECT) {
        if(!b->n) { z->n=0;return; }
        v[0]=b->part[0];v[1]=b->part[1];
        return;
    }
    if(k==PIECE) {
        if(!has_zero(m)) { z->n=0;return; }
        if(!ci_zero(m)) z->cut=1;
        bool yes=!ci_zero(l),no=has_zero(l);
        if(yes && no) z->cut=1;
        z->n=0;
        for(int i=0;i<2;i++) {
            Reg *arm=i?r+z->c:b;
            if(!(i?no:yes) || !arm->n) continue;
            for(int j=0;j<2;j++)
                v[j]=z->n?ci_join(v[j],arm->part[j]):arm->part[j];
            z->cut|=arm->cut;z->n=1;
        }
        return;
    }
    if(k==SQUARE) {
        v[0]=ci_sub(ci_square(l),ci_square(m));
        v[1]=product(product(l,m),point(2));
    } else if(k==NEG || (k>=SIN && !extremum(k))) {
        ci_unary(z,k,l,m,cache);
    } else {
        if(!b->n) { z->n=0;return; }
        z->cut|=b->cut;
        Range u=b->part[0],w=b->part[1];
        if(k==ADD || k==SUB) {
            if(k==SUB && (a==b || ci_cosine(r,a,b) || ci_cosine(r,b,a))) return;
            v[0]=k==ADD?ci_add(l,u):ci_sub(l,u);
            v[1]=k==ADD?ci_add(m,w):ci_sub(m,w);
            if(k==ADD && ci_pair(r,a,b)) v[1]=point(0);
        } else if(k==MUL) {
            if(ci_pair(r,a,b)) v[0]=ci_add(ci_square(l),ci_square(m));
            else ci_mul(v,l,m,u,w);
        } else if(k==DIV) {
            if(ci_zero(u) && ci_zero(w)) { z->n=0;return; }
            if(a==b) {
                if(has_zero(u) && has_zero(w)) z->cut=1;
                v[0]=point(1);
            } else if(ci_zero(w)) {
                v[0]=ci_ratio(z,l,u);v[1]=ci_ratio(z,m,u);
            } else if(ci_zero(u)) {
                v[0]=ci_ratio(z,m,w);v[1]=ci_ratio(z,ci_neg(l),w);
            } else {
                Range d=ci_add(ci_square(u),ci_square(w));
                ci_mul(v,l,m,u,ci_neg(w));
                for(int i=0;i<2;i++) v[i]=ci_ratio(z,v[i],d);
            }
        } else if(k==POW) ci_pow(z,a,b,cache);
        else {
            if(!has_zero(m) || !has_zero(w)) { z->n=0;return; }
            if(!ci_zero(m) || !ci_zero(w)) z->cut=1;
            if(extremum(k)) {
                v[0]=k==MIN_FN?(Range){smaller(l.lo,u.lo),smaller(l.hi,u.hi)}:
                               (Range){larger(l.lo,u.lo),larger(l.hi,u.hi)};
            } else {
                int t=compare(k,l,u);
                if(t==MAYBE) { v[0]=(Range){0,1};z->cut=1; }
                else v[0]=point(t);
            }
        }
    }
    for(int j=0;j<2;j++) {
        if(v[j].lo==INFINITY || v[j].hi==-INFINITY) z->n=0;
        if(!isfinite(v[j].lo) || !isfinite(v[j].hi)) z->cut=1;
    }
    for(int j=0;j<2;j++) if(isnan(v[j].lo) || isnan(v[j].hi) || v[j].lo>v[j].hi) {
        v[j]=ci_all();z->cut=1;
    }
}

/* A direct real comparison sqrt(x)=y needs no complex work: a
   negative x cannot solve it. Only retain complex intermediates where
   a later operation may restore reality. Keep distance and rational
   real-power optimizations on their original paths. */
static bool ci_positive(E f,int d) {
    if(!d) return false;
    int k=op(f);
    if(k==NUM || k==REAL || k==WIDE) return scalar(f)>=0;
    if(k==PI || k==EULER || k==ABS || k==EXP || k==COSH) return true;
    if(k==MUL && left(f)==right(f)) return true;
    if(k==POW && cas_exact_den(right(f))==1 && !(num(right(f))%2)) return true;
    return (k==ADD || k==MUL || k==DIV) &&
           ci_positive(left(f),d-1) && ci_positive(right(f),d-1);
}
enum { CI_REAL,CI_MAY,CI_FULL };
static int ci_kind(E f) {
    int k=op(f);
    if(k==IMAG || k==RE_FN || k==IM_FN || k==CONJ_FN) return CI_FULL;
    if(k<ADD) return CI_REAL;
    E a=left(f),b=right(f);
    int l=ci_kind(a);
    if(l==CI_FULL) return CI_FULL;
    int r=b?ci_kind(b):0;
    if(r==CI_FULL) return CI_FULL;
    if(k==PAIR || k==PIECE || k==NEG) return l|r;
    if((k>=EQ && k<=NE) || extremum(k) || k==FACT || k==STEP) return CI_REAL;
    if(k>=ADD && k<=DIV) {
        if(l && r) return CI_FULL;
        if((k==MUL || k==DIV) && r && op(a)!=NUM) return CI_FULL;
        if(k==MUL && l && op(b)!=NUM) return CI_FULL;
        return l|r;
    }
    if(l || r) return CI_FULL;
    if(k==POW && !(cas_exact_den(b)%2) && !ci_positive(a,10)) return CI_MAY;
    if((k==SQRT || k==LOG) && !ci_positive(a,10)) return CI_MAY;
    return k==ASIN || k==ACOS?CI_MAY:CI_REAL;
}
static bool ci_needed(E f) {
    return f && graph_needs_complex713(f) && ci_kind(f)==CI_FULL;
}

static E ci_flat(E f) {
    int k=op(f);
    E a=left(f);
    if((k==SIN && op(a)==ASIN) || (k==COS && op(a)==ACOS) ||
       (op(a)==SQRT && ((k==POW && isint(right(f),2)) || (k==MUL && a==right(f)))))
        return left(a);
    return f;
}

static bool ci_values(Program *p,double x,double y,CasRoot out[2]) {
    const Graph *g=p->mixed;
    out[1]=(CasRoot){0,0};
    return graph_complex713(p->lhs,g->u,g->v,x,y,out) &&
           (!p->rhs || graph_complex713(p->rhs,g->u,g->v,x,y,out+1));
}
static bool ci_inside(Program *p,double x,double y) {
    if(p->clip) {
        double u=x*cos(y),v=x*sin(y);
        Range a=p->clip[0],b=p->clip[1];
        if(u<a.lo || u>a.hi || v<b.lo || v>b.hi) return false;
    }
    return true;
}
static bool ci_match(Program *p,const CasRoot z[2],double x,double y) {
    return ci_inside(p,x,y) && !z[0].y && !z[1].y &&
           compare(p->relation,point(z[0].x),point(z[1].x))==IN;
}
/* At a real-only locus there can be two or three simultaneous scalar
   constraints, e.g. X+iY=1 and iX=iY. A least-squares iteration proposes
   points only. Never promote a small imaginary residual to zero. */
static __attribute__((noinline)) bool ci_find(Program *p,Range x,Range y,double u,double v) {
    if(!p->mixed) return false;
    for(int n=0;n<7;n++) {
        CasRoot z[2],a[2],b[2];
        if(!ci_values(p,u,v,z)) return false;
        if(ci_match(p,z,u,v)) return true;
        double h=(x.hi-x.lo)*0x1p-12,k=(y.hi-y.lo)*0x1p-12;
        if(u+h>x.hi) h=-h;
        if(v+k>y.hi) k=-k;
        if(h && !ci_values(p,u+h,v,a)) h=0;
        if(k && !ci_values(p,u,v+k,b)) k=0;
        if(!h && !k) return false;
        double xx=0,xy=0,yy=0,g=0,j=0;
        for(int i=0;i<(p->relation==EQ?3:2);i++) {
            double w=i<2?z[i].y:z[0].x-z[1].x;
            double r=h?((i<2?a[i].y:a[0].x-a[1].x)-w)/h:0;
            double s=k?((i<2?b[i].y:b[0].x-b[1].x)-w)/k:0;
            xx+=r*r;xy+=r*s;yy+=s*s;
            g+=w*r;j+=w*s;
        }
        double det=xx*yy-xy*xy,du=0,dv=0;
        if(det>0x1p-38*xx*yy) {
            du=(j*xy-g*yy)/det;dv=(g*xy-j*xx)/det;
        } else if(xx>=yy && xx) du=-g/xx;
        else if(yy) dv=-j/yy;
        else return false;
        double nu=fmax(x.lo,fmin(x.hi,u+du)),nv=fmax(y.lo,fmin(y.hi,v+dv));
        if(nu==u && nv==v) return false;
        u=nu;v=nv;
    }
    return false;
}
static int ci_probe(Program *p,Range x,Range y,bool pixel) {
    Reg *r=p->r,*z=r+p->count,*a=r+z->a,*b=r+z->b;
    if(x.lo==x.hi && y.lo==y.hi) {
        CasRoot t[2];
        if(!ci_inside(p,x.lo,y.lo) || !ci_values(p,x.lo,y.lo,t) || t[0].y || t[1].y) return OUT;
        if(ci_match(p,t,x.lo,y.lo)) return IN;
        return p->relation==EQ?(t[0].x<t[1].x?NEGATIVE:POSITIVE):OUT;
    }
    for(int i=1;i<=p->count;i++) ci_eval(r,&r[i],x,y,p->cache);
    if(!z->n || !has_zero(a->part[1]) || !has_zero(b->part[1])) return OUT;
    /* exp(w) cannot vanish. Its composition with ln retains the
       hole at the origin even when the range projects onto w. */
    if(p->relation==EQ) for(int j=0;j<2;j++) {
        Reg *t=j?a:b,*s=j?b:a;
        if((t->k==EXP || (t->k==PROJECT && r[t->a].k==LOG)) &&
           ci_zero(s->part[0]) && ci_zero(s->part[1])) return OUT;
    }
    /* A complex factor with nonvanishing imaginary part times a
       real factor can meet the real axis only at zero. Even if an
       interval contains both signs it cannot meet a strict test. */
    for(int j=0;j<2;j++) {
        Reg *term=j?b:a,*other=j?a:b;
        if(term->k!=MUL || !ci_zero(other->part[1])) continue;
        Reg *u=r+term->a,*v=r+term->b;
        if(!ci_zero(u->part[1])) { Reg *h=u;u=v;v=h; }
        if(!ci_zero(u->part[1]) || has_zero(v->part[1])) continue;
        if(compare(p->relation,j?other->part[0]:point(0),j?point(0):other->part[0])==OUT)
            return OUT;
    }
    Range t=z->part[0];
    int state=compare(p->relation,t,point(0));
    bool partial=z->cut || !ci_zero(a->part[1]) || !ci_zero(b->part[1]);
    if(state==OUT) {
        if(!partial && p->relation==EQ) return t.hi<0?NEGATIVE:POSITIVE;
        return OUT;
    }
    if(!partial) return state;
    /* The real relation already holds throughout this continuous box.
       For a *single* remaining imaginary constraint use the IVT, never
       for two unrelated constraints, nor across a branch cut. */
    if(pixel && !z->cut && state==IN && (a==b || ci_zero(a->part[1]) || ci_zero(b->part[1]))) {
        int sign=0;
        for(int i=0;i<4;i++) {
            CasRoot q[2];
            if(!ci_values(p,i&1?x.hi:x.lo,i&2?y.hi:y.lo,q)) continue;
            double h=q[ci_zero(a->part[1])?1:0].y;
            if(ci_match(p,q,i&1?x.hi:x.lo,i&2?y.hi:y.lo)) return IN;
            if(h>0) sign|=1;
            if(h<0) sign|=2;
            if(sign==3 && !p->clip) return IN;
        }
    }
    return CUT;
}

/* A real factor can cross zero at the same pixel as the imaginary
   part of its cofactor. Split at the known wave zero before trying
   the IVT on the cofactor alone. Opposite strict signs on the closure
   also witness opposite signs in the open half by continuity. */
static __attribute__((noinline)) int ci_split(Program *p,Range x,Range y) {
    Reg *r=p->r,*z=r+p->count,*a=r+z->a,*b=r+z->b;
    int rel=p->relation;
    if(b->k==MUL) { Reg *h=a;a=b;b=h;rel=reverse_order(rel); }
    if(z->cut || a->k!=MUL || !ci_zero(b->part[0]) || !ci_zero(b->part[1])) return CUT;
    Reg *u=r+a->a,*v=r+a->b;
    if(!ci_zero(u->part[1])) { Reg *h=u;u=v;v=h; }
    if(!ci_zero(u->part[1]) || u->k!=SIN || !has_zero(u->part[0]) ||
       has_zero(v->part[0]) || !has_zero(v->part[1])) return CUT;
    Reg *arg=r+u->a;
    int direction=1;
    if(arg->k==NEG) { arg=r+arg->a;direction=-1; }
    if(arg->k!=GX && arg->k!=GY) return CUT;
    Range t=arg->k==GX?x:y;
    if(t.hi-t.lo>pi/2 || fabs(t.lo)>1.e7) return CUT;
    double h=ceil(t.lo/pi)*pi;
    if(h<t.lo || h>t.hi) return CUT;
    if(compare(rel,point(0),point(0))==IN) return IN;
    int sign=v->part[0].lo>0?1:-1;
    bool possible=false;
    for(int i=0;i<2;i++) {
        Range s=i?(Range){h,t.hi}:(Range){t.lo,h};
        if(s.lo==s.hi || compare(rel,point(direction*sign*sin((s.lo+s.hi)/2)),point(0))==OUT)
            continue;
        Range l=arg->k==GX?s:x,m=arg->k==GY?s:y;
        for(Reg *j=r+1;j<=v;j++) ci_eval(r,j,l,m,p->cache);
        if(!has_zero(v->part[1])) continue;
        possible=true;
        int flags=0;
        for(int c=0;c<4;c++) {
            Range u=point(c&1?l.hi:l.lo),w=point(c&2?m.hi:m.lo);
            for(Reg *j=r+1;j<=v;j++) ci_eval(r,j,u,w,p->cache);
            if(v->part[1].hi<0) flags|=1;
            if(v->part[1].lo>0) flags|=2;
        }
        if(flags==3) return IN;
    }
    return possible?CUT:OUT;
}

