/* Elementary inverses in the complex plane. Angles are already in
   radians here, including the input scaling in degree mode. */
#include "qfield.h"
extern E cas_exact_cx629(E);
extern bool cas_solve_value(E,CasRoot *);
extern E cas_inverse_angle727(int,E);
#define Z integer(0)
#define O integer(1)
#define I node(IMAG,0,0)
#define P cas_pi()
#define TWO integer(2)
#define PI_2 divide(P,TWO)

static bool value(E f,CasRoot *z) {
    return !contains_kind(f,VAR) && cas_solve_value(f,z) &&
           isfinite(z->x) && isfinite(z->y);
}
static E period_name(E raw,E x) {
    for(const char *p="knmjlhpqstuvwryzabcdfgox";*p;p++) {
        E t=var(*p);
        if(t!=x && !depends(raw,t) && lookup(*p)==t) return t;
    }
    return fail("Need free variable");
}
static E principal_log(E v,CasRoot a) {
    if(!a.x && !a.y) return fail("No solution");
    if(!a.y) {
        if(a.x<0) return add(unary(LOG,neg(v)),mul(P,I));
        return unary(LOG,v);
    }
    if(!a.x && (a.y==1 || a.y==-1) && (v==I || v==neg(I)))
        return mul(a.y<0?neg(PI_2):PI_2,I);
    return node(LOG,v,0);
}
/* Avoid folding ln(exp(t)) before checking the principal range.
   Keep an explicit phase on the negative real axis. */
E cas_csolve_log79(E v) {
    CasRoot a;
    if(isint(v,0) || (op(v)==REAL && !scalar(v))) return fail("Undefined logarithm");
    if(!value(v,&a)) return 0;
    if(!a.x && !a.y) return fail("Equation unresolved");
    if(op(v)==EXP) return node(LOG,v,0);
    return principal_log(v,a);
}
static E log_of(E v) {
    CasRoot a;
    return value(v,&a) && (a.x || a.y)?principal_log(v,a):0;
}

/* Only peel bijective operations here. With a reciprocal the new target
   must be nonzero. A zero multiplier may hide an undefined operand. */
static E isolate(E f,E x,E *rhs) {
    E y=*rhs;
    for(int i=0;i<64;i++) {
        int k=op(f);
        if(k==NEG) { f=left(f); y=neg(y); continue; }
        if(k<ADD || k>DIV) break;
        E a=left(f),b=right(f);
        bool l=depends(a,x),r=depends(b,x);
        if(l==r) return 0;
        E c=l?b:a;
        if(k==ADD) y=sub(y,c);
        else if(k==SUB) y=l?add(y,c):sub(c,y);
        else {
            CasRoot v;
            if(!value(c,&v) || (!v.x && !v.y)) return 0;
            if(k==MUL) y=divide(y,c);
            else if(l) y=mul(y,c);
            else {
                if(!value(y,&v)) return 0;
                if(!v.x && !v.y) return fail("No solution");
                y=divide(c,y);
            }
        }
        f=l?a:b;
    }
    *rhs=cas_exact_cx629(y);
    return f;
}

/* One or two representatives modulo period. Trigonometric and
   hyperbolic quadratics have a single family at a double root. */
static int families(int k,E v,CasRoot a,E *r,E *step) {
    bool zero=!a.x && !a.y;
    E ii=mul(P,I);
    *step=cas_scale(2,(k>=SIN && k<=TAN)?P:ii);
    if(k==EXP) { r[0]=principal_log(v,a); return 1; }
    if(zero) {
        *step=k>=SIN && k<=TAN?P:ii;
        r[0]=k==COS?PI_2:k==COSH?mul(I,PI_2):Z;
        return 1;
    }
    if(k==TAN || k==TANH) {
        bool trig=k==TAN;
        if((trig && !a.x && fabs(a.y)==1) || (!trig && !a.y && fabs(a.x)==1))
            return fail("No solution");
        *step=trig?P:ii;
        if(trig && !a.y && isint(v,a.x<0?-1:1)) {
            r[0]=mul(rat(a.x<0?-1:1,4),P);
            return 1;
        }
        E w=trig?mul(I,v):v;
        E h=log_of(cas_exact_cx629(divide(add(O,w),sub(O,w))));
        if(!h) return 0;
        r[0]=divide(h,trig?mul(TWO,I):TWO);
        return 1;
    }
    if(k==SIN || k==COS) {
        if(!a.y && (isint(v,1) || isint(v,-1))) {
            r[0]=k==SIN?(a.x<0?neg(PI_2):PI_2):(a.x<0?P:Z);
            return 1;
        }
        if(!a.y && fabs(a.x)>1) {
            E m=a.x<0?neg(v):v;
            E h=mul(I,unary(LOG,add(m,unary(SQRT,sub(power(m,TWO),O)))));
            E b=k==SIN?(a.x<0?neg(PI_2):PI_2):(a.x<0?P:Z);
            r[0]=sub(b,h); r[1]=add(b,h);
            return 2;
        }
        E s=cas_inverse_angle727(ASIN,v);
        if(!s && !a.y && fabs(a.x)<1) {
            E t=unary(ASIN,v);
            if(op(t)!=ASIN && !contains_kind(t,ASIN)) s=t;
        }
        if(!s) {
            E h=log_of(cas_exact_cx629(add(mul(I,v),unary(SQRT,sub(O,power(v,TWO))))));
            if(!h) return 0;
            s=mul(neg(I),h);
        }
        r[0]=k==SIN?s:sub(PI_2,s);
        r[1]=k==SIN?sub(P,s):neg(r[0]);
        return 2;
    }
    if(k==COSH && !a.y && fabs(a.x)==1) { r[0]=a.x<0?ii:Z; return 1; }
    if(k==SINH && !a.x && fabs(a.y)==1) {
        r[0]=mul(I,a.y<0?neg(PI_2):PI_2); return 1;
    }
    E h=log_of(cas_exact_cx629(add(v,unary(SQRT,
           k==SINH?add(power(v,TWO),O):sub(power(v,TWO),O)))));
    if(!h) return 0;
    r[0]=h;
    r[1]=k==SINH?sub(ii,h):neg(h);
    return 2;
}

/* Squaring sqrt(A)=B is reversible only for B in the range of
   the principal square root. Filter each root in the original plane. */
static E radical_pair(E a,E b,E x) {
    if(polynomial_order(a,x)<0 || polynomial_order(b,x)<0 ||
       cas_sum_parameters(a,x) || cas_sum_parameters(b,x)) return 0;
    E f=sub(a,power(b,TWO));
    if(polynomial_order(f,x)<1) return 0;
    E roots=cas_csolve79(f,x);
    if(op(roots)!=LIST) return 0;
    int n=0;
    E *r=scratch(length(roots)*sizeof(E));
    for(E p=roots;p;p=right(p)) {
        tick();
        E y=cas_exact_cx629(subst(b,x,left(p)));
        CasRoot w;
        if(!value(y,&w)) return 0;
        if(w.x && fabs(w.x)<1e-13*fabs(w.y)) return 0;
        if(w.x>0 || (!w.x && w.y>=0)) r[n++]=left(p);
    }
    return n?list(r,n):fail("No solution");
}

static E exp_value(E v) {
    if(op(v)==MUL && op(left(v))==NUM && op(right(v))==LOG)
        return power(left(right(v)),left(v));
    if(op(v)==ADD && right(v)==mul(P,I)) return neg(unary(EXP,left(v)));
    return unary(EXP,v);
}

extern E cas_mq_value79(E,E *);
extern E cas_frequency727(E,bool,E *);
/* Only attempt the optional rotation test on small quadratic surds.
   At most i, sqrt(2), sqrt(3) and one new square class are needed. */
static bool small(E v,int *roots,int d) {
    int k=op(v);
    if(k==NUM) return den(v)<=24 && num(v)>=-24 && num(v)<=24;
    if(k==IMAG) return true;
    if(d==0) return false;
    if(k==SQRT) return --*roots>=0 && small(left(v),roots,d-1);
    return ((k>=ADD && k<=DIV) || k==NEG) && small(left(v),roots,d-1) &&
           (k==NEG || small(right(v),roots,d-1));
}
/* Guess an angle, then certify both components in the exact field.
   For a scaled principal square root, compare squares and the half-plane. */
static E turn(E v,CasRoot z) {
    if(v==I || v==neg(I)) return mul(rat(v==I?1:-1,2),P);
    if(isint(v,1) || isint(v,-1)) return v==O?Z:P;
    int roots=1;
    if(fabs(z.x*z.x+z.y*z.y-1)>1e-12 || !small(v,&roots,6)) return 0;
    int saved=mark();
    int a=(int)round(atan2(z.y,z.x)*(12/3.14159265358979323846));
    E theta=mul(rat(a,12),P);
    E r=add(unary(COS,theta),mul(I,unary(SIN,theta)));
    E base,c=cas_frequency727(v,false,&base);
    if(c && op(base)==SQRT) {
        bool negative=a>6 || a<=-6;
        if(negative!=(num(c)<0)) { rewind_pool(saved); return 0; }
        v=mul(mul(c,c),left(base));
        r=node(POW,r,TWO);
    }
    if(isint(cas_mq_value79(node(SUB,v,r),NULL),0)) return retain_expr(saved,theta);
    rewind_pool(saved);
    return 0;
}

typedef struct {
    E x,atom,rate,shift,half;
    int order;
    bool mixed,circle;
    int pass;
} Wave;
extern E cas_csolve_poly79(E,E);

/* A rational function of one elementary image, or of a set of
   commensurate waves. Pass zero tries a single image. For several
   images first find the common rate, then build the Laurent equation.
   Preserve the original divisions for the polynomial pole filter. */
static E coordinate(Wave *s,E f) {
    tick();
    E x=s->x;
    if(!depends(f,x)) return f;
    int k=op(f);
    E a=left(f),b=right(f);
    if((k>=ADD && k<=EQ) && (k!=POW || (cas_exact_den(b)==1 && !isint(b,0)))) {
        E p=coordinate(s,a),q=b?coordinate(s,b):0;
        return !p || (b && !q)?0:node(k,p,q);
    }
    if(k==POW && !depends(a,x)) {
        E h=log_of(a);
        if(!h || isint(h,0)) return 0;
        a=mul(h,b); k=EXP;
    }
    bool circular=k>=SIN && k<=TAN;
    if(!circular && !(k>=SINH && k<=SQRT)) return 0;
    int deg=polynomial_order(a,x);
    if(deg<1 || deg>2) return 0;
    if(!s->pass && s->atom) {
        if(f!=s->atom) s->mixed=true;
        return x;
    }
    int d,mem=scratch_mark();
    E *c=cas_dense_poly(a,x,&d);
    if(d<1 || d>2) { scratch_release(mem); return 0; }
    E h=c[d],g=c[0],half=d==2?divide(c[1],cas_scale(2,h)):Z;
    scratch_release(mem);
    if(!s->pass) {
        s->order=d; s->half=half;
        s->atom=f; s->rate=h; s->shift=g; s->circle=circular;
        return x;
    }
    if(k==LOG || k==SQRT || d!=s->order || half!=s->half) return 0;
    /* Choose positive harmonics in the orientation of the first wave.
       In a circular chart the coordinate is exp(i*rate*x). */
    if(s->circle!=circular) {
        h=cas_exact_cx629(circular?mul(I,h):divide(h,I));
        g=cas_exact_cx629(circular?mul(I,g):divide(g,I));
    }
    E base,unit,a1=cas_frequency727(h,false,&base),b1=cas_frequency727(s->rate,false,&unit);
    E n=a1 && b1 && base==unit?divide(a1,b1):cas_exact_cx629(divide(h,s->rate));
    if(op(n)!=NUM || !num(n)) return 0;
    if(s->pass==1) {
        if(den(n)>1) {
            s->rate=divide(s->rate,integer(den(n)));
            s->shift=divide(s->shift,integer(den(n)));
        }
        return x;
    }
    if(den(n)!=1 || num(n)<-48 || num(n)>48) return 0;
    /* Include an affine translation in the generator itself.
       Exact repeated roots otherwise split when exp(b) is rounded. */
    g=sub(g,mul(n,s->shift));
    if(s->circle!=circular) g=cas_exact_cx629(circular?divide(g,I):mul(I,g));
    bool minus=num(n)<0;
    if(minus) { n=neg(n); g=neg(g); }
    E u=power(x,n);
    if(!isint(g,0)) {
        E w=circular?add(unary(COS,g),mul(I,unary(SIN,g))):unary(EXP,g);
        u=mul(w,u);
    }
    if(k==EXP) return minus?node(DIV,O,u):u;
    bool even=k==COS || k==COSH;
    E q=power(u,TWO);
    E r=binary(even?ADD:SUB,q,O);
    E t=k==TAN || k==TANH?add(q,O):cas_scale(2,u);
    if(circular && !even) t=mul(I,t);
    return node(DIV,minus && !even?neg(r):r,t);
}
static bool admissible(int k,CasRoot a) {
    double pi=3.14159265358979323846;
    if(k==LOG) return a.y>-pi && a.y<=pi;
    if(k==SQRT) return a.x>0 || (!a.x && a.y>=0);
    if(k==TAN) return a.x || fabs(a.y)!=1;
    if(k==TANH) return a.y || fabs(a.x)!=1;
    return k!=EXP || a.x || a.y;
}
static E branch(E base,E step,E slope,E label,bool circle) {
    E t=circle?cas_pi_turns(base):0;
    E unit=circle?cas_pi_turns(slope):0;
    if(unit && op(unit)==NUM && num(unit)) {
        E offset=t?t:divide(base,P);
        return add(divide(offset,unit),mul(divide(cas_pi_turns(step),unit),label));
    }
    if(t && op(t)==NUM) base=mul(t,P);
    return divide(add(base,mul(step,label)),slope);
}
static int invert(int k,E v,CasRoot a,E shift,E slope,E label,bool circle,E *r,unsigned *mask) {
    E step;
    int n;
    if(k==SQRT || k==LOG) {
        r[0]=k==LOG?exp_value(v):cas_exact_cx629(power(v,TWO));
        step=Z; n=1;
    } else {
        n=families(k,v,a,r,&step);
        if(!n) return 0;
        if(k==EXP) {
            E angle=turn(v,a);
            if(circle) {
                r[0]=angle?angle:mul(neg(I),r[0]);
                step=cas_scale(2,P);
            } else if(angle && a.y && a.x) r[0]=mul(angle,I);
        }
    }
    for(int i=0;i<n;i++) {
        if(mask && *mask!=~0u) {
            E t=cas_pi_turns(r[i]);
            if(op(t)!=NUM || 12%den(t)) *mask=~0u;
            else {
                int j=((num(t)%24+24)*(12/den(t)))%24;
                *mask|=1u<<j;
                if(step==P) *mask|=1u<<((j+12)%24);
            }
        }
        r[i]=branch(sub(r[i],shift),step,slope,label,circle);
    }
    return n;
}
E cas_csolve_wave727(E raw,E x) {
    if(cas_sum_parameters(raw,x)) return 0;
    if(op(raw)==EQ) {
        E a=left(raw),b=right(raw);
        if(op(a)==LOG && op(b)==LOG) {
            /* Injectivity on the principal branch. The common value
               zero is still a pole of both original logarithms. */
            if(polynomial_order(left(a),x)>0 && polynomial_order(left(b),x)>0)
                return cas_csolve_poly79(node(DIV,node(SUB,left(a),left(b)),left(a)),x);
        }
        if(op(a)==EXP && op(b)==EXP &&
           polynomial_order(left(a),x)>0 && polynomial_order(left(b),x)>0) {
            E t=sub(left(a),left(b));
            int d=polynomial_order(t,x);
            if(d==1 || d==2) {
                int mem=scratch_mark();
                cas_dense_poly(t,x,&d);
                scratch_release(mem);
                if(d) raw=node(EQ,node(EXP,t,0),O);
            }
        }
    }
    Wave s={.x=x};
    E y=coordinate(&s,raw);
    if(!y || !s.atom) return 0;
    int k=op(s.atom);
    if(s.mixed) {
        for(int j=1;j<=2;j++) {
            s.pass=j;
            y=coordinate(&s,raw);
            if(!y) return 0;
        }
        k=EXP;
    }
    if(k==POW) k=EXP;
    CasRoot a;
    if(!value(s.rate,&a) || (!a.x && !a.y) || !value(s.shift,&a)) return 0;
    if(s.order==2) s.shift=sub(s.shift,mul(s.rate,mul(s.half,s.half)));
    E roots=cas_csolve_poly79(y,x);
    if(op(roots)!=LIST) return 0;
    E label=k==SQRT || k==LOG?O:period_name(raw,x);
    E *out=scratch(2*s.order*length(roots)*sizeof(E));
    int count=0;
    unsigned mask=s.circle && s.order==1?0:~0u;
    for(E p=roots;p;p=right(p)) {
        E v=left(p);
        if(v==x) return fail("Infinite solutions");
        if(!value(v,&a)) return 0;
        if(!admissible(k,a)) continue;
        int n=invert(k,v,a,s.shift,s.rate,label,s.circle,out+count,&mask);
        if(!n) return 0;
        if(s.order==2) {
            /* The normalized phase is x^2+2*h*x. Keep both square
               roots even when a particular integer merges them. */
            E h=s.half;
            for(int i=0,end=n;i<end;i++) {
                E t=unary(SQRT,out[count+i]);
                out[count+i]=sub(neg(t),h);
                if(!isint(t,0)) out[count+n++]=sub(t,h);
            }
        }
        count+=n;
    }
    /* The complete mask is invariant under translation by a
       shorter period only when every translated branch exists. */
    if(mask!=~0u && mask) for(int d=1;d<=12;d++) {
        if(24%d) continue;
        if((((mask>>d)|(mask<<(24-d)))&0xffffffu)!=mask) continue;
        count=0;
        for(int j=0;j<d;j++) if(mask&(1u<<j)) {
            E off=sub(mul(rat(j,12),P),s.shift);
            out[count++]=branch(off,mul(rat(d,12),P),s.rate,label,true);
        }
        break;
    }
    return count?list(out,count):fail("No solution");
}

E cas_csolve_inverse79(E raw,E body,E x) {
    E lhs=body,v=Z;
    if(op(raw)!=EQ || isint(left(raw),0) || isint(right(raw),0)) {
        /* Cancel only entire, nonvanishing exponential factors. */
        E u=body;
        while(op(u)==MUL || op(u)==DIV) {
            E a=left(u),b=right(u);
            if(op(b)==EXP && polynomial_order(left(b),x)>=0) u=a;
            else if(op(u)==MUL && op(a)==EXP && polynomial_order(left(a),x)>=0) u=b;
            else break;
        }
        if(u!=body) return cas_csolve79(u,x);
    }
    if(op(raw)==EQ) {
        bool l=depends(left(raw),x),r=depends(right(raw),x);
        if(l && r) {
            E a=left(raw),b=right(raw);
            if(op(a)==SQRT && op(b)==SQRT)
                return cas_csolve79(node(EQ,left(a),left(b)),x);
            if(op(a)==SQRT) return radical_pair(left(a),b,x);
            if(op(b)==SQRT) return radical_pair(left(b),a,x);
        }
        if(l!=r) { lhs=l?left(raw):right(raw); v=l?right(raw):left(raw); }
    }
    E f=isolate(lhs,x,&v);
    if(!f) return 0;
    int k=op(f);
    E t=left(f);
    if(k==POW && !depends(t,x) && depends(right(f),x)) {
        E h=log_of(t);
        if(!h || isint(h,0)) return 0;
        t=mul(h,right(f));
        k=EXP;
    } else if(k==POW && right(f)==rat(1,2)) k=SQRT;
    if(k!=LOG && k!=SQRT && k!=EXP && !(k>=SIN && k<=TAN) && !(k>=SINH && k<=TANH))
        return 0;
    CasRoot a;
    if(!value(v,&a)) return 0;
    if(k==EXP && op(t)==LOG) {
        if(!a.x && !a.y) return fail("No solution");
        return cas_csolve79(node(EQ,left(t),v),x);
    }
    if(k==LOG || k==SQRT) {
        /* Principal logarithm has imaginary part in (-pi,pi].
           The square root includes the positive imaginary boundary. */
        if(!admissible(k,a))
            return fail("No solution");
        E b=k==LOG?exp_value(v):cas_exact_cx629(power(v,TWO));
        return cas_csolve79(node(EQ,t,b),x);
    }
    if(polynomial_order(t,x)!=1) return 0;
    int d;
    E *c=cas_dense_poly(t,x,&d);
    CasRoot coeff;
    if(d!=1 || !value(c[1],&coeff) || (!coeff.x && !coeff.y)) return 0;
    E r[2];
    int n=invert(k,v,a,c[0],c[1],period_name(raw,x),k>=SIN && k<=TAN,r,NULL);
    return n?list(r,n):0;
}
