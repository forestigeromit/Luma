/* Real primitives on a single affine trigonometric phase.  Keep the
   angular term unwrapped when there are no real poles. A half-angle
   tangent alone would jump each time u crosses an odd multiple of pi. */
#include "integrate.h"
#ifdef CAS_GIII
typedef struct { E x,u; } Phase;
typedef struct { E a,b,c; } Wave;
static E z(void){return integer(0);}
static E o(void){return integer(1);}
static E sq(E t){return power(t,integer(2));}
static E invlog(E t){return cas_log_abs(t);}
static E empty(void){return node(NO_REAL,0,0);}
static bool zero(E t){return isint(t,0) || (op(t)==REAL && scalar(t)==0);}
static int sign(E t){
    if(op(t)==REAL) return (scalar(t)>0)-(scalar(t)<0);
    return cas_strict_sign(t);
}
static E test(E a,int k,E yes,E no){return piece(node(k,a,z()),yes,no);}

/* Collect constant, cos(u), sin(u). The second harmonics are allowed
   only when all terms reduce to the very same phase. */
static bool collect(Phase *h,Wave *p,E f,E scale) {
    tick();
    if(!depends(f,h->x)) {
        p->a=cas_add_mul(p->a,f,scale);
        return true;
    }
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==NEG) return collect(h,p,a,neg(scale));
    if(k==ADD || k==SUB) return collect(h,p,a,scale) && collect(h,p,b,k==SUB?neg(scale):scale);
    if(k==MUL && !depends(a,h->x)) return collect(h,p,b,mul(a,scale));
    if((k==MUL || k==DIV) && !depends(b,h->x))
        return collect(h,p,a,binary(k,scale,b));
    if(k==MUL && op(a)==MUL) {
        if(!depends(left(a),h->x))
            return collect(h,p,node(MUL,right(a),b),mul(scale,left(a)));
        if(!depends(right(a),h->x))
            return collect(h,p,node(MUL,left(a),b),mul(scale,right(a)));
    }
    E u=0;
    if(k==SIN || k==COS) u=a;
    else if(k==POW && isint(b,2) && (op(a)==SIN || op(a)==COS)) {
        u=mul(integer(2),left(a));
        scale=mul(rat(1,2),scale);
        p->a=add(p->a,scale);
        if(op(a)==SIN) scale=neg(scale);
        k=COS;
    } else if(k==MUL && ((op(a)==COS && op(b)==SIN) || (op(a)==SIN && op(b)==COS))
              && left(a)==left(b)) {
        u=mul(integer(2),left(a));
        scale=mul(rat(1,2),scale);
        k=SIN;
    } else return false;
    if(h->u && h->u!=u) return false;
    h->u=u;
    E *part=k==COS?&p->b:&p->c;
    *part=add(*part,scale);
    return true;
}
/* Share the single-phase collector with finite absolute moments. */
bool cas_collect_wave73(E f,E x,E *v) {
    Phase h={x,0};
    Wave w={z(),z(),z()};
    if(!collect(&h,&w,f,o())) return false;
    v[0]=w.a; v[1]=w.b; v[2]=w.c; v[3]=h.u;
    return true;
}
static E signed_root(E a,E disc) {
    int s=sign(a);
    E t=unary(SQRT,disc);
    return s>0?t:s<0?neg(t):test(a,LT,neg(t),t);
}
/* D=a+b cos u+c sin u, w=-D', w'=D-a,
   w^2=-D^2+2aD-disc.  Differentiating w/D^(n-1) gives a recurrence
   with just two live primitive handles. When disc vanishes, use
   w/D^n instead. No division by the vanishing discriminant. */
static E reduce(E a,E D,E w,E disc,E I0,E I1,int n,E weight,E constant) {
    E previous=I0,v=I1;
    bool flat=zero(disc);
    for(int j=flat?1:2;j<=n;j++){
        E m=mul(integer(j-1),flat?v:disc);
        E term=w?divide(w,power(D,integer(flat?j:j-1))):z(),y;
        if(flat) y=divide(add(term,m),mul(integer(2*j-1),a));
        else {
            E r=add(cas_scale(2-j,previous),mul(mul(integer(2*j-3),a),v));
            y=divide(sub(r,term),m);
        }
        previous=v; v=y;
    }
    return add(mul(weight,previous),mul(constant,v));
}
static E primitive(E u,E D,E w,E disc,E a,int n,E weight,E constant) {
    int s=sign(disc);
    E y=0;
    if(!s) {
        y=zero(a)?empty():reduce(a,D,w,z(),u,u,n,weight,constant);
        if(!zero(a) && !sign(a)) y=test(a,EQ,empty(),y);
        if(zero(disc)) return y;
    }
    E up=0,down=0;
    if(s>=0) {
        E r=signed_root(a,disc);
        up=divide(cas_sub_mul(u,integer(2),unary(ATAN,divide(w,add(D,r)))),r);
    }
    if(s<=0) {
        E r=unary(SQRT,neg(disc));
        down=divide(invlog(divide(add(sub(mul(a,D),disc),mul(r,w)),D)),r);
    }
    E base=s>0?up:s<0?down:test(disc,GT,up,down);
    E normal=reduce(a,D,w,disc,u,base,n,weight,constant);
    return s?normal:test(disc,EQ,y,normal);
}
/* Complete turns, or a cosine half-turn between multiples of pi.
   The endpoint terms cancel exactly. Retain the convergence condition
   on parameters, including its equality case. */
static E period(E x,E u,E k,Wave d,E disc,E p,int n,E lo,E hi) {
    if(op(k)!=NUM || !num(k) || !sign(p) || contains_kind(lo,VAR) ||
       contains_kind(hi,VAR) || contains_kind(lo,INF) || contains_kind(hi,INF)) return 0;
    E t=cas_pi_turns(sub(hi,lo));
    if(!t || op(t)!=NUM) return 0;
    E q=mul(k,t);
    if(cas_exact_den(q)!=1 || !num(q)) return 0;
    if(num(q)%2) {
        E phase=cas_pi_turns(subst(u,x,lo));
        if(!zero(d.c) || !phase || cas_exact_den(phase)!=1) return 0;
    }
    int s=sign(disc);
    if(s<0 || zero(disc)) return fail("Pole in interval");
    E r=signed_root(d.a,disc);
    E length=mul(t,cas_pi());
    E y=reduce(d.a,0,0,disc,length,divide(length,r),n,z(),p);
    if(s) return y;
    y=test(disc,GT,y,node(DIVERGES,0,0));
    return op(y)==DIVERGES?fail("Pole in interval"):y;
}
static int split(E f,E *top,E *D) {
    *top=o();
    if(op(f)==DIV) {
        *top=left(f); *D=right(f);
        if(op(*D)!=POW || op(right(*D))!=NUM || den(right(*D))!=1) return 1;
        int n=num(right(*D));
        if(n<1 || n>6) return 0;
        *D=left(*D); return n;
    }
    if(op(f)==POW && cas_exact_den(right(f))==1) {
        int n=num(right(f));
        if(n>=-6 && n<0) { *D=left(f); return -n; }
        if(n>0 && n<=6 && op(left(f))==DIV && isint(left(left(f)),1)) {
            *D=right(left(f)); return n;
        }
    }
    return 0;
}
/* Fourier coefficients of (p+q cos u+r sin u) / D^n.
   F_j(n) is the mean of exp(i*j*u)/D^n. For |a|>sqrt(b^2+c^2)
   the decaying root of the first-order denominator is
     F_j(1)=((-b-i*c)/(a+s))^j/s,   s=sign(a)*sqrt(disc).
   Integrating the derivative of exp(i*j*u)*w/D^n closes the
   recurrence for increasing n. Only three neighbouring harmonics are
   needed to include a numerator of degree one. */
typedef struct { E re,im; } Mode67;
typedef struct { E a,disc,s; Mode67 ratio; int n; } Spectrum;
static Mode67 times(Mode67 u,Mode67 v) {
    return (Mode67){sub(mul(u.re,v.re),mul(u.im,v.im)),add(mul(u.im,v.re),mul(u.re,v.im))};
}
/* Keep powers of the geometric ratio exact. Repeated multiplication
   of small rationals can round an entire high harmonic down to zero. */
static Mode67 mode_power(Mode67 r,int j) {
    if(zero(r.re) || zero(r.im)) {
        bool imag=zero(r.re);
        E base=imag?r.im:r.re;
        bool flip=cas_exact_num(base)<0;
        E a=power(flip?neg(base):base,integer(j));
        if(((flip && j%2)!=0) != (imag && (j&2)!=0)) a=neg(a);
        return imag && j%2?(Mode67){z(),a}:(Mode67){a,z()};
    }
    if(j>8 && sign(r.re)) {
        E mag=unary(SQRT,add(sq(r.re),sq(r.im)));
        E m=cas_pow_int(mag,j);
        if((j&1) && sign(r.re)<0) m=neg(m);
        E angle=mul(integer(j),unary(ATAN,divide(r.im,r.re)));
        return (Mode67){mul(m,unary(COS,angle)),mul(m,unary(SIN,angle))};
    }
    Mode67 v={o(),z()};
    while(j) {
        tick();
        if(j&1) v=times(v,r);
        if(j>>=1) r=times(r,r);
    }
    return v;
}
static Mode67 scale_mode(Mode67 u,E v) {
    return (Mode67){mul(u.re,v),mul(u.im,v)};
}
static E multiplier(const Spectrum *w,int j) {
    E last=divide(o(),w->s);
    if(w->n==1) return last;
    E v=divide(mul(last,add(w->a,cas_scale(j,w->s))),w->disc);
    for(int k=2;k<w->n;k++) {
        tick();
        E r=mul(mul(integer(2*k-1),w->a),v);
        E q=rational64((int64_t)j*j-(k-1)*(k-1),k-1);
        E next=divide(cas_add_mul(r,q,last),cas_scale(k,w->disc));
        last=v; v=next;
    }
    return v;
}
static Spectrum spectrum(Wave d,E disc,int n) {
    E s=signed_root(d.a,disc),t=add(d.a,s);
    return (Spectrum){d.a,disc,s,{neg(divide(d.b,t)),neg(divide(d.c,t))},n};
}
static Mode67 mix(Wave p,Mode67 l,Mode67 v,Mode67 r) {
    E b=mul(rat(1,2),p.b),c=mul(rat(1,2),p.c);
    return (Mode67){
        add(mul(p.a,v.re),add(mul(b,add(l.re,r.re)),mul(c,sub(r.im,l.im)))),
        add(mul(p.a,v.im),add(mul(b,add(l.im,r.im)),mul(c,sub(l.re,r.re))))};
}
/* For a long finite series use blocks of equal length. This keeps the
   printed expression shallow even on the calculator's small stack. */
static E series_wave(E f,E x,E L,E width,E scale,int count) {
    E top,D;
    int n=split(f,&top,&D);
    if(!n || !depends(D,x)) return 0;
    Phase h={x,0};
    Wave d={z(),z(),z()},p=d;
    if(!collect(&h,&d,D,o()) || !h.u || !collect(&h,&p,top,o()) ||
       polynomial_order(h.u,x)!=1) return 0;
    E k=diff(h.u,x),t=cas_pi_turns(mul(k,L));
    if(!t || cas_exact_den(t)!=1 || !num(t)) return 0;
    int64_t step=num(t);
    if(step<0) step=-step;
    E disc=sub(sq(d.a),add(sq(d.b),sq(d.c)));
    int s=sign(disc);
    bool simple=zero(p.b) && zero(p.c);
    if(s<=0 && (!simple || !sign(p.a))) return 0;
    if(s<0 || zero(disc)) return fail("Pole in interval");
    Spectrum w=spectrum(d,disc,n);
    E u=h.u;
    if(width) u=subst(u,x,divide(x,width));
    Mode67 q={o(),z()},v=scale_mode(q,multiplier(&w,0)),l={0,0};
    E groups[24]={0},sum=0;
    int limit=(int)(count/step);
    for(int j=0;;j++) {
        tick();
        Mode67 r={0,0};
        if(j<limit || !simple) {
            q=mode_power(w.ratio,j+1);
            r=scale_mode(q,multiplier(&w,j+1));
        }
        if(!j && !simple) l=(Mode67){r.re,neg(r.im)};
        Mode67 m=simple?scale_mode(v,p.a):mix(p,l,v,r);
        if(!j) sum=m.re;
        else {
            E phase=cas_scale(j,u);
            E c=mul(mul(integer(2),m.re),unary(COS,phase));
            E b=mul(mul(integer(2),m.im),unary(SIN,phase));
            if(limit<=24) sum=add(add(sum,c),b);
            else {
                E term=add(c,b);
                int i=0;
                while(i<24 && groups[i]) {
                    term=add(groups[i],term);
                    groups[i++]=0;
                }
                if(i==24) return fail("Output limit");
                groups[i]=term;
            }
        }
        if(j==limit) break;
        l=v; v=r;
    }
    for(int i=23;i>=0;i--) if(groups[i]) sum=add(sum,groups[i]);
    if(scale) sum=mul(scale,sum);
    return s?sum:test(disc,GT,sum,node(DIVERGES,0,0));
}
E cas_trig_series(E f,E x,E L,E width,E scale,int count) {
    if((op(f)!=DIV && op(f)!=POW) || contains_kind(f,IMAG) ||
       contains_kind(f,INF) || contains_kind(f,PIECE) || cas_has_signal(f)) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,space=check_saved.mem;
    E y=series_wave(f,x,L,width,scale,count);
    scratch_release(space);
    if(op(y)==DIVERGES) return fail("Pole in interval");
    return retain_expr(saved,y);
}

/* Consecutive quarter turns. Reflect towards the cosine extremum,
   putting the denominator at A=a+b on one end, a on the other.
   Their signs decide integrability even when D has poles elsewhere.
   With t=tan(u/2), the reduced integral is 2 int_0^1 dt/(A+(a-b)t^2). */
static E angle67(E h) {
    E s=unary(SQRT,integer(3)),pi=cas_pi();
    if(h==s) return mul(rat(1,3),pi);
    if(h==divide(s,integer(3))) return mul(rat(1,6),pi);
    if(h==sub(integer(2),s)) return mul(rat(1,12),pi);
    if(h==add(integer(2),s)) return mul(rat(5,12),pi);
    return unary(ATAN,h);
}
static E quarter(E u,E x,E lo,E hi,Wave d,E disc,E k,E p,int n) {
    if(!sign(p) || op(k)!=NUM || (!zero(d.b) && !zero(d.c))) return 0;
    E l=cas_pi_turns(subst(u,x,lo)),h=cas_pi_turns(subst(u,x,hi));
    if(!l || !h || op(l)!=NUM || op(h)!=NUM || den(l)>2 || den(h)>2) return 0;
    int64_t i=(int64_t)num(l)*(2/den(l)),j=(int64_t)num(h)*(2/den(h));
    if(i-j!=1 && j-i!=1) return 0;
    bool sine=zero(d.b);
    if(sine) {i--; j--;}
    E a=d.a,b=sine?d.c:d.b;
    if((i%2?j:i)%4) b=neg(b);
    E A=add(a,b),condition=mul(A,a);
    if(zero(condition) || sign(condition)<0 || zero(A) || zero(a)) return fail("Pole in interval");
    int s=sign(disc);
    E pos=0,negdisc=0,flat=0,normal=0;
    if(!s) flat=divide(integer(2),A);
    if(!zero(disc)) {
        if(s>=0) {
            E r=unary(SQRT,disc);
            pos=divide(mul(integer(2),angle67(divide(r,A))),r);
        }
        if(s<=0) {
            E r=unary(SQRT,neg(disc));
            E v=sub(A,r);
            if(zero(v)) return fail("Pole in interval");
            negdisc=divide(unary(LOG,divide(add(A,r),v)),r);
        }
        normal=s>0?pos:s<0?negdisc:test(disc,GT,pos,negdisc);
        if(n>1) normal=reduce(a,a,b,disc,z(),normal,n,z(),o());
    }
    if(!s && n>1) {
        for(int m=2;m<=n;m++)
            flat=divide(add(divide(b,cas_pow_int(a,m)),cas_scale(m-1,flat)),
                        mul(integer(2*m-1),a));
    }
    E y=s?normal:zero(disc)?flat:test(disc,EQ,flat,normal);
    y=mul(divide(p,unary(ABS,k)),y);
    if(!sign(condition)) y=test(condition,GT,y,node(DIVERGES,0,0));
    return op(y)==DIVERGES?fail("Pole in interval"):y;
}

/* Project an individual harmonic over complete turns of the denominator.
   A cosine half-turn also works when both phases start at extrema. */
static E project(E x,E u,E k,Wave d,E disc,int n,E top,E lo,E hi) {
    if(op(k)!=NUM || sign(disc)<=0) return 0;
    E t=cas_pi_turns(sub(hi,lo));
    if(!t || op(t)!=NUM) return 0;
    E q=mul(k,t);
    if(cas_exact_den(q)!=1 || !num(q)) return 0;
    bool half=num(q)%2!=0;
    if(half) {
        E h=cas_pi_turns(subst(u,x,lo));
        if(!zero(d.c) || !h || cas_exact_den(h)!=1) return 0;
    }
    Phase shape={x,0};
    Wave p={z(),z(),z()};
    if(!collect(&shape,&p,top,o()) || !shape.u || polynomial_order(shape.u,x)!=1) return 0;
    E multiple=divide(diff(shape.u,x),k);
    if(cas_exact_den(multiple)!=1 || !num(multiple)) return 0;
    int64_t j=num(multiple);
    E shift=sub(subst(shape.u,x,z()),mul(multiple,subst(u,x,z())));
    E c=unary(COS,shift),s=unary(SIN,shift);
    E co=add(mul(p.b,c),mul(p.c,s)),si=sub(mul(p.c,c),mul(p.b,s));
    if(half && !zero(si)) return 0;
    if(j<0) { j=-j; si=neg(si); }
    if(j>INT32_MAX) return 0;
    Spectrum w=spectrum(d,disc,n);
    Mode67 v=mode_power(w.ratio,(int)j);
    E area=mul(multiplier(&w,(int)j),add(mul(co,v.re),mul(si,v.im)));
    if(!zero(p.a)) area=add(area,mul(p.a,multiplier(&w,0)));
    return mul(mul(t,cas_pi()),area);
}

static E integral(E f,E x,E lo,E hi) {
    E top,D;
    int n=split(f,&top,&D);
    if(!n || !depends(D,x)) return 0;
    Phase h={x,0};
    Wave d={z(),z(),z()},p=d;
    if(!collect(&h,&d,D,o()) || !h.u) return 0;
    E u=h.u;
    if(polynomial_order(u,x)!=1) return 0;
    E k=diff(u,x);
    if(zero(k) || depends(k,x)) return 0;
    E a=d.a,b=d.b,c=d.c,R=add(sq(b),sq(c)),disc=sub(sq(a),R);
    if(lo) {
        if(contains_kind(lo,INF) || contains_kind(hi,INF) || op(k)!=NUM) return 0;
        if(depends(top,x)) {
            E area=project(x,u,k,d,disc,n,top,lo,hi);
            if(area) return area;
        }
    }
    if(!collect(&h,&p,top,o())) return 0;
    bool simple=zero(p.b) && zero(p.c);
    if(lo) {
        if(simple) {
            E area=period(x,u,k,d,disc,p.a,n,lo,hi);
            if(!area) area=quarter(u,x,lo,hi,d,disc,k,p.a,n);
            if(area) return area;
        }
        if(sign(disc)<=0) return 0;
    }
    if(zero(R)) return 0;
    if(!cas_sum_parameters(f,x) && sign(disc)<=0) return 0;
    E sin_u=unary(SIN,u),cos_u=unary(COS,u),w=sub(mul(b,sin_u),mul(c,cos_u));
    E alpha=z(),beta=z();
    if(!simple) {
        alpha=divide(add(mul(p.b,b),mul(p.c,c)),R);
        beta=divide(sub(mul(p.c,b),mul(p.b,c)),R);
    }
    E y=primitive(u,D,w,disc,a,n,alpha,cas_sub_mul(p.a,alpha,a));
    if(!zero(beta)) {
        E t=n==1?neg(invlog(D)):divide(cas_pow_int(D,1-n),integer(n-1));
        y=cas_add_mul(y,beta,t);
    }
    if(!sign(R) && !simple) {
        E flat=empty();
        if(!zero(a)) {
            E v=add(mul(p.a,u),sub(mul(p.b,sin_u),mul(p.c,cos_u)));
            flat=divide(v,cas_pow_int(a,n));
            if(!sign(a)) flat=test(a,EQ,empty(),flat);
        }
        y=test(R,EQ,flat,y);
    }
    y=divide(y,k);
    if(!sign(k)) {
        E d0=cas_guarded_subst(D,x,z()),p0=cas_guarded_subst(top,x,z());
        E flat=empty();
        if(!zero(d0)) {
            flat=mul(x,divide(p0,cas_pow_int(d0,n)));
            if(!sign(d0)) flat=test(d0,EQ,empty(),flat);
        }
        y=test(k,EQ,flat,y);
    }
    if(lo) return sub(subst(y,x,hi),subst(y,x,lo));
    return y;
}
/* The mean of ln(A+B cos u+C sin u) on a period is
   ln((A+sqrt(A^2-B^2-C^2))/2). Isolated logarithmic zeros
   remain integrable. A negative arc or identically zero input
   has no real integral. A half period works between extrema. */
E cas_logwave620(E f,E x,E lo,E hi) {
    if(op(f)!=LOG || !cas_sum_parameters(f,x) ||
       contains_kind(f,IMAG) || contains_kind(f,INF) || contains_kind(f,PIECE)) return 0;
    E span=cas_pi_turns(sub(hi,lo));
    if(!span || op(span)!=NUM || num(span)<=0) return 0;
    Wave d={z(),z(),z()};
    Phase h={x,0};
    if(!collect(&h,&d,left(f),o()) || !h.u || polynomial_order(h.u,x)!=1) return 0;
    E n=mul(span,diff(h.u,x));
    if(cas_exact_den(n)!=1 || !num(n)) return 0;
    if(num(n)%2) {
        E v=subst(h.u,x,lo);
        if(!zero(sub(mul(d.b,unary(SIN,v)),mul(d.c,unary(COS,v))))) return 0;
    }
    E c=d.c,b=d.b;
    if(op(c)==NEG) c=left(c);
    if(op(b)==NEG) b=left(b);
    bool unit=((op(b)==SIN && op(c)==COS) || (op(b)==COS && op(c)==SIN)) &&
              left(b)==left(c);
    E disc=sub(sq(d.a),unit?o():add(sq(d.b),sq(d.c)));
    if(numeric(d.a,0,0)<=0 || numeric(disc,0,0)<0) return empty();
    E y=divide(add(d.a,unary(SQRT,disc)),integer(2));
    y=mul(mul(span,cas_pi()),unary(LOG,y));
    return test(d.a,GT,test(disc,GE,y,empty()),empty());
}

E cas_trig_param(E f,E x,E lo,E hi) {
    if((op(f)!=DIV && op(f)!=POW) ||
       (!contains_kind(f,COS) && !contains_kind(f,SIN)) ||
       contains_kind(f,PIECE) || contains_kind(f,IMAG) ||
       contains_kind(f,INF) || contains_kind(f,LIST)) return 0;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,space=check_saved.mem;
    E y=integral(f,x,lo,hi);
    scratch_release(space);
    return retain_expr(saved,y);
}
#endif

