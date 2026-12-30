/* Mellin moments with one positive finite endpoint. For u=x^n,
   x^p dx=u^(s-1) du/n, s=(p+1)/n. Determine which end is
   improper before evaluating any special function. */
#include "moments.h"

static E z(void){return integer(0);}
static E one(void){return integer(1);}
static E inf(void){return node(INF,0,0);}
static E bad(void){return node(DIVERGES,0,0);}
static E gamma_of(E s){return unary(GAMMA_FN,s);}
static E when(int k,E a,E b,E y,E n){return piece(node(k,a,b),y,n);}
static E positive(E a,E y){return when(GT,a,z(),y,inf());}
static E weight(E c,E y){
    if(!y || isint(c,1)) return y;
    if(contains_kind(c,VAR)) return when(EQ,c,z(),z(),node(MUL,c,y));
    return mul(c,y);
}

/* Read a single monomial on the positive axis, including x^(-n)
   as well as 1/x^n. The rate can be zero and may have either sign. */
typedef struct {E x,p,c,u; bool reciprocal;} Form;
static bool read_form(Form *m,E f,bool inv,bool plain){
    tick();
    E a=left(f),b=right(f),d=0;
    int k=op(f);
    if(!depends(f,m->x)){
        m->c=binary(inv?DIV:MUL,m->c,f);
        return true;
    }
    if(k==NEG){m->c=neg(m->c);return read_form(m,a,inv,plain);}
    if(k==MUL || k==DIV)
        return read_form(m,a,inv,plain) && read_form(m,b,inv!=(k==DIV),plain);
    if(f==m->x) d=one();
    else if(a==m->x && k==POW && !depends(b,m->x)) d=b;
    else if(a==m->x && k==SQRT) d=rat(1,2);
    if(d){m->p=binary(inv?SUB:ADD,m->p,d);return true;}
    if(plain || m->u || (inv && k!=EXP)) return false;
    m->u=f;m->reciprocal=inv;
    return true;
}
static E plain_tail(E q,E end,bool ray){
    E h=ray?neg(q):q;
    if(numeric(h,0,0)<=0) return inf();
    return positive(h,divide(power(end,q),h));
}
static E upper(E q,E n,E b,E end,bool ray){
    E speed=ray?n:neg(n);
    E plain=plain_tail(q,end,ray);
    double rate=numeric(b,0,0);
    if(rate<=0) return rate==0?plain:inf();
    E s=divide(q,n),arg=mul(b,power(end,n));
    E g=node(GAMMA_UPPER,s,arg);
    if(isint(s,1)) g=unary(EXP,neg(arg));
    E y=divide(g,mul(speed,power(b,s)));
    if(rate>0) return y;
    return when(GT,b,z(),y,when(EQ,b,z(),plain,inf()));
}
static E lower(E q,E n,E b,E end,bool ray){
    E cond=ray?neg(q):q;
    if(numeric(cond,0,0)<=0) return inf();
    E base=power(end,q);
    if(isint(b,0)) return positive(cond,divide(base,cond));
    E s=divide(q,n),arg=mul(b,power(end,n));
    E moment=mul(gamma_of(s),node(GAMMA_STAR,s,arg));
    E y=divide(mul(base,moment),ray?neg(n):n);
    if(contains_kind(b,VAR)) y=when(EQ,b,z(),divide(base,cond),y);
    return positive(cond,y);
}
static E exponential(Form v,Form arg,E end,bool ray){
    E q=add(v.p,one()),n=arg.p,b=v.reciprocal?arg.c:neg(arg.c);
    double nn=numeric(n,0,0);
    if(nn>0) return ray?upper(q,n,b,end,ray):lower(q,n,b,end,ray);
    if(nn<0) return ray?lower(q,n,b,end,ray):upper(q,n,b,end,ray);
    E cond=ray?neg(q):q;
    E plain=numeric(cond,0,0)<=0?inf():
       positive(cond,divide(mul(unary(EXP,neg(b)),power(end,q)),cond));
    if(nn==0) return plain;
    if(!contains_kind(n,VAR)) return 0;
    return when(EQ,n,z(),plain,when(ray?GT:LT,n,z(),upper(q,n,b,end,ray),
                                      lower(q,n,b,end,ray)));
}

/* On (0,+infinity) the same substitution gives a strip in s.
   Subtraction at the origin extends the strip by one order (exp)
   or two (cos). Do not substitute the unsubtracted Mellin moment
   into those cases; the individual terms can both diverge. */
static E signed_inf(E a) {
    return when(EQ,a,z(),z(),when(LT,a,z(),neg(inf()),inf()));
}
static E strip(E s,int l,int h,E value,E outside) {
    if(isfinite(numeric(s,0,0))) return value;
    return when(GT,s,integer(l),when(LT,s,integer(h),value,outside),outside);
}
/* The even powers have a constant Fourier coefficient at infinity
   but a zero of order 2m at the origin. Subtract the full common
   Taylor polynomial before integrating the harmonics. The possible
   poles inside -2m<s<0 cancel in the finite sum. */
static E even_moment(int m,E s){
    double p=numeric(s,0,0);
    if(p>=0 || p<=-2*m) return inf();
    E value=0,pi=cas_pi(),half=divide(pi,integer(2));
    /* Sum c[k]*k^(-s). Factor the frequency 2 into the scale. */
    int choose=1;
    E c[5];
    for(int k=m;k>0;k--){
        c[k]=rat(k%2?-choose:choose,1<<(2*m-1));
        choose=choose*(m+k)/(m-k+1);
    }
    if(!isfinite(p) || p!=floor(p) || (int)p%2){
        E y=c[1];
        for(int k=2;k<=m;k++) y=cas_add_mul(y,c[k],power(integer(k),neg(s)));
        value=divide(mul(half,y),mul(gamma_of(sub(one(),s)),unary(SIN,mul(half,s))));
    }
    for(int j=1;j<m;j++){
        if(isfinite(p) && p!=-2*j) continue;
        E y=z();
        for(int k=2;k<=m;k++){
            E factor=mul(c[k],cas_pow_int(integer(k),2*j));
            y=cas_add_mul(y,factor,unary(LOG,integer(k)));
        }
        y=divide(j%2?y:neg(y),unary(FACT,integer(2*j)));
        if(isfinite(p)) return y;
        value=when(EQ,s,integer(-2*j),y,value);
    }
    return value;
}
static E even_wave(Form v){
    E d=right(v.u),a=left(v.u);
    if(cas_exact_den(d)!=1 || num(d)<2 || num(d)>8 || num(d)%2) return 0;
    int m=num(d)/2;
    if(op(a)==DIV && !depends(right(a),v.x) && cas_strict_sign(right(a))){
        v.c=divide(v.c,cas_pow_int(right(a),2*m));a=left(a);
    }
    if(op(a)!=SIN) return 0;
    Form g={v.x,z(),one(),0,false};
    if(!read_form(&g,left(a),false,true)) return 0;
    E n=g.p,b=g.c,y=0,y0=0;
    if(contains_kind(n,VAR) || isint(n,0)){
        y0=when(EQ,unary(SIN,b),z(),z(),inf());
        if(isint(n,0)) return weight(v.c,y0);
    }
    E s=divide(add(v.p,one()),n);
    E integral=even_moment(m,s);
    if(op(integral)==INF) y=integral;
    else {
        E a=mul(integer(2),unary(ABS,b));
        y=divide(mul(power(a,neg(s)),integral),unary(ABS,n));
        y=strip(s,-2*m,0,y,inf());
    }
    if(y0) y=when(EQ,n,z(),y0,y);
    return weight(v.c,when(EQ,b,z(),z(),y));
}
E cas_even_wave718(E f,E x){
    Form v={x,z(),one(),0,false};
    if(!read_form(&v,f,false,false) || op(v.u)!=POW) return 0;
    return even_wave(v);
}
static E oscillatory(Form v) {
    if(op(v.u)==POW) return even_wave(v);
    E u=v.u,a=left(u);
    int k=op(u);
    bool delta=false;
    if(k==SUB){
        if(isint(a,1)) u=right(u);
        else if(isint(right(u),1)){u=a;v.c=neg(v.c);}
        else return 0;
        k=op(u);a=left(u);
        if(k!=COS && k!=EXP) return 0;
        delta=true;
    }else if(k==LOG){
        if(op(a)!=ADD || (!isint(left(a),1) && !isint(right(a),1))) return 0;
        a=isint(left(a),1)?right(a):left(a);
    }else if(k!=SIN && k!=COS) return 0;
    Form g={v.x,z(),one(),0,false};
    if(!read_form(&g,a,false,true)) return 0;
    E n=g.p,b=k==EXP?neg(g.c):g.c;
    if(!contains_kind(v.p,VAR) && !contains_kind(n,VAR)) return 0;
    E y0=0;
    if(contains_kind(n,VAR) || isint(n,0)){
        /* log(1+b) and 1-exp(-b) have the sign of b on their
           domains. Avoid rounding both summands to the same unit. */
        if(k==LOG || k==EXP) y0=signed_inf(b);
        else if(delta) y0=when(EQ,unary(SIN,divide(b,integer(2))),z(),z(),inf());
        else y0=signed_inf(node(k,g.c,0));
        if(k==LOG) y0=when(GT,b,integer(-1),y0,node(NO_REAL,0,0));
        if(isint(n,0)) return weight(v.c,y0);
    }
    E speed=unary(ABS,n),s=divide(add(v.p,one()),n);
    double val=numeric(s,0,0);
    E y=0,pi=cas_pi(),half=divide(pi,integer(2));
    if(k==LOG || k==EXP){
        if(val<=-1 || val>=0) y=inf();
        else {
            E m=k==EXP?neg(gamma_of(s)):divide(pi,mul(s,unary(SIN,mul(pi,s))));
            y=strip(s,-1,0,divide(m,mul(speed,power(b,s))),inf());
        }
        y=when(GT,b,z(),y,when(EQ,b,z(),z(),k==LOG?node(NO_REAL,0,0):neg(inf())));
    }else if(delta){
        if(val<=-2 || val>=0) y=inf();
        else {
            E m=mul(gamma_of(sub(one(),s)),unary(SIN,mul(half,s)));
            E mag=power(unary(ABS,b),neg(s));
            y=strip(s,-2,0,divide(mul(half,mag),mul(speed,neg(m))),inf());
        }
        y=when(EQ,b,z(),z(),y);
    }else{
        int l=k==SIN?-1:0;
        if(val<=l || val>=1) y=bad();
        else {
            E m=half;
            if(!isint(s,0)){
                E phase=unary(k,mul(half,s));
                m=divide(mul(gamma_of(s),phase),power(unary(ABS,b),s));
                if(k==SIN && contains_kind(s,VAR)) m=when(EQ,s,z(),half,m);
            }
            if(k==SIN) m=mul(when(LT,b,z(),integer(-1),one()),m);
            y=strip(s,l,1,divide(m,speed),bad());
        }
        y=when(EQ,b,z(),k==SIN?z():inf(),y);
    }
    return weight(v.c,y0?when(EQ,n,z(),y0,y):y);
}

/* Only a multiplicative occurrence of |...| may be factored out.
   Its coefficient and the other factors can vanish independently. */
static E detach(E f,E x,E *u){
    tick();
    E a=left(f),b=right(f);
    if(op(f)==ABS && depends(f,x) && !*u){*u=a;return one();}
    if(op(f)==NEG) return neg(detach(a,x,u));
    if(op(f)==MUL || op(f)==DIV){
        E l=detach(a,x,u);
        E r=op(f)==MUL?detach(b,x,u):b;
        return binary(op(f),l,r);
    }
    return f;
}
static E pure(E q,E end){
    if(numeric(q,0,0)<=0) return inf();
    return positive(q,divide(power(end,q),q));
}
static bool nil(E u){return isint(u,0) || (op(u)==REAL && !scalar(u));}

/* For c between l^n and h^n the integrand (x^n-c)x^(q-1) changes
   sign exactly once. Evaluate its primitive at the crossing x=c^(1/n).
   The two exceptional exponents have logarithmic primitives. */
static E power_edge(E q,E x){
    return nil(q)?unary(LOG,x):divide(power(x,q),q);
}
static E power_span(E q,E l,E h){
    if(nil(l)) return op(h)==INF?inf():pure(q,h);
    if(op(h)==INF) return plain_tail(q,l,true);
    E log=unary(LOG,divide(h,l));
    if(nil(q)) return log;
    return when(EQ,q,z(),log,divide(sub(power(h,q),power(l,q)),q));
}
static E cell(E n,E q,E m,E c,E l,E h){
    E low=sub(power_edge(m,l),mul(c,power_edge(q,l)));
    E high=op(h)==INF?z():sub(power_edge(m,h),mul(c,power_edge(q,h)));
    E plain=sub(high,low),u=power(l,n);
    if(numeric(c,0,0)<=numeric(u,0,0)) return plain;
    E v=op(h)==INF?0:power(h,n);
    if(v && numeric(c,0,0)>=numeric(v,0,0)) return neg(plain);
    E cut;
    if(nil(q)) cut=divide(mul(c,sub(one(),unary(LOG,c))),n);
    else if(nil(m)) cut=divide(add(one(),unary(LOG,c)),n);
    else cut=neg(divide(mul(n,power(c,divide(m,n))),mul(q,m)));
    E mid=sub(add(high,low),cas_scale(2,cut));
    return when(LE,c,u,plain,v?when(GE,c,v,neg(plain),mid):mid);
}
static E algebraic(E n,E q,E c,E lo,E hi){
    E m=add(q,n);
    if(nil(lo)){
        if(op(hi)==INF) return inf();
        double sign=numeric(q,0,0);
        if(sign<=0) return when(EQ,c,z(),pure(m,hi),inf());
        E top=power(hi,n);
        E plain=mul(power(hi,q),sub(divide(top,m),divide(c,q)));
        E mid=add(plain,divide(mul(cas_scale(2,n),power(c,divide(m,n))),mul(q,m)));
        E body=when(LE,c,z(),plain,when(GE,c,top,neg(plain),mid));
        return sign>0?body:when(GT,q,z(),body,when(EQ,c,z(),pure(m,hi),inf()));
    }
    if(op(hi)==INF){
        if(numeric(m,0,0)>=0) return inf();
        return when(LT,m,z(),cell(n,q,m,c,lo,hi),inf());
    }
    E body=cell(n,q,m,c,lo,hi);
    if(contains_kind(q,VAR)){
        body=when(EQ,m,z(),cell(n,neg(n),z(),c,lo,hi),body);
        body=when(EQ,q,z(),cell(n,z(),n,c,lo,hi),body);
    }
    return body;
}

/* Entire normalized moments over [0,d]. Avoid dividing a difference
   of exponentials by b^2 near b=0, including after substitution. */
static E short_moment(int p,E b,E d){
    if(nil(d)) return z();
    if(nil(b)) return divide(cas_pow_int(d,p),integer(p));
    return mul(cas_pow_int(d,p),node(GAMMA_STAR,integer(p),mul(b,d)));
}
static E decay(E b,E u){return unary(EXP,neg(mul(b,u)));}
static E tilted(E c,E b,E l,E h){
    E t=sub(c,l),factor=decay(b,l);
    if(op(h)==INF){
        if(numeric(b,0,0)<=0) return inf();
        E a=sub(one(),mul(b,t));
        E both=sub(cas_scale(2,decay(b,t)),a);
        return positive(b,divide(mul(factor,when(LE,c,l,a,both)),cas_pow_int(b,2)));
    }
    E d=sub(h,l);
    E plain=mul(factor,sub(short_moment(2,b,d),mul(t,short_moment(1,b,d))));
    E mid=mul(decay(b,c),add(short_moment(2,neg(b),t),short_moment(2,b,sub(h,c))));
    return when(LE,c,l,plain,when(GE,c,h,neg(plain),mid));
}
/* For t=|x-c|, both sides of c have Jacobian one. Test whether the
   interval meets c before imposing the local condition q=p+1>0.
   A translated (x-c)^p is admitted only on its positive half-axis. */
static E locate(E f,E x){
    tick();
    if(op(f)==ABS && depends(f,x)) return f;
    if(op(f)<ADD || op(f)>ABS) return 0;
    E hit=locate(left(f),x);
    return hit?hit:locate(right(f),x);
}
static bool via(E f,E x,E atom){
    tick();
    if(f==atom) return true;
    if(f==x) return false;
    if(op(f)<ADD) return true;
    return via(left(f),x,atom) && via(right(f),x,atom);
}
static E full(E q,E n,E b){
    if(numeric(q,0,0)<=0 || numeric(b,0,0)<=0) return inf();
    E s=divide(q,n);
    return positive(q,positive(b,divide(gamma_of(s),mul(n,power(b,s)))));
}
static E from_zero(E q,E n,E b,E d){
    if(nil(d)) return z();
    if(!n) return pure(q,d);
    if(isint(q,1) && isint(n,1)) return short_moment(1,b,d);
    return lower(q,n,b,d,false);
}
/* Keep translated endpoints such as a-1 and a+1 exact, including
   reversed bounds for which the ordinary numeric comparison is open. */
static E gap(E a,E b){
    if(a==b) return z();
    if(op(a)==SUB && left(a)==b) return neg(right(a));
    if(op(b)==SUB && left(b)==a) return right(b);
    if(op(a)==ADD && left(a)==b) return right(a);
    if(op(a)==ADD && right(a)==b) return left(a);
    if(op(b)==ADD && left(b)==a) return neg(right(b));
    if(op(b)==ADD && right(b)==a) return neg(left(b));
    return sub(a,b);
}
static E radial(E f,E x,E lo,E hi,bool folded){
    E atom=folded?locate(f,x):sub(x,lo);
    if(!atom || atom==x || !depends(f,atom) || !via(f,x,atom)) return 0;
    E v=folded?left(atom):atom,c;
    if(v==x) c=z();
    else if(op(v)==ADD && (left(v)==x || right(v)==x))
        c=neg(left(v)==x?right(v):left(v));
    else if(op(v)==SUB && (left(v)==x || (folded && right(v)==x)))
        c=left(v)==x?right(v):left(v);
    else return 0;
    if(depends(c,x) || contains_kind(c,INF)) return 0;
    Form w={x,z(),one(),0,false},g={x,z(),one(),0,false};
    if(!read_form(&w,subst(f,atom,x),false,false)) return 0;
    E q=add(w.p,one()),b=0,n=0,y=0;
    if(w.u){
        if(op(w.u)!=EXP || !read_form(&g,left(w.u),false,true) ||
           !(numeric(g.p,0,0)>0) || !isfinite(numeric(g.p,0,0))) return 0;
        n=g.p; b=w.reciprocal?g.c:neg(g.c);
    }
    bool left_inf=op(lo)==NEG && op(left(lo))==INF;
    bool right_inf=op(hi)==INF;
    if(!folded && !isint(sub(lo,c),0)) return 0;
    if(left_inf && right_inf)
        y=n?cas_scale(2,full(q,n,b)):inf();
    else if(left_inf || right_inf){
        E d=right_inf?gap(lo,c):gap(c,hi);
        if(nil(d)) y=n?full(q,n,b):inf();
        else if(!n) y=when(GT,d,z(),plain_tail(q,d,true),inf());
        else{
            E all=full(q,n,b),inside=all;
            if(op(all)!=INF){
                E s=divide(q,n);
                E tail=divide(gamma_of(s),mul(n,power(b,s)));
                E mid=add(tail,from_zero(q,n,b,neg(d)));
                inside=when(EQ,d,z(),all,positive(q,positive(b,mid)));
            }
            y=when(GT,d,z(),upper(q,n,b,d,true),inside);
        }
    }else{
        E l=gap(c,lo),h=gap(hi,c);
        double a=numeric(l,0,0),e=numeric(h,0,0);
        if(isfinite(a) && isfinite(e) && ((a>=0 && e>=0) ||
           (folded && a<=0 && e<=0))){
            bool reverse=a+e<0;
            if(reverse){l=neg(l);h=neg(h);}
            if(nil(l) || nil(h)) y=from_zero(q,n,b,nil(l)?h:l);
            else if(numeric(q,0,0)<=0) y=inf();
            else y=positive(q,add(from_zero(q,n,b,l),from_zero(q,n,b,h)));
            if(reverse) y=neg(y);
        }else if(folded && isfinite(numeric(lo,0,0)) && isfinite(numeric(hi,0,0))){
            E inside,left_side,right_side;
            if(!n){
                left_side=power_span(q,neg(l),h);
                right_side=power_span(q,neg(h),l);
                inside=numeric(q,0,0)<=0?inf():positive(q,divide(add(power(l,q),power(h,q)),q));
            }else{
                if(!isint(q,1) || !isint(n,1)) return 0;
                E center=short_moment(1,b,sub(hi,lo));
                left_side=mul(decay(b,neg(l)),center);
                right_side=mul(decay(b,neg(h)),center);
                inside=add(short_moment(1,b,l),short_moment(1,b,h));
            }
            y=when(LT,c,lo,left_side,when(GT,c,hi,right_side,inside));
        }
    }
    return weight(w.c,y);
}

/* On [0,H] and [0,infinity), split x^p |x^n-c| exp(-b x^k)
   at u=c^(k/n), u=x^k. At c=0 only the order q+n must be positive. */
static E moment_at(E q,E n,E b,E u){
    E s=divide(q,n);
    return divide(mul(power(u,s),mul(gamma_of(s),node(GAMMA_STAR,s,mul(b,u)))),n);
}
static E crossing(E q,E n,E k,E b,E c,E hi){
    E m=add(q,n);
    bool ray=op(hi)==INF;
    if(ray && numeric(b,0,0)<=0) return inf();
    E only=ray?full(m,k,b):from_zero(m,k,b,hi);
    if(numeric(q,0,0)<=0) return when(EQ,c,z(),only,inf());
    E t=ray?0:power(hi,k),s=divide(q,k),j=divide(m,k);
    E plain;
    if(ray){
        E y=divide(gamma_of(s),mul(k,power(b,s)));
        plain=k==n?mul(y,sub(divide(s,b),c)):
            sub(divide(gamma_of(j),mul(k,power(b,j))),mul(c,y));
    }else plain=sub(moment_at(m,k,b,t),mul(c,moment_at(q,k,b,t)));
    if(numeric(c,0,0)<=0)
        return when(GT,q,z(),ray?positive(b,plain):plain,nil(c)?only:inf());
    E u=power(c,divide(k,n));
    E cut=sub(moment_at(m,k,b,u),mul(c,moment_at(q,k,b,u)));
    E mid=sub(plain,cas_scale(2,cut));
    E y=when(LE,c,z(),plain,ray?mid:when(GE,c,power(hi,n),neg(plain),mid));
    if(ray) y=positive(b,y);
    return when(GT,q,z(),y,when(EQ,c,z(),only,inf()));
}

static E absolute(E f,E x,E lo,E hi){
    E u=0;
    Form v={x,z(),one(),0,false};
    E rest=detach(f,x,&u);
    if(!u || !read_form(&v,rest,false,false)) return 0;
    E a=left(u),offset=right(u);
    if(op(u)!=SUB && op(u)!=ADD) return 0;
    if(depends(offset,x)){E t=offset;offset=a;a=t;}
    if(depends(offset,x)) return 0;
    if(op(u)==ADD) offset=neg(offset);
    Form h={x,z(),one(),0,false};
    if(!read_form(&h,a,false,true) || !(numeric(h.p,0,0)>0) ||
       op(h.p)!=NUM || isint(h.c,0)) return 0;
    double l=numeric(lo,0,0),r=numeric(hi,0,0);
    bool left_inf=op(lo)==NEG && op(left(lo))==INF,whole=left_inf && op(hi)==INF;
    if((!left_inf && !isfinite(l)) || (op(hi)!=INF && !isfinite(r)) ||
       (!left_inf && op(hi)!=INF && !(r>l))) return 0;
    E q=add(v.p,one()),n=h.p,c=divide(offset,h.c),y,constant=0;
    bool slope=contains_kind(h.c,VAR);
    if(op(v.u)==EXP){
        Form g={x,z(),one(),0,false};
        if(!read_form(&g,left(v.u),false,true) || op(g.p)!=NUM ||
           num(g.p)<=0 || ((left_inf || l<0) && !isint(n,1))) return 0;
        E b=v.reciprocal?g.c:neg(g.c);
        if(whole){
            if(!isint(q,1) || !isint(g.p,2) || slope) return 0;
            E factor=mul(v.c,unary(ABS,h.c));
            if(numeric(b,0,0)<=0) return weight(factor,inf());
            E t=mul(c,unary(SQRT,b));
            E tail=divide(decay(b,cas_pow_int(c,2)),b);
            E body=mul(mul(c,unary(SQRT,divide(cas_pi(),b))),unary(ERF_FN,t));
            return weight(factor,positive(b,add(tail,body)));
        }
        if(left_inf){
            if(!isint(q,1) || !isint(g.p,1)) return 0;
            c=neg(c); b=neg(b); lo=neg(hi); hi=inf();
        }
        E L=power(lo,n),H=op(hi)==INF?hi:power(hi,n);
        if(!isint(sub(q,n),0) || !isint(sub(g.p,n),0)){
            if(!nil(lo) || slope) return 0;
            return weight(mul(v.c,unary(ABS,h.c)),crossing(q,n,g.p,b,c,hi));
        }
        y=divide(tilted(c,b,L,H),n);
        if(slope){
            E v0=op(H)==INF?(numeric(b,0,0)<=0?inf():positive(b,divide(decay(b,L),b))):
                mul(decay(b,L),short_moment(1,b,sub(H,L)));
            constant=divide(v0,n);
        }
    }else{
        if(v.u || left_inf || l<0 || (!nil(lo) && !(l>0))) return 0;
        y=algebraic(n,q,c,lo,hi);
        if(slope) constant=power_span(q,lo,hi);
    }
    y=mul(unary(ABS,h.c),y);
    if(slope) y=when(EQ,h.c,z(),weight(unary(ABS,offset),constant),y);
    return weight(v.c,y);
}

/* Between strictly positive limits, the upper gamma difference is
   regular for every real order. Do not use it on the negative real
   argument cut. For indeterminate rates, a positive shape admits the
   entire scaled representation instead. */
static E bounded(E q,E n,E b,E lo,E hi){
    if(!contains_kind(q,VAR) && !contains_kind(n,VAR) &&
       cas_exact_den(q)==1 && num(q)>0 && (isint(n,1) || isint(n,2))) return 0;
    E plain=power_span(q,lo,hi);
    if(nil(b)) return plain;
    if(nil(n)) return mul(decay(b,one()),plain);
    E s=divide(q,n),l=power(lo,n),h=power(hi,n);
    bool safe=numeric(b,0,0)>0 || op(b)==ABS || op(b)==EXP ||
              (op(b)==POW && cas_exact_den(right(b))==1 && num(right(b))>0 &&
               num(right(b))%2==0);
    E y;
    if(safe){
        E a=node(GAMMA_UPPER,s,mul(b,l)),c=node(GAMMA_UPPER,s,mul(b,h));
        y=divide(sub(a,c),mul(n,power(b,s)));
    }else if(numeric(s,0,0)>0)
        y=sub(moment_at(q,n,b,h),moment_at(q,n,b,l));
    else if(nil(q))
        y=divide(sub(unary(EINT,neg(mul(b,h))),unary(EINT,neg(mul(b,l)))),n);
    else return 0;
    if(contains_kind(n,VAR)) y=when(EQ,n,z(),mul(decay(b,one()),plain),y);
    return when(EQ,b,z(),plain,y);
}

E cas_cut76(E f,E x,E lo,E hi){
    bool ray=op(hi)==INF;
    if(!cas_sum_parameters(f,x) || contains_kind(f,IMAG) || contains_kind(f,INF) ||
       contains_kind(f,PIECE) || contains_kind(f,DIRAC)) return 0;
    if(nil(lo)) lo=z();
    if(contains_kind(f,ABS) && locate(f,x)){
        if(!ray && op(f)==ABS && !nil(lo) && !contains_kind(lo,INF)) return 0;
        E y=absolute(f,x,lo,hi);
        return y?y:radial(f,x,lo,hi,true);
    }
    if(!nil(lo) && op(lo)!=INF && !contains_kind(lo,INF)){
        if(!ray && contains_kind(lo,VAR) && numeric(gap(lo,hi),0,0)>0){
            E y=radial(f,x,hi,lo,false);
            return y?neg(y):0;
        }
        E y=radial(f,x,lo,hi,false);
        if(y) return y;
    }
    Form v={x,z(),one(),0,false};
    if(!read_form(&v,f,false,false) || !v.u) return 0;
    if(ray && nil(lo)) return oscillatory(v);
    E end=ray?lo:hi;
    if(op(v.u)!=EXP || !(numeric(end,0,0)>0) || !isfinite(numeric(end,0,0))) return 0;
    Form arg={x,z(),one(),0,false};
    if(!read_form(&arg,left(v.u),false,true)) return 0;
    if(!ray && !nil(lo)){
        if(!(numeric(lo,0,0)>0) || !(numeric(hi,0,0)>numeric(lo,0,0))) return 0;
        E y=bounded(add(v.p,one()),arg.p,v.reciprocal?arg.c:neg(arg.c),lo,hi);
        return weight(v.c,y);
    }
    if(isint(v.p,0) && (isint(arg.p,1)||isint(arg.p,2))) return 0;
    if(!ray && isint(arg.p,1) && cas_exact_den(v.p)==1 && num(v.p)>=0 && num(v.p)<=8) return 0;
    return weight(v.c,exponential(v,arg,end,ray));
}
