/* A normal prime Q=B+C*t in an exponential extension t'=H*t.
   Put L=H+C'/C, J=B'-L*B. Then Q'=L*Q+J, and J cannot vanish:
   otherwise t would be proportional to B/C. Reducing A/Q^m by the
   derivative of (A/J)/(1-m)*Q^(1-m) leaves

           ((D-(m-1)L)(A/J))/(m-1) / Q^(m-1).

   At order one the differential residue A_1/J must be constant by
   Liouville. Track its degree without computing any of the m-1 steps.
   In an ordered lower tower suppose D raises degree by at most h and
   D-jL raises it by exactly h for every j>0. The residue has degree
                   deg A - m*deg B - h.
   A nonzero degree is conclusive, even at arbitrarily large orders. */
#include "angle_field.h"

typedef struct { E wave,c,rate; int d; bool high; } Term;
typedef struct { E b; int n; Term v[8]; } Terms;

/* Keep the lower coefficients unevaluated until their field and common
   real interval have been certified. Unrecognized waves fail conversion. */
static bool collect(Terms *s,E f,bool minus) {
    tick();
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==NEG) return collect(s,a,!minus);
    if(k==ADD || k==SUB) return collect(s,a,minus) && collect(s,b,minus^(k==SUB));
    E t=0,c=f,*slot=&s->b;
    if(k==EXP) { t=f; c=integer(1); }
    else if(k==MUL && op(a)==EXP) { t=a; c=b; }
    else if(k==MUL && op(b)==EXP) { t=b; c=a; }
    if(t) {
        int i=0;
        while(i<s->n && s->v[i].wave!=t) i++;
        if(i==8) return false;
        if(i==s->n) s->v[s->n++].wave=t;
        slot=&s->v[i].c;
    }
    *slot=node(minus?SUB:ADD,*slot?*slot:integer(0),c);
    return true;
}
static bool degree(Field *k,E a,int *d) {
    if(k->lower) {
        Frac *v=scratch_try(sizeof *v);
        if(!v || !field_expand(k->lower,a,v) || k->lower->bad) return false;
        *d=v->p.d-v->q.d;
    } else {
        QFrac *v=scratch_try(sizeof *v);
        if(!v || !qf_read(a,k->x,v)) return false;
        *d=v->p.d-v->q.d;
    }
    return true;
}

static bool obstruction(Field *k,Term *t,E a,E b,int64_t m,int shift) {
    int da,db,h=k->lower?0:t->d;
    if(k->bad || isint(a,0) || h<0 || !degree(k,a,&da) || !degree(k,b,&db))
        return false;
    return (db && m>INT32_MAX) || da-h-shift*(db+h)!=m*db;
}
static void reset(Field *k,int mem,int saved) {
    cas_rewind(mem,saved);
    for(Field *p=k;p;p=p->algebraic?NULL:p->lower) p->bad=false;
}
/* A large order can overflow even small exact coefficients during
   expansion. Write the numerator A=A0+p*A1 with p=1-m. Center the
   integer digits, preserving this equality exactly. Split arithmetic
   only: p inside a denominator, power or function stays numeric. */
bool risch_order_digits(E f,int64_t n,E *a,E *b) {
    tick();
    int k=op(f);
    *a=f; *b=0;
    if(k==NUM || k==WIDE) {
        int64_t u=num64(f),s=u/n,r=u%n;
        if(r>n/2) { s++; r-=n; }
        if(r< -n/2) { s--; r+=n; }
        if(!s) return true;
        if(s>INT32_MAX || s< -INT32_MAX || r>INT32_MAX || r< -INT32_MAX) return false;
        int q=k==NUM?den(f):1;
        *a=rat((int)r,q); *b=rat(-(int)s,q);
        return true;
    }
    if(k<ADD || k>NEG || k==POW) return true;
    E u,v,h=right(f),w=0;
    if(!risch_order_digits(left(f),n,&u,&v)) return false;
    if(k!=NEG && k!=DIV && !risch_order_digits(h,n,&h,&w)) return false;
    if(!v && !w) return true;
    *a=node(k,u,h);
    if(k==MUL && w) {
        if(v) return false;
        *b=node(MUL,u,w);
    } else if(k==ADD || k==SUB) *b=node(k,v?v:integer(0),w?w:integer(0));
    else *b=node(k,v,h);
    return true;
}
static E coeff(Field *k,const Frac *z,int i) {
    return i>z->p.d?integer(0):field_calc(k,DIV,z->p.c[i],z->q.c[0]);
}
/* Recover a polynomial V(t) from A1=V*DQ, checking A0=Q*DV
   independently. Synthetic division starts at the leading term since
   g=C'+H*C cannot vanish for nonzero C. Thus no guess about digits
   can pass the test unless V*Q^p is an actual primitive. */
static E lifted(Field *k,Term *t,E b,E a,E q,int64_t m,bool *proved) {
    E u,v;
    if(!risch_order_digits(a,m-1,&u,&v) || !v) return 0;
    Frac *r=scratch_try(2*sizeof *r);
    if(!r || !field_expand(k,v,r) || r->q.d || !r->p.d ||
       !field_expand(k,u,r+1) || r[1].q.d || r[1].p.d>r->p.d) return 0;
    E db=field_diff(k,b),c=t->c;
    E g=field_calc(k,ADD,field_diff(k,c),field_calc(k,MUL,t->rate,c));
    E y=integer(0),w=y,dw=y;
    for(int i=r->p.d;i>0;i--) {
        E h=field_calc(k,SUB,coeff(k,r,i),field_calc(k,MUL,db,w));
        E d=field_calc(k,SUB,coeff(k,r+1,i),field_calc(k,MUL,b,dw));
        w=field_calc(k,DIV,h,g);
        E rate=field_calc(k,MUL,integer(i-1),t->rate);
        dw=field_calc(k,ADD,field_diff(k,w),field_calc(k,MUL,rate,w));
        d=field_calc(k,SUB,d,field_calc(k,MUL,c,dw));
        if(k->bad || !isint(d,0)) return 0;
        y=cas_add_mul(w,y,t->wave);
    }
    E h=field_calc(k,SUB,coeff(k,r,0),field_calc(k,MUL,db,w));
    E d=field_calc(k,SUB,coeff(k,r+1,0),field_calc(k,MUL,b,dw));
    if(k->bad || !isint(h,0)) return 0;
    if(isint(d,0)) return mul(y,power(q,integer64(1-m)));
    *proved=obstruction(k,t,d,b,m,0);
    return 0;
}

/* The simplifier may have turned t^j into exp(jP). Check an exact
   rational-function ratio, not equality of phase derivatives. */
static E polynomial(E f,E t,E x) {
    tick();
    int k=op(f);
    if(k==EXP && f!=t) {
        Field base={.x=x};
        E u=field_value(&base,left(f));
        E j=field_calc(&base,DIV,u,left(t));
        if(!base.bad && cas_exact_den(j)==1 && num(j)>0 && num(j)<=DF_MAX)
            return node(POW,t,j);
    }
    if(k<ADD || k>NEG) return f;
    E u=polynomial(left(f),t,x),v=right(f);
    if(v && k!=POW) v=polynomial(v,t,x);
    return node(k,u,v);
}

/* t=exp(P), P nonconstant rational. It remains transcendental over
   the certified primitive tower: a logarithmic derivative equal to
   jP' descends on leading coefficients to C(x), impossible at a pole
   of P (including infinity). Thus D-jL preserves primitive degree:
   losing the leading term would give just such a logarithmic derivative
   after dividing the leading coefficient by lc(C)^j. Over C(x), use
   degree at infinity instead if P' dominates D (which drops degree). */
static E single(Field *k,Term *t,E b,E a,E q,int64_t m,bool *proved) {
    Frac *z=scratch_try(sizeof *z);
    k->t=t->wave;
    a=polynomial(a,k->t,k->x);
    if(m>4 && depends(a,t->wave)) {
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        E y=lifted(k,t,b,a,q,m,proved);
        if(y || *proved) { scratch_release(mem); return y; }
        reset(k,mem,saved);
    }
    if(!z || !field_expand(k,a,z) || z->q.d || z->p.d>m) return 0;
    if(z->p.d && m>INT32_MAX) return 0;
    int shift=0;
    E u=coeff(k,z,0),prefix=integer(0);
    if(k->bad) return 0;
    if(z->p.d || m==1) {
        E l=field_calc(k,ADD,t->rate,field_calc(k,DIV,field_diff(k,t->c),t->c));
        E j=field_calc(k,SUB,field_diff(k,b),field_calc(k,MUL,l,b));
        /* For A=R+QT put V=R/((1-m)J). Removing D(V Q^(1-m))
           leaves [T-DV-(1-m)LV]/Q^(m-1). Synthetic division by Q
           drops the numerator degree, so the cost depends on that
           degree, never on the size of m. */
        if(z->p.d>1) {
            E *p=z->p.c;
            for(int i=0;i<=z->p.d;i++) p[i]=coeff(k,z,i);
            z->q.c[0]=integer(1);
            while(z->p.d>1) {
                E w=integer(0);
                for(int i=z->p.d;i>0;i--) {
                    E d=field_calc(k,SUB,p[i],field_calc(k,MUL,b,w));
                    p[i]=w;
                    w=field_calc(k,DIV,d,t->c);
                }
                E scale=integer(1-(int)m--);
                E r=field_calc(k,SUB,p[0],field_calc(k,MUL,b,w));
                E h=field_calc(k,DIV,r,j);
                E v=field_calc(k,DIV,h,scale);
                E d=field_calc(k,ADD,field_diff(k,v),field_calc(k,MUL,l,h));
                p[0]=field_calc(k,SUB,w,d);
                if(k->bad) return 0;
                prefix=cas_add_mul(prefix,v,power(q,scale));
                z->p.d--;
            }
            u=p[0];
        }
        /* A=u+v*t = (u-b*v/c)+(v/c)Q. */
        E v=field_calc(k,DIV,coeff(k,z,1),t->c);
        E r=field_calc(k,SUB,u,field_calc(k,MUL,b,v));
        if(k->bad) return 0;
        if(m==1) {
            E w=field_calc(k,DIV,r,j);
            E rem=field_calc(k,SUB,v,field_calc(k,MUL,l,w));
            E dw=field_diff(k,w);
            if(k->bad) return 0;
            if(!isint(dw,0)) { *proved=true; return 0; }
            E y=isint(rem,0)?integer(0):rational_int(rem,k->x);
            return y?add(prefix,cas_add_mul(y,w,cas_log_abs(q))):0;
        }
        /* Avoid expanding the derivative of r/J. With p=1-m,
           R=(u-bv)/p and V=R/J, the derivative of V Q^p leaves
           (v-L p V-V')/Q^(m-1). Form its numerator over J^2 using
           vJ-L p R = v B'-L u. The extra denominator has degree
           2*(deg B+h); only its numerator needs field arithmetic. */
        E p=integer(1-(int)m);
        E rem=field_calc(k,SUB,field_calc(k,MUL,field_diff(k,b),v),field_calc(k,MUL,l,u));
        r=field_calc(k,DIV,r,p);
        E delta=field_calc(k,SUB,rem,field_diff(k,r));
        u=field_calc(k,ADD,field_calc(k,MUL,delta,j),field_calc(k,MUL,r,field_diff(k,j)));
        if(k->bad) return 0;
        if(isint(u,0)) {
            E w=field_calc(k,DIV,r,j);
            return k->bad?0:cas_add_mul(prefix,w,power(q,p));
        }
        shift=2;
        m--;
    }
    *proved=obstruction(k,t,u,b,m,shift);
    return 0;
}

E risch_moving_den(E f,E x,E lo,E hi,bool *proved) {
    E q=op(f)==DIV?right(f):f,a=op(f)==DIV?left(f):integer(1);
    int64_t m=1;
    if(op(q)==POW) {
        E p=right(q);
        if(op(p)!=WIDE && (cas_exact_den(p)!=1)) return 0;
        m=num64(p);
        if(m==INT64_MIN) return 0;
        if(op(f)!=DIV) m=-m;
        if(m<1) return 0;
        q=left(q);
    }
    else if(op(f)!=DIV) return 0;
    if(op(q)!=ADD && op(q)!=SUB) return 0;
    Terms *s=scratch_try(sizeof *s);
    if(!s || !collect(s,q,false) || !s->n) return 0;
    E lower=a;
    if(m>INT32_MAX && s->n==1) {
        E h,w;
        if(risch_order_digits(a,m-1,&h,&w) && w) lower=node(ADD,h,w);
    }
    for(int i=0;i<s->n;i++) lower=node(ADD,lower,s->v[i].c);
    if(s->b) lower=node(ADD,lower,s->b);
    AngleField *extra=angle_field(lower,x,lo,hi);
    Field k=extra?extra->k:(Field){.x=x};
    E b=s->b?field_value(&k,s->b):integer(0);
    QFrac *r=scratch_try(sizeof *r);
    if(k.bad || !r) return 0;
    int high=0,max=0,count=0;
    bool repeated=false;
    for(int i=0;i<s->n;i++) {
        Term *t=s->v+i;
        t->c=field_value(&k,t->c);
        if(k.bad || isint(t->c,0)) return 0;
        E p=left(t->wave);
        if((t->high=op(p)==EXP)) { high++; p=left(p); }
        if(!qf_read(p,x,r) || !qf_deriv(r,r) || qp_zero(&r->p)) return 0;
        t->rate=qf_expr(r,x);
        t->d=r->p.d-r->q.d;
        if(!i || t->d>max) { max=t->d; count=0; }
        if(t->d==max) count++;
        /* Distinct characters, including possible rational multiples.
           Never infer independence merely from different expressions. */
        for(int j=0;j<i;j++) if(t->high==s->v[j].high) {
            E d=field_calc(&k,SUB,t->rate,s->v[j].rate);
            if(k.bad) return 0;
            if(!isint(d,0)) continue;
            E u=left(s->v[j].wave);
            if(t->high) u=left(u);
            d=field_calc(&k,SUB,p,u);
            if(k.bad || op(d)!=NUM || isint(d,0)) return 0;
            /* For exp(exp(P+q)) the inner rates are multiples of
               exp(q). Distinct rational q give Q-linear independence:
               clear denominators and use transcendence of exp(1/N).
               Ordinary exp(P+q) instead share one Laurent character. */
            if(!t->high) repeated=true;
        }
    }
    if(repeated) {
        E rate=s->v[0].rate;
        if(high || !isint(b,0) || op(a)!=NUM || op(rate)!=NUM) return 0;
        for(int i=0;i<s->n;i++)
            if(s->v[i].rate!=rate || op(s->v[i].c)!=NUM) return 0;
        /* Rational amplitudes and distinct rational translates ensure
           Q is nonzero. DQ=rate*Q gives a compact exact primitive. */
        E n=integer64(-m);
        return mul(divide(a,mul(n,rate)),power(q,n));
    }
    if(s->n==1 && !high) {
        if(isint(b,0)) return 0;
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        E y=single(&k,s->v,b,a,q,m,proved);
        if(y || *proved || (op(a)!=ADD && op(a)!=SUB)) return y;
        /* A lower-field summand can introduce J-denominators at each
           reduction step. Isolate it only when the other summand is
           CERTIFIED elementary. Two obstructions could cancel. */
        E u=left(a),v=right(a);
        if(depends(v,s->v->wave)) { E w=u; u=v; v=w; }
        if(depends(u,s->v->wave) && !depends(v,s->v->wave)) {
            reset(&k,mem,saved);
            bool ignore=false;
            v=field_value(&k,v);
            if(obstruction(&k,s->v,v,b,m,0) && single(&k,s->v,b,u,q,m,&ignore))
                *proved=true;
        }
        return 0;
    }
    a=field_value(&k,a);
    if(k.bad || isint(a,0)) return 0;

    /* The lower exponentials form a Laurent lattice of rational phases
       modulo constants. Order a basis lexicographically; D does not
       increase degree. exp(exp(P_i)) are independent over that lattice:
       a nontrivial integer combination of P_i' exp(P_i) has positive
       degree for some ordering, impossible for a logarithmic derivative.
       With two such waves take one for t and grade by another. Then
       h=0 and deg B=1. With just one, order exp(P) positively, so H
       dominates and h>0. A nonzero scalar summand ensures deg B>=0.
       With none, a unique largest derivative degree isolates a phase
       outside the rational span of the others. Use it for t, ordering
       some other character positively; h=0 and deg B>0. At h=0 the
       same leading-coefficient argument applies, with the monomial's
       own logarithmic derivative included. */
    if(high==1 && isint(b,0)) {
        /* Without a scalar summand the leading character of B might
           cancel -h/m. Exclude this relation in the full lattice. */
        if(s->n==1 || m>INT32_MAX) return 0;
        int j=0;
        while(!s->v[j].high) j++;
        for(int i=0;i<s->n;i++) if(i!=j) {
            E d=field_calc(&k,MUL,integer((int)m),s->v[i].rate);
            d=field_calc(&k,ADD,d,s->v[j].rate);
            if(k.bad || isint(d,0)) return 0;
        }
    }
    *proved=high || count==1;
    return 0;
}
