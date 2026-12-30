/* Transcendental Risch reduction over Q(x).
   A Laurent polynomial in t=exp(u), or a polynomial in t=log(u), has
   rational coefficients. For u in Q(x), these can be reduced by exact
   linear algebra over Q. An unsupported extension, degree or inexact
   arithmetic must NOT be confused with an elementary-integrability proof. */
#include "qfield.h"

enum { DEG=8, N=DEG+1 };
typedef struct { E p[N],q[N]; int m,n; } Rat;
typedef struct { E c[2*DEG+1]; int low,high; } Laurent;
static E zero(void) { return integer(0); }
static E one(void) { return integer(1); }
static bool exact(E x) { return op(x)==NUM; }
static int max(int a,int b) { return a>b?a:b; }
static bool parts(E f,E x,Rat *r) {
    if(!rational_parts(f,x,r->p,&r->m,r->q,&r->n)) return false;
    for(int i=0;i<=r->m;i++) if(!exact(r->p[i])) return false;
    for(int i=0;i<=r->n;i++) if(!exact(r->q[i])) return false;
    return !isint(r->q[r->n],0);
}
static E polynomial(const E *p,int n,E x) {
    E r=zero();
    for(int i=n;i>=0;i--) if(!isint(p[i],0)) {
        E c=p[i];
        bool negative=num(c)<0;
        E t=negative?neg(c):c;
        if(i) t=mul(t,cas_pow_int(x,i));
        r=negative?sub(r,t):add(r,t);
    }
    return r;
}
/* Cancel a denominator introduced only for the RDE pole bound. */
static E quotient(E *p,int m,Rat *d,E x) {
    while(m>0 && isint(p[m],0)) m--;
    if(m>=d->n) {
        E t[N+1],q[N+1];
        memcpy(t,p,(m+1)*sizeof(E));
        for(int k=m-d->n;k>=0;k--) {
            q[k]=divide(t[k+d->n],d->q[d->n]);
            if(!exact(q[k])) goto keep;
            for(int i=0;i<d->n;i++) t[k+i]=cas_sub_mul(t[k+i],q[k],d->q[i]);
        }
        for(int i=0;i<d->n;i++) if(!isint(t[i],0)) goto keep;
        return polynomial(q,m-d->n,x);
    }
keep:
    rational_cancel(p,&m,d->q,&d->n);
    return divide(polynomial(p,m,x),polynomial(d->q,d->n,x));
}
static E append(E a,E b) {
    if(op(b)==ADD || op(b)==SUB)
        return binary(op(b),append(a,left(b)),right(b));
    return add(a,b);
}
/* Verify proportionality in Q[x] rather than guessing from sample points. */
static E constant_ratio(E u,E v,E x) {
    if(isint(v,0)) return 0;
    if(u==v) return one();
    E r=divide(u,v);
    if(!depends(r,x)) return r;
    Rat f;
    if(!parts(r,x,&f) || f.m!=f.n) return 0;
    E c=divide(f.p[f.m],f.q[f.n]);
    if(!exact(c)) return 0;
    for(int i=0;i<=f.m;i++) if(mul(f.q[i],c)!=f.p[i]) return 0;
    return c;
}

/* Each addition or multiplication is checked before it can become a row
   operation. Overflow in the CAS rational representation promotes to REAL. */
static bool addmul(E *p,E a,E b) {
    if(isint(a,0)||isint(b,0)) return true;
    E t=mul(a,b);
    if(!exact(t)) return false;
    *p=add(*p,t);
    return exact(*p);
}
enum { UNKNOWN, SOLVED, CONTRADICTION };
/* Exponential: y' + j h y = f, h = u'.
   Logarithmic: y' + c h   = f, h = u'/u, c an unknown constant.
   Write f=C/D, h=B/A. At a finite pole of y, differentiation raises
   the order by one. In the first case any pole of h has order >=2;
   in the second all poles of h are simple. Thus D is a common
   denominator bound for y, even without first making C/D coprime.
   Put y=Y/D. Clear denominators and compare coefficients of
     AD Y' - AD' Y + (j BD Y or c BD^2) = CAD.
   At infinity h=u' is either growing/constant or O(x^-2), so
   deg Y <= max(deg D,deg C+1). The log case has h=O(1/x). */
static __attribute__((noinline)) int rde_matrix(E f,E x,const Rat *h,int j,E *out,E *constant) {
    Rat v;
    if(!parts(f,x,&v)) return UNKNOWN;
    int degree=max(v.n,v.m+1), cols=degree+1+(!j);
    int len=max(h->n,h->m)+v.n;
    int rows=len+degree+1;
    E (*a)[cols+1]=scratch(rows*(cols+1)*sizeof(E));
    E *y=scratch(cols*sizeof(E));
    E P[2*N],Q[2*N],T[2*N];
    E z=zero();
    for(int i=0;i<2*N;i++) P[i]=Q[i]=T[i]=z;
    for(int i=0;i<rows;i++) for(int k=0;k<=cols;k++) a[i][k]=z;
    const E *A=h->q,*B=h->p;
    for(int i=0;i<=h->n;i++) for(int k=0;k<=v.n;k++) {
        if(!addmul(&P[i+k],A[i],v.q[k])) return UNKNOWN;
        if(k && !addmul(&Q[i+k-1],A[i],cas_scale(-k,v.q[k]))) return UNKNOWN;
    }
    for(int i=0;i<=h->m;i++) for(int k=0;k<=v.n;k++)
        if(!addmul(&T[i+k],B[i],v.q[k])) return UNKNOWN;
    for(int i=0;i<=len;i++) {
        if(j && !addmul(&Q[i],integer(j),T[i])) return UNKNOWN;
        for(int k=0;k<=degree;k++) {
            if(!addmul(&a[i+k][k],Q[i],one())) return UNKNOWN;
            if(k && !addmul(&a[i+k-1][k],P[i],integer(k))) return UNKNOWN;
        }
        if(!j) for(int k=0;k<=v.n;k++)
            if(!addmul(&a[i+k][cols-1],T[i],v.q[k])) return UNKNOWN;
        for(int k=0;k<=v.m;k++)
            if(!addmul(&a[i+k][cols],P[i],v.p[k])) return UNKNOWN;
    }
    int status=exact_solve(&a[0][0],rows,cols,y);
    if(status==SOLVED) {
        *out=quotient(y,degree,&v,x);
        if(!j) *constant=y[cols-1];
    }
    return status;
}

static int rde(E f,E x,const Rat *h,int j,E *out,E *constant) {
    int mem=scratch_mark();
    int result=rde_matrix(f,x,h,j,out,constant);
    scratch_release(mem);
    return result;
}

static E coeff(const Laurent *p,int d) {
    return d<p->low || d>p->high ? zero():p->c[DEG+d];
}
static void mono(Laurent *p,E c,int d) {
    p->low=p->high=d; p->c[d+DEG]=c;
}
static bool product(Laurent *a,const Laurent *b) {
    Laurent z={0};
    z.low=a->low+b->low; z.high=a->high+b->high;
    if(z.low< -DEG || z.high>DEG) return false;
    for(int i=z.low;i<=z.high;i++) z.c[i+DEG]=zero();
    for(int i=a->low;i<=a->high;i++)
        for(int j=b->low;j<=b->high;j++) {
            E *v=&z.c[i+j+DEG];
            *v=add(*v,mul(coeff(a,i),coeff(b,j)));
        }
    *a=z;
    return true;
}
static bool collect(E f,E t,Laurent *p,int depth) {
    tick();
    if(depth>14) return false;
    if(f==t) { mono(p,one(),1); return true; }
    if(!depends(f,t)) { mono(p,f,0); return true; }
    E a=left(f),b=right(f);
    int k=op(f);
    if(k<ADD || k>NEG || !collect(a,t,p,depth+1)) return false;
    if(k==NEG) {
        for(int i=p->low;i<=p->high;i++) p->c[DEG+i]=neg(coeff(p,i));
        return true;
    }
    Laurent q;
    if(k==POW) {
        if(!exact(b) || den(b)!=1 || num(b)<-DEG || num(b)>DEG) return false;
        if(p->low==p->high) {
            int n=p->low*num(b);
            if(n< -DEG || n>DEG) return false;
            mono(p,power(coeff(p,p->low),b),n);
            return true;
        }
        if(num(b)<1) return false;
        q=*p;
        for(int i=1;i<num(b);i++) if(!product(p,&q)) return false;
        return true;
    }
    if(!collect(b,t,&q,depth+1)) return false;
    if(k==DIV) {
        if(q.low!=q.high || isint(coeff(&q,q.low),0)) return false;
        mono(&q,divide(one(),coeff(&q,q.low)),-q.low);
        return product(p,&q);
    }
    if(k==MUL) return product(p,&q);
    int lo=p->low<q.low?p->low:q.low,hi=max(p->high,q.high);
    for(int i=lo;i<=hi;i++) p->c[DEG+i]=binary(k,coeff(p,i),coeff(&q,i));
    p->low=lo; p->high=hi;
    return true;
}

/* Pick the first generator, preferring the outer one in a tower. */
static E generator(E f,E x) {
    if(op(f)<ADD || !depends(f,x)) return 0;
    if(op(f)==EXP || op(f)==LOG) return f;
    E t=generator(left(f),x);
    return t?t:generator(right(f),x);
}
/* Rewrite exp(k*u) in terms of t=exp(u) when k is a small integer.
   Do not combine unrelated generators or replace a logarithm by a
   multivalued identity. */
static E extend(E f,E u,E t,E z,bool exp) {
    tick();
    if(f==t) return z;
    if(op(f)<ADD) return f;
    E a=left(f),b=right(f);
    if(exp && op(f)==EXP) {
        if(a==u) return z;
        if(op(a)==NEG && left(a)==u) return divide(one(),z);
        if(op(a)==MUL && right(a)==u && exact(left(a)) && den(left(a))==1)
            return power(z,left(a));
    }
    E p=extend(a,u,t,z,exp);
    E q=b?extend(b,u,t,z,exp):0;
    if(a==p && b==q) return f;
    return q?binary(op(f),p,q):unary(op(f),p);
}
static bool separate(E f,E x,E z,E *base,E *top) {
    if(!depends(f,z)) { *base=f; *top=one(); return true; }
    if(!depends(f,x)) { *base=one(); *top=f; return true; }
    int k=op(f);
    if(k!=MUL && k!=DIV && k!=NEG) return false;
    if(!separate(left(f),x,z,base,top)) return false;
    if(k==NEG) { *base=neg(*base); return true; }
    E a,b;
    if(!separate(right(f),x,z,&a,&b)) return false;
    *base=binary(k,*base,a); *top=binary(k,*top,b);
    return true;
}

/* Normal linear factors over Q(x)[z]. If L=z+a, D(L)=A L+B,
   subtract derivatives of c/L^k from highest pole order downwards.
   At a simple pole the differential residue must be a constant. */
static E linear_pole(E f,E x,E z,E h,bool exp,E *rest,bool *proved) {
    if(op(f)!=DIV) return 0;
    E deno=right(f);
    int m=1;
    if(op(deno)==POW) {
        E b=right(deno);
        if(!exact(b) || den(b)!=1 || num(b)<1 || num(b)>DEG) return 0;
        m=num(b); deno=left(deno);
    }
    Laurent p,q;
    if(!collect(deno,z,&q,0) || q.high!=1 || q.low<0 ||
       !collect(left(f),z,&p,0) || p.low<0) return 0;
    E scale=coeff(&q,1);
    if(isint(scale,0)) return 0;
    Rat r;
    if(!parts(scale,x,&r)) return 0;
    for(int i=0;i<=p.high;i++) if(!parts(coeff(&p,i),x,&r)) return 0;
    E a=divide(coeff(&q,0),scale);
    E L=add(z,a),A=exp?h:zero(),B=diff(a,x);
    B=exp?cas_sub_mul(B,h,a):add(B,h);
    if(!parts(a,x,&r) || !parts(B,x,&r) || (!r.m && isint(r.p[0],0))) return 0;
    /* Horner translation z=L-a, using ascending powers of L. */
    E c[N],d=cas_pow_int(scale,m);
    for(int i=0;i<N;i++) c[i]=zero();
    for(int i=p.high;i>=0;i--) {
        for(int k=p.high-i;k>0;k--) c[k]=cas_sub_mul(c[k-1],a,c[k]);
        c[0]=sub(divide(coeff(&p,i),d),mul(a,c[0]));
    }
    E answer=zero();
    for(int i=0;i<m-1;i++) {
        int k=m-i-1;
        if(isint(c[i],0)) continue;
        E ratio=constant_ratio(c[i],B,x);
        E v=ratio?divide(ratio,integer(-k)):divide(c[i],cas_scale(-k,B));
        if(!parts(v,x,&r)) return 0;
        answer=add(answer,divide(v,cas_pow_int(L,k)));
        c[i+1]=sub(c[i+1],sub(diff(v,x),mul(cas_scale(k,A),v)));
    }
    E residue=constant_ratio(c[m-1],B,x);
    if(!residue || !exact(residue)) {
        /* Only a nonconstant rational residue proves an obstruction.
           Unavailable coefficient arithmetic is inconclusive. */
        if(parts(divide(c[m-1],B),x,&r)) {
            if(r.m!=r.n && (r.m || !isint(r.p[0],0))) *proved=true;
            else if(r.m==r.n) {
                for(int i=0;i<r.n;i++) {
                    E lhs=mul(r.p[i],r.q[r.n]),rhs=mul(r.p[r.m],r.q[i]);
                    if(exact(lhs) && exact(rhs) && lhs!=rhs) *proved=true;
                }
            }
        }
        return 0;
    }
    if(!isint(residue,0))
        answer=cas_add_mul(answer,residue,cas_log_abs(L));
    E y=zero();
    for(int i=p.high;i>=m;i--) y=add(mul(y,L),c[i]);
    *rest=cas_sub_mul(y,residue,A);
    return answer;
}

/* For a denominator that does not split into the supported real blocks,
   try a rational primitive plus a constant multiple of log |D|. This
   includes derivatives with repeated irreducible poles. Failure says
   nothing about other logarithmic residues, so no obstruction is raised. */
static E single_residue(E f,E x) {
    E r=rational_int(f,x);
    if(r) return r;
    Rat a,h;
    if(!parts(f,x,&a) || a.n<1) return 0;
    h.n=a.n; h.m=a.n-1;
    for(int i=0;i<=a.n;i++) {
        h.q[i]=a.q[i];
        if(i) {
            h.p[i-1]=cas_scale(i,a.q[i]);
            if(!exact(h.p[i-1])) return 0;
        }
    }
    E c=0;
    if(rde(f,x,&h,0,&r,&c)!=SOLVED) return 0;
    if(isint(c,0)) return r;
    E d=polynomial(a.q,a.n,x);
    return cas_add_mul(r,c,cas_log_abs(d));
}

E risch_base(E f,E x) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E a=single_residue(f,x);
    if(!a) {
        rewind_pool(saved);
        a=residue_int(f,x);
        if(!a) rewind_pool(saved);
    }
    scratch_release(mem);
    return a;
}

static E reduce_poly(const Laurent *p,E x,E z,E h,bool exp,bool *proved) {
    Rat H;
    for(int i=p->low;i<=p->high;i++) if(!parts(coeff(p,i),x,&H)) return 0;
    if(!parts(h,x,&H) || (!H.m && isint(H.p[0],0))) return 0;
    E ans=zero(),base=coeff(p,0);
    if(exp) {
        for(int j=p->low;j<=p->high;j++) if(j && !isint(coeff(p,j),0)) {
            E y=0;
            int status=rde(coeff(p,j),x,&H,j,&y,NULL);
            if(status==CONTRADICTION) *proved=true;
            if(status!=SOLVED) return 0;
            ans=cas_add_mul(ans,y,cas_pow_int(z,j));
        }
    } else {
        if(p->low<0) return 0;
        /* Determine the otherwise free constant in the next higher
           coefficient while solving for a rational primitive here. */
        E rhs=coeff(p,p->high);
        for(int j=p->high;j>0;j--) {
            E y=0,c=0;
            int status=rde(rhs,x,&H,0,&y,&c);
            /* Logarithmic derivatives have no positive polynomial part
               in t. The coefficient system here is therefore necessary. */
            if(status==CONTRADICTION) *proved=true;
            if(status!=SOLVED) return 0;
            E high=integer(j+1);
            if(!isint(c,0)) ans=add(ans,mul(divide(c,high),power(z,high)));
            ans=cas_add_mul(ans,y,cas_pow_int(z,j));
            rhs=sub(coeff(p,j-1),mul(cas_scale(j,h),y));
        }
        base=rhs;
    }
    E tail=isint(base,0)?zero():risch_base(base,x);
    return tail?append(ans,tail):0;
}

/* Polynomial logarithmic coefficients in a nonzero exponential mode.
   Let T=exp(u), L=log(v), with nonconstant u,v in Q(x). For j != 0,
   a primitive of sum_i f_i L^i T^j requires rational coefficients y_i
   satisfying y_i' + j u' y_i = f_i - (i+1) (v'/v) y_(i+1).
   The homogeneous equation has no nonzero rational solution. In
   particular a higher L-degree cannot hide a missing coefficient. */
static E mixed(E f,E x,bool *proved) {
    E t=generator(f,x);
    if(!t) return 0;
    E z=var('5'),w=var('6');
    E a=extend(f,left(t),t,z,op(t)==EXP);
    E l=generator(a,x);
    if(!l || op(l)==op(t)) return 0;
    if(op(t)==LOG) { E swap=t; t=l; l=swap; }
    E u=left(t),v=left(l);
    if(op(v)==ABS) v=left(v);
    if(op(u)==MUL && exact(left(u)) && den(left(u))==1 &&
       num(left(u))>=-DEG && num(left(u))<=DEG) {
        u=right(u); t=unary(EXP,u);
    }
    Rat h,r;
    if(!parts(u,x,&r) || !parts(v,x,&r) || !parts(diff(u,x),x,&h) ||
       (!h.m && isint(h.p[0],0))) return 0;
    E g=divide(diff(v,x),v);
    if(!parts(g,x,&r) || (!r.m && isint(r.p[0],0))) return 0;
    Laurent p,q;
    if(!collect(extend(f,u,t,z,true),z,&p,0)) return 0;
    /* Check the entire input before using an obstruction. An unexamined
       term could contain a dependent exponential or a cancelling log. */
    bool coupled=false;
    for(int j=p.low;j<=p.high;j++) {
        E c=subst(coeff(&p,j),l,w);
        if(!collect(c,w,&q,0) || q.low<0) return 0;
        for(int i=q.low;i<=q.high;i++) if(!parts(coeff(&q,i),x,&r)) return 0;
        if(j && q.high) coupled=true;
    }
    if(!coupled) return 0;
    E ans=zero();
    for(int j=p.low;j<=p.high;j++) if(!isint(coeff(&p,j),0)) {
        E c=subst(coeff(&p,j),l,w);
        if(!collect(c,w,&q,0) || q.low<0) return 0;
        if(!j) {
            if(!q.high && !parts(c,x,&r)) return 0;
            E base=reduce_poly(&q,x,w,g,false,proved);
            if(!base) return 0;
            ans=append(ans,subst(base,w,l));
            continue;
        }
        E last=zero(),term=zero();
        for(int i=q.high;i>=0;i--) {
            E rhs=sub(coeff(&q,i),mul(cas_scale(i+1,g),last)),y=0;
            int state=rde(rhs,x,&h,j,&y,NULL);
            if(state==CONTRADICTION) *proved=true;
            if(state!=SOLVED) return 0;
            term=cas_add_mul(term,y,cas_pow_int(l,i));
            last=y;
        }
        ans=cas_add_mul(ans,term,cas_pow_int(t,j));
    }
    return ans;
}

/* For T=exp(U), L=log(v) suppose H=U' is polynomial in L of
   degree d>0. No nonzero power of T has a logarithmic derivative in
   the base field's logarithmic-derivative image (no positive L powers).
   A pole of y in L would give an unmatched pole of higher order in y'.
   Thus for y'+j H y=P(L) one can solve by descending degree. Every
   residual coefficient must vanish in Q(x), including the constant. */
static E exponential(E f,E x) {
    if(op(f)<ADD || !depends(f,x)) return 0;
    if(op(f)==EXP || (op(f)==POW && depends(right(f),x))) return f;
    E t=exponential(left(f),x);
    return t?t:exponential(right(f),x);
}
static E canonical(E f,E x) {
    if(exact(f)) return f;
    Rat r;
    if(!parts(f,x,&r)) return 0;
    if(!r.m && isint(r.p[0],0)) return zero();
    rational_cancel(r.p,&r.m,r.q,&r.n);
    E y=divide(polynomial(r.p,r.m,x),polynomial(r.q,r.n,x));
    return op(y)==REAL?0:y;
}
static E log_degree(E f,E x,bool *proved) {
    E t=exponential(f,x);
    if(!t) return 0;
    E u=op(t)==EXP?left(t):mul(right(t),unary(LOG,left(t)));
    E l=generator(u,x);
    if(op(l)!=LOG) return 0;
    E v=left(l),z=var('5'),w=var('6');
    if(op(v)==ABS) v=left(v);
    Rat r;
    if(!parts(v,x,&r)) return 0;
    E g=canonical(divide(diff(v,x),v),x);
    if(!g || isint(g,0)) return 0;
    Laurent h,p,q;
    if(!collect(subst(diff(u,x),l,w),w,&h,0) || h.low<0 || h.high<1) return 0;
    E a[N];
    for(int i=0;i<=h.high;i++) {
        a[i]=canonical(coeff(&h,i),x);
        if(!a[i]) return 0;
    }
    int d=h.high;
    while(d && isint(a[d],0)) d--;
    if(!d || !collect(subst(f,t,z),z,&p,0)) return 0;
    for(int j=p.low;j<=p.high;j++) {
        if(!collect(subst(coeff(&p,j),l,w),w,&q,0) || q.low<0) return 0;
        for(int i=q.low;i<=q.high;i++) if(!parts(coeff(&q,i),x,&r)) return 0;
    }
    E answer=zero();
    for(int j=p.low;j<=p.high;j++) if(!isint(coeff(&p,j),0)) {
        if(!collect(subst(coeff(&p,j),l,w),w,&q,0)) return 0;
        if(!j) {
            E y=reduce_poly(&q,x,w,g,false,proved);
            if(!y) return 0;
            answer=append(answer,subst(y,w,l));
            continue;
        }
        E b[N],sum=zero();
        for(int i=0;i<=q.high;i++) b[i]=coeff(&q,i);
        for(int i=q.high;i>=0;i--) {
            E rhs=canonical(b[i],x);
            if(!rhs) return 0;
            if(isint(rhs,0)) continue;
            if(i<d) { *proved=true; return 0; }
            int k=i-d;
            E y=canonical(divide(rhs,cas_scale(j,a[d])),x);
            if(!y) return 0;
            for(int m=0;m<d;m++) b[k+m]=sub(b[k+m],mul(integer(j),mul(a[m],y)));
            b[k]=sub(b[k],diff(y,x));
            if(k) b[k-1]=sub(b[k-1],mul(integer(k),mul(g,y)));
            sum=cas_add_mul(sum,y,cas_pow_int(l,k));
        }
        answer=cas_add_mul(answer,sum,cas_pow_int(t,j));
    }
    return answer;
}

static E tower(E f,E x,int level,bool *proved) {
    tick();
    E t=generator(f,x);
    if(!t) return risch_base(f,x);
    if(level>=4) return 0;
    bool exp=op(t)==EXP;
    E u=left(t),z=var('0'+level);
    if(exp && op(u)==MUL && exact(left(u)) && den(left(u))==1 &&
       num(left(u))>=-DEG && num(left(u))<=DEG) {
        u=right(u); t=unary(EXP,u);
    }
    if(!exp && op(u)==ABS) u=left(u);
    E h=diff(u,x);
    if(!exp) h=divide(h,u);
    if(isint(h,0)) return 0;
    E v=extend(f,u,t,z,exp);
    Rat check;
    bool elementary_base=parts(u,x,&check) && parts(h,x,&check) &&
                         (check.m || !isint(check.p[0],0));
    if(elementary_base) {
        int saved=mark();
        Laurent p;
        if(collect(v,z,&p,0) && (exp || p.low>=0)) {
            E y=reduce_poly(&p,x,z,h,exp,proved);
            if(y) return subst(y,z,t);
            if(*proved) return 0;
        }
        rewind_pool(saved);
        E rest=0;
        E pole=linear_pole(v,x,z,h,exp,&rest,proved);
        if(*proved) return 0;
        if(pole && collect(rest,z,&p,0)) {
            E y=reduce_poly(&p,x,z,h,exp,proved);
            if(y) return subst(add(pole,y),z,t);
            if(*proved) return 0;
        }
        rewind_pool(saved);
    }
    /* A differential pullback can lower the tower even if u itself
       contains earlier extensions. Never extend a non-elementarity
       certificate through a substitution whose field was not checked. */
    E a,b;
    if(separate(v,x,z,&a,&b)) {
        E c=constant_ratio(a,h,x);
        if(c) {
            bool ignored=false;
            E y=tower(exp?divide(b,z):b,z,level+1,&ignored);
            if(y) return mul(c,subst(y,z,t));
        }
    }
    if(elementary_base) {
        E tail=0;
        E y=normal_poles(v,x,z,h,exp,&tail,proved);
        if(y && !*proved) {
            if(isint(tail,0)) return subst(y,z,t);
            Laurent p;
            if(collect(tail,z,&p,0) && (exp || p.low>=0)) {
                E r=reduce_poly(&p,x,z,h,exp,proved);
                if(r) return subst(add(y,r),z,t);
            }
        }
    }
    return 0;
}
/* Descend through an inner generator instead of assuming the outer
   argument belongs to Q(x). For rational nonconstant u, x is algebraic
   over u. Locally both substitutions below have elementary inverses,
   so an exact obstruction in the transformed field is conclusive too. */
static E inner(E f,E x,bool nested) {
    if(op(f)<ADD || !depends(f,x)) return 0;
    bool ext=op(f)==LOG || op(f)==EXP;
    E t=inner(left(f),x,nested || ext);
    if(!t) t=inner(right(f),x,nested || ext);
    return t?t:(ext && nested?f:0);
}
static E descend(E f,E x,int level,bool *proved) {
    if(level>=3) return 0;
    E t=inner(f,x,false);
    if(!t) return 0;
    Rat r;
    E u=left(t),z=var('A'+level),a,b;
    if(!parts(u,x,&r)) return 0;
    E h=diff(u,x);
    if(!parts(h,x,&r) || (!r.m && isint(r.p[0],0))) return 0;
    E v=subst(f,t,z);
    if(!separate(v,x,z,&a,&b)) return 0;
    E c=constant_ratio(a,h,x);
    if(op(t)==EXP) {
        if(!c) return 0;
        b=divide(b,z);
    } else if(c) b=mul(b,unary(EXP,z));
    else c=constant_ratio(a,divide(h,u),x);
    if(!c || !exact(c) || isint(c,0)) return 0;
    int saved=mark();
    E y=tower(b,z,0,proved);
    if(!y && !*proved) {
        rewind_pool(saved);
        y=mixed(b,z,proved);
    }
    if(!y && !*proved) {
        rewind_pool(saved);
        y=descend(b,z,level+1,proved);
    }
    return y?mul(c,subst(y,z,t)):0;
}

static E phase(E f,E x) {
    if(op(f)<ADD) return 0;
    tick();
    int k=op(f);
    if(((k>=SIN && k<=TAN) || (k>=SINH && k<=TANH)) && depends(f,x)) return f;
    E p=phase(left(f),x);
    return p?p:phase(right(f),x);
}

/* For a rational function of one phase, use t=tan(u/2) or t=exp(u).
   The outer multiplier must be a constant times u', checked over Q(x).
   Results with a half-angle chart are local across odd multiples of pi. */
static E circular(E f,E x) {
    E p=phase(f,x);
    if(!p) return 0;
    E y=trig_int(f,x);
    if(y) return y;
    bool hyp=op(p)>=SINH;
    E u=left(p),t=var('7'),two=integer(2),s=power(t,two);
    E q=add(s,one()),d=hyp?mul(two,t):q;
    E sn=hyp?sub(s,one()):mul(two,t);
    E cs=hyp?q:sub(one(),s);
    E g=subst(f,unary(hyp?SINH:SIN,u),divide(sn,d));
    g=subst(g,unary(hyp?COSH:COS,u),divide(cs,d));
    g=subst(g,unary(hyp?TANH:TAN,u),divide(sn,cs));
    E a,b;
    if(!separate(g,x,t,&a,&b)) return 0;
    E c=constant_ratio(a,diff(u,x),x);
    if(!c || !exact(c)) return 0;
    E v=hyp?divide(b,t):divide(mul(two,b),q);
    y=risch_base(v,t);
    if(!y) y=tower_search(v,t);
    if(!y) return 0;
    E back=hyp?unary(EXP,u):unary(TAN,divide(u,two));
    return mul(c,subst(y,t,back));
}

static E logarithmic_derivative(E f,E x) {
    if(op(f)!=DIV) return 0;
    E u=right(f),p=left(f);
    int n=1;
    if(op(u)==POW && exact(right(u)) && den(right(u))==1 &&
       num(right(u))>=2 && num(right(u))<=32) {
        n=num(right(u)); u=left(u);
    }
    if(!depends(u,x) || op(u)==PIECE || op(u)==FACT) return 0;
    E d=diff(u,x);
    if(d!=p && op(d)==ADD && op(p)==ADD &&
        left(d)==right(p) && right(d)==left(p)) d=p;
    E c=constant_ratio(p,d,x);
    if(!c || !exact(c)) return 0;
    if(n==1) return mul(c,cas_log_abs(u));
    E scale=divide(c,integer(1-n));
    return exact(scale)?divide(scale,cas_pow_int(u,n-1)):0;
}

/* Keep a single allocation boundary around each independent method.
   A failed method can neither pin scratch blocks nor leak intermediate
   coefficients to the next candidate. Calls through the tables also
   keep large solver frames out of recursive sum traversal on SH. */
typedef E (*Decision)(E,E,bool *);
typedef E (*Construct)(E,E);
typedef struct { Decision decide; Construct construct; } Method;
static E initial(E f,E x,bool *proved) { return tower(f,x,0,proved); }
static E substitution(E f,E x,bool *proved) { return descend(f,x,0,proved); }
static const Method methods[]={
    {initial,NULL}, {mixed,NULL}, {log_degree,NULL}, {substitution,NULL},
    {hyperexp_int,NULL}, {multilogs_int,NULL}, {wave_rde,NULL}, {algexp_int,NULL},
    {NULL,radical_int}, {binomial_int,NULL}, {NULL,puiseux_int},
    {algebraic_int,NULL}, {kummer_int,NULL}, {NULL,biquad_int}, {radcomposite_int,NULL},
    {NULL,logarithmic_derivative}, {NULL,circular}, {sparse_rde,NULL}
};
static E integrate_sum(E f,E x,int depth,bool *proved) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    *proved=false;
    E y;
    for(unsigned i=0;i<sizeof methods/sizeof *methods;i++) {
        const Method *m=&methods[i];
        if(depth && m->decide==substitution) continue;
        y=m->decide?m->decide(f,x,proved):m->construct(f,x);
        scratch_release(mem);
        if(y) return retain_expr(saved,y);
        rewind_pool(saved);
        if(*proved) return 0;
    }
    bool sum=(op(f)==ADD || op(f)==SUB) && depth<5;
    bool objection=false;
    if(sum) {
        bool pa,pb;
        E a=integrate_sum(left(f),x,depth+1,&pa);
        E b=integrate_sum(right(f),x,depth+1,&pb);
        if(a && b) return binary(op(f),a,b);
        /* Two non-elementary remainders could cancel. */
        objection=(a && pb) || (b && pa);
        rewind_pool(saved);
    }
    if(depth<8) {
        E tail=0;
        y=tower_poles(f,x,&tail,proved);
        if(y && isint(tail,0)) return y;
        if(y && tail && tail!=f) {
            E r=integrate_sum(tail,x,depth+1,proved);
            if(r) return add(y,r);
        }
        rewind_pool(saved);
        if(*proved) return 0;
    }
    if(depth<=2) {
        y=tower_search(f,x);
        scratch_release(mem);
        if(y) return y;
        rewind_pool(saved);
    }
#ifdef CAS_GIII
    /* Use parity to avoid unnecessary jumps at half-angle chart cuts. */
    extern E risch_trig_extra(E,E);
    y=risch_trig_extra(f,x);
    scratch_release(mem);
    if(y) return retain_expr(saved,y);
    rewind_pool(saved);
#endif
    y=harmonic_int(f,x,proved);
    if(y || *proved) return y;
    y=tangent_int(f,x,proved);
    if(y) return y;
    *proved=*proved || objection;
    return 0;
}
/* Isolate rational multiples of logarithms before adjoining an
   exponential. On its real domain exp(q*ln(v)) is the positive branch
   v^q. Keeping |v| in ln(|v|) is essential on negative intervals. */
static E split_exponent(E f,E scale,E *rest) {
    tick();
    int k=op(f);
    if(k==ADD || k==SUB) {
        E a=split_exponent(left(f),scale,rest);
        E b=split_exponent(right(f),k==ADD?scale:neg(scale),rest);
        return mul(a,b);
    }
    if(k==NEG) return split_exponent(left(f),neg(scale),rest);
    if(k==MUL && exact(left(f))) {
        E t=mul(scale,left(f));
        if(exact(t)) return split_exponent(right(f),t,rest);
    }
    if(k==DIV && exact(right(f))) {
        E t=divide(scale,right(f));
        if(exact(t)) return split_exponent(left(f),t,rest);
    }
    if(k==LOG && op(left(f))!=NUM) return power(left(f),scale);
    *rest=add(*rest,mul(scale,f));
    return one();
}
static E algebraize(E f) {
    int k=op(f);
    if(k<ADD || k>ABS || (k>NEG && k<SIN)) return f;
    tick();
    E a=algebraize(left(f)),b=right(f)?algebraize(right(f)):0;
    if(k==EXP) {
        E rest=zero(),part=split_exponent(a,one(),&rest);
        if(!isint(part,1)) return mul(part,unary(EXP,rest));
    }
    if(a==left(f) && b==right(f)) return f;
    return b?binary(k,a,b):unary(k,a);
}
/* A degenerate conic sqrt((a*x+b)^2) has two real branches.
   Split at the exact zero and match the additive constants. This
   path only joins expressions known to be regular at the cut, so a
   divergent integral cannot get a finite endpoint difference. */
static E affine_cut(E f,E x,E *cut,E *linear) {
    int k=op(f);
    if(k<ADD || k>ABS) return 0;
    tick();
    if(k==ABS || k==SQRT) {
        Rat r;
        if(!parts(left(f),x,&r) || r.n || isint(r.q[0],0)) return 0;
        E a,b;
        if(k==ABS && r.m==1) {
            a=divide(r.p[1],r.q[0]);
            b=divide(r.p[0],r.q[0]);
            if(!exact(a) || !exact(b)) return 0;
            if(num(a)<0) { a=neg(a); b=neg(b); }
        } else if(k==SQRT && r.m==2) {
            E h=divide(r.p[2],r.q[0]);
            if(!exact(h) || num(h)<=0) return 0;
            a=unary(SQRT,h);
            if(!exact(a)) return 0;
            b=divide(divide(r.p[1],r.q[0]),mul(integer(2),a));
            if(!exact(b) || mul(b,b)!=divide(r.p[0],r.q[0])) return 0;
        } else return 0;
        if(isint(a,0)) return 0;
        *cut=divide(neg(b),a);
        *linear=add(mul(a,x),b);
        return exact(*cut)?f:0;
    }
    E y=affine_cut(left(f),x,cut,linear);
    return y?y:affine_cut(right(f),x,cut,linear);
}
static bool regular(E f) {
    tick();
    int k=op(f);
    if(k<ADD) return k==NUM || k==VAR || k==PI || k==EULER;
    if(k==NEG || k==SIN || k==COS || k==SINH || k==COSH || k==EXP)
        return regular(left(f));
    if(k==POW || k==DIV) {
        E b=right(f);
        return exact(b) && (k==DIV?num(b)!=0:(den(b)==1 && num(b)>=0)) &&
               regular(left(f));
    }
    return k>=ADD && k<=MUL && regular(left(f)) && regular(right(f));
}
static __attribute__((noinline)) E real_branches(E f,E x) {
    E cut=0,u=0,p=affine_cut(f,x,&cut,&u);
    if(!p || !regular(subst(f,p,var('~')))) return 0;
    E a=subst(f,p,neg(u)),b=subst(f,p,u);
    if(!regular(a) || !regular(b)) return 0;
    bool ignored=false;
    E l=integrate_sum(a,x,0,&ignored);
    if(!l || !regular(l)) return 0;
    E r=integrate_sum(b,x,0,&ignored);
    if(!r || !regular(r)) return 0;
    E delta=sub(subst(l,x,cut),subst(r,x,cut));
    if(!regular(delta)) return 0;
    return piece(node(LT,x,cut),l,add(r,delta));
}

/* Only a provably nonzero factor may carry a negative certificate
   back to the input. This covers positive real sums of constants without
   assuming algebraic independence of unrelated transcendental numbers. */
/* Coarse rational enclosures for comparing constants. On t>0,
   1-1/t <= log(t) <= t-1. The two bounds also work for t<1. */
static bool enclose(E c,E *lo,E *hi) {
    int k=op(c);
    E a=left(c);
    if(k==NUM) { *lo=*hi=c; return true; }
    if(k==PI) { *lo=rat(333,106); *hi=rat(22,7); return true; }
    if(k==EULER) { *lo=rat(19,7); *hi=rat(11,4); return true; }
    if(k==LOG && exact(a) && num(a)>0) {
        *lo=sub(one(),divide(one(),a)); *hi=sub(a,one());
        return exact(*lo) && exact(*hi);
    }
    if(k==SQRT && exact(a) && num(a)>0) {
        int n=(int)sqrt(scalar(a));
        if((int64_t)n*n*den(a)>num(a) ||
           (int64_t)(n+1)*(n+1)*den(a)<num(a)) return false;
        *lo=integer(n); *hi=integer(n+1); return true;
    }
    return false;
}
int cas_strict_sign(E c) {
    tick();
    int k=op(c);
    if(k==NUM) return (num(c)>0)-(num(c)<0);
    if(k==PI || k==EULER || k==BIGLIT) return 1;
    if(k<ADD) return 0;
    E a=left(c);
    if(k==LOG) {
        if(exact(a) && num(a)>0)
            return (num(a)>den(a))-(num(a)<den(a));
        /* For integer m, 2 < e < 3 decides the sign of ln(ln(m)). */
        if(op(a)==LOG && cas_exact_den(left(a))==1) {
            int m=num(left(a));
            return m>=3?1:m==2?-1:0;
        }
        return 0;
    }
    int sa=cas_strict_sign(a);
    if(k==NEG) return -sa;
    if(k==ABS) return sa!=0;
    if(k==POW && sa<0 && cas_exact_den(right(c))==1)
        return num(right(c))%2?-1:1;
    if(k==SQRT || (k==POW && op(right(c))==NUM)) return sa>0;
    if(k==EXP) return sa!=0 || isint(a,0);
    if(!sa || (k!=MUL && k!=DIV && k!=ADD && k!=SUB)) return 0;
    int sb=cas_strict_sign(right(c));
    if(k==MUL || k==DIV) return sa*sb;
    if(k==SUB && sa==sb) {
        E l,h,u,v;
        if(enclose(a,&l,&h) && enclose(right(c),&u,&v)) {
            E hi=sub(h,u),lo=sub(l,v);
            if(exact(hi) && num(hi)<0) return -1;
            if(exact(lo) && num(lo)>0) return 1;
        }
    }
    return sa==(k==ADD?sb:-sb)?sa:0;
}
/* On any real interval on which all logarithms exist, a sum and
   difference of log terms equals log of the absolute product. Only
   replace the whole factor after proving that product is constant. */
E risch_log_product(E f,int scale) {
    tick();
    int k=op(f);
    E a=left(f);
    if(k==LOG) {
        E p=op(a)==ABS?left(a):a;
        return scale==1?p:node(POW,p,integer(scale));
    }
    if(k!=ADD && k!=SUB && k!=NEG && k!=MUL && k!=DIV) return 0;
    E b=right(f);
    if(k==MUL || k==DIV) {
        if(k==MUL && op(a)==NUM) { E t=a; a=b; b=t; }
        if(op(b)!=NUM || isint(b,0)) return 0;
        E c=binary(k,integer(scale),b);
        if(cas_exact_den(c)!=1 || num(c)<-ROOT_DEG || num(c)>ROOT_DEG) return 0;
        return risch_log_product(a,num(c));
    }
    E p=risch_log_product(a,scale);
    if(!p) return 0;
    if(k==NEG) return node(DIV,one(),p);
    E q=risch_log_product(b,scale);
    return q?node(k==ADD?MUL:DIV,p,q):0;
}
static E log_factor(E f,E x) {
    E p=risch_log_product(f,1);
    QFrac v;
    if(!p || !qf_read(p,x,&v) || v.p.d || v.q.d || qp_zero(&v.p)) return 0;
    E c=unary(ABS,v.p.c[0]);
    if(op(c)!=NUM || isint(c,1)) return 0;
    return unary(LOG,c);
}
static E strip_constants(E f,E x,E *coef,bool inverse) {
    if(!depends(f,x) && cas_strict_sign(f)) {
        *coef=binary(inverse?DIV:MUL,*coef,f);
        return one();
    }
    if(op(f)==ADD || op(f)==SUB) {
        E c=log_factor(f,x);
        if(c) {
            *coef=binary(inverse?DIV:MUL,*coef,c);
            return one();
        }
    }
    if(op(f)==NEG) {
        *coef=neg(*coef);
        return strip_constants(left(f),x,coef,inverse);
    }
    if(op(f)!=MUL && op(f)!=DIV) return f;
    E a=strip_constants(left(f),x,coef,inverse);
    E b=strip_constants(right(f),x,coef,inverse!=(op(f)==DIV));
    return binary(op(f),a,b);
}
E risch_int(E f,E x,bool *proved) {
    int saved=mark();
    E g=algebraize(f);
    E y=integrate_sum(g,x,0,proved);
    if(!y && !*proved && f!=g) {
        rewind_pool(saved);
        y=integrate_sum(f,x,0,proved);
    }
    if(y) return retain_expr(saved,y);
    if(*proved) { rewind_pool(saved); return 0; }
    rewind_pool(saved);
    /* A birational substitution identifies the differential fields
       locally. It preserves negative certificates as well as primitives. */
    E t=var('~'),back=0;
    E v=puiseux_pullback(f,x,t,&back);
    if(v) {
        y=integrate_sum(algebraize(v),t,0,proved);
        if(y) return retain_expr(saved,subst(y,t,back));
        if(*proved) { rewind_pool(saved); return 0; }
    }
    rewind_pool(saved);
    y=expcurve_int(f,x,proved);
    if(y || *proved) return y;
    y=multicurve_exp(f,x,proved);
    if(y || *proved) return y;
    y=real_branches(f,x);
    if(y) return retain_expr(saved,y);
    rewind_pool(saved);
    if(op(f)==MUL || op(f)==DIV || op(f)==NEG) {
        E c=one();
        E a=strip_constants(f,x,&c,false);
        if(a!=f && !exact(c) && cas_strict_sign(c)) {
            y=integrate_sum(a,x,0,proved);
            if(y) return retain_expr(saved,mul(c,y));
        }
    }
    rewind_pool(saved);
    return 0;
}
