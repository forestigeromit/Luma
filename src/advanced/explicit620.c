/* Final real elementary form of logarithmic traces. Keep the compact
   trace for differentiation, further substitutions and exact zero
   checks. Displaying a sum must not change its integration constant.
   For a residue A+iB at u+iv (v>0) the pair contributes
   A log((t-u)^2+v^2) + 2B (pi/2 - atan((t-u)/v)).
   This is continuous on the entire real line, including t=u. */
#include "integrate.h"
enum { LIMIT=64 };
static E z(void) { return integer(0); }
static E o(void) { return integer(1); }
static E sq(E a) { return cas_pow_int(a,2); }
static bool zero(E a) { return isint(a,0); }
static E scale(E a,E b) { return isint(a,1)?b:mul(a,b); }
static E turn(int k,int j,int n) {
    j%=2*n;
    bool flip=j>n && k==SIN;
    if(j>n) j=2*n-j;
    if(2*j>n) { j=n-j; if(k==COS) flip=!flip; }
    E v=unary(k,mul(rat(j,n),cas_pi()));
    return flip?neg(v):v;
}

/* Split T^n=c. At each simple pole r, 1/Q'(r)=r/(n*c*Q_y(c)),
   with y=T^n. The same construction applies to Q(y) of degree two.
   For a geometric sum, first multiply by 1-sigma*T and exclude the
   artificial pole sigma. */
typedef struct { E t,rho,den; E *coeff; int n,sign,omit; } Orbit;
static E trace(Orbit *v) {
    int n=v->n;
    E rho=v->rho,t=v->t;
    E acc=z(),pi2=divide(cas_pi(),integer(2));
    for(int j=v->sign<0;j<=n;j+=2) {
        if((j==0 && v->omit==1) || (j==n && v->omit==-1)) continue;
        tick();
        E re=z(),im=z();
        for(int i=0;i<n;i++) if(!zero(v->coeff[i])) {
            E a=v->coeff[i];
            re=cas_add_mul(re,a,turn(COS,j*(i+1),n));
            im=cas_add_mul(im,a,turn(SIN,j*(i+1),n));
        }
        if(zero(re) && zero(im)) continue;
        E u=mul(rho,turn(COS,j,n)),d=sub(t,u);
        if(j==0 || j==n) {
            acc=cas_add_mul(acc,re,cas_log_abs(d));
            continue;
        }
        E b=mul(rho,turn(SIN,j,n));
        if(!zero(re)) {
            E norm=zero(u)?add(sq(t),sq(rho)):add(sq(d),sq(b));
            acc=cas_add_mul(acc,re,unary(LOG,norm));
        }
        if(!zero(im)) {
            E theta=sub(pi2,unary(ATAN,divide(d,b)));
            acc=cas_add_mul(acc,cas_scale(2,im),theta);
        }
    }
    return divide(acc,v->den);
}

static E branch(E *a,int n,E y,E dy,E t,int sign,int omit) {
    E radius=sign<0?neg(y):y;
    E rho=isint(radius,1)?o():n==2?unary(SQRT,radius):power(radius,rat(1,n));
    /* Factor a common real multiple outside the sum when possible.
       This keeps a simple monomial residue short for every degree. */
    E *w=scratch(n*sizeof *w);
    E leading=0;
    int count=0;
    for(int i=0;i<n;i++) {
        w[i]=a[i];
        if(zero(a[i])) continue;
        if(!isint(rho,1)) w[i]=mul(a[i],power(radius,rat(i+1,n)));
        count++; leading=w[i];
    }
    if(!count) return z();
    if(count==1) for(int i=0;i<n;i++) if(!zero(w[i])) w[i]=o();
    E den=cas_scale(n,mul(y,dy));
    if(zero(den)) return 0;
    Orbit v={t,rho,count==1?o():den,w,n,sign,omit};
    E result=trace(&v);
    return count==1?scale(divide(leading,den),result):result;
}
static E binomial(E p,E q,int n,E t) {
    E *a=scratch((n+1)*sizeof(E)),*d=scratch((n+1)*sizeof(E));
    int m=0;
    for(int i=0;i<=n;i++,q=right(q)) {
        d[i]=left(q);
        a[i]=p?left(p):z();
        if(p) p=right(p);
        if(i>0 && i<n && !zero(d[i])) m=m?-1:i;
    }
    if(p || !zero(a[n]) || zero(d[0]) || zero(d[n])) return 0;
    if(!m) {
        int s=cas_strict_sign(d[0]),r=cas_strict_sign(d[n]);
        if(!r) return 0;
        E y=divide(neg(d[0]),d[n]);
        if(!s) {
            if(n>10 || op(t)!=VAR || !contains_kind(d[0],VAR) ||
               contains_kind(d[0],IMAG) || depends(d[0],t)) return 0;
            E pos=branch(a,n,y,d[n],t,1,0),negv=branch(a,n,y,d[n],t,-1,0);
            if(!pos || !negv) return 0;
            return piece(node(r>0?LT:GT,d[0],z()),pos,negv);
        }
        return branch(a,n,y,d[n],t,-s*r,0);
    }
    if(m>0 && m*2==n) {
        E h=d[m],c=d[0],k=d[n],disc=sub(sq(h),cas_scale(4,mul(k,c)));
        if(cas_strict_sign(disc)!=1) return 0;
        E root=unary(SQRT,disc),sum=z();
        for(int j=0;j<2;j++) {
            E dy=j?neg(root):root;
            E y=divide(sub(dy,h),cas_scale(2,k));
            int s=cas_strict_sign(y);
            if(!s) {
                /* The product and sum determine the signs of the
                   two roots even when a radical comparison is opaque. */
                int a0=cas_strict_sign(c),ak=cas_strict_sign(k);
                if(!a0 || !ak) return 0;
                s=a0==ak?-ak*cas_strict_sign(h):j?-ak:ak;
                if(!s) return 0;
            }
            E *r=scratch(m*sizeof(E));
            for(int i=0;i<m;i++) r[i]=cas_add_mul(a[i],a[m+i],y);
            E v=branch(r,m,y,dy,t,s,0);
            if(!v) return 0;
            sum=add(sum,v);
        }
        return sum;
    }
    if(n==LIMIT || !cas_strict_sign(d[0])) return 0;
    int sigma=d[0]==d[1]?1:d[0]==neg(d[1])?-1:0;
    if(!sigma) return 0;
    for(int i=2;i<=n;i++) if(d[i]!=d[i%2]) return 0;
    for(int i=n;i>0;i--) a[i]=binary(sigma==1?SUB:ADD,a[i],a[i-1]);
    /* On the remaining roots, P may be reduced modulo Q. */
    E c=a[n];
    int matches=0;
    for(int i=0;i<=n;i++) if(a[i]==(sigma<0 && (n-i)%2?neg(c):c)) matches++;
    if(matches*2>n) for(int i=0;i<=n;i++)
        a[i]=binary(sigma<0 && (n-i)%2?ADD:SUB,a[i],c);
    int s=sigma<0 && (n+1)%2?-1:1;
    return branch(a,n+1,integer(s),neg(cas_scale(sigma,d[n])),t,s,sigma);
}

/* Specializing the constant to zero merges the poles at the origin.
   Resolve the Laurent polynomial before the simple-root trace is used.
   This is part of the value, so at(Ans,...) sees the exceptional case. */
E cas_binomial_zero620(E f) {
    E data=right(f),p=left(data),q=right(data),t=left(f);
    if(op(t)!=VAR || op(q)!=LIST || op(left(q))==LIST ||
       !contains_kind(left(q),VAR) || depends(q,t) || depends(p,t)) return f;
    int n=length(q)-1;
    if(n<3 || n>LIMIT || length(p)>n) return f;
    E c=left(q);
    for(int j=1;j<n;j++) {
        q=right(q);
        if(!zero(left(q))) return f;
    }
    E lead=left(right(q));
    if(!cas_strict_sign(lead) || cas_strict_sign(c)) return f;
    E value=z();
    for(int k=1-n;p;p=right(p),k++) {
        if(zero(left(p))) continue;
        E term=k?neg(divide(o(),cas_scale(-k,cas_pow_int(t,-k)))):cas_log_abs(t);
        value=cas_add_mul(value,left(p),term);
    }
    return piece(node(EQ,c,z()),divide(value,lead),f);
}

E cas_orbit621(E p,E q,int n,E t) {
    return binomial(p,q,n,t);
}

/* The one-position sparse encoding is t^s P(t)/(t^n+c t^e+d).
   Never de-sparsify a high degree or the two-coordinate conic chart. */
static bool dense(E *p,E *q) {
    E h=left(*q),l=nth(*q,1);
    if(length(l)!=1 || length(h)!=4) return false;
    int64_t n=num64(left(h));
    if(n>LIMIT || n<2 || scratch_available()<2600u+420u*(unsigned)n) return false;
    int64_t s=num64(left(l)),e=num64(nth(h,1));
    if(s<0 || s+length(*p)>n || e<1 || e>=n) return false;
    E y=cons(o(),0);
    for(int i=(int)n-1;i>=0;i--) y=cons(!i?nth(h,3):i==e?nth(h,2):z(),y);
    for(int i=0;i<s;i++) *p=cons(z(),*p);
    *q=y;
    return true;
}
static E unpack(E f,bool in_piece) {
    E data=right(f),p=left(data),q=right(data),t=left(f);
    if(op(q)!=LIST || contains_kind(t,IMAG)) return 0;
    if(!contains_kind(t,VAR)) {
        /* A real joining constant, not a stand-alone RootSum request.
           Require exact coefficients and a nonsingular argument. */
        if(!in_piece || op(t)!=NUM || op(left(q))==LIST ||
           (length(q)!=4 && length(q)!=5) || length(p)>=length(q)) return 0;
        for(E a=p;a;a=right(a)) if(op(left(a))!=NUM) return 0;
        for(E a=q;a;a=right(a)) if(op(left(a))!=NUM) return 0;
        if(!cas_exact_num(cas_list_poly(q,t))) return 0;
    }
    if(op(left(q))==LIST || length(q)>6) {
        extern E cas_orbit627(E,E,E);
        CasCheckpoint frame=cas_checkpoint();
        E value=cas_orbit627(p,q,t);
        scratch_release(frame.mem);
        if(value) return value;
        rewind_pool(frame.pool);
    }
    if(op(left(q))==LIST || length(q)>5) {
        extern E cas_pull_trace71(E,E,E);
        CasCheckpoint frame=cas_checkpoint();
        E y=cas_pull_trace71(p,q,t);
        scratch_release(frame.mem);
        if(y) return y;
        rewind_pool(frame.pool);
    }
    if(op(left(q))==LIST && !dense(&p,&q)) return 0;
    int n=length(q)-1;
    if(n<2 || n>LIMIT || scratch_available()<2500u+420u*n ||
       contains_kind(q,REAL) || contains_kind(p,REAL) ||
       contains_kind(p,IMAG) || contains_kind(q,IMAG)) return 0;
    /* For large traces expand only a sparse orbit and keep the
       exponent on each term small enough for safe re-entry. */
    if(n>24 && (length(p)>n || contains_kind(q,VAR))) return 0;
    E y=binomial(p,q,n,t);
    if(!y && n>=5) {
        extern E cas_dickson_log71(E,E,E);
        y=cas_dickson_log71(p,q,t);
    }
    if(!y && n==3) {
        extern E cas_cubic_log620(E,E,E);
        y=cas_cubic_log620(p,q,t);
    }
    if(!y && n>=2 && n<=ROOT_DEG && !contains_kind(p,VAR) && !contains_kind(q,VAR)) {
        extern E cas_split_log621(E,E,E);
        y=cas_split_log621(p,q,t);
    }
    if(y && contains_kind(y,REAL)) return 0;
    return y;
}
static E expand(E f,int depth,int *budget,bool in_piece) {
    if(!f || depth>44 || --*budget<=0) return f;
    int k=op(f);
    if(k<ADD) return f;
    if(k==SUB && op(left(f))==POLE_TRACE && pole_trace_complete(f)) {
        extern E cas_trace_quad711(E);
        CasCheckpoint frame=cas_checkpoint();
        E y=cas_trace_quad711(f);
        if(!y && scratch_available()>=7200) {
            extern E cas_trace_blocks732(E);
            cas_rewind(frame.mem,frame.pool);
            y=cas_trace_blocks732(f);
        }
        scratch_release(frame.mem);
        if(y && !contains_kind(y,REAL)) return retain_expr(frame.pool,y);
        rewind_pool(frame.pool);
        return f;
    }
    if(in_piece && (k==ADD || k==SUB)) {
        extern E cas_trace_join627(E);
        CasCheckpoint frame=cas_checkpoint();
        E y=cas_trace_join627(f);
        scratch_release(frame.mem);
        if(y && !contains_kind(y,REAL)) return retain_expr(frame.pool,y);
        rewind_pool(frame.pool);
    }
    if(k==ROOTSUM || k==ALG_ROOT) {
        CasCheckpoint frame=cas_checkpoint();
        extern E cas_root_explicit620(E);
        E y=k==ROOTSUM?unpack(f,in_piece):cas_root_explicit620(f);
        scratch_release(frame.mem);
        if(!y) { rewind_pool(frame.pool); return f; }
        return retain_expr(frame.pool,y);
    }
    if(k==FINITE_SUM || k==FINITE_PRODUCT || k==SUM_MOMENT || k==POLE_TRACE ||
       k==RAY_VALUE || (k==LIST && length(f)>64)) return f;
    E a=left(f),b=right(f);
    E u=expand(a,depth+1,budget,in_piece),v=expand(b,depth+1,budget,in_piece || k==PIECE);
    if(a==u && b==v) return f;
    if(k==NEG && op(a)==SUB && op(left(a))==POLE_TRACE) {
        extern E cas_flip732(E);
        E y=cas_flip732(u);
        if(y && !contains_kind(y,REAL)) return y;
    }
    if(k==ADD || k==SUB || k==MUL) {
        E y=binary(k,u,v);
        if(!contains_kind(y,REAL)) return y;
    }
    return node(k,u,v);
}
E cas_explicit620(E f) {
    if(scratch_available()<4096) return f;
    int budget=2400;
    return expand(f,0,&budget,false);
}
