/* Principal parts for sparse polynomial products. Ordinary factors need
   not be coprime or square-free. A row [k,n,c,...] denotes H(X)^k,
   H(X)=sum c X^n in descending degree. A leading [0,s] denotes
       t^s P(t)/product H(t)^k.
   On [0,s,a,b] set v=t^2, Q=v^2-1, X=b+a v/Q, N=sum k deg H.
   The rational differential has coefficient
       P(v)(1+v^2) Q^s / (Q^N product H(X)^k).
   A fifth entry c adds Y=c(1+v^2)/Q. Then [k,[B],H] denotes
   (H(X)+Y B(X))^k with B,H stored as power-coefficient pairs.
   At a distinct finite pole r let c_j(r) be the coefficient of
   z^(-1-j) of this fraction at r+z. As in risch_principal_parts.c
   return the logarithms and the finite sum of rational principal
   parts separately. A certified upper bound on pole order suffices:
   excess coefficients are zero. No expansion up to degree N. */
#include "qfield.h"
static bool index_ok(E a) {
    return (op(a)==WIDE || (cas_exact_den(a)==1)) && num64(a)>=0;
}
static bool coeff(E a) { return op(a)==NUM || op(a)==WIDE; }
typedef struct { E deg[ROOT_DEG],c[ROOT_DEG]; int len; } Terms;
static bool term(Terms *p,E n,E scale) {
    if(!coeff(scale)) return false;
    int i=0;
    while(i<p->len && num64(p->deg[i])>num64(n)) i++;
    if(i<p->len && p->deg[i]==n) {
        p->c[i]=add(p->c[i],scale);
        return coeff(p->c[i]);
    }
    if(p->len==ROOT_DEG) return false;
    for(int j=p->len++;j>i;j--) { p->deg[j]=p->deg[j-1]; p->c[j]=p->c[j-1]; }
    p->deg[i]=n; p->c[i]=scale;
    return true;
}
static bool add_terms(Terms *p,E f,E x,E scale,E y) {
    tick();
    E l=left(f),r=right(f);
    int k=op(f);
    if(y && f==y) return term(p+1,integer(0),scale);
    if(y && k==MUL && (l==y || r==y))
        return add_terms(p+1,l==y?r:l,x,scale,0);
    if(k==ADD || k==SUB)
        return add_terms(p,l,x,scale,y) && add_terms(p,r,x,k==ADD?scale:neg(scale),y);
    if(k==NEG) return add_terms(p,l,x,neg(scale),y);
    if(k==MUL && coeff(l)) {
        E h=mul(scale,l);
        return coeff(h) && add_terms(p,r,x,h,y);
    }
    E n=f==x?integer(1):k==POW && l==x && index_ok(r)?r:0;
    if(!n) {
        if(!coeff(f)) return false;
        scale=mul(f,scale); n=integer(0);
        if(!coeff(scale)) return false;
    }
    return term(p,n,scale);
}
static E packed(const Terms *p) {
    E r=0;
    for(int i=p->len-1;i>=0;i--) if(!isint(p->c[i],0))
        r=cons(p->deg[i],cons(p->c[i],r));
    return r;
}
static int64_t degree(E h,E b) {
    int64_t d=h?num64(left(h)):0;
    if(b && num64(left(b))>=d) {
        d=num64(left(b));
        if(d==INT64_MAX) return 0;
        ++d;
    }
    return d;
}
static bool factor(E f,E x,E *rows,int64_t *total,Terms *terms,E y) {
    tick();
    if(op(f)==MUL && !coeff(left(f)))
        return factor(left(f),x,rows,total,terms,y) && factor(right(f),x,rows,total,terms,y);
    E k=integer(1);
    if(op(f)==POW && left(f)!=x) { k=right(f); f=left(f); }
    if(!index_ok(k) || isint(k,0)) return false;
    terms->len=0;
    if(y) terms[1].len=0;
    if(!add_terms(terms,f,x,integer(1),y)) return false;
    E h=packed(terms),b=y?packed(terms+1):0;
    int64_t d=degree(h,b);
    if(!d || d>(INT64_MAX-*total)/num64(k)) return false;
    *total+=d*num64(k);
    *rows=cons(cons(k,b?cons(b,h):h),*rows);
    return true;
}
E cas_gap_factors(E f,E x,int64_t *total) {
    Terms t;
    E rows=0;
    *total=0;
    return factor(f,x,&rows,total,&t,0)?rows:0;
}
E cas_gap_mixed(E f,E x,E y,int64_t *total) {
    Terms t[2];
    E rows=0;
    *total=0;
    return factor(f,x,&rows,total,t,y)?rows:0;
}
bool cas_gap_marker(E q) {
    return op(q)==LIST && op(left(q))==LIST && isint(left(left(q)),0);
}
static bool read_terms(E row,int *count,int64_t *lo) {
    *count=0;
    for(;row;row=right(right(row))) {
        E power=left(row),c=left(right(row));
        if(!index_ok(power) || !coeff(c) || isint(c,0) ||
           (*count && num64(power)>=*lo) || ++*count>ROOT_DEG) return false;
        *lo=num64(power);
    }
    return true;
}
/* For H+Y B use its norm H^2-c^2(1+4(X-b)^2/a^2) B^2.
   The norm times Q^(2d) is the product of the two homogenized
   polynomials, hence bounds multiplicities on either sheet, including
   at infinity. At Q=0, X has a simple pole and a degree loss of
   2d-deg(norm) gives a separate bound. Only the nonzero support
   is needed, and only during validation. */
static bool square_add(Terms *p,E f,E scale,int shift) {
    if(!coeff(scale)) return false;
    if(isint(scale,0)) return true;
    for(E i=f;i;i=right(right(i))) for(E j=i;j;j=right(right(j))) {
        tick();
        E c=mul(left(right(i)),left(right(j)));
        if(i!=j) c=add(c,c);
        int64_t n=num64(left(i))+num64(left(j))+shift;
        if(!term(p,integer64(n),mul(scale,c))) return false;
    }
    return true;
}
static __attribute__((noinline)) bool norm_support(E hdr,E h,E b,int64_t d,int *n,int64_t *lo,int64_t *loss) {
    Terms t={.len=0};
    E a=nth(hdr,2),u=nth(hdr,3),c=nth(hdr,4);
    E z=neg(mul(c,c)),q=divide(cas_scale(4,z),mul(a,a));
    if(!square_add(&t,h,integer(1),0) || !square_add(&t,b,q,2) ||
       !square_add(&t,b,mul(integer(-2),mul(q,u)),1) ||
       !square_add(&t,b,cas_add_mul(z,q,mul(u,u)),0)) return false;
    *n=0;
    for(int i=0;i<t.len;i++) if(!isint(t.c[i],0)) {
        if(!*n) *loss=2*d-num64(t.deg[i]);
        ++*n;
        *lo=num64(t.deg[i]);
    }
    return *n>0;
}

/* At t=infinity, X=b+O(1/t^2), Y=c+2c(X-b)^2/a^2+...
   A zero on the conjugate sheet need not lower the degree here.
   Any nonzero Taylor coefficient modulo a good prime gives an
   upper bound on the true order. Otherwise keep the norm bound. */
enum { PRIME=8191 };
static int pow_mod(int a,int64_t n) {
    int r=1;
    while(n) {
        if(n&1) r=r*a%PRIME;
        n>>=1; a=a*a%PRIME;
    }
    return r;
}
static int image(E x) {
    int d=op(x)==WIDE?1:den(x)%PRIME;
    return d?((int)(num64(x)%PRIME)+PRIME)*pow_mod(d,PRIME-2)%PRIME:-1;
}
static int64_t drop_bound(E hdr,E h,E b,int64_t bound) {
    if(!bound) return 0;
    int a=image(nth(hdr,2)),u=image(nth(hdr,3)),c=image(nth(hdr,4));
    if(a<=0 || u<0 || c<0) return bound;
    int v[3]={0};
    for(int k=1;k>=0;k--) {
        E f=k?b:h;
        for(;f;f=right(right(f))) {
            int64_t d=num64(left(f));
            int n=d%PRIME,w=image(left(right(f)));
            if(w<0) return bound;
            if(k) w=w*c%PRIME;
            if(d>=2) {
                w=w*pow_mod(u,d-2)%PRIME;
                v[2]=(v[2]+w*(n*(n-1)/2%PRIME))%PRIME;
                w=w*u%PRIME;
            }
            if(d>=1) {
                v[1]=(v[1]+w*n)%PRIME;
                w=w*u%PRIME;
            }
            v[0]=(v[0]+w)%PRIME;
        }
        if(k) v[2]=(v[2]+2*v[0]*pow_mod(a,PRIME-3))%PRIME;
    }
    for(int i=0;i<3 && i<bound;i++) if(v[i]) return i;
    return bound;
}
/* For a nonzero root of a polynomial with L nonzero terms, vanishing
   of the first L Euler derivatives gives the Vandermonde matrix of
   the distinct exponents. It is invertible, so multiplicity is < L.
   At zero use the lowest exponent instead. On the conic, a finite
   point has ramification index at most two, and the degree at infinity
   drops by twice the multiplicity at b on the selected sheet. */
int64_t cas_gap_order(E q,E p) {
    if(!cas_gap_marker(q) || op(p)!=LIST) return 0;
    E hdr=left(q),s=nth(hdr,1);
    bool mixed=length(hdr)==5,chart=mixed || length(hdr)==4,seen=false;
    if(mixed && (op(nth(hdr,4))!=NUM || isint(nth(hdr,4),0))) return 0;
    if(!index_ok(s) || (!chart && length(hdr)!=2)) return 0;
    if(chart && (op(nth(hdr,2))!=NUM || isint(nth(hdr,2),0) || op(nth(hdr,3))!=NUM)) return 0;
    int l=length(p)-1;
    if(l<0 || l>ROOT_DEG || isint(nth(p,l),0)) return 0;
    for(;p;p=right(p)) if(!coeff(left(p))) return 0;
    int64_t N=0,zero=0,away=0,drop=0,poles=0;
    for(q=right(q);q;q=right(q)) {
        tick();
        E r=left(q),k=left(r);
        if(op(r)!=LIST || !index_ok(k) || isint(k,0)) return 0;
        int64_t m=num64(k),lo=0,loss=0;
        E h=right(r),b=op(left(h))==LIST?left(h):0;
        if(b) h=right(h);
        int n;
        if((b && (!mixed || !read_terms(b,&n,&lo))) || !read_terms(h,&n,&lo)) return 0;
        int64_t d=degree(h,b);
        if(!d || d>((mixed?INT64_MAX/2:INT64_MAX)-N)/m) return 0;
        if(b) {
            int saved=mark();
            bool ok=norm_support(hdr,h,b,d,&n,&lo,&loss);
            rewind_pool(saved);
            if(!ok) return 0;
            seen=true;
        }
        N+=m*d; zero+=m*lo; away+=m*(n-1); poles+=m*loss;
        if(chart) {
            int64_t bound=isint(nth(hdr,3),0)?lo:n-1;
            drop+=m*(mixed?drop_bound(hdr,h,b,bound):bound);
        }
    }
    int64_t k=zero>away?zero:away,D=N-num64(s);
    if(D<=0 || mixed!=seen) return 0;
    if(chart) {
        /* 4N-2*drop > 4s+2l+4; form the difference without overflow. */
        if(k>INT64_MAX/2 || drop>INT64_MAX-l-2 || D<=((drop+l+2)/2)) return 0;
        k*=2;
        if(poles>k) k=poles;
    } else if(D<=l) return 0;
    return k<2?2:k;
}
E cas_gap_trace(E rows,E hdr,E C,E t,E x) {
    E q=cons(hdr,rows);
    int64_t m=cas_gap_order(q,C);
    return m?cas_poly_trace(q,t,integer64(m),C,x):0;
}
static E polynomial(E r,E X) {
    E y=integer(0);
    for(;r;r=right(right(r))) {
        tick();
        y=add(y,mul(left(right(r)),power(X,left(r))));
    }
    return y;
}
/* Only used after matching both traces and the complete summation.
   Rebuild powers in X directly rather than expanding Q^N H(X). */
E cas_gap_diff(E q,E C,E t,E x) {
    E hdr=left(q),v=t,X=t,Q=0,Y=0,s=nth(hdr,1);
    if(length(hdr)>=4) {
        v=power(t,integer(2)); Q=sub(power(v,integer(2)),integer(1));
        X=add(nth(hdr,3),divide(mul(nth(hdr,2),v),Q));
        if(length(hdr)==5)
            Y=divide(mul(nth(hdr,4),add(integer(1),power(v,integer(2)))),Q);
    }
    E d=integer(1);
    int64_t N=0;
    for(q=right(q);q;q=right(q)) {
        E r=left(q),k=left(r),h=right(r),b=op(left(h))==LIST?left(h):0;
        if(b) h=right(h);
        N+=num64(k)*degree(h,b);
        E H=polynomial(h,X);
        if(b) H=add(H,mul(Y,polynomial(b,X)));
        d=mul(d,power(H,k));
    }
    E a=cas_list_poly(C,v);
    if(Q) {
        a=mul(a,add(integer(1),power(v,integer(2))));
        d=mul(d,power(Q,integer64(N-num64(s))));
    } else a=mul(a,power(t,s));
    return mul(diff(t,x),divide(a,d));
}
