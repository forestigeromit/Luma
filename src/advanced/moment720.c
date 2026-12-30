/* Logarithmic moments obtained by differentiating shape parameters.
   Do not evaluate a divergent Gamma factor before testing both ends. */
#include "moments.h"
#define O integer(1)
#define Z integer(0)
#define INFV node(INF,0,0)
#define BAD node(DIVERGES,0,0)
enum { MAX_LOG=8 };
static E choose(int n,int k){
    int r=1;
    for(int i=1;i<=k;i++) r=r*(n+1-i)/i;
    return integer(r);
}
static E cond(int k,E a,E b,E y,E z){
    return y==z?y:piece(node(k,a,b),y,z);
}
static E psi(int n,E z){ return binary(PSI720,integer(n),z); }
static E gamma_fn(E z){ return unary(GAMMA_FN,z); }
static E beta(E s,E t){
    if(isint(s,1)) return divide(O,t);
    if(isint(t,1)) return divide(O,s);
    return divide(mul(gamma_fn(s),gamma_fn(t)),gamma_fn(add(s,t)));
}
static E weight(E c,E f){
    if(!f || isint(c,1)) return f;
    if(contains_kind(c,VAR)) return cond(EQ,c,Z,Z,node(MUL,c,f));
    return mul(c,f);
}
static bool null(E x){return isint(x,0) || (op(x)==REAL && !scalar(x));}
static E factor(E s,int n){
    E y=O;
    for(int i=0;i<n;i++){
        E a=add(s,integer(i));
        if(!null(a)) y=mul(y,a);
    }
    return y;
}
/* Log derivatives of Gamma(s+m+u) / product(s+i+u), omitting
   the zero factor when extracting the regular part at a pole. */
static E cumulant(int k,E s,int m,E total){
    E a=psi(k-1,add(s,integer(m)));
    E d=sub(a,psi(k-1,total));
    if(!m) return d;
    E e=Z;
    for(int i=0;i<m;i++){
        E t=add(s,integer(i));
        if(!null(t)) e=add(e,cas_pow_int(t,-k));
    }
    return binary(k%2?SUB:ADD,d,mul(unary(FACT,integer(k-1)),e));
}
static bool pole(E s,int m){
    double a=numeric(s,0,0);
    return a<=0 && a> -m && floor(a)==a;
}
/* At s=-p the residue of B(s,t) is a polynomial in t of degree p.
   Convergence implies that the t derivative kills this residue.
   Multiply out u first, then take one additional coefficient. The
   reciprocal Gamma zeros at s+t=0,-1,... stay polynomial throughout. */
/* For t=-r expand (1-y)^(-r-1). The coefficient at y^j is
   product(j+i)/r!, 1<=i<=r. Translating j to j+s leaves a short
   sum of convergent Hurwitz zeta values, i.e. polygammas. */
static E negative_shape(E s,int k,int r) {
    E p[MAX_LOG+1]; p[0]=O;
    for(int j=1;j<=r;j++){
        E a=sub(integer(j),s);
        p[j]=p[j-1];
        for(int i=j-1;i;i--) p[i]=cas_add_mul(p[i-1],a,p[i]);
        p[0]=mul(p[0],a);
    }
    E y=Z; int c=1;
    for(int i=0;i<=r;i++) {
        if(!null(p[i])) y=cas_add_mul(y,cas_scale(-c,p[i]),psi(k-i,s));
        c*=(i-k);
    }
    return divide(y,unary(FACT,integer(r)));
}
static E both_logs(E s,E t) {
    if(null(s) && null(t)) return cas_scale(2,zeta_integer(3));
    if(null(s) || null(t)){
        E a=null(s)?t:s;
        return sub(mul(add(node(EULERG,0,0),psi(0,a)),psi(1,a)),divide(psi(2,a),integer(2)));
    }
    /* Use Gamma(s+t+2) so s+t may be zero or -1. */
    E u=add(s,t),z=add(u,integer(2));
    E p=psi(0,z),a=sub(psi(0,s),p),b=sub(psi(0,t),p);
    E v=mul(mul(u,add(u,O)),sub(mul(a,b),psi(1,z)));
    E w=cas_add_mul(v,add(cas_scale(2,u),O),add(a,b));
    return mul(divide(mul(gamma_fn(s),gamma_fn(t)),gamma_fn(z)),add(w,integer(2)));
}
static E regular(E s,E t,int k,int l,int m,int n,E shift){
    if(!l && pole(t,n)) return negative_shape(s,k,-(int)numeric(t,0,0));
    if(!k && pole(s,m)) return negative_shape(t,l,-(int)numeric(s,0,0));
    if(k==1 && l==1 && isint(shift,0) && (m || n)) return both_logs(s,t);
    int h=k+pole(s,m),w=l+pole(t,n),mem=scratch_mark();
    E u=add(s,integer(m)),v=add(t,integer(n)),total=add(u,v);
    E *ds=scratch((h+1)*sizeof(E)),*dt=scratch((w+1)*sizeof(E));
    E *cross=scratch((h+w+1)*sizeof(E));
    for(int i=1;i<=h;i++) ds[i]=cumulant(i,s,m,total);
    if(h) ds[1]=add(ds[1],shift);
    for(int j=1;j<=w;j++) dt[j]=cumulant(j,t,n,total);
    if(h && w) for(int j=2;j<=h+w;j++) cross[j]=neg(psi(j-1,total));
    E *d=scratch((h+1)*(w+1)*sizeof(E));
#define D(i,j) d[(i)*(w+1)+(j)]
    D(0,0)=O;
    for(int i=0;i<=h;i++) for(int j=0;j<=w;j++) {
        tick();
        if(!i && !j) continue;
        E a=Z;
        if(!i) {
            for(int q=1;q<=j;q++)
                a=cas_add_mul(a,mul(choose(j-1,q-1),dt[q]),D(0,j-q));
        } else for(int r=1;r<=i;r++) for(int q=0;q<=j;q++){
            E b=mul(choose(i-1,r-1),choose(j,q));
            a=cas_add_mul(a,mul(b,q?cross[r+q]:ds[r]),D(i-r,j-q));
        }
        D(i,j)=a;
    }
    for(int q=0;q<m+n;q++){
        E b=add(add(s,t),integer(q));
        for(int i=h;i>=0;i--) for(int j=w;j>=0;j--){
            E a=mul(b,D(i,j));
            if(i) a=add(a,cas_scale(i,D(i-1,j)));
            if(j) a=add(a,cas_scale(j,D(i,j-1)));
            D(i,j)=a;
        }
    }
    E denom=mul(factor(s,m),factor(t,n));
    if(h>k) denom=cas_scale(h,denom);
    if(w>l) denom=cas_scale(w,denom);
    E result=divide(mul(beta(u,v),D(h,w)),denom);
#undef D
    scratch_release(mem);
    return result;
}
/* The caller supplies the convergence condition for the quadratic
   weight, including cancellation by its polynomial factor. */
E cas_beta_inside725(E s,int k,E shift) {
    if(k<0 || k>MAX_LOG) return 0;
    if(!k && cas_exact_den(s)==1 && num(s)>0 && num(s)<=32) {
        E y=integer(2);
        for(int j=1;j<num(s);j++) y=mul(y,rat(2*j,2*j+1));
        return y;
    }
    return regular(s,rat(1,2),k,0,0,0,shift);
}
static E shape(E s,E t,int k,int l,int m,int n,E shift){
    E y=regular(s,t,k,l,m,n,shift);
    if(contains_kind(t,VAR)) for(int j=n-1;j>=0;j--){
        E v=integer(-j);
        y=cond(EQ,t,v,regular(s,v,k,l,m,n,shift),y);
    }
    return y;
}
E cas_beta_log720(E s,E t,int k,int l,E shift){
    if(k+l>MAX_LOG || k+l<1) return 0;
    int a=l,b=isint(shift,0)?k:0;
    E left=add(s,integer(a)),right=add(t,integer(b));
    E bad=(k+l)%2?neg(INFV):INFV;
    E high=bad;
    if(!isint(shift,0) && k%2) {
        if(!isfinite(numeric(shift,0,0))) return 0;
        if(numeric(shift,0,0)>0) high=l%2?neg(INFV):INFV;
    }
    if(high!=bad) bad=cond(GT,right,Z,bad,BAD);
    if(numeric(left,0,0)<=0) return bad;
    if(numeric(right,0,0)<=0) return cond(GT,left,Z,high,bad);
    int m=numeric(s,0,0)>0?0:a,n=numeric(t,0,0)>0?0:b;
    E y=shape(s,t,k,l,m,n,shift);
    if(contains_kind(s,VAR)) for(int i=m-1;i>=0;i--){
        E v=integer(-i);
        y=cond(EQ,s,v,shape(v,t,k,l,m,n,shift),y);
    }
    return cond(GT,left,Z,cond(GT,right,Z,y,high),bad);
}

/* Mellin moments on (0,infinity). Each parameter derivative inserts
   ln(x). For a beta kernel the two shape parameters vary oppositely. */
static bool read_moment(Moment *v,int *logs,E f,bool inv) {
    tick();
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==NEG){v->weight=neg(v->weight);return read_moment(v,logs,a,inv);}
    if(k==MUL || k==DIV)
        return read_moment(v,logs,a,inv) && read_moment(v,logs,b,inv!=(k==DIV));
    if(!inv && (k==LOG || (k==POW && op(a)==LOG && cas_exact_den(b)==1))){
        E u=k==LOG?a:left(a);
        int n=k==LOG?1:num(b);
        if(u==v->x && n>=1 && n<=MAX_LOG-*logs){*logs+=n;return true;}
    }
    return cas_read_mellin(v,f,inv);
}
static E bell(E s,E t,E a,int n){
    E d[MAX_LOG+1],c[MAX_LOG+1];
    d[0]=O;
    for(int i=1;i<=n;i++){
        tick();
        c[i]=psi(i-1,s);
        if(t) c[i]=binary(i%2?SUB:ADD,c[i],psi(i-1,t));
        if(i==1) c[i]=add(c[i],a);
        E v=Z;
        for(int j=1;j<=i;j++)
            v=cas_add_mul(v,mul(choose(i-1,j-1),c[j]),d[i-j]);
        d[i]=v;
    }
    return d[n];
}
E cas_log_mellin720(E f,E x){
    Moment v={.x=x,.p=Z,.weight=O,.parameters=true,.reciprocal=true};
    int k=0;
    if(!read_moment(&v,&k,f,false) || !k || !v.rate || !v.n || v.thermal ||
        v.frequency || contains_kind(f,IMAG) || contains_kind(f,PIECE)) return 0;
    if(v.c && (cas_strict_sign(v.c)!=1 || cas_strict_sign(v.rate)!=1)) return 0;
    if(v.c && isint(v.m,1)) return 0;
    E n=v.n,p=add(v.p,O),r=v.rate;
    E pos=INFV,negend=k%2?neg(pos):pos;
    E both=k%2?cond(LT,p,Z,negend,cond(GT,p,Z,pos,BAD)):pos;
    if(null(n) || null(r)) return weight(v.weight,both);
    E low=cond(GT,n,Z,negend,pos),high=cond(GT,n,Z,pos,negend);
    E s=divide(p,n),t=v.c?sub(v.m,s):0,answer;
    E bad=k%2?BAD:pos;
    double ds=numeric(s,0,0),dt=t?numeric(t,0,0):1;
    E upper=t?cond(GT,t,Z,low,bad):cond(GT,r,Z,low,bad);
    if(ds<=0) answer=upper;
    else if(dt<=0 || (!t && numeric(r,0,0)<0)) answer=cond(GT,s,Z,high,upper);
    else {
        E a=t?unary(LOG,divide(v.c,r)):neg(unary(LOG,r));
        E g=t?divide(mul(gamma_fn(s),gamma_fn(t)),mul(gamma_fn(v.m),power(v.c,t))):gamma_fn(s);
        E moment=bell(s,t,a,k);
        /* When the two arguments differ by a small integer, use
           the finite digamma recurrence instead of subtracting
           expressions with identical Euler and log constants. */
        if(k==1 && t && op(s)==NUM && op(t)==NUM) {
            E gap=sub(s,t);
            if(cas_exact_den(gap)==1 && num(gap)>=-32 && num(gap)<=32) {
                E u=num(gap)<0?s:t,h=Z;
                int d=num(gap)<0?-num(gap):num(gap);
                for(int i=0;i<d;i++) h=add(h,divide(O,add(u,integer(i))));
                moment=add(a,num(gap)<0?neg(h):h);
            }
        }
        E y=divide(mul(g,moment),mul(power(r,s),mul(unary(ABS,n),cas_pow_int(n,k))));
        answer=cond(GT,s,Z,cond(GT,t?t:r,Z,y,high),upper);
    }
    if(!v.c && contains_kind(r,VAR)) answer=cond(EQ,r,Z,both,answer);
    if(contains_kind(n,VAR)) answer=cond(EQ,n,Z,both,answer);
    return weight(v.weight,answer);
}

/* Protect the parameters of the original integrand even when a
   zero multiplier would otherwise bypass their evaluation. Visit
   inner domains last so they are checked first after substitution. */
E cas_log_domain720(E f,E x,E y){
    if(!y || op(f)<ADD || op(f)==PIECE) return y;
    tick();
    int k=op(f),cmp=0;
    E a=left(f),b=right(f),v=a;
    if(k==DIV) {v=b;cmp=NE;}
    else if(k==POW && op(b)==NUM && num(b)<0) cmp=NE;
    else if(k==LOG) cmp=GT;
    else if(k==SQRT) cmp=GE;
    if(cmp && !depends(v,x) && contains_kind(v,VAR))
        y=cond(cmp,v,Z,y,node(NO_REAL,0,0));
    if(b) y=cas_log_domain720(b,x,y);
    return cas_log_domain720(a,x,y);
}

/* A positive Jacobian does not alter an improper boundary. */
E cas_positive_scale720(E y,E c,bool inverse) {
    if(isint(c,1) || op(y)==DIVERGES || op(y)==INF || (op(y)==NEG && op(left(y))==INF)) return y;
    if(op(y)==PIECE){
        E a=right(y);
        return piece(left(y),cas_positive_scale720(left(a),c,inverse),cas_positive_scale720(right(a),c,inverse));
    }
    return binary(inverse?DIV:MUL,y,c);
}
