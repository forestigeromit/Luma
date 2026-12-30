/* Variable powers on positive real bases. Never expand a derivative
   tree of x^x: differentiate the polynomial multiplying the power. */
#include "integrate.h"
extern E cas_composite_derivative710(E,E,E,int);
#define O integer(1)
#define Z integer(0)

static bool affine(E u,E x,E *a)
{
    if(polynomial_order(u,x)!=1) return false;
    *a=diff(u,x);
    return !depends(*a,x) && !isint(*a,0);
}
static E exact_product(E a,E b)
{
    E c=mul(a,b);
    return (op(c)==REAL || (op(c)==MUL && op(left(c))==REAL)) &&
           op(a)!=REAL && op(b)!=REAL?node(MUL,a,b):c;
}
static E exact_power(E a,int n)
{
    if(!n || isint(a,1)) return O;
    if(n>20 && op(a)==NUM && !isint(a,-1)) return node(POW,a,integer(n));
    E r=cas_pow_int(a,n);
    return op(r)==REAL && op(a)!=REAL?node(POW,a,integer(n)):r;
}

/* U=ax+b, V=cx+d. Set y=cU, L=log(U)+1, B=aV-cU.
   D^n(U^V)=U^(V-n)*P_n(y,L), with P_0=1 and
   P_(n+1)=(yL+B-na)P_n+a(y d/dy + d/dL)P_n.
   The y^j coefficient is homogeneous of degree n-j in a and B.
   Store just the triangular array and update high j, low k first.
   If a coefficient would overflow, discard the entire recurrence. */
/* Four signed decimal limbs keep the recurrence exact also where
   intermediate coefficients exceed the 64-bit display integer. */
enum { BASE=1000000000,LIMBS=4 };
typedef struct { int32_t part[LIMBS]; } Coeff;
typedef struct { Coeff *v; int mem; } Row;
static bool empty(const Coeff *a)
{
    for(int j=0;j<LIMBS;j++) if(a->part[j]) return false;
    return true;
}
static E number(const Coeff *a)
{
    const int64_t group=(int64_t)BASE*BASE;
    int64_t lo=(int64_t)a->part[1]*BASE+a->part[0];
    int64_t hi=(int64_t)a->part[3]*BASE+a->part[2],v;
    if(!__builtin_mul_overflow(hi,group,&v) &&
       !__builtin_add_overflow(v,lo,&v) && v!=INT64_MIN) return integer64(v);
    bool minus=hi<0;
    if(minus){lo=-lo;hi=-hi;}
    if(lo<0){hi--;lo+=group;}
    E r=node(MUL,integer64(hi),integer64(group));
    if(lo) r=node(ADD,r,integer64(lo));
    return minus?node(NEG,r,0):r;
}
static bool coefficients(Row *p,int a,int b,int n)
{
    /* At most 2*(n+1) products by 10^6 with digits below 10^9
       appear in a limb. All intermediates fit in signed 64 bits. */
    if(a>1000000 || b< -1000000 || b>1000000) return false;
    p[0].v[0].part[0]=1;
    for(int m=0;m<n;m++){
        tick();
        for(int j=m+1;j>=0;j--){
            Coeff *r=p[j].v,*q=j?p[j-1].v:NULL;
            int64_t factor=(int64_t)b+(int64_t)(j-m)*a;
            for(int k=0;k<=j;k++){
                int64_t carry=0;
                for(int h=0;h<LIMBS;h++){
                    int64_t t=carry+factor*r[k].part[h];
                    if(k<j) t+=(int64_t)(k+1)*a*r[k+1].part[h];
                    if(k) t+=q[k-1].part[h];
                    carry=t/BASE;
                    r[k].part[h]=t%BASE;
                }
                if(carry) return false;
            }
        }
    }
    return true;
}
static E append(E a,E b)
{
    if((op(b)==WIDE && num64(b)<0) || (op(b)==MUL &&
       op(left(b))==WIDE && num64(left(b))<0)) return sub(a,neg(b));
    return add(a,b);
}
static E poly(const Coeff *p,int n,E x)
{
    int lo=0;
    while(lo<=n && empty(p+lo)) lo++;
    if(lo>n) return Z;
    while(empty(p+n)) n--;
    E y=number(p+n);
    for(int j=n-1;j>=lo;j--)
        y=append(exact_product(y,x),number(p+j));
    return exact_product(y,exact_power(x,lo));
}
static E symbolic(E f,E x,int n)
{
    E u=left(f),v=right(f),a,c;
    if(!affine(u,x,&a) || !affine(v,x,&c)) return 0;
    E b=u==v?Z:sub(mul(a,subst(v,x,Z)),mul(c,subst(u,x,Z)));
    int A=1,B=0;
    E scale=a;
    if(!isint(b,0)){
        if(op(a)!=NUM || op(b)!=NUM) return 0;
        E ratio=divide(b,a);
        if(op(ratio)!=NUM) return 0;
        A=den(ratio); B=num(ratio);
        scale=divide(a,integer(A));
        if(op(scale)!=NUM) return 0;
    }
    /* Release each coefficient row as its expression is emitted.
       The highest rows are the largest and become dead first. */
    Row *p=scratch_try((n+1)*sizeof *p);
    if(!p) return 0;
    for(int j=0;j<=n;j++){
        p[j].mem=scratch_mark();
        p[j].v=scratch_try((j+1)*sizeof(Coeff));
        if(!p[j].v) return 0;
    }
    if(!coefficients(p,A,B,n)) return 0;
    /* Normalize only known nonzero numerical factors. In particular,
       U^U needs no division by its possibly symbolic slope. */
    E common=O;
    if(c==scale){common=scale;c=O;}
    else if(op(scale)==NUM && op(c)==NUM){
        E r=divide(c,scale);
        if(op(r)==NUM){common=scale;c=r;}
    }
    if(common==scale) scale=O;
    /* Split the Horner chain into short blocks so a copied formula
       can still be parsed on the calculator's small stack. */
    E L=add(unary(LOG,u),O),y=mul(c,u),s=Z,block=Z;
    E step=exact_power(y,5);
    for(int j=n;j>=0;j--){
        E t=poly(p[j].v,j,L);
        scratch_release(p[j].mem);
        if(!isint(t,0)) t=exact_product(t,exact_power(scale,n-j));
        block=append(exact_product(block,y),t);
        if(!(j%5)){
            s=append(exact_product(s,step),block);
            block=Z;
        }
    }
    E d=mul(exact_power(common,n),power(u,sub(v,integer(n))));
    return piece(node(GT,u,Z),exact_product(d,s),node(NO_REAL,0,0));
}
E cas_high_dynamic712(E f,E x,int n)
{
    if(n<7 || n>26 || op(f)!=POW || !depends(right(f),x) ||
       !depends(left(f),x) || contains_kind(f,IMAG)) return 0;
    CasCheckpoint cp=cas_checkpoint();
    E y=symbolic(f,x,n);
    scratch_release(cp.mem);
    return retain_expr(cp.pool,y);
}

/* At a positive rational centre z=U(p) and w=V(p),
     U(p+h)^V(p+h) = z^w exp(c h log z)
                        exp((w+c h) log(1+a h/z)).
   Use the exact integer jets on the last factor and Leibniz' rule.
   For z=1 only the top coefficient is needed, even at large n. */
static E binomial(int n,int j)
{
    if(j>n-j) j=n-j;
    int64_t v=1;
    for(int k=1;k<=j;k++) v=v*(n-k+1)/k;
    return integer64(v);
}
/* A free exponent at the centre uses the same identity:
   d^m/du^m (u^w log^k(u)) at 1 is the kth derivative in w of
   the falling factorial (w)_m. Every coefficient has magnitude at
   most m!*(m)_k <= (m+k)!, so through order 20 a 64-bit row suffices. */
static E falling(E w,int m,int k)
{
    int mem=scratch_mark();
    int64_t *s=scratch_try((m+1)*sizeof *s);
    if(!s) return 0;
    s[0]=1;
    for(int i=0;i<m;i++){
        tick();
        for(int j=i+1;j>=0;j--) s[j]=(j?s[j-1]:0)-i*s[j];
    }
    E y=Z;
    for(int j=m;j>=k;j--){
        int64_t c=s[j];
        for(int i=0;i<k;i++) c*=j-i;
        y=append(exact_product(y,w),integer64(c));
    }
    scratch_release(mem);
    return y;
}
/* At z=1 expand exp(c*h*ln(1+a*h)) in powers of c. Term k
   starts in degree 2k. Each coefficient is a derivative of
   u^w*ln(u)^k at u=1, with no division by either symbolic slope. */
static E slopes(E a,E c,E w,int n)
{
    extern E cas_logpower710(E,int,int,int);
    bool symbolic=op(w)==VAR;
    if(n>(symbolic?20:48)) return 0;
    E y=Z;
    for(int k=n/2;k>=0;k--){
        int saved=mark();
        E d=symbolic?falling(w,n-k,k):cas_logpower710(Z,num(w),k,n-k);
        if(!d) return 0;
        d=retain_expr(saved,d);
        E term=exact_product(binomial(n,k),d);
        if(!isint(term,0)) term=exact_product(term,exact_power(a,n-k));
        y=append(exact_product(y,c),term);
    }
    return y;
}
static E point(E u,E v,E x,E p,int n)
{
    E a,c,z=subst(u,x,p);
    bool linear=affine(u,x,&a) && affine(v,x,&c);
    if(linear && cas_strict_sign(a) && cas_strict_sign(c)){
        int sign=cas_strict_sign(z);
        if(isint(z,0) || (op(z)==REAL && !scalar(z))) return fail("Undefined at point");
        if(sign<0 || (op(z)==REAL && scalar(z)<0)) return fail("No real interval");
    }
    if(n<7 || n>76 || op(z)!=NUM || num(z)<=0) return 0;
    if(isint(z,1)){
        E g=node(EXP,node(MUL,v,node(LOG,u,0)),0);
        E direct=cas_composite_derivative710(g,x,p,n);
        if(direct) return direct;
    }
    if(!linear) return 0;
    E w=subst(v,x,p);
    if(isint(z,1) && (op(w)==VAR || (cas_exact_den(w)==1 && (op(a)!=NUM || op(c)!=NUM))))
        return slopes(a,c,w,n);
    if(op(a)!=NUM || op(c)!=NUM || (n>40 && !isint(z,1))) return 0;
    E r=divide(a,z);
    if(op(w)!=NUM || op(r)!=NUM) return 0;
    E l=node(LOG,add(O,mul(r,x)),0);
    E g=den(w)==1?node(MUL,add(w,mul(c,x)),l):
        node(ADD,node(MUL,w,l),node(MUL,mul(c,x),l));
    g=node(EXP,g,0);
    if(isint(z,1)) return cas_composite_derivative710(g,x,Z,n);
    E t=mul(c,unary(LOG,z)),out=Z,step=exact_power(t,5),block=O;
    if(!(n%5)){out=O;block=Z;}
    for(int j=1;j<=n;j++){
        E d=cas_composite_derivative710(g,x,Z,j);
        if(!d) return 0;
        block=append(exact_product(block,t),exact_product(binomial(n,j),d));
        if(!((n-j)%5)){
            out=append(exact_product(out,step),block);
            block=Z;
        }
    }
    E scale=power(z,w);
    if(op(scale)==REAL) scale=node(POW,z,w);
    return exact_product(scale,out);
}
E cas_at_dynamic712(E f,E x,E p,int n)
{
    if(n<=0 || op(f)!=POW || !depends(right(f),x) || !depends(left(f),x) ||
       contains_kind(f,IMAG)) return 0;
    CasCheckpoint cp=cas_checkpoint();
    E y=point(left(f),right(f),x,p,n);
    scratch_release(cp.mem);
    return retain_expr(cp.pool,y);
}
