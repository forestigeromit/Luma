#include "cas.h"

#ifdef CAS_GIII
#include "advanced/literal733.h"
typedef int64_t Int;
#define whole_integer integer64
#else
typedef int Int;
#define whole_integer integer
#endif
static Int arg(E x) {
#ifdef CAS_GIII
    if(op(x)==WIDE) return num64(x);
#endif
    if(cas_exact_den(x)!=1) fail("Need integer");
    return num(x);
}
static Int gcd_int(Int a,Int b) {
    while(b) { Int r=a%b; a=b; b=r; }
    return a;
}
static E factor_int(Int x) {
    if(!x) return fail("Cannot factor 0");
    if(x==1||x==-1) return integer(x);
    E r=x<0?integer(-1):0;
    if(x<0) x=-x;
    for(Int d=2; x>1; d+=(d==2?1:2)) {
        tick();
        if(d>x/d) {
            E last=whole_integer(x);
            return r?node(MUL,r,last):last;
        }
        if(x%d) continue;
        int n=0;
        while(x%d==0) { n++; x/=d; }
        E t=whole_integer(d);
        if(n>1) t=node(POW,t,integer(n));
        r=r?node(MUL,r,t):t;
        if(x==1) break;
    }
    return r;
}
E arithmetic(const char *s,E *a,int n) {
#ifdef CAS_GIII
    if(n==1 && !strcmp(s,"factor") && op(a[0])==WIDE) return factor_int(arg(a[0]));
#endif
    if(n==1 && !strcmp(s,"factor") && op(a[0])==NUM) return factor_int(arg(a[0]));
    if(n!=2) return 0;
#ifdef CAS_GIII
    if((!integral(a[0]) || !integral(a[1])) &&
       (!strcmp(s,"mod") || !strcmp(s,"rem") || !strcmp(s,"gcd") || !strcmp(s,"lcm")))
        return lit_integer734(*s,a[0],a[1]);
#endif
    if(!strcmp(s,"mod") || !strcmp(s,"rem")) {
        Int x=arg(a[0]),y=arg(a[1]);
        if(!y) return fail("Divide by zero");
        Int r=x%y;
        if(r && *s=='m' && ((r<0)!=(y<0))) r+=y;
        return whole_integer(r);
    }
    if(!strcmp(s,"gcd") || !strcmp(s,"lcm")) {
        Int x=arg(a[0]),y=arg(a[1]);
        if(x<0) x=-x;
        if(y<0) y=-y;
        Int g=gcd_int(x,y);
        if(*s=='g'||!g) return whole_integer(g);
#ifdef CAS_GIII
        if(y && x/g>INT64_MAX/y) return lit_integer734(*s,a[0],a[1]);
        return integer64((x/g)*y);
#else
        int64_t p=(int64_t)(x/g)*y;
        return p>INT32_MAX ? fail("LCM exceeds 32 bits") : integer(p);
#endif
    }
    return 0;
}
