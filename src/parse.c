#include "integrate.h"
#include "guard62.h"
#ifdef CAS_GIII
#include "functions67.h"
#include "advanced/literal733.h"
#endif

/* Single-pass precedence parser. Only a function call needs an argument
   vector. The list limit is separate so nested matrices cost very little. */
static const char *cursor;
static unsigned level;
static bool skipping;
#ifdef CAS_GIII
/* A graph must keep holes such as x/x at 0. A non-NULL list of local
   variables selects raw operators instead of algebraic simplification. */
static const char *locals;
static uint32_t indices,differentiating;
static bool complex_equation,polynomial_equation,tail_jet,simplifying,ordinary;
static bool deferred,strict_input,point_probe,recorded,bound_expression;
static E param_list;
static uint32_t param_mask;
static char defining;
static const char *watch_src;
static char watch_target;
static uint8_t *watch_bits;
static void watch(const char *p,unsigned kind) {
    if(!watch_bits || skipping) return;
    size_t i=p-watch_src;
    watch_bits[i>>2]|=(uint8_t)(kind<<(2*(i&3)));
}
static bool checking_limit,product_decimal,decimal_approx;
static void start_parse(void) {
    ordinary=true;
    decimal_approx=product_decimal=checking_limit=complex_equation=polynomial_equation=tail_jet=simplifying=false;
    defining=watch_target=0; watch_bits=NULL; watch_src=NULL;
    recorded=false; point_probe=false; bound_expression=false; param_mask=0; param_list=0;
}
/* Record radicands while parsing the first argument of a definite
   integral. Cancellation can otherwise erase the entire real domain
   condition before the integrator sees the simplified expression. */
static E *radicands;
static void remember(E base) {
    if(radicands && !skipping && op(base)>=VAR)
        *radicands=cons(checking_limit?node(PAIR,base,integer(0)):base,*radicands);
}
#include "wave.h"
extern bool risch_real_zero(E);
/* Test the denominator before scalar division cancels A/A, 0/A
   or a common factor. A vanishing Fourier expansion is sufficient
   on the original domain. An unsuccessful expansion says nothing.
   Bound the arithmetic as well as the work: small rational scalars,
   at most eight wave factors, no floating comparisons. Opaque phase
   arguments are distinct formal variables. Preserve sign and small
   multiples so that exact double-angle identities still contract. */
typedef struct { E arg[8]; int n,budget; bool folded,split,again; } Pattern;
static E pattern(Pattern *s,E f) {
    tick();
    if(--s->budget<0) return 0;
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    if(k==NUM) return den(f)<=4 && num(f)>=-4 && num(f)<=4?f:0;
    /* On the second pass expose exp(u+v), exp(u-v) and division
       by a single exponential. All rewrites preserve zero on the
       original domain. The same leaf and arithmetic budget applies. */
    if(!s->split) {
        if((k==EXP && (op(a)==ADD || op(a)==SUB)) || (k==DIV && op(b)==EXP))
            s->again=true;
    } else {
        if(k==EXP && (op(a)==ADD || op(a)==SUB)) {
            E v=right(a);
            if(op(a)==SUB) v=node(NEG,v,0);
            return pattern(s,node(MUL,node(EXP,left(a),0),node(EXP,v,0)));
        }
        if(k==DIV && op(b)==EXP) {
            k=MUL; b=node(EXP,node(NEG,left(b),0),0);
        }
    }
    if(k==SIN || k==COS || k==TAN || k==SINH || k==COSH || k==EXP) {
        E m=integer(1);
        if(op(a)==NEG) { m=integer(-1); a=left(a); }
        else if(op(a)==MUL && cas_exact_den(left(a))==1 &&
                num(left(a))>=-4 && num(left(a))<=4) { m=left(a); a=right(a); }
        int i=0;
        while(i<s->n && a!=s->arg[i]) i++;
        if(i==8) return 0;
        if(i==s->n) s->arg[s->n++]=a;
        return node(k,mul(m,var('A'+i)),0);
    }
    /* exp(log(v)) has already folded to v during parsing. */
    if(k==MUL) for(int i=0;i<2;i++) {
        E p=i?a:b,q=i?b:a;
        if(op(p)==EXP && op(left(p))==NEG && op(left(left(p)))==LOG &&
           left(left(left(p)))==q) { s->folded=true; return integer(1); }
    }
    if(k==POW) {
        if(!isint(b,2) || op(a)<SIN || op(a)>EXP) return 0;
    } else if(k==DIV && op(b)==NUM && !isint(b,0)) {
        k=MUL; b=divide(integer(1),b);
    } else if(k!=ADD && k!=SUB && k!=NEG && k!=MUL) return 0;
    E l=pattern(s,a),r=b?pattern(s,b):0;
    return l && (!b || r)?node(k,l,r):0;
}
__attribute__((noinline)) bool wave_zero(E f) {
    extern bool risch_tangent_zero(E);
    extern E risch_angles(E,E);
    int k=op(f);
    if(k<ADD) return false;
    tick();
    if(k==MUL) return wave_zero(left(f)) || wave_zero(right(f));
    if(k==NEG || k==ABS || k==SQRT || k==DIV ||
       (k==POW && cas_exact_num(right(f))>0)) return wave_zero(left(f));
    if(k!=ADD && k!=SUB) return false;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    {
        bool ok=strict_input?risch_real_zero(f):risch_const_zero68(f);
        cas_rewind(mem,saved);
        if(ok) return true;
    }
    for(int pass=0;pass<2;pass++) {
        Pattern s={.budget=15,.split=pass!=0};
        E model=pattern(&s,f);
        E g=model && (s.n || s.folded)?risch_angles(model,0):0;
        Series *v=g?curve_expand(g):NULL;
        bool empty=(g && isint(g,0)) || (v && !v->n) || (!pass && risch_tangent_zero(f));
        cas_rewind(mem,saved);
        if(empty) return true;
        if(!s.again) break;
    }
    return false;
}

#else
#define locals ((const char *)0)
#endif
static const char *const names[]={
    [PI]="pi",[IMAG]="i",[INF]="inf",[EULER]="e",
    [ADD]="+",[SUB]="-",[MUL]="*",[DIV]="/",[POW]="^",[NEG]="-",
    [EQ]="=",[LT]="<",[GT]=">",[LE]="<=",[GE]=">=",[NE]="!=",
    [SIN]="sin",[COS]="cos",[TAN]="tan",[ASIN]="asin",[ACOS]="acos",
    [ATAN]="atan",[SINH]="sinh",[COSH]="cosh",[TANH]="tanh",
    [EXP]="exp",[LOG]="ln",[SQRT]="sqrt",[ABS]="abs",[FACT]="fact",
    [PIECE]="piece",[ROOTSUM]="rootsum",
#ifdef CAS_GIII
    [ERF_FN]="erf",[ERFI_FN]="erfi",[SINT]="si",[CINT]="ci",[EINT]="ei",
    [FRESNEL_C]="fresnelc",[FRESNEL_S]="fresnels",
    [GAMMA_FN]="gamma",[ZETA_FN]="zeta",[EULERG]="eulergamma",[FINITE_SUM]="sum",[SUM_MOMENT]="sum",[RAY_VALUE]="ft",[ALG_ROOT]="rootof",
    [DIRAC]="delta",[STEP]="step",[FINITE_PRODUCT]="prod",
    [NO_DIAG]="nodiag",[DIVERGES]="diverges",[NO_REAL]="noreal",[NO_SOLUTION]="nosolution",[SUBSCRIPT]="[]",
    [MIN_FN]="min",[MAX_FN]="max",[SOLUTION_TABLE]="solutions",[GAMMA_UPPER]="gamma",[GAMMA_STAR]="gammastar",
    [CONJ_FN]="conj",[RE_FN]="re",[IM_FN]="im",[PSI720]="psi"
#endif
};
const char *op_name(int k) { return names[k]; }
int prec(int k) {
    if(k>=EQ && k<=NE) return 1;
    if(k==ADD || k==SUB) return 2;
    if(k==MUL || k==DIV) return 3;
    if(k==NEG) return 4;
    if(k==POW) return 5;
    if(k==FACT) return 6;
    return 7;
}
static char lower(char c) { return c>='A'&&c<='Z'?c+32:c; }
static bool alpha(char c) { return lower(c)>='a' && lower(c)<='z'; }
static bool digit(char c) { return c>='0' && c<='9'; }
static char peek(void) {
    while(*cursor==' '||*cursor=='\t') cursor++;
    return lower(*cursor);
}
static bool take(char c) {
    if(peek()!=c) return false;
    cursor++;
    return true;
}
/* All ordinary operators have positive precedence. Only a complete
   third argument of limit() may end in a sign before its own ')'. */
enum { LIMIT_TARGET=0 };
static E expr(int floor);
#ifdef CAS_GIII
/* A terminating decimal in a branch of limit(piece(...)) is exact.
   Preserve its numerator before comparing the two directed values. */
static E branch_decimal(const char *p,const char *end) {
    int power=0,after=0;
    const char *start=p,*dot=NULL;
    int64_t v=0;
    while(p!=end && *p!='e' && *p!='E') {
        if(*p=='.') { dot=p; after=1; p++; continue; }
        int d=*p++-'0';
        v=v<0 || v>(INT64_MAX-d)/10?-1:v*10+d;
        power-=after;
    }
    if(!v) return integer(0);
    const char *tail=p;
    if(p!=end) {
        p++;
        int sign=*p=='-'?-1:1,exp=0;
        if(*p=='+' || *p=='-') p++;
        while(p!=end) exp=10*exp+*p++-'0';
        power+=sign*exp;
    }
    /* Preserve the mantissa before binary rounding. The temporary
       digits are copied into ordinary exact nodes, including for e/E. */
    if(v<0) {
        while(power<0 && tail[-1]=='0') { power++; tail--; }
        int count=tail-start-(dot && dot<tail);
        if(count>448) return 0;
        int m=scratch_mark();
        char *buf=scratch_try(count);
        if(!buf) return 0;
        int n=0;
        while(start<tail) {
            if(start!=dot) buf[n++]=*start;
            start++;
        }
        E a=cas_long_literal712(buf,n);
        scratch_release(m);
        if(!a || !power) return a;
        /* Trimming trailing zeroes can bring an oversized mantissa
           back into range. Use the same reduced ratio as a short input. */
        if(power< -18 || !integral(a))
            return node(power<0?DIV:MUL,a,node(POW,integer(10),integer(power<0?-power:power)));
        v=num64(a);
    }
    while(power<0 && !(v%10)) { v/=10;power++; }
    if(power < -18 && power>=-307)
        return node(DIV,integer64(v),node(POW,integer(10),integer(-power)));
    if(power < -18 || power>18) return 0;
    int64_t d=1;
    while(power<0) { d*=10;power++; }
    while(power>0) { if(v>INT64_MAX/10) return 0; v*=10;power--; }
    E r=rational64(v,d);
    return op(r)==REAL?node(DIV,integer64(v),integer64(d)):r;
}
#endif
#ifdef CAS_GIII
/* A previously assigned decimal no longer has a source token. Accept
   a short rational only on a bit-for-bit round trip, including the
   original parser's digit-at-a-time evaluation. Do not round the slot. */
static E read_scalar(char c) {
    E a=cas_read_slot(c);
    if(!product_decimal || op(a)!=REAL) return a;
    double v=scalar(a),z=fabs(v);
    for(int d=1;;d*=10) {
        double u=z*d;
        if(u>INT32_MAX) break;
        int n=(int)round(u);
        double back=n/d,scale=1;
        for(int j=d;j>1;j/=10) {
            scale*=.1;
            back+=scale*((n/(j/10))%10);
        }
        if(z==back || z==(double)n/d) return rat(v<0?-n:n,d);
        if(d==1000000000) break;
    }
    return a;
}
#endif
static E literal(void) {
    int digits=0;
#ifdef CAS_GIII
    const char *start=cursor;
    int64_t v=0;
#else
    int v=0;
#endif
    double z=0,scale=1;
    bool approx=false;
    while(digit(*cursor)) {
        int d=*cursor++-'0';
#ifdef CAS_GIII
        if(v>(INT64_MAX-d)/10) approx=true;
#else
        if(v>(INT32_MAX-d)/10) approx=true;
#endif
        if(!approx) v=v*10+d;
        z=z*10+d;
        digits++;
    }
    if(*cursor=='.') {
        approx=true;
        cursor++;
        while(digit(*cursor)) {
            scale*=0.1;
            z+=scale*(*cursor++-'0');
            digits++;
        }
    }
    if(!digits) return fail("Need digits");
    if(lower(*cursor)=='e' && (digit(cursor[1]) ||
        ((cursor[1]=='+'||cursor[1]=='-') && digit(cursor[2])))) {
        cursor++;
        int sign=*cursor=='-'?-1:1,ex=0;
        if(*cursor=='+'||*cursor=='-') cursor++;
        while(digit(*cursor)) {
            ex=ex*10+*cursor++-'0';
            if(ex>307) return fail("Exponent range");
        }
        z*=pow(10,sign*ex);
        approx=true;
    }
#ifdef CAS_GIII
    if(approx && cursor-start==digits && !skipping) {
        E whole=cas_long_literal712(start,digits);
        if(whole) return whole;
    }
    if(approx && !skipping) {
        /* A long scale alone (e.g. a tiny one-digit at() point)
           need not change ordinary numerical evaluation. */
        int precision=digits;
        if(precision>=16 && !decimal_approx)
            for(const char *s=start;*s=='0' || *s=='.';s++) precision-=*s=='0';
        if((checking_limit && deferred) || product_decimal ||
           precision>=17 || decimal_approx ||
           (!checking_limit && (bound_expression || radicands) &&
             (precision>=16 || cursor-start>digits+1))) {
            int m=mark();
            E q=branch_decimal(start,cursor);
            /* An exactly representable dyadic like 5.0625 can drift
               by an ulp in the digit-by-digit floating conversion. */
            int d=cas_exact_den(q);
            /* Keep short scientific coordinates floating point while
               applying their decimal scale before the first rounding. */
            if(q && !decimal_approx && !product_decimal && precision<16 &&
               !checking_limit) z=numeric(q,0,0);
            else if(q && (!decimal_approx || product_decimal || (checking_limit && deferred) ||
                     precision>=16 || (z>0 && z<1e-14))) return q;
            if(d && !(d&(d-1))) z=scalar(q);
            rewind_pool(m);
        }
    }
    return approx?real(z):integer64(v);
#else
    return approx?real(z):integer(v);
#endif
}
#ifdef CAS_GIII
/* A scalar slot can hold a whole expression, even when it has no
   numeric value. A condition is valid at the head of a piece, not as
   a coefficient. Only inspect the result branches, never its predicate. */
bool cas_scalar_input(E f) {
    int k=op(f);
    if(k==PIECE) {
        tick();
        return cas_scalar_input(left(right(f))) && cas_scalar_input(right(right(f)));
    }
    return k!=LIST && k!=SOLUTION_TABLE && (k<EQ || k>NE);
}
static void scalar_slot(E f) {
    if(!cas_scalar_input(f)) fail("Need scalar");
}
static void operand(E f) {
    if(op(f)!=LIST) scalar_slot(f);
}
/* Walk list spines iteratively. Matrices and nested result pairs retain
   their shape; an unevaluable entry rejects the complete approximation. */
static E approximate_value(E f) {
    tick();
    if(op(f)!=LIST) {
        scalar_slot(f);
        /* Respect the same principal branch as EXE, including an exact
           negative real argument or a turn on the logarithm cut. */
        extern E cas_scalar713(E);
        if(op(f)>=ADD && op(f)<=ABS && contains_kind(f,LOG))
            f=cas_scalar713(f);
        E v=cas_numeric_scalar(f);
        return v?v:fail("Not finite");
    }
    int n=length(f),mem=scratch_mark();
    E *items=scratch(n*sizeof *items);
    for(int i=0;i<n;i++,f=right(f)) items[i]=approximate_value(left(f));
    E result=list(items,n);
    scratch_release(mem);
    return result;
}

static int extrema_name(const char *s) {
    return !s?0:!strcmp(s,"min")?MIN_FN:!strcmp(s,"max")?MAX_FN:0;
}
/* Reduce a vector to a balanced binary expression. Its depth grows
   logarithmically, even for a long list of unknown entries. Preserve
   each argument's specialization recipe and graph-domain holes. */
static E extrema(int k,E *v,int n) {
    if(n==1) {
        E source=v[0],items=cas_plain(source);
        if(op(items)!=LIST) return fail("Need 2 values/list");
        n=length(items);
        v=scratch(n*sizeof *v);
        for(int j=0;j<n;j++,items=right(items))
            v[j]=op(source)==PAIR?cas_guard_pick(source,integer(j+1),deferred):left(items);
    }
    for(int i=0;i<n;i++) scalar_slot(cas_plain(v[i]));
    if(locals) {
        /* Graphs require finite coordinates. Remove only the neutral
           infinity so every domain hole of the other terms survives. */
        int j=0;
        for(int i=0;i<n;i++) {
            E a=v[i];
            if(k==MIN_FN?op(a)==INF:op(a)==NEG && op(left(a))==INF) continue;
            v[j++]=a;
        }
        if(j) n=j;
    }
    /* Merge known constants across intervening symbols. Do not move
       or discard expressions carrying a guarded specialization. */
    if(n>2 && !locals && !deferred) {
        int first=-1,j=0;
        for(int i=0;i<n;i++) {
            E item=v[i];
            if(op(item)!=PAIR && !contains_kind(item,VAR)) {
                if(first<0) first=j;
                else {
                    E best=binary(k,v[first],item);
                    if(op(best)!=k) { v[first]=best; continue; }
                }
            }
            v[j++]=item;
        }
        n=j;
    }
    if(n==1 && !locals && !deferred) {
        E a=cas_plain(v[0]);
        binary(k,a,a);
    }
    while(n>1) {
        int j=0;
        for(int i=0;i<n;i+=2) {
            E a=v[i];
            if(i+1==n) { v[j++]=a; break; }
            E b=v[i+1],u=cas_plain(a),w=cas_plain(b);
            E y=locals || deferred?node(k,u,w):binary(k,u,w);
            v[j++]=cas_guard_op(k,a,b,y);
        }
        n=j;
    }
    return v[0];
}

/* All internal angles are radians. Convert only calls written by the
   user. This also fixes the units of a stored function at definition
   time and supplies the chain-rule factors to ordinary calculus.
   Preserve graph holes and guarded substitution recipes. */
static E angle_scale(int k,E a,E b) {
    if(locals) return node(k,a,b);
    return cas_guard_op(k,a,b,binary(k,cas_plain(a),cas_plain(b)));
}
static E input_unary(int k,E source) {
    bool degrees=k>=SIN && k<=ATAN && cas_degrees();
    if(degrees && k<=TAN) {
        if(op(source)==REAL) {
            double v=fmod(scalar(source),360);
            if(v!=floor(v) || (int)v%15)
                return unary(k,real(v*(3.14159265358979323846/180)));
            source=integer((int)v);
        } else if(op(source)==WIDE)
            source=integer((int)(num64(source)%360));
        source=angle_scale(MUL,cas_pi(),angle_scale(DIV,source,integer(180)));
        if(k==TAN && deferred && isint(unary(COS,cas_plain(source)),0))
            return cas_guard_op(TAN,source,0,node(TAN,cas_plain(source),0));
    }
    /* Keep the original branch until the complex solver has checked it.
       Real-axis identities such as sqrt(z^2)=abs(z) are not valid here. */
    E arg=cas_plain(source);
    if(complex_equation && k==LOG && !contains_kind(arg,VAR)) {
        extern E cas_csolve_log79(E);
        E result=cas_csolve_log79(arg);
        if(result) return cas_guard_op(k,source,0,result);
    }
    bool raw=complex_equation && contains_kind(arg,VAR) &&
             (k==SQRT || k==LOG || k==EXP || k==ABS);
    /* Preserve g(c) in g(x)-g(c) until a definite integral can
       compare c with a bound. Rounding g(c) first can move a narrow
       peak across the endpoint. */
    if(radicands && !checking_limit && op(arg)==REAL &&
       k>=SINH && k<=TANH) raw=true;
    E value=locals?node(k,source,0):cas_guard_op(k,source,0,raw?node(k,arg,0):unary(k,arg));
    if(!degrees || k<=TAN) return value;
    if(op(value)==REAL) return real(scalar(value)*(180/3.14159265358979323846));
    return angle_scale(MUL,integer(180),angle_scale(DIV,value,cas_pi()));
}
#endif
static E dispatch(char *s,E *a,int n) {
#ifdef CAS_GIII
    if(ordinary) {
        int k=SIN;
        while(k<=ABS && strcmp(s,names[k])) k++;
        if(k>ABS) ordinary=false;
    }
    if(s[0] && !s[1]) {
        E def=cas_function_get(s[0]);
        if(!def) return fail("Unknown function");
        return cas_function_call(def,a,n,deferred || locals!=NULL || (point_probe && !defining));
    }
    E source=a[0];
    a[0]=cas_plain(source);
    if(!locals && tail_jet && n==4 && !strcmp(s,"taylor") && op(a[1])==VAR &&
       cas_exact_den(a[3])==1 && num(a[3])>=8 && num(a[3])<=74 &&
       op(a[2])==NUM && (contains_kind(a[0],SIN) || contains_kind(a[0],COS) ||
       contains_kind(a[0],EXP) || contains_kind(a[0],SINH) || contains_kind(a[0],COSH)))
        return node(TAYLOR710,a[0],node(PAIR,a[1],node(PAIR,a[2],a[3])));
    if(!locals && !strcmp(s,"limit") && contains_kind(a[0],TAYLOR710)) {
        extern E cas_tail_jet710(E *,int);
        E answer=cas_tail_jet710(a,n);
        if(answer) return answer;
        source=a[0];
    }
    if(!strcmp(s,"solutions"))
        return n==2?cas_solution_table(a[0],a[1]):fail("Check solutions");
    for(int j=0;j<n;j++) if(op(a[j])==SOLUTION_TABLE && (j || strcmp(s,"at")))
        return fail("Select a solution");
    /* The P,J menu item selects the decomposition, not a numeric input. */
    if(n==1 && !strcmp(s,"jordanpj")) {
        s="jordan"; a[1]=integer(1); n=2;
    }
    /* Most operators accept scalars. Allow lists only in the
       corresponding vector, matrix, equation and substitution slots. */
    if(!locals && (op(a[0])==INF || (op(a[0])==NEG && op(left(a[0]))==INF)) &&
       (!strcmp(s,"diff") || !strcmp(s,"dat") || !strcmp(s,"factor") || !strcmp(s,"int") ||
        !strcmp(s,"risch") || !strcmp(s,"prod") || !strcmp(s,"sum") ||
        !strcmp(s,"laurent") || !strcmp(s,"seriescoef") || !strcmp(s,"taylor") ||
        !strcmp(s,"res") || !strcmp(s,"residue"))) return fail("Need finite operand");
    if(!locals) for(int j=0;j<n;j++) {
        if(cas_scalar_input(a[j])) continue;
        if(!strcmp(s,"solve") || !strcmp(s,"csolve") || !strcmp(s,"pgcd") || !strcmp(s,"rootsum") ||
           !strcmp(s,"rootof") || !strcmp(s,"realroots") ||
           (!j && (!strcmp(s,"factor") || !strcmp(s,"roots") || !strcmp(s,"approx") ||
                   !strcmp(s,"at") || !strcmp(s,"dft") || !strcmp(s,"idft") ||
                   !strcmp(s,"ifourier") || !strcmp(s,"ref") ||
                   !strcmp(s,"rref") || !strcmp(s,"det") || !strcmp(s,"inv") ||
                   !strcmp(s,"diag") || !strcmp(s,"jordan") ||
                   !strcmp(s,"eigen") || !strcmp(s,"charpoly") ||
                   !strcmp(s,"eigvals") || !strcmp(s,"eigvecs"))) ||
           (j==2 && ((!strcmp(s,"at") && op(a[j])==LIST) ||
            (n==3 && (!strcmp(s,"int") || !strcmp(s,"risch")))))) continue;
        return fail("Need scalar");
    }
    if(!locals && (!strcmp(s,"delta") || !strcmp(s,"dirac")))
        return n==1 || n==2?cas_signal(DIRAC,a[0],n==2?a[1]:integer(0)):fail("delta(u,n)");
    if(!locals && n==1 && !strcmp(s,"step")) return cas_signal(STEP,a[0],0);
    for(int i=0;i<n;i++) if(cas_has_signal(a[i]) && contains_kind(a[i],DIRAC)) {
        if(i || (strcmp(s,"diff") && strcmp(s,"int") && strcmp(s,"at") &&
                 strcmp(s,"ft") && strcmp(s,"ift") && strcmp(s,"fourier") && strcmp(s,"laplace")))
            return fail("Delta nonlinear");
    }
    if(!locals && !strcmp(s,"simplify")) {
        extern E cas_simplify710(E,bool);
        if(n!=1 || !cas_scalar_input(a[0])) return fail("Need one scalar");
        return op(source)==PAIR?source:cas_simplify710(a[0],true);
    }
    if(!locals && (!strcmp(s,"csolve") ||
       (!strcmp(s,"solve") && cas_solve_poles719(a[0],false)))) {
        if(n<1 || n>2) return fail("Wrong arguments");
        E x=n==2?a[1]:var('x');
        return cas_guard_call("csolve",source,a,n,cas_csolve79(a[0],x));
    }
    for(int k=CONJ_FN;k<=IM_FN;k++) if(!strcmp(s,names[k])){
        if(n!=1 || !cas_scalar_input(a[0])) return fail("Need one scalar");
        if(locals) return node(k,a[0],0);
        return cas_guard_op(k,source,0,unary(k,a[0]));
    }
    if(!strcmp(s,"psi")){
        if(n!=1 && n!=2) return fail("Wrong arguments");
        E order=n==1?integer(0):a[0],z=cas_plain(a[n-1]);
        if(locals) return node(PSI720,order,z);
        return cas_guard_op(PSI720,n==1?order:source,n==1?source:a[1],
                            deferred?node(PSI720,order,z):binary(PSI720,order,z));
    }
    if(n==2 && (!strcmp(s,"gamma") || !strcmp(s,"gammastar"))){
        int k=s[5]?GAMMA_STAR:GAMMA_UPPER;
        E b=cas_plain(a[1]);
        return locals?node(k,a[0],b):
            cas_guard_op(k,source,a[1],deferred?node(k,a[0],b):binary(k,a[0],b));
    }
    if(n==1 && op(a[0])!=LIST) for(int k=ERF_FN;k<=ZETA_FN;k++)
        if(!strcmp(s,names[k])) return locals?node(k,a[0],0):
            cas_guard_op(k,source,0,deferred && cas_hold_op(k,a[0],0)?
                         node(k,a[0],0):unary(k,a[0]));
    if(locals) {
        if(!strcmp(s,"step") && n==1) return node(STEP,a[0],0);
        if(!strcmp(s,"piece") && n==3)
            return node(PIECE,a[0],node(PAIR,a[1],a[2]));
        if(!strcmp(s,"log") && (n==1||n==2)) {
            E value=node(LOG,a[0],0);
            return n==1?value:node(DIV,value,node(LOG,a[1],0));
        }
        if(n==1) for(int k=SIN;k<=FACT;k++)
            if(!strcmp(s,names[k])) return input_unary(k,a[0]);
        return fail("Plot: function");
    }
#endif
#ifdef CAS_GIII
    if(checking_limit && radicands && !skipping && (!strcmp(s,"log") || !strcmp(s,"ln")))
        for(int j=0;j<n;j++) if(op(a[j])>=VAR)
            *radicands=cons(node(PAIR,a[j],integer(1)),*radicands);
#endif
    if(!strcmp(s,"log")) {
        if(n==2) {
            if(op(a[0])==NUM && op(a[1])==NUM && den(a[0])==1 &&
               den(a[1])==1 && num(a[0])>0 && num(a[1])>1) {
                int v=num(a[0]),b=num(a[1]),d=0;
                while(v%b==0) { v/=b; d++; }
                if(v==1) return integer(d);
            }
#ifdef CAS_GIII
            if(complex_equation)
                return divide(input_unary(LOG,a[0]),input_unary(LOG,a[1]));
#endif
            return binary(DIV,unary(LOG,a[0]),unary(LOG,a[1]));
        }
#ifdef CAS_GIII
        if(n==1) return input_unary(LOG,source);
#else
        if(n==1) return unary(LOG,a[0]);
#endif
    }
    for(int i=SIN;i<=FACT;i++) if(!strcmp(s,names[i])) {
        if(n!=1 || op(a[0])==LIST) return fail("Need one scalar");
#ifdef CAS_GIII
        if(i==SQRT) remember(a[0]);
        if(i==FACT && indices) return cas_sum_factorial(a[0]);
        return input_unary(i,source);
#else
        return unary(i,a[0]);
#endif
    }
    if(!strcmp(s,"piece") && n==3) return piece(a[0],a[1],a[2]);
    if(!strcmp(s,"rootsum") && n==3) return parse_root_sum(a[0],a[1],a[2]);
#ifdef CAS_GIII
    if(n==2 && (!strcmp(s,"rootof") || !strcmp(s,"realroots"))) {
        extern E cas_real_roots(E,E,bool);
        return cas_real_roots(a[0],a[1],s[1]=='o');
    }
    if(!strcmp(s,"rootsum") && (n==4 || n==6)) return parse_pole_trace(a,n);
    if(!strcmp(s,"dat")) {
        extern E cas_deriv_at(E *,int);
        return cas_deriv_at(a,n);
    }
    /* A saved finite sum is already an answer. Preserve its binder
       until S<->D requests the numerical value. Re-evaluating it here
       can turn it into a decimal before the conversion even starts. */
    if(recorded && n==4 && op(a[3])!=INF && !strcmp(s,"sum"))
        return cas_finite_sum(a[0],a[1],a[2],a[3]);
    if(!strcmp(s,"approx") && n==1) return approximate_value(a[0]);
#else
    if(!strcmp(s,"approx") && n==1) return real(numeric(a[0],0,0));
#endif
    if(!strcmp(s,"at") && n==3 && op(a[1])==VAR)
#ifdef CAS_GIII
        return cas_guard_at(source,a[1],a[2]);
#else
        return subst(a[0],a[1],a[2]);
#endif
    /* An indirect call keeps the individual command families out of
       this shared frame on the SH link-time optimizer. */
    static E (*const handlers[])(const char *,E *,int)={
        arithmetic,
#ifdef CAS_GIII
        cas_series,cas_inverse,
#endif
        analysis,algebra,matrix,transforms
    };
    for(unsigned i=0;i<sizeof handlers/sizeof *handlers;i++) {
        E r=handlers[i](s,a,n);
#ifdef CAS_GIII
        if(r) return cas_guard_call(s,source,a,n,r);
#else
        if(r) return r;
#endif
    }
    return fail("Unknown name / args");
}
/* Parse the unselected arm for syntax, without evaluating its operators. */
static E conditional(void) {
    E c=expr(1);
#ifdef CAS_GIII
    E condition=c;
    c=cas_plain(c);
    if(op(c)<EQ || op(c)>NE) scalar_slot(c);
#endif
#ifdef CAS_GIII
    double d=cas_condition_value(c);
#else
    double d=numeric(c,0,0);
#endif
    if(!take(',')) return fail("Expected ,");
#ifdef CAS_GIII
    if(!isfinite(d) && !contains_kind(c,VAR)) return fail("Invalid condition");
    bool previous=deferred;
    E *parent=radicands,yes=0,no=0;
    if(!isfinite(d)) {
        deferred=true;
        if(parent) radicands=&yes;
    }
#endif
    skipping=isfinite(d) && d==0;
    E a=expr(1);
    if(!take(',')) return fail("Expected ,");
#ifdef CAS_GIII
    if(parent && !isfinite(d)) radicands=&no;
#endif
    skipping=isfinite(d) && d!=0;
    E b=expr(1);
    skipping=false;
#ifdef CAS_GIII
    radicands=parent;
    if(yes || no) *parent=cons(node(PIECE,c,node(PAIR,yes,no)),*parent);
    deferred=previous;
#endif
    if(!take(')')) return fail("Expected )");
#ifdef CAS_GIII
    return cas_guard_piece(condition,a,b);
#else
    return piece(c,a,b);
#endif
}
#ifdef CAS_GIII
/* A variable label binds its own operand, even after x:=y or x:=3.
   Read the label before evaluating anything. Scope ends before the
   bounds, expansion point, replacement or derivative order. */
static const char *space(const char *p) {
    while(*p==' ' || *p=='\t') p++;
    return p;
}
/* Recognize a write before reading Ans or evaluating an index. Also
   used by the editor, where no CAS task is active. */
bool cas_ans_target(const char *s) {
    s=space(s);
    if(lower(s[0])!='a' || lower(s[1])!='n' || lower(s[2])!='s') return false;
    s=space(s+3);
    while(*s=='[') {
        int depth=1;
        while(depth) {
            if(!*++s) return false;
            if(*s=='[') depth++;
            if(*s==']') depth--;
        }
        s=space(s+1);
    }
    return *s==':' && *space(s+1)=='=';
}
static const char *next_arg(const char *s) {
    int depth=0;
    for(const char *p=s;*p;p++) {
        if(!((p-s)&127)) tick();
        if(*p=='(' || *p=='[') depth++;
        if(*p==')' || *p==']') { if(!depth) break; depth--; }
        if(*p==',' && !depth) return space(p+1);
    }
    return NULL;
}
/* A one-ulp remainder in the 1/k coefficient changes convergence.
   Read the literal as a fraction before adding shifts. Keep ordinary
   finite products and unrelated replacements in their original mode. */
static bool infinite_product(const char *p) {
    for(int i=0;i<3;i++) if(!(p=next_arg(p))) return false;
    if(*p=='+') p=space(p+1);
    return lower(p[0])=='i' && lower(p[1])=='n' && lower(p[2])=='f' &&
           *space(p+3)==')';
}
static uint32_t label_mask(const char *p,bool list) {
    if(!p) return 0;
    list=list && *p=='[';
    if(list) p=space(p+1);
    uint32_t mask=0;
    for(;;) {
        if(!alpha(*p) || cas_letter_constant(*p)) return 0;
        mask|=1u<<(lower(*p)-'a');
        p=space(p+1);
        if(!list || *p!=',') break;
        p=space(p+1);
    }
    return (list?*p==']':(*p==',' || *p==')'))?mask:0;
}
static unsigned scope(const char *s) {
    static const char *const binders[]={
        "at","dat","limit","fourier","res","residue","seriescoef","taylor","laurent",
        "realroots","solve","csolve","roots","factor","pgcd","int","risch","ft","laplace","ift","ilaplace","ifourier",
        "diff","sum","prod"
    };
    unsigned i=0;
    while(strcmp(s,binders[i])) if(++i==sizeof binders/sizeof *binders) return 0;
    bool der=!strcmp(s,"diff"),gcd=!strcmp(s,"pgcd");
    const char *p=next_arg(cursor);
    if(gcd && p) p=next_arg(p);
    bool sys=!strcmp(s,"solve") || !strcmp(s,"csolve");
    if(!p && sys) {
        differentiating|=1u<<('x'-'a');
        return 1;
    }
    if(!p) return 0;
    uint32_t mask=label_mask(p,sys);
    unsigned stop=gcd?3:2;
    if(der && !mask && !next_arg(p)) {
        /* Two arguments, with an order expression rather than a
           variable name. A reduced letter must never change the mode. */
        differentiating|=1u<<('x'-'a');
        return 2|4;
    }
    if(!mask) return stop|4;
    if(!strcmp(s,"sum") || !strcmp(s,"prod")) indices|=mask;
    else {
        if(!strcmp(s,"ft") || !strcmp(s,"laplace") || !strcmp(s,"ift") || !strcmp(s,"ilaplace")) {
            uint32_t target=label_mask(next_arg(p),false);
            mask|=target;
            stop=target?3:3|4;
        }
        if(!strcmp(s,"int") || !strcmp(s,"risch")) {
            const char *q=next_arg(p);
            if(q && !next_arg(q)) stop=3;
        }
        differentiating|=mask;
    }
    return stop;
}
/* A large triangular matrix of small signed integer literals
   needs only its diagonal. Before evaluating any other syntax,
   restore the cursor and let the full parser handle it once. */
static E read_triangle736(void)
{
    /* Seven separators in the first row imply at least eight
       columns. Leave short rows entirely to the ordinary parser. */
    const char *p=space(cursor+1);
    if(*p!='[') return 0;
    for(int sep=0;sep<7;p++) {
        if(!*p || *p==']') return 0;
        if(*p==',') sep++;
    }
    int n=0,i=0;
    E *d=NULL,first=0;
    bool upper=true,lower=true;
    if(!take('[')) return 0;
    do {
        tick();
        if(!take('[') || (n && i>=n)) return 0;
        int j=0;
        do {
            bool minus=take('-');
            if(!minus) take('+');
            if(!digit(peek())) return 0;
            int v=0;
            do {
                if(v>99999999) return 0;
                v=v*10+(*cursor++-'0');
            } while(digit(*cursor));
            if(i==j) {
                E a=integer(minus?-v:v);
                if(i) d[i]=a; else first=a;
            } else if(v) {
                if(i>j) upper=false; else lower=false;
                if(!upper && !lower) return 0;
            }
            j++;
        } while(take(','));
        if(!take(']')) return 0;
        if(!i) {
            if(j<8 || j>CAS_GRID/j) return 0;
            n=j;
            d=scratch_try(n*sizeof *d);
            if(!d) return 0;
            d[0]=first;
        } else if(j!=n) return 0;
        i++;
    } while(take(','));
    if(i!=n || !take(']') || !take(')')) return 0;
    extern E cas_diagonal_det736(E *,int);
    return cas_diagonal_det736(d,n);
}

#endif
static E arguments(char *name) {
#ifdef CAS_GIII
    bool previous_jet=tail_jet;
    tail_jet=false;
    if(name && *name=='d' && !locals && !skipping && level<=92 &&
       !strcmp(name,"det") && peek()=='[') {
        const char *start=cursor;
        CasCheckpoint c=cas_checkpoint();
        E y=read_triangle736();
        scratch_release(c.mem);
        if(y) {tail_jet=previous_jet;return retain_expr(c.pool,y);}
        rewind_pool(c.pool);
        cursor=start;
    }
    if(!locals && !skipping && name && !strcmp(name,"piece")) {
        E p=conditional();
        tail_jet=previous_jet;
        return p;
    }
#else
    if(!locals && !skipping && name && !strcmp(name,"piece")) return conditional();
#endif
#ifdef CAS_GIII
    /* Ordinary calls use six inline handles. Only variable-binding
       operators scan ahead. Long lists use disposable scratch memory. */
    /* Reclaim the entire argument tree once a composite operator has
       returned. In particular, consecutive at() calls should not keep
       a complete copy of each preceding conditional matrix. A parent
       integral can keep radicands outside the returned expression. */
    int start=mark();
    E *saved=radicands,roots=0;
    int extreme=extrema_name(name);
    bool bounds=!locals && !skipping && name && !strcmp(name,"int") && next_arg(cursor);
    bool previous_check=checking_limit;
    bool limit_call=!locals && !skipping && name && !strcmp(name,"limit");
    if(bounds || limit_call) {
        checking_limit=limit_call;
        radicands=&roots;
    }
    else if(saved && name) {
        /* Operators binding their own variables do not constrain
           the surrounding integration variable. */
        radicands=NULL;
        for(int k=SIN;k<=FACT;k++) if(!strcmp(name,names[k])) radicands=saved;
        if(checking_limit && !strcmp(name,"log")) radicands=saved;
    }
    bool outer=strict_input,probe=point_probe;
    bool cs=name && !strcmp(name,"csolve"),sol=name && !strcmp(name,"solve");
    bool outer_poly=polynomial_equation;
    bool outer_cs=complex_equation,outer_simple=simplifying;
    if(name && !strcmp(name,"simplify")) simplifying=true;
    else if(name && (!strcmp(name,"int") || !strcmp(name,"diff") ||
       !strcmp(name,"limit") || !strcmp(name,"solve") || !strcmp(name,"sum"))) simplifying=false;
    if(cs || sol) { complex_equation=cs; polynomial_equation=sol; }
    else if(name && (!strcmp(name,"diff") ||
            !strcmp(name,"int") || !strcmp(name,"sum") || !strcmp(name,"prod")))
        complex_equation=polynomial_equation=false;
    if(cs || sol || (name && !strcmp(name,"dat"))) point_probe=true;
    else if(name && (!strcmp(name,"int") || !strcmp(name,"sum") || !strcmp(name,"prod") || !strcmp(name,"at") || !strcmp(name,"diff"))) point_probe=false;
    if(name && !strcmp(name,"risch")) strict_input=true;
    uint32_t old=indices,outer_diff=differentiating;
    unsigned stop=!locals && name && !skipping?scope(name):0;
    E base[6]={0},*args=base;
    int n=0,cap=6,mem=scratch_mark();
    do {
        if(n==cap) {
            if(name && !extreme && (name[1] || n>=CAS_FORMALS)) return fail("Check arguments");
            cap*=2;
            E *next=scratch(cap*sizeof *args);
            memcpy(next,args,n*sizeof *args);
            args=next;
        }
        /* The indeterminate belongs only to the output polynomial.
           Evaluate the matrix in its ordinary environment. */
        if(n==1 && name && !strcmp(name,"charpoly") && !locals && !skipping) {
            uint32_t mask=label_mask(cursor,false);
            if(!mask) return fail("Need variable name");
            differentiating|=mask;
            stop=2;
        }
        bool endpoint=n==2 && name && !strcmp(name,"limit");
        bool outer_bound=bound_expression;
        bound_expression=bounds && (n==2 || n==3);
        tail_jet=limit_call && !n;
        bool dp=decimal_approx;
        if(name && !strcmp(name,"approx")) decimal_approx=true;
        bool decimal=product_decimal;
        if(name && !skipping && !locals &&
           ((!n && !strcmp(name,"prod") && infinite_product(cursor)) ||
            (n==2 && !strcmp(name,"at") && cas_guard_product721(args[0]))))
            product_decimal=true;
        E arg=expr(endpoint?LIMIT_TARGET:1);
        decimal_approx=dp;
        product_decimal=decimal;
        tail_jet=false;
        bound_expression=outer_bound;
        args[n]=(name && n && name[1] && !extreme)?cas_plain(arg):arg;
        point_probe=probe;
        if(cs || sol) complex_equation=polynomial_equation=false;
        n++;
        if(endpoint && (*cursor=='+' || *cursor=='-')) {
            int side=*cursor++=='+'?1:-1;
            E at=args[2];
            if(!skipping && (side>0?op(at)==INF:op(at)==NEG && op(left(at))==INF))
                return fail("Invalid limit side");
            args[n++]=integer(side);
        }
        strict_input=outer;
        if(bounds || limit_call) radicands=NULL;
        if((unsigned)n==(stop&3)) {
            indices=old; differentiating=outer_diff;
            if((stop&4) && (op(args[n-1])==VAR ||
               (op(args[n-1])==LIST && (cs || !strcmp(name,"solve")))))
                return fail("Need variable name");
        }
    } while(take(','));
    indices=old; differentiating=outer_diff;
    if(!take(name?')':']')) return fail(name?"Expected )":"Expected ]");
    if(outer && !skipping && !locals && n==1 && name &&
       (!strcmp(name,"ln") || !strcmp(name,"log")) && wave_zero(cas_plain(args[0]))) {
        if(!deferred) return fail("No real interval");
        args[0]=node(DIV,integer(1),integer(0));
    }
    complex_equation=outer_cs; polynomial_equation=outer_poly; tail_jet=previous_jet; simplifying=outer_simple;
    radicands=saved;
    checking_limit=previous_check;
    if(roots && limit_call && (n==3 || (n==4 && (isint(args[3],1) || isint(args[3],-1)))) &&
       op(args[1])==VAR && cas_scalar_input(args[2]) && !depends(args[2],args[1])) {
        extern void cas_limit_domains72(E,E,E,int,E);
        cas_limit_domains72(roots,args[1],args[2],n==4?num(args[3]):0,cas_plain(args[0]));
    }
    if(bounds && n==4) cas_integral_digits=true;
    if(roots && bounds && n==4 && op(args[1])==VAR) {
        extern void cas_root_domains(E,E,E,E);
        cas_root_domains(roots,args[1],args[2],args[3]);
    }
    /* Re-reading a nested finite product with bounds depending on an
       outer index must not split it into two overflowing gamma values. */
    extern bool cas_enclosing_bound712(const E *,uint32_t);
    E result=skipping?integer(0):extreme?extrema(extreme,args,n):
             indices && name && !strcmp(name,"prod") && n==4 && op(args[3])!=INF &&
                 cas_enclosing_bound712(args,indices)?
                 cas_finite_fold(FINITE_PRODUCT,args[0],args[1],args[2],args[3]):
             name?dispatch(name,args,n):cas_guard_list(args,n);
    scratch_release(mem);
    if(!locals && name && !saved && mark()-start>24)
        return retain_expr(start,result);
    return result;
#else
    /* Most functions have only one argument. Keep long vectors off
       the call stack without making an allocation on each unary call. */
    E small[4]={0},*args=small;
    int n=0,mem=scratch_mark();
    do {
        if(n==32) return fail("List max 32");
        if(n==4) {
            args=scratch(32*sizeof(E));
            memcpy(args,small,sizeof small);
        }
        args[n++]=expr(1);
    } while(take(','));
    if(!take(name?')':']')) return fail(name?"Expected )":"Expected ]");
    if(outer && !skipping && !locals && n==1 && name &&
       (!strcmp(name,"ln") || !strcmp(name,"log")) && wave_zero(args[0])) {
        if(!deferred) return fail("No real interval");
        args[0]=node(DIV,integer(1),integer(0));
    }
    E result=skipping?integer(0):name?dispatch(name,args,n):list(args,n);
    scratch_release(mem);
    return result;
#endif
}
#ifdef CAS_GIII
/* Graph coordinates shadow registers only in the current formula.
   Keep primitive graph operators unevaluated (in particular x/x at
   the origin). Reduce other calls once using ordinary binder scopes. */
static bool graph_primitive(const char *name) {
    if(extrema_name(name) || !strcmp(name,"psi")) return true;
    for(int k=CONJ_FN;k<=IM_FN;k++) if(!strcmp(name,names[k])) return true;
    if(!strcmp(name,"piece") || !strcmp(name,"step") || !strcmp(name,"log")) return true;
    for(int k=SIN;k<=FACT;k++) if(!strcmp(name,names[k])) return true;
    for(int k=ERF_FN;k<=ZETA_FN;k++) if(!strcmp(name,names[k])) return true;
    return false;
}
static E call(char *name) {
    if(!locals || graph_primitive(name)) return arguments(name);
    const char *bindings=locals;
    uint32_t outer=differentiating;
    while(*locals) differentiating|=1u<<(*locals++-'a');
    locals=NULL;
    E result=cas_plain(arguments(name));
    differentiating=outer; locals=bindings;
    return result;
}
#endif
static E atom(void) {
    char c=peek();
    if(digit(c)||c=='.') return literal();
    if(take('(')) {
        E e=expr(1);
        if(!take(')')) return fail("Expected )");
        return e;
    }
    if(take('[')) return arguments(NULL);
    if(take('-')) {
        E a=expr(4);
#ifdef CAS_GIII
        if(!locals && !skipping) {
            E value=cas_plain(a);
            operand(value);
            return cas_guard_op(NEG,a,0,neg(value));
        }
#endif
        return locals && op(a)!=NUM?node(NEG,a,0):neg(a);
    }
    if(take('+')) return expr(4);
    if(!alpha(c)) return fail("Expected expression");
    char s[14];
    int n=0;
    while(alpha(*cursor)) {
        if(n>=13) return fail("Name too long");
        s[n++]=lower(*cursor++);
    }
    s[n]=0;
#ifdef CAS_GIII
    if(!strcmp(s,"ans")) {
        /* Recalling Ans must preserve the exact stored expression, even
           when the producer deliberately kept a local series unexpanded. */
        ordinary=false;
        if(recorded) return fail("Saved answer");
        if(cas_ans_target(cursor-3)) return fail("Ans is read-only");
        watch(cursor-3,1);
        return skipping?integer(0):locals?cas_answer():read_scalar(0);
    }
#endif
#ifdef CAS_GIII
    if(n==1 && !recorded && !cas_letter_constant(cursor[-1]) && *space(cursor)=='(' &&
       (cas_function_get(c) || c==defining) &&
       !((param_mask|indices|differentiating)&(1u<<(c-'a'))) &&
       !(locals && strchr(locals,c))) {
        if(c==defining) return fail("Recursive function");
        if(c==watch_target) watch(cursor-1,3);
        take('(');
        return call(s);
    }
    if(n>1 && take('(')) return call(s);
#else
    if(n>1 && take('(')) return arguments(s);
#endif
    if(!strcmp(s,"pi")) return cas_pi();
    if(!strcmp(s,"inf")) return node(INF,0,0);
#ifdef CAS_GIII
    if(!strcmp(s,"eulergamma")) return node(EULERG,0,0);
    for(int k=NO_DIAG;k<=NO_SOLUTION;k++) if(!strcmp(s,names[k]))
        return skipping || deferred?node(k,0,0):cas_branch_error(k);
#endif
    if(n!=1) return fail("Use * or function()");
#ifdef CAS_GIII
    if(cas_letter_constant(cursor[-1])) return node(c=='i'?IMAG:EULER,0,0);
#else
    if(c=='i') return node(IMAG,0,0);
    if(c=='e') return node(EULER,0,0);
#endif
#ifdef CAS_GIII
    if(recorded) return var(c);
    if(param_mask & (1u<<(c-'a'))) return cas_function_formal(param_list,c);
    if(((indices|differentiating)&(1u<<(c-'a'))) || (locals && strchr(locals,c))) return var(c);
    if(skipping) return integer(0);
    if(c==watch_target) watch(cursor-1,2);
    if(!locals || cas_graph_get(c) || cas_function_get(c)) return read_scalar(c);
#endif
    return lookup(c);
}
static E expr(int floor) {
    tick();
#ifdef CAS_GIII
    /* On SH, tick also checks the actual remaining stack before descent. */
    if(++level>96) fail("Input nesting");
#else
    if(++level>26) fail("Input nesting");
#endif
    E a=atom();
    for(;;) {
        char c=peek();
        int k=NONE,skip=1;
#ifdef CAS_GIII
        /* One postfix bracket may select several levels. Select each
           level while reading it. No list of indices or nested parser
           frames are needed, even for arbitrarily chained brackets. */
        if(c=='[') {
            cursor++;
            do {
                if(peek()==']' || peek()==',' || !peek()) return fail("Missing index");
                E i=expr(1);
                if(!skipping) a=cas_guard_pick(a,i,deferred);
            } while(take(','));
            if(!take(']')) return fail("Expected ]");
            continue;
        }
#endif
        if(c=='!'&&cursor[1]!='=') {
            cursor++;
            if(skipping) continue;
#ifdef CAS_GIII
            E source=a;
            a=cas_plain(a);
            if(!locals) scalar_slot(a);
            if(cas_has_signal(a)) cas_signal_check(FACT,a,0);
            if(indices) { a=cas_sum_factorial(a); continue; }
#endif
            a=locals?node(FACT,a,0):unary(FACT,a);
#ifdef CAS_GIII
            a=cas_guard_op(FACT,source,0,a);
#endif
            continue;
        }
#ifdef CAS_GIII
        if(floor==LIMIT_TARGET && (c=='+' || c=='-') && *space(cursor+1)==')') break;
#endif
        if(c=='+') k=ADD;
        else if(c=='-') k=SUB;
        else if(c=='*') k=MUL;
        else if(c=='/') k=DIV;
        else if(c=='^') k=POW;
        else if(c=='=') { k=EQ; if(cursor[1]=='=') skip++; }
        else if((c=='<'||c=='>'||c=='!') && cursor[1]=='=') {
            k=c=='<'?LE:c=='>'?GE:NE; skip++;
        }
        else if(c=='<') k=LT;
        else if(c=='>') k=GT;
        else if(alpha(c)||c=='(') { k=MUL; skip=0; }
        else break;
        if(prec(k)<floor) break;
        cursor+=skip;
        E b=expr(prec(k)+(k!=POW));
        if(!skipping) {
#ifdef CAS_GIII
            E first=a,second=b;
            a=cas_plain(a); b=cas_plain(b);
            if(!locals && (k==ADD || k==SUB)) {
                extern E cas_group_sum71(E);
                a=cas_group_sum71(a);
            }
            /* Fold only total arithmetic on literal rationals. This keeps
               the exact denominator of a real root but leaves all domain
               holes, including 0^0 and x/x, for the graph evaluator. */
            if(!locals) {
                if(k>=EQ) scalar_slot(a); else operand(a);
                if(k==POW || k>=EQ) scalar_slot(b); else operand(b);
            }
            if(k==POW && op(b)==NUM && den(b)%2==0) remember(a);
            /* Preserve small offsets inside the integrand as well as
               in a bound. Rounding x-c+1/10^18 to x-c can turn two
               distinct Gaussian centres into a single centre. */
            if(checking_limit && k>=ADD && k<=POW &&
               (contains_kind(a,DIVERGES) || contains_kind(b,DIVERGES) ||
                (contains_kind(a,FINITE_SUM) && contains_kind(a,INF)) ||
                (contains_kind(b,FINITE_SUM) && contains_kind(b,INF))))
                a=node(k,a,b);
            /* Exact inversion of a long unit perturbation can exhaust
               the integer width while subtracting its Taylor terms.
               Keep the exponent visible in approximate arithmetic. */
            else if(!locals && decimal_approx && k==POW && cas_exact_den(b)==1 &&
                    num(b)<0 && op(a)==DIV && integral(left(a)) && integral(right(a)) &&
                    op(right(a))==WIDE && fabs(lit_gap740(a,integer(1),false))<1.e-12)
                a=node(POW,a,b);
            else if(tail_jet && (contains_kind(a,TAYLOR710) || contains_kind(b,TAYLOR710)))
                a=node(k,a,b);
            else if(!locals && k==DIV && op(b)==WIDE &&
               (op(a)==NUM || op(a)==WIDE) && !isint(a,0) &&
               (bound_expression || (checking_limit && deferred) || (radicands && !checking_limit &&
                fabs(scalar(a))<1.e-4*fabs(scalar(b)))))
                a=node(k,a,b);
            else if((bound_expression || (radicands && !checking_limit)) &&
                !locals && (k==ADD || k==SUB) &&
                ((op(a)==REAL && fabs(scalar(a))<1.e-4) ||
                 (op(b)==REAL && fabs(scalar(b))<1.e-4)))
                a=node(k,a,b);
            else if(!locals && simplifying && k>=ADD && k<=POW &&
                    ((k==DIV && contains_kind(b,VAR)) ||
                     (k==POW && cas_exact_num(b)<0 && contains_kind(a,VAR)) ||
                     contains_kind(a,DIV) || contains_kind(b,DIV) ||
                     ((contains_kind(a,POW)||contains_kind(b,POW)) &&
                      (contains_kind(a,VAR)||contains_kind(b,VAR))) ||
                     ((contains_kind(a,LOG)||contains_kind(b,LOG)||contains_kind(a,SQRT)||
                       contains_kind(b,SQRT)) && (contains_kind(a,VAR)||contains_kind(b,VAR)))))
                a=node(k,a,b);
            /* Solve may simplify polynomial arithmetic as usual. Keep
               every original divisor and its enclosing operators so
               cancellation cannot make a forbidden point a solution. */
            else if(!locals && polynomial_equation && k>=ADD && k<=POW &&
                    ((k==DIV && contains_kind(b,VAR)) ||
                     (k==POW && op(b)==NUM && num(b)<=0 && contains_kind(a,VAR)) ||
                     cas_solve_poles719(a,false) || cas_solve_poles719(b,false)))
                a=node(k,a,b);
            else if(!locals && complex_equation && k>=ADD && k<=POW &&
                    ((k==DIV && contains_kind(b,VAR)) ||
                     (k==POW && contains_kind(a,VAR) && (cas_exact_den(b)!=1 || cas_exact_num(b)<=0)) ||
                     ((contains_kind(a,DIV) || contains_kind(b,DIV) ||
                       contains_kind(a,POW) || contains_kind(b,POW)) &&
                      (contains_kind(a,VAR) || contains_kind(b,VAR)))))
                a=node(k,a,b);
            else if(!locals && point_probe &&
               ((k==DIV && contains_kind(b,VAR)) ||
                (k==POW && ((cas_exact_num(b)<0) ||
                 (!defining && op(a)==SQRT)) && contains_kind(a,VAR))))
                a=node(k,a,b);
            else if(!locals && deferred && ((k==DIV && isint(b,0)) || cas_hold_op(k,a,b)))
                a=node(k,a,b);
            else if(!locals && ((k==DIV && wave_zero(b)) ||
                    (k==POW && cas_exact_num(b)<0 && wave_zero(a)))) {
                if(!deferred) return fail(strict_input?"No real interval":"Divide by zero");
                /* Leave a guarded pole until a symbolic piece selects
                   this branch. The other arm can be perfectly valid. */
                a=node(DIV,integer(1),integer(0));
            } else if(indices && cas_sum_scale(k,a,b,indices)) a=node(k,a,b);
            else if(!locals && k==DIV && !isint(b,0) &&
               ((op(a)==WIDE && (op(b)==WIDE || cas_exact_den(b)==1)) ||
                (op(b)==WIDE && cas_exact_den(a)==1))) {
                /* Read exact large displayed quotients back without a
                   detour through a rounded decimal. Reduce before storing. */
                a=cas_input_ratio713(a,b);
            }
            else if(locals && k>=ADD && k<=DIV && op(a)==NUM && op(b)==NUM &&
               (k!=DIV || num(b)!=0)) a=binary(k,a,b);
            else
#endif
            a=locals?node(k,a,b):binary(k,a,b);
#ifdef CAS_GIII
            a=cas_guard_op(k,first,second,a);
#endif
        }
    }
    level--;
    return a;
}
#ifdef CAS_GIII
E parse_formula(const char *s,const char *bindings) {
    return parse_formula_watch(s,bindings,0,NULL);
}
E parse_formula_watch(const char *s,const char *bindings,char target,uint8_t *used) {
    start_parse();
    watch_src=s; watch_bits=used; watch_target=target;
    radicands=NULL; deferred=strict_input=false; indices=differentiating=0; locals=bindings; cursor=s; level=0; skipping=false;
    E result=expr(1);
    if(peek()) fail("Plot: syntax");
    locals=NULL;
    return result;
}
#endif
#ifdef CAS_GIII
/* Parse the saved answer, never the original command. Every letter in
   the recorded result already had its meaning fixed when it was saved.
   In particular it must not turn into a newly assigned graph, number,
   matrix, or function. There is no assignment or slot write here. */
E parse_saved_answer(const char *s) {
    start_parse();
    recorded=true;
    cursor=s; level=0; skipping=false; locals=NULL; radicands=NULL;
    deferred=strict_input=false; indices=differentiating=0;
    E result=expr(1);
    if(peek()) return fail("Saved answer");
    return cas_plain(result);
}
#endif
E parse(const char *s,int *assign) {
#ifdef CAS_GIII
    cas_integral_digits=false;
    /* Boxed coordinates are bound before parse_formula_watch. Reject
       them before case folding, even in a skipped arm or a definition. */
    if(strpbrk(s,GRAPH_LETTERS)) fail("Graph variable only");
    start_parse();
    radicands=NULL; deferred=strict_input=false; indices=differentiating=0; locals=NULL;
#endif
    cursor=s;
    level=0;
    skipping=false;
    char c=peek();
#ifdef CAS_GIII
    if(alpha(c) && *space(cursor+1)=='(') {
        int slot=-1;
        const char *rhs=cas_function_header(cursor,&slot,&param_list,&param_mask);
        if(rhs) {
            cursor=rhs; defining='a'+slot; point_probe=true;
            E body=expr(1);
            if(peek()) return fail("Unexpected token");
            *assign=26+slot;
            return cas_function_make(param_list,body);
        }
    }
#endif
    if(alpha(c)) {
        const char *old=cursor++;
        if(take(':')) {
            if(!take('=')) return fail("Use :=");
#ifdef CAS_GIII
            if(cas_letter_constant(*old)) return fail("Reserved e,i");
#else
            if(c=='e'||c=='i') return fail("Reserved e,i");
#endif
            *assign=c-'a';
        } else cursor=old;
    }
#ifdef CAS_GIII
    /* An ordinary slot is exactly one letter. Reject a malformed name
       before trying to read it as arithmetic (including a trailing sign).
       Calls, subscripts and Ans have their own more specific diagnostics. */
    if(*assign<0) {
        const char *sep=strchr(cursor,':');
        if(sep && *space(sep+1)=='=' && !cas_ans_target(cursor)) {
            const char *p=cursor;
            while(p<sep && *p!='(' && *p!='[') p++;
            if(p==sep) return fail("Need variable name");
        }
    }
#endif
    E result=expr(1);
    if(peek()) fail("Unexpected token");
#ifdef CAS_GIII
    if(ordinary && !locals && op(result)>=ADD && op(result)<=ABS && !contains_kind(result,LIST) &&
       !contains_kind(result,PAIR) && !contains_kind(result,PIECE) && strlen(s)<160) {
        extern E cas_simplify710(E,bool);
        result=cas_simplify710(result,false);
    }
#endif
    return result;
}
