/* FINITE_SUM(body, PAIR(index, PAIR(start, end))). A binder scopes
   only its body. Use actual expression handles throughout, so pool
   relocation, cancellation and assignment require no extra state. */
#include "integrate.h"

enum { HELD_SUM=1u<<30, LARGE_FACTORIAL=1u<<29, CENTRAL=1u<<28, CONSTANT=1u<<27 };
static bool large(E n) {
    return ((cas_exact_den(n)==1) || op(n)==WIDE) &&
           num64(n)>CAS_OUTPUT/2+99;
}

/* No digit expansion takes place inside a finite sum. Only this entry
   accepts a constant beyond the ordinary factorial output limit. */
E cas_sum_factorial(E n) {
    return large(n)?node(FACT,n,0):unary(FACT,n);
}

/* Exact telescoping before numeric evaluation. For r=c*j nonzero,
   P=sum_{k=0}^d (d!/(d-k)!) x^(d-k) (-1)^k/r^(k+1) satisfies
   P' + r P = x^d. The product rule otherwise subtracts two terms of
   size d!/|r|^d, losing the entire result even at moderate d.
   Check the whole identity including the binder and both associations
   of each product, since parsing a printed answer associates left. */
static bool triple(E f,E *a,E *b,E *c,int last) {
    if(op(f)!=MUL) return false;
    E u=left(f),v=right(f);
    if(op(v)==last && op(u)==MUL) { *a=left(u); *b=right(u); *c=v; }
    else if(op(v)==MUL) { *a=u; *b=left(v); *c=right(v); }
    else return false;
    return true;
}
/* Return the exponential rate from the polynomial in a single mode.
   In particular, keep this polynomial intact when a short inner sum
   would otherwise be expanded by the text parser. */
E cas_mode_rate(E row,E k,E d,E *x) {
    E ratio,p,w;
    if(op(d)!=NUM || den(d)!=1 || num(d)<1 ||
       !triple(row,&ratio,&p,&w,DIV) || op(w)!=DIV || op(p)!=POW ||
       op(ratio)!=DIV || op(right(ratio))!=FACT) return 0;
    E rate=left(right(w)),h=sub(d,k);
    *x=left(p);
    if(op(*x)!=VAR || *x==k || right(p)!=h ||
       ratio!=node(DIV,cas_sum_factorial(d),node(FACT,h,0)) ||
       op(rate)!=MUL || op(left(rate))!=NUM || !num(left(rate)) ||
       op(right(rate))!=VAR || right(rate)==k || right(rate)==*x ||
       w!=divide(power(integer(-1),k),power(rate,add(k,integer(1))))) return 0;
    return rate;
}
E cas_mode_derivative(E body,E j,E bounds,E x) {
    E a=left(bounds),b=right(bounds);
    if(!((cas_exact_num(a)>0) || (cas_exact_num(b)<0))) return 0;
    bool negative=op(body)==NEG;
    if(negative) body=left(body);
    if(op(body)==MUL && op(right(body))==NEG) {
        negative=!negative;
        body=node(MUL,left(body),left(right(body)));
    }
    E coeff,e,s;
    if(!triple(body,&coeff,&e,&s,FINITE_SUM) || op(e)!=EXP || op(s)!=FINITE_SUM)
        return 0;
    E arg=right(s),k=left(arg),d=right(right(arg)),v;
    if(k==x || k==j || !isint(left(right(arg)),0)) return 0;
    E r=cas_mode_rate(left(s),k,d,&v);
    if(!r || x!=v || right(r)!=j || left(e)!=mul(r,x) || depends(coeff,x))
        return 0;
    E y=mul(coeff,mul(e,power(x,d)));
    return negative?neg(y):y;
}

static uint32_t letters(E f) {
    tick();
    if(op(f)==VAR) {
        unsigned d=(unsigned)(letter(f)-'a');
        return d<26?1u<<d:1u<<31;
    }
    if(op(f)<ADD) return 0;
    uint32_t flags=op(f)==FINITE_SUM || op(f)==FINITE_PRODUCT?HELD_SUM:0;
    if(op(f)==FACT) {
        if(large(left(f))) flags|=LARGE_FACTORIAL;
        if(op(left(f))==NUM && num(left(f))>=32) flags|=CONSTANT;
    } else if(op(f)==DIV) {
        E j; int sign;
        if(cas_central_ratio(f,&j,&sign)) flags|=CENTRAL;
    }
    while(op(f)==LIST) { flags|=letters(left(f)); f=right(f); }
    return flags | letters(left(f)) | letters(right(f));
}

bool cas_index_bound(E a) {
    return (cas_exact_den(a)==1) || op(a)==WIDE ||
           (cas_scalar_input(a) && (letters(a)&((1u<<26)-1)) && !contains_kind(a,IMAG) && !contains_kind(a,INF));
}

static bool empty(E a,E b) {
    return (op(a)==NUM || op(a)==WIDE) && (op(b)==NUM || op(b)==WIDE)
        && cas_index_bound(a) && cas_index_bound(b) && num64(b)<num64(a);
}

E cas_finite_fold(int kind,E f,E x,E a,E b) {
    if(!f || op(x)!=VAR || op(f)==LIST) return fail("Need free variable");
    if(letter(x)<'a' || letter(x)>'z')
        return fail("Need sum index");
    if(!cas_index_bound(a) || !cas_index_bound(b)) return fail("Need integer bounds");
    if(depends(a,x) || depends(b,x)) return fail("Bound uses variable");
    if(empty(a,b)) return integer(kind==FINITE_PRODUCT);
    return node(kind,f,node(PAIR,x,node(PAIR,a,b)));
}
E cas_finite_sum(E f,E x,E a,E b) {
    return cas_finite_fold(FINITE_SUM,f,x,a,b);
}

/* Both reading and specializing a bound expression normally divide
   its leading rational coefficient by a scalar. Leave the quotient
   exact if the reduced denominator no longer fits a NUM. */
bool cas_sum_denominator(E a,E b) {
    if(cas_exact_den(b)!=1 || num(b)<=1) return false;
    if(op(a)==MUL) a=left(a);
    if(op(a)!=NUM || den(a)==1) return false;
    int d=num(b),p=num(a);
    if(den(a)<=INT32_MAX/d) return false;
    if(p<0) p=-p;
    while(p) { int r=d%p; d=p; p=r; }
    return den(a)>INT32_MAX/(num(b)/d);
}

/* Preserve removable holes on the index lattice both when reading
   a sum and when specializing a parameter of a held sum. Formal
   cancellation outside the binder is unchanged. */
bool cas_sum_scale(int k,E a,E b,uint32_t indices) {
    if(k==DIV) {
        if(op(b)==NUM) return cas_sum_denominator(a,b);
        if(op(a)==NEG) a=left(a);
        if(op(b)==NEG) b=left(b);
        if(a==b || (op(a)==MUL && (left(a)==b || right(a)==b)) ||
           (op(a)==POW && left(a)==b) || isint(a,0))
            return (letters(b)&indices)!=0;
        if(op(b)==DIV) return (letters(right(b))&indices)!=0;
    } else if(k==MUL) {
        if(op(a)==DIV && right(a)==b) return (letters(b)&indices)!=0;
        if(op(b)==DIV && right(b)==a) return (letters(a)&indices)!=0;
    }
    /* Powers in normalized binomial coefficients exceed signed
       64 bits from j=32. Preserve those powers in the binder. */
    return k==POW && (isint(a,4) || isint(a,-4)) &&
           cas_exact_den(b)==1 && num(b)>=32;
}

/* Preserve the finite weights of a coefficient row. Ordinary nested
   products, e.g. sum(prod(k,k,1,j),j,0,4), still fold normally. */
static bool row_product(E body,E k,E lo,E hi) {
    if(isint(lo,0)) return op(hi)==SUB && op(body)==SUB && right(body)==k;
    if(!isint(lo,1)) return false;
    if(op(body)==DIV && right(body)==k && op(left(body))==MUL) return true;
    return op(body)==NEG && op(left(body))==SUB && right(left(body))==k;
}
bool cas_enclosing_bound712(const E *args,uint32_t indices) {
    return row_product(args[0],args[1],args[2],args[3]) &&
           (letters(args[3])&indices)!=0;
}
bool cas_nested_weight712(E body,E j) {
    if(op(body)==MUL)
        return cas_nested_weight712(left(body),j) || cas_nested_weight712(right(body),j);
    if(op(body)!=FINITE_PRODUCT) return false;
    E args=right(body),bound=right(args);
    return row_product(left(body),left(args),left(bound),right(bound)) &&
           depends(right(bound),j);
}
bool cas_keep_factorials(E f,E upper) {
    uint32_t bits=letters(f);
    /* Keep the constant exact on re-entry. A short interval at a large
       index needs the same protection: (2*j)! exceeds double at j=86,
       even when the interval consists of a single term. */
    return (bits&LARGE_FACTORIAL) || ((bits&CENTRAL) &&
        ((bits&CONSTANT) || (cas_exact_den(upper)==1 && num(upper)>=86)
                         || op(upper)==WIDE));
}
bool cas_sum_held(E f) { return (letters(f)&HELD_SUM)!=0; }

bool cas_sum_parameters(E f,E x) {
    unsigned d=(unsigned)(letter(x)-'a');
    return d>=26 || (letters(f) & ~(1u<<d))!=0;
}

/* Alpha-renaming reserves even nonfree names: an inner binder may
   otherwise capture occurrences of the outer index. */
static E fresh(uint32_t used) {
    for(char c='a';c<='z';c++) if(c!='i' && c!='e' && !(used&(1u<<(c-'a')))) {
        E name=lookup(c);
        if(op(name)==VAR && letter(name)==c) return name;
    }
    return fail("No free sum index");
}
/* Differentiate one factor at a time. Prefix and suffix products stay
   valid at roots, unlike a logarithmic derivative containing f'/f. */
E cas_product_diff(E f,E x) {
    E args=right(f),bounds=right(args),i=left(args),body=left(f);
    if(depends(bounds,x)) return fail("Variable product bounds");
    E a=left(bounds),b=right(bounds),j=fresh(letters(f)|letters(x));
    E other=cas_sum_replace(body,i,j,true),one=integer(1);
    E l=cas_finite_fold(FINITE_PRODUCT,other,j,a,sub(i,one));
    E r=cas_finite_fold(FINITE_PRODUCT,other,j,add(i,one),b);
    return cas_finite_sum(mul(diff(body,x),mul(l,r)),i,a,b);
}
E cas_sum_subst(E f,E x,E v,bool guarded) {
    E body=left(f),t=right(f),index=left(t),bounds=right(t);
    if(!depends(f,x)){
        /* A coefficient outside the binder can be the last condition
           selected. If both logarithmic powers vanished while guarded,
           restore the ordinary p-series value only on the active arm. */
        if(!guarded && op(f)==FINITE_SUM && op(right(bounds))==INF &&
           op(body)==DIV && cas_exact_den(left(bounds))==1 &&
           num(left(bounds))>=1 && num(left(bounds))<=64){
            E top=left(body),bottom=right(body);
            E base=op(bottom)==POW?left(bottom):bottom;
            bool shifted=op(base)==ADD && left(base)==index &&
                cas_exact_den(right(base))==1 && num(right(base))>0 &&
                num(right(base))<=64-num(left(bounds));
            if((isint(top,1) || (op(top)==POW && isint(left(top),-1) &&
                right(top)==index)) && (base==index || shifted) &&
                !cas_sum_parameters(body,index)){
                E args[]={body,index,left(bounds),right(bounds)};
                return analysis("sum",args,4);
            }
        }
        return f;
    }
    if(!guarded && op(f)==FINITE_SUM && op(x)==VAR && op(v)==NUM) {
        extern E cas_quad_subst712(E,E,E);
        extern E cas_compose_subst713(E,E,E);
        E exact=op(body)==FINITE_SUM?cas_compose_subst713(f,x,v):
                op(body)==DIV?cas_logrow_at713(f,x,v):cas_quad_subst712(f,x,v);
        if(exact) return exact;
    }
    E (*replace)(E,E,E)=guarded?cas_guarded_subst:subst;
    E a=replace(left(bounds),x,v),b=replace(right(bounds),x,v);
    if(empty(a,b)) return integer(op(f)==FINITE_PRODUCT);
    if(depends(v,index)) {
        E next=fresh(letters(f)|letters(v)|letters(x));
        body=cas_sum_replace(body,index,next,true);
        index=next;
    }
    body=cas_sum_replace(body,x,v,guarded);
    if(op(f)==FINITE_SUM && op(b)==INF) {
        /* The outer convergence test chooses the branch before a
           numeric substitution. In an inactive branch keep the binder
           intact instead of evaluating a pole or expanding it again. */
        if(guarded) return node(FINITE_SUM,body,node(PAIR,index,node(PAIR,a,b)));
        E args[]={body,index,a,b};
        return analysis("sum",args,4);
    }
    if(op(f)==FINITE_PRODUCT && !guarded) return cas_product(body,index,a,b);
    /* If a symbolic bound has become concrete, a short rational
       sum may now hit a previously undecidable pole. */
    if(!guarded && op(body)==DIV && cas_exact_den(a)==1 && cas_exact_den(b)==1 &&
       (int64_t)num(b)-num(a)<32 && !cas_sum_parameters(body,index) &&
       polynomial_order(left(body),index)>=0 && polynomial_order(right(body),index)>0) {
        E args[]={body,index,a,b};
        return analysis("sum",args,4);
    }
    if(!guarded) {
        E y=cas_index_fold(FINITE_SUM,body,index,a,b);
        if(y) return y;
    }
    return cas_finite_fold(op(f),body,index,a,b);
}

/* C(2j,j)/s^j with s=4 or -4. In a finite sum, evaluating either
   factorial first overflows long before the coefficient becomes small.
   Recognize only the exact tree (2j)!/(s^j*j!^2), including the sign.
   The logarithmic Stirling series at j>=64 has next term <1e-18. */
bool cas_central_ratio(E f,E *index,int *sign) {
    E a=left(f),b=right(f);
    if(op(a)!=FACT || op(b)!=MUL) return false;
    E scale=left(b),sq=right(b);
    if(op(scale)!=POW || op(sq)!=POW || !isint(right(sq),2) ||
       op(left(sq))!=FACT) return false;
    E j=right(scale),r=left(a);
    if(j!=left(left(sq))) return false;
    if(cas_exact_den(j)==1) {
        if(num(j)<0 || num(j)>INT32_MAX/2 || !isint(r,2*num(j))) return false;
    } else if(op(j)!=VAR || op(r)!=MUL || !isint(left(r),2) || right(r)!=j)
        return false;
    if(!isint(left(scale),4) && !isint(left(scale),-4)) return false;
    *index=j;
    *sign=num(left(scale))<0?-1:1;
    return true;
}

double cas_central_value(double j,int sign) {
    if(!isfinite(j) || j<0 || j>INT32_MAX || floor(j)!=j) return NAN;
    double a=sign<0 && ((int)j&1)?-1:1;
    if(j<64) {
        for(int k=1;k<=(int)j;k++) a*=(2*k-1)/(2.*k);
        return a;
    }
    double t=1/j,z=t*t;
    double logc=t*(-1./8+z*(1./192+z*(-1./640+z*(17./14336))));
    return a*exp(logc)/sqrt(3.14159265358979323846*j);
}

