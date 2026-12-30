/* csolve: keep the original equation for exclusions and parameter replay. */
#include "qfield.h"
extern E cas_csolve_poly79(E,E);
extern E cas_csolve_parts79(E,E);
extern E cas_csolve_system79(E,E);
extern E cas_csolve_inverse79(E,E,E);
extern E cas_csolve_wave727(E,E);
extern E cas_exact_cx629(E);
extern bool cas_solve_value(E,CasRoot *);

static void checked(E f) {
    int k=op(f);
    if(k==EQ) {
        if(!cas_scalar_input(left(f)) || !cas_scalar_input(right(f))) fail("Need scalar");
    } else if(!cas_scalar_input(f)) fail("Need equality");
    if(contains_kind(f,INF)) fail("Need finite equation");
}
static E equation(E f) {
    if(op(f)!=EQ) return f;
    if(isint(right(f),0)) return left(f);
    if(isint(left(f),0)) return right(f);
    return sub(left(f),right(f));
}
/* Test exclusions before simplifying the numerator. A zero of an
   original denominator remains excluded even if the rational function
   is finite there after cancellation, or occurs in a nested divisor. */
static bool remove_factor(QPoly *p,E d,E x,bool *holes) {
    QFrac r;
    if(!qf_read(d,x,&r)) return false;
    if(qp_zero(&r.p)) fail("No solution");
    if(!r.p.d) return true;
    *holes=true;
    if(p->d) {
        QPoly g;
        if(!qp_gcd(&g,p,&r.p) || (g.d && !qp_div(p,p,&g))) return false;
    }
    return true;
}
static bool allowed(QPoly *p,E f,E x,bool *holes) {
    int k=op(f);
    if(k<ADD) return true;
    tick();
    E a=left(f),b=right(f);
    E d=k==DIV?b:k==POW && op(b)==NUM && cas_exact_num(b)<=0?a:0;
    if(d && depends(d,x) && !remove_factor(p,d,x,holes)) return false;
    return allowed(p,a,x,holes) && (!b || allowed(p,b,x,holes));
}
static E unique(E roots) {
    if(op(roots)!=LIST || !right(roots)) return roots;
    int mem=scratch_mark(),n=length(roots),m=0;
    E *out=scratch(n*sizeof(E));
    for(E p=roots;p;p=right(p)) {
        E a=cas_exact_cx629(left(p));
        if(m && out[m-1]==a) continue;
        if(m<96) {
            int i=0;
            while(i<m && out[i]!=a) i++;
            if(i<m) continue;
        }
        out[m++]=a;
    }
    E y=list(out,m);
    scratch_release(mem);
    return y;
}
static E rational(E raw,E body,E x,bool strict) {
    QFrac r;
    if(!qf_read(body,x,&r)) return 0;
    QPoly *p=&r.p;
    if(p->d>1) {
        QPoly g,der;
        if(!qp_deriv(&der,p) || !qp_gcd(&g,p,&der) || (g.d && !qp_div(p,p,&g))) return 0;
    }
    bool holes=false;
    if(strict && !allowed(p,raw,x,&holes)) return 0;
    if(!p->d){
        if(qp_zero(p)) return holes?fail("Infinite solutions"):cons(x,0);
        return fail("No solution");
    }
    if(p->d==1) return cons(divide(neg(p->c[0]),p->c[1]),0);
    if(!strict && !r.q.d && polynomial_order(body,x)==p->d) return 0;
    E f=qp_expr(p,x);
    return unique(algebra("solve",(E[]){f,x},2));
}

static E single(E raw,E x) {
    /* Keep parameter-only poles too. Their zero sets survive cancellation
       and an at() replay can turn them into literal zero divisors. */
    bool strict=cas_solve_poles719(raw,true);
    if(strict && cas_sum_parameters(raw,x))
        return cas_csolve_system79(cons(raw,0),cons(x,0));
    E body=equation(raw);
    bool mixed=contains_kind(raw,IMAG);
    bool parts=contains_kind(body,ABS) || contains_kind(body,CONJ_FN) ||
               contains_kind(body,RE_FN) || contains_kind(body,IM_FN);
    if(!strict && !depends(body,x) && !contains_kind(body,VAR)){
        E v=cas_exact_cx629(body);
        if(isint(v,0)) return cons(x,0);
        if(op(v)==NUM || op(v)==WIDE || op(v)==REAL || op(v)==IMAG) return fail("No solution");
        CasRoot r;
        if(cas_solve_value(v,&r) && (r.x || r.y)) return fail("No solution");
        return fail("Equation unresolved");
    }
    int degree=polynomial_order(body,x);
    if(!mixed && (strict || (degree>1 && degree<=ROOT_DEG)) && !cas_sum_parameters(raw,x)){
        CasCheckpoint c=cas_checkpoint();
        E result=rational(raw,body,x,strict);
        if(result) return result;
        cas_rewind(c.mem,c.pool);
    }
    if(parts && degree<0) {
        CasCheckpoint c=cas_checkpoint();
        E result=cas_csolve_parts79(body,x);
        if(result) return result;
        cas_rewind(c.mem,c.pool);
    }
    if(mixed || strict || (degree>=1 && contains_kind(body,REAL))){
        CasCheckpoint c=cas_checkpoint();
        E result=cas_csolve_poly79(raw,x);
        if(result) return result;
        cas_rewind(c.mem,c.pool);
    }
    if(degree>=0 && !strict) return unique(algebra("solve",(E[]){body,x},2));
    E value=cas_csolve_inverse79(raw,body,x);
    if(!value) value=cas_csolve_wave727(raw,x);
    return value?value:fail("Equation unresolved");
}
E cas_csolve79(E f,E x) {
    int saved=scratch_mark();
    tick();
    E y;
    if(op(f)==LIST || op(x)==LIST){
        if(op(x)!=LIST || op(f)!=LIST || !x || !f) return fail("Need two lists");
        for(E t=x;t;t=right(t)){
            if(op(left(t))!=VAR) return fail("Need variables");
            for(E q=right(t);q;q=right(q))
                if(left(t)==left(q)) return fail("Repeated variable");
        }
        for(E t=f;t;t=right(t)) checked(left(t));
        y=(!right(f) && !right(x))?single(left(f),left(x)):cas_csolve_system79(f,x);
    }else{
        if(op(x)!=VAR) return fail("Need variable name");
        checked(f);
        y=single(f,x);
    }
    scratch_release(saved);
    return y?y:fail("Equation unresolved");
}

