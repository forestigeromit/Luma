/* Residues at normal divisors over exponential and logarithmic towers.
   Return a negative decision only when the residue is provably nonconstant. */
#include "qfield.h"
#define Z integer(0)
#define O integer(1)
static bool nz(E f) {return cas_exact_num(f)!=0;}
static E sq(E f) {return cas_pow_int(f,2);}
static E split(E *f) {
    E a=left(*f),b=right(*f);
    if(op(*f)==NEG) { *f=a; return integer(-1); }
    if(op(*f)==MUL && nz(a)) { *f=b;return a; }
    if(op(*f)==MUL && nz(b)) { *f=a;return b; }
    if(op(*f)==DIV && nz(b)) { *f=a;return divide(O,b); }
    return O;
}
static E rate(E f,E x) {
    E r=split(&f);
    return f==x && nz(r)?r:0;
}
static int terms(E q,E *a,int n) {
    if(!n) return 0;
    if(op(q)!=ADD) {a[0]=q;return 1;}
    int i=terms(left(q),a,n);
    if(!i) return 0;
    int j=terms(right(q),a+i,n-i);
    return j?i+j:0;
}
/* Q=ax+R(t), t=exp(x/N). At Q=0, DQ=a+DR is in C(t).
   For P/Q^m the Hermite step replaces P by D(P/DQ)/(m-1).
   A rational derivative in t cannot equal c DQ with c!=0
   (constant Laurent coefficient at zero). Thus for any m>=1
   the residue is nonconstant unless P/DQ is constant. For
   constant P, either nonzero derivative of R at zero suffices.
   The same argument works with t=exp(i*x/N). */
typedef struct {E slope,first,second; int mode;} Moments;
static bool collect(E f,E x,E c,Moments *m) {
    int k=op(f);
    if(!nz(c)) return false;
    if(k==ADD || k==SUB)
        return collect(left(f),x,c,m) && collect(right(f),x,k==ADD?c:neg(c),m);
    if(k==NUM || k==PI || k==EULER) return true;
    E a=split(&f);
    if(!isint(a,1)) return collect(f,x,mul(a,c),m);
    if(f==x) {m->slope=add(m->slope,c);return op(m->slope)==NUM;}
    int mode=(k>=SINH && k<=EXP)?1:(k>=SIN && k<=TAN)?-1:0;
    if(!mode || (m->mode && m->mode!=mode)) return false;
    E r=rate(left(f),x);
    if(!r) return false;
    m->mode=mode;
    if(k!=COSH && k!=COS) m->first=add(m->first,mul(c,r));
    if(k==COSH || k==EXP || k==COS)
        m->second=add(m->second,mul(k==COS?neg(c):c,sq(r)));
    return op(m->first)==NUM && op(m->second)==NUM;
}
static bool moving(E q,E x) {
    Moments m={Z,Z,Z,0};
    return collect(q,x,O,&m) && nz(m.slope) && (nz(m.first)||nz(m.second));
}
/* Rational polynomial with bounded expansion and positive degree.
   For a radicand require a real neighbourhood of x=0. */
static int polynomial(E f,E x,bool positive) {
    int d=polynomial_order(f,x);
    if(d<1 || d>12) return 0;
    int mem=scratch_mark();
    E *p=cas_dense_poly(f,x,&d);
    if(positive && cas_exact_num(p[0])<=0) d=0;
    for(int i=0;i<=d;i++) if(op(p[i])!=NUM) {d=0;break;}
    scratch_release(mem);
    return d;
}
static E root(E t) {
    if(op(t)==SQRT) return left(t);
    if(op(t)==POW && cas_exact_num(right(t))==1 && cas_exact_den(right(t))==2)
        return left(t);
    return 0;
}
/* Q=sqrt(P(x))+sum c_i exp(p_i(x)), c_i>0, P nonconstant,
   p_i rational polynomials. Let l=max deg p_i; the generators
   exp(x^j/N) are algebraically independent over algebraic functions
   by distinct polynomial exponential growth. Use T=exp(+/-x^l/N)
   so deg_T Q=m>0. At x=infinity with lower generators held as
   indeterminates, a branch Q=0 has T~C*x^(deg(P)/(2m)) from its
   two dominant terms. C is nonzero and simple since coefficients
   at the leading power do not cancel. On this branch D^k Q for
   k=1,2 has leading term -sqrt(P)(+/-m*l*x^(l-1)/N)^k.
   Hence the residues 1/DQ and -D^2 Q/(DQ)^3 are nonzero and
   vanish at infinity, excluding constants. */
static bool algebraic_sum(E q,E x) {
    E a[8];
    int n=terms(q,a,8);
    if(n<2) return false;
    bool radical=false,exponential=false;
    for(int i=0;i<n;i++) {
        E t=a[i];
        E c=split(&t);
        if(cas_exact_num(c)<=0) return false;
        E p=root(t);
        if(p) {
            if(radical || !polynomial(p,x,true)) return false;
            radical=true;
        } else if(op(t)==EXP && polynomial(left(t),x,false)) exponential=true;
        else if(op(t)!=NUM) return false;
    }
    return radical && exponential;
}
/* H=exp(a atan(kx)) exp(+/-ib log(cx)) and its partner have
   independent characters. A logarithmic derivative of an algebraic
   function has rational residues, whereas at x=0 and x=i/k the two
   rates force respectively the difference and sum of the exponents
   to vanish. Each Risch equation R'+(ak/(1+k^2*x^2)+/-ib/x)R=P
   needs a rational solution for the same real P. If P is bounded
   at infinity with only simple poles away from 0, R has no poles,
   vanishes at 0 and has degree at most one. Then R=d*x would give
   P=d*(1+/-ib+ak*x/(1+k^2*x^2)), impossible for nonzero real P. */
static bool mixed(E f,E x) {
    if(op(f)!=MUL || !contains_kind(f,ATAN) || !contains_kind(f,LOG)) return false;
    E a[5];
    int n=0;
    a[n++]=f;
    for(int i=0;i<n;i++) while(op(a[i])==MUL) {
        if(n>=5) return false;
        a[n++]=right(a[i]);
        a[i]=left(a[i]);
    }
    E p=0;
    bool wave=false,amp=false;
    for(int i=0;i<n;i++) {
        E t=a[i];
        if(nz(t)) continue;
        if(op(t)==EXP) {
            E u=left(t);
            if(amp || !nz(split(&u)) || op(u)!=ATAN || !rate(left(u),x)) return false;
            amp=true;
        } else if(op(t)==SIN || op(t)==COS) {
            E u=left(t);
            if(wave || !nz(split(&u)) || op(u)!=LOG || cas_exact_num(rate(left(u),x))<=0)
                return false;
            wave=true;
        } else {
            if(p) return false;
            p=t;
        }
    }
    if(!wave || !amp) return false;
    if(!p) return true;
    QFrac *v=scratch_try(sizeof *v);
    QPoly *dp=scratch_try(sizeof *dp),*g=scratch_try(sizeof *g);
    return v && dp && g && qf_read(p,x,v) && !qp_zero(&v->p)
        && v->p.d<=v->q.d && nz(v->q.c[0]) && qp_deriv(dp,&v->q)
        && qp_gcd(g,&v->q,dp) && g->d==0;
}
/* A logarithm with an uncancelled zero at x=0 translates around 0,
   while the other terms are regular and unchanged. It is primitive
   over their field, DQ is independent of it, and DQ has a pole. */
static bool at_zero(E q,E x) {
    if(!contains_kind(q,LOG)) return false;
    E a[8];
    int n=terms(q,a,8),mode=0;
    bool logged=false;
    for(int i=0;i<n;i++) {
        E u=a[i],c=split(&u);
        if(cas_exact_num(c)<=0) return false;
        if(op(u)==LOG) {
            E t=left(u);
            bool abs=op(t)==ABS;
            E r=rate(abs?left(t):t,x);
            if(!r) return false;
            if(!abs) {
                int s=num(r)>0?1:-1;
                if(mode && mode!=s) return false;
                mode=s;
            }
            logged=true;
        } else if(root(u)) {
            if(!polynomial(root(u),x,true)) return false;
        } else if(op(u)==ASIN || op(u)==ATAN || op(u)==SIN || op(u)==EXP) {
            if(!rate(left(u),x)) return false;
        } else if(u!=x && op(u)!=NUM) return false;
    }
    return logged;
}
static bool real_root(E t,E x) {
    return root(t) && polynomial(root(t),x,true);
}
static bool sum_pair(E f,E *a,E *b) {
    if(op(f)!=ADD) return false;
    *a=left(f);*b=right(f);
    if(!root(*a)) { E w=*a;*a=*b;*b=w; }
    return root(*a)!=0;
}
static bool atan_rate(E g,E t) {
    return nz(split(&g)) && op(g)==ATAN && left(g)==t;
}
/* Q=A+C exp(g). With g rational in L=ln(x), a pole of g on
   L+sqrt(P)=0 gives Dg a double pole, impossible for a logarithmic
   derivative. With g=exp(kx)+sqrt(P), Dg has positive exponential
   degree. In each case A'-A g' is nonconstant at the same place.
   For exp(k atan(L)), a loop about L=i sends atan(L) to atan(L)+pi
   but multiplies its exponential by exp(k pi). The other terms
   return after finitely many loops, so this exponential cannot be
   algebraic even after adjoining atan(L). For A=exp(b atan(x)),
   A'-A g' is unbounded at 0. */
static bool tower_pair(E t,E a,E x) {
    if(op(t)!=EXP) return false;
    E g=left(t),u,v;
    if(op(g)==DIV && nz(left(g)) && nz(a) && sum_pair(right(g),&u,&v))
        return op(v)==LOG && left(v)==x && real_root(u,x);
    if(sum_pair(g,&u,&v) && op(v)==EXP && (nz(a) || rate(a,x)))
        return rate(left(v),x) && real_root(u,x);
    return op(a)==EXP && atan_rate(g,unary(LOG,x)) && atan_rate(left(a),x);
}
/* For positive sums of shifted exp(h), h=exp(sqrt(P)), the top
   exponential is transcendental by positive degree in h. With
   A=sqrt(R), the residue denominator A'-A h' is nonconstant.
   If the top exponential is exp(k atan(L)), a term ln(L) in A
   guarantees a pole of A'-A g' at L=0. Require only radicands
   positive at x=1 for the latter real chart. */
static bool tower(E q,E x) {
    if(op(q)!=ADD || !contains_kind(q,EXP)) return false;
    E a[8],u=left(q),v=right(q);
    if(tower_pair(u,v,x) || tower_pair(v,u,x)) return true;
    int n=terms(q,a,8);
    E h=0,L=unary(LOG,x),r=0;
    bool arc=false,logged=false;
    for(int i=0;i<n;i++) {
        E t=a[i],c=split(&t);
        if(cas_exact_num(c)<=0) return false;
        if(root(t) && !r) {r=t;continue;}
        if(op(t)==LOG && left(t)==L) { logged=true;continue; }
        if(op(t)==ATAN && left(t)==L) { arc=true;continue; }
        if(op(t)!=EXP) return false;
        E g=left(t);
        if(op(g)==ADD && op(right(g))==NUM) g=left(g);
        if(h && h!=g) return false;
        h=g;
    }
    if(!h) return false;
    if(atan_rate(h,L) && logged) {
        if(!r) return true;
        return polynomial(root(r),x,true) && cas_exact_num(subst(root(r),x,O))>0;
    }
    return !arc && !logged && r && op(h)==EXP &&
           real_root(left(h),x) && real_root(r,x);
}
/* In Q=L+W/(a*x), L=log x, W=sin(kx)+cos(kx+h), the
   coefficient of t=exp(i*k*x) in W cannot vanish: a real algebraic
   h cannot equal pi/2 mod 2*pi. L is primitive by continuation
   around zero. For P=cos(kx)/(a*x)^m the leading coefficient of
   P/DQ at t=infinity is a nonzero multiple of x^(2-m)/(i*k*x-1).
   Hence the first Hermite step has degree zero and nonzero
   coefficient. Further steps each lower degree by one: no nonzero
   rational coefficient has logarithmic derivative n*i*k, n!=0.
   Thus for m>1 the final residue is nonzero of negative degree. */
static bool shifted_log(E p,E q,E x) {
    if(op(p)!=COS && op(p)!=SIN) return false;
    E r=rate(left(p),x);
    E a[3],u=0,v=0,w=0;
    if(!r || terms(q,a,3)!=3) return false;
    for(int i=0;i<3;i++) {
        if(op(a[i])==SIN) u=left(a[i]);
        else if(op(a[i])==COS) v=left(a[i]);
        else w=a[i];
    }
    if(!u || !v || !w || rate(u,x)!=r) return false;
    if(op(v)==ADD || op(v)==SUB) {
        E h=right(v);
        if(op(h)!=NUM && !(op(h)==SQRT && cas_exact_num(left(h))>0)) return false;
        v=left(v);
    }
    if(rate(v,x)!=r || !nz(split(&w)) || op(w)!=MUL) return false;
    E a1=left(w),b1=right(w);
    if(op(a1)==LOG) { E t=a1;a1=b1;b1=t; }
    return rate(a1,x) && op(b1)==LOG && left(b1)==x;
}
static bool real_number(E f) {
    if(op(f)==NEG) f=left(f);
    return nz(f) || f==cas_pi() || op(f)==EULER ||
           (op(f)==SQRT && cas_exact_num(left(f))>0);
}
static bool inverse_phase(E t,E x) {
    return op(t)==DIV && real_number(left(t)) && right(t)==x;
}
/* The characters exp((a+/-ib)/x), a and b nonzero real, are
   independent by their double logarithmic-derivative poles at zero.
   A rational solution R of R'-(a+/-ib)R/x^2=1 would have no finite
   poles, a double zero at 0 and degree 1 at infinity. */
static bool inverse_wave(E f,E x) {
    E u=left(f),v=right(f);
    if(op(u)!=EXP) { E t=u;u=v;v=t; }
    return op(u)==EXP && (op(v)==COS || op(v)==SIN) &&
           inverse_phase(left(u),x) && inverse_phase(left(v),x);
}
static bool safe(E f,int depth,int *budget) {
    if(!depth || --*budget<0) return false;
    int k=op(f);
    if(k==VAR || k==NUM || k==PI || k==EULER) return true;
    if(!(k>=ADD && k<=NEG) && !(k>=SIN && k<=ABS)) return false;
    return safe(left(f),depth-1,budget) && (!right(f) || safe(right(f),depth-1,budget));
}
E risch_exp623(E f,E x,bool *proved) {
    int budget=90;
    if((op(f)!=DIV && op(f)!=MUL && op(f)!=POW) || cas_degrees() ||
       scratch_available()<4100 || !safe(f,16,&budget) || cas_sum_parameters(f,x)) return 0;
    if(op(f)==MUL) {
        if(inverse_wave(f,x) || mixed(f,x)) *proved=true;
        return 0;
    }
    E q=f,p=O;
    if(op(q)==DIV) {
        p=left(q);
        if(!nz(p) && op(p)!=SIN && op(p)!=COS) return 0;
        q=right(q);
    }
    int m=1;
    if(op(q)==POW) {
        if(cas_exact_den(right(q))!=1) return 0;
        m=num(right(q));
        if(q==f) {
            if(m>=0 || m< -128) return 0;
            m=-m;
        }
        if(m<=0) return 0;
        q=left(q);
    }
    if(!nz(p)) {
        if(shifted_log(p,q,x)) *proved=true;
        return 0;
    }
    if((op(q)==ADD || op(q)==SUB) && (moving(q,x) ||
       (m<=2 && (at_zero(q,x) || algebraic_sum(q,x))) || (m==1 && tower(q,x)))) *proved=true;
    return 0;
}

