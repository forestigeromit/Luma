#include "integrate.h"
#include "guard62.h"
#ifdef CAS_GIII
/* A closed form may cease to hold after specializing a parameter.
   The right side of PAIR(result,recipe) is private to this file. Store
   only the lost bounds or assumptions. For elimination the original
   rows are required, since specializing can change the rank. The pool
   interns these handles and collects them along with the result. */
enum { VALUE=128, SUM_RANGE, PRODUCT_RANGE, PERIOD, CSOLVE, SOLVE, REF, RREF,
       INVERSE, DETERMINANT, DIAGONAL, JORDAN, BASIS, SPECTRUM, VALUES, VECTORS, TAIL_PRODUCT,
       FOURIER_INTEGRAL, LAPLACE_INTEGRAL, REAL_BOUNDS, DEFER, WEIGHT_DOMAIN, WAVE_BOUNDS, TAIL_SUM };
static const char *const matrix_names[]={"ref","rref","inv","det","diag","jordan","jordan","eigen","eigvals","eigvecs"};

static bool parameter(E f,E labels) {
    tick();
    while(op(f)==LIST) {
        if(parameter(left(f),labels)) return true;
        f=right(f);
    }
    if(op(f)==VAR) return !labels || !depends(labels,f);
    return op(f)>=ADD && (parameter(left(f),labels) || parameter(right(f),labels));
}

extern bool cas_cut_guard724(E,E);
extern bool cas_arc_guard725(E,E,E,E);
extern bool cas_ray_guard726(E,E,E,E);
static E range(int k,E value,E lo,E hi) {
    if(!parameter(lo,0) && !parameter(hi,0)) return value;
    return node(PAIR,value,node(k,value,node(PAIR,lo,hi)));
}

static E elimination(int k,E value,E f,E labels) {
    if(op(f)!=PAIR && !parameter(f,labels)) return value;
    return node(PAIR,value,node(k,f,labels));
}

/* A triangular reduction can lose a Jordan block when two
   diagonal entries merge. Keep its source when the displayed answer
   has no explicit collision branches. */
static bool triangular(E rows) {
    bool upper=true,lower=true;
    int i=0;
    for(;rows;rows=right(rows),i++) {
        int j=0;
        for(E r=left(rows);r;r=right(r),j++) if(j!=i && !isint(left(r),0)) {
            if(j<i) upper=false; else lower=false;
            if(!lower && !upper) return false;
        }
    }
    return true;
}

/* A factor with its own parameter can have a cancelling pole.
   Descend only past terms known independent of all parameters. */
static E binomial_guard(E y,E x,int depth) {
    int k=op(y);
    if(k==ROOTSUM) {
        extern E cas_binomial_zero620(E);
        return cas_binomial_zero620(y);
    }
    if(!depth || (k!=ADD && k!=SUB && k!=MUL && k!=DIV && k!=NEG)) return y;
    E a=left(y),b=right(y);
    if(!parameter(b,x)) a=binomial_guard(a,x,depth-1);
    else if(!parameter(a,x) && k!=DIV) b=binomial_guard(b,x,depth-1);
    return a==left(y) && b==right(y)?y:node(k,a,b);
}

E cas_guard_call(const char *name,E source,E *a,int n,E value) {
    if((n==2 || n==3) && (!strcmp(name,"int") || !strcmp(name,"risch")) &&
       (contains_kind(value,ROOTSUM) ||
        /* Long repeated-pole sums already have a compact product
           representation. Expanding those would obscure the result. */
        (op(a[0])==DIV && op(right(a[0]))==POW &&
         cas_exact_den(right(right(a[0])))==1 && num(right(right(a[0])))<=6 &&
         contains_kind(value,POLE_TRACE)))) {
        extern E cas_short_primitive621(E,E,E);
        value=cas_short_primitive621(a[0],a[1],value);
        extern E cas_degree_primitive624(E,E);
        value=cas_degree_primitive624(value,a[1]);
        value=binomial_guard(value,a[1],20);
    }
    if(n==3 && (!strcmp(name,"ft") || !strcmp(name,"laplace"))) {
        int kind=*name=='f'?FOURIER_INTEGRAL:LAPLACE_INTEGRAL;
        /* The kernel and replay() always compute the unscaled angular
           transform. Its spectral variable is fresh in the input.
           Store the actual frequency argument with the recipe, so that
           later parameter substitutions do not consult current units. */
        int mode=kind==FOURIER_INTEGRAL?cas_fourier_mode():FT_UNSCALED;
        E target=a[2],d=mode?mul(integer(2),cas_pi()):0;
        if(mode==FT_CYCLES) {
            target=mul(d,target);
            value=subst(value,a[2],target);
        }
        if(parameter(a[0],a[1]))
            value=node(PAIR,value,node(kind,a[0],node(PAIR,a[1],target)));
        if(mode==FT_SYMMETRIC || mode==FT_FORWARD) {
            if(mode==FT_SYMMETRIC) d=unary(SQRT,d);
            return cas_guard_op(DIV,value,d,divide(cas_plain(value),d));
        }
        return value;
    }
    if((n==2 || n==3) && (!strcmp(name,"int") || !strcmp(name,"risch")) &&
       op(a[1])==VAR && contains_kind(a[0],POW) && parameter(a[0],a[1])) {
        extern E cas_weight_guard67(E,E,E);
        int saved=mark();
        E domain=cas_weight_guard67(a[0],a[1],n==3?a[2]:0);
        if(domain) return node(PAIR,value,node(WEIGHT_DOMAIN,value,domain));
        rewind_pool(saved);
    }
    if(n==4 && !strcmp(name,"int") && op(a[1])==VAR && parameter(value,0) &&
       ((contains_kind(a[0],ABS) && !contains_kind(a[0],IMAG) &&
         !contains_kind(a[2],INF) && !contains_kind(a[3],INF) &&
         (contains_kind(a[0],LOG) || contains_kind(a[0],SIN) ||
          contains_kind(a[0],COS) || contains_kind(a[0],EXP) ||
          (contains_kind(a[0],POW) || contains_kind(a[0],SQRT))) &&
         cas_cut_guard724(a[0],a[1])) ||
        cas_arc_guard725(a[0],a[1],a[2],a[3]) ||
        cas_ray_guard726(a[0],a[1],a[2],a[3]) ||
        contains_kind(value,FRESNEL_S) || contains_kind(value,FRESNEL_C) ||
        (contains_kind(value,GAMMA_FN) && (contains_kind(a[0],SIN) || contains_kind(a[0],COS)))))
        return node(PAIR,value,node(WAVE_BOUNDS,value,
            node(PAIR,node(PAIR,a[0],a[1]),node(PAIR,a[2],a[3]))));
    if((n==2 || n==4) && !strcmp(name,"int") && op(a[1])==VAR &&
       (contains_kind(a[0],SQRT) || contains_kind(value,NO_REAL) ||
        (n==4 && (contains_kind(value,DIVERGES) ||
            (contains_kind(value,PIECE) && contains_kind(a[0],EXP)))) ||
        (n==4 && (parameter(a[2],0) || parameter(a[3],0)) &&
         (contains_kind(a[0],SIN) || contains_kind(a[0],COS))) ||
        (contains_kind(value,PIECE) && (contains_kind(a[0],SIN) || contains_kind(a[0],COS)) &&
         (contains_kind(value,SQRT) || contains_kind(value,DIVERGES)))) &&
       (n==4 || contains_kind(value,PIECE)) && parameter(value,a[1]) &&
       !contains_kind(a[0],IMAG))
        return node(PAIR,value,node(REAL_BOUNDS,value,0));
    if(n==4 || (n==3 && !strcmp(name,"ifourier"))) {
        if(!strcmp(name,"int") && op(a[1])==VAR &&
           (op(a[3])==INF || (op(a[2])==NEG && op(left(a[2]))==INF) ||
            (isint(a[2],0) && isint(a[3],1))) &&
           contains_kind(value,PIECE) && !contains_kind(a[0],IMAG) &&
           (contains_kind(a[0],EXP) || contains_kind(a[0],POW)))
            return node(PAIR,value,node(REAL_BOUNDS,value,0));
        if(!strcmp(name,"prod") && op(a[3])==INF && parameter(a[0],a[1]))
            return node(PAIR,value,node(TAIL_PRODUCT,a[0],node(PAIR,a[1],a[2])));
        /* Substituting a shift can merge poles or leave a zero on
           the original lattice. Keep both bounds in the replay. */
        if(!strcmp(name,"sum") && contains_kind(value,PSI720) &&
           !contains_kind(a[0],PSI720) && op(a[1])==VAR &&
           (parameter(a[0],a[1]) || parameter(a[3],0)))
            return node(PAIR,value,node(TAIL_SUM,value,
                node(PAIR,a[0],node(PAIR,a[1],node(PAIR,a[2],a[3])))));
        /* The alternating p-series has a removable singularity at
           p=1. Preserve the input for near-resonant specializations. */
        extern bool cas_replay_series76(E,E,E);
        if(!strcmp(name,"sum") && op(a[3])==INF && cas_exact_den(a[2])==1 &&
           cas_replay_series76(a[0],a[1],value) && parameter(a[0],a[1]))
            return node(PAIR,value,node(TAIL_SUM,value,
                node(PAIR,a[0],node(PAIR,a[1],a[2]))));
        if(!strcmp(name,"sum") || !strcmp(name,"prod"))
            return range(*name=='s'?SUM_RANGE:PRODUCT_RANGE,value,a[2],a[3]);
        if(!strcmp(name,"fourier") || !strcmp(name,"ifourier")) {
            E source_value=value;
            if(contains_kind(value,DIVERGES) && !contains_kind(a[0],IMAG))
                source_value=node(PAIR,value,node(REAL_BOUNDS,value,0));
            /* The PERIOD record accepts either the original scalar
               half-width or a pair (half-width, unresolved count).
               Both use the existing saved-register representation. */
            E domain=n==4 && op(a[3])!=NUM?node(PAIR,a[2],a[3]):a[2];
            if(domain!=a[2] || parameter(a[2],0))
                return node(PAIR,value,node(PERIOD,source_value,node(PAIR,a[1],domain)));
            return source_value;
        }
    }
    if(!strcmp(name,"csolve"))
        return elimination(CSOLVE,value,source,n==2?a[1]:var('x'));
    if(!strcmp(name,"solve"))
        return elimination(SOLVE,value,source,n==2?a[1]:var('x'));
    for(int k=SPECTRUM;k<=VECTORS;k++)
        if(!strcmp(name,matrix_names[k-REF]) &&
           (op(source)==PAIR || parameter(source,0) || (k==VECTORS && parameter(a[1],0))))
            return node(PAIR,value,node(k,source,k==VECTORS?a[1]:0));
    if(n==1 || n==2) for(int k=REF;k<=JORDAN;k++)
        if(!strcmp(name,matrix_names[k-REF])) {
            if(k>=DIAGONAL && op(source)!=PAIR &&
               (contains_kind(value,PIECE) || !triangular(source))) return value;
            return elimination(k==JORDAN && n==2?BASIS:k,value,source,0);
        }
    return value;
}

/* Reuse an operand's recipe instead of retaining every intermediate
   answer. Ordinary subexpressions cost at most one leaf handle. */
static E recipe(E a) {
    if(op(a)==PAIR) return right(a);
    return op(a)<ADD?a:node(VALUE,a,0);
}

E cas_guard_op(int k,E a,E b,E value) {
    if(op(a)!=PAIR && op(b)!=PAIR) {
        /* Real identities are useful for display, but a later complex
           substitution must re-evaluate the principal branch. */
        if(b || !(((k==LOG || k==ABS) && op(a)==EXP) ||
                   (k==SQRT && op(a)==POW && isint(right(a),2))) ||
           !contains_kind(a,VAR) || contains_kind(a,IMAG)) return value;
    }
    return node(PAIR,value,node(k,recipe(a),recipe(b)));
}

E cas_guard_list(E *items,int n) {
    int i=0;
    while(i<n && op(items[i])!=PAIR) i++;
    if(i==n) return list(items,n);
    E source=list(items,n);
    for(;i<n;i++) items[i]=cas_plain(items[i]);
    return node(PAIR,list(items,n),source);
}

E cas_guard_pick(E a,E i,bool guarded) {
    /* A literal list stores the original guarded elements in parallel.
       Keep only the selected recipe. A symbolic inverse or elimination
       has to be recomputed before selecting the same element again. */
    if(op(a)==PAIR && op(right(a))==LIST && cas_exact_den(i)==1 && num(i)>0) {
        E entry=nth(right(a),num(i)-1);
        if(entry) return entry;
    }
    E y=cas_pick(cas_plain(a),cas_plain(i),guarded);
    return cas_guard_op(SUBSCRIPT,a,i,y);
}

E cas_guard_piece(E c,E a,E b) {
    if(op(c)!=PAIR && op(a)!=PAIR && op(b)!=PAIR) return piece(c,a,b);
    double test=cas_condition_value(cas_plain(c));
    if(op(c)!=PAIR && isfinite(test)) return test?a:b;
    E value=piece(cas_plain(c),cas_plain(a),cas_plain(b));
    return node(PAIR,value,node(PIECE,c,node(PAIR,a,b)));
}

/* A replacement such as at(solve(a*x=1,x),a,x) introduces a free
   x. Rename the original unknown first, including in systems. */
static void avoid_capture(E *f,E *labels,E v) {
    for(E p=*labels;p;p=right(p)) {
        E label=op(p)==LIST?left(p):p;
        if(!depends(v,label)) continue;
        E fresh=0;
        for(char c='a';c<='z';c++) if(c!='i' && c!='e') {
            E t=var(c);
            if(!depends(*f,t) && !depends(v,t) && !depends(*labels,t)) {
                fresh=t; break;
            }
        }
        if(!fresh) fail("No free variable");
        *f=cas_guard_at(*f,label,fresh);
        *labels=subst(*labels,label,fresh);
    }
}

/* Preserve the original csolve divisors during parameter substitution.
   For example x-a may become equal to a factor of the numerator. */
static E specialize_equation(E f,E x,E v) {
    if(!f || !depends(f,x)) return f;
    int k=op(f);
    if(k==LIST || k==EQ || ((k>=ADD && k<=NEG) &&
       (contains_kind(f,DIV) || contains_kind(f,POW)))) {
        tick();
        return node(k,specialize_equation(left(f),x,v),specialize_equation(right(f),x,v));
    }
    return subst(f,x,v);
}
static E replay(E r,E x,E v,bool guarded);
static E specialize(E a,E x,E v,bool guarded) {
    if(op(a)==PAIR) {
        /* A condition that is still unknown can exclude a singular
           matrix, pole or divergent integral. Do not execute it early. */
        if(guarded) return node(PAIR,cas_guarded_subst(left(a),x,v),
                                node(DEFER,a,node(PAIR,x,v)));
        return replay(right(a),x,v,false);
    }
    return guarded?cas_guarded_subst(a,x,v):subst(a,x,v);
}

static E replay(E r,E x,E v,bool guarded) {
    tick();
    CasView view_r=cas_view(r);
    int k=view_r.kind;
    E a=view_r.x,b=view_r.y;
    if(k<ADD) return r==x?v:r;
    if(k==VALUE) return specialize(a,x,v,guarded);
    if(k==DEFER) return specialize(specialize(a,left(b),right(b),false),x,v,guarded);
    if(k==WEIGHT_DOMAIN) {
        if((depends(a,x) || depends(b,x)) && (!cas_scalar_input(v) ||
           contains_kind(v,INF) || contains_kind(v,IMAG))) return fail("Need real parameter");
        E p=subst(left(b),x,v),ok=right(b);
        if((op(p)==NUM && !(den(p)%2)) ||
           (op(p)==REAL && floor(scalar(p))!=scalar(p))) {
            E one=integer(1),bad=node(NO_REAL,0,0);
            /* Discard an inadmissible constant arm before a square
               root of a negative number can appear in the answer. */
            if(op(a)==PIECE && op(ok)==PIECE && left(a)==left(ok)) {
                E t=right(a),q=right(ok);
                a=piece(left(a),piece(node(EQ,left(q),one),left(t),bad),
                        piece(node(EQ,right(q),one),right(t),bad));
            } else a=piece(node(EQ,ok,one),a,bad);
            E y=specialize(a,x,v,guarded);
            return node(PAIR,y,node(REAL_BOUNDS,y,0));
        }
        ok=subst(ok,x,v);
        E y=specialize(a,x,v,guarded);
        if(isint(ok,1) || !parameter(p,0)) return y;
        return node(PAIR,y,node(k,y,node(PAIR,p,ok)));
    }
    if(k==WAVE_BOUNDS) {
        if(!depends(a,x)) return node(PAIR,a,r);
        if(!cas_scalar_input(v) || contains_kind(v,INF) || contains_kind(v,IMAG) ||
           (!parameter(v,0) && !isfinite(numeric(v,0,0))))
            return fail("Need real parameter");
        E f=left(left(b)),j=right(left(b));
        E lo=subst(left(right(b)),x,v),hi=subst(right(right(b)),x,v);
        if(j!=x && depends(f,x)) {
            avoid_capture(&f,&j,v);
            f=subst(f,x,v);
        }
        if(!parameter(f,j) && !parameter(lo,0) && !parameter(hi,0)) {
            /* Specializing a remote vertex, high polynomial moment
               or large beta ratio can lose the entire answer in a
               difference of large terms. Revisit the original data. */
            extern E cas_cut_numeric724(E,E,E,E);
            E y=cas_cut_numeric724(f,j,lo,hi);
            extern E cas_arc_numeric725(E,E,E,E);
            if(!y) y=cas_arc_numeric725(f,j,lo,hi);
            extern E cas_ray726(E,E,E,E,bool);
            if(!y && cas_ray_guard726(f,j,lo,hi)) y=cas_ray726(f,j,lo,hi,true);
            if(!y) y=cas_wave_numeric620(f,j,lo,hi);
            if(y) return y;
            return specialize(a,x,v,guarded);
        }
        E y=specialize(a,x,v,guarded);
        return node(PAIR,y,node(k,y,node(PAIR,node(PAIR,f,j),node(PAIR,lo,hi))));
    }
    if(k==REAL_BOUNDS) {
        if(depends(a,x) && (!cas_scalar_input(v) || contains_kind(v,INF) ||
           contains_kind(v,IMAG) || (!parameter(v,0) && !isfinite(numeric(v,0,0)))))
            return fail("Need real parameter");
        E y=specialize(a,x,v,guarded);
        return parameter(y,0)?node(PAIR,y,node(k,y,0)):y;
    }
    if(k==TAIL_SUM) {
        E f=left(b),j=left(right(b)),lo=right(right(b));
        if(op(lo)==PAIR) {
            if(guarded) return specialize(a,x,v,true);
            E hi=subst(right(lo),x,v);
            if(op(right(lo))!=INF && !cas_index_bound(hi)) return fail("Need integer bounds");
            if(cas_exact_den(hi)==1 && cas_exact_den(left(lo))==1) {
                int64_t length=(int64_t)num(hi)-num(left(lo))+1;
                if(length<=0) return integer(0);
                /* Large exact differences should stay compact. */
                if(length>32 && !parameter(f,j) && op(a)!=FINITE_SUM)
                    return specialize(a,x,v,false);
            }
            lo=subst(left(lo),x,v);
            if(x!=j && depends(f,x)) {
                avoid_capture(&f,&j,v);
                f=cas_sum_replace(f,x,v,false);
            }
            E args[]={f,j,lo,hi};
            E y=analysis("sum",args,4);
            return cas_guard_call("sum",f,args,4,y);
        }
        if(x==j || !depends(f,x)) return node(PAIR,a,r);
        E y=specialize(a,x,v,guarded);
        if(guarded) return y;
        avoid_capture(&f,&j,v);
        f=cas_sum_replace(f,x,v,false);
        E args[]={f,j,lo,node(INF,0,0)};
        if(parameter(f,j) && parameter(y,0))
            return node(PAIR,y,node(TAIL_SUM,y,node(PAIR,f,node(PAIR,j,lo))));
        /* A large exact coefficient can leave a partly evaluated decimal
           polynomial. Numeric substitution must still replay the tail. */
        if((op(y)==REAL || (op(v)==REAL && contains_kind(y,REAL)) ||
            (op(v)==NUM && scalar(v)<=-.99 && scalar(v)>-1)) &&
           !parameter(f,j)) return analysis("sum",args,4);
        return y;
    }
    if(k==TAIL_PRODUCT) {
        E j=left(b),lo=right(b);
        if(x!=j && depends(a,x)) {
            avoid_capture(&a,&j,v);
            a=cas_sum_replace(a,x,v,false);
        }
        E args[]={a,j,lo,node(INF,0,0)};
        E y=cas_product(a,j,lo,args[3]);
        return cas_guard_call("prod",a,args,4,y);
    }
    if(k==FOURIER_INTEGRAL || k==LAPLACE_INTEGRAL) {
        E j=left(b),target=subst(right(b),x,v);
        if(j!=x && depends(a,x)) {
            avoid_capture(&a,&j,v);
            a=subst(a,x,v);
        }
        /* target may already be a number or a compound expression.
           Choose a temporary spectral variable free of the input. */
        E freq=op(target)==VAR && j!=target && !depends(a,target)?target:0;
        for(char c='w';!freq && c>='a';c--) if(c!='i' && c!='e') {
            E t=var(c);
            if(j!=t && !depends(a,t)) freq=t;
        }
        if(!freq) return fail("No free variable");
        E args[]={a,j,freq};
        E y=transforms(k==FOURIER_INTEGRAL?"ft":"laplace",args,3);
        if(freq!=target) y=subst(y,freq,target);
        return parameter(a,j)?node(PAIR,y,node(k,a,node(PAIR,j,target))):y;
    }
    if(k==SUM_RANGE || k==PRODUCT_RANGE) {
        E lo=subst(left(b),x,v),hi=subst(right(b),x,v);
        if(!cas_index_bound(lo) || (op(right(b))!=INF && !cas_index_bound(hi)))
            return fail("Need integer bounds");
        /* The empty fold has no summands or factors. Do not evaluate a
           factorial or denominator in its generic closed form first. */
        if((op(lo)==NUM || op(lo)==WIDE) && (op(hi)==NUM || op(hi)==WIDE)
           && num64(hi)<num64(lo)) return integer(k==PRODUCT_RANGE);
        return range(k,specialize(a,x,v,guarded),lo,hi);
    }
    if(k==PERIOD) {
        E width=right(b),count=0;
        if(op(width)==PAIR) {
            count=right(width);
            width=left(width);
            /* Ordinary sums can have reversed or infinite bounds;
               projections require a nonnegative integer even when
               all non-DC coefficients vanish. */
            if(depends(count,x)) {
                extern bool cas_harmonic_count737(E,E);
                count=subst(count,x,v);
                if(!cas_harmonic_count737(count,left(b))) return fail("Need harmonic count");
                if(op(count)==NUM) count=0;
            }
        }
        if(depends(width,x)) {
            width=subst(width,x,v);
            if(!cas_scalar_input(width)) return fail("Need variable,L>0");
            /* Projecting zero with no harmonics shares all period checks
               with direct input without recomputing the expansion. */
            E zero=integer(0),args[]={zero,left(b),width,zero};
            transforms("fourier",args,4);
        }
        E value=specialize(a,x,v,guarded);
        if(count) width=node(PAIR,width,count);
        else if(!parameter(width,0)) return value;
        return node(PAIR,cas_plain(value),node(k,value,node(PAIR,left(b),width)));
    }
    if(k>=SPECTRUM && k<=VECTORS) {
        E source=cas_guard_at(a,x,v);
        E args[]={cas_plain(source),b?subst(b,x,v):0};
        int n=b?2:1;
        const char *name=matrix_names[k-REF];
        E result=matrix(name,args,n);
        return cas_guard_call(name,source,args,n,result);
    }
    if(k>=CSOLVE && k<=BASIS) {
        /* An underdetermined system can return its own free labels.
           Parameter changes must still recompute rank. Store the images
           of free coordinates separately and apply them simultaneously
           after solving the original equations again. */
        E images=0;
        if(k<=SOLVE && op(b)==PAIR) { images=right(b); b=left(b); }
        bool bound=depends(b,x);
        if(images) images=subst(images,x,v);
        if(!bound && depends(a,x)) {
            E old=b;
            if(b) avoid_capture(&a,&b,v);
            if(images && old!=b) {
                /* An untouched free coordinate follows a renamed binder.
                   An actual substitution is already in the outer scope. */
                E names=op(b)==LIST?b:cons(b,0);
                E prev=op(old)==LIST?old:cons(old,0);
                int mem=scratch_mark(),n=length(images);
                E *next=scratch(n*sizeof(E)),q=images;
                for(int i=0;i<n;i++) {
                    next[i]=left(q)==left(prev)?left(names):left(q);
                    q=right(q); prev=right(prev); names=right(names);
                }
                images=list(next,n);
                scratch_release(mem);
            }
            a=k==CSOLVE && op(a)!=PAIR?specialize_equation(a,x,v):cas_guard_at(a,x,v);
        }
        E args[]={cas_plain(a),k==BASIS?integer(1):b};
        E value=k==CSOLVE?cas_csolve79(args[0],b):k==SOLVE?algebra("solve",args,2):
            matrix(matrix_names[k-REF],args,k==BASIS?2:1);
        if(k<=SOLVE && (bound || images)) {
            E names=op(b)==LIST?b:cons(b,0);
            if(!images && bound && depends(value,x)) images=subst(names,x,v);
            if(images) {
                E labels=0,targets=0;
                for(E p=names,q=images;p;p=right(p),q=right(q))
                    if(left(p)!=left(q) && depends(value,left(p))) {
                        labels=cons(left(p),labels);
                        targets=cons(left(q),targets);
                    }
                avoid_capture(&value,&labels,targets);
                for(E p=labels,q=targets;p;p=right(p),q=right(q))
                    value=subst(value,left(p),left(q));
                if(op(a)==PAIR || parameter(a,b))
                    return node(PAIR,value,node(k,a,node(PAIR,b,images)));
                return value;
            }
        }
        return elimination(k,value,a,b);
    }
    if(k==LIST) {
        int n=length(r),mem=scratch_mark();
        E *items=scratch(n*sizeof *items);
        for(int i=0;i<n;i++,r=right(r)) items[i]=specialize(left(r),x,v,guarded);
        E value=cas_guard_list(items,n);
        scratch_release(mem);
        return value;
    }
    if(k==PIECE) {
        E c=specialize(a,x,v,guarded);
        double d=cas_condition_value(cas_plain(c));
        if(isfinite(d)) return specialize(d?left(b):right(b),x,v,guarded);
        E yes=specialize(left(b),x,v,true),no=specialize(right(b),x,v,true);
        return cas_guard_piece(c,yes,no);
    }
    E u=replay(a,x,v,guarded),w=b==a?u:b?replay(b,x,v,guarded):0;
    if(k==SUBSCRIPT) return cas_guard_pick(u,w,guarded);
    E left_value=cas_plain(u),right_value=cas_plain(w),value;
    if(guarded && (cas_hold_op(k,left_value,right_value) ||
       (k==DIV && isint(right_value,0)) ||
       (k==POW && isint(left_value,0) && cas_exact_num(right_value)<0)))
        value=node(k,left_value,right_value);
    else value=b?binary(k,left_value,right_value):unary(k,left_value);
    return cas_guard_op(k,u,w,value);
}

bool cas_guard_product721(E f) {
    return op(f)==PAIR && op(right(f))==TAIL_PRODUCT;
}
E cas_guard_at(E source,E x,E v) {
    /* A factored quotient can display the same term above and below
       the bar. Keep the divisor until its last parameter is known.
       Otherwise a partial substitution cancels an excluded point. */
    if(op(source)==DIV && op(v)!=LIST) {
        E top=left(source),d=right(source);
        if(((op(top)==MUL && (left(top)==d || right(top)==d)) ||
            (op(top)==POW && left(top)==d)) && contains_kind(d,VAR)) {
            E den=subst(d,x,v);
            if(contains_kind(den,VAR)) return node(DIV,subst(top,x,v),den);
        }
    }
    return specialize(source,x,v,false);
}
#endif
