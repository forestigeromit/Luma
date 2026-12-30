/* Dependent real powers not resolved by a single rational chart.
   Split only at certified sign changes. The existing piece integrator
   then selects the relevant intervals, changes variables on each side
   and joins finite endpoints. */
#include "integrate.h"

extern E risch_signs66(E,E,bool);

/* Convert |u|^p on every sign cell. For an odd denominator, preserving
   u as the base keeps the signed and unsigned powers in one chart. */
static E unsigned_power(E v,E u,E p) {
    tick();
    if(op(v)==PIECE) {
        E b=right(v);
        return piece(left(v),unsigned_power(left(b),u,p),unsigned_power(right(b),u,p));
    }
    if(den(p)%2 && v==neg(u)) return neg(power(u,p));
    return power(v,p);
}

static E nested(E f,E x) {
    CasView view_f=cas_view(f);
    int k=view_f.kind;
    E a=view_f.x,b=view_f.y;
    E p=k==ABS?integer(1):k==SQRT?rat(1,2):b;
    if(op(a)==ABS) {
        E u=left(a),v=risch_signs66(a,x,false);
        if(v) return den(p)%2 && num(p)%2==0?power(u,p):unsigned_power(v,u,p);
    }
    if(op(a)!=POW || op(right(a))!=NUM) return 0;
    E u=left(a),r=right(a);
    /* u^(m/n) has its signed real value for odd n. An even numerator
       erases the sign of u; an outer principal root cannot recover it.
       Do not erase an inner even denominator's domain restriction. */
    if(den(r)%2==0) return 0;
    p=mul(p,r);
    if(op(p)!=NUM || !num(p)) return 0;
    bool positive=k==ABS || num(r)%2==0;
    if(!positive || (den(p)%2 && num(p)%2==0)) return power(u,p);
    E v=risch_signs66(node(ABS,u,0),x,false);
    return v?unsigned_power(v,u,p):0;
}

static E reduce(E f,E x,E *target) {
    int k=op(f);
    if(k<ADD || k>ABS) return 0;
    tick();
    E a=left(f),b=right(f);
    if((k==ABS || k==SQRT || (k==POW && cas_exact_den(b)>1)) && depends(a,x)) {
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        E v=nested(f,x);
        if(!v && (k==SQRT || (k==POW && den(b)==2))) {
            /* sqrt(H^2 D) = |H| sqrt(D), also for nonsquare D.
               Only extract a nonconstant H, so this step cannot loop. */
            v=risch_signs66(f,x,true);
        }
        scratch_release(mem);
        if(v && v!=f && !contains_kind(v,REAL)) {
            *target=f;
            return retain_expr(saved,v);
        }
        rewind_pool(saved);
    }
    E v=reduce(a,x,target);
    return !v && b?reduce(b,x,target):v;
}

E risch_dep66(E f,E x) {
    E target=0,v=reduce(f,x,&target);
    return v?cas_guarded_subst(f,target,v):0;
}
