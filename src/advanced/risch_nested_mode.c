/* Risch coefficient equations on a tower of nested radicals.
   If U,V are algebraic, exp(U+i V) and its conjugate are different
   Laurent characters when V is nonconstant. The coefficient of each
   character in Liouville's equation must satisfy
        dY + Y d(U+i V) = (P+i Q) dx.
   The real primitive sought is Im(Y exp(U+i V)); V absent means one
   real equation. The affine arithmetic is shared with radical integration. */
#include "radfield.h"
#include "expcurve.h"
#include "wave.h"
#include "phase_bound.h"

typedef struct {
    const Tower *c;
    int parts,limit;
    E real_rate;
    const QPoly *gauge;
    int slack;
    bool complete;
    int count;
    PhaseShift *shift;
    QPoly *rate,*rhs,M,D;
} Equation;

static E z(void) { return integer(0); }
static E one(void) { return integer(1); }
static int high(int a,int b) { return a>b?a:b; }

static bool merge(QPoly *a,const QPoly *b) {
    if(!b->d) return true;
    QPoly g,q;
    return qp_gcd(&g,a,b) && qp_div(&q,b,&g) && qp_mul(a,a,&q);
}
static bool multiply(QPoly *a,int n,const QPoly *p) {
    for(int i=0;i<n;i++) if(!qp_zero(a+i) && !qp_mul(a+i,a+i,p)) return false;
    return true;
}
static bool common(QPoly *a,int n,const QPoly *scale,const QPoly *q) {
    QPoly m;
    return qp_div(&m,scale,q) && multiply(a,n,&m);
}
/* delta(a/b)=(b delta(a)-a H b')/b^2 with b in Q[x]. */
static bool derivative(const Tower *c,const QPoly *a,QPoly *b,QPoly *v) {
    if(!rad_delta(c,v,a)) return false;
    if(!b->d) return true;
    int mem=scratch_mark(),n=c->n;
    QPoly *t=rad_vector(n);
    if(!t || !qp_deriv(t+n-1,b) || !qp_scale(t+n-1,integer(-1)) ||
       !multiply(v,n,b) || !rad_add_product(c,v,t,a) || !qp_mul(b,b,b))
        return false;
    scratch_release(mem);
    return true;
}

typedef struct {
    E body,rate,logs;
    E arg[5];
    int count;
} Angle;

/* Normalize local logarithms on an open real branch. Split products
   using log|ab|=log|a|+log|b|, including negative factors, and lower
   log|a^q| to q log|a| BEFORE raising anything to a common power.
   The original signs and radical branches are checked separately,
   and the actual phase is retained for rendering the primitive. */
static bool local_log(Tower *c,Angle *a,E p,E v) {
    tick();
    if(op(v)!=NUM || isint(v,0)) return false;
    CasView view_p=cas_view(p);
    int k=view_p.kind;
    E l=view_p.x,r=view_p.y;
    if(k==NEG || k==ABS) return local_log(c,a,l,v);
    if(k==MUL || k==DIV)
        return local_log(c,a,l,v) && local_log(c,a,r,k==MUL?v:neg(v));
    if(k==SQRT || (k==POW && op(r)==NUM)) {
        E q=k==SQRT?rat(1,2):r;
        if(!isint(q,0) && (op(l)==NUM?num(l)>0:rad_discover(c,p)))
            return local_log(c,a,l,mul(v,q));
        return false;
    }
    if(!rad_discover(c,p)) return false;
    if(k==NUM) {
        if(isint(p,0)) return false;
        p=unary(ABS,p);
        if(op(p)!=NUM) return false;
        if(isint(p,1)) return true;
    } else {
        E h=node(DIV,diff(p,c->x),p);
        a->rate=cas_add_mul(a->rate,v,h);
    }
    E atom=node(LOG,p,0);
    if(!isint(v,1)) atom=node(MUL,v,atom);
    a->logs=a->logs?node(ADD,a->logs,atom):atom;
    return true;
}

/* Allow rational linear combinations of local real logarithms in the
   angle. The extra residues in i*dV are imaginary, so cannot cancel
   the derivative of a pole. They cannot lower the order of a pole of
   the algebraic part either. A nonzero rational combination of dlogs
   has a nonzero residue (clear denominators and take the product).
   Hence a nonconstant angle still defines distinct characters. */
static bool split(Tower *c,Angle *a,E f,E v) {
    tick();
    if(op(v)!=NUM) return false;
    E p=left(f),q=right(f);
    int k=op(f);
    if(k==NEG) return split(c,a,p,neg(v));
    if(k==ADD || k==SUB) return split(c,a,p,v) && split(c,a,q,k==ADD?v:neg(v));
    if(k==MUL && op(p)==NUM) return split(c,a,q,mul(v,p));
    if((k==MUL || k==DIV) && op(q)==NUM && !isint(q,0))
        return split(c,a,p,binary(k,v,q));
    if(k!=LOG) {
        if(!rad_discover(c,f)) return false;
        a->body=cas_add_mul(a->body,v,f);
        return true;
    }
    if(op(p)==ABS) p=left(p);
    else if(op(p)!=SQRT && !(cas_exact_num(p)>0)) {
        int j=0;
        while(j<a->count && a->arg[j]!=p) j++;
        if(j==5) return false;
        if(j==a->count) a->arg[a->count++]=p;
    }
    return local_log(c,a,p,v);
}
/* A negative assertion must have a common real open interval. */
extern bool risch_interior(E,E,E);
static bool real_branch(const Tower *c,const Angle *a,E lo,E hi) {
    if(!lo && !hi && !a->count) return !c->depth || rad_branch(c);
    QFrac q;
    int saved=mark();
    for(int j=0;j<=37;j++) {
        rewind_pool(saved);
        E x;
        if(j<=32) x=rat(j%2?1+j/2:-j/2,2);
        else if(j==33 && lo && hi) x=divide(add(lo,hi),integer(2));
        else if(j==34 && lo) x=add(lo,one());
        else if(j==35 && hi) x=sub(hi,one());
        else if(j==36 && hi) x=sub(hi,rat(1,64));
        else if(j==37 && lo) x=add(lo,rat(1,64));
        else continue;
        if(op(x)!=NUM || !risch_interior(x,lo,hi) || (c->depth && !rad_branch_at(c,x))) continue;
        int k=0;
        for(;k<a->count;k++) {
            if(!qf_read(a->arg[k],c->x,&q)) return false;
            if(!qp_mul(&q.p,&q.p,&q.q)) return false;
            E u=q.p.c[q.p.d];
            for(int d=q.p.d-1;d>=0;d--) u=add(mul(u,x),q.p.c[d]);
            if(cas_exact_num(u)<=0) break;
        }
        if(k==a->count) return true;
    }
    return false;
}
bool rad_open(const Tower *c,const E *args,int count,E lo,E hi) {
    Angle a={.count=count};
    for(int i=0;i<count;i++) a.arg[i]=args[i];
    return real_branch(c,&a,lo,hi);
}
/* Parse using a private descriptor. No new radical may change the
   already constructed field. Logs have been checked on the input. */
E rad_offset(const Tower *c,E f,E *logs) {
    Tower copy=*c;
    Angle a={.body=z(),.rate=z()};
    if(!split(&copy,&a,f,one()) || copy.depth!=c->depth) return 0;
    *logs=a.logs?a.logs:z();
    return a.body;
}
static bool add_logs(const Tower *c,QPoly *r,QPoly *d,E f,QPoly *work) {
    int n=c->n;
    QPoly q,m;
    rad_reset(work,n);
    if(!rad_read(c,f,true,work,&q)) return false;
    m=q;
    if(!merge(&m,d) || !common(r,n,&m,d) || !common(work,n,&m,&q)) return false;
    for(int i=0;i<n;i++) if(!qp_addmul(r+i,work+i,0,one())) return false;
    *d=m;
    return true;
}

/* This bound needs no smooth affine model. If a pure x term is
   strictly dominant at infinity, its weight is attained at every
   point there. An integral RHS of weight at most that of the rate
   forces Y to be bounded at every infinity, with no finite poles.
   Hence Y is constant, and vanishes if the inequality is strict.
   Work on the normalization. Check integrality of the tower so a
   nonzero RHS and a nonconstant phase stay so on the real branch. */
static bool infinity_test(const Equation *e,const Wave *w,int limit,QPoly *v) {
    const Tower *c=e->c;
    if(limit<0 || e->D.d) return false;
    for(int j=0;j<e->parts;j++) {
        QPoly q;
        rad_reset(v,c->n);
        if(!rad_read(c,j?w->c:w->s,false,v,&q) || q.d ||
           rad_weight(c,v)>limit) return false;
    }
    return rad_integral(c);
}
/* H=product y_j^(m_j-1). On a smooth tower, dx/H is regular and
   nonvanishing at every finite place. Put H(P+iQ)=T/D, D in Q[x].
   A pole of Y increases in order by at least one on the left:
   dY dominates if U+iV is regular and Y d(U+iV) otherwise.
   Consequently N=D Y is integral and has polynomial coordinates.

   At infinity wt(x)=n. If w=max wt(T/D), Y can have at most weight
   max(0,w+n-wt(H)). The possible deficit of the last radical lowers
   wt(H) by at most defect; projecting N onto each last-layer digit
   costs at most that much again. With no deficit a single dominant
   positive-weight monomial in U+iV has a pole at every infinity.
   Then wt(Y)<=w+n-wt(H)-wt(U+iV), even when Y vanishes there.

   Multiply the equation by M D H/dx after substituting Y=N/D.
   This gives M delta(N)+A N=B, with polynomial A and B. */
static bool prepare(Equation *e,E u,const Wave *w,E logs) {
    const Tower *c=e->c;
    int n=c->n,l=e->parts,wu=0,wb=0;
    bool leading=false,base=false,have=false;
    int rhs=l*(e->count?e->count:1);
    QPoly rd[2],single[2],*td=e->count?scratch_try(rhs*sizeof *td):single;
    if(!td) return false;
    e->rate=rad_vector((l+rhs)*n);
    if(!e->rate) return false;
    e->rhs=e->rate+n*l;
    qp_set(&e->M,one());
    qp_set(&e->D,one());
    int mem=scratch_mark();
    QPoly *v=rad_vector(n);
    if(!v) return false;
    for(int j=0;j<l;j++) {
        QPoly *r=e->rate+j*n;
        rad_reset(v,n);
        if(!rad_read(c,j?w->u:u,false,v,rd+j)) return false;
        for(int i=0;i<n;i++) if(!qp_zero(v+i)) {
            int t=c->wt[i]+n*(v[i].d-rd[j].d);
            if(t>=wu) { leading=t>wu; base=!i; wu=t; }
        }
        if(!derivative(c,v,rd+j,r) ||
           (!j && e->real_rate && !isint(e->real_rate,0) && !add_logs(c,r,rd+j,e->real_rate,v)) ||
           (j && !isint(logs,0) && !add_logs(c,r,rd+j,logs,v)) ||
           !merge(&e->M,rd+j)) return false;
        if(j==l-1 && rad_weight(c,r)<0) return false;
    }
    for(int j=0;j<rhs;j++) {
        QPoly *a=e->rhs+j*n;
        E f=j%l?w[j/l].c:w[j/l].s;
        if(!rad_read(c,f,true,a,td+j) || !merge(&e->D,td+j))
            return false;
        int wt=rad_weight(c,a);
        if(wt>=0) {
            wt-=n*td[j].d;
            if(!have || wt>wb) wb=wt;
            have=true;
        }
    }
    if(!have) { e->rhs=NULL; return true; }
    e->complete=c->smooth;
    bool bounded=false;
    if(!e->real_rate && !e->count && leading && base && (!c->smooth || c->defect)) {
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,pool=check_saved.mem;
        bounded=infinity_test(e,w,wu-n,v);
        cas_rewind(pool,saved);
        if(bounded) e->complete=true;
    }
    int r=wb+n-c->wt[n-1];
    if(!c->defect && leading && wu>0) r-=wu;
    else r=high(n*e->slack,r)+2*c->defect;
    e->limit=r+e->D.d*n;
    if(bounded) e->limit=0;
    /* In a translated group a zero bound still requires checking
       the combined amplitude. Allow constants as a safe superset. */
    if(e->count && e->limit<0) e->limit=0;
    if(e->limit<0) return e->complete;
    if(!merge(&e->M,&e->D)) return false;
    for(int j=0;j<l;j++) if(!common(e->rate+j*n,n,&e->M,rd+j)) return false;
    for(int j=0;j<rhs;j++) {
        if(!common(e->rhs+j*n,n,&e->D,td+j) ||
           !multiply(e->rhs+j*n,n,&e->M)) return false;
    }
    if(e->D.d) {
        QPoly d;
        if(!qp_deriv(&d,&e->D) || !common(&d,1,&e->M,&e->D) ||
           !qp_addmul(e->rate+n-1,&d,0,integer(-1))) return false;
    }
    scratch_release(mem);
    return true;
}
/* A column for x^k e_i uses only two adjacent shifts of polynomials
   computed once per basis monomial e_i. Duplicate the real block on
   the diagonal and put the imaginary block off diagonal with signs. */
typedef struct {
    E *a;
    int *row,*col,rows,cols,parts,stride;
    uint8_t *image;
} Matrix;
static int terms(int order,int unit) { return order<0?0:1+order/unit; }
static bool place(const Matrix *m,int row,int col,E v,bool imag) {
    int stride=m->stride;
    if(m->image) {
        uint8_t *a=m->image+stride*row+col;
        if(imag) return curve_residue(a+m->cols,neg(v)) &&
                        curve_residue(a+m->rows*stride,v);
        if(!curve_residue(a,v)) return false;
        if(m->parts==2) a[m->rows*stride+m->cols]=*a;
        return true;
    }
    E *a=m->a+stride*row+col;
    if(!imag) {
        *a=v;
        if(m->parts==2) a[m->rows*stride+m->cols]=v;
    } else {
        a[m->cols]=neg(v);
        a[m->rows*stride]=v;
    }
    return true;
}
static bool fill(const Equation *e,const Matrix *m) {
    const Tower *c=e->c;
    int n=c->n,l=e->parts;
    QPoly *unit=rad_vector((3+l)*n);
    if(!unit) return false;
    QPoly *h=unit+n,*v=h+n,*d=v+n;
    h[n-1]=e->M;
    for(int i=0;i<n;i++) {
        int count=m->col[i+1]-m->col[i];
        if(!count) continue;
        rad_reset(v,n*(1+l));
        qp_set(unit+i,one());
        if(!rad_delta(c,d,unit) || !multiply(d,n,&e->M) ||
           !rad_add_product(c,v,h,unit) || !rad_add_product(c,d,e->rate,unit) ||
           (l==2 && !rad_add_product(c,d+n,e->rate+n,unit))) return false;
        qp_set(unit+i,z());
        for(int j=0;j<n;j++) {
            int size=m->row[j+1]-m->row[j];
            for(int part=0;part<l;part++) {
                const QPoly *p=d+part*n+j;
                bool deriv=!part && count>1 && !qp_zero(v+j);
                int last=qp_zero(p)?-1:p->d;
                if(deriv) last=high(last,v[j].d-1);
                if(last<0 && !deriv) continue;
                if(last+count>size) return false;
                for(int k=0;k<count;k++) {
                    for(int t=(k && deriv)?-1:0;t<=last;t++) {
                        E x=qp_at(p,t);
                        if(deriv && k) x=add(x,mul(integer(k),qp_at(v+j,t+1)));
                        if(op(x)!=NUM) return false;
                        if(!isint(x,0) && !place(m,m->row[j]+k+t,m->col[i]+k,x,part)) return false;
                    }
                }
            }
        }
    }
    int rhs=l*(e->count?e->count:1);
    for(int i=0;i<n*rhs;i++) {
        const QPoly *r=e->rhs+i;
        if(qp_zero(r)) continue;
        int j=i%n;
        if(r->d>=m->row[j+1]-m->row[j]) return false;
        int part=(i/n)%l,row=m->row[j]+part*m->rows;
        int col=m->cols*l+2*(i/n/l);
        for(int k=0;k<=r->d;k++) {
            E x=r->c[k];
            if(!x) continue;
            if(m->image) {
                if(!curve_residue(m->image+(row+k)*m->stride+col,x)) return false;
                continue;
            }
            m->a[(row+k)*m->stride+col]=x;
            /* (P+iQ) exp(i theta): cos multiplies (P,Q);
               sin multiplies (-Q,P). */
            if(e->count) {
                int other=m->row[j]+(1-part)*m->rows;
                m->a[(other+k)*m->stride+col+1]=part?neg(x):x;
            }
        }
    }
    return true;
}
static E coordinate(const Equation *e,const Matrix *m,const E *y) {
    const Tower *c=e->c;
    QPoly *p=e->rhs,q=e->D;
    for(int i=0;i<c->n;i++) {
        int k=m->col[i+1]-m->col[i];
        qp_set(p+i,z());
        for(int j=0;j<k;j++) {
            E v=y[m->col[i]+j];
            if(op(v)!=NUM) return 0;
            p[i].c[j]=v;
            if(!isint(v,0)) p[i].d=j;
        }
    }
    /* Divide Z by G before rendering. Cancel common polynomial
       factors in the tower coordinates whenever D G fits. */
    bool outside=e->gauge && !qp_mul(&q,&q,e->gauge);
    E value=rad_expression(c,p,&q);
    return value && outside?divide(value,qp_expr(e->gauge,c->x)):value;
}
static E solve(const Equation *e,E phase,E angle,bool *proved) {
    const Tower *c=e->c;
    int n=c->n,l=e->parts;
    Matrix m={.parts=l};
    if(!e->rhs) return z();
    if(e->limit<0) {
        *proved=true;
        return 0;
    }
    int top=c->wt[n-1]+n*(e->M.d-1)+e->limit;
    for(int i=0;i<l;i++) {
        int w=rad_weight(c,e->rate+i*n);
        if(w>=0) top=high(top,w+e->limit);
    }
    for(int i=0;i<l*(e->count?e->count:1);i++)
        top=high(top,rad_weight(c,e->rhs+i*n));
    m.row=scratch_try(2*(n+1)*sizeof(int));
    if(!m.row) return 0;
    m.col=m.row+n+1;
    for(int i=0;i<n;i++) {
        int k=terms(e->limit-c->wt[i],n);
        if(k>ROOT_DEG+1) return 0;
        m.col[i+1]=m.col[i]+k;
        m.row[i+1]=m.row[i]+terms(top-c->wt[i],n);
    }
    m.rows=m.row[n]; m.cols=m.col[n];
    int rows=m.rows*l,cols=m.cols*l;
    if(!rows || !cols || (size_t)cols>scratch_available()/rows) return 0;
    m.stride=cols+(e->count?2*e->count:1);
    size_t bytes=(size_t)rows*m.stride*sizeof(E);
    if(bytes+cols*(cols+4u)+1024>scratch_available()) {
        if(e->complete && !e->count && rows>cols) {
            m.image=scratch_try(bytes/sizeof(E));
            if(m.image && fill(e,&m)) *proved=curve_full(m.image,rows,m.stride);
        }
        return 0;
    }
    m.a=scratch_try(bytes);
    E *y=scratch_try((m.stride-1)*sizeof(E));
    if(!m.a || !y) return 0;
    int mem=scratch_mark();
    if(!fill(e,&m)) return 0;
    scratch_release(mem);
    extern int curve_linear(const E *,int,int,E *);
    if(e->count) {
        /* Full column rank including every extra RHS excludes ALL
           nonzero complex coefficient vectors, independently of the
           constant rotations. Keep the enclosure test for lower rank. */
        int saved=mark();
        bool full=e->real_rate && rows>=m.stride &&
            curve_linear(m.a,rows,m.stride-1,y)==2;
        rewind_pool(saved);
        *proved=full || phase_obstruction(m.a,rows,cols,e->count,e->shift);
        return 0;
    }
    /* Long triangular substitutions can overflow before reaching an
       inconsistent row. Try a modular full-rank witness while the
       entire augmented matrix is still intact. */
    int status=0;
    if(e->real_rate) {
        status=curve_linear(m.a,rows,cols,y);
        if(!status) memset(y,0,cols*sizeof *y);
    }
    if(!status) status=curve_match(m.a,rows,cols,y);
    if(status!=1) {
        *proved=status==2 && e->complete;
        return 0;
    }
    E a=coordinate(e,&m,y);
    if(!a) return 0;
    if(l==2) {
        E b=coordinate(e,&m,y+m.cols);
        if(!b) return 0;
        a=add(mul(a,unary(SIN,angle)),mul(b,unary(COS,angle)));
    }
    return mul(a,unary(EXP,phase));
}

/* A unit radicand can have a constant norm. At such places the
   polynomial order bounds can fail, even on a rational curve. Try
   the birational parameter instead, including the Jacobian factor. */
static E pull(const Tower *c,E phase,const Wave *w,bool *proved) {
    E t=var('#'),back=0,a=0,b=0;
    E args[]={phase,w->u?w->u:z(),w->s,w->u?w->c:z()};
    if(!rad_pullback(c,t,&back,args,2)) return 0;
    if(w->u) {
        if(!wave_mode(args[0],args[1],args[2],args[3],t,&a,&b,proved)) return 0;
        a=add(mul(subst(a,t,back),unary(SIN,w->u)),
              mul(subst(b,t,back),unary(COS,w->u)));
    } else {
        E h=diff(args[0],t);
        if(isint(h,0)) return 0;
        int status=rational_rde(h,args[2],t,&a);
        if(status!=1) { *proved=status==2; return 0; }
        a=subst(a,t,back);
    }
    return mul(a,unary(EXP,phase));
}
/* A nonzero constant norm is a unit on the affine curve. The
   cyclic cover is etale there, but the absence of finite zeros
   prevents an Eisenstein proof. Require independent integrality
   and allow the entire norm degree bound as deficit at infinity. */
static void unit_cover(Tower *c,bool integral) {
    if(!c->unit || (!integral && !rad_integral(c))) return;
    const Layer *l=c->layer+c->depth-1;
    c->defect=l->step*l->m*c->wt[l->step];
    c->smooth=true;
}
static E one_mode(const Tower *c,bool ready,E phase,Wave w,const Angle *a,
                  int k,bool *proved) {
    E logs=k?mul(a->rate,integer(k)):z();
    if(isint(logs,0) && (!ready || !c->smooth || c->unit)) {
        CasCheckpoint check_saved=cas_checkpoint();
        int saved=check_saved.pool,mem=check_saved.mem;
        bool obstruction=false;
        E y=pull(c,phase,&w,&obstruction);
        scratch_release(mem);
        if(y) return y;
        rewind_pool(saved);
        if(!ready) return 0;
        if(obstruction) { *proved=true; return 0; }
    }
    if(!ready) return 0;
    E angle=w.u;
    if(angle) w.u=cas_scale(k,a->body);
    Equation e={.c=c,.parts=angle?2:1};
    if(!prepare(&e,phase,&w,logs)) return 0;
    return solve(&e,phase,angle,proved);
}
E nested_mode(E x,E phase,const Wave *w,const E *series,int degree,bool *proved) {
    Tower *c=scratch_try(sizeof *c);
    if(!c) return 0;
    c->x=x;
    Angle a={.body=z(),.rate=z()};
    if(!rad_discover(c,phase) || (w->u && !split(c,&a,w->u,one())) ||
       !rad_discover(c,a.rate)) return 0;
    if(series) {
        for(int i=0;i<=2*degree;i++) if(!rad_discover(c,series[i])) return 0;
    } else if(!rad_discover(c,w->s) || (w->u && !rad_discover(c,w->c))) return 0;
    if(!rad_nested(c)) return 0;
    bool ready=rad_build(c);
    if(ready) unit_cover(c,false);
    if(!series) {
        E y=one_mode(c,ready,phase,*w,&a,1,proved);
        if(*proved && !real_branch(c,&a,0,0)) *proved=false;
        return y;
    }
    E total=z();
    int mem=scratch_mark();
    bool missing=false;
    for(int k=degree;k>=0;k--) {
        int saved=mark();
        Wave p={0,series[0],z()};
        if(k) p=(Wave){cas_scale(k,w->u),series[2*k-1],series[2*k]};
        if(isint(p.s,0) && isint(p.c,0)) { rewind_pool(saved); continue; }
        E y=0;
        if(k || !isint(phase,0)) y=one_mode(c,ready,phase,p,&a,k,proved);
        else {
            y=rational_int(p.s,x);
            if(!y) y=algebraic_int(p.s,x,proved);
            if(!y && !*proved) y=kummer_int(p.s,x,proved);
        }
        scratch_release(mem);
        if(*proved) {
            if(!ready || (!k && missing) || !real_branch(c,&a,0,0)) *proved=false;
            return 0;
        }
        y=retain_expr(saved,y);
        if(!y) missing=true;
        else total=add(total,y);
    }
    return missing?0:total;
}

/* curve_expand includes BOTH complex conjugates with half weights.
   After folding them together, keep BOTH signs in the obstruction
   check: no other term may have the same or conjugate rate.
   Compare differences in the common field before any such conclusion.
   A nonconstant algebraic difference has a pole, so no combination
   of logarithms can turn it into a constant. */
static bool nonconstant(const Tower *c,E f,QPoly *p,bool rate) {
    QPoly q;
    rad_reset(p,c->n);
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    bool ok=rad_read(c,f,false,p,&q);
    if(ok) {
        int weight=rad_weight(c,p);
        ok=rate?weight>=0:weight>0 || q.d;
    }
    cas_rewind(mem,saved);
    return ok;
}
static bool separate(const Tower *c,const Series *p,const Angle *a,int k) {
    QPoly *v=rad_vector(c->n);
    if(!v) return false;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    for(int i=0;i<p->n;i++) if(i!=k) {
        bool distinct=nonconstant(c,sub(p->t[i].v,p->t[k].v),v,false);
        if(!distinct) for(int opn=ADD;opn<=SUB;opn++) {
            if(!nonconstant(c,binary(opn,a[i].body,a[k].body),v,false) &&
               !nonconstant(c,binary(opn,a[i].rate,a[k].rate),v,true)) return false;
        }
        cas_rewind(mem,saved);
    }
    return true;
}
/* Unequal spellings of the same phase (x+1/x, 1/x+x) occur after
   product-to-sum expansion. Match values, not just derivatives:
   a constant offset generally changes the coefficients. */
static bool equal_phase(const Tower *c,E a,E b,QPoly *v) {
    if(a==b) return true;
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    QPoly q;
    rad_reset(v,c->n);
    bool ok=rad_read(c,sub(a,b),false,v,&q) && rad_weight(c,v)<0;
    cas_rewind(mem,saved);
    return ok;
}
/* For nonzero log weights a,b the rational gcd is a/den(b/a),
   up to sign. Normalize BEFORE forming the product: 1/37 and 1/74
   only require powers 2 and 1. The comparison tree is built solely
   by local_log, with subtraction at its root for an angle difference. */
static E log_unit(E f) {
    tick();
    int k=op(f);
    if(k==LOG) return one();
    if(k==MUL) return left(f);
    E a=log_unit(left(f)),b=log_unit(right(f));
    if(!a || !b || isint(a,0) || isint(b,0)) return 0;
    E q=divide(b,a);
    if(op(q)!=NUM) return 0;
    E unit=divide(a,integer(den(q)));
    return op(unit)==NUM?unit:0;
}
static E log_power(E f,E unit) {
    tick();
    int k=op(f);
    if(k==ADD || k==SUB) {
        E a=log_power(left(f),unit),b=log_power(right(f),unit);
        return a && b?node(k==ADD?MUL:DIV,a,b):0;
    }
    E p=left(k==LOG?f:right(f));
    E q=divide(k==LOG?one():left(f),unit);
    if(cas_exact_den(q)!=1 || num(q)<-ROOT_DEG || num(q)>ROOT_DEG) return 0;
    return isint(q,1)?p:node(POW,p,q);
}
/* Once the algebraic parts agree, compare the logarithms. After
   rescaling by a nonzero rational unit this requires an actual +1
   or -1 in the common tower. Equal differentials alone are
   insufficient (e.g. log x and log(2x)). */
static bool equal_logs(const Tower *c,E a,E b,QPoly *v,bool reverse) {
    if(a==b && (!a || !reverse)) return true;
    int saved=mark(),mem=scratch_mark();
    E f=!a?b:!b?a:node(reverse?ADD:SUB,a,b);
    E unit=log_unit(f),p=unit?log_power(f,unit):0;
    bool ok=false;
    if(p) {
        QFrac q;
        if(qf_read(p,c->x,&q))
            ok=!q.p.d && !q.q.d && (isint(q.p.c[0],1) || isint(q.p.c[0],-1));
        else {
            rad_reset(v,c->n);
            ok=rad_read(c,p,false,v,&q.q) && !q.q.d && rad_weight(c,v)==0 &&
                (isint(v->c[0],1) || isint(v->c[0],-1));
        }
    }
    scratch_release(mem);
    rewind_pool(saved);
    return ok;
}
static void fold(const Tower *c,Series *p,Angle *a) {
    int mem=scratch_mark(),n=0;
    QPoly *v=rad_vector(c->n);
    if(!v) return;
    for(int i=0;i<p->n;i++) {
        Mode t=p->t[i];
        /* Recover the real constant-angle coefficient when cancellation
           is hidden in the tower or in a logarithmic identity. */
        if(!isint(t.u,0) && equal_phase(c,a[i].body,z(),v) && equal_logs(c,a[i].logs,0,v,false)) {
            t.u=z(); t.b=z();
            a[i].body=a[i].rate=z(); a[i].logs=0;
        }
        int j=0,saved=mark();
        bool reverse=false;
        for(;j<n;j++) if(equal_phase(c,t.v,p->t[j].v,v)) {
            if(equal_phase(c,a[i].body,a[j].body,v) &&
               equal_logs(c,a[i].logs,a[j].logs,v,false)) break;
            if(equal_phase(c,a[i].body,neg(a[j].body),v) &&
               equal_logs(c,a[i].logs,a[j].logs,v,true)) { reverse=true; break; }
        }
        rewind_pool(saved);
        if(j==n) {
            p->t[n]=t; a[n++]=a[i];
        } else {
            p->t[j].a=add(p->t[j].a,t.a);
            p->t[j].b=binary(reverse?SUB:ADD,p->t[j].b,t.b);
        }
    }
    p->n=0;
    for(int i=0;i<n;i++) {
        Mode t=p->t[i];
        if(equal_phase(c,t.a,z(),v) && (isint(t.u,0) || equal_phase(c,t.b,z(),v))) continue;
        p->t[p->n]=t;
        a[p->n++]=a[i];
    }
    scratch_release(mem);
}
/* A constant angle may be a genuine nonzero translate. Proving
   dV=0 permits taking sin(V),cos(V) outside the integral, never
   replacing them by 0,1. Integrate each amplitude independently.
   Failure proves nothing because the two constants can be related
   to other translates and to the ordinary real coefficient. */
static E fixed_mode(const Tower *c,Mode t,const Angle *a) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    QPoly *v=rad_vector(c->n),q;
    bool fixed=v && rad_read(c,a->body,false,v,&q) && !q.d &&
               rad_weight(c,v)<=0 && equal_phase(c,a->rate,z(),v);
    cas_rewind(mem,saved);
    if(!fixed) return 0;
    E total=z();
    for(int i=0;i<2;i++) {
        E b=i?neg(t.b):t.a;
        if(isint(b,0)) continue;
        int base=mark();
        bool unused=false;
        E y=0;
        if(isint(t.v,0)) {
            y=rational_int(b,c->x);
            if(!y) y=algebraic_int(b,c->x,&unused);
            if(!y && !unused) y=kummer_int(b,c->x,&unused);
        } else y=one_mode(c,true,t.v,(Wave){0,b,0},a,0,&unused);
        scratch_release(mem);
        if(!y) return 0;
        y=retain_expr(base,y);
        total=cas_add_mul(total,y,unary(i?SIN:COS,t.u));
    }
    return total;
}
/* Recover a rational value only from a constant reduced field element. */
static E tower_scalar(const Tower *c,QPoly *v,E f) {
    if(op(f)==NUM) return f;
    QPoly q;
    rad_reset(v,c->n);
    if(!rad_read(c,f,false,v,&q) || q.d || v->d) return 0;
    for(int i=1;i<c->n;i++) if(!qp_zero(v+i)) return 0;
    return qp_zero(v)?z():v->c[0];
}
static E ratio_shift(const Tower *c,QPoly *v,E a,E b,int *scale) {
    *scale=1;
    if(a==b) return one();
    E f=a&&b?node(SUB,a,b):a?a:b;
    E u=log_unit(f);
    if(!u) return 0;
    *scale=den(u);
    E p=log_power(f,rat(a?1:-1,*scale));
    if(!p) return 0;
    E r=tower_scalar(c,v,p);
    return r?unary(ABS,r):0;
}
/* At every place over a simple pole of R in Q(x), R dx has
   nonzero residue, even in a ramified fibre. If all other terms
   and d(U+iV) are regular there, no pole of Y can work: dY has
   order at least two and dominates Y d(U+iV). Exclude competing
   poles by gcd without factoring the denominator. */
static bool avoid(const Tower *c,E f,QPoly *d,QPoly *v) {
    if(op(f)==NUM) return true;
    QPoly q,g;
    rad_reset(v,c->n);
    if(!rad_read(c,f,false,v,&q)) return false;
    if(!q.d) return true;
    if(!qp_gcd(&g,d,&q)) return false;
    if(!g.d) return true;
    QPoly t;
    if(!qp_div(&t,d,&g)) return false;
    *d=t;
    return d->d>0;
}
static bool isolated(const Tower *c,const Wave *w,int n,E u,E logs,int i,QPoly *v,E rate) {
    E x=i%2?w[i/2].c:w[i/2].s;
    QFrac f;
    QPoly d,h,q;
    if(op(x)==NUM || !qf_read(x,c->x,&f) || !f.q.d) return false;
    if(!qp_deriv(&q,&f.q) || !qp_gcd(&h,&f.q,&q) ||
       !qp_div(&d,&f.q,&h)) return false;
    if(h.d) {
        if(!qp_gcd(&q,&d,&h) || !qp_div(&f.q,&d,&q) || !f.q.d) return false;
        d=f.q;
    }
    if(rate && !avoid(c,rate,&d,v)) return false;
    if(!avoid(c,u,&d,v) || !avoid(c,w->u,&d,v) || !avoid(c,logs,&d,v)) return false;
    for(int j=0;j<2*n;j++) if(j!=i && !avoid(c,j%2?w[j/2].c:w[j/2].s,&d,v))
        return false;
    return true;
}
/* A simultaneous constant rotation of a nonconstant circular
   character preserves solvability over C. Drop numeric log atoms
   from the reference only. This avoids raising a large rational
   to the second power for two opposite small translates. */
static E log_origin(E f) {
    if(!f) return 0;
    if(op(f)==ADD) {
        tick();
        E a=log_origin(left(f)),b=log_origin(right(f));
        if(!a || !b) return a?a:b;
        return a==left(f) && b==right(f)?f:node(ADD,a,b);
    }
    E t=op(f)==MUL?right(f):f;
    return op(t)==LOG && op(left(t))==NUM?0:f;
}

/* The caller has already proved the reference RDE insoluble.
   For constant amplitudes, changing this nonzero complex constant
   to any other nonzero scalar preserves that obstruction. */
static bool translated(const Tower *c,const Series *p,const Angle *a,int k,
                       const Equation *gain) {
    QPoly *v=rad_vector(c->n);
    if(!v || (!nonconstant(c,a[k].body,v,false) && !nonconstant(c,a[k].rate,v,true)))
        return false;
    int n=p->n,count=0;
    PhaseShift *d=scratch_try(n*sizeof *d);
    Wave *w=scratch_try(n*sizeof *w);
    if(!d || !w) return false;
    E ref=p->t[k].v;
    if(op(ref)==NUM) ref=z();
    else if((op(ref)==ADD || op(ref)==SUB) && op(right(ref))==NUM) ref=left(ref);
    else if(op(ref)==ADD && op(left(ref))==NUM) ref=right(ref);
    E body=op(a[k].body)==NUM?z():a[k].body;
    E logs=log_origin(a[k].logs);
    bool scalar=true;
    for(int i=0;i<n;i++) {
        const Mode *m=p->t+i;
        E dv=sub(m->v,ref);
        if(nonconstant(c,dv,v,false)) continue;
        bool reverse=false;
        E angle=sub(a[i].body,body);
        if(nonconstant(c,angle,v,false) ||
           nonconstant(c,sub(a[i].rate,a[k].rate),v,true)) {
            angle=sub(neg(a[i].body),body);
            if(nonconstant(c,angle,v,false) ||
               nonconstant(c,add(a[i].rate,a[k].rate),v,true)) continue;
            reverse=true;
        }
        PhaseShift *b=d+count;
        b->gain=tower_scalar(c,v,dv);
        b->angle=tower_scalar(c,v,angle);
        if(!reverse) b->ratio=ratio_shift(c,v,a[i].logs,logs,&b->scale);
        else {
            E f=!a[i].logs?logs:!logs?a[i].logs:node(ADD,a[i].logs,logs);
            b->ratio=ratio_shift(c,v,0,f,&b->scale);
        }
        if(!b->gain || !b->angle || !b->ratio || op(b->gain)!=NUM) return false;
        if(op(m->a)!=NUM || op(m->b)!=NUM) scalar=false;
        w[count++]=(Wave){a[k].body,reverse?m->b:neg(m->b),m->a};
    }
    if(!phase_normalize(d,count)) return false;
    if(scalar) {
        E *r=scratch_try(4*count*sizeof *r);
        if(!r) return false;
        for(int j=0;j<count;j++) {
            r[2*j]=r[2*(count+j)+1]=w[j].s;
            r[2*j+1]=neg(w[j].c);
            r[2*(count+j)]=w[j].c;
        }
        return phase_obstruction(r,2,0,count,d);
    }
    /* Non-proportional amplitudes require independent right hand
       sides but share pole bounds and the same differential operator. */
    Equation e={.c=c,.parts=2,.count=count,.shift=d};
    E u=p->t[k].v;
    /* A common algebraic weight cancels from all relative shifts.
       Apply the same pole clearing to every rotated right-hand side.
       Exclude the additional real dlog poles in the isolated-pole test. */
    if(gain) {
        e.real_rate=gain->real_rate;
        e.slack=gain->slack;
        E g=qp_expr(gain->gauge,c->x);
        for(int j=0;j<count;j++) {
            w[j].s=mul(g,w[j].s);
            w[j].c=mul(g,w[j].c);
        }
    }
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    for(int j=0;j<2*count;j++) {
        if(isolated(c,w,count,u,a[k].rate,j,v,e.real_rate)) return true;
        cas_rewind(mem,saved);
    }
    if(!prepare(&e,u,w,a[k].rate) || !e.complete || !e.rhs) return false;
    bool proved=false;
    solve(&e,u,0,&proved);
    return proved;
}


/* Write exp(U+sum c_i log P_i) = exp(U) H on an open real cell.
   H is algebraic. Taking the trace of the character coefficient
   divided by H gives a necessary equation over the original tower:
       dY + (dU + dH/H + i dV)Y = (S+i C)dx .
   A positive residue of dH/H could hide a pole of Y. For H built
   from rational functions, use the polynomial G below and solve for
   Z=G Y. The residues of dH/H-dG/G are nonpositive at every finite
   place, including ramified ones. At infinity the residue may be
   positive, at most n*(deg G-sum c_i deg P_i) in the weight scale. */
static __attribute__((noinline)) bool clear_gain(E logs,E x,QPoly *g,E *order) {
    tick();
    if(op(logs)==ADD)
        return clear_gain(left(logs),x,g,order) && clear_gain(right(logs),x,g,order);
    E v=op(logs)==MUL?left(logs):one();
    E t=op(logs)==MUL?right(logs):logs;
    QFrac q;
    if(op(t)!=LOG || op(v)!=NUM || !qf_read(left(t),x,&q) || qp_zero(&q.p)) return false;
    *order=add(*order,mul(v,integer(q.p.d-q.q.d)));
    if(op(*order)!=NUM) return false;
    const QPoly *p=num(v)>0?&q.p:&q.q;
    if(!p->d) return true;
    int64_t a=num(v);
    int64_t k=((a<0?-a:a)+den(v)-1)/den(v);
    if(k*p->d+g->d>ROOT_DEG) return false;
    while(k--) if(!qp_mul(g,g,p)) return false;
    return true;
}

static bool include_domain(Angle *d,const Angle *a) {
    for(int h=0;h<a->count;h++) {
        int j=0;
        while(j<d->count && d->arg[j]!=a->arg[h]) j++;
        if(j==d->count) {
            if(j==5) return false;
            d->arg[d->count++]=a->arg[h];
        }
    }
    return true;
}
/* Keep real algebraic factors outside the reported exponential.
   On each open cell their logarithmic derivative is rational, even
   for signed odd roots. Never replace a signed root by |root| in
   the primitive. Even roots still require the original sign test. */
static E extract_weight(E f,bool inv,E *weight,E *logs) {
    tick();
    E a=left(f),b=right(f);
    int k=op(f);
    if(k==MUL || k==DIV) {
        E u=extract_weight(a,inv,weight,logs);
        E v=extract_weight(b,inv^(k==DIV),weight,logs);
        return u==a && v==b?f:binary(k,u,v);
    }
    if(k==NEG) {
        E u=extract_weight(a,inv,weight,logs);
        return u==a?f:neg(u);
    }
    E q=k==SQRT?rat(1,2):k==POW?b:one();
    if(k==ABS) a=f;
    else if(k!=SQRT && (k!=POW || op(q)!=NUM ||
            (den(q)==1 && op(a)!=ABS))) return f;
    if(op(a)==NUM) return f;
    E r=op(a)==ABS || den(q)%2==0?a:node(ABS,a,0);
    *logs=node(ADD,*logs,node(MUL,inv?neg(q):q,node(LOG,r,0)));
    *weight=inv?divide(*weight,f):mul(*weight,f);
    return one();
}
static E nested_log_gain(E f,E x,E lo,E hi,bool *proved,E extra) {
    Series *p=curve_expand(f);
    if(!p || !p->n) return 0;
    E original=p->t[0].v;
    Tower *c=scratch_try(sizeof *c);
    Angle *a=scratch_try((p->n+1)*sizeof *a);
    if(!c || !a) return 0;
    c->x=x;
    Angle *r=a+p->n;
    r->body=r->rate=z();
    if(!split(c,r,original,one()) || (extra && !split(c,r,extra,one())) ||
       !r->logs || isint(r->rate,0)) return 0;
    QPoly G;
    qp_set(&G,one());
    E order=z();
    if(!clear_gain(r->logs,x,&G,&order)) return 0;
    E v=sub(integer(G.d),order);
    if(op(v)!=NUM || num(v)<0 || num(v)/den(v)>ROOT_DEG) return 0;
    int slack=num(v)/den(v)+(num(v)%den(v)!=0);
    E g=qp_expr(&G,x);
    E rate=sub(r->rate,divide(diff(g,x),g));
    for(int i=0;i<p->n;i++) {
        Mode *t=p->t+i;
        a[i].body=a[i].rate=z();
        if(t->v!=original || !split(c,a+i,t->u,one()) || !include_domain(r,a+i) ||
           !rad_discover(c,a[i].rate) || !rad_discover(c,t->a) ||
           !rad_discover(c,t->b)) return 0;
        t->v=r->body;
    }
    /* Q(x) is the depth-zero case with H=1, weight(1)=0.
       The generic radical constructor requires at least one layer. */
    int base_weight=0;
    if(!c->depth) {
        c->n=1;
        c->wt=&base_weight;
        c->smooth=true;
    } else if(!rad_build(c) || !rad_integral(c)) return 0;
    if(!real_branch(c,r,lo,hi)) return 0;
    unit_cover(c,true);
    int mem=scratch_mark();
    QPoly *work=rad_vector(c->n);
    if(!work || !nonconstant(c,r->body,work,false)) return 0;
    scratch_release(mem);
    fold(c,p,a);
    E sum=z();
    bool missing=false;
    for(int i=0;i<p->n;i++) {
        int saved=mark();
        Mode t=p->t[i];
        bool dc=isint(t.u,0),bad=false;
        Wave w={a[i].body,mul(g,dc?t.a:neg(t.b)),mul(g,t.a)};
        Equation e={.c=c,.parts=dc?1:2,.real_rate=rate,.gauge=&G,.slack=slack};
        E y=prepare(&e,r->body,&w,a[i].rate)?solve(&e,original,dc?0:t.u,&bad):0;
        scratch_release(mem);
        y=retain_expr(saved,y);
        if(y) sum=add(sum,y);
        else {
            missing=true;
            if(bad && (separate(c,p,a,i) || translated(c,p,a,i,&e))) { *proved=true; return 0; }
            cas_rewind(mem,saved);
        }
    }
    return missing?0:sum;
}


E risch_gain(E f,E x,E lo,E hi,bool *proved) {
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    E y=nested_log_gain(f,x,lo,hi,proved,0);
    if(!y && !*proved && (op(f)==MUL || op(f)==DIV)) {
        cas_rewind(mem,saved);
        E weight=one(),extra=z();
        E g=extract_weight(f,false,&weight,&extra);
        if(g!=f && !isint(weight,1)) {
            y=nested_log_gain(g,x,lo,hi,proved,extra);
            if(y) y=op(y)==MUL && op(right(y))==EXP?
                mul(mul(weight,left(y)),right(y)):mul(weight,y);
        }
    }
    scratch_release(mem);
    return retain_expr(saved,y);
}
E nested_series(E x,Series *p,bool *proved) {
    if(p->n<2) return 0;
    Tower *c=scratch_try(sizeof *c);
    Angle *a=scratch_try((p->n+1)*sizeof *a);
    if(!c || !a) return 0;
    c->x=x;
    Angle *domain=a+p->n;
    for(int i=0;i<p->n;i++) {
        Mode t=p->t[i];
        a[i].body=a[i].rate=z();
        if(!rad_discover(c,t.v) || !split(c,a+i,t.u,one()) ||
           !rad_discover(c,a[i].rate) || !rad_discover(c,t.a) ||
           !rad_discover(c,t.b)) return 0;
        if(!include_domain(domain,a+i)) return 0;
    }
    if(!rad_nested(c) || !rad_build(c) || !rad_integral(c)) return 0;
    unit_cover(c,true);
    fold(c,p,a);
    int mem=scratch_mark();
    E sum=z();
    bool missing=false;
    for(int i=0;i<p->n;i++) {
        int saved=mark();
        Mode t=p->t[i];
        Wave w={t.u,neg(t.b),t.a};
        E y=0;
        bool obstruction=false;
        if(isint(t.u,0)) {
            if(isint(t.a,0)) continue;
            w=(Wave){0,t.a,0};
        }
        if(!w.u && isint(t.v,0)) {
            y=rational_int(t.a,x);
            if(!y) y=algebraic_int(t.a,x,&obstruction);
            if(!y && !obstruction) y=kummer_int(t.a,x,&obstruction);
        } else {
            y=one_mode(c,true,t.v,w,a+i,1,&obstruction);
            if(!y && !obstruction && w.u) {
                cas_rewind(mem,saved);
                y=fixed_mode(c,t,a+i);
            }
        }
        scratch_release(mem);
        y=retain_expr(saved,y);
        if(y) sum=add(sum,y);
        else {
            missing=true;
            if(obstruction && (separate(c,p,a,i) || translated(c,p,a,i,NULL)) && real_branch(c,domain,0,0)) {
                *proved=true;
                return 0;
            }
            cas_rewind(mem,saved);
        }
    }
    return missing?0:sum;
}
