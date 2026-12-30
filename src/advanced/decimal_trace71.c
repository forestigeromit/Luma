/* A reversible decimal rendering of a real logarithmic primitive.
   Keep the exact RootSum, including its integration constant, in Ans.
   For a conjugate pair r=h+ik and residue a+ib in k>0 use
     a ln((t-h)^2+k^2) + 2b (pi/2-atan((t-h)/k)).
   Do not admit an ambiguous pairing, a badly conditioned pole or a
   failure of the independent partial-fraction reconstruction. */
#include "integrate.h"

typedef CasRoot Z;
typedef struct { Z z,w; } Pole;
static double norm(Z z) { return hypot(z.x,z.y); }
static Z value(const double *p,int n,Z z,int diff,double *scale) {
    Z u={0,0};
    double m=0,t=norm(z);
    for(int j=n;j>=diff;j--) {
        if(!(j&7)) tick();
        double a=diff?j*p[j]:p[j];
        m=m*t+fabs(a);
        u=(Z){u.x*z.x-u.y*z.y+a,u.x*z.y+u.y*z.x};
    }
    *scale=m;
    return u;
}
static bool check(const Pole *r,int n,const double *p,int m,const double *q,int d) {
    int good=0;
    for(int j=0;j<6;j++) {
        double t=(j%2?-1:1)*(.313+j*.297),b,c;
        Z x={t,0};
        double den=value(q,d,x,0,&b).x;
        if(!den || fabs(den)<1.e-5*b) continue;
        double y=value(p,m,x,0,&c).x/den,sum=0,total=0;
        for(int i=0;i<n;i++) {
            tick();
            double a=t-r[i].z.x,h=r[i].z.y;
            double w=(r[i].w.x*a-r[i].w.y*h)/(a*a+h*h);
            if(h) w*=2;
            sum+=w; total+=fabs(w);
        }
        if(!isfinite(sum) || !isfinite(y) || fabs(sum-y)>1.e-9*(1+fabs(y)) ||
           total>1000*(1+fabs(y))) return false;
        good++;
    }
    return good>=3;
}
static E append(E acc,double c,E term) {
    if(!c) return acc;
    E y=mul(real(fabs(c)),term);
    return c<0?sub(acc,y):add(acc,y);
}
static E elementary(Pole *r,int n,E t) {
    E y=integer(0);
    for(int j=0;j<n;j++) {
        tick();
        double h=r[j].z.x,k=r[j].z.y;
        E v=h<0?add(t,real(-h)):h>0?sub(t,real(h)):t;
        if(!k) y=append(y,r[j].w.x,cas_log_abs(v));
        else {
            E a=add(cas_pow_int(v,2),real(k*k));
            y=append(y,r[j].w.x,unary(LOG,a));
            E theta=unary(ATAN,divide(v,real(k)));
            y=append(y,2*r[j].w.y,sub(real(1.57079632679489661923),theta));
        }
    }
    return y;
}
static bool read(E f,double *v,E *c) {
    for(int i=0;f;i++,f=right(f)) {
        E a=left(f);
        if(op(a)!=NUM && op(a)!=WIDE) return false;
        v[i]=scalar(a);
        if(c) c[i]=a;
    }
    return true;
}
static E project(E f) {
    E pair=right(f),q=right(pair),p=left(pair),t=left(f);
    if(op(q)!=LIST || op(p)!=LIST || op(left(q))==LIST ||
       !contains_kind(t,VAR) || contains_kind(t,IMAG)) return 0;
    int n=length(q)-1,m=length(p)-1;
    if(n<1 || n>96 || m>=n || m<0 || scratch_available()<3200u+188u*n) return 0;
    double *a=scratch((n+m+2)*sizeof *a),*b=a+m+1;
    E *c=scratch((n+1)*sizeof *c);
    if(!read(p,a,NULL) || !read(q,b,c) || !b[n]) return 0;
    Z *roots=scratch(n*sizeof *roots);
    extern bool cas_try_zeros71(E *,int,CasRoot *);
    if(!cas_try_zeros71(c,n,roots)) return 0;
    Pole *r=scratch(n*sizeof *r);
    int count=0,covered=0;
    for(int j=0;j<n;j++) {
        tick();
        Z z=roots[j];
        if(z.y<0) continue;
        double scale=1+norm(z);
        if(z.y && z.y<1.e-6*scale) return 0;
        int pairs=0;
        for(int i=0;i<n;i++) if(i!=j) {
            double dx=fabs(z.x-roots[i].x);
            if(dx+fabs(z.y-roots[i].y)<1.e-6*scale) return 0;
            if(z.y && dx+fabs(z.y+roots[i].y)<1.e-10*scale) pairs++;
        }
        if(pairs!=(z.y!=0)) return 0;
        covered+=1+pairs;
        double s;
        Z pz=value(a,m,z,0,&s),d=value(b,n,z,1,&s);
        double size=norm(d);
        if(!isfinite(size) || !size || size<1.e-5*s) return 0;
        double dx=d.x/size,dy=d.y/size;
        Z w={(pz.x*dx+pz.y*dy)/size,(pz.y*dx-pz.x*dy)/size};
        if(!isfinite(w.x) || !isfinite(w.y)) return 0;
        r[count++]=(Pole){z,w};
    }
    if(covered!=n || !check(r,count,a,m,b,n)) return 0;
    return elementary(r,count,t);
}
E cas_decimal_trace71(E f) {
    CasCheckpoint frame=cas_checkpoint();
    E v=project(f);
    scratch_release(frame.mem);
    if(!v) rewind_pool(frame.pool);
    return v?v:f;
}

