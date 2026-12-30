/* Fast necessary condition for the polynomial RDE in risch_harmonic.c.
   Write N=|mode|, b with the same sign adjustment as in that solver.
   D=w d/dw, S=fg, H=w(f'g-fg'), S(0)!=0.  The equation is
          S (N-D)Y - i b H Y = -i S.
   There is a unique formal unit G, G(0)=1, S DG = i b H G,
   namely (F/F(0))^(i b).  Thus (N-D)(YG)=-i G, and [w^N]G
   MUST vanish.  This is only an obstruction, never a construction.

   Suppose S and H have support in multiples of k. The polynomial
   solution, if present, must have degree N by the Laurent argument.
   If k does not divide N, rotating w by a primitive k-th root of
   unity produces a distinct solution. But a nonzero homogeneous
   solution is a multiple of w^N/G and has nonintegral order at an
   ordinary divisor of F. Otherwise put z=w^k, n=N/k, A=kS, B=i b H
   (indices now in z). Compare coefficients in A z G' = B G.
   For u_j=j! A_0^j [z^j]G, u_0=1, the recurrence is
      u_j = sum_{r=1..j} (j-1)...(j-r+1) A_0^(r-1)
                           (B_r-(j-r) A_r) u_{j-r}.
   All divisions by j and A_0 have disappeared. Modulo p each block
   of p steps restarts at the previous endpoint: at j=qp+t, 1<=t<=p,
   every term with r>t contains the factor qp. Thus
          u_{qp+t} = u_p^q u_t, 0<=t<p.
   Work in F_p[i] for p=3 mod 4, a field. At a good prime, we can
   even omit u_p, which vanishes e.g. at a critical point of F.

   Indeed, assume k*S(0) and b are units, and H != 0 modulo p.
   Then H/S still equals Dlog F after reduction (scale f,g to be
   primitive at p; S is primitive so the product of scales is a unit).
   Since S(0) != 0, there is a nonzero finite zero or pole of order
   e not divisible by p. A homogeneous polynomial solution in w
   would have order -i*b*e there, impossible since i is outside F_p.
   Hence the reduced system has full column rank. Consistency in
   characteristic zero would imply consistency modulo p, by the
   augmented minors. Construct G only through t=n mod p < p; the
   coefficient of z^t in (n-D_z)(YG)=-i G/k forces u_t=0, even
   when t=0. All tests are one-sided; a zero image proves nothing. */
#include "qfield.h"

/* Same two exact rational components as in risch_harmonic.c. */
typedef struct { E r,i; } Gauss;
typedef struct { int16_t r,i; } Pair;

static Pair times(Pair a,Pair b,int p) {
    return (Pair){(a.r*b.r-a.i*b.i)%p,(a.r*b.i+a.i*b.r)%p};
}
static int residue(E v,int p) {
    int a=den(v)%p,t=1;
    if(!a) return -1;
    for(int j=p-2;j;j>>=1) {
        if(j&1) t=t*a%p;
        a=a*a%p;
    }
    return ((num(v)%p+p)%p)*t%p;
}
static bool image(Gauss v,int p,Pair *z) {
    int a=residue(v.r,p),b=residue(v.i,p);
    *z=(Pair){a,b};
    return a>=0 && b>=0;
}
/* Compute (1+w)^m P(-i(1-w)/(1+w)) before any large products.
   Pascal's rule also works at small primes p<=m. */
static bool lift(const QPoly *q,Pair *f,int m,int p) {
    int16_t t[ROOT_DEG+1]={1};
    for(int j=0;j<=m;j++) {
        f[j]=(Pair){0,0};
        for(int i=j;i>0;i--) t[i]=(t[i]+t[i-1])%p;
    }
    for(int j=0;j<=q->d;j++) {
        int c=residue(q->c[j],p),prev=0;
        if(c<0) return false;
        if(j%4==1 || j%4==2) c=-c;
        for(int i=0;i<=m;i++) {
            int16_t *v=(j&1)?&f[i].i:&f[i].r;
            *v=(*v+c*t[i])%p;
            int next=(t[i]-prev)%p;
            t[i]=(next-prev)%p;
            prev=next;
        }
    }
    return true;
}
static bool reduce_map(const QFrac *f,int m,int p,Pair *s,Pair *h,Pair *a) {
    Pair *b=a+m+1;
    if(!lift(&f->p,a,m,p) || !lift(&f->q,b,m,p)) return false;
    for(int j=0;j<=2*m;j++) {
        tick();
        Pair v={0,0},r={0,0};
        for(int k=j>m?j-m:0;k<=j && k<=m;k++) {
            Pair t=times(a[k],b[j-k],p);
            v=(Pair){(v.r+t.r)%p,(v.i+t.i)%p};
            r=(Pair){(r.r+(2*k-j)*t.r)%p,(r.i+(2*k-j)*t.i)%p};
        }
        s[j]=v;
        h[j]=r;
    }
    return true;
}
static bool witness(unsigned n,E b,E square,const QFrac *f,const Gauss *s,
                    const Gauss *h,int k,int d,int p,Pair *a) {
    /* With b irrational, b^2 is positive rational and nonsquare, so
       X^2-b^2 is irreducible even over Q(i). Either modular root
       supplies a homomorphism; skip primes without one in F_p. */
    int c=residue(op(b)==NUM?b:square,p);
    if(c<=0) return false;
    if(op(b)!=NUM) {
        int t=1;
        while(t<=p/2 && t*t%p!=c) ++t;
        if(t>p/2) return false;
        c=t;
    }
    Pair *v=a+d+1,*u=v+d+1,scale={1,0};
    if(f) {
        if(!reduce_map(f,d/2,p,a,v,u)) return false;
    } else for(int r=0;r<=d;r++)
        if(!image(s[k*r],p,a+r) || !image(h[k*r],p,v+r)) return false;
    a[0]=times(a[0],(Pair){k,0},p);
    bool nonzero=false;
    for(int r=1;r<=d;r++) {
        if(v[r].r || v[r].i) nonzero=true;
        a[r]=times(times(a[r],(Pair){k,0},p),scale,p);
        v[r]=times(times(v[r],(Pair){0,c},p),scale,p);
        scale=times(scale,a[0],p);
    }
    int rem=n%p;
    bool regular=nonzero && (a[0].r || a[0].i);
    if(regular && !rem) return true;
    u[0]=(Pair){1,0};
    for(int j=1;j<=p;j++) {
        tick();
        Pair sum={0,0};
        int fall=1;
        for(int r=1;r<=d && r<=j;r++) {
            /* p<=127. Even the unreduced differences fit int16_t,
               all products and sums fit signed 32-bit arithmetic. */
            Pair t={v[r].r-(j-r)*a[r].r,v[r].i-(j-r)*a[r].i};
            t=times(t,u[(j-r)%(d+1)],p);
            sum.r=(sum.r+fall*t.r)%p;
            sum.i=(sum.i+fall*t.i)%p;
            fall=fall*(j-r)%p;
        }
        if(j==rem || j==p) {
            if(!sum.r && !sum.i) return false;
            if(regular || n<(unsigned)p || j==p) return true;
        }
        u[j%(d+1)]=sum;
    }
    return false;
}

bool risch_resonance(int mode,E b,E square,const QFrac *f,
                     const Gauss *s,const Gauss *h,int degree) {
    int k=f?1:0;
    for(int j=1;j<=degree && k!=1;j++) {
        if(!num(s[j].r) && !num(s[j].i) && !num(h[j].r) && !num(h[j].i)) continue;
        int a=j;
        while(a) { int t=k%a; k=a; a=t; }
    }
    if(!k) return false;
    unsigned n=mode<0?0u-(unsigned)mode:(unsigned)mode;
    if(n%k) return true;
    n/=k;
    if(mode<0 && op(b)==NUM) {
        b=neg(b);
        if(op(b)!=NUM) return false;
    }
    static const uint8_t primes[]={3,7,11,19,23,31,43,47,59,67,71,79,83,103,107,127};
    int mem=scratch_mark(),d=degree/k;
    /* The ring buffer doubles as two degree d/2 images in reduce_map. */
    Pair *a=scratch_try((3*(d+1)+(f!=NULL))*sizeof *a);
    if(!a) return false;
    bool found=false;
    for(unsigned i=0;i<sizeof primes && !found;i++)
        found=witness(n,b,square,f,s,h,k,d,primes[i],a);
    scratch_release(mem);
    return found;
}
