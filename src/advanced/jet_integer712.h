/* Signed base-10000 rows. The caller selects DIGITS to fit its workspace.
   Factors passed to scale_by and rem must have magnitude below BASE. */
enum { BASE=10000 };
typedef struct { int16_t n; uint16_t v[DIGITS]; } Big;
static int size(const Big *a) { return a->n<0?-a->n:a->n; }
static void set(Big *a,int n) {
    a->n=0;
    if(n) { a->v[0]=n<0?-n:n; a->n=n<0?-1:1; }
}
static bool scale_by(Big *a,int c) {
    if(!c) { a->n=0;return true; }
    if(c<0) { a->n=-a->n;c=-c; }
    int n=size(a);
    unsigned carry=0;
    for(int i=0;i<n;i++) {
        unsigned t=a->v[i]*(unsigned)c+carry;
        a->v[i]=t%BASE;carry=t/BASE;
    }
    if(carry) {
        if(n==DIGITS) return false;
        a->v[n++]=carry;
        a->n=a->n<0?-n:n;
    }
    return true;
}
static int rem(Big *a,int d,bool commit) {
    unsigned r=0;
    for(int i=size(a)-1;i>=0;i--) {
        r=r*BASE+a->v[i];
        if(commit) a->v[i]=r/d;
        r%=d;
    }
    if(commit) {
        int n=size(a);
        while(n && !a->v[n-1]) n--;
        a->n=a->n<0?-n:n;
    }
    return r;
}
static bool plus(Big *a,const Big *b,bool minus) {
    int m=size(a),n=size(b);
    if(!n) return true;
    bool neg=a->n<0;
    if(neg==((b->n<0)!=minus)) {
        int w=m>n?m:n,carry=0;
        for(int i=0;i<w;i++) {
            int t=(i<m?a->v[i]:0)+(i<n?b->v[i]:0)+carry;
            carry=t>=BASE;
            a->v[i]=t-carry*BASE;
        }
        if(carry) {
            if(w==DIGITS) return false;
            a->v[w++]=1;
        }
        a->n=neg?-w:w;
        return true;
    }
    int j=m;
    if(m==n) while(j && a->v[j-1]==b->v[j-1]) j--;
    bool swap=m<n || (m==n && j && a->v[j-1]<b->v[j-1]);
    int w=m>n?m:n,borrow=0;
    for(int i=0;i<w;i++) {
        int v=(i<m?a->v[i]:0)-(i<n?b->v[i]:0);
        v=(swap?-v:v)-borrow;
        borrow=v<0;
        a->v[i]=v+BASE*borrow;
    }
    while(w && !a->v[w-1]) w--;
    a->n=neg!=swap?-w:w;
    return true;
}
static E number(const Big *p) {
    int n=size(p);
    if(n<=5) {
        int64_t value=0;
        int j=n;
        while(j && value<=(INT64_MAX-p->v[j-1])/BASE)
            value=value*BASE+p->v[--j];
        if(!j) return integer64(p->n<0?-value:value);
    }
    if(n>8 && n<=112) {
        E a=cas_packed_integer(p->v,n);
        return p->n<0?node(NEG,a,0):a;
    }
    E v=integer(0);
    while(n) {
        int h=n%4?n%4:4;
        int64_t group=0;
        while(h--) group=group*BASE+p->v[--n];
        if(!isint(v,0)) v=node(MUL,v,integer64(INT64_C(10000000000000000)));
        if(group) v=isint(v,0)?integer64(group):node(ADD,v,integer64(group));
    }
    return p->n<0?node(NEG,v,0):v;
}
