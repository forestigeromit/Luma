/* Private to pool.c. Stream the compacted expression DAG, not its
   allocator layout or the display projection. This preserves closures,
   specialization recipes, graph commands and full floating precision.
   R1 is big-endian. Kinds 1..71 and guard62.c's 128..151 keep their
   numeric IDs. Append new kinds or bump the format if IDs ever change. */
#include "ui/journal715.h"
#include "ui/trace716.h"
#include "graph/graph.h"

enum { REG_INT=255, REG_DIGITS=32, REG_FN=64, REG_GRAPH=128 };
/* BIGLIT precedes ADD internally so all atoms remain leaves. Keep the
   original R1 wire tags for every pre-existing expression. */
enum { REG_BIG=73 };
_Static_assert(TAYLOR710==72 && PAIR==37 && ADD==10 && PSI720==73 && CAS_FIXED_COUNT==4,
               "Review R1 node tags before changing the pool format");
_Static_assert(sizeof(double)==8 && ROOTS==27, "Review R1 slot format");

static void reg_put16(uint8_t *p,unsigned n) {
    p[0]=n>>8; p[1]=n;
}
static void reg_put32(uint8_t *p,uint32_t n) {
    reg_put16(p,n>>16); reg_put16(p+2,n);
}
static unsigned reg_get16(const uint8_t *p) { return p[0]*256u+p[1]; }
static uint32_t reg_get32(const uint8_t *p) {
    return ((uint32_t)reg_get16(p)<<16)|reg_get16(p+2);
}

/* Nodes are numbered in topological order after collect(). 1..4 are
   fixed at startup. A record is a kind and two 16-bit child IDs, or
   one signed integer. Long numeric atoms have two additional words. */
static bool reg_write_node(E i) {
    uint8_t buf[9];
    int k=op(i),n=5;
    buf[0]=k>=ADD && k<=PSI720?k-1:k;
    if(k==BIGLIT) {
        buf[0]=REG_BIG;
        reg_put16(buf+1,den(i));
        if(!journal_write(buf,3)) return false;
        for(int j=0;j<den(i);j++) {
            reg_put16(buf,*digit_at(num(i)+j));
            if(!journal_write(buf,2)) return false;
        }
        return true;
    }
    if(k==NUM) {
        reg_put32(buf+1,num(i));
        if(den(i)==1) buf[0]=REG_INT;
        else { reg_put32(buf+5,den(i)); n=9; }
    } else if(k==REAL || k==WIDE) {
        uint64_t bits=(uint64_t)unpack(i).wide;
        reg_put32(buf+1,bits>>32); reg_put32(buf+5,bits);
        n=9;
    } else {
        reg_put16(buf+1,num(i)); reg_put16(buf+3,den(i));
    }
    return journal_write(buf,n);
}

/* A confirmed Trace point is pinned alongside the normal slots.
   Keep a borrowed view while graph_show is active. Applying the new
   roots to the evaluator here would change a later pan or redraw. */
static const CasStores *trace_overlay;
void cas_trace_overlay(const CasStores *active) { trace_overlay=active; }
static E trace_value(int i) {
    return trace_overlay && i<VARIABLES ? trace_overlay->slot[i] : 0;
}
bool cas_save_registers(void) {
    if(!initialized || used<pinned) return false;
    E last=CAS_FIXED_COUNT;
    for(int i=0;i<ROOTS;i++) {
        E value=trace_value(i);
        if(!value) value=slots[i];
        if(value>last) last=value;
    }
    if(last>pinned) return false;
    uint8_t buf[4]={'R',1};
    reg_put16(buf+2,last);
    if(!journal_write(buf,4)) return false;
    for(E i=CAS_FIXED_COUNT+1;i<=last;i++) if(!reg_write_node(i)) return false;

    /* Sparse slot records. A graph shared by a letter and Ans has only
       one stored copy. Zero terminates the strictly increasing slot IDs. */
    for(int i=0;i<ROOTS;i++) {
        E point=trace_value(i);
        if(!point && !slots[i] && !graphs[i]) continue;
        int id=i+1,word=point?point:slots[i],len=0;
        /* A coordinate replaces the old scalar, function or graph. */
        if(!point && graphs[i]) {
            id|=REG_GRAPH;
            /* If the graph's letter was replaced, Ans needs the actual
               command, not a reference to the new numeric coordinate. */
            /* Version 1 permits only Ans to refer to a named graph.
               Keep named commands in full for older readers. */
            int owner=i==ANSWER_SLOT?0:i;
            while(owner<i && (trace_value(owner) || graphs[owner]!=graphs[i])) owner++;
            if(owner!=i) { id|=REG_FN; word=owner+1; }
            else {
                size_t size=strlen(graphs[i]);
                if(!size || size>=CAS_INPUT) return false;
                word=len=(int)size;
            }
        } else if(!point) {
            if(precise_slots&(1u<<i)) id|=REG_DIGITS;
            if(function_slots&(1u<<i)) id|=REG_FN;
        }
        buf[0]=id; reg_put16(buf+1,word);
        if(!journal_write(buf,3) || (len && !journal_write(graphs[i],len))) return false;
    }
    buf[0]=0;
    return journal_write(buf,1);
}

static bool reg_shape(int k,E x,E y) {
    if((k>=PI && k<=INF) || k==EULERG || (k>=NO_DIAG && k<=NO_SOLUTION))
        return !x && !y;
    if(!x) return false;
    if(k>=128 && k<=151) {
        /* guard62.c: scalar and matrix recipes, equation binders,
           eigenvector targets, then parameter and transform metadata. */
        if(k==128 || (k>=134 && k<=142) || k==147) return !y;
        if(k==132 || k==133) return op(y)==VAR || op(y)==LIST || op(y)==PAIR;
        if(k==143) return y!=0;
        return op(y)==PAIR;
    }
    if(k<ADD || k>PSI720) return false;
    if(k==LIST) return !y || op(y)==LIST;
    if(k==NEG || (k>=SIN && k<=FACT) || (k>=ERF_FN && k<=ZETA_FN) ||
       k==STEP || (k>=CONJ_FN && k<=IM_FN)) return !y;
    if(!y) return false;
    if(k==PIECE) return op(y)==PAIR;
    if(k==FINITE_SUM || k==FINITE_PRODUCT || k==TAYLOR710)
        return op(y)==PAIR && op(left(y))==VAR && op(right(y))==PAIR;
    if(k==RAY_VALUE || k==SUM_MOMENT)
        return op(y)==PAIR && op(left(y))==PAIR && op(right(y))==PAIR;
    if(k==ALG_ROOT)
        return op(x)==LIST && op(y)==PAIR && op(right(y))==PAIR &&
               op(left(right(y)))==PAIR && op(right(right(y)))==REAL;
    if(k==POLE_TRACE) return op(y)==LIST;
    if(k==ROOTSUM) return op(y)==PAIR && op(left(y))==LIST;
    if(k==DIRAC) return cas_exact_den(y)==1 && num(y)>=0;
    return true;
}

/* Allocate with the ordinary constructors to rebuild hash chains, signal
   flags and depth limits. Every edge must point strictly backwards. */
static __attribute__((noinline)) E reg_big(const uint8_t *buf) {
    int n=reg_get16(buf+1);
    if(n<9 || n>112) return 0;
    uint16_t v[112];
    uint8_t b[2];
    for(int j=0;j<n;j++) {
        if(j && !journal_read(b,2)) return 0;
        v[j]=reg_get16(j?b:buf+3);
        if(v[j]>=10000) return 0;
    }
    return v[n-1]?cas_packed_integer(v,n):0;
}
static E reg_read_node(E i) {
    uint8_t buf[9];
    if(!journal_read(buf,5)) return 0;
    int k=buf[0];
    if(k==REG_BIG) return reg_big(buf);
    if(k>=ADD-1 && k<REG_BIG) k++;
    if(k==REG_INT) return integer((int32_t)reg_get32(buf+1));
    if(k==NUM || k==REAL || k==WIDE) {
        if(!journal_read(buf+5,4)) return 0;
        uint32_t a=reg_get32(buf+1),b=reg_get32(buf+5);
        if(k==NUM) {
            if(b<2 || b>INT32_MAX || (int32_t)a==INT32_MIN) return 0;
            E r=rat((int32_t)a,(int32_t)b);
            return op(r)==NUM && den(r)==(int)b?r:0;
        }
        Payload u={.wide=(int64_t)(((uint64_t)a<<32)|b)};
        if(k==REAL) return isfinite(u.value)?real(u.value):0;
        if(u.wide==INT64_MIN || (u.wide>=-INT32_MAX && u.wide<=INT32_MAX)) return 0;
        return integer64(u.wide);
    }
    E x=reg_get16(buf+1),y=reg_get16(buf+3);
    if(k==VAR) return x>=33 && x<=126 && !y?var((char)x):0;
    if(x>=i || y>=i || !reg_shape(k,x,y)) return 0;
    if(k==SOLUTION_TABLE) return cas_solution_table(x,y);
    return node(k,x,y);
}

static bool reg_function(E f) {
    if(op(f)!=PAIR || op(left(f))!=LIST) return false;
    uint32_t seen[2]={0};
    for(E p=left(f);p;p=right(p)) {
        E name=left(p);
        for(int j=0;j<2;j++) {
            E v=op(name)==PAIR?(j?right(name):left(name)):name;
            if(op(v)!=VAR || letter(v)<'a' || letter(v)>'z') return false;
            uint32_t bit=1u<<(letter(v)-'a');
            if(seen[j]&bit) return false;
            seen[j]|=bit;
        }
    }
    return true;
}

typedef struct {
    E slot[ROOTS];
    char *graph[ROOTS];
    uint32_t functions,precise;
} SavedRoots;

static bool reg_decode(SavedRoots *s) {
    uint8_t buf[4];
    if(!journal_read(buf,4) || buf[0]!='R' || buf[1]!=1) return false;
    unsigned n=reg_get16(buf+2);
    if(n<CAS_FIXED_COUNT || n>=PAGES*PAGE) return false;
    for(E i=CAS_FIXED_COUNT+1;i<=n;i++) if(reg_read_node(i)!=i) return false;
    int prev=-1;
    E last=CAS_FIXED_COUNT;
    for(;;) {
        if(!journal_read(buf,1)) return false;
        if(!buf[0]) break;
        int i=(buf[0]&31)-1;
        if(i<=prev || i>=ROOTS || !journal_read(buf+1,2)) return false;
        prev=i;
        unsigned word=reg_get16(buf+1);
        if(!word) return false;
        if(buf[0]&REG_GRAPH) {
            if(buf[0]&REG_DIGITS) return false;
            if(buf[0]&REG_FN) {
                if(i!=ANSWER_SLOT || word>VARIABLES || !s->graph[word-1]) return false;
                s->graph[i]=s->graph[word-1];
            } else {
                char *text=s->graph[i]=malloc(word+1);
                if(!text || !journal_read(text,word)) return false;
                text[word]=0;
                for(unsigned j=0;j<word;j++) {
                    unsigned c=(unsigned char)text[j];
                    if((c<32 && c!=9 && c!=10 && c!=13) || c>126) return false;
                }
                if(!graph_count(text)) return false;
                s->graph[i]=graph_share(s->graph,i,text);
            }
        } else {
            if(word>n || op(word)>=128) return false;
            s->slot[i]=word;
            if(word>last) last=word;
            if(buf[0]&REG_FN) {
                if(i==ANSWER_SLOT || !reg_function(word)) return false;
                s->functions|=1u<<i;
            }
            if(buf[0]&REG_DIGITS) s->precise|=1u<<i;
        }
    }
    return last==n && journal_end();
}

/* Startup only. Preserve the empty pool on malformed, interrupted or
   oversized snapshots. No user input is parsed or evaluated on load. */
static void reg_commit(void *ctx) {
    SavedRoots *s=ctx;
    if(!reg_decode(s)) fail("Invalid registers");
    memcpy(slots,s->slot,sizeof slots);
    memcpy(graphs,s->graph,sizeof graphs);
    function_slots=s->functions;
    precise_slots=s->precise;
    cas_integral_digits=!!(precise_slots&(1u<<ANSWER_SLOT));
    pinned=used; /* keep the newly interned nodes beyond cas_task */
}

bool cas_load_registers(void) {
    if(!initialized || used!=CAS_FIXED_COUNT || pinned!=used || workspace) return false;
    for(int i=0;i<ROOTS;i++) if(slots[i] || graphs[i]) return false;
    SavedRoots save={0};
    char error_text[2];
    loading_registers=true;
    bool ok=cas_task(reg_commit,&save,error_text,sizeof error_text);
    loading_registers=false;
    if(ok) return true;
    for(int i=0;i<ROOTS;i++) graph_release(save.graph,i);
    return false;
}

