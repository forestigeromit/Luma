#define CAS_POOL_IMPL 1
#include "integrate.h"
#include "guard62.h"
#ifdef CAS_GIII
#include "functions67.h"
#endif
#include <setjmp.h>
#include <stdlib.h>
#ifdef FX9860G
#include <gint/drivers/keydev.h>
#endif

/* Ordinals are stable between collections. Most entries need just two
   operand handles or one signed word. Full-width atoms use a second word
   packed separately in creation order, without narrowing or conversion.
   Both kinds of page share the same heap budget and pointer directory. */
typedef union { struct {int32_t p,q;}; double value; int64_t wide; } Payload;
typedef struct {
    union { int32_t word; struct { E x,y; }; };
    E next;
    uint8_t kind,depth;
} Node;
_Static_assert(sizeof(Node)==8, "unexpected node layout");
#ifdef CAS_GIII
enum { PAGE = 128, PAGES = 384, BUCKETS = 256 };
#else
enum { PAGE = 128, PAGES = 60, BUCKETS = 128 };
#endif
enum { WORDS=2*PAGE, FIRST_WORDS=32 };
typedef struct {
    /* pending is used only by non-allocating in-place relocation. */
    E first,pending;
    Node entries[PAGE];
} Page;
/* Opposite ends of the same directory. A single decimal in a short
   calculation needs only the small first block of extra words. */
static Page *pages[PAGES];
static E high_used,high_pages;
/* Packed base-10000 digits grow between the ordinary pages and the
   extra numeric words. The page directory may slide, handles never do. */
enum { PER_BLOCK=512 };
static E packed_used,packed_pages,capacity;
static int packed_needed(void) { return (packed_used+PER_BLOCK-1)/PER_BLOCK; }
static uint16_t *digit_at(int i) {
    return (uint16_t *)pages[capacity/PAGE+i/PER_BLOCK]+i%PER_BLOCK;
}
static bool initialized;
#ifdef CAS_GIII
static bool degrees;
static unsigned char fourier_mode,dft_mode;
bool cas_degrees(void) { return degrees; }
int cas_fourier_mode(void) { return fourier_mode; }
int cas_dft_mode(void) { return dft_mode; }
void cas_set_units(bool angle,int mode,int discrete) {
    degrees=angle;
    if(mode>=FT_UNSCALED && mode<=FT_CYCLES) fourier_mode=mode;
    if(discrete>=FT_UNSCALED && discrete<=FT_FORWARD) dft_mode=discrete;
}
#endif
enum { VARIABLES=26,
#ifdef CAS_GIII
       ANSWER_SLOT=VARIABLES, ROOTS=VARIABLES+1
#else
       ROOTS=VARIABLES
#endif
};
static E used,peak,pinned,slots[ROOTS],buckets[BUCKETS];
/* A LIFO of heap allocations keeps recursive matrices off the SH stack.
   Marks are byte offsets at block boundaries. The combined cap leaves
   room in the SH4 OS heap for the runtime, heap headers and the display. */
typedef union Block Block;
union Block {
    struct { Block *prev; int before; };
    double align;
};
static Block *last_block;
static int workspace;
/* Optional algorithms can decline an allocation and try a cheaper
   method. Report the shortage only when no method resolves the integral. */
static bool scratch_limited;
#ifdef CAS_GIII
#ifndef CAS_WORK_LIMIT
/* The SH allocators reject requests beyond the available arenas. This
   secondary bound also limits host builds and prevents size overflows. */
#define CAS_WORK_LIMIT (384*1024)
#endif
enum { WORK_LIMIT = CAS_WORK_LIMIT };
#else
enum { WORK_LIMIT = 60*1024 };
#endif
static size_t pool_bytes(void) {
    return capacity/PAGE*sizeof(Page) + packed_pages*(PER_BLOCK*sizeof(uint16_t)) + (high_pages?
        (FIRST_WORDS+(high_pages-1)*WORDS)*sizeof(int32_t):0);
}
static int high_capacity(void) {
    return high_pages ? FIRST_WORDS+(high_pages-1)*WORDS : 0;
}
static int high_needed(void) {
    if(!high_used) return 0;
    return 1+(high_used+WORDS-1-FIRST_WORDS)/WORDS;
}
#ifdef CAS_PROFILE
/* Profiling is compiled only into the test add-in. The counter includes
   reserved node pages plus the scratch allocator's charged bytes. */
int cas_peak_bytes;
static void record_usage(void) {
    int total=workspace+pool_bytes();
    if(total>cas_peak_bytes) cas_peak_bytes=total;
}
#else
#define record_usage() ((void)0)
#endif
static void trim(void);
int scratch_mark(void) { return workspace; }
size_t scratch_available(void) {
    size_t reserved=sizeof(Block)+8+workspace+pool_bytes();
    return reserved<WORK_LIMIT?(WORK_LIMIT-reserved)&~(size_t)7:0;
}
static void *pool_memory(size_t n,bool scratch_request) {
    void *p=malloc(n);
    /* Return unused CAS pages before asking history to sacrifice a row.
       During grow(), a freshly allocated node page can still be waiting
       for its first wide atom. Only trim at a scratch boundary. */
    if(!p && scratch_request && (capacity>used+PAGE || high_pages>high_needed())) {
        trim();
        p=malloc(n);
    }
#if defined(LUMA_SAVE) && (defined(FX9860G) || defined(HISTORY_HOST))
    extern bool history_relieve(void);
    while(!p && history_relieve()) p=malloc(n);
#endif
    return p;
}
void *scratch_try(size_t n) {
    if(n>scratch_available()) {
        /* A discarded method may have left empty pages for reuse. Give
           those back before refusing a larger matrix in the same input. */
        if(capacity>used+PAGE || high_pages>high_needed()) trim();
        if(n>scratch_available()) { scratch_limited=true; return NULL; }
    }
    Block *b=pool_memory(sizeof(Block)+n,true);
    if(!b) { scratch_limited=true; return NULL; }
    b->prev=last_block;
    b->before=workspace;
    last_block=b;
    workspace+=sizeof(Block)+8+((n+7)&~(size_t)7);
    record_usage();
    return memset(b+1,0,n);
}
void *scratch(size_t n) {
    void *ptr=scratch_try(n);
    if(!ptr) fail("Workspace limit");
    return ptr;
}
/* Only shrink the top allocation. A failed realloc leaves the
   original pointer and its full charge in force. */
void *scratch_shrink(void *last,size_t n) {
    Block *p=last_block;
    size_t charge=sizeof(Block)+8+((n+7)&~(size_t)7);
    if(!p || p+1!=last || charge>=(size_t)(workspace-p->before)) return last;
    Block *b=realloc(p,sizeof(Block)+n);
    if(!b) return last;
    last_block=b;
    workspace=b->before+charge;
    return b+1;
}
void scratch_release(int mark) {
    while(last_block && workspace>mark) {
        Block *b=last_block;
        workspace=b->before;
        last_block=b->prev;
        free(b);
    }
}
static jmp_buf escape;
#ifdef CAS_GIII
static jmp_buf *view_fail;
#endif
static const char *error;
static unsigned budget;
#if defined(LUMA_SAVE) && defined(CAS_GIII)
static bool loading_registers;
#endif
#ifdef FX9860G
static uintptr_t top;
#endif

/* Allocate pages only as needed. Trimming happens between commands, so a
   module may rewind and reuse the same scratch pages within a calculation. */
/* .text.entry is reserved for gint startup when using -ffunction-sections. */
static Node *pool_entry(E i) { return &pages[i/PAGE]->entries[i%PAGE]; }
static int32_t *high_at(E i) {
    if(i<FIRST_WORDS) return (int32_t *)pages[PAGES-1]+i;
    i-=FIRST_WORDS;
    return (int32_t *)pages[PAGES-2-i/WORDS]+i%WORDS;
}
static bool grow(bool high) {
    if(capacity/PAGE+packed_pages+high_pages==PAGES) return false;
    size_t size=high?(high_pages?WORDS:FIRST_WORDS)*sizeof(int32_t):sizeof(Page);
    if(workspace+pool_bytes()+size>WORK_LIMIT) {
        if(!initialized) return false;
        fail("Workspace limit");
    }
    Page *next=pool_memory(size,false);
    if(!next) return false;
    if(high) pages[PAGES-1-high_pages++]=next;
    else {
        if(!capacity) { next->entries[0]=(Node){0};next->first=0; }
        if(packed_pages) memmove(pages+capacity/PAGE+1,pages+capacity/PAGE,
                                 packed_pages*sizeof *pages);
        pages[capacity/PAGE]=next;
        capacity+=PAGE;
    }
    record_usage();
    return true;
}
static int kept(void) {
#ifndef CAS_GIII
    if(!used) return 0;
#endif
    return (used/PAGE+1)*PAGE;
}
static void trim(void) {
    int keep=kept();
    while(packed_pages>packed_needed()) {
        int j=capacity/PAGE+ --packed_pages;
        free(pages[j]);
        pages[j]=NULL;
    }
    if(capacity>keep) {
        for(int i=keep/PAGE;i<capacity/PAGE;i++) free(pages[i]);
        if(packed_pages) memmove(pages+keep/PAGE,pages+capacity/PAGE,
                                 packed_pages*sizeof *pages);
        memset(pages+keep/PAGE+packed_pages,0,(capacity-keep)/PAGE*sizeof *pages);
        capacity=keep;
    }
    while(high_pages>high_needed()) {
        int j=PAGES-(high_pages--);
        free(pages[j]);
        pages[j]=NULL;
    }
}

void scratch_reclaim(void) { trim(); }

E fail(const char *message) {
    error=message;
#ifdef CAS_GIII
    if(view_fail) longjmp(*view_fail,1);
#endif
    longjmp(escape,1);
}
#ifdef FX9860G
/* The scanner appends key events in an interrupt. Only the foreground
   consumer moves queue_next, so the already queued prefix is stable.
   Scan that prefix without taking unrelated input away from getkey().
   In particular a released SHIFT followed by MENU must survive a long
   calculation. pollevent() advances gint's key state when consuming a
   cancellation; never alter the queue indices directly. */
static bool home_pending,break_pending;
static void check_cancel(void) {
    volatile const keydev_t *d=keydev_std();
    int start=d->queue_next;
    int n=(d->queue_end-start+KEYBOARD_QUEUE_SIZE)%KEYBOARD_QUEUE_SIZE;
    bool shift=false;
    int stop=0;
    for(int j=0;j<n;j++) {
        key_event_t e=d->queue[(start+j)%KEYBOARD_QUEUE_SIZE];
        if(e.type!=KEYEV_DOWN) continue;
        if(e.key==KEY_EXIT || e.key==KEY_ACON) {
            if(shift && e.key==KEY_EXIT) {
                home_pending=true;
                break_pending=false;
            }
            if(e.key==KEY_ACON && !home_pending) break_pending=true;
            stop=j+1;
        } else if(stop && e.key==KEY_EXE) {
            /* Do not replay a burst of EXEs on the recovered draft. */
            stop=j+1;
        } else if(stop && e.key!=KEY_SHIFT) break;
        shift=e.key==KEY_SHIFT && !shift;
    }
    if(stop) {
        while(stop--) pollevent();
        fail("Cancelled");
    }
    /* Leave room for an entire press/release pair even when the user
       types faster than a long computation can finish. */
    while(n>KEYBOARD_QUEUE_SIZE-8) { pollevent(); n--; }
}
#endif
#ifdef CAS_GIII
bool cas_take_break(void) {
#ifdef FX9860G
    bool result=break_pending;
    break_pending=false;
    return result;
#else
    return false;
#endif
}
bool cas_take_home(void) {
#ifdef FX9860G
    bool result=home_pending;
    home_pending=false;
    return result;
#else
    return false;
#endif
}
#endif
void tick(void) {
#ifdef FX9860G
    char probe;
#ifdef CAS_GIII
    /* gint reserves 14 KiB for the SH4 Fugue stack on this platform.
       Keep headroom for outer frames, IRQs and library calls. */
    if(top > (uintptr_t)&probe + 9600) fail("Stack limit");
#else
    if(top > (uintptr_t)&probe + 5600) fail("Stack limit");
#endif
    if(!(budget & 127)) {
#if defined(LUMA_SAVE) && defined(CAS_GIII)
        /* A key queued during startup belongs to the editor. It must not
           invalidate a saved session or make us pick an older file. */
        if(!loading_registers)
#endif
            check_cancel();
    }
#endif
    if(!budget--) fail("Work limit");
}
int cas_peak(void) { return peak; }
#ifdef CAS_PROFILE
bool cas_storage_clean(void) {
    if(workspace || last_block || used!=pinned) return false;
    if(kept()!=capacity || high_pages!=high_needed() || packed_pages!=packed_needed()) return false;
    for(int i=0;i<PAGES;i++)
        if((pages[i]!=NULL)!=(i<capacity/PAGE+packed_pages || i>=PAGES-high_pages)) return false;
    return true;
}
#endif
int mark(void) { return used; }
CasCheckpoint cas_checkpoint(void) {
    return (CasCheckpoint){used,workspace};
}
void cas_rewind(int mem,int saved) {
    scratch_release(mem);
    rewind_pool(saved);
}
CasView cas_view(E e) {
    Node *p=pool_entry(e);
    if(p->kind<ADD) return (CasView){0,0,p->kind};
    return (CasView){p->x,p->y,p->kind};
}
int cas_exact_num(E e) {
    return op(e)==NUM?num(e):0;
}
int cas_exact_den(E e) {
    return op(e)==NUM?den(e):0;
}
int op(E e) { return pool_entry(e)->kind; }
/* A NUM depth of zero denotes an integer, one denotes a compact
   rational, and 2..129 denote extra words. Wide and real atoms also
   use 2..129. None of these atoms has children or distribution flags. */
static bool numeric_kind(int k) {
    return k==NUM || k==REAL
#ifdef CAS_GIII
        || k==WIDE
#endif
        ;
}
static bool extended(Node p) { return p.depth>=2 && numeric_kind(p.kind); }
static E offset(E e,Node p) { return pages[e/PAGE]->first+p.depth-2; }
static Payload unpack(E e) {
    Node p=*pool_entry(e);
    if(p.kind==NUM && p.depth==0) return (Payload){.p=p.word,.q=1};
    if(extended(p)) return (Payload){.p=p.word,.q=*high_at(offset(e,p))};
    return (Payload){.p=p.kind==NUM?(int16_t)p.x:(int)p.x,.q=p.y};
}
int num(E e) {
    Node *p=pool_entry(e);
    if(p->kind==NUM) return p->depth==1?(int16_t)p->x:p->word;
    return numeric_kind(p->kind)?p->word:p->x;
}
int den(E e) {
    Node *p=pool_entry(e);
    if(p->kind==NUM && !p->depth) return 1;
    if(extended(*p)) return *high_at(offset(e,*p));
    return p->y;
}
char letter(E e) { return (char)num(e); }
E left(E e) { Node *p=pool_entry(e);return p->kind>=ADD?p->x:0; }
E right(E e) { Node *p=pool_entry(e);return p->kind>=ADD?p->y:0; }
bool same(E x,E y) { return x==y; }
bool isint(E x,int v) { return op(x)==NUM && num(x)==v && den(x)==1; }
static unsigned bucket(int k,Payload v) {
#ifdef CAS_GIII
    if(k==BIGLIT) v.p=0;
#endif
    unsigned h= (unsigned)v.p*253u + (unsigned)v.q*419u + k*31u;
    return (h ^ (h>>8) ^ (h>>16) ^ (h>>24))&(BUCKETS-1);
}
static E intern(int k,Payload v,int depth) {
    tick();
#ifdef CAS_GIII
    if(depth>96) return fail("Expression depth");
#else
    if(depth>42) return fail("Expression depth");
#endif
    unsigned h=bucket(k,v);
    for(E i=buckets[h];i;i=pool_entry(i)->next)
        if(op(i)==k && num(i)==v.p && den(i)==v.q) return i;
    bool small=k==NUM && (v.q==1 || (v.p>=INT16_MIN && v.p<=INT16_MAX &&
                                     v.q>0 && v.q<=UINT16_MAX));
    bool extra=numeric_kind(k) && !small;
    if((used+1>=capacity && high_pages>high_needed()) ||
       (extra && high_used==high_capacity() && capacity>used+PAGE)) trim();
    if(used+1>=capacity && !grow(false)) return fail("Node limit");
    if(extra && high_used==high_capacity() && !grow(true)) return fail("Node limit");
    E id=++used;
    Page *page=pages[id/PAGE];
    if(!(id%PAGE)) page->first=high_used;
    Node p={.next=buckets[h],.kind=k,.depth=depth};
    if(extra) {
        p.word=v.p;
        p.depth=2+high_used-page->first;
        *high_at(high_used++)=v.q;
    } else if(k==NUM && v.q==1) {
        p.word=v.p;
        p.depth=0;
    } else {
        p.x=v.p;
        p.y=v.q;
    }
    *pool_entry(id)=p;
    buckets[h]=used;
    if(used>peak) peak=used;
    return used;
}
void rewind_pool(int saved) {
    if(saved<pinned || saved>used) fail("Invalid pool mark");
    while(used>saved) {
        Node *p=pool_entry(used);
        buckets[bucket(p->kind,unpack(used))]=p->next;
        if(extended(*p)) high_used--;
#ifdef CAS_GIII
        if(p->kind==BIGLIT) packed_used=p->x;
#endif
        used--;
    }
}
/* The suffix no longer belongs to any hash bucket. Walk parents
   backwards, then move reachable children first. next holds redirects
   until all parents and roots have been updated. Moving only toward
   smaller indices is safe for both the node and overflow streams.
   Do not allocate, tick or longjmp while a collection is in flight. */
static void compact(E saved,E old) {
    for(int i=old;i>saved;i--) {
        Node *p=pool_entry(i);
        if(!p->next || p->kind<ADD) continue;
        if(p->x>saved) pool_entry(p->x)->next=1;
        if(p->y>saved) pool_entry(p->y)->next=1;
    }
    for(int i=saved+1;i<=old;i++) if(pool_entry(i)->next) {
        Node p=*pool_entry(i);
        E dest=++used;
        Page *page=pages[dest/PAGE];
        if(!(dest%PAGE)) page->pending=high_used;
        if(p.kind>=ADD) {
            if(p.x>saved) p.x=pool_entry(p.x)->next;
            if(p.y>saved) p.y=pool_entry(p.y)->next;
        }
#ifdef CAS_GIII
        else if(p.kind==BIGLIT) {
            E old_start=p.x;
            p.x=packed_used;
            for(int j=0;j<p.y;j++) *digit_at(packed_used++)=*digit_at(old_start+j);
        }
#endif
        else if(extended(p)) {
            int32_t v=*high_at(offset(i,p));
            E first=dest/PAGE==saved/PAGE?page->first:page->pending;
            p.depth=2+high_used-first;
            *high_at(high_used++)=v;
        }
        pool_entry(i)->next=dest;
        p.next=pool_entry(dest)->next;
        *pool_entry(dest)=p;
    }
    for(int i=saved/PAGE+1;i<=used/PAGE;i++) pages[i]->first=pages[i]->pending;
}
static void reindex(E saved) {
    for(int i=saved+1;i<=used;i++) {
        unsigned h=bucket(op(i),unpack(i));
        pool_entry(i)->next=buckets[h];
        buckets[h]=i;
    }
}
#ifdef CAS_GIII
/* Scratch blocks can hold several polynomials or matrix rows. Mark their
   handles directly, including repeated handles and shared subtrees. No
   temporary list nodes or allocator calls are needed during relocation. */
void cas_retain_ranges(int saved,const CasRange *ranges,int n) {
    if(used==saved) return;
    E old=used;
    rewind_pool(saved);
    for(int i=saved+1;i<=old;i++) pool_entry(i)->next=0;
    for(int j=0;j<n;j++) {
        E *p=ranges[j].items;
        for(int i=0;i<ranges[j].count;i++)
            if(p[i]>saved) pool_entry(p[i])->next=1;
    }
    compact(saved,old);
    for(int j=0;j<n;j++) {
        E *p=ranges[j].items;
        for(int i=0;i<ranges[j].count;i++)
            if(p[i]>saved) p[i]=pool_entry(p[i])->next;
    }
    reindex(saved);
}
void cas_retain_many(int saved,E *items,int count) {
    CasRange r={items,count};
    cas_retain_ranges(saved,&r,1);
}
#endif
E retain_expr(int saved,E root) {
    if(root<=saved) { rewind_pool(saved); return root; }
    if(used<=saved+12) return root;
    E old=used;
    rewind_pool(saved);
    for(int i=saved+1;i<=old;i++) pool_entry(i)->next=0;
    pool_entry(root)->next=1;
    compact(saved,old);
    reindex(saved);
    return used;
}
static int node_depth(E e) {
    Node *p=pool_entry(e);
    return numeric_kind(p->kind)?1:p->depth;
}
E node(int k,E x,E y) {
    int l=node_depth(x),r=node_depth(y);
#ifdef CAS_GIII
    /* A cons tail is traversed by iteration. Count the nesting of its
       elements, never the length of a vector, toward expression depth. */
    /* Depth is bounded by 96. The spare high bit identifies expressions
       containing distributions, including those recalled via Ans or a
       variable. No node growth or scans of ordinary input trees. */
    int flags=(l|r)&128;
    l&=127; r&=127;
    E e=intern(k,(Payload){.p=x,.q=y},k==LIST && r>l?r:1+(l>r?l:r));
    if(flags || k==DIRAC || k==STEP) pool_entry(e)->depth|=128;
    return e;
#else
    return intern(k,(Payload){.p=x,.q=y},1+(l>r?l:r));
#endif
}
#ifdef CAS_GIII
bool cas_has_signal(E f) { return node_depth(f)&128; }
int cas_tree_depth(E f) { return node_depth(f)&127; }

/* A long flat sum in a copied answer need not reflect the depth of
   the original balanced tree. Group a suffix only near exhaustion.
   Keep order and signs, never reassociate products or comparisons. */
/* Keep block storage out of every recursive expression parser frame. */
__attribute__((noinline)) E cas_group_sum71(E a) {
    if((node_depth(a)&127)<72) return a;
    E x=a;
    int n=0;
    for(; n<40 && (op(x)==ADD || op(x)==SUB);n++) x=left(x);
    if(n<32 || (node_depth(x)&127)>48) return a;
    E s=x;
    /* Group short consecutive blocks. A leading subtraction in
       each block reverses the remaining signs in its parentheses. */
    E terms[40],v=a;
    uint8_t ops[40];
    for(int i=n;i-->0;v=left(v)) { terms[i]=right(v);ops[i]=op(v); }
    for(int l=0;l<n;l+=8) {
        E b=terms[l];
        for(int i=l+1;i<n && i<l+8;i++)
            b=node(ops[l]==ops[i]?ADD:SUB,b,terms[i]);
        s=node(ops[l],s,b);
    }
    return s;
}
#endif
E var(char c) { return intern(VAR,(Payload){.p=c,.q=0},1); }
E integer(int n) { return intern(NUM,(Payload){.p=n,.q=1},1); }
#ifdef CAS_GIII
/* Only signed integers outside the small range need the second word. */
E integer64(int64_t n) {
    if(n>=-INT32_MAX && n<=INT32_MAX) return integer((int)n);
    if(n==INT64_MIN) return real((double)n);
    return intern(WIDE,(Payload){.wide=n},1);
}
int64_t num64(E v) { return op(v)==WIDE?unpack(v).wide:num(v); }
/* The hash of a packed literal must not depend on its current offset.
   Match all digits, including internal zero runs, before interning. */
E cas_packed_integer(const uint16_t *digits,int n) {
    tick();
    unsigned h=bucket(BIGLIT,(Payload){.q=n});
    for(E i=buckets[h];i;i=pool_entry(i)->next) {
        Node *p=pool_entry(i);
        if(p->kind!=BIGLIT || p->y!=n) continue;
        int j=0;
        while(j<n && *digit_at(p->x+j)==digits[j]) j++;
        if(j==n) return i;
    }
    if(n<9 || n>112 || packed_used+n>UINT16_MAX) return fail("Node limit");
    if(packed_used+n>packed_needed()*PER_BLOCK) trim();
    if(packed_used+n>packed_pages*PER_BLOCK) {
        if(capacity/PAGE+packed_pages+high_pages==PAGES ||
           workspace+pool_bytes()+PER_BLOCK*sizeof(uint16_t)>WORK_LIMIT) return fail("Workspace limit");
        void *p=pool_memory(PER_BLOCK*sizeof(uint16_t),false);
        if(!p) return fail("Workspace limit");
        pages[capacity/PAGE+packed_pages++]=p;
        record_usage();
    }
    E v=intern(BIGLIT,(Payload){.p=packed_used,.q=n},1);
    for(int j=0;j<n;j++) *digit_at(packed_used++)=digits[j];
    return v;
}
int64_t cas_chunk_value(E e,const E *limbs,int i) {
    Node *p=pool_entry(e);
    if(p->kind!=BIGLIT) return limbs[i]?num64(limbs[i]):0;
    int n=p->y<4*i+4?p->y:4*i+4;
    int64_t v=0;
    while(n>4*i) v=10000*v+*digit_at(p->x+ --n);
    return v;
}
#endif
E real(double d) {
    if(!isfinite(d)) return fail("Not finite");
    return intern(REAL,(Payload){.value=d==0 ? 0 : d},1);
}
static E reduced_ratio(int64_t n,int64_t d,bool exact_input) {
    if(!d) return fail("Divide by zero");
    if(d<0) { n=-n; d=-d; }
    int64_t u=n<0?-n:n, v=d;
    while(v) { int64_t t=u%v; u=v; v=t; }
    n/=u; d/=u;
#ifdef CAS_GIII
    if(d==1) return integer64(n);
    if(exact_input && (n < -INT32_MAX || n>INT32_MAX || d>INT32_MAX))
        return node(DIV,integer64(n),integer64(d));
#else
    (void)exact_input;
#endif
    if(n < -INT32_MAX || n>INT32_MAX || d>INT32_MAX)
        return real((double)n/d);
    return intern(NUM,(Payload){.p=n,.q=d},1);
}
E rational64(int64_t n,int64_t d) { return reduced_ratio(n,d,false); }
#ifdef CAS_GIII
E cas_input_ratio713(E n,E d) { return reduced_ratio(num64(n),num64(d),true); }
#endif
E rat(int n,int d) { return rational64(n,d); }
E cons(E x,E tail) { return node(LIST,x,tail); }
E list(const E *xs,int n) {
    E tail=0;
    while(n) tail=cons(xs[--n],tail);
    return tail;
}
int length(E l) {
    int n=0;
    while(op(l)==LIST) { n++; l=right(l); }
    return n;
}
E nth(E l,int i) {
    while(i-->0 && op(l)==LIST) l=right(l);
    return op(l)==LIST ? left(l) : 0;
}
double scalar(E e) {
#ifdef CAS_GIII
    if(op(e)==WIDE) return (double)num64(e);
    if(op(e)==BIGLIT) {
        int n=(den(e)+3)/4;
        double v=0;
        while(n) v=v*1e16+cas_chunk_value(e,NULL,--n);
        return v;
    }
#endif
    return op(e)==NUM ? (double)num(e)/den(e) : unpack(e).value;
}
#ifdef CAS_GIII
/* Named graphs share their text with Ans. The bounded scan costs no
   per-object header and requires no auxiliary allocation on overwrite. */
static char *graphs[ROOTS];
static uint32_t function_slots;
/* Precision is a display preference attached to user slots. It never
   changes node equality, the stored double or internal name lookups. */
static uint32_t precise_slots;
bool cas_integral_digits;
E cas_read_slot(char c) {
    if(precise_slots&(1u<<(c?c-'a':ANSWER_SLOT))) cas_integral_digits=true;
    return cas_input_slot(c);
}
E cas_function_get(char c) {
    return c>='a' && c<='z' && (function_slots&(1u<<(c-'a')))?slots[c-'a']:0;
}
const char *cas_graph_get(char c) {
    return graphs[c?c-'a':ANSWER_SLOT];
}
/* Graph values are immutable captured commands. Share equal text
   between slots without retaining anything after the last overwrite. */
static char *graph_share(char **table,int n,char *owned) {
    for(int j=0;j<n;j++) {
        char *s=table[j];
        if(s && !strcmp(s,owned)) {
            if(s!=owned) free(owned);
            return s;
        }
    }
    return owned;
}
static void graph_release(char **table,int i) {
    char *old=table[i];
    if(!old) return;
    table[i]=NULL;
    for(int j=0;j<ROOTS;j++) if(table[j]==old) return;
    free(old);
}
static void graph_drop(int i) { graph_release(graphs,i); }
/* The parser can recall an exact value and its specialization rule.
   Algebra, graphing and answer views consume the ordinary value. */
E cas_input_slot(char c) {
    if(cas_function_get(c)) return fail("Function: use ()");
    if(cas_graph_get(c)) return fail("Graph: use Draw");
    E f=slots[c?c-'a':ANSWER_SLOT];
    return f?f:c?var(c):integer(0);
}
E lookup(char c) {
    /* Internal searches for unused names must skip occupied slots. */
    if(cas_graph_get(c) || cas_function_get(c)) return 0;
    return cas_plain(cas_input_slot(c));
}
E cas_answer(void) { return cas_plain(cas_input_slot(0)); }

/* RHS evaluation observes the previous environment. Walk only free
   letters in the resulting value. Previously captured expressions can
   refer to names assigned later. Use a bitset rather than recursive
   substitution, preserving snapshots and visiting each slot at most once. */
static bool circular(int target,E value,bool function) {
    uint32_t todo=cas_binding_letters(value,function),seen=0;
    while(todo) {
        if(todo&(1u<<target)) return true;
        seen|=todo;
        uint32_t next=0;
        for(int i=0;i<VARIABLES;i++) {
            uint32_t flag=1u<<i;
            if((todo&flag) && slots[i])
                next|=cas_binding_letters(slots[i],(function_slots&flag)!=0);
        }
        todo=next&~seen;
    }
    return false;
}
#else
E lookup(char c) { return slots[c-'a'] ? slots[c-'a'] : var(c); }
#endif

/* Mark from variable roots, then compact in topological order without a
   second heap. Redirects stay valid until all parents have been visited. */
static void collect(E *extra) {
    for(E i=1;i<=used;i++) pool_entry(i)->next=0;
#ifdef CAS_GIII
    for(E i=1;i<=CAS_FIXED_COUNT;i++) pool_entry(i)->next=1;
#endif
    for(int i=0;i<ROOTS;i++) pool_entry(slots[i])->next=1;
    if(extra) for(int i=0;i<VARIABLES;i++) pool_entry(extra[i])->next=1;
    pool_entry(0)->next=0;
    E old=used;
    used=high_used=packed_used=0;
    compact(0,old);
    for(int i=0;i<ROOTS;i++) slots[i]=pool_entry(slots[i])->next;
    if(extra) for(int i=0;i<VARIABLES;i++) extra[i]=pool_entry(extra[i])->next;
    pinned=used;
    memset(buckets,0,sizeof buckets);
    reindex(0);
}
#ifdef CAS_GIII
void cas_clear_variables(void) {
    /* clear() only clears named variables. It has no numeric result. */
    function_slots=0;
    precise_slots&=1u<<ANSWER_SLOT;
    for(int i=0;i<VARIABLES;i++) graph_drop(i);
    memset(slots,0,VARIABLES*sizeof *slots);
    collect(NULL);
    trim();
}
void cas_graph_commit(char c,char *owned) {
    graph_drop(ANSWER_SLOT);
    slots[ANSWER_SLOT]=0;
    precise_slots&=~(1u<<ANSWER_SLOT);
    owned=graph_share(graphs,VARIABLES,owned);
    graphs[ANSWER_SLOT]=owned;
    if(c) {
        function_slots&=~(1u<<(c-'a'));
        precise_slots&=~(1u<<(c-'a'));
        graph_drop(c-'a');
        slots[c-'a']=0;
        graphs[c-'a']=owned;
    }
    collect(NULL);
    trim();
}
#endif
void cas_clear(void) {
#ifdef CAS_GIII
    function_slots=precise_slots=0;
    cas_integral_digits=false;
    for(int i=0;i<ROOTS;i++) graph_drop(i);
#endif
    memset(slots,0,sizeof slots);
    memset(buckets,0,sizeof buckets);
    pinned=used=high_used=packed_used=0;
#ifdef CAS_GIII
    /* Never call intern here: startup has no tick budget or error frame. */
    if(capacity) {
        for(E i=1;i<=CAS_FIXED_COUNT;i++)
            *pool_entry(i)=(Node){.word=(int)i-CAS_FIXED_BIAS,.kind=NUM};
        pinned=used=CAS_FIXED_COUNT;
        reindex(0);
    }
#endif
    trim();
}
bool cas_init(void) {
    if(initialized) return true;
    if(!grow(false)) return false;
    initialized=true;
    cas_clear();
    return true;
}
#ifdef CAS_GIII
#ifndef FX9860G
/* Host diagnostics can inspect the exact stored form independently. */
bool cas_compact_algebra;
#endif
static __attribute__((noinline)) void show_answer(E f,char *out,int size,char **extra) {
    extern E cas_explicit620(E);
    if(
#ifndef FX9860G
       cas_compact_algebra ||
#endif
       (!contains_kind(f,ROOTSUM) && !contains_kind(f,ALG_ROOT) && !contains_kind(f,POLE_TRACE))) {
        render_text(f,out,size,extra);
        return;
    }
    /* The optional, larger form can exceed the remaining workspace or
       text capacity. Roll back the projection, never the stored answer.
       A key interrupt or a failed invariant must still abort the call. */
    int saved=mark(),mem=scratch_mark();
    jmp_buf here;
    if(setjmp(here)) {
        view_fail=NULL;
        if(!strcmp(error,"Cancelled") || !strcmp(error,"Work limit") ||
           !strcmp(error,"Invalid pool mark")) longjmp(escape,1);
        if(extra) { free(*extra); *extra=NULL; }
        cas_rewind(mem,saved);
        trim();
        render_text(f,out,size,extra);
        return;
    }
    view_fail=&here;
    E y=cas_explicit620(f);
    render_text(f==y?f:cas_case_view(y),out,size,extra);
    view_fail=NULL;
}
#endif
/* An interactive plot is a read-only calculation. Keep its expressions
   and rendering work buffers alive only until this frame is complete. */
static bool evaluate(const char *s,char *out,int size,void (*task)(void *),void *ctx,char **extra) {
    if(size<2 || !initialized) return false;
    *out=0;
#ifdef CAS_GIII
    budget=8000000;
    if(extra) *extra=NULL;
#else
    (void)extra;
    budget=1200000;
#endif
    peak=pinned;
    record_usage(); /* include pages held by variables from a prior call */
    scratch_limited=false;
#ifdef FX9860G
    top=(uintptr_t)&s;
#endif
    if(setjmp(escape)) {
#ifdef CAS_GIII
        if(extra) { free(*extra); *extra=NULL; }
#endif
        scratch_release(0);
        rewind_pool(pinned);
        trim();
        if(scratch_limited && !strcmp(error,"Risch unresolved")) error="Workspace limit";
        strncpy(out,error,size-1);
        out[size-1]=0;
        return false;
    }
    if(task) {
        task(ctx);
        scratch_release(0);
        rewind_pool(pinned);
        trim();
        return true;
    }
    if(strlen(s)>=CAS_INPUT) fail("Input too long");
    if(!strcmp(s,"clear()")) {
#ifdef CAS_GIII
        cas_clear_variables();
#else
        cas_clear();
#endif
        if(size>=3) strcpy(out,"OK");
        return true;
    }
    if(!capacity && !grow(false)) fail("No memory");
    int assignment=-1;
    E result=parse(s,&assignment);
    scratch_release(0);
    /* Free temporary algebra and input nodes before reserving result text.
       The old value of an assignment stays pinned until rendering succeeds. */
    if(used>pinned+PAGE) result=retain_expr(pinned,result);
    trim();
#ifdef CAS_GIII
    bool function=assignment>=VARIABLES;
    if(function) assignment-=VARIABLES;
    if(assignment>=0 && circular(assignment,result,function)) fail("Self reference");
    extern E cas_exact_cx629(E);
    extern E cas_scalar713(E);
    if(!function && result==cas_plain(result)) result=cas_scalar713(cas_exact_cx629(result));
    E answer=function?cas_function_body(result):result;
    show_answer(cas_case_view(cas_plain(answer)),out,size,extra);
#else
    render_expr(result,out,size);
#endif
#ifdef FX9860G
    /* A short expression or final formatting pass may have finished
       since the last periodic poll. This is the last rollback point. */
    check_cancel();
#endif
    scratch_release(0);
    if(assignment>=0) slots[assignment]=result;
#ifdef CAS_GIII
    /* No error path below this point. A failed parse, render or cancelled
       calculation keeps both Ans and any assignment target unchanged. */
    graph_drop(ANSWER_SLOT);
    if(assignment>=0) {
        graph_drop(assignment);
        uint32_t bit=1u<<assignment;
        if(function) function_slots|=bit;
        else function_slots&=~bit;
    }
    uint32_t update=(1u<<ANSWER_SLOT)|(assignment>=0?(1u<<assignment):0);
    precise_slots=cas_integral_digits?precise_slots|update:precise_slots&~update;
    slots[ANSWER_SLOT]=answer;
    collect(NULL);
#else
    if(assignment>=0) collect(NULL);
    else rewind_pool(pinned);
#endif
    trim();
    return true;
}
bool cas_eval(const char *s,char *out,int size) {
    return evaluate(s,out,size,NULL,NULL,NULL);
}
#ifdef CAS_GIII
bool cas_eval_text(const char *s,char *out,int size,char **extra) {
    return evaluate(s,out,size,NULL,NULL,extra);
}
bool cas_task(void (*task)(void *),void *ctx,char *out,int size) {
    return task && evaluate(NULL,out,size,task,ctx,NULL);
}

/* Build all new atoms before touching any destination. The plot contains
   pixels only between tasks, so compaction cannot invalidate a live E.
   Only the last value per destination is retained, even on a long trace. */
typedef struct { CasStores *set; const char *names; const double *value; } Store;
static void save_point(void *arg) {
    Store *p=arg;
    int index[3]={0};
    E values[3]={0};
    unsigned mask=0;
    for(int i=0;i<3;i++) if(p->names[i]) {
        char c=p->names[i];
        if(cas_letter_constant(c)) fail("Reserved e,i");
        if(c=='E' || c=='I') c+='a'-'A';
        int k=c-'a';
        if(k<0 || k>=VARIABLES) fail("Choose a letter");
        if(mask&(1u<<k)) fail("Use different names");
        if(!isfinite(p->value[i])) fail("No coordinate");
        mask|=1u<<k;
        index[i]=k;
        values[i]=real(p->value[i]);
    }
    if(!mask) return;
    for(int i=0;i<3;i++) if(values[i]) p->set->slot[index[i]]=values[i];
    collect(p->set->slot);
}
bool cas_store_point(CasStores *stores,const char names[3],const double xyz[3],char *err,int size) {
    Store action={stores,names,xyz};
    return stores && names && xyz && err && cas_task(save_point,&action,err,size);
}
void cas_store_commit(CasStores *stores) {
    bool any=false;
    for(int i=0;i<VARIABLES;i++) if(stores->slot[i]) {
        function_slots&=~(1u<<i);
        precise_slots&=~(1u<<i);
        graph_drop(i);
        slots[i]=stores->slot[i]; any=true;
    }
    if(any) { memset(stores,0,sizeof *stores); collect(NULL); trim(); }
}
#endif

#if defined(CAS_GIII) && defined(LUMA_SAVE)
#include "registers715.h"
#endif
