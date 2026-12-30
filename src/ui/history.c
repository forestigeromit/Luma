#include "history.h"
#ifdef CAS_GIII
#include "../cas.h"
#endif
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#ifndef HISTORY_HOST
#include <gint/display.h>
#endif

/* One RAM window around the visible rows. Positions in the append-only
   file, rather than array indices, link the two ends to their neighbours. */
typedef struct Entry {
    struct Entry *older;
    char *text;
    int size,split;
#ifdef LUMA_SAVE
    /* A pending pair uses the reverse link for writes and scrolling.
       Once committed it only needs the two file positions. */
    union {
        struct { int start,end; };
        struct Entry *newer;
    };
    bool archived:1;
#endif
    bool approximate:1,attached:1;
#ifdef CAS_GIII
    uint8_t span,last;
    bool angle:1,precise:1,graph:1,packed:1;
#endif
} Entry;
static Entry *first;
#ifdef LUMA_SAVE
#include "journal715.h"
#include "archive716.h"
static int tail,base=1;
static bool disk_error,locked,dirty,readonly,dropped,computing;
static Entry *pending; /* Oldest unsaved entry. */
static int queued;
static bool stage(void);
#endif
#ifndef HISTORY_HOST
static int edge;
static int span(Entry *it);
/* The preview above the live line is immutable across keystrokes. */
static struct {
    int end,height;
    /* A selected row bypasses the preview cache. Share its storage
       with the horizontal offsets of all bands touching the screen. */
    union {
        uint32_t pixels[51*4];
        struct { int id,x; } columns[8];
    };
} preview;
#endif

#ifdef CAS_GIII
/* Long elementary answers contain repeated radical arguments. Store
   ASCII literals and (length, backward distance) references. A bounded
   hash table gives one candidate per position, with no quadratic scan.
   Two identical passes size and write the entry without a staging buffer.
   Only the printed answer is packed. Copying or viewing never executes it. */
enum { PACK_MAX=16384 };
static size_t pack(char *output,const char *text,size_t n) {
    uint16_t recent[256]={0};
    unsigned char *dst=(unsigned char *)output;
    const unsigned char *src=(const unsigned char *)text;
    size_t j=2;
    if(dst) { dst[0]=(unsigned char)n; dst[1]=(unsigned char)(n>>8); }
    for(size_t i=0;i<n;) {
        if(src[i]>=128) return 0;
        unsigned len=0,back=0;
        if(i+3<n) {
            unsigned key=(src[i]*67u+src[i+1]*17u+src[i+2]*5u+src[i+3])&255;
            unsigned old=recent[key];
            recent[key]=i+1;
            if(old) {
                back=(unsigned)(i+1-old);
                while(len<131 && i+len<n && src[i+len]==src[i+len-back]) len++;
            }
        }
        if(len>=4) {
            if(dst) {
                dst[j]=(unsigned char)(128+len-4);
                dst[j+1]=(unsigned char)back;
                dst[j+2]=(unsigned char)(back>>8);
            }
            j+=3; i+=len;
        } else {
            if(dst) dst[j]=src[i];
            j++; i++;
        }
        if(j>=n) return 0;
    }
    return j;
}

static char *restore(const Entry *it) {
    const unsigned char *s=(const unsigned char *)(it->text+it->split);
    size_t end=it->size-it->split;
    if(end<3) return NULL;
    unsigned n=s[0]+256u*s[1];
    if(!n || n>PACK_MAX) return NULL;
    char *out=malloc(n+1);
    if(!out) return NULL;
    unsigned j=0;
    for(size_t i=2;i<end;) {
        unsigned code=s[i++];
        if(j>=n) goto error;
        if(code<128) { out[j++]=(char)code; continue; }
        unsigned len=code-128+4;
        if(i+2>end || len>n-j) goto error;
        unsigned back=s[i]+256u*s[i+1]; i+=2;
        if(!back || back>j) goto error;
        for(unsigned k=0;k<len;k++,j++) out[j]=out[j-back];
    }
    if(j==n) { out[n]=0; return out; }
error:
    free(out);
    return NULL;
}

/* A single disposable register for the browsed answer. Repeated S-D
   uses the same two buffers. No history node or Ans is replaced. */
static struct {
    const Entry *owner,*source;
    char *text,*plain;
    bool decimal,shown,borrowed;
    int x,y; /* Saved offset of the other representation. */
} view;
void history_end_view(void) {
    if(!view.borrowed) free(view.text);
    free(view.plain);
    memset(&view,0,sizeof view);
}
static bool changed(const Entry *it) {
    return view.shown && view.owner==it;
}
#endif
static const char *answer(const Entry *it) {
#ifdef CAS_GIII
    if(changed(it)) return view.text;
    if(it->packed) {
        if(view.source!=it) {
            free(view.plain);
            view.plain=restore(it);
            view.source=view.plain?it:NULL;
        }
        return view.plain;
    }
#endif
    return it->text+it->split;
}


#ifdef LUMA_SAVE
/* Pending conversions alone get a node. An archived row is identified
   by its offset and a checksum of the original pair. No unconverted
   row pays for a pointer. Never write here while the user is typing. */
typedef struct Converted {
    struct Converted *next;
    const Entry *pending;
    int end,length;
    unsigned tag;
    char value[]; /* decimal flag and terminated expression */
} Converted;
static Converted *alternates;
static int flags(const Entry *e);
static unsigned key_tag(const Entry *it) {
    return archive_tag(it->text,it->size) ^ flags(it);
}
static void forget(void) {
    while(alternates) {
        Converted *s=alternates;
        alternates=s->next;
        free(s);
    }
}
static Converted *find_alt(const Entry *it) {
    for(Converted *s=alternates;s;s=s->next)
        if(it->archived?s->end==it->end:s->pending==it) return s;
    return NULL;
}
static void remember_alt(const Entry *it,const char *text,bool decimal) {
    if(!it || it->graph || !text || find_alt(it)) return;
    int n=strlen(text)+1;
    Converted *s=malloc(sizeof *s+n+1);
    if(!s) { disk_error=true;return; }
    s->next=alternates;
    s->pending=it->archived?NULL:it;
    s->end=it->archived?it->end:0;
    s->length=5+n;
    s->tag=key_tag(it);
    s->value[0]=decimal;
    memcpy(s->value+1,text,n);
    alternates=s;
    dirty=true;
}
void history_alternate(const char *text,bool decimal) {
    remember_alt(first,text,decimal);
}
static bool next_alt(void *ctx,const char **data,int *n,int *split,int *f) {
    Converted **pos=ctx,*s=*pos;
    if(!s) return false;
    *data=(const char *)&s->tag; *n=s->length; *split=5; *f=s->end;
    *pos=s->next;
    return true;
}
static bool save_alt(void) {
    if(!alternates) return true;
    int end;
    Converted *s=alternates;
    archive_alternates(true);
    bool ok=archive_batch(0,next_alt,&s,&end);
    archive_alternates(false);
    if(ok) forget();
    return ok;
}
#endif
static void dispose(Entry *e) {
#ifdef CAS_GIII
    if(view.owner==e || view.source==e) history_end_view();
#endif
    if(!e->attached) free(e->text);
    free(e);
}
static void discard(Entry **link) {
    while(*link) {
        Entry *it=*link;
        *link=it->older;
        dispose(it);
    }
}
#ifdef LUMA_SAVE
/* A row with end==0 has no on-disk copy. It must never be discarded
   just because the user scrolled it out of view. Reattach the pending
   prefix when returning to the live editor. */
static void reset_window(void) {
    while(first && !first->archived) first=first->older;
    discard(&first);
    base=1;
    for(Entry *e=pending;e;e=e->newer) { e->older=first; first=e; }
}
static void trim_older(Entry *keep) {
    if(!keep->archived) keep=pending;
    if(keep->older && keep->older->size<1024) keep=keep->older;
    discard(&keep->older);
}
#endif
void history_clear(void) {
#ifdef CAS_GIII
    history_end_view();
#endif
#ifdef LUMA_SAVE
    forget();
    reset_window(); pending=NULL; queued=0;
#endif
    discard(&first);
#ifdef LUMA_SAVE
    base=1;
#endif
#ifndef HISTORY_HOST
    preview.height=edge=0;
#endif
}
static int lines(Entry *e) {
#ifdef CAS_GIII
    if(e->packed) return 2;
#endif
    return e->text[e->split]?2:1;
}
static void attributes(Entry *e,int f) {
    e->approximate=f&1;
#ifdef CAS_GIII
    e->angle=(f&2)!=0; e->precise=(f&4)!=0;
    e->graph=(f&8)!=0; e->packed=(f&16)!=0;
    e->span=e->last=0;
#endif
}
#ifdef LUMA_SAVE
static int flags(const Entry *e) {
    return e->approximate | e->angle<<1 | e->precise<<2 | e->graph<<3 | e->packed<<4;
}
static bool valid_text(const char *s,int n) {
    if(n<1 || s[n-1]) return false;
    for(int i=0;i<n-1;i++) if((unsigned char)s[i]<32 || (unsigned char)s[i]>126) return false;
    return true;
}

static char *cached(const Entry *it,bool *decimal) {
    Converted *s=find_alt(it);
    if(s) {
        int n=s->length-5;
        char *out=malloc(n);
        if(out) { *decimal=s->value[0];memcpy(out,s->value+1,n); }
        return out;
    }
    if(!it->archived) return NULL;
    int n,q,f,other;
    char *p=NULL;
    archive_alternates(true);
    bool ok=archive_read(it->end,true,&p,&n,&q,&f,&other);
    archive_alternates(false);
    if(!ok) return NULL;
    unsigned tag=key_tag(it);
    if(n>=7 && q==5 && f==it->end && (unsigned char)p[4]<2 &&
       valid_text(p+5,n-5) && !memcmp(p,&tag,sizeof tag)) {
        *decimal=p[4];
        return memmove(p,p+5,n-5);
    }
    free(p);
    return NULL;
}
static bool validate(Entry *e,int f) {
    int q=e->split,n=e->size;
    if(q<2 || q>=n || (f&~31) || !valid_text(e->text,q)) return false;
    attributes(e,f);
    if(!e->packed) return valid_text(e->text+q,n-q) && (e->graph || q+1<n);
    char *tmp=restore(e);
    if(!tmp) return false;
    const unsigned char *v=(const unsigned char *)(e->text+q);
    bool ok=valid_text(tmp,v[0]+256*v[1]+1);
    free(tmp);
    return ok;
}
static Entry *read_at(int at,bool older) {
    if((older && !at) || (!older && at>=tail)) return NULL;
    Entry *it=calloc(1,sizeof *it);
    int f,other;
    if(!it || !archive_read(at,older,&it->text,&it->size,&it->split,&f,&other) ||
       (older?(other<0 || other>=at):(other<=at || other>tail)) || !validate(it,f)) {
        if(it) dispose(it);
        disk_error=true;
        return NULL;
    }
    it->archived=true;
    it->start=older?other:at; it->end=older?at:other;
    return it;
}
static void head(void) {
    if(base>1) reset_window();
    if(!first && tail) first=read_at(tail,true);
}
#endif
static Entry *previous(Entry *it) {
#ifdef LUMA_SAVE
    if(!it->older) {
        int start=it->archived?it->start:it==pending?tail:0;
        if(start) it->older=read_at(start,true);
    }
#endif
    return it->older;
}
#ifdef LUMA_SAVE
bool history_readonly(void) { return readonly; }
bool history_dropped(void) { return dropped; }
void history_computing(bool active) { computing=active; }
/* Only reclaim from the live editor. No IO here, including when called
   on a deep CAS stack. Release reloadable rows before pending data. */
static bool reclaim(void) {
    if(base!=1) return false;
    Entry **saved=pending?&pending->older:&first;
    if(*saved) { discard(saved); return true; }
    if(alternates) {
        /* A saved original can still have a pending alternate. Discard
           the oldest regenerable value only under real memory pressure. */
        Converted **at=&alternates;
        while((*at)->next) at=&(*at)->next;
        free(*at); *at=NULL;
        dropped=true;
        return true;
    }
    if(!pending) return false;
    Entry *e=pending;
    pending=e->newer;
    if(pending) pending->older=NULL;
    else first=NULL;
    queued-=sizeof(Entry)+e->size;
    dispose(e);
    dropped=true;
#ifndef HISTORY_HOST
    preview.height=0;
#endif
    return true;
}
bool history_relieve(void) { return computing && reclaim(); }
/* Ask the allocator for real contiguous space. Neither a row count
   nor the nominal size of one arena tells us what the OS has left. */
static bool breathing_room(void) {
    void *p=malloc(6144);
    if(!p) return false;
    free(p);
    return true;
}
void history_block(void) {
    while(!breathing_room()) {
        if(!reclaim()) { readonly=true; break; }
    }
}
#endif
static bool record(const char *q,const char *a,bool approx,bool graph) {
    int n=strlen(q)+1,m=strlen(a)+1,f=approx;
#ifdef CAS_GIII
    f|=cas_degrees()<<1 | (!!cas_integral_digits)<<2 | graph<<3;
    history_end_view();
    if(m>256 && m<=PACK_MAX+1 && (strchr(a,'(') || strchr(a,'['))) {
        size_t k=pack(NULL,a,m-1);
        if(k && k+16<(size_t)m) { m=k; f|=16; }
    }
#else
    (void)graph;
#endif
#ifdef LUMA_SAVE
    dirty=true;
    if(base!=1) reset_window();
retry:
#endif
    ;
    Entry *it=malloc(sizeof *it+n+m);
    if(it) {
        *it=(Entry){.split=n,.size=n+m,.text=(char *)(it+1),.attached=true};
        attributes(it,f);
        memcpy(it->text,q,n);
#ifdef CAS_GIII
        if(it->packed) pack(it->text+n,a,strlen(a));
        else
#endif
            memcpy(it->text+n,a,m);
    }
#ifdef LUMA_SAVE
    if(!it) {
        if(reclaim()) goto retry;
        dropped=readonly=true;
        return false;
    }
    it->newer=NULL;
    if(!pending) pending=it;
    else first->newer=it;
    queued+=sizeof(Entry)+it->size;
#else
    if(!it) return false;
#endif
    if(it) { it->older=first; first=it; }
#ifdef LUMA_SAVE
    while(!breathing_room()) {
        /* Keep the latest answer available for saving and browsing. */
        if((!alternates && pending==first && !pending->older) || !reclaim()) {
            readonly=true;
            break;
        }
    }
#endif
    return true;
}
bool history_push(const char *q,const char *a,bool approx) {
    return record(q,a,approx,false);
}
/* Row 1 is the newest answer, except for a Draw command without one. */
static Entry *entry(int row,int *active) {
    if(row<=0) return NULL;
#ifdef LUMA_SAVE
    if(!first) head();
    while(first && row<base) {
        Entry *it=!first->archived?first->newer:
                  first->end==tail?pending:read_at(first->end,false);
        if(!it) return NULL;
        it->older=first; first=it;
        base-=lines(it);
#ifndef HISTORY_HOST
        edge+=span(it);
#endif
    }
    row-=base-1;
#endif
    for(Entry *it=first;it;it=previous(it)) {
        int k=lines(it);
        if(row<=k) {
            if(active) *active=k==1?2:row;
            return it;
        }
        row-=k;
    }
    return NULL;
}
#ifdef CAS_GIII
bool history_has(int row) {
#ifdef LUMA_SAVE
    if(row==1) return first || tail;
#endif
    return entry(row,NULL)!=NULL;
}
bool history_toggle(int row,Scroll *pan) {
    int active;
    Entry *it=entry(row,&active);
    if(!it || active!=1 || it->graph) return false;
    if(view.owner!=it) {
        history_end_view();
#ifdef LUMA_SAVE
        view.text=cached(it,&view.decimal);
        if(!view.text)
#endif
        {
            const char *saved=answer(it);
            if(!saved) return false;
            view.text=cas_history_view(it->text,saved,it->angle,it->precise,&view.decimal);
            if(!view.text) return false;
#ifdef LUMA_SAVE
            remember_alt(it,view.text,view.decimal);
#endif
        }
        view.owner=it;
    }
#ifndef HISTORY_HOST
    int before=span(it);
#endif
    if(pan) {
        int x=pan->x,y=pan->y;
        pan->x=view.x; pan->y=view.y;
        view.x=x; view.y=y;
    }
    view.shown=!view.shown;
#ifndef HISTORY_HOST
    edge+=span(it)-before;
#endif
    return true;
}
bool history_graph(const char *question,const char *result) {
    return record(question,result,false,true);
}
#endif
const char *history_get(int row) {
    int active;
    Entry *it=entry(row,&active);
    return it?(active==1?answer(it):it->text):NULL;
}

#ifdef LUMA_SAVE
/* H2 stores the last committed boundary plus the precise calculator
   state. The journal never serializes the history window. */
static bool checkpoint(int end) {
    uint8_t h[]={'H',2,end>>24,end>>16,end>>8,end};
    return journal_write(h,sizeof h) && cas_save_registers();
}
static bool snapshot(void) { return checkpoint(tail); }
static bool empty_history(void) { return checkpoint(0); }

/* H1 was bounded. These checks describe only the 7.15 input format. */
static bool decode_old(void) {
    uint8_t n;
    if(!journal_read(&n,1) || n>32) return false;
    Entry **link=&first;
    int total=0;
    for(int i=0;i<n;i++) {
        uint8_t f[5];
        if(!journal_read(f,sizeof f)) goto bad;
        int size=f[0]*256+f[1];
        total+=size;
        if(size<3 || total>4096) goto bad;
        Entry *e=calloc(1,sizeof *e);
        if(!e) goto bad;
        *link=e; link=&e->older;
        e->size=size; e->split=f[2]*256+f[3];
        e->text=malloc(size);
        if(!e->text || !journal_read(e->text,size) || !validate(e,f[4])) goto bad;
    }
    if(!cas_load_registers()) goto bad;
    Entry *newer=NULL;
    for(Entry *it=first;it;it=it->older) {
        it->newer=newer; newer=it;
        queued+=sizeof(Entry)+it->size;
    }
    pending=newer; dirty=true;
    return true;
bad:
    discard(&first);
    return false;
}
static bool decode(void) {
    uint8_t h[4];
    if(!journal_read(h,2) || h[0]!='H') return false;
    if(h[1]==1) return decode_old();
    if(h[1]!=2 || !journal_read(h,4) || h[0]>=128) return false;
    int end=(h[0]<<24)|(h[1]<<16)|(h[2]<<8)|h[3];
    if(!archive_check(end) || !cas_load_registers()) return false;
    tail=end;
    return true;
}
/* This iterator executes in the OS world. It must not allocate or
   invoke any gint services. The archive owns the buffered file handle. */
static bool next_record(void *context,const char **data,int *size,int *split,int *f) {
    Entry **cursor=context,*it=*cursor;
    if(!it) return false;
    *data=it->text; *size=it->size; *split=it->split; *f=flags(it);
    *cursor=it->newer;
    return true;
}
static bool stage(void) {
    if(locked) return false;
    if(!pending) return true;
    Entry *cursor=pending;
    int end;
    if(!archive_batch(tail,next_record,&cursor,&end)) return false;
    /* Assign offsets only after the last write succeeds. The detached
       newer prefix is now recoverable on disk and may be released. */
    bool detached=first && first->archived;
    while(pending) {
        Entry *it=pending; pending=it->newer;
        Converted *alt=find_alt(it);
        it->archived=true;
        it->start=tail;
        it->end=tail=archive_next_end(tail,it->size);
        if(alt) { alt->end=tail; alt->pending=NULL; }
        if(detached) dispose(it);
        else if(it==first) detached=true;
    }
    queued=0;
#ifndef HISTORY_HOST
    preview.height=0;
#endif
    if(first) trim_older(first);
    return tail==end;
}
bool history_io_error(void) { return disk_error; }
void history_dirty(void) { dirty=true; }
void history_variables_cleared(void) {
    /* Do not evict any history to unlock the editor. */
    dirty=true;
    if(readonly && breathing_room()) readonly=false;
}
static bool alt_failure;
bool history_conversion_error(void) { return alt_failure; }
bool history_save(void) {
    alt_failure=false;
    if(!dirty) return !locked;
    if(locked || (pending && !journal_prepare(snapshot)) ||
       !stage() || !journal_save(snapshot,false) || (alt_failure=!save_alt())) {
        disk_error=true;
        return false;
    }
    dirty=disk_error=false;
    return true;
}
bool history_start(void) {
    int state=journal_load(decode);
    locked=disk_error=state<0;
    if(!state) { dirty=true; return history_save(); }
    return !locked;
}
bool history_erase(void) {
    if(!journal_save(empty_history,true)) { disk_error=true; return false; }
    history_clear();
    tail=0; locked=dirty=readonly=dropped=false;
    archive_alternates(true);
    bool ok=archive_clear();
    archive_alternates(false);
    disk_error=!archive_clear() || !ok;
    return !disk_error;
}
#endif

#ifndef HISTORY_HOST
/* Distances are measured up from the bottom edge of the newest
   loaded record. A row has one extent, regardless of selection. */
static int extent(Entry *it,int *last) {
    int h;
    if(changed(it)) return math_span(it->text,view.text,last);
    if(it->span) { *last=it->last; return it->span; }
    char *tmp=it->packed?restore(it):NULL;
    if(it->packed && !tmp) { *last=12; return 25; }
    h=math_span(it->text,tmp?tmp:it->text+it->split,last);
    free(tmp);
    /* Cache the common case in two existing bytes, never saturate
       a tall matrix or a multi-page integer at a screen height. */
    if(h<=255) { it->span=h; it->last=*last; }
    return h;
}
static int span(Entry *it) { int last; return extent(it,&last); }
int history_space(int skip,int room) {
    int h=0;
    if(room<=0) return 0;
    head();
    for(Entry *it=skip && first?previous(first):first;it;it=previous(it)) {
        h+=span(it);
        if(h>=room) return room;
    }
    return h;
}
int history_offset(int row) {
    int k=row%8;
    return preview.columns[k].id==row?preview.columns[k].x:0;
}
static void remember_offset(int row,int x) {
    int k=row%8;
    preview.columns[k].id=row; preview.columns[k].x=x;
}
void history_begin_view(char *alternate,bool decimal,int x) {
    preview.height=0;
    memset(preview.columns,0,sizeof preview.columns);
    if(x) { remember_offset(1,x); remember_offset(2,x); }
    if(!alternate) return;
    /* The live result already determined the viewport and owns the
       conversion. Do not replay a calculation or adjust the height. */
    history_end_view();
    view.owner=entry(1,NULL);
    view.shown=view.borrowed=true;
    view.decimal=decimal;
    view.text=alternate;
}
static void pair(Entry *it,int active,int top,int h,Scroll *pan,int row) {
    char *tmp=NULL;
    const char *s=it->packed && !active && !changed(it)?
                  (tmp=restore(it)):answer(it);
    math_history(it->text,s?s:"",changed(it)?view.decimal:it->approximate,
                 active,top,h,pan,row?history_offset(row+lines(it)-1):0,
                 row?history_offset(row):0);
    free(tmp);
}
/* Only the viewport moves. If the selected band is already in view
   do not recenter it. Tall selections enter at the nearest edge. */
int history_draw(int selected,Scroll *pan,int skip,int space,int live) {
    int active=0;
    Entry *focus=entry(selected,&active);
    int bottom=space;
    if(!focus) {
        head();
        edge=live;
    } else {
        int newer=0;
        for(Entry *it=first;it!=focus;it=it->older) newer+=span(it);
        int last,h=extent(focus,&last);
        int start=newer+(active==1?last:h);
        int height=active==1?last:h-last;
        if(base==1 && first==focus && h<=64 && !previous(focus)) edge=h;
        int top=edge-start;
        pan->max_y=height>64?height-64:0;
        if(pan->max_y) {
            if(pan->y<0) pan->y=-top;
            if(pan->y<0) pan->y=0;
            if(pan->y>pan->max_y) pan->y=pan->max_y;
            edge=start-pan->y;
        } else {
            pan->y=0;
            if(top<0) edge=start;
            else if(top+height>64) edge=start+64-height;
        }
        /* Earlier rows can get shorter after an S-D conversion. */
        int total=newer;
        for(Entry *p=focus;p && total<edge;p=previous(p)) {
            total+=span(p);
            if(total>=edge) break;
        }
        if(edge>total) edge=total;
        while(edge<64 && base>1 && entry(base-1,NULL)) { }
        while(first!=focus && edge-span(first)>=64) {
            Entry *e=first;
            base+=lines(e); edge-=span(e);
            first=e->older; e->older=NULL; if(e->archived) dispose(e);
        }
        bottom=edge;
    }
    Entry *start=skip && first?first->older:first;
    bool cache=!focus && start && space>0 && space<=51;
    int id=cache?(start->archived?start->end:-queued+(skip?first->size+(int)sizeof(Entry):0)):0;
    if(cache && preview.end==id && preview.height>=space) {
        int skip_rows=preview.height-space;
        /* A cut immediately before a complete record (possibly keeping
           the preceding rule) cannot split a pinned label or pan arrow.
           Inside a page-high answer, only the sign needs repositioning
           when the right margin is clear. Otherwise lay it out afresh. */
        int h=start->span;
        bool whole=!skip_rows || (h && (space==h || space==h+1));
        bool tall=start->last>=66;
        if(!whole && tall) for(int i=0;i<preview.height-1;i++)
            if(preview.pixels[4*i+3]&1u) { tall=false; break; }
        if(whole || tall) {
            memcpy(gint_vram,preview.pixels+4*skip_rows,space*16);
            if(!whole) math_repin(space,start->approximate);
            return edge;
        }
    }
    Entry *last=skip?first:NULL;
    int row=base;
    for(Entry *it=start;it && bottom>0;) {
        int h=span(it),top=bottom-h;
        if(top<64) {
            pair(it,it==focus?active:0,top,h,it==focus?pan:NULL,focus?row:0);
            if(it==focus) remember_offset(selected,pan->x);
            math_rule(bottom-1);
        }
        bottom=top; last=it;
        if(focus) row+=lines(it);
        if(bottom<=0) break;
        it=previous(it);
    }
    if(cache) {
        preview.height=space; preview.end=id;
        memcpy(preview.pixels,gint_vram,space*16);
    }
    if(last || first) trim_older(last?last:first);
    return base>1?64:edge;
}
#endif
