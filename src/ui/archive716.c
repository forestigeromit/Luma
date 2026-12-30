#include "archive716.h"
#include <gint/bfile.h>
#include <gint/gint.h>
#include <gint/hardware.h>
#include <gint/mmu.h>
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* GIII Fugue. A register snapshot publishes the end of the last record.
   An interrupted append can leave a tail, so never use EOF as the cursor.
   The file begins with the 8-byte signature. Each SH big-endian record:
     bytes | split | flags | payload | checksum | bytes
   Both directions take constant work to find the next payload. The CRC
   covers the physical start offset, the three fields and all payload bytes. */
static bool side;
void archive_alternates(bool enabled) { side=enabled; }
#define LOG_PATH (side?u"\\\\fls0\\LUMA.SD":u"\\\\fls0\\LUMA.LOG")
static const char tags[][9]={"LUMALOG1","LUMACVT1"};
#define signature tags[side?1:0]
typedef struct { int bytes,split,flags; } Header;
typedef struct { uint32_t crc; int bytes; } Footer;
typedef struct { int start,end; Header h; Footer f; } Record;
enum {
    BASE=8, FIXED=sizeof(Header)+sizeof(Footer),
    MIN_RECORD=FIXED+2, BLOCK=512
};
_Static_assert(FIXED==20,"Review archive representation");

static uint32_t update(uint32_t c,const void *data,int n) {
    const unsigned char *p=data;
    while(n-->0) {
        c^=*p++;
        for(int j=0;j<8;j++) c=(c>>1)^((0u-(c&1u))&0xedb88320u);
    }
    return c;
}
unsigned archive_tag(const void *p,int n) { return update(~0u,p,n); }
static uint32_t begin_crc(const Record *r) {
    return update(update(~0u,&r->start,4),&r->h,sizeof r->h);
}

/* All BFile operations run in the native OS world. No malloc there.
   BFile_Read may pad a read past EOF with zeros, so validate sizes first. */
static bool owned(int fd,int n) {
    uint32_t tag[2];
    return n>=BASE && BFile_Read(fd,tag,BASE,0)==BASE &&
           !memcmp(tag,signature,BASE);
}
static bool locate(int fd,int n,int anchor,bool older,Record *r) {
    if(anchor<0 || (anchor && anchor<BASE+MIN_RECORD) || anchor>n) return false;
    if(older) {
        if(!anchor || BFile_Read(fd,&r->f,sizeof r->f,anchor-sizeof r->f)!=sizeof r->f)
            return false;
        if(r->f.bytes<2 || r->f.bytes>anchor-BASE-FIXED) return false;
        r->start=anchor-FIXED-r->f.bytes;
    } else r->start=anchor?anchor:BASE;
    if(r->start>n-MIN_RECORD || (r->start!=BASE && r->start<BASE+MIN_RECORD))
        return false;
    if(BFile_Read(fd,&r->h,sizeof r->h,r->start)!=sizeof r->h ||
       r->h.split<1 || r->h.split>=r->h.bytes || r->h.bytes>n-r->start-FIXED)
        return false;
    r->end=r->start+FIXED+r->h.bytes;
    if(!older && BFile_Read(fd,&r->f,sizeof r->f,r->end-sizeof r->f)!=sizeof r->f)
        return false;
    return r->h.bytes==r->f.bytes;
}

/* Unlike LOG, SD has no journal cursor. A short write can leave a
   partial record at EOF. Retain every complete frame before that
   suffix. Never start inside an incomplete frame on the next save. */
static int cache_end(int fd,int n) {
    Record r;
    if(locate(fd,n,n,true,&r)) return n;
    int end=0;
    while(locate(fd,n,end,false,&r)) end=r.end;
    return end;
}

typedef struct {
    int end;
    Header h;
    const char *q,*a;
    ArchiveNext next;
    void *context;
} Append;
typedef struct {
    int fd,used;
    _Alignas(4) unsigned char buf[BLOCK];
} Writer;

/* One switch and one open/close for a whole batch. Merge small records
   across the block boundary. A large value already in RAM can be sent
   directly. Never give a flash address to BFile_Write. */
static bool flush(Writer *w) {
    if(w->used && BFile_Write(w->fd,w->buf,w->used)!=w->used) return false;
    w->used=0;
    return true;
}
static bool put(Writer *w,const void *data,int n) {
    if(n>=BLOCK && !mmu_is_rom(data))
        return flush(w) && BFile_Write(w->fd,data,n)==n;
    const unsigned char *p=data;
    while(n) {
        int k=BLOCK-w->used;
        if(k>n) k=n;
        memcpy(w->buf+w->used,p,k);
        n-=k; p+=k; w->used+=k;
        if(w->used==BLOCK && !flush(w)) return false;
    }
    return true;
}
int archive_next_end(int end,int size) {
    if((end && end<BASE+MIN_RECORD) || size<2) return -1;
    int start=end?end:BASE;
    if(start>INT_MAX-FIXED || size>INT_MAX-start-FIXED) return -1;
    return start+FIXED+size;
}
static bool next_record(Append *job) {
    job->q=NULL;
    job->h=(Header){0};
    return job->next(job->context,&job->q,&job->h.bytes,
                     &job->h.split,&job->h.flags);
}
static bool write_record(Writer *w,Append *job) {
    Header h=job->h;
    int end=archive_next_end(job->end,h.bytes);
    if(end<0 || !job->q || h.split<1 || h.split>=h.bytes) return false;
    Record r={.start=job->end?job->end:BASE,.h=h};
    int n=h.bytes-h.split;
    const char *a=job->a?job->a:job->q+h.split;
    r.f.bytes=h.bytes;
    r.f.crc=~update(update(begin_crc(&r),job->q,h.split),a,n);
    if(!put(w,&r.h,sizeof r.h) || !put(w,job->q,h.split) ||
       !put(w,a,n) || !put(w,&r.f,sizeof r.f)) return false;
    job->end=end;
    return true;
}
static int append_native(Append *job) {
    if(job->next && !next_record(job)) return 1;
    int fd=BFile_Open(LOG_PATH,BFile_ReadWrite);
    bool fresh=fd==BFile_EntryNotFound;
    if(fresh) {
        int zero=0;
        if(job->end || BFile_Create(LOG_PATH,BFile_File,&zero)<0) return 0;
        fd=BFile_Open(LOG_PATH,BFile_ReadWrite);
        if(fd<0) BFile_Remove(LOG_PATH);
    }
    if(fd<0) return 0;
    Writer w;
    w.fd=fd; w.used=0;
    bool ok=false;
    if(fresh) {
        if(!put(&w,signature,BASE)) goto out;
    } else {
        int n=BFile_Size(fd);
        Record previous;
        if(!owned(fd,n)) goto out;
        if(side) job->end=cache_end(fd,n);
        else if(job->end && !locate(fd,n,job->end,true,&previous)) goto out;
        if(BFile_Seek(fd,job->end?job->end:BASE)<0) goto out;
    }
    do {
        if(!write_record(&w,job)) goto out;
    } while(job->next && next_record(job));
    ok=flush(&w);
out:
    if(BFile_Close(fd)<0) ok=false;
    if(!ok && fresh) BFile_Remove(LOG_PATH);
    return ok;
}
static bool append(Append *job,int *new_end) {
    if(gint[HWFS]!=HWFS_FUGUE || !new_end ||
       !gint_world_switch(GINT_CALL(append_native,(void *)job))) return false;
    *new_end=job->end;
    return true;
}
bool archive_batch(int end,ArchiveNext next,void *context,int *new_end) {
    if(!next || (end && end<BASE+MIN_RECORD)) return false;
    Append job={.end=end,.next=next,.context=context};
    return append(&job,new_end);
}
bool archive_append_parts(int end,const char *q,int qlen,const char *a,int alen,
                          int flags,int *new_end) {
    if(!q || !a || qlen<1 || alen<1 || qlen>INT_MAX-alen ||
       archive_next_end(end,qlen+alen)<0) return false;
    Append job={.end=end,.q=q,.a=a,.h={qlen+alen,qlen,flags}};
    return append(&job,new_end);
}
bool archive_append(int end,const char *data,int size,int split,int flags,int *new_end) {
    if(!data || split<1 || split>=size || archive_next_end(end,size)<0) return false;
    Append job={.end=end,.q=data,.h={size,split,flags}};
    return append(&job,new_end);
}

typedef struct {
    Record r;
    int fd;
    _Alignas(4) unsigned char buf[BLOCK];
} Reader;
/* Read ordinary entries in one switch. Leave only a large record open
   for a direct second read after allocating its result in gint. For
   startup checks, stream a single record regardless of its size. */
static int read_native(Reader *s,int anchor,int older,int check) {
    int fd=BFile_Open(LOG_PATH,BFile_ReadOnly);
    if(fd<0) return 0;
    int n=BFile_Size(fd);
    bool ok=false;
    Record *r=&s->r;
    if(!owned(fd,n)) goto out;
    if(side) {
        /* Only a cold S-D reads this file. Walk headers in one OS
           call and read just the matching saved representation. */
        int pos=cache_end(fd,n);
        do {
            if(!locate(fd,n,pos,true,r)) goto out;
            pos=r->start;
        } while(r->h.flags!=anchor);
    } else if(!locate(fd,n,anchor,older,r)) goto out;
    if(!check && r->h.bytes>BLOCK) {
        s->fd=fd;
        return 1;
    }
    int left=r->h.bytes,off=r->start+sizeof r->h;
    uint32_t c=begin_crc(r);
    while(left) {
        int take=left>BLOCK?BLOCK:left;
        if(BFile_Read(fd,s->buf,take,off)!=take) goto out;
        c=update(c,s->buf,take);
        left-=take; off+=take;
    }
    ok=~c==r->f.crc;
out:
    return BFile_Close(fd)>=0 && ok;
}
static int read_large(Reader *s,char *buf) {
    int n=s->r.h.bytes,off=s->r.start+sizeof s->r.h;
    bool ok=buf && BFile_Read(s->fd,buf,n,off)==n;
    return BFile_Close(s->fd)>=0 && ok;
}
bool archive_read(int anchor,bool older,char **data,int *size,int *split,int *flags,int *other) {
    if(!data) return false;
    *data=NULL;
    if(gint[HWFS]!=HWFS_FUGUE || !size || !split || !flags || !other ||
       (older && !anchor)) return false;
    Reader s;
    if(!gint_world_switch(GINT_CALL(read_native,(void *)&s,anchor,(int)older,0)))
        return false;
    Record *r=&s.r;
    int n=r->h.bytes;
    char *p=malloc(n);
    if(n>BLOCK) {
        if(!gint_world_switch(GINT_CALL(read_large,(void *)&s,p)) ||
           ~update(begin_crc(r),p,n)!=r->f.crc) {
            free(p);
            return false;
        }
    } else {
        if(!p) return false;
        memcpy(p,s.buf,n);
    }
    *data=p; *size=n; *split=r->h.split; *flags=r->h.flags;
    *other=older?(r->start==BASE?0:r->start):r->end;
    return true;
}
bool archive_check(int end) {
    if(!end) return true;
    Reader s;
    return end>0 && gint[HWFS]==HWFS_FUGUE &&
           gint_world_switch(GINT_CALL(read_native,(void *)&s,end,1,1))!=0;
}
static int clear_native(void) {
    int fd=BFile_Open(LOG_PATH,BFile_ReadOnly);
    if(fd==BFile_EntryNotFound) return 1;
    if(fd<0) return 0;
    bool recognized=owned(fd,BFile_Size(fd));
    return BFile_Close(fd)>=0 && (recognized?BFile_Remove(LOG_PATH)>=0:side);
}
bool archive_clear(void) {
    return gint[HWFS]==HWFS_FUGUE && gint_world_switch(GINT_CALL(clear_native))!=0;
}
