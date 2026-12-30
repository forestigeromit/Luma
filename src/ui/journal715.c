#include "journal715.h"
#include <gint/bfile.h>
#include <gint/gint.h>
#include <gint/hardware.h>
#include <limits.h>
#include <stdint.h>
#include <string.h>

/* GIII/Fugue. The active generation is never overwritten. All integers
   are SH big-endian. The trailer contains the payload size and the CRC
   of signature, generation, payload and any padding. Plain frames are
   identical to 7.15. A flagged size permits checked zero padding before
   the trailer when reusing a slightly longer file. Only a deliberate
   purge may scrub a whole small file to avoid a fresh allocation.
   Fugue has no truncate syscall on GIII. */
enum { ABSENT=-1, BLOCKED=-2, HEADER=12, TRAILER=8, BLOCK=512, PAD=16 };
#define PADDED UINT32_C(0x80000000)
static const uint8_t zeros[PAD];
static const char magic[8]="LUMAHIS1";
static const uint16_t *path(int i) {
    return i ? u"\\\\fls0\\LUMA1.HIS" : u"\\\\fls0\\LUMA0.HIS";
}
typedef struct { int size; uint32_t generation; } File;
static File known[2];
static int current=-1;
static bool initialized;

/* Only live during save/load. BFile_Write must receive RAM, even if
   the application's input was a literal or a constant in add-in ROM. */
typedef struct {
    int id, fd, pos, used, left;
    uint32_t crc;
    bool saving, failed, done;
    _Alignas(4) unsigned char block[BLOCK];
} Stream;
static Stream *io;

/* Native OS routines. No application callbacks or heap work here.
   A descriptor of zero is valid. Never remove an unrecognized file. */
static File header(int fd) {
    int n=BFile_Size(fd);
    uint32_t h[3];
    if(n>=HEADER && BFile_Read(fd,h,HEADER,0)==HEADER &&
       !memcmp(h,magic,sizeof magic)) return (File){n,h[2]};
    return (File){BLOCKED,0};
}
static File inspect(int id) {
    int fd=BFile_Open(path(id),BFile_ReadOnly);
    if(fd<0) return (File){fd==BFile_EntryNotFound?ABSENT:BLOCKED,0};
    File f=header(fd);
    if(BFile_Close(fd)<0) f.size=BLOCKED;
    return f;
}
static int scan(void) {
    for(int i=0;i<2;i++) known[i]=inspect(i);
    return 0;
}
static bool matches(int id,File f) {
    return f.size!=BLOCKED && f.size==known[id].size &&
           f.generation==known[id].generation;
}
static int discard(int id) {
    if(!matches(id,inspect(id))) return 0;
    if(known[id].size>=0 && BFile_Remove(path(id))<0) return 0;
    known[id]=(File){ABSENT,0};
    return 1;
}
static int open_target(void) {
    int id=io->id;
    if(current>=0 && !matches(current,inspect(current))) return -1;
    if(known[id].size>=0) {
        if(known[id].size<=io->used) {
            /* Verify and rewind the same handle. Do not reopen it, and
               do not depend on the missing GIII BFile_GetPos syscall. */
            int fd=BFile_Open(path(id),BFile_ReadWrite);
            if(fd<0) return -1;
            if(matches(id,header(fd)) && BFile_Seek(fd,0)>=0) return fd;
            BFile_Close(fd);
            return -1;
        }
        if(!discard(id)) return -1;
    }
    /* Create is exclusive. If a previously absent path is now occupied
       by another file it must be left untouched. */
    int size=0;
    if(BFile_Create(path(id),BFile_File,&size)<0) return -1;
    int fd=BFile_Open(path(id),BFile_WriteOnly);
    if(fd<0 && BFile_Remove(path(id))<0) known[id].size=BLOCKED;
    return fd;
}
static int finish_write(int commit) {
    int ok=BFile_Close(io->fd)>=0 && commit;
    io->fd=-1;
    if(!ok) {
        int status=BFile_Remove(path(io->id))<0?BLOCKED:ABSENT;
        known[io->id]=(File){status,0};
    }
    return ok;
}
static int flush_block(int last) {
    if(io->fd<0) {
        io->fd=open_target();
        if(io->fd<0) return 0;
    }
    int ok=BFile_Write(io->fd,io->block,io->pos)==io->pos;
    /* Most register snapshots need only this one OS switch. */
    return last || !ok ? finish_write(ok) : 1;
}
static void checksum(const unsigned char *p,int n) {
    uint32_t c=io->crc;
    while(n-->0) {
        c^=*p++;
        for(int i=0;i<8;i++) c=(c>>1)^((0u-(c&1u))&0xedb88320u);
    }
    io->crc=c;
}

static bool flush(int last) {
    if(!gint_world_switch(GINT_CALL(flush_block,last))) {
        io->failed=true;
        return false;
    }
    io->pos=0;
    return true;
}
bool journal_write(const void *data,int n) {
    if(!io || !io->saving || io->failed) return false;
    if(n<0 || n>INT_MAX-io->used || (n && !data)) {
        io->failed=true;
        return false;
    }
    const unsigned char *src=data;
    checksum(src,n);
    io->used+=n;
    while(n>0) {
        /* Keep an exact final block for flush(1), including its close. */
        if(io->pos==BLOCK && !flush(0)) return false;
        int take=BLOCK-io->pos;
        if(take>n) take=n;
        memcpy(io->block+io->pos,src,take);
        src+=take; n-=take; io->pos+=take;
    }
    return true;
}

bool journal_save(bool (*encode)(void),bool purge) {
    if(!initialized || io || !encode) return false;
    int id=current>=0 ? 1-current : known[0].size==ABSENT ? 0 :
           known[1].size==ABSENT ? 1 : known[0].size==BLOCKED;
    /* With no decodable copy, never silently replace an existing file.
       An explicit clear can replace a recognized damaged snapshot. */
    if(known[id].size==BLOCKED ||
       (current<0 && known[id].size!=ABSENT && !purge)) return false;
    uint32_t gen=current<0 ? 1 : known[current].generation+1;
    Stream s={.id=id,.fd=-1,.saving=true,.crc=~0u};
    io=&s;
    bool ok=journal_write(magic,sizeof magic) && journal_write(&gen,4) &&
            encode() && !s.failed && s.used<=INT_MAX-TRAILER;
    if(ok) {
        uint32_t count=s.used-HEADER;
        if(known[id].size<=BLOCK && known[id].size>s.used+TRAILER) {
            int gap=known[id].size-s.used-TRAILER;
            if(gap<=PAD || purge) {
                count|=PADDED;
                while(gap && ok) {
                    int take=gap>PAD?PAD:gap;
                    ok=journal_write(zeros,take);
                    gap-=take;
                }
            }
        }
        uint32_t end[2]={count,~s.crc};
        ok=ok && journal_write(end,sizeof end) && flush(1);
    }
    if(s.fd>=0) gint_world_switch(GINT_CALL(finish_write,0));
    io=NULL;
    if(!ok) return false;
    current=id;
    known[id]=(File){s.used,gen};
    if(purge && known[1-id].size>=0)
        return gint_world_switch(GINT_CALL(discard,1-id))!=0;
    return true;
}

bool journal_prepare(bool (*encode)(void)) {
    int previous=current;
    if(!journal_save(encode,false)) return false;
    /* The archive can run out of space. Even then this copy contains
       the new variables and Ans plus a valid, older log boundary. */
    if(previous>=0) current=previous;
    return true;
}

/* Fugue may return zeros past EOF. Bound reads by the size seen at
   open. Fetch the trailer with the payload and close the descriptor
   as soon as the last block is in RAM, before invoking any decoder. */
static int read_block(void) {
    if(io->fd<0) {
        int fd=BFile_Open(path(io->id),BFile_ReadOnly);
        if(fd<0) return 0;
        io->fd=fd;
        if(BFile_Size(fd)!=io->left) return 0;
    }
    int n=io->left>BLOCK?BLOCK:io->left;
    if(BFile_Read(io->fd,io->block,n,-1)!=n) return 0;
    io->pos=0;
    io->used=n;
    if(n!=io->left) return 1;
    int rc=BFile_Close(io->fd);
    io->fd=-1;
    return rc>=0;
}
static bool consume(void *data,int n) {
    unsigned char *dst=data;
    while(n>0) {
        if(io->pos==io->used && !gint_world_switch(GINT_CALL(read_block))) {
            io->failed=true;
            return false;
        }
        int take=io->used-io->pos;
        if(take>n) take=n;
        memcpy(dst,io->block+io->pos,take);
        checksum(io->block+io->pos,take);
        io->pos+=take; io->left-=take;
        dst+=take; n-=take;
    }
    return true;
}
bool journal_read(void *data,int n) {
    if(!io || io->saving || io->done || io->failed) return false;
    if(n<0 || n>io->left-TRAILER || (n && !data)) {
        io->failed=true;
        return false;
    }
    return consume(data,n);
}
bool journal_end(void) {
    if(!io || io->saving || io->failed) return false;
    if(io->done) return true;
    int gap=io->left-TRAILER;
    uint32_t count=known[io->id].size-io->left-HEADER;
    if(gap) {
        uint8_t padding[PAD];
        if(gap<0 || known[io->id].size>BLOCK) goto bad;
        while(gap) {
            int take=gap>PAD?PAD:gap;
            if(!consume(padding,take) || memcmp(padding,zeros,take)) goto bad;
            gap-=take;
        }
        count|=PADDED;
    }
    uint32_t end[2],crc=~io->crc;
    if(!consume(end,TRAILER) || end[0]!=count || end[1]!=crc) goto bad;
    io->done=true;
    return true;
bad:
    io->failed=true;
    return false;
}
static bool try_read(int id,bool (*decode)(void)) {
    if(known[id].size<HEADER+TRAILER) return false;
    Stream s={.id=id,.fd=-1,.left=known[id].size,.crc=~0u};
    uint32_t h[3];
    io=&s;
    bool ok=journal_read(h,HEADER) && !memcmp(h,magic,sizeof magic) &&
            h[2]==known[id].generation && decode() && journal_end();
    if(s.fd>=0) gint_world_switch(GINT_CALL(BFile_Close,s.fd));
    io=NULL;
    return ok;
}

int journal_load(bool (*decode)(void)) {
    if(io || !decode || gint[HWFS]!=HWFS_FUGUE) return -1;
    current=-1;
    gint_world_switch(GINT_CALL(scan));
    initialized=true;
    if(known[0].size==ABSENT && known[1].size==ABSENT) return 0;
    int newest=(int32_t)(known[1].generation-known[0].generation)>0;
    for(int i=0;i<2;i++) {
        int id=newest^i;
        if(try_read(id,decode)) {
            current=id;
            return 1;
        }
    }
    return -1;
}

