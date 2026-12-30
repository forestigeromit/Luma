#ifndef LUMA_ARCHIVE716_H
#define LUMA_ARCHIVE716_H
#include <stdbool.h>

/* Offsets refer to boundaries between records. Zero is the beginning.
   Only publish new_end together with the new registers after success. */
int archive_next_end(int end,int size); /* -1 for an invalid size or offset */
/* Called in the OS world. Only walk already available RAM, with no
   allocations. False ends the batch. Invalid fields abort the batch. */
typedef bool (*ArchiveNext)(void *context,const char **data,int *size,
                            int *split,int *flags);
bool archive_batch(int end,ArchiveNext next,void *context,int *new_end);
bool archive_append_parts(int end,const char *q,int qlen,const char *a,int alen,
                          int flags,int *new_end);
bool archive_append(int end,const char *data,int size,int split,int flags,int *new_end);
/* older=true walks left from a record's end; false walks right from
   its start. The caller owns *data on success and must free it.
   On failure only *data is changed, to NULL. */
bool archive_read(int anchor,bool older,char **data,int *size,int *split,int *flags,int *other);
bool archive_check(int end);
/* Invoke only after committing an empty history. */
bool archive_clear(void);

/* S-D uses a separate, disposable archive. The journal remains H2. */
void archive_alternates(bool enabled);
unsigned archive_tag(const void *data,int n);
#endif
