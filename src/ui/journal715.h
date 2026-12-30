#ifndef LUMA_JOURNAL715_H
#define LUMA_JOURNAL715_H
#include <stdbool.h>

/* Sequential snapshot of opaque bytes. Call journal_load() once before
   the first save. A decoder may be called again on a fallback snapshot.
   Commit its data only after journal_end() succeeds. */
int journal_load(bool (*decode)(void)); /* 1 restored, 0 absent, -1 failed */
/* Publish variables with the old history cursor first. A following
   save reuses this slot while the previous generation stays intact. */
bool journal_prepare(bool (*encode)(void));
bool journal_save(bool (*encode)(void), bool purge);
bool journal_read(void *data, int n);
bool journal_write(const void *data, int n);
bool journal_end(void);

#endif
