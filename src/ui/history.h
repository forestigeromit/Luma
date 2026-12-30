#ifndef CAS_HISTORY_H
#define CAS_HISTORY_H
#include "mathview.h"

/* Newest first. Draw has only a question row, other entries have
   their answer first and question second. Row zero always means the live editor. */
bool history_push(const char *question,const char *answer,bool approximate);
const char *history_get(int row);
void history_clear(void);
#ifdef CAS_GIII
bool history_graph(const char *question,const char *result);
bool history_toggle(int row,Scroll *pan);
bool history_has(int row);
void history_end_view(void);
void history_begin_view(char *alternate,bool decimal,int x);
int history_offset(int row);
#endif
int history_space(int skip,int room);
int history_draw(int selected,Scroll *pan,int skip,int space,int live);
bool history_start(void);
bool history_io_error(void);
bool history_save(void);
bool history_conversion_error(void);
void history_dirty(void);
void history_alternate(const char *text,bool decimal);
void history_variables_cleared(void);
bool history_readonly(void);
bool history_relieve(void);
void history_computing(bool active);
void history_block(void);
bool history_dropped(void);
bool history_erase(void);
#endif
