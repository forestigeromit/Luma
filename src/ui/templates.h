#ifndef CAS_TEMPLATES_H
#define CAS_TEMPLATES_H
#include "cas.h"
#include "formkey.h"
#include <gint/keyboard.h>
const char *entry_choose(int *menu,int *index,key_event_t ev,char prefix[16]);
bool entry_edit(char *s,int cap,int *pos,FormUndo *undo,key_event_t ev,const char *custom);
void coordinate_form(CasStores *set,const double xyz[3],int n);
bool matrix_form(int *rows,int *cols,char **filled,int room);
#endif
