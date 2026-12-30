#ifndef SETTINGS612_H
#define SETTINGS612_H
#include <gint/keyboard.h>
#include <stdbool.h>
/* Arm only the next editor wait. The visible caret is an inverted
   column, with both endpoints included. Clear with x = -1. */
void ui_blink(int x,int top,int bottom);
key_event_t ui_key(void);
void ui_memory_warning(void);
bool ui_home(void);
enum { UI_STAY, UI_HOME, UI_INTERRUPTED, UI_CLEAR_VARIABLES };
int ui_take_home(void);
#endif
