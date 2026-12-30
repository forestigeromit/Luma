#ifndef FORMKEY_H
#define FORMKEY_H
#include <stdbool.h>

enum { FORM_FRAC, FORM_POWER, FORM_ROOT, FORM_NROOT, FORM_SQUARE, FORM_FACTORIAL };
enum { FORM_LEFT, FORM_RIGHT, FORM_UP, FORM_DOWN };

/* s is a NUL-terminated CAS_INPUT buffer. pos is an insertion point.
   False leaves both untouched, for ordinary cursor / backspace handling. */
#ifdef CAS_GIII
/* Immediate DEL can restore an operand wrapped by a postfix key.
   Only retain byte offsets, never another copy of the formula. */
typedef struct { int first,end,after; } FormUndo;
bool form_type(char *s,int *pos,int kind,FormUndo *undo);
/* Continue from RESULT. token is an infix key with kind=-1, or NULL
   for a postfix form. Reserve min(CAS_INPUT, max(strlen(s),30)+7). */
bool form_chain(char *s,int *pos,const char *exact,const char *token,int kind,FormUndo *undo);
bool form_revert(char *s,int *pos,FormUndo *undo);
const char *call_form(const char *sample);
/* Menu-independent label of a plotting command, or NULL. */
const char *form_plot_name(const char *name,int length);
/* The bounds delimit the entire third argument, excluding the closing
   parenthesis. Return the trailing direction's byte offset, or -1. */
int form_limit_side(const char *s,int start,int end);
/* Is '/' part of a complete paired fraction template? */
bool form_fraction(const char *s,int slash);
/* A bracket following an operand selects an element. */
bool form_subscript(const char *s,int open);
/* For (body)^(1/(index)), return the outermost delimiter positions. */
bool form_indexed(const char *s,int power,int *start,int *end);
#endif
bool form_insert(char *s,int *pos,int kind);
bool form_move(const char *s,int *pos,int dir);
bool form_delete(char *s,int *pos);
#endif
