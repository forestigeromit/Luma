#ifndef CAS_MATHVIEW_H
#define CAS_MATHVIEW_H
#include <stdbool.h>
#include <stdint.h>

typedef struct { int x, y, max_x, max_y, preview, bottom; int (*fit)(int,int); } Scroll;
#ifdef CAS_GIII
/* Row extents include the trailing one-pixel separator. */
int math_span(const char *input,const char *answer,int *last);
void math_rule(int y);
void math_repin(int space,bool approximate);
void math_draft(const char *s,int pos,int y,const Scroll *scroll);
bool math_history(const char *input,const char *answer,bool approximate,
                  int selection,int top,int room,Scroll *pan,int qx,int ax);
/* Use the visible input's nested fraction / power slots for vertical arrows. */
void entry_draw(const char *s,int pos,int left,int top,int bottom,Scroll *scroll);
void entry_preview(const char *s,int x,int y,int width);
void entry_axis(int x,int y,char c);
bool math_move(const char *input,int *cursor,int direction);
#endif
/* Answer NULL while editing. A negative cursor hides the caret. */
void math_view(const char *input, const char *answer, int cursor,
               bool approximate, bool error, Scroll *scroll);
#endif
