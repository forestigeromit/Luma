#ifndef MENU65_H
#define MENU65_H
#include <stdbool.h>
#include <stdint.h>
enum PageId { OPTIONS=1, BASIC, CALCULUS, ALGEBRA, GRAPHS,
              NUMBERS, FUNCTIONS, OPERATORS, CONSTANTS, VARIABLES, POLYNOMIALS, MATRICES, PLANE, SPACE, DRAW,
              DIFFERENTIALS, TRANSFORMS, FOLDS, SERIES_PAGE, EQUATIONS };
typedef struct { const char *label,*sample; uint8_t icon[7]; } Item;
typedef struct { const char *name,*tag; const Item *items; int count,child; } Page;
int menu_text(int x,int y,const char *s,int color);
void menu_label(const char *label,const uint8_t *icon,int index,int y,int color);
void menu_title(const char *title,int current,int count,int color);
void menu_heading(const char *title,int selected,int count);
void menu_row(const char *label,const uint8_t *icon,int index,int selected,bool details);
void menu_draw(int id,int selected);
const char *menu_pick(int *id,int *index,int key,int shortcut);
#endif
