#define PLOTITEMS_IMPLEMENTATION
#include "catalog.h"
#include "plotitems.h"
#include <string.h>
#include <gint/display.h>
#include <gint/keyboard.h>

/* Small upright mixed-case type for the 104-pixel label column.
   Each byte is one vertical strip, with the top pixel in bit zero. */
int menu_text(int x,int y,const char *s,int color) {
    static const uint8_t upper[][3]={
        {62,9,62},{63,37,26},{30,33,33},{63,33,30},{63,37,33},{63,5,1},{30,33,57},
        {63,8,63},{33,63,33},{16,32,31},{63,12,51},{63,32,32},{63,6,63},{63,2,63},
        {30,33,30},{63,9,6},{30,49,62},{63,9,54},{38,41,17},{1,63,1},{31,32,31},
        {15,48,15},{63,24,63},{51,12,51},{7,56,7},{49,45,35}};
    static const uint8_t lower[][5]={
        {16,42,60},{63,36,24},{24,36,36},{24,36,63},{28,42,44},{4,62,5},{76,82,62},
        {63,4,56},{61},{64,61},{63,8,52},{31,32},{60,4,56,4,56},{60,4,56},
        {24,36,24},{124,36,24},{24,36,124},{60,8,4},{40,42,20},{4,31,36},{28,32,60},
        {12,48,12},{28,32,24,32,28},{36,24,36},{76,80,60},{52,44,36}};
    for(;*s;s++) {
        if(*s==' ') { x+=3; continue; }
        int n=*s>='a'&&*s<='z'?5:*s>='A'&&*s<='Z'?3:0;
        if(!n) continue;
        const uint8_t *p=n==5?lower[*s-'a']:upper[*s-'A'];
        for(int i=0;i<n && p[i];i++,x++)
            for(int j=0;j<7;j++) if(p[i]&(1<<j)) dpixel(x,y+j,color);
        x++;
    }
    return x;
}
void menu_label(const char *label,const uint8_t *icon,int index,int y,int color) {
    for(int j=0;j<7;j++) for(int k=0;k<7;k++)
        if(icon[j]&(64>>k)) dpixel(2+k,y+1+j,color);
    menu_text(13,y+2,label,color);
    dline(115,y+1,115,y+8,color);
    char key[2]={index<9?'1'+index:'A'+index-9,0};
    dtext(119,y+1,color,key);
}
void menu_title(const char *title,int current,int count,int color) {
    menu_text(3,2,title,color);
    if(count>5) dprint(97,1,color,"%2d/%2d",current+1,count);
}
void menu_heading(const char *title,int selected,int count) {
    drect(0,0,127,9,C_BLACK);
    menu_title(title,selected,count,C_WHITE);
}
/* Options and Settings share a five-row page. Keep an optional
   definition arrow inside the label area, clear of the shortcut. */
void menu_row(const char *label,const uint8_t *icon,int index,int selected,bool details) {
    int y=12+10*(index%5);
    menu_label(label,icon,index,y,C_BLACK);
    if(details) {
        dline(109,y+5,107,y+3,C_BLACK);
        dline(109,y+5,107,y+7,C_BLACK);
    }
    if(index==selected) drect(0,y,127,y+9,C_INVERT);
}
void menu_draw(int id,int selected) {
    const Page *p=pages+id;
    menu_heading(p->name,selected,p->count);
    int start=selected/5*5;
    for(int i=start;i<p->count && i<start+5;i++) {
        int child=p->child+i;
        menu_row(p->child?pages[child].name:p->items[i].label,
                 p->child?category[child]:p->items[i].icon,i,selected,false);
    }
}
const char *menu_pick(int *id,int *index,int key,int shortcut) {
    const Page *p=pages+*id;
    if(key==KEY_ACON) { *id=0; return NULL; }
    if(key==KEY_EXIT) {
        for(int i=OPTIONS;i<=GRAPHS;i++) {
            int j=*id-pages[i].child;
            if(pages[i].child && j>=0 && j<pages[i].count) {
                *id=i; *index=j; return NULL;
            }
        }
        *id=0; return NULL;
    }
    if(key==KEY_UP || key==KEY_DOWN || key==KEY_LEFT || key==KEY_RIGHT) {
        int step=key==KEY_UP?-1:key==KEY_DOWN?1:key==KEY_LEFT?-4:4;
        *index=(*index+step+p->count*2)%p->count;
        return NULL;
    }
    if(key!=KEY_EXE) {
        if(shortcut<0 || shortcut>=p->count) return NULL;
        *index=shortcut;
    }
    if(p->child && p->child+*index==DRAW) { *id=0; return draw_item->sample; }
    if(p->child) { *id=p->child+*index; *index=0; return NULL; }
    *id=0;
    return p->items[*index].sample;
}
