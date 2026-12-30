#ifndef PLOTITEMS_H
#define PLOTITEMS_H
#include "menu65.h"
const Item *plot_item(const char *s,int len);
#ifdef PLOTITEMS_IMPLEMENTATION
#include "catalog.h"
#include <string.h>
const Item *plot_item(const char *s,int len) {
    const int n=sizeof plane_items/sizeof *plane_items;
    for(int i=0;i<n+(int)(sizeof space_items/sizeof *space_items);i++) {
        const Item *it=i<n?plane_items+i:space_items+(i-n);
        if(len>0 && (*it->sample|32)==(*s|32) && !strncmp(it->sample+1,s+1,len-1) && it->sample[len]=='(') return it;
    }
    if(len==4 && !strncmp(s,"draw",4)) return draw_item;
    return NULL;
}

#endif
#endif
