#include "graphform67.h"
#include "settings612.h"
#include "templates.h"
#include "mathview.h"
#include "graph/graph.h"
#include <gint/display.h>
#include <stdlib.h>

/* Coordinates and bounds have separate buffers. A comma or DEL inside
   the expression cannot split the other fields or erase the plot name. */
static const struct { const char *axes,*vars; } forms[G_COUNT]={
    [G_CART]={"y","X"}, [G_POLAR]={"r","Q"}, [G_IMPLICIT]={"F","XY"},
    [G_PARAM]={"xy","T"}, [G_IPOLAR]={"F","RQ"}, [G_SPHERE]={"R","QP"}, [G_CYLINDER]={"z","RQ"},
    [G_SURFACE]={"xyz","UV"}, [G_CURVE]={"xyz","T"}
};

typedef struct { char *s; int pos,cap; } Field;
typedef struct {
    Field field[7];
    const Item *item;
    int kind,axes,limit,index;
    char error[40];
} Definition;

static bool reserve(Field *f,int need) {
    if(need<=f->cap) return true;
    int cap=f->cap?f->cap:32;
    while(cap<need && cap<CAS_INPUT) cap*=2;
    char *s=realloc(f->s,cap);
    if(!s) return false;
    f->s=s; f->cap=cap;
    return true;
}

static bool start(Definition *d,bool example) {
    int k=d->kind;
    d->axes=strlen(forms[k].axes);
    d->limit=d->axes;
    if(k==G_IPOLAR) d->limit+=2;
    else if(k!=G_CART && k!=G_IMPLICIT) d->limit+=2*strlen(forms[k].vars);
    for(int i=0;i<d->limit;i++) {
        if(!reserve(d->field+i,1)) return false;
        *d->field[i].s=0;
    }
    if(!example) return true;
    int count=0;
    const char *p=k==G_CURVE && cas_degrees()?"cos(T),sin(T),T*pi/900,0,720)":
                  strchr(d->item->sample,'(')+1;
    for(;;) {
        int depth=0;
        const char *first=p;
        while(*p && (depth || (*p!=',' && *p!=')'))) {
            if(*p=='(' || *p=='[') depth++;
            if(*p==')' || *p==']') depth--;
            p++;
        }
        if(!*p || count>=d->limit || p-first>=CAS_INPUT) return false;
        Field *f=d->field+count++;
        if(!reserve(f,p-first+1)) return false;
        memcpy(f->s,first,p-first);
        f->pos=p-first;
        f->s[f->pos]=0;
        if(*p++==')') break;
    }
    return count>=d->axes && !((count-d->axes)%2);
}

/* A top-level separator switches fields. Inside a function, fraction,
   subscript or parenthesized expression it is a normal editing key. */
static int depth_at(const char *s,int pos) {
    int depth=0;
    for(int i=0;i<pos;i++) {
        if(s[i]=='(' || s[i]=='[') depth++;
        if((s[i]==')' || s[i]==']') && --depth<0) return -1;
        if(!depth && s[i]==',') return -1;
    }
    return depth;
}

static char *command(Definition *d) {
    const char *name=d->item->sample;
    int prefix=strchr(name,'(')+1-name;
    const char *parts[7];
    int count=d->axes;
    for(int i=0;i<d->limit;i++) parts[i]=d->field[i].s;
    for(int i=d->axes;i<d->limit;i+=2) {
        if(!*parts[i] && !*parts[i+1]) continue;
        if(!*parts[i] || !*parts[i+1]) {
            d->index=i+!!*parts[i];
            strcpy(d->error,!*parts[i]?"Enter start":"Enter end");
            return NULL;
        }
        /* The command is positional. Only a second range was entered:
           supply the first range without changing either blank field. */
        if(count<i) {
            parts[i-2]="0";
            parts[i-1]=d->kind==G_CYLINDER?"2":cas_degrees()?"360":"2*pi";
        }
        count=i+2;
    }
    int total=prefix+count;
    for(int i=0;i<count;i++) {
        int n=strlen(parts[i]);
        if(!n || depth_at(parts[i],n)) {
            d->index=i;
            strcpy(d->error,!n?"Empty field":"Check brackets");
            return NULL;
        }
        total+=n;
    }
    if(total>=CAS_INPUT) { strcpy(d->error,"Input full"); return NULL; }
    char *s=malloc(total+1);
    if(!s) { strcpy(d->error,"Input memory"); return NULL; }
    memcpy(s,name,prefix);
    char *p=s+prefix;
    for(int i=0;i<count;i++) {
        const char *part=parts[i];
        int n=strlen(part);
        memcpy(p,part,n);
        p+=n;
        *p++=i+1==count?')':',';
    }
    *p=0;
    if(graph_check(s,d->error,sizeof d->error)) return s;
    free(s);
    return NULL;
}

/* Each parameter owns two visible fields. Highlight one end at a
   time and give its natural editor the whole line below the heading. */
static void range_row(const Definition *d,int first,char var,int y) {
    entry_axis(3,y,var);
    for(int j=0;j<2;j++) {
        int x=j?73:16;
        menu_text(x,y-3,j?"End":"Start",C_BLACK);
        entry_preview(d->field[first+j].s,x+(j?15:22),y,j?38:31);
        if(d->index==first+j) drect(x-2,y-5,j?127:69,y+5,C_INVERT);
    }
}

static void display(const Definition *d) {
    int k=d->kind,i=d->index,r=d->axes;
    const char *vars=forms[k].vars,*axes=forms[k].axes;
    const Field *f=d->field+i;
    menu_heading(d->item->label,0,0);
    dtext(113,1,C_WHITE,k>=G_SPHERE?"3D":"2D");

    int y=16;
    for(int j=r;j<d->limit;j+=2,y+=11)
        range_row(d,j,vars[(j-r)/2+(k==G_IPOLAR)],y);
    bool side=d->limit-r==4 && i<r && !*d->error;
    if(side) y=43;
    if(*d->error) dtext(3,y-3,C_BLACK,d->error);
    else if(i>=r) {
        entry_axis(3,y,vars[(i-r)/2+(k==G_IPOLAR)]);
        menu_text(15,y-3,(i-r)%2?"End":"Start",C_BLACK);
    } else {
        dprint(3,y-3,C_BLACK,"%c(",axes[i]);
        entry_axis(15,y,vars[0]);
        if(vars[1]) {
            dtext(24,y-3,C_BLACK,",");
            entry_axis(30,y,vars[1]);
        }
        dtext(vars[1]?40:25,y-3,C_BLACK,implicit_kind(k)?")":") =");
        if(r>1) for(int j=0;j<r;j++) {
            int x=128-17*(r-j),cy=side?59:y;
            char label[2]={axes[j],0};
            dtext(x+6,cy-3,C_BLACK,label);
            if(j==i) drect(x+1,cy-4,x+15,cy+4,C_INVERT);
            else if(*d->field[j].s) dline(x+5,cy+4,x+11,cy+4,C_BLACK);
        }
    }
    entry_draw(f->s,f->pos,side?57:0,side?33:y+5,i<r?53:63,NULL);
    if(i<r) {
        entry_axis(6,59,vars[0]);
        if(vars[1]) entry_axis(27,59,vars[1]);
    }
}

/* UP and DOWN follow the visible rows. COMMA advances through all
   coordinates and both ends of each range, in command order. */
static int next_field(const Definition *d,int key) {
    int i=d->index,r=d->axes,n=d->limit;
    if(key==KEY_COMMA) return (i+1)%n;
    if(key==KEY_LEFT) return i?i-1:0;
    if(key==KEY_RIGHT) return i+1<n?i+1:i;
    if(key==KEY_UP) {
        if(i>=r) return i>=r+2?i-2:r-1;
        return i?i-1:(n>r?n-2:0);
    }
    if(i>=r) return i+2<n?i+2:0;
    return i+1<n?i+1:i;
}

char *graph_form(const Item *item,bool example) {
    if(!item || !item->sample) return NULL;
    Definition d={.item=item,.kind=graph_kind(item->sample)};
    char *result=NULL;
    int menu=0,index=0;
    FormUndo undo={0};
    if((unsigned)d.kind>=G_COUNT || !start(&d,example)) goto done;
    for(;;) {
        dclear(C_WHITE);
        if(menu) menu_draw(menu,index); else display(&d);
        dupdate();
        key_event_t ev=ui_key();
        if(ui_home()) break;
        if(!ev.key) continue;
        int k=ev.key,i=d.index;
        Field *f=d.field+i;
        char prefix[16];
        const char *text=NULL;
        *d.error=0;
        if(k!=KEY_DEL) undo.after=0;
        if(menu) {
            text=entry_choose(&menu,&index,ev,prefix);
            if(!text) continue;
        } else {
            if(k==KEY_EXIT) break;
            if(k==KEY_ACON) {
                *f->s=0;
                f->pos=0;
                continue;
            }
            if(k==KEY_EXE) {
                result=command(&d);
                if(result || !strcmp(d.error,"Cancelled")) break;
                continue;
            }
            if(k==KEY_OPTN || k==KEY_VARS) {
                menu=k==KEY_OPTN?OPTIONS:VARIABLES; index=0;
                continue;
            }
            if(k==KEY_F1 || k==KEY_F2) {
                char token=forms[d.kind].vars[k==KEY_F2];
                if(i>=d.axes || !token) continue;
                prefix[0]=token; prefix[1]=0;
                text=prefix;
            }
            if(k==KEY_COMMA && !ev.alpha && !depth_at(f->s,f->pos)) {
                if(d.limit>1) d.index=next_field(&d,k);
                else strcpy(d.error,"Last field");
                continue;
            }
        }
        int n=strlen(f->s),extra=text?(int)strlen(text)+3:10;
        if(k!=KEY_DEL && k!=KEY_UP && k!=KEY_DOWN && k!=KEY_LEFT && k!=KEY_RIGHT &&
           !reserve(f,n+extra)) { strcpy(d.error,"Input memory"); continue; }
        if(entry_edit(f->s,f->cap,&f->pos,&undo,ev,text)) continue;
        if(k==KEY_UP || k==KEY_DOWN || k==KEY_LEFT || k==KEY_RIGHT) {
            d.index=next_field(&d,k);
            Field *next=d.field+d.index;
            if(d.index!=i && k==KEY_LEFT) next->pos=strlen(next->s);
            if(d.index!=i && k==KEY_RIGHT) next->pos=0;
        } else if(n+extra>CAS_INPUT && k!=KEY_DEL) strcpy(d.error,"Input full");
    }
done:
    for(int i=0;i<7;i++) free(d.field[i].s);
    return result;
}
