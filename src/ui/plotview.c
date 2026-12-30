#include "graph/trace65.h"
#include "plotitems.h"
#include "settings612.h"
#include "axis66.h"
#include "templates.h"
#ifdef LUMA_SAVE
#include "trace716.h"
#include "history.h"
#endif
#include <gint/display.h>
#include <gint/keyboard.h>
#include <gint/drivers/keydev.h>
#include <stdlib.h>

void graph_dot(int x,int y) {
    /* graph_pixel already clips, and the GIII LCD is MSB first. */
    ((uint8_t *)gint_vram)[y*16+(x>>3)]|=128u>>(x&7);
}
enum { MAIN, AUX, ACTIVE };
static void toolbar(const View *v,bool space,int mode) {
    static const uint8_t icons[][9]={
        {0,30,33,37,47,37,33,94,0},
        {0,30,33,37,37,37,33,94,0},
        {8,8,28,34,107,34,28,8,8},
        {65,34,20,8,28,8,20,34,65},
        {28,34,65,65,65,65,69,46,4},
        {16,18,17,127,17,18,20,24,16},
        {4,14,21,4,68,68,68,68,56}
    };
    for(int i=0;i<6;i++) {
        int x=i*21+1;
        bool on=i==2?mode==1:i==3?mode==2:i==4?v->numbers:i==5 && !space && !v->axes;
        int ink=on?C_BLACK:C_WHITE;
        drect(x,55,x+19,63,on?C_WHITE:C_BLACK);
        if(on) dline(x,63,x+19,63,C_BLACK);
        if(i==4) {
            if(!v->uncertain) {
                plot_glyph(x+2,56,'1',ink);
                plot_glyph(x+8,56,'2',ink);
                plot_glyph(x+14,56,'3',ink);
                dline(x+1,62,x+17,62,ink);
            }
            else {
                int n=v->uncertain;
                plot_glyph(x,57,'?',ink);
                for(int k=4;k && n;k--,n/=10) plot_glyph(x+4*k,57,'0'+n%10,ink);
            }
        } else {
            int icon=i<3?i:i==3?3+space:5+space;
            for(int j=0;j<9;j++) for(int k=0;k<7;k++)
                if((icons[icon][j]>>k)&1) dpixel(x+5+j,56+k,ink);
        }
    }
}
/* Four-pixel digits allow all three coordinates on one line. Preserve
   the exponent when the mantissa has to be shortened. */
static void value(int x,int y,int col,double v,int room) {
    plot_glyph(x,y,"XYZ"[col],C_WHITE);
    if(!isfinite(v)) { plot_glyph(x+5,y,'?',C_WHITE); return; }
    char buf[24];
    cas_decimal(buf,v);
    char *e=strchr(buf,'e');
    int n=e?e-buf:(int)strlen(buf),suffix=e?(int)strlen(e):0;
    if(n+suffix>room && !e && !strchr(buf,'.')) {
        int i=buf[0]=='-';
        int exp=n-i-1;
        memmove(buf+i+2,buf+i+1,n-i-1);
        buf[i+1]='.'; n++;
        e=buf+n; e[0]='e'; e[1]='0'+exp; e[2]=0; suffix=2;
    }
    if(n+suffix>room) n=room-suffix;
    if(n && buf[n-1]=='.') n--;
    for(int i=0;i<n+suffix;i++)
        plot_glyph(x+5+4*i,y,i<n?buf[i]:e[i-n],C_WHITE);
}
static void cursor(const View *v,const Crossings *hits,int p,bool space,double xyz[3]) {
    int x=p%GW,y=p/GW;
    xyz[0]=xyz[1]=xyz[2]=NAN;
    if(space) graph_xyz(v,x,y,xyz);
    else trace_xy(v,hits,p,xyz);
    /* The readout stays at the top. Stack the values on the far side
       near the upper edge so neither the point nor its arms are lost. */
    int n=space?3:2,side=y<11,base=side && x<64?70:0;
    drect(base,0,side?base+57:127,side?n*7-1:6,C_BLACK);
    for(int j=0;j<n;j++) {
        if(hits && fabs(xyz[j])*v->scale<1e-5) xyz[j]=0;
        value(base+1+(side?0:j*(space?42:64)),side?1+7*j:1,j,xyz[j],side?13:space?9:14);
    }
    for(int j=-4;j<=4;j++) for(int i=-4;i<=4;i++) {
        if((unsigned)(x+i)>=GW || (unsigned)(y+j)>=GH) continue;
        int a=abs(i),b=abs(j);
        if(a<=1 || b<=1) {
            bool dot=(!a && b>=2) || (!b && a>=2) || (!a && !b);
            dpixel(x+i,y+j,dot?C_BLACK:C_WHITE);
        }
    }
}
static void message(const char *s) {
    drect(0,0,127,9,C_BLACK);
    dtext(2,1,C_WHITE,s);
}
static void label(const char *s,int index,int n,const char *name) {
    const char *p=s;
    int depth=0,left=index;
    for(;*p && left;p++) {
        if(*p=='(') depth++;
        if(*p==')') depth--;
        if(*p=='+' && !depth) left--;
    }
    while(*p==' ') p++;
    const Item *item=plot_item(p,(int)strcspn(p,"( "));
    drect(0,0,127,9,C_BLACK);
    int x=menu_text(1,2,name,C_WHITE)+2;
    if(item) {
        for(int j=0;j<7;j++) for(int k=0;k<7;k++)
            if(item->icon[j]&(64>>k)) dpixel(x+k,1+j,C_WHITE);
        menu_text(x+9,2,item->label,C_WHITE);
    }
    char count[6];
    int i=0;
    if(index>=9) count[i++]='0'+(index+1)/10;
    count[i++]='0'+(index+1)%10;
    count[i++]='/';
    if(n>=10) count[i++]='0'+n/10;
    count[i++]='0'+n%10;
    for(int k=0;k<i;k++) {
        x=127-4*(i-k);
        if(count[k]=='/') dline(x,6,x+2,2,C_WHITE);
        else plot_glyph(x,2,count[k],C_WHITE);
    }
}
static bool at_home(const View *v,const View *a) {
    return v->cx==a->cx && v->cy==a->cy && v->scale==a->scale &&
           v->yaw==a->yaw && v->pitch==a->pitch && v->axes==a->axes && v->numbers==a->numbers;
}
static bool adjust(View *v,int kind,int k,const View *initial) {
    bool space=kind>=G_SPHERE;
    if(k==KEY_F1 || k==KEY_ADD) v->scale=fmin(v->scale*1.5,space?140:12000);
    else if(k==KEY_F2 || k==KEY_SUB) v->scale=fmax(v->scale/1.5,space?4:.01);
    else if(k==KEY_EXE || (space && k==KEY_F6)) {
        if(at_home(v,initial)) return false;
        *v=*initial;
    }
    else if(k==KEY_F4 && space) v->yaw+=.39;
    else if(k==KEY_F6) v->axes=!v->axes;
    else return false;
    return true;
}
/* A planar plot is independent of axes, labels and Trace. Keep its
   unannotated layer bits for this Draw only. A single-layer plot may
   keep the preceding viewport as well for alternating + and - keys. */
typedef struct {
    uint8_t *bits;
    double x,y,scale;
    int units,uncertain;
} Raster;
typedef struct {
    Raster page[2];
    int count;
} Planes;
static bool match(const Raster *r,const View *v,int units) {
    return r->bits && v->scale==r->scale && r->x==v->cx &&
           r->y==v->cy && r->units==units;
}
/* A miss draws the combined image into cleared VRAM while collecting
   its masks. Only a cache hit needs to copy a layer back to the LCD. */
enum { READY=1, DRAWN };
static int prepare(Planes *cache,const char *s,View *v,char *err,int len) {
    int units=cas_degrees() | (cas_fourier_mode()<<1) | (cas_dft_mode()<<4);
    Raster *current=cache->page,*previous=current+1;
    if(!match(current,v,units)) {
        bool hit=match(previous,v,units);
        if(!hit && cache->count==1 && current->scale && !previous->bits)
            previous->bits=malloc(GRAPH_BYTES);
        if(previous->bits) {
            Raster swap=*current; *current=*previous; *previous=swap;
        }
        if(!hit) {
            current->scale=0;
            if(!graph_layers(s,v,current->bits,err,len)) return false;
            current->x=v->cx; current->y=v->cy; current->scale=v->scale;
            current->units=units; current->uncertain=v->uncertain;
            return DRAWN;
        }
    }
    v->uncertain=current->uncertain;
    return READY;
}
/* The LCD stores the leftmost pixel at the high bit. Masks use the
   low bit. Convert eight pixels at a time, before painting overlays. */
static void scene(const uint8_t *masks,int count,const uint8_t *selected) {
    static const uint8_t reverse[]={0,8,4,12,2,10,6,14,1,9,5,13,3,11,7,15};
    uint8_t *out=(uint8_t *)gint_vram;
    for(int j=0;j<GRAPH_BYTES;j++) {
        unsigned b=masks[j];
        for(int i=1;i<count;i++) b|=masks[i*GRAPH_BYTES+j];
        if(selected) b=(b&((j&16)?0x44:0x11)) | selected[j];
        out[j]=(reverse[b&15]<<4) | reverse[b>>4];
    }
    drect(0,GH,127,63,C_WHITE);
}
/* Inspect only a queued prefix of like controls. Let the usual key
   reader consume each press, including the preceding releases. Never
   take a modifier, mode change, store, MENU, AC or EXIT speculatively. */
static bool more_controls(bool pan) {
    volatile const keydev_t *d=keydev_std();
    if(d->pressed_shift || d->pressed_alpha || d->delayed_shift || d->delayed_alpha)
        return false;
    int stop=d->queue_end;
    for(int j=d->queue_next;j!=stop;j=(j+1)%KEYBOARD_QUEUE_SIZE) {
        key_event_t e=d->queue[j];
        if(e.type==KEYEV_UP) continue;
        if(e.type!=KEYEV_DOWN || e.shift || e.alpha) return false;
        int k=e.key;
        return k==KEY_F1 || k==KEY_F2 || k==KEY_ADD || k==KEY_SUB ||
               k==KEY_F5 || k==KEY_F6 ||
               (pan && (k==KEY_UP || k==KEY_RIGHT || k==KEY_DOWN || k==KEY_LEFT));
    }
    return false;
}
static bool viewport(View *v,const View *initial,int kind,int k,bool pan) {
    if(k==KEY_F5) v->numbers=!v->numbers;
    else if(!adjust(v,kind,k,initial)) {
        int dx=(k==KEY_RIGHT)-(k==KEY_LEFT),dy=(k==KEY_UP)-(k==KEY_DOWN);
        if(!pan || (!dx && !dy)) return false;
        v->cx+=9*dx/v->scale;
        v->cy+=7*dy/v->scale;
    }
    return true;
}
static bool planar_keys(View *v,const View *initial,int kind,int k,bool pan) {
    double x=v->cx,y=v->cy,scale=v->scale;
    int uncertain=v->uncertain;
    for(int i=0;i<KEYBOARD_QUEUE_SIZE;i++) {
        if(!viewport(v,initial,kind,k,pan) || i+1==KEYBOARD_QUEUE_SIZE || !more_controls(pan)) break;
        k=ui_key().key;
    }
    if(x!=v->cx || y!=v->cy || scale!=v->scale) return true;
    v->uncertain=uncertain;
    return false;
}
static bool track(const char *s,View *v,const View *initial,int kind,bool cross,char *err,int len,int *quit,CasStores *stores,Planes *cache) {
    int n=graph_count(s);
    bool space=kind>=G_SPHERE;
    size_t size=n*GRAPH_BYTES+(space?GW*GH:0);
    uint8_t *own=cache?NULL:malloc(size);
    uint8_t *masks=cache?cache->page[0].bits:own;
    Crossings *hits=NULL;
    if(!masks) { message("Not enough memory"); dupdate(); ui_key(); *quit=ui_home(); return true; }
    double xyz[3]={0};
    int stage=n>1?MAIN:ACTIVE,main=0,aux=1,p=-1;
    bool dirty=true,find=true,ok=true;
    const char *note=NULL;
    for(;;) {
        if(dirty) {
            if(cache) {
                ok=prepare(cache,s,v,err,len);
                masks=cache->page[0].bits;
            } else ok=graph_layers(s,v,masks,err,len);
            if(!ok) break;
            dirty=false; find=true;
        }
        int *selected=stage==AUX?&aux:&main;
        const uint8_t *layer=masks+GRAPH_BYTES*(*selected);
        scene(masks,n,stage==ACTIVE?NULL:layer);
        if(!space) axis_lines(v);
        axis_numbers(v,space);
        if(stage!=ACTIVE) label(s,*selected,n,!cross?"Trace":stage==MAIN?"Main":"Second");
        else {
            if(find) {
                if(cross) {
                    if(!hits) hits=malloc(sizeof *hits);
                    if(!hits) { message("Not enough memory"); dupdate(); ui_key(); *quit=ui_home(); break; }
                    ok=trace_cross(s,v,masks,main,aux,hits,err,len);
                    if(!ok) break;
                }
                p=trace_next(cross?hits->bits:layer,p<0?GH/2*GW+GW/2:p,0,0);
                find=false;
            }
            if(p>=0) cursor(v,cross?hits:NULL,p,space,xyz);
            else message(cross?"No crossing in view":"No point in view");
        }
        if(note) { message(note); note=NULL; }
        toolbar(v,space,cross?2:1);
        dupdate();
        bool deg=cas_degrees();
        int scale=cas_fourier_mode(),discrete=cas_dft_mode();
        key_event_t ev=ui_key();
        int k=ev.key;
        if(!k || ui_home() || (k==KEY_ARROW && !ev.alpha && !ev.shift && stage==ACTIVE)) {
            if(!ui_home() && k==KEY_ARROW && p>=0) coordinate_form(stores,xyz,space?3:2);
            if(ui_home()) { *quit=1; break; }
            if(deg!=cas_degrees() || scale!=cas_fourier_mode() || discrete!=cas_dft_mode()) { dirty=true; p=-1; }
            continue;
        }
        if(space && k==KEY_F5) { v->numbers=!v->numbers; continue; }
        if(k==KEY_ACON) { *quit=1; break; }
        if(k==KEY_EXIT) {
            if(stage==MAIN || n==1) break;
            stage=stage==ACTIVE && cross?AUX:MAIN;
            continue;
        }
        if(k==KEY_F3 || (!space && k==KEY_F4)) {
            if(k==KEY_F4 && n<2) { note="Need two plots"; continue; }
            cross=k==KEY_F4;
            stage=n>1?MAIN:ACTIVE;
            find=true; p=-1;
            continue;
        }
        int dx=(k==KEY_RIGHT)-(k==KEY_LEFT),dy=(k==KEY_DOWN)-(k==KEY_UP);
        if(stage!=ACTIVE) {
            if(k==KEY_EXE) {
                if(stage==MAIN && cross) {
                    stage=AUX;
                    aux=(main+1)%n;
                } else { stage=ACTIVE; find=true; p=-1; }
                continue;
            }
            if(dx || dy) {
                do { *selected=(*selected+n+dx+dy)%n; } while(stage==AUX && aux==main);
                continue;
            }
        } else if((dx || dy) && p>=0) {
            int q=trace_next(cross?hits->bits:layer,p,dx,dy);
            if(q>=0) p=q;
            continue;
        }
        if(space?adjust(v,kind,k,initial):planar_keys(v,initial,kind,k,false)) {
            dirty=true; p=-1;
        }
    }
    v->depth=NULL;
    free(hits);
    free(own);
    return ok;
}
static bool show(const char *s,const View *initial,char *error,int len,CasStores *stores,const char *command,Planes *cache) {
    int kind=graph_kind(s),n=graph_count(s);
    View v=*initial;
    bool space=kind>=G_SPHERE;
    const char *note=NULL;
    for(;;) {
        dclear(C_WHITE);
        if(cache) {
            int stage=prepare(cache,s,&v,error,len);
            if(!stage) return false;
            if(stage==READY) scene(cache->page[0].bits,n,NULL);
        } else if(!graph_render(s,&v,error,len)) return false;
        if(!space) axis_lines(&v);
        /* Toggle labels directly on a copy of the visible pixels. No
           sampling or evaluation is needed to reveal the same view. */
        uint8_t *bare=NULL;
        bool overlay=note!=NULL;
        key_event_t ev;
        for(;;) {
            if(v.numbers) {
                if(!cache && !bare) {
                    bare=malloc(GRAPH_BYTES);
                    if(bare) memcpy(bare,gint_vram,GRAPH_BYTES);
                }
                axis_numbers(&v,space);
            }
            if(note) { message(note); note=NULL; }
            toolbar(&v,space,0);
            dupdate();
            if(command) {
                /* Only the first successful frame creates a history row.
                   MENU and power-off may happen before the next frame. */
                history_graph(command,"");
                command=NULL;
                if(history_readonly()) { free(bare); return true; }
            }
            ev=ui_key();
            if(ev.key==KEY_EXE && at_home(&v,initial)) continue;
            if(ev.key!=KEY_F5 || (cache && (overlay || v.numbers || more_controls(true)))) break;
            v.numbers=!v.numbers;
            if(!v.numbers) {
                if(!bare) break;
                memcpy(gint_vram,bare,GRAPH_BYTES);
            }
        }
        free(bare);
        if(ui_home()) return true;
        if(!ev.key || (!cache && ev.key==KEY_F5)) continue;
        int k=ev.key;
        if(k==KEY_EXIT || k==KEY_ACON) return true;
        if(k==KEY_F3 || (k==KEY_F4 && !space)) {
            if(k==KEY_F4 && n<2) { note="Need two plots"; continue; }
            int quit=0;
            if(!track(s,&v,initial,kind,k==KEY_F4,error,len,&quit,stores,cache)) return false;
            if(quit) return true;
            continue;
        }
        if(!space) {
            planar_keys(&v,initial,kind,k,true);
            continue;
        }
        if(adjust(&v,kind,k,initial)) continue;
        int dx=(k==KEY_RIGHT)-(k==KEY_LEFT),dy=(k==KEY_UP)-(k==KEY_DOWN);
        if(space && !ev.shift) {
            v.yaw+=.24*dx;
            v.pitch+=.19*dy;
        } else {
            v.cx+=9*dx/v.scale;
            v.cy+=7*dy/v.scale;
        }
    }
}

bool graph_show(const char *s,const View *initial,char *error,int len,const char *command) {
    CasStores stores={0};
#ifdef LUMA_SAVE
    cas_trace_overlay(&stores);
#endif
    Planes cache={.count=graph_count(s)};
    if(graph_kind(s)<G_SPHERE && cache.count>0)
        cache.page[0].bits=malloc(cache.count*GRAPH_BYTES);
    bool ok=show(s,initial,error,len,&stores,command,cache.page[0].bits?&cache:NULL);
    free(cache.page[0].bits);
    free(cache.page[1].bits);
#ifdef LUMA_SAVE
    cas_trace_overlay(NULL);
#endif
    cas_store_commit(&stores);
    return ok;
}
