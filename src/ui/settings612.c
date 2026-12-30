#include "settings612.h"
#include "menu65.h"
#include "history.h"
#include "symbols.h"
#include "axis66.h"
#include "cas.h"
#include <gint/display.h>
#include <gint/gint.h>
#ifndef HISTORY_HOST
#include <gint/drivers/keydev.h>
#include <gint/timer.h>

static uint8_t column,first,last;
void ui_blink(int x,int top,int bottom) {
    if(top<0) top=0;
    if(bottom>63) bottom=63;
    column=(unsigned)x<128 && top<=bottom?x+1:0;
    first=top;
    last=bottom;
}
static key_event_t local_key(void) {
    int opts=GETKEY_DEFAULT & ~(GETKEY_MENU|GETKEY_POWEROFF);
    int x=column-1;
    column=0;
    if(x<0) return getkey_opt(opts,NULL);

    /* The interrupt sets a flag only. Keep drawing, timers and key state
       in this wait; no callback can reach a saved session or another UI. */
    volatile int elapsed=0;
    int id=timer_configure(TIMER_ANY,450000,GINT_CALL_SET(&elapsed));
    if(id<0) return getkey_opt(opts,NULL);
    keydev_t *keys=keydev_std();
    keydev_transform_t saved=keydev_transform(keys),active=saved;
    /* getkey_opt restores its caller's transform on every timeout. Retain
       delayed modifiers across those calls until an actual key arrives. */
    active.enabled|=KEYDEV_TR_DELAYED_MODS;
    keydev_set_transform(keys,active);
    timer_start(id);
    key_event_t e;
    bool fresh=true;
    for(;;) {
        e=getkey_opt(opts,&elapsed);
        if(e.type!=KEYEV_NONE) break;
        elapsed=0;
        if(fresh) { fresh=false; continue; }
        drect(x,first,x,last,C_INVERT);
        dupdate();
    }
    timer_stop(id);
    keydev_set_transform(keys,saved);
    return e;
}
#else
static int column;
static key_event_t local_key(void) { return getkey_opt(GETKEY_DEFAULT,NULL); }
#endif
/* Choosing a different app in the OS menu may unload us immediately. */
static key_event_t app_key(void) {
    key_event_t e=local_key();
    bool menu=e.key==KEY_MENU && !e.shift && !e.alpha;
    bool power=e.key==KEY_ACON && e.shift && !e.alpha;
    if(!menu && !power) return e;
    if(!history_save()) {
        dclear(C_WHITE);
        menu_heading(history_conversion_error()?"S-D save failed":"Save failed",0,0);
        dtext(3,20,C_BLACK,"MENU: leave unsaved");
        dtext(3,35,C_BLACK,"EXIT: stay");
        dupdate();
        key_event_t k=local_key();
        if(k.key!=KEY_MENU || k.shift || k.alpha) return (key_event_t){0};
        menu=true;
    }
    if(menu) gint_osmenu();
    else gint_poweroff(true);
    return (key_event_t){0};
}
void ui_memory_warning(void) {
    column=0;
    dclear(C_WHITE);
    menu_heading("Memory low",0,0);
    dtext(2,14,C_BLACK,"Read only");
    dtext(2,26,C_BLACK,"EXE: save");
    dtext(2,38,C_BLACK,"EXIT: browse");
    dtext(2,50,C_BLACK,"SHIFT MENU 4 or 5");
    dupdate();
    /* The warning advertises SHIFT+MENU. Dispatch it on the first
       press, then let the editor handle a confirmed clear normally. */
    key_event_t e=ui_key();
    if(e.key==KEY_EXE && !history_save()) {
        dclear(C_WHITE);
        menu_heading(history_conversion_error()?"S-D save failed":"Save failed",0,0);
        dtext(2,23,C_BLACK,"Still read only");
        dupdate();
        ui_key();
    }
}

/* A home request unwinds each open form through its regular cleanup.
   Only the outer editor acknowledges it. */
static int home;
bool ui_home(void) {
    if(cas_take_home()) home=UI_HOME;
    if(cas_take_break()) home=UI_INTERRUPTED;
    return home;
}
int ui_take_home(void) {
    if(!ui_home()) return UI_STAY;
    int request=home;
    home=UI_STAY;
    return request;
}

enum { ANGLE, CONTINUOUS, DISCRETE, CLEAR_HISTORY, CLEAR_VARIABLES, ABOUT, ROWS };
static const char *const titles[ROWS]={
    "Angle unit","Fourier transform","Discrete Fourier transform","Clear history","Clear variables","About"
};
static bool confirm(int row) { return row==CLEAR_HISTORY || row==CLEAR_VARIABLES; }
static const char *const units[]={"Radians","Degrees"};
static const char *const modes[]={"Unscaled","Symmetric","Forward","Ordinary frequency"};
static int choices(int row) {
    return row==CONTINUOUS?FT_CYCLES+1:row==DISCRETE?FT_FORWARD+1:2;
}
static int saved(int row) {
    return confirm(row)?0:row==ANGLE?cas_degrees():row==CONTINUOUS?cas_fourier_mode():cas_dft_mode();
}
static void glyph(int x,int y,const uint8_t *s,int rows) {
    for(int j=0;j<rows;j++) for(int i=0;i<7;i++)
        if(s[j]&(64>>i)) dpixel(x+i,y+j,C_BLACK);
}
static void factor(int x,int y,int mode,bool discrete) {
    int width=discrete?5:13;
    int start=x-(width+(mode==1?6:0))/2,end=start+width+(mode==1?6:0)-1;
    dtext(x-2,y-8,C_BLACK,"1");
    dline(start-1,y,end+1,y,C_BLACK);
    if(mode==1) {
        dline(start,y+5,start+2,y+8,C_BLACK);
        dline(start+2,y+8,start+4,y+2,C_BLACK);
        dline(start+4,y+2,end+1,y+2,C_BLACK);
        start+=6;
    }
    dtext(start,y+3,C_BLACK,discrete?"N":"2");
    if(!discrete) glyph(start+6,y+3,pi_symbol,7);
}
static void integral(int x,int y) {
    static const uint8_t infinity[]={54,73,73,73,54};
    dline(x,y-6,x,y+6,C_BLACK);
    dline(x,y-6,x+2,y-8,C_BLACK);
    dline(x+2,y-8,x+4,y-8,C_BLACK);
    dline(x,y+6,x-2,y+8,C_BLACK);
    dline(x-2,y+8,x-4,y+8,C_BLACK);
    glyph(x+6,y-11,infinity,5);
    glyph(x+8,y+6,infinity,5);
    dline(x+3,y+8,x+6,y+8,C_BLACK);
}
static void sigma(int y,bool inverse) {
    int x=49;
    dtext(x,y-12,C_BLACK,"N-1");
    menu_text(x+2,y+6,inverse?"k":"n",C_BLACK);
    dline(x+7,y+8,x+10,y+8,C_BLACK);
    dline(x+7,y+10,x+10,y+10,C_BLACK);
    plot_glyph(x+12,y+7,'0',C_BLACK);
    dline(x+3,y-4,x+12,y-4,C_BLACK);
    dline(x+3,y+4,x+12,y+4,C_BLACK);
    dline(x+3,y-4,x+7,y,C_BLACK);
    dline(x+3,y+4,x+7,y,C_BLACK);
}
static void formula(int y,int mode,bool discrete,bool inverse) {
    static const uint8_t imaginary[]={16,0,112,16,32,48};
    /* Use the same two scaling factors as the forward transform, in
       reverse order on the second line to show the inverse convention. */
    dtext(1,y-3,C_BLACK,discrete?(inverse?"x[n]=":"X[k]="):(inverse?"f(t)=":"F(w)="));
    /* Ordinary frequency has unit factors in both directions. */
    int scale=mode==FT_CYCLES?0:inverse?FT_FORWARD-mode:mode;
    if(scale) factor(discrete?39:42,y,scale,discrete);
    if(discrete) {
        sigma(y,inverse);
        dtext(68,y-3,C_BLACK,inverse?"X[k]":"x[n]");
        glyph(92,y-3,euler,7);
        if(!inverse) dline(99,y-6,101,y-6,C_BLACK);
        plot_glyph(103,y-12,'2',C_BLACK);
        dline(107,y-12,112,y-12,C_BLACK);
        dline(109,y-12,108,y-8,C_BLACK);
        dline(111,y-12,111,y-8,C_BLACK);
        glyph(114,y-13,imaginary,6);
        menu_text(118,y-13,"kn",C_BLACK);
        dline(103,y-6,125,y-6,C_BLACK);
        menu_text(112,y-4,"N",C_BLACK);
    } else {
        int x=mode==FT_CYCLES?46:60;
        integral(x,y);
        dtext(x+8,y-3,C_BLACK,inverse?"F(w)":"f(t)");
        glyph(x+32,y-3,euler,7);
        if(!inverse) dline(x+40,y-8,x+43,y-8,C_BLACK);
        if(mode==FT_CYCLES) {
            dtext(91,y-11,C_BLACK,"2");
            glyph(97,y-11,pi_symbol,7);
        }
        glyph(105,y-11,imaginary,6);
        menu_text(109,y-11,"wt",C_BLACK);
        dtext(116,y-3,C_BLACK,inverse?"dw":"dt");
    }
}
static void settings_list(int row,int choice) {
    enum { TICK=ROWS, BLANK };
    static const uint8_t icons[][7]={
        {1,2,4,10,18,33,127}, {31,48,16,60,16,80,32}, {0,8,42,0,8,42,127},
        {28,127,34,42,42,34,62}, {62,8,127,34,42,34,62}, {62,73,65,89,73,93,62},
        {0,1,2,4,72,48,0}, {0,0,0,0,0,0,0}
    };
    bool root=choice<0;
    menu_heading(root?"Settings":titles[row],row,root?ROWS:0);
    int n=root?ROWS:choices(row);
    int start=root?row/5*5:0;
    for(int j=start;j<n && j<start+5;j++) {
        const char *label=root?titles[j]:confirm(row)?(j?titles[row]:"Cancel"):row?modes[j]:units[j];
        int icon=root?j:confirm(row)?(j?row:BLANK):saved(row)==j?TICK:BLANK;
        menu_row(label,icons[icon],j,root?row:choice,!root && row!=ANGLE && !confirm(row));
    }
}
static void definition(int row,int index) {
    menu_heading(row==1?"Continuous":"Discrete",0,0);
    menu_text(index==FT_CYCLES?56:72,2,modes[index],C_WHITE);
    formula(23,index,row==2,false);
    dline(0,36,127,36,C_BLACK);
    formula(50,index,row==2,true);
}
static void settings(void) {
    int row=0,index=0,level=0;
    for(;;) {
        dclear(C_WHITE);
        bool about=level && row==ABOUT;
        if(about) {
            menu_heading("About",0,0);
            dtext(6,16,C_BLACK,"Luma");
            dtext(6,33,C_BLACK,"Version");
#ifdef LUMA_VERSION
            dtext(62,33,C_BLACK,LUMA_VERSION);
#endif
            dtext(6,47,C_BLACK,"Author");
            dtext(62,47,C_BLACK,"forestiger");
        } else if(level<2) settings_list(row,level?index:-1);
        else definition(row,index);
        dupdate();
        key_event_t e=app_key();
        int k=e.key;
        if(k==KEY_EXIT && e.shift) { home=UI_HOME; return; }
        if(k==KEY_MENU && e.shift) return;
        if(k==KEY_EXIT || k==KEY_LEFT) {
            if(level) level--;
            else if(k==KEY_EXIT) return;
            continue;
        }
        if(about) {
            if(k==KEY_EXE || k==KEY_ACON) level=0;
            continue;
        }
        int *cursor=level?&index:&row;
        int n=level?choices(row):ROWS;
        if(k==KEY_UP || k==KEY_DOWN) {
            *cursor=(*cursor+(k==KEY_DOWN?1:n-1))%n;
            continue;
        }
        if(k==KEY_ACON) { level=confirm(row) || row==ABOUT?0:1; index=0; continue; }
        int shortcut=e.alpha || e.shift?-1:keycode_digit(k)-1;
        bool direct=shortcut>=0 && shortcut<n;
        if(direct) *cursor=shortcut;
        if(!level && (k==KEY_EXE || k==KEY_RIGHT || direct)) {
            level=1;
            index=saved(row);
        } else if(level && (k==KEY_EXE || direct)) {
            if(confirm(row)) {
                /* Unwind plots and pending Trace coordinates before touching the pool. */
                if(index && row==CLEAR_VARIABLES) { home=UI_CLEAR_VARIABLES; return; }
                if(index && history_erase()) return;
                if(index) {
                    dclear(C_WHITE); menu_heading("Clear history",0,0);
                    dtext(5,21,C_BLACK,"Could not save");
                    dtext(5,35,C_BLACK,"History kept");
                    dupdate();
                    key_event_t pressed=app_key();
                    if(pressed.shift && pressed.key==KEY_EXIT) home=UI_HOME;
                    return;
                }
            } else cas_set_units(row==0?index:saved(0),row==1?index:saved(1),row==2?index:saved(2));
            level=0;
        } else if(level==1 && row!=ANGLE && !confirm(row) && k==KEY_RIGHT) level=2;
    }
}
key_event_t ui_key(void) {
    if(ui_home()) return (key_event_t){0};
    key_event_t e=app_key();
    if(e.shift && e.key==KEY_MENU) {
        settings();
        return (key_event_t){0}; /* redraw caller without replaying the key */
    }
    if(e.shift && e.key==KEY_EXIT) home=UI_HOME;
    return e;
}
