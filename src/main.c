#include "cas.h"
#include "ui/menu65.h"
#include "ui/settings612.h"
#include "formkey.h"
#include "ui/mathview.h"
#include "graph/graph.h"
#include "ui/templates.h"
#include "ui/entry67.h"
#include "ui/letter66.h"
#include "ui/graphform67.h"
#include "ui/plotitems.h"
#include "ui/history.h"
#include <stdlib.h>
#include <gint/display.h>
#include <gint/keyboard.h>

enum Mode { EDIT, RESULT, ERROR };
static struct {
    char small[192],output[192];
    char *input,*large,*other;
    int cap,row;
    Scroll pan;
    bool saved,other_decimal,graph,alternate;
    int pos, menu, item;
    Scroll scroll,editor;
    enum Mode mode;
} ui;

static bool pending_result;
static void draw_editor(void) {
    /* Settings can be opened with a history row selected. */
    if(!history_has(1)) {
        ui.row=0; ui.saved=false; ui.pan=(Scroll){0};
    }
    const char *answer=ui.output;
    bool decimal=!ui.graph && cas_approx();
    if(ui.graph) answer=cas_graph_get(0);
    if(ui.row) {
        int top=history_draw(ui.row,&ui.pan,0,0,0);
        math_draft(ui.mode==EDIT?ui.input:"",ui.pos,top,&ui.scroll);
        return;
    }
    if(ui.large && ui.mode==RESULT) answer=ui.large;
    if(ui.alternate && ui.mode==RESULT) { answer=ui.other; decimal=ui.other_decimal; }
    int skip=ui.saved;
    ui.scroll.fit=history_space;
    ui.scroll.preview=skip;
    math_view(ui.input,ui.mode==EDIT?NULL:answer,ui.mode==RESULT?-1:ui.pos,
              decimal && strcmp(ui.input,"clear()"),ui.mode==ERROR,&ui.scroll);
    bool latest=ui.mode==RESULT && (ui.saved || pending_result) && strcmp(ui.input,"clear()");
    history_draw(0,0,skip,ui.scroll.preview,latest?ui.scroll.bottom:ui.scroll.preview);
}
static void display(void) {
    ui_blink(-1,0,0);
    dclear(C_WHITE);
    if(ui.menu) menu_draw(ui.menu,ui.item);
    else {
        draw_editor();
        if(history_io_error() || history_readonly() || history_dropped()) {
            /* Leave the last digit intact, even in an 18-column result. */
            static const uint8_t marks[][5]={{6,5,6,5,5},{2,2,2,0,2},{0,0,7,0,0}};
            const uint8_t *mark=marks[history_readonly()?0:history_io_error()?1:2];
            drect(125,0,127,6,C_BLACK);
            for(int y=0;y<5;y++) for(int x=0;x<3;x++)
                if(mark[y]&(4>>x)) dpixel(125+x,1+y,C_WHITE);
        }
    }
    dupdate();
}
static void edit(void) {
    free(ui.large); ui.large=NULL;
    free(ui.other); ui.other=NULL; ui.alternate=false;
    if(ui.mode!=EDIT) ui.scroll=ui.editor;
    ui.graph=false; ui.mode=EDIT; *ui.output=0;
}
static void reset(void) {
    edit();
    if(ui.input!=ui.small) free(ui.input);
    ui.saved=false; ui.row=0; ui.pan=(Scroll){0}; ui.scroll=ui.editor=(Scroll){0};
    ui.input=ui.small; ui.cap=sizeof ui.small;
    *ui.input=0; ui.pos=ui.menu=0;
}
static bool reserve(size_t total) {
    if(total>=CAS_INPUT) {
        ui.mode=ERROR; ui.scroll=(Scroll){0};
        strcpy(ui.output,"Input full");
        return false;
    }
    if(total>=(size_t)ui.cap) {
        int cap=ui.cap;
        while((size_t)cap<=total) cap*=2;
        bool first=ui.input==ui.small;
        char *next=realloc(first?NULL:ui.input,cap>CAS_INPUT?CAS_INPUT:cap);
        if(!next) {
            ui.mode=ERROR; ui.scroll=(Scroll){0};
            history_block();
            strcpy(ui.output,"Input memory");
            return false;
        }
        if(first) strcpy(next,ui.small);
        ui.input=next; ui.cap=cap>CAS_INPUT?CAS_INPUT:cap;
    }
    return true;
}
static void chain(const char *token,int kind,FormUndo *undo) {
    size_t len=strlen(ui.input);
    if(len<30) len=30;
    if(!reserve(len+6<CAS_INPUT?len+6:CAS_INPUT-1)) return;
    const char *exact=cas_approx()?NULL:ui.large?ui.large:ui.output;
    /* Replaying an expression with Ans would use the new register. */
    if(ui.graph || strstr(ui.input,"Ans") || strstr(ui.input,"ans")) strcpy(ui.input,"Ans");
    ui.saved=false;
    if(form_chain(ui.input,&ui.pos,exact,token,kind,undo)) edit();
    else { ui.mode=ERROR; ui.scroll=(Scroll){0}; strcpy(ui.output,"Input full"); }
}
static void insert(const char *s) {
    size_t n=strlen(s),len=strlen(ui.input);
    /* Keep 2*e+3 distinct from the scientific literal 2e+3. */
    if(n==1 && (*s=='e' || *s=='E') && ui.pos &&
       ui.input[ui.pos-1]>='0' && ui.input[ui.pos-1]<='9') {
        s=*s=='E'?"*E":"*e"; n=2;
    }
    if(!reserve(len+n)) return;
    edit();
    memmove(ui.input+ui.pos+n,ui.input+ui.pos,len-ui.pos+1);
    memcpy(ui.input+ui.pos,s,n);
    /* Either the destination or the assignment token may arrive last,
       including through a template or a recalled expression. */
    if(cas_ans_target(ui.input)) {
        memmove(ui.input+ui.pos,ui.input+ui.pos+n,len-ui.pos+1);
        ui.mode=ERROR;
        strcpy(ui.output,"Ans is read-only");
        return;
    }
    ui.pos+=n;
}
/* Selection only hides the editor. Commit the return when something
   is actually inserted, so cancelling a menu keeps the same row. */
static void resume_draft(void) {
    ui.row=0; ui.pan=(Scroll){0};
    if(ui.mode!=EDIT) reset();
}
static void browse(void) {
    bool result=ui.saved && ui.mode==RESULT;
    int x=result?ui.scroll.x:0;
    history_begin_view(result && ui.alternate?ui.other:NULL,ui.other_decimal,x);
    ui.pan=(Scroll){.x=x,.y=-1};
    ui.row=1;
}
static void recall(int key,bool shift,bool alpha) {
    if(key==KEY_FD && !alpha) {
        history_toggle(ui.row,&ui.pan);
        return;
    }
    if(shift && ui.pan.max_y && (key==KEY_UP || key==KEY_DOWN)) {
        ui.pan.y+=key==KEY_UP?-36:36;
        if(ui.pan.y<0) ui.pan.y=0;
    } else if(key==KEY_UP || key==KEY_DOWN) {
        int row=ui.row+(key==KEY_UP?1:-1);
        if(!row || history_has(row)) {
            ui.row=row; ui.pan=(Scroll){.x=history_offset(row),.y=-1};
            if(!row && ui.mode==RESULT) reset();
        }
    } else if(key==KEY_LEFT || key==KEY_RIGHT) {
        int step=shift?106:25;
        ui.pan.x+=key==KEY_RIGHT?step:-step;
    } else if(key==KEY_EXIT || key==KEY_ACON) {
        ui.row=0; ui.pan=(Scroll){0};
    } else if(key==KEY_EXE) {
        const char *s=history_get(ui.row);
        if(!s) return;
        if(s==ui.other) {
            /* Keep the borrowed decimal alive until the copy is done. */
            char *owned=ui.other;
            ui.other=NULL;
            resume_draft();
            insert(owned);
            free(owned);
            return;
        }
        resume_draft();
        /* Leave a draft intact. Protect copied sums and quotients when
           used as an operand, but keep stand-alone copies byte exact. */
        if(*ui.input && graph_kind(s)<0 && strpbrk(s,"+-*/^=") && !strstr(s,":=")) {
            if(!reserve(strlen(ui.input)+strlen(s)+2)) return;
            insert("("); insert(s); insert(")");
        } else insert(s);
    }
}
/* Begin a call with the cursor in its first argument. */
static void begin_call(const char *prefix) {
    char call[16];
    size_t len=strlen(prefix);
    if(len+2>sizeof call) return;
    memcpy(call,prefix,len);
    call[len]=')'; call[len+1]=0;
    insert(call);
    if(ui.mode==EDIT) ui.pos--;
}
static void evaluate(void) {
    if(!*ui.input) return;
    ui.editor=ui.scroll;
    edit(); ui.saved=false;
    View start;
    char *layers;
    int action=graph_command(ui.input,&layers,&start,ui.output,sizeof ui.output);
    if(action==GRAPH_ERROR) { if(strcmp(ui.output,"Cancelled")) ui.mode=ERROR; return; }
    if(action==GRAPH_VALUE) {
        ui.graph=true; ui.mode=RESULT; ui.scroll=(Scroll){.y=-1};
        pending_result=true;
        return;
    }
    if(action==GRAPH_DRAW) {
        bool ok=graph_show(layers,&start,ui.output,sizeof ui.output,ui.input);
        free(layers);
        if(ok) reset();
        else if(strcmp(ui.output,"Cancelled")) ui.mode=ERROR;
        history_dirty(); /* Trace can commit coordinates even on a later render error. */
        return;
    }
    ui.scroll=(Scroll){.y=-1};
    ui.mode=cas_eval_text(ui.input,ui.output,sizeof ui.output,&ui.large)?RESULT:ERROR;
    if(ui.mode==ERROR && !strcmp(ui.output,"Cancelled")) { edit(); return; }
    pending_result=ui.mode==RESULT;
}
static void run(void) {
    history_computing(true);
    evaluate();
    history_computing(false);
    if(ui.mode==ERROR) {
        /* Retain the insertion point and pre-EXE viewport on failure. */
        ui.scroll=ui.editor;
        history_block();
    }
}
static void remember(void) {
    if(!pending_result) return;
    pending_result=false;
    if(ui.mode!=RESULT) return;
    if(ui.graph) ui.saved=history_graph(ui.input,cas_graph_get(0));
    else if(!strcmp(ui.input,"clear()")) history_dirty();
    else {
        ui.saved=history_push(ui.input,ui.large?ui.large:ui.output,cas_approx());
        if(ui.saved && ui.other) history_alternate(ui.other,ui.other_decimal);
    }
}
static void insert_item(const char *s) {
    if(ui.mode==RESULT) reset();
    if(!strcmp(s,"clear()")) { insert(s); return; }
    const char *form=call_form(s);
    if(form) {
        insert(form);
        if(ui.mode==EDIT) {
            const char *first=strchr(form,'(')+1;
            ui.pos-=strlen(first);
            if(*first=='[') ui.pos++;
        }
        return;
    }
    const char *open=strchr(s,'(');
    if(!open) { insert(s); return; }
    char prefix[16];
    size_t length=open-s+1;
    if(length>=sizeof prefix) return;
    memcpy(prefix,s,length);
    prefix[length]=0;
    begin_call(prefix);
}
static void select_item(key_event_t e,FormUndo *undo) {
    /* One physical press per menu step, independent of repeat speed. */
    if(e.type==KEYEV_HOLD) return;
    int menu=ui.menu;
    const char *s=menu_pick(&ui.menu,&ui.item,e.key,menu_shortcut(e));
    if(!s) return;
    if(menu==PLANE || menu==SPACE) {
        const Item *it=plot_item(s,strcspn(s,"("));
        char *cmd=graph_form(it,e.shift && e.key==KEY_EXE);
        if(cmd) {
            if(ui.row) { resume_draft(); history_end_view(); }
            else if(ui.mode==RESULT) reset();
            insert(cmd);
            free(cmd);
        }
        return;
    }
    bool from_history=ui.row!=0;
    if(from_history) { resume_draft(); history_end_view(); }
    if(e.shift && e.key==KEY_EXE) {
        if(!from_history) reset();
        insert(s);
        return;
    }
    if(menu==NUMBERS && !strncmp(s,"fact(",5)) {
        if(ui.mode==RESULT && !strcmp(ui.input,"clear()")) reset();
        if(ui.mode==RESULT) { chain(NULL,FORM_FACTORIAL,undo); return; }
        if(!ui.pos || strchr("([,+-*/^=<>",ui.input[ui.pos-1])) begin_call("fact(");
        else {
            edit();
            size_t len=strlen(ui.input);
            if(!reserve(len+3<CAS_INPUT?len+3:CAS_INPUT-1)) return;
            if(!form_type(ui.input,&ui.pos,FORM_FACTORIAL,undo)) {
                ui.mode=ERROR; strcpy(ui.output,"Input full");
            }
        }
        return;
    }
    insert_item(s);
}
int main(void) {
    reset();
    while(!cas_init()) {
        dclear(C_WHITE);
        dtext(2,2,C_BLACK,"Insufficient memory");
        dtext(2,16,C_BLACK,"EXE: Retry");
        dupdate();
        while(getkey().key!=KEY_EXE) { /* MENU still switches tasks. */ }
    }
    history_start();
    FormUndo undo={0};
    bool warned=false;
    for(;;) {
        int request=ui_take_home();
        if(request==UI_CLEAR_VARIABLES) {
            /* The active plot has committed its last coordinates. Preserve
               the draft, selected history row and any finished result. */
            ui.menu=0;
            cas_clear_variables();
            history_variables_cleared();
            warned=false;
        } else if(request) {
            history_end_view();
            ui.menu=ui.row=0;
            ui.pan=(Scroll){0};
            if(ui.mode!=EDIT) edit();
            if(request==UI_INTERRUPTED) {
                ui.mode=ERROR;
                strcpy(ui.output,"Interrupted");
            }
            undo.after=0;
        }
        display();
        bool dropped=history_dropped();
        remember(); /* The LCD already has the result. No storage calls on EXE. */
        if(!history_readonly()) warned=false;
        if(history_readonly() && !warned) {
            warned=true;
            ui_memory_warning();
            continue;
        }
        if(dropped!=history_dropped()) display();
        key_event_t ev=ui_key();
        if(ui_home() || !ev.key) continue;
        int k=ev.key;
        if(history_readonly()) {
            if(ui.row && k!=KEY_EXE) recall(k,ev.shift,ev.alpha);
            else if(!ui.row && k==KEY_UP && history_has(1)) browse();
            if(!ui.row) history_end_view();
            continue;
        }
        /* EXIT only backs out of a Luma view. At the root even the
           pending template undo stays intact. ui_key owns OS MENU. */
        if(k==KEY_EXIT && !ui.menu && !ui.row && ui.mode==EDIT) continue;
        if(k!=KEY_DEL) undo.after=0;
        if(ui.menu) { select_item(ev,&undo); continue; }
        /* Once a correction starts, dispatch the very first key to
           the draft. Repeated EXE must not re-run a failed command. */
        if(ui.mode==ERROR && k!=KEY_EXE && k!=KEY_EXIT) edit();
        if(k==KEY_OPTN) { ui.menu=OPTIONS; ui.item=0; continue; }
        if(ui.row) {
            recall(k,ev.shift,ev.alpha);
            if(!ui.row) history_end_view();
            continue;
        }
        /* Keep the last successful result available to S-D and chaining.
           Its empty next line is already active. DEL and horizontal keys
           must never silently edit the executed command. */
        if(ui.mode==RESULT && ui.scroll.y==ui.scroll.max_y) {
            if(k==KEY_UP && !ev.shift && history_has(1)) { browse(); continue; }
            if(k==KEY_DEL || ((k==KEY_LEFT || k==KEY_RIGHT) && !ui.scroll.max_x)) continue;
            if(k==KEY_DOWN && !ev.shift) { reset(); continue; }
        }
        if(k==KEY_ACON) { reset(); continue; }
        if(k==KEY_EXIT) { edit(); continue; }
        if(k==KEY_EXE) { if(ui.mode==EDIT) run(); continue; }
        /* Only the command editor owns these bindings. Definitions,
           plot controls, menus and selected history use their own keys. */
        int fn=keycode_function(k);
        if(fn>0) {
            if(ev.alpha || fn>6) continue;
            static const char *const shortcuts[6][2]={
                {"int(,)","int(,,,)"},
                {"diff(,)","dat(,,)"},
                {"diff(,,)","dat(,,,)"},
                {"limit(,,)","solve(,)"},
                {"sum(,,,)","prod(,,,)"},
                {"e","inf"}
            };
            insert_item(shortcuts[fn-1][ev.shift?1:0]);
            continue;
        }
        if(k==KEY_VARS) { ui.menu=VARIABLES; ui.item=0; continue; }
        if(ev.shift && k==KEY_NEG) {
            if(ui.mode==RESULT) reset();
            insert("Ans"); continue;
        }
        if(ev.shift && k==KEY_2) {
            int rows,cols;
            char *filled;
            int room=CAS_INPUT-1-(ui.mode==RESULT?0:(int)strlen(ui.input));
            if(matrix_form(&rows,&cols,&filled,room)) {
                if(ui.mode==RESULT) reset();
                if(filled) {
                    insert(filled);
                    free(filled);
                    continue;
                }
                int len=strlen(ui.input),n=rows*(cols+2)+1;
                if(!reserve(len+n)) continue;
                edit();
                char *p=ui.input+ui.pos;
                memmove(p+n,p,len-ui.pos+1);
                *p++='[';
                for(int i=0;i<rows;i++) {
                    if(i) *p++=',';
                    *p++='[';
                    for(int j=1;j<cols;j++) *p++=',';
                    *p++=']';
                }
                *p=']';
                ui.pos+=2;
            }
            continue;
        }
        if(k==KEY_COMMA && !ev.alpha && ui.mode==EDIT) {
            if(ui.input[ui.pos]==',') {
                ui.pos++;
                continue;
            }
            if(!strncmp(ui.input+ui.pos,"],[",3)) { ui.pos+=3; continue; }
        }
        if(k==KEY_FD && !ev.alpha && *ui.input) {
            /* Evaluate a new expression only once, even if it assigns a
               variable or reads the previous Ans. Never rerun a graph. */
            if(ui.mode==EDIT) run();
            if(ui.mode!=RESULT || ui.graph || !strcmp(ui.input,"clear()")) continue;
            if(!ui.other) {
                ui.other=cas_answer_view(ui.input,ui.large?ui.large:ui.output,&ui.other_decimal);
                if(!ui.other) continue;
                if(ui.saved) history_alternate(ui.other,ui.other_decimal);
            }
            ui.alternate=!ui.alternate;
            ui.scroll=(Scroll){.y=-1};
            continue;
        }
        if(k==KEY_UP || k==KEY_DOWN || k==KEY_LEFT || k==KEY_RIGHT) {
            bool vertical=k==KEY_UP || k==KEY_DOWN;
            if(ui.mode!=EDIT && (vertical || ui.scroll.max_x)) {
                if(vertical) {
                    if(k==KEY_UP && !ui.scroll.y && history_has(1)) { browse(); continue; }
                    int step=ev.shift?45:11;
                    ui.scroll.y+=k==KEY_UP?-step:step;
                    if(ui.scroll.y<0) ui.scroll.y=0;
                }
                else {
                    int step=ev.shift?108:30;
                    ui.scroll.x+=k==KEY_LEFT?-step:step;
                }
                continue;
            }
            edit();
            int dir=k==KEY_UP?FORM_UP:k==KEY_DOWN?FORM_DOWN:k==KEY_LEFT?FORM_LEFT:FORM_RIGHT;
            if(ev.shift && !vertical) ui.pos=k==KEY_LEFT?0:(int)strlen(ui.input);
            else if(!math_move(ui.input,&ui.pos,dir)) {
                if(k==KEY_UP && history_has(1)) browse();
                if(k==KEY_LEFT && ui.pos) ui.pos--;
                if(k==KEY_RIGHT && ui.input[ui.pos]) ui.pos++;
            }
            continue;
        }
        if(k==KEY_DEL && !ui.pos && !strcmp(ui.input,":=")) {
            reset(); continue;
        }
        if(k==KEY_DEL && ui.pos) {
            edit();
            if(form_revert(ui.input,&ui.pos,&undo)) continue;
            if(!form_delete(ui.input,&ui.pos)) {
                memmove(ui.input+ui.pos-1,ui.input+ui.pos,strlen(ui.input+ui.pos)+1);
                ui.pos--;
            }
            continue;
        }
        if(ui.mode==RESULT && !strcmp(ui.input,"clear()")) reset();
        if(!ev.alpha && (k==KEY_FRAC || k==KEY_POWER || k==KEY_SQUARE)) {
            int kind=k==KEY_FRAC?FORM_FRAC:
                     k==KEY_SQUARE?(ev.shift?FORM_ROOT:FORM_SQUARE):FORM_POWER;
            if(k==KEY_POWER && ev.shift) kind=FORM_NROOT;
            if(ui.mode==RESULT && (kind==FORM_ROOT || kind==FORM_NROOT)) reset();
            if(ui.mode==RESULT) { chain(NULL,kind,&undo); continue; }
            edit();
            size_t len=strlen(ui.input);
            if(!reserve(len+9<CAS_INPUT?len+9:CAS_INPUT-1)) continue;
            bool ok=form_type(ui.input,&ui.pos,kind,&undo);
            if(!ok) { ui.mode=ERROR; strcpy(ui.output,"Input full"); }
            continue;
        }
        if(ui.mode!=RESULT && !ev.alpha && !ev.shift && k==KEY_RIGHTP && ui.input[ui.pos]==')') {
            edit();
            if(!form_move(ui.input,&ui.pos,FORM_RIGHT)) ui.pos++;
            continue;
        }
        const char *text=entry_token(ev);
        if(text) {
            if(ui.mode==RESULT && !strchr("+-*/^!",*text)) reset();
            if(ui.mode==RESULT) { chain(text,-1,&undo); continue; }
            if(text[strlen(text)-1]=='(') begin_call(text);
            else insert(text);
        }
    }
}
