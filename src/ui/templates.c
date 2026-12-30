#include "templates.h"
#include "settings612.h"
#ifdef LUMA_SAVE
#include "history.h"
#endif
#include "cas.h"
#include <string.h>
#include <gint/display.h>
#include <gint/keyboard.h>

#include "entry67.h"
#include "letter66.h"
#include "mathview.h"
#include "menu65.h"
#include "integrate.h"
#include "guard62.h"
#include <stdlib.h>

/* Both formula editors accept scalar templates from the main catalog. */
const char *entry_choose(int *menu,int *index,key_event_t ev,char prefix[16]) {
    /* One physical press per menu step, independent of repeat speed. */
    if(ev.type==KEYEV_HOLD) return NULL;
    int old=*menu;
    const char *s=menu_pick(menu,index,ev.key,menu_shortcut(ev));
    if(!s || old==PLANE || old==SPACE || old==GRAPHS || !strncmp(s,"draw(",5) ||
       !strcmp(s,"clear()")) return NULL;
    if(ev.shift && ev.key==KEY_EXE) return s;
    const char *form=call_form(s);
    if(form) return form;
    const char *p=strchr(s,'(');
    if(!p) return s;
    if(p-s>=15) return NULL;
    memcpy(prefix,s,p-s+1);
    prefix[p-s+1]=0;
    return prefix;
}

/* cap counts the terminator. A vertical boundary is returned to the
   caller so it can move to the next field instead of losing the caret. */
bool entry_edit(char *s,int cap,int *pos,FormUndo *undo,key_event_t ev,const char *custom)
{
    int k=ev.key,len=strlen(s),p=*pos;
    if(k!=KEY_DEL && undo) undo->after=0;
    if(p<0 || p>len || len>=cap) return false;
    if(k==KEY_LEFT || k==KEY_RIGHT || k==KEY_UP || k==KEY_DOWN) {
        if(ev.shift && (k==KEY_LEFT || k==KEY_RIGHT)) {
            *pos=k==KEY_LEFT?0:len;
            return true;
        }
        int dir=k==KEY_LEFT?FORM_LEFT:k==KEY_RIGHT?FORM_RIGHT:k==KEY_UP?FORM_UP:FORM_DOWN;
        if(math_move(s,pos,dir)) return true;
        if(k==KEY_LEFT && p) { (*pos)--; return true; }
        if(k==KEY_RIGHT && p<len) { (*pos)++; return true; }
        return false;
    }
    if(k==KEY_DEL) {
        if(form_revert(s,pos,undo)) return true;
        if(!p) return false;
        if(!form_delete(s,pos)) {
            memmove(s+p-1,s+p,len-p+1);
            (*pos)--;
        }
        return true;
    }
    if(!custom && !ev.alpha) {
        if(k==KEY_COMMA) {
            if(s[p]==',') { (*pos)++; return true; }
            if(!strncmp(s+p,"],[",3)) { *pos+=3; return true; }
        }
        if(k==KEY_RIGHTP && !ev.shift && s[p]==')') {
            if(!form_move(s,pos,FORM_RIGHT)) (*pos)++;
            return true;
        }
        if(k==KEY_FRAC || k==KEY_POWER || k==KEY_SQUARE) {
            int kind=k==KEY_FRAC?FORM_FRAC:k==KEY_SQUARE?(ev.shift?FORM_ROOT:FORM_SQUARE):
                      (ev.shift?FORM_NROOT:FORM_POWER);
            return (len+9<cap || cap>=CAS_INPUT) && form_type(s,pos,kind,undo);
        }
    }
    const char *text=custom?custom:entry_token(ev);
    if(!text || !*text) return false;
    if((*text=='e' || *text=='E') && !text[1] && p && s[p-1]>='0' && s[p-1]<='9')
        text=*text=='e'?"*e":"*E";
    int n=strlen(text),close=text[n-1]=='(';
    if(len+n+close>=cap) return false;
    memmove(s+p+n+close,s+p,len-p+1);
    memcpy(s+p,text,n);
    if(close) s[p+n]=')';
    const char *open=custom && text[n-1]==')'?strchr(text,'('):NULL;
    *pos=p+(open?(int)(open-text+1)+(open[1]=='['):n);
    return true;
}

/* All temporary strings surviving a CAS error live in this caller-owned
   object. Only a complete, scalar-valued grid is ever offered for editing. */
typedef struct {
    int rows,cols,room,used,cap;
    const char *formula;
    char *out,*large;
} Fill;

static void append(Fill *f,const char *s)
{
    int n=strlen(s);
    if(n>f->room-f->used) fail("Input full");
    if(f->used+n>=f->cap) {
        int size=f->cap?2*f->cap:96;
        if(size<=f->used+n) size=f->used+n+1;
        if(size>f->room+1) size=f->room+1;
        char *out=realloc(f->out,size);
        if(!out) fail("Input memory");
        f->out=out; f->cap=size;
    }
    memcpy(f->out+f->used,s,n+1);
    f->used+=n;
}

/* Substitute parenthesized coordinates BEFORE parsing. This also permits
   indices of assigned matrices and avoids binding any ordinary letter. */
static void fill_matrix(void *context)
{
    Fill *f=context;
    int cap=1;
    for(const char *s=f->formula;*s;s++)
        cap+=(*s=='X' || *s=='Y')?7:1;
    if(cap>CAS_INPUT) cap=CAS_INPUT;
    char *input=scratch(cap);
    CasCheckpoint check_saved=cas_checkpoint();
    int saved=check_saved.pool,mem=check_saved.mem;
    append(f,"[");
    for(int y=0;y<f->rows;y++) {
        append(f,y?",[":"[");
        for(int x=0;x<f->cols;x++) {
            tick();
            if(x) append(f,",");
            char *p=input;
            for(const char *s=f->formula;*s;s++) {
                if(*s=='X' || *s=='Y') {
                    char digits[5];
                    int n=*s=='X'?x:y,m=0;
                    do { digits[m++]='0'+n%10; n/=10; } while(n);
                    if(p-input+m+2>=cap) fail("Input full");
                    *p++='(';
                    while(m) *p++=digits[--m];
                    *p++=')';
                } else {
                    if(p-input+1>=cap) fail("Input full");
                    *p++=*s;
                }
            }
            *p=0;
            int assignment=-1;
            E value=cas_plain(parse(input,&assignment));
            if(assignment>=0 || !cas_scalar_input(value) || contains_kind(value,INF))
                fail("Need scalar");
            char small[64];
            render_text(value,small,sizeof small,&f->large);
            append(f,f->large?f->large:small);
            free(f->large); f->large=NULL;
            cas_rewind(mem,saved);
        }
        append(f,"]");
    }
    append(f,"]");
}

static char *matrix_values(const char *s,int rows,int cols,int room,bool *cancelled)
{
    if(!*s || strchr(s,':')) return NULL;
    Fill f={.formula=s,.rows=rows,.cols=cols,.room=room};
    char error[24];
    if(cas_task(fill_matrix,&f,error,sizeof error)) return f.out;
    *cancelled=!strcmp(error,"Cancelled");
    free(f.large);
    free(f.out);
    return NULL;
}

static void matrix_panel(const int size[2],int field,const char *s,int pos,Scroll *pan,
                         const char *error)
{
    dclear(C_WHITE);
    menu_heading("Define matrix",0,0);
    for(int i=0;i<2;i++) {
        int x=i?59:0,end=i?127:56,ink=i==field?C_WHITE:C_BLACK;
        if(i==field) drect(x,12,end,21,C_BLACK);
        menu_text(x+3,14,i?"Columns":"Rows",ink);
        int pos=x+(i?33:22);
        if(size[i]>=0) dprint(pos,13,ink,"%d",size[i]);
        else dtext(pos,13,ink,"_");
    }
    if(field==2) drect(0,23,35,31,C_BLACK);
    menu_text(3,24,"Formula",field==2?C_WHITE:C_BLACK);
    if(error) menu_text(40,24,error,C_BLACK);
    entry_draw(s,field==2?pos:-1,0,32,53,pan);
    entry_axis(6,59,'X'); entry_axis(27,59,'Y');
    dupdate();
}

bool matrix_form(int *rows,int *cols,char **filled,int room)
{
    int size[2]={2,2},field=0,pos=0,cap=64,menu=0,index=0;
    bool replace=true,ok=false,over=false;
    char *s=calloc(cap,1);
    if(!s) return false;
    const char *error=NULL;
    FormUndo undo={0};
    Scroll pan={0};
    for(;;) {
        bool fits=size[0]>0 && size[1]>0 && size[0]<=(room-1)/(2*size[1]+2);
        if(menu) { dclear(C_WHITE); menu_draw(menu,index); dupdate(); }
        else matrix_panel(size,field,s,pos,&pan,error);
        key_event_t e=ui_key();
        if(ui_home()) break;
        if(!e.key) continue;
        int k=e.key;
        const char *token=NULL;
        char prefix[16];
        error=NULL;
        if(menu) {
            token=entry_choose(&menu,&index,e,prefix);
            if(!token) continue;
            if(strpbrk(token,GRAPH_LETTERS)) { error="Graph variable only"; continue; }
        } else if(k==KEY_OPTN || k==KEY_VARS) {
            menu=k==KEY_OPTN?OPTIONS:VARIABLES;
            field=2; index=0; undo.after=0;
            continue;
        } else if(k==KEY_EXIT) break;
        else if(k==KEY_ACON) {
            if(field==2) {
                *s=0; pos=0; over=false;
                pan=(Scroll){0};
            } else size[field]=2;
            replace=true;
            undo.after=0;
            continue;
        }
        else if(k==KEY_EXE) {
            if(!fits) { error="Check dimensions"; continue; }
            *rows=size[0]; *cols=size[1];
            bool cancelled=false;
            *filled=over?NULL:matrix_values(s,*rows,*cols,room,&cancelled);
            ok=!cancelled;
            break;
        }
        if(k==KEY_F1 || k==KEY_F2) field=2;
        if(field==2) {
            if(k==KEY_F1 || k==KEY_F2) token=k==KEY_F1?"X":"Y";
            size_t need=strlen(s)+(token?strlen(token)+3:10);
            if(need>(size_t)cap && cap<CAS_INPUT) {
                int n=cap;
                while(need>(size_t)n && n<CAS_INPUT) n*=2;
                char *larger=realloc(s,n);
                if(larger) { s=larger; cap=n; }
            }
            if(entry_edit(s,cap,&pos,&undo,e,token)) {
                if(k==KEY_DEL) over=false;
                continue;
            }
            if(k!=KEY_UP && k!=KEY_DOWN) {
                if(need>(size_t)cap && k!=KEY_LEFT && k!=KEY_RIGHT && k!=KEY_DEL) {
                    error="Formula full";
                    over=true;
                }
                continue;
            }
        } else {
            int d=keycode_digit(k);
            if(k==KEY_DEL) {
                if(size[field]>=0) size[field]=size[field]<10?-1:size[field]/10;
                replace=false;
                continue;
            }
            if(d>=0 && !e.alpha) {
                if(replace || size[field]<0) size[field]=d;
                else if(size[field]<100000) size[field]=10*size[field]+d;
                else error="Check dimensions";
                replace=false;
                continue;
            }
        }
        if(k==KEY_UP || k==KEY_LEFT) field=(field+2)%3;
        else if(k==KEY_DOWN || k==KEY_RIGHT || k==KEY_COMMA) field=(field+1)%3;
        replace=true;
        undo.after=0;
    }
    free(s);
    return ok;
}

#include "axis66.h"

void coordinate_form(CasStores *set,const double xyz[3],int n) {
    char target[3]={0},error[32]={0};
    int row=0;
    for(;;) {
        dclear(C_WHITE);
        menu_heading("Store coordinates",0,0);
        for(int i=0;i<n;i++) {
            int y=(n==2?18:13)+i*(n==2?17:13);
            int ink=row==i?C_WHITE:C_BLACK;
            if(i==row) drect(0,y,127,y+11,C_BLACK);
            char label[2]={"XYZ"[i],0},name[2]={target[i],0},value[24];
            dtext(4,y+2,ink,label);
            if(isfinite(xyz[i])) cas_decimal(value,xyz[i]);
            else strcpy(value,"?");
            for(int j=0;value[j] && j<20;j++) plot_glyph(15+4*j,y+3,value[j],ink);
            dline(96,y+5,105,y+5,ink);
            dline(102,y+2,105,y+5,ink);
            dline(102,y+8,105,y+5,ink);
            drect_border(110,y+1,123,y+10,C_NONE,1,ink);
            if(*name) {
                if(*name=='E' || *name=='I') *name+='a'-'A';
                dtext(114,y+2,ink,name);
            }
        }
        if(*error) dtext(3,55,C_BLACK,error);
        dupdate();
        key_event_t ev=ui_key();
        if(ui_home()) return;
        if(!ev.key) continue;
        int key=ev.key;
        *error=0;
        if(key==KEY_EXIT) return;
        if(key==KEY_EXE) {
            if(cas_store_point(set,target,xyz,error,sizeof error)) {
#ifdef LUMA_SAVE
                if(target[0] || target[1] || target[2]) history_dirty();
#endif
                return;
            }
            continue;
        }
        if(key==KEY_UP || key==KEY_LEFT) row=(row+n-1)%n;
        else if(key==KEY_DOWN || key==KEY_RIGHT || (key==KEY_COMMA && !ev.alpha)) row=(row+1)%n;
        else if(key==KEY_DEL || key==KEY_ACON) target[row]=0;
        else {
            char c=ev.alpha?alpha_letter(key):key==KEY_XOT?(ev.shift?'y':'x'):0;
            if(ev.shift && key==KEY_0) strcpy(error,"Reserved letter i");
            else if(!c) strcpy(error,"Choose a letter");
            else target[row]=c;
        }
    }
}
