#include "graph.h"
#include "guard62.h"
#include "functions67.h"
#include <stdlib.h>

/* A stored value is the expanded sum of the original layer commands.
   Resolve graph names at definition time, scalar parameters at draw time. */
typedef struct {
    const char *s;
    char *result;
    View *view;
    bool draw;
} Command;

static const char *skip(const char *s) {
    while(*s==' ' || *s=='\t' || *s=='\n' || *s=='\r') s++;
    return s;
}
static char fold(char c) { return c>='A' && c<='Z'?c+32:c; }
static bool is_letter(char c) { c=fold(c); return c>='a' && c<='z'; }
static const char *reference(const char **cursor) {
    const char *s=*cursor;
    if(!is_letter(*s) || strchr(GRAPH_LETTERS,*s)) return NULL;
    if(fold(*s)=='a' && fold(s[1])=='n' && fold(s[2])=='s' && !is_letter(s[3])) {
        *cursor=s+3;
        return cas_graph_get(0);
    }
    if(is_letter(s[1]) || cas_letter_constant(*s)) return NULL;
    *cursor=s+1;
    return cas_graph_get(fold(*s));
}
/* Scan only to a top-level comma or close. The regular formula parser
   checks delimiter matching and operand types inside each field. */
static const char *field_end(const char *s) {
    int depth=0;
    for(;*s;s++) {
        if(*s=='(' || *s=='[') depth++;
        if(*s==',' && !depth) break;
        if(*s==')' || *s==']') {
            if(!depth) break;
            depth--;
        }
    }
    if(depth) fail("Missing closing )");
    return s;
}
static E option(const char **cursor) {
    const char *p=skip(*cursor+1),*end=field_end(p);
    *cursor=end;
    if(p==end) return 0;
    char *s=scratch(end-p+1);
    memcpy(s,p,end-p); s[end-p]=0;
    int assignment=-1;
    E value=parse(s,&assignment);
    if(assignment>=0) fail("Draw: no assignment");
    return cas_plain(value);
}
static double coordinate(E f) {
    double v;
    if(graph_needs_complex713(f)) {
        if(!graph_real713(f,0,0,0,0,&v)) fail("Draw: real number");
    } else v=numeric(f,0,0);
    if(!isfinite(v) || fabs(v)>1e7 || op(f)==LIST || (op(f)>=EQ && op(f)<=NE))
        fail("Draw: real number");
    return v;
}
static void options(const char *p,View *v,int kind) {
    graph_reset(v,kind);
    if(*p==',') {
        E pos=option(&p);
        if(pos) {
            if(op(pos)!=LIST || !right(pos) || op(right(pos))!=LIST || right(right(pos)))
                fail("Center: [x,y]");
            v->cx=coordinate(left(pos));
            v->cy=coordinate(left(right(pos)));
        }
        if(*p==',') {
            E unit=option(&p);
            if(unit) {
                double x=coordinate(unit);
                if(kind>=G_SPHERE?(x<4 || x>140):(x<.01 || x>12000))
                    fail("Draw: invalid scale");
                v->scale=x;
            }
        }
    }
    if(*p!=')' || *skip(p+1)) fail("Draw: arguments");
}
/* Parentheses in a sum need just a depth counter. Count the required
   bytes before reserving the only persistent copy of a definition. */
static void expand(void *arg) {
    Command *c=arg;
    for(int pass=0;pass<2;pass++) {
        const char *p=c->s;
        int groups=0;
        size_t used=0;
        for(;;) {
            while(*p=='(') { groups++; p=skip(p+1); }
            const char *data=p;
            size_t n;
            if(graph_kind(p)>=0) {
                p=field_end(strchr(p,'(')+1);
                if(*p==',') {
                    do { p=field_end(p+1); } while(*p==',');
                }
                if(*p!=')') fail("Plot: arguments");
                n=++p-data;
            } else {
                data=reference(&p);
                if(!data) fail("Graph required");
                n=strlen(data);
            }
            if(used+n+!!used>=CAS_INPUT) fail("Graph too long");
            if(used) {
                if(pass) c->result[used]='+';
                used++;
            }
            if(pass) memcpy(c->result+used,data,n);
            used+=n;
            p=skip(p);
            while(groups && *p==')') { groups--; p=skip(p+1); }
            if(*p!='+') break;
            p=skip(p+1);
        }
        if(groups) fail("Missing closing )");
        if(!c->draw && *p) fail("Graphs: + only");
        if(!pass) {
            c->result=malloc(used+1);
            if(!c->result) fail("Graph memory");
        } else {
            c->result[used]=0;
            if(c->draw) options(p,c->view,graph_kind(c->result));
        }
    }
}
int graph_command(const char *input,char **out,View *start,char *err,int size) {
    const char *s=skip(input);
    char target=0;
    *out=NULL;
    if(cas_ans_target(s) || (is_letter(*s) && *skip(s+1)=='(' && strchr(s,':'))) return GRAPH_NONE;
    if(is_letter(*s) && *skip(s+1)==':') {
        const char *p=skip(skip(s+1)+1);
        if(*p!='=' || cas_letter_constant(*s)) return GRAPH_NONE;
        if(strchr(GRAPH_LETTERS,*s)) return GRAPH_NONE;
        target=fold(*s);
        s=skip(p+1);
    }
    bool draw=!strncmp(s,"draw",4) && *skip(s+4)=='(';
    if(draw) {
        if(target) return GRAPH_NONE;
        s=skip(skip(s+4)+1);
    } else {
        const char *p=s;
        while(*p=='(') p=skip(p+1);
        if(graph_kind(p)<0 && !reference(&p)) return GRAPH_NONE;
    }
    Command cmd={s,NULL,start,draw};
    if(strlen(input)>=CAS_INPUT) {
        if(size>0) { strncpy(err,"Input too long",size-1); err[size-1]=0; }
        return GRAPH_ERROR;
    }
    if(!cas_task(expand,&cmd,err,size) || (draw && !graph_check(cmd.result,err,size))) {
        free(cmd.result);
        return GRAPH_ERROR;
    }
    if(draw) { *out=cmd.result; return GRAPH_DRAW; }
    if(!graph_capture(&cmd.result,target,err,size)) {
        free(cmd.result);
        return GRAPH_ERROR;
    }
    cas_graph_commit(target,cmd.result);
    return GRAPH_VALUE;
}
