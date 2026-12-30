#include "entry67.h"
#include "letter66.h"
#include <stddef.h>
const char *entry_token(key_event_t e) {
    static char token[2];
    int k=e.key;
    if(e.alpha && (token[0]=alpha_letter(k))) return token;
    if(e.shift) {
        switch(k) {
        case KEY_NEG:return "Ans";
        case KEY_0:return "i";
        case KEY_LOG:return "10^(";
        case KEY_LN:return "exp(";
        case KEY_SIN:return "asin(";
        case KEY_COS:return "acos(";
        case KEY_TAN:return "atan(";
        case KEY_EXP:return "pi";
        case KEY_ADD:case KEY_LEFTP:return "[";
        case KEY_SUB:case KEY_RIGHTP:return "]";
        case KEY_MUL:return "<";
        case KEY_DIV:return ">";
        case KEY_DOT:case KEY_ARROW:return "=";
        case KEY_XOT:return "y";
        }
    }
    int d=keycode_digit(k);
    if(d>=0) { token[0]='0'+d; return token; }
    switch(k) {
    case KEY_XOT:return "x";
    case KEY_LOG:return "log(";
    case KEY_LN:return "ln(";
    case KEY_SIN:return "sin(";
    case KEY_COS:return "cos(";
    case KEY_TAN:return "tan(";
    case KEY_COMMA:return ",";
    case KEY_LEFTP:return "(";
    case KEY_RIGHTP:return ")";
    case KEY_ADD:return "+";
    case KEY_NEG:case KEY_SUB:return "-";
    case KEY_MUL:return "*";
    case KEY_DIV:return "/";
    case KEY_ARROW:return ":=";
    case KEY_EXP:return "*10^";
    case KEY_DOT:return ".";
    default:return NULL;
    }
}
