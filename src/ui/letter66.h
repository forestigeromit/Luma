#ifndef LETTER66_H
#define LETTER66_H
#include <gint/keyboard.h>
static inline int alpha_index(int key) {
    static const unsigned char alpha[]={
        KEY_XOT,KEY_LOG,KEY_LN,KEY_SIN,KEY_COS,KEY_TAN,KEY_FRAC,KEY_FD,
        KEY_LEFTP,KEY_RIGHTP,KEY_COMMA,KEY_ARROW,KEY_7,KEY_8,KEY_9,KEY_4,
        KEY_5,KEY_6,KEY_MUL,KEY_DIV,KEY_1,KEY_2,KEY_3,KEY_ADD,KEY_SUB,KEY_0
    };
    for(int i=0;i<26;i++) if(alpha[i]==key) return i;
    return -1;
}
static inline char alpha_letter(int key) {
    int i=alpha_index(key);
    return i<0?0:i==4?'E':i==8?'I':'a'+i;
}
/* Menu letters identify physical keys regardless of how the
   corresponding algebraic variable is encoded in a formula. */
static inline int menu_shortcut(key_event_t e) {
    if(!e.alpha) return e.shift?-1:keycode_digit(e.key)-1;
    int i=alpha_index(e.key);
    return i<0?-1:9+i;
}
#endif
