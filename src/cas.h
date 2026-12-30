#ifndef CAS_H
#define CAS_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
#include <string.h>
#include <math.h>

/* Handles are valid until the next cas_eval. 0 means no result / end of list.
   Nodes are immutable. Lists are cons(element, tail), matrices lists of rows. */
typedef uint16_t E;
enum Kind {
    NONE, NUM, REAL, VAR, PI, EULER, IMAG, INF,
#ifdef CAS_GIII
    WIDE, BIGLIT,
#endif
    ADD, SUB, MUL, DIV, POW, NEG, EQ, LT, LE, GT, GE, NE,
    SIN, COS, TAN, ASIN, ACOS, ATAN, SINH, COSH, TANH, EXP, LOG, SQRT, ABS,
    FACT, PIECE, PAIR, LIST, ROOTSUM
#ifdef CAS_GIII
    , ERF_FN, ERFI_FN, SINT, CINT, EINT, FRESNEL_C, FRESNEL_S, GAMMA_FN, ZETA_FN, EULERG, FINITE_SUM, SUM_MOMENT, RAY_VALUE, POLE_TRACE, ALG_ROOT, DIRAC, STEP, FINITE_PRODUCT, NO_DIAG, DIVERGES, NO_REAL, NO_SOLUTION, SUBSCRIPT, MIN_FN, MAX_FN, SOLUTION_TABLE, GAMMA_UPPER, GAMMA_STAR, REM77, CONJ_FN, RE_FN, IM_FN, TAYLOR710, PSI720
#endif
};
/* Reading a node observes the current pool, including reindexing. */
#if defined(CAS_GIII) && defined(__GNUC__)
#define CAS_READONLY __attribute__((pure))
#define CAS_NORETURN __attribute__((noreturn))
#else
#define CAS_READONLY
#define CAS_NORETURN
#endif
int op(E e) CAS_READONLY;
/* Read one immutable node once. Atoms have two null children. */
typedef struct { E x,y; int kind; } CasView;
CasView cas_view(E e) CAS_READONLY;
int cas_exact_num(E e) CAS_READONLY; /* zero for non-NUM atoms and operators */
int cas_exact_den(E e) CAS_READONLY; /* positive for NUM, zero for every other kind */
E left(E e) CAS_READONLY;
E right(E e) CAS_READONLY;
int num(E e) CAS_READONLY;   /* numerator of NUM */
int den(E e) CAS_READONLY;   /* positive denominator of NUM */
char letter(E e) CAS_READONLY;
E integer(int v);
E rat(int p,int q);
E rational64(int64_t p,int64_t q);
double scalar(E e); /* NUM or REAL */
E real(double v);
E var(char c); /* lower-case */
E node(int kind,E a,E b); /* raw node, includes node(PI,0,0), etc */
E unary(int kind,E a); /* simplified */
E binary(int kind,E a,E b); /* simplified */
E add(E a,E b);
E sub(E a,E b);
E mul(E a,E b);
E divide(E a,E b);
E power(E a,E b);
E neg(E a);
/* Shared expression constructors. Keep the original arithmetic order. */
E cas_scale(int n,E a);
E cas_pow_int(E a,int n);
E cas_add_mul(E a,E b,E c);
E cas_sub_mul(E a,E b,E c);
E cas_log_abs(E a);
E cas_pi(void);
E cons(E item,E tail);
E list(const E *items,int n);
int length(E seq);
E nth(E seq,int i); /* 0 based */
E piece(E condition,E yes,E no); /* PIECE(condition, PAIR(yes,no)) */
bool same(E a,E b) CAS_READONLY;
bool isint(E a,int v) CAS_READONLY;
#ifdef CAS_GIII
/* The first four pool handles always represent -1, 0, 1, 2.
   Keep variable arguments and function pointers on the normal path. */
enum { CAS_FIXED_BIAS=2, CAS_FIXED_COUNT=4 };
#if defined(__GNUC__) && !defined(CAS_POOL_IMPL)
static inline __attribute__((always_inline)) E cas_fixed_integer(int v) {
    if(__builtin_constant_p(v) && v>=-1 && v<=2) return (E)(v+CAS_FIXED_BIAS);
    return integer(v);
}
static inline __attribute__((always_inline)) bool cas_fixed_isint(E e,int v) {
    if(__builtin_constant_p(v) && v>=-1 && v<=2) return e==(E)(v+CAS_FIXED_BIAS);
    return isint(e,v);
}
#define integer(...) cas_fixed_integer(__VA_ARGS__)
#define isint(...) cas_fixed_isint(__VA_ARGS__)
#endif
#endif
bool depends(E f,E x);
E subst(E f,E x,E value);
double numeric(E f,E x,double value); /* NAN if unavailable. x=0: no substitution */
#ifdef CAS_GIII
/* A constant evaluation needs only its expression. Keep the usual ABI
   for actual substitutions and when passing the function by address. */
double cas_numeric_constant(E f);
#if defined(__GNUC__)
static inline __attribute__((always_inline)) double cas_numeric_eval(E f,E x,double v) {
    if(__builtin_constant_p(x) && x==0 && __builtin_constant_p(v) && v==0)
        return cas_numeric_constant(f);
    return numeric(f,x,v);
}
#define numeric(...) cas_numeric_eval(__VA_ARGS__)
#endif
#endif
CAS_NORETURN E fail(const char *msg); /* nonlocal exit, static ASCII string */
#ifdef CAS_GIII
/* An unresolved condition can have a non-existent value on one branch.
   Signal the error only after that branch is actually selected. */
/* Defer operations whose operands can be singular only in an
   inactive branch. Re-evaluation after selection still reports them. */
double cas_condition_value(E condition);
static inline bool cas_hold_op(int k,E a,E b) {
    if(k==MIN_FN || k==MAX_FN || k==GAMMA_UPPER || k==GAMMA_STAR || k==PSI720) return true;
    if(!b && (op(a)==NUM || op(a)==REAL || op(a)==WIDE)) {
        if(k==GAMMA_FN || k==FACT) {
            double y=scalar(a);
            if(k==GAMMA_FN) return y<=0 && y==floor(y);
            return y<0 || floor(y)!=y;
        }
        if(k==ZETA_FN) return scalar(a)<=1;
        if(k==CINT || k==EINT) return scalar(a)==0;
    }
    if(k<ADD || k>POW) return false;
    return op(a)==INF || op(b)==INF || (op(a)==NEG && op(left(a))==INF)
        || (op(b)==NEG && op(left(b))==INF);
}
static inline E cas_branch_error(int k) {
    return fail(k==NO_SOLUTION?"No solution":k==NO_REAL?"No real interval":k==NO_DIAG?"Not diagonalizable":"Diverges");
}
#endif
int mark(void) CAS_READONLY;
typedef struct { int pool,mem; } CasCheckpoint;
CasCheckpoint cas_checkpoint(void) CAS_READONLY;
void cas_rewind(int mem,int saved); /* release scratch before rewinding the pool */
void rewind_pool(int saved); /* invalidate all nodes since mark */
void tick(void); /* check cancellation/budget in long loops */

/* Modules return 0 if the name isn't theirs. */
E algebra(const char *name,E *a,int n);
int poly_roots(const E *coef,int degree,E *out);
E matrix(const char *name,E *a,int n);
E mat_binary(int kind,E x,E y);
int mat_rref(E *a,int rows,int cols);
E transforms(const char *name,E *a,int n);
E definite(E f,E x,E lo,E hi);
E calculus(E f,E x);
E split_piece(E f,E x);
E diff(E f,E x);
E analysis(const char *name,E *a,int n);
E arithmetic(const char *name,E *a,int n);
void render_expr(E e,char *out,int size);
void cas_decimal(char out[24],double x);
#ifdef CAS_GIII
void cas_integral_decimal(char out[24],double x);
extern bool cas_integral_digits;
E cas_read_slot(char c);
E cas_csolve79(E equation,E x);
E cas_part79(int kind,E value);
#endif
E parse(const char *s,int *assignment);
E lookup(char name);
const char *op_name(int kind);
int prec(int kind);

#ifdef CAS_GIII
/* Addressable sizes. The editor and renderer grow buffers only on demand. */
#define CAS_INPUT 65536
#define GRAPH_LETTERS "XYQPRUVT"
#define CAS_OUTPUT (384*1024)
#define CAS_GRID ((CAS_INPUT-4)/2)
bool cas_take_break(void);
bool cas_take_home(void);
bool cas_degrees(void);
enum { FT_UNSCALED, FT_SYMMETRIC, FT_FORWARD, FT_CYCLES };
int cas_fourier_mode(void);
int cas_dft_mode(void);
void cas_set_units(bool degrees,int fourier,int dft);
E integer64(int64_t v);
E cas_input_ratio713(E n,E d);
bool cas_scalar_input(E f);
E cas_pick(E value,E index,bool guarded);
E cas_solution_table(E count,E data);
E cas_solution_pick(E table,int64_t index);
bool wave_zero(E f);
bool cas_ans_target(const char *s);
E cas_answer(void); /* latest successful result, initially zero */
/* Display only. Caller frees the returned text, NULL means no change. */
E parse_saved_answer(const char *text);
char *cas_history_view(const char *input,const char *answer,bool angle,bool precise,bool *decimal);
char *cas_answer_view(const char *input,const char *answer,bool *decimal);
E cas_other_form(E f,const char *input);
E cas_finite_sum(E f,E x,E a,E b);
E cas_sum_factorial(E n);
int64_t num64(E e);
bool cas_eval_text(const char *src,char *out,int size,char **extra);
void render_text(E e,char *out,int size,char **extra);
#else
#define CAS_INPUT 192
#define CAS_OUTPUT 1024
#endif
bool cas_init(void);
#if defined(CAS_GIII) && defined(LUMA_SAVE)
bool cas_save_registers(void);
bool cas_load_registers(void);
#endif
bool cas_eval(const char *src,char *out,int size);
void cas_clear(void);
#ifdef CAS_GIII
/* No live evaluation or pending Trace stores. Keeps Ans. */
void cas_clear_variables(void);
#endif
int cas_peak(void);
#ifdef CAS_PROFILE
bool cas_storage_clean(void);
#endif
bool cas_approx(void);
#ifdef CAS_GIII
E cas_series(const char *name,E *args,int count);
E *cas_dense_poly(E f,E x,int *degree);
int polynomial_order(E f,E x);
E cas_numeric_scalar(E f);
typedef struct { double x,y; } CasRoot;
CasRoot cas_unit720(int n);
bool cas_wave720(int k,CasRoot a,CasRoot *out);
bool cas_complex_psi720(double order,CasRoot z,E arg,CasRoot *out);
E cas_psi720(E order,E z);
int cas_ray_series(E info,CasRoot z,double a,CasRoot *out);
bool cas_ray_safe(E info,CasRoot z,double a,CasRoot value);
void cas_polynomial_zeros(E *coeff,int n,CasRoot *roots);
double cas_root_sum_value(E f,E x,double v);
E cas_constant_integral(E f,E x);
E cas_parameter_sum(E p,E q,E t);
E cas_simple_parameters(E *p,int m,E *q,int n,E t,E *at_zero);
void cas_check_specialization(E q);
E cas_parameter_diff(E p,E q,E t,E x);
E cas_risch(E f,E x,bool *proved);
bool cas_squarefree(E *a,int degree);
E sum_extended(E f,E x,E lo,E hi);
E zeta_integer(int n);
double zeta_value(double s);
double special_value(int k,double x);
E special_apply(int k,E x);
E special_derivative(int k,E v,E d);
E special_primitive(E f,E x);
E special_definite(E f,E x,E lo,E hi);
E sinc_integral(E f,E x,E w,bool laplace);
E parse_formula(const char *s,const char *locals);
E parse_formula_watch(const char *s,const char *locals,char target,uint8_t *used);
double apply_real(int kind,double a,double b);
/* A plot keeps using its original variable bindings until EXIT.
   Batch the pending scalar stores as named roots, preserving Ans. */
typedef struct { E slot[26]; } CasStores;
bool cas_store_point(CasStores *stores,const char names[3],const double xyz[3],char *err,int size);
void cas_store_commit(CasStores *stores);
const char *cas_graph_get(char name); /* 0 denotes Ans */
void cas_graph_commit(char name,char *owned);
bool cas_task(void (*task)(void *),void *context,char *err,int size);
#endif
#endif
