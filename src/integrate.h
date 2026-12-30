#ifndef CAS_INTEGRATE_H
#define CAS_INTEGRATE_H
#include "cas.h"

/* The polynomial routines return coefficients in ascending order. */
bool rational_parts(E f,E x,E *p,int *m,E *q,int *n);
void rational_cancel(E *p,int *m,E *q,int *n);
E rational_int(E f,E x);
#ifdef CAS_GIII
E risch_const68(E f);
bool risch_const_zero68(E f);
E risch_cover68(E f,E x);
E risch_pull68(E f,E x);
E risch_mixed68(E f,E x,bool *proved);
E risch_power_exp(E f,E x);
E risch_power_poly(E f,E x,bool *proved);
E risch_real_rate67(E f,E x,bool *proved);
E risch_split67(E f,E x);
E cas_pi_turns(E f);
E cas_index_fold(int kind,E f,E x,E lo,E hi);
E cas_trig_series(E f,E x,E L,E width,E scale,int count);
E cas_trig_param(E f,E x,E lo,E hi);
E cas_fresnel620(E f,E x,E lo,E hi);
E cas_wave_numeric620(E f,E x,E lo,E hi);
E cas_param_interval(E f,E x,E lo,E hi);
E cas_param_tail(E f,E x,E lo,E hi);
E cas_quadratic_center(E f,E x,E derivative,E a);
E cas_wave_laplace(E f,E x,E s);
E cas_log_moment_primitive(E f,E x);
E cas_log_moment_diff(E a,E b,E x);
#endif
E risch_log_product(E f,int scale);
int cas_strict_sign(E c); /* -1 or 1 when proved, 0 for zero or unknown */
bool polynomial_zero_in(E f,E x,double lo,double hi);
/* Detect variable divisors. Validate constant divisors on replay. */
bool cas_solve_poles719(E f,bool validate);
E trig_int(E f,E x);
E quadrature(E f,E x,double l,double h);
#ifdef CAS_GIII
E cas_quad_bounds(E f,E x,double l,double h,E lo,E hi);
#else
#define cas_quad_bounds(f,x,l,h,lo,hi) quadrature(f,x,l,h)
#endif
bool contains_kind(E f,int kind);
bool cas_index_bound(E a);
#ifdef CAS_GIII
bool cas_has_signal(E f);
E cas_signal(int kind,E arg,E order);
void cas_signal_check(int kind,E a,E b);
E cas_signal_integral(E f,E x,E lo,E hi,E frequency,bool laplace);
E cas_periodic_integral(E f,E x,E lo,E hi);
bool cas_cut_pole(E f,E x,E h,E u);
E cas_power_interval(E f,E x,E lo,E hi,bool eval);
E cas_definite_checked(E f,E x,E lo,E hi,E checked);
#endif
E cas_moment(E f,E x,bool plus,bool minus);
void cas_real_domain(E f,E x);
E cas_branch_input(E f,E x,E lo,E hi);
E cas_cut_square(E a,int *sign);
E cas_guarded_subst(E f,E x,E v);
E cas_case_view(E f);
E cas_inverse(const char *name,E *a,int n);
#ifdef CAS_GIII
E parse_pole_trace(E *a,int n);
E cas_list_poly(E coefficients,E t);
void cas_split_product(E f,E *a,E *b);
E cas_odd_arg(E body,E j,E lo,E m);
E cas_odd_diff(E f,E x);
double cas_odd_value(double v,int m);
double cas_sparse_value(E p,E q,double t);
E cas_sparse_trace(E p,E q,E t);
E cas_sparse_derivative(E p,E q,E t,E x);
E cas_gap_factors(E f,E x,int64_t *total);
bool cas_gap_marker(E q);
int64_t cas_gap_order(E q,E p);
E cas_gap_trace(E rows,E hdr,E C,E t,E x);
E cas_gap_diff(E q,E C,E t,E x);
E cas_sparse_rational(E f,E x);
E cas_sparse_denominator(E f,E x,E *scale);
E cas_grouped_trace(E rows,E t,E source,E x);
E cas_poly_trace(E q,E t,E m,E coefficients,E avoid);
bool pole_trace_complete(E f);
E pole_trace_diff(E f,E x);
E risch_trace(E f,E x,bool early);
double pole_trace_value(E args,double t,double j,double h);
bool cas_sum_held(E f);
bool cas_sec_keep(E body,E j,E a,E b);
E cas_wave_derivative(E f,E x);
E cas_sec_derivative(E f,E x);
bool cas_sec_value(E f,E x,double v,double *out);
E cas_sec_subst(E f,E x,E v);
E cas_moment_diff(E source,E x);
E cas_read_moment(E condition,E arms,E x);
bool cas_sum_denominator(E a,E b);
bool cas_sum_scale(int k,E a,E b,uint32_t indices);
bool cas_central_ratio(E f,E *index,int *sign);
double cas_central_value(double j,int sign);
E cas_mode_rate(E row,E k,E d,E *x);
E cas_mode_derivative(E body,E j,E bounds,E x);
E cas_radix9(const uint32_t *,int);
E cas_long_literal712(const char *p,int n);
bool cas_long_integer712(E f);
int cas_chunks712(E e,E *limbs);
E cas_packed_integer(const uint16_t *digits,int n);
int64_t cas_chunk_value(E e,const E *limbs,int i);
double cas_digit_quotient712(E f,double a,double b);
E cas_high_tan712(E f,E x,int n);
E cas_at_tan712(E f,E x,E p,int n);
E cas_high_dynamic712(E f,E x,int n);
E cas_at_dynamic712(E f,E x,E p,int n);
E cas_sinc_argument712(E f,int *order,bool *hyperbolic);
double cas_sinc_value712(double x,int n,bool hyperbolic);
E cas_high_quad712(E f,E x,int n,E point);
E cas_polyjet713(E f,E x,int n,E p,bool series);
E cas_weighted713(E f,E x,int n,E p,bool series);
bool cas_nested_weight712(E f,E j);
bool cas_sinhrow713(E body,E j,E lo,E hi);
bool cas_logrow713(E body,E j,E lo,E hi,E *a,E *b);
E cas_logrow_at713(E f,E x,E p);
bool cas_keep_factorials(E f,E upper);
double cas_shift_zeta722(E,double,double,double,bool,int *);
E cas_psi_sum722(E,E,E,E);
E cas_sum_replace(E f,E x,E v,bool guarded);
bool cas_sum_parameters(E f,E x);
E cas_sum_subst(E f,E x,E v,bool guarded);
E cas_finite_fold(int kind,E body,E index,E lower,E upper);
E cas_product(E f,E x,E lower,E upper);
E cas_product_diff(E f,E x);
#endif
bool cas_branch_priority(E f,E x,bool split);
E cas_branch_integral(E f,E x,E restriction,bool strict);
E risch_join_product(E f,E x,E lo,E hi,bool definite);
E cas_signed_cells(E f,E x);
E cas_piece_join(E p,E u,E v,bool strict);
E cas_non_elementary_if(E condition);
E cas_radical_branches(E f,E x,bool *proved);
E risch_rad_laurent(E f,E x,E lo,E hi,bool *proved);
E risch_gain(E f,E x,E lo,E hi,bool *proved);
E cas_risch_mode(E f,E x,bool *proved,bool strict);
E cas_guard_primitive(E f,E x,E y);
E cas_angle_primitive730(E f,E x,E y,bool bounded);
E risch_square731(E f,E x,bool interval);

/* Zero-filled transient storage, unwound even on cancellation. */
void *scratch(size_t n);
size_t scratch_available(void);
void scratch_reclaim(void);
void *scratch_try(size_t n);
void *scratch_shrink(void *last,size_t n);
int scratch_mark(void);
void scratch_release(int mark);

/* Augmented matrix in row-major order. 0 unknown, 1 solved, 2 inconsistent. */
int rational_rde(E a,E b,E x,E *sol);
int bigsolve(const E *a,int rows,int n,E *y);
int exact_solve(const E *a,int rows,int n,E *y);
E residue_int(E f,E x);
enum { ROOT_DEG=31 };
bool squarefree_mod(const E *q,int n);
E risch_base(E f,E x);
E risch_reverse(E f,E x);
E radical_int(E f,E x);
E puiseux_int(E f,E x);
E puiseux_pullback(E f,E x,E t,E *back);
E tangent_int(E f,E x,bool *proved);
E harmonic_int(E f,E x,bool *proved);
E wave_rde(E f,E x,bool *proved);
E wave_scale(E *phase,E x);
E multilogs_int(E f,E x,bool *proved);
E hyperexp_int(E f,E x,bool *proved);
E binomial_int(E f,E x,bool *proved);
E biquad_int(E f,E x);
E radcomposite_int(E f,E x,bool *proved);
bool wave_mode(E v,E phase,E sine,E cosine,E x,E *a,E *b,bool *proved);
bool wave_pair(E phase,E sine,E cosine,E x,E *a,E *b,bool *proved);
bool risch_wave_project(E x,E t,E drift,const E *in,int n,int nd,E *out,E *back,E *offset);
E risch_weighted(E f,E x,bool *proved,bool simple);
void risch_mode_weights(int *bin,int s,int n);
E algebraic_int(E f,E x,bool *proved);
E kummer_int(E f,E x,bool *proved);
E algexp_int(E f,E x,bool *proved);
E sparse_rde(E f,E x,bool *proved);
E multicurve_exp(E f,E x,bool *proved);
E expcurve_int(E f,E x,bool *proved);
E retain_expr(int saved,E root);
#ifdef CAS_GIII
/* Keep the reachable suffix and update every supplied handle in place.
   Ranges must be disjoint. Every element is zero or a valid handle.
   As for retain_expr, a handle <= saved is always left unchanged. */
typedef struct { E *items; int count; } CasRange;
void cas_retain_ranges(int saved,const CasRange *ranges,int n);
void cas_retain_many(int saved,E *items,int count);
#endif
bool tower_zero(E f,E x);
E tower_search(E f,E x);
E tower_poles(E f,E x,E *tail,bool *proved);
E normal_poles(E f,E x,E t,E h,bool exponential,E *tail,bool *proved);
E parse_parametric(E p,E q,E t);
E root_log_sum(E p,E q,E x);
E root_log_diff(E f,E x);
E parse_root_sum(E p,E q,E x);

/* A zero handle is inconclusive unless an obstruction was proved. */
E risch_int(E f,E x,bool *proved);
#endif
