#ifndef CAS_QFIELD_H
#define CAS_QFIELD_H
#include "integrate.h"

/* Exact dense univariate polynomials and normalized Q(x) coefficients.
   Every operation checks for promotion out of NUM before reusing a value.
   Zero is degree zero with coefficient integer(0), not the null handle. */
typedef struct { int d; E c[ROOT_DEG+1]; } QPoly;
typedef struct { QPoly p,q; } QFrac;

/* With y^m=P/V store the original real root y, even when the
   Hermite equations use the polynomial PV and generator V y^(m-k). */
typedef struct { const QFrac *base; E y; int k; } QChart;
E risch_fibre(const QPoly *,const QPoly *,const QPoly *,const QPoly *,
              E,E,E,int,bool *,const QChart *);

E risch_repeated_fibre(const QPoly *,const QFrac *,
                       E,E,E,int,const QChart *,bool *);

E cas_kummer_product(QFrac *,const QPoly *,const QPoly *,E,E,int,bool *);
E risch_curve_poly(E,E,E,E,bool *);
E risch_wide_fibre(const QFrac *,E,E,E,E,bool *);

int cas_isolate_simple(QPoly *p,E *out);
E cas_root_edge(E a,bool upper);
int cas_root_order(E root,E b);

E cas_gap_mixed(E f,E x,E y,int64_t *total);
E cas_odd_pole(const QFrac *,const QFrac *,E,E,E);
bool qp_zero(const QPoly *p);
E qp_at(const QPoly *p,int i);
void qp_set(QPoly *p,E c);
bool qp_scale(QPoly *p,E c);
bool qp_addmul(QPoly *p,const QPoly *q,int shift,E scale);
bool qp_mul(QPoly *v,const QPoly *a,const QPoly *b);
bool qp_divrem(QPoly *r,const QPoly *d,QPoly *q);
bool qp_div(QPoly *v,const QPoly *p,const QPoly *d);
bool qp_gcd(QPoly *v,const QPoly *p,const QPoly *q);
bool qp_deriv(QPoly *v,const QPoly *p);
bool qp_variation(const QPoly *p,const QPoly *second,int *difference);
/* Simultaneously positive on an open interval: 1 yes, 0 no, -1 unknown. */
int qp_common_interval(const QPoly *const *polys,int n);
bool qp_desquare(QPoly *d,QPoly *root);
E qp_expr(const QPoly *p,E x);

bool qf_sparse(E f,E x,QFrac *out);
enum { QF_DIM=5 };
int qf_multivariate(E f,const E *generators,int n);
E qf_param_div626(E a,E b,const E *parameters,int n);
E qf_proportion(E a,E b,E x);
bool qf_relation722(E a,const E *powers,int n,E x,int *out);
int qf_bivariate(E f,E x,E t);
typedef struct { QPoly *p; int count; } QBlocks;
bool qf_split_pair(E f,E x,E y,const QPoly *c,QPoly *q,QPoly *h,QPoly *r,QBlocks *high);
E qf_remove68(E f,E y);
E qf_cover68(E f,E x,E *w,E *y,E *s);
bool qf_pair67(E f,E x,E y,E D,QFrac *h,QFrac *j);
bool qf_read(E f,E x,QFrac *out);
bool qf_reduce(QFrac *v);
bool qf_op(QFrac *v,int op,const QFrac *a,const QFrac *b);
bool qf_deriv(QFrac *v,const QFrac *a);
E qf_expr(const QFrac *f,E x);
E cas_pull_rational(E f,E x,E u,E t);
E cas_pull_factor(E f,E x,E u,E t,E *constant,int *degree);

#endif
