#ifndef CATALOG_H
#define CATALOG_H
#include "ui/menu65.h"
/* Branches point at a contiguous run of child pages. A leaf holds
   templates in the same order as the shortcuts printed on screen. */
static const Item numbers[]={
    {"Prime factorization","factor(360)",{8,8,28,34,34,85,85}},
    {"Greatest common divisor","gcd(48,18)",{65,34,20,8,8,8,8}},
    {"Least common multiple","lcm(12,18)",{8,8,8,8,20,34,65}},
    {"Remainder","rem(23,7)",{63,33,33,32,32,34,32}},
    {"Modulo","mod(-7,3)",{28,34,65,73,65,34,28}},
    {"Factorial","fact(5)",{8,8,8,8,8,0,8}},
};
static const Item functions[]={
    {"Logarithm with base","log(8,2)",{64,64,64,70,65,119,7}},
    {"Piecewise function","piece(x<0,-x,x)",{12,16,23,32,23,16,12}},
    {"Approximation","approx(sqrt(2))",{0,49,78,0,49,78,0}},
    {"Absolute value","abs(-5)",{65,65,93,73,93,65,65}},
    {"Maximum","max(2,5)",{8,20,34,65,8,8,8}},
    {"Minimum","min(2,5)",{8,8,8,65,34,20,8}},
    {"Hyperbolic sine","sinh(x)",{1,1,2,28,32,64,64}},
    {"Hyperbolic cosine","cosh(x)",{65,65,34,34,20,20,8}},
    {"Hyperbolic tangent","tanh(x)",{0,3,4,8,16,96,0}},
    {"Error function","erf(1)",{31,32,32,62,32,32,31}},
    {"Imaginary error function","erfi(1)",{61,64,65,113,65,65,61}},
    {"Sine integral","si(pi)",{28,34,32,28,2,34,28}},
    {"Cosine integral","ci(1)",{30,33,64,64,64,33,30}},
    {"Exponential integral","ei(-1)",{63,32,32,62,32,32,63}},
    {"Gamma function","gamma(1/2)",{62,34,32,32,32,32,32}},
    {"Zeta function","zeta(3)",{62,4,8,16,32,30,2}},
    {"Complex conjugate","conj(2+3*i)",{62,0,62,4,8,16,62}},
    {"Real part","re(2+3*i)",{60,34,34,60,40,36,34}},
    {"Imaginary part","im(2+3*i)",{62,8,8,8,8,8,62}},
    {"Polygamma function","psi(1,1)",{8,73,73,73,62,8,8}},
};
static const Item operators[]={
    {"Less than","<",{1,6,24,96,24,6,1}},
    {"Greater than",">",{64,48,12,3,12,48,64}},
    {"Less than or equal","<=",{2,12,48,12,2,0,62}},
    {"Greater than or equal",">=",{32,24,6,24,32,0,62}},
    {"Not equal","!=",{2,4,62,8,62,16,32}},
};
static const Item constants[]={
    {"Positive infinity","inf",{8,28,8,54,73,73,54}},
    {"Negative infinity","-inf",{0,28,0,54,73,73,54}},
    {"Unit step","step(x)",{0,15,8,8,8,120,0}},
    {"Impulse derivative","delta(x,1)",{26,34,24,36,66,66,60}},
    {"Unit impulse","delta(x-1)",{28,32,24,36,66,66,60}},
    {"Euler number","e",{12,18,34,60,64,66,60}},
    {"Euler constant","eulergamma",{0,50,74,12,8,24,16}},
};
static const Item polynomials[]={
    {"Factorization","factor(x^2-1)",{34,65,85,73,85,65,34}},
    {"Roots","roots(x^2-2,x)",{0,15,9,9,73,40,24}},
    {"Greatest common divisor","pgcd(x^3-x,x^2-1,x)",{65,34,20,8,8,8,8}},
    {"Real roots","realroots(x^3-x-1,x)",{0,0,34,127,34,0,0}},
    {"Simplify expression","simplify(2*x+y+3*x-y)",{20,62,20,0,62,0,62}},
};
static const Item matrices[]={
    {"Determinant","det([[1,2],[3,4]])",{65,85,65,65,65,85,65}},
    {"Inverse","inv([[1,2],[3,4]])",{32,23,8,4,10,17,33}},
    {"Row echelon form","ref([[1,2],[2,4]])",{127,64,95,16,23,4,7}},
    {"Reduced row echelon form","rref([[1,2,3],[2,4,6]])",{87,0,21,0,5,0,0}},
    {"Diagonalization","diag([[3,1],[1,3]])",{64,32,16,8,4,2,1}},
    {"Jordan normal form","jordan([[2,3],[0,2]])",{96,32,24,8,6,2,1}},
    {"Jordan form and basis","jordan([[2,3],[0,2]],1)",{100,36,4,127,4,6,5}},
    {"Eigenpairs","eigen([[2,1],[0,3]])",{32,16,9,85,35,85,9}},
    {"Characteristic polynomial","charpoly([[2,1],[0,3]],t)",{65,65,93,73,89,81,65}},
    {"Eigenvalues","eigvals([[2,1],[0,2]])",{48,8,8,20,20,34,65}},
    {"Eigenvectors","eigvecs([[2,1],[0,3]],3)",{15,3,5,9,16,32,64}},
};
static const Item cal_items[]={
    {"First derivative","diff(x^3+sin(x),x)",{2,2,30,34,34,38,26}},
    {"Higher order derivative","diff(x^5,x,3)",{10,10,28,36,36,44,20}},
    {"Limit","limit(sin(x)/x,x,0)",{1,1,9,5,127,5,9}},
    {"Indefinite integral","int((2*x^2+1)*exp(x^2),x)",{6,8,8,8,8,8,48}},
    {"Definite integral","int(sin(x),x,0,pi)",{7,9,8,8,8,72,112}},
    {"Derivative at a point","dat(x^3,x,2)",{2,18,30,50,22,26,3}},
    {"Nth derivative at a point","dat(x^4,x,2,3)",{10,26,30,50,22,26,3}},
};
static const Item trf_items[]={
    {"Fourier transform","ft(exp(-abs(x)),x,w)",{31,48,16,60,16,80,32}},
    {"Discrete Fourier transform","dft([1,2,3,4])",{0,8,42,0,8,42,127}},
    {"Laplace transform","laplace(sin(t),t,s)",{6,9,16,16,32,114,77}},
    {"Inverse Fourier transform","ift(2/(1+w^2),w,x)",{121,33,38,113,33,96,64}},
    {"Inverse discrete Fourier","idft([10,-2+2*i,-2,-2-2*i])",{1,25,22,17,81,84,124}},
    {"Inverse Laplace transform","ilaplace(1/(s^2+1),s,t)",{25,33,38,33,65,100,88}},
};
static const Item sum_items[]={
    {"Summation","sum(k^2,k,1,n)",{127,64,32,16,32,64,127}},
    {"Product","prod(k,k,1,5)",{127,34,34,34,34,34,119}},
};
static const Item ser_items[]={
    {"Taylor series","taylor(sin(x),x,0,5)",{0,1,2,4,8,16,127}},
    {"Laurent series","laurent(1/sin(x),x,0,3)",{8,20,42,73,8,8,8}},
    {"Fourier series","fourier(x,x,pi,3)",{0,40,42,106,107,127,0}},
    {"Series coefficient","seriescoef(1/(1-x)^2,x,0,100)",{0,8,74,106,127,8,28}},
    {"Residue","residue(exp(z)/z^3,z,0)",{8,28,42,107,42,28,8}},
    {"Fourier synthesis","ifourier([2,3,4],x,pi)",{0,49,74,4,41,18,0}},
};
static const Item eqn_items[]={
    {"Solve equation","solve(2*x+5=0,x)",{0,65,34,28,34,65,0}},
    {"Solve equation system","solve([x+y=3,x-y=1],[x,y])",{48,64,79,96,79,64,48}},
    {"Solve complex equation","csolve(z^2+1=0,z)",{30,48,96,96,96,48,30}},
    {"Solve complex system","csolve([x+y=2,x-y=2*i],[x,y])",{31,51,99,96,99,51,31}},
};
/* Reuse the exact same icons for menu, live input, history and trace. */
static const Item plane_items[]={
    {"Cartesian graph","Plot(sin(X))",{8,9,10,127,40,72,8}},
    {"Polar graph","Polar(2.4*cos(3*Q))",{28,34,65,73,69,34,28}},
    {"Cartesian implicit","Implicit((X^2+Y^2-2)^3=2*X^2*Y^3)",{54,73,65,65,34,20,8}},
    {"Parametric curve","Param(3*sin(2*T),2*cos(3*T))",{0,34,85,73,85,34,0}},
    {"Polar implicit","Ipolar(R^2=5*cos(2*Q))",{34,85,65,42,65,85,34}},
};
static const Item space_items[]={
    {"Spherical coordinates","Sphere(1+.25*cos(4*Q)*sin(P)^2)",{28,42,73,127,73,42,28}},
    {"Cylindrical coordinates","Cyl(cos(3*R))",{62,65,127,65,65,65,62}},
    {"Parametric surface","Surf((2+cos(V))*cos(U),(2+cos(V))*sin(U),sin(V))",{8,20,42,85,42,20,8}},
    {"Parametric curve","Curve(cos(T),sin(T),T/5,0,4*pi)",{28,34,18,12,18,34,28}},
};
static const Item draw_item[]={
    {"Draw","draw(Plot(sin(X)))",{127,65,67,85,105,65,127}},
};
static const Item variables[]={
    {"Evaluate at a point","at(x^2,x,3)",{32,32,32,32,32,42,37}},
    {"Clear variables","clear()",{62,8,127,34,42,34,62}},
    {"Graph x","X",{127,65,85,73,85,65,127}},
    {"Graph y","Y",{127,65,85,77,69,89,127}},
    {"Graph radius","R",{127,65,77,81,81,65,127}},
    {"Graph theta","Q",{127,73,85,93,85,73,127}},
    {"Graph phi","P",{127,73,93,107,93,73,127}},
    {"Graph t","T",{127,73,93,73,73,69,127}},
    {"Graph u","U",{127,65,85,85,85,77,127}},
    {"Graph v","V",{127,65,99,85,85,73,127}},
};
#define LEAF(id,name,tag,array) [id]={name,tag,array,sizeof(array)/sizeof(Item),0}
static const Page pages[]={
    [OPTIONS]={"Options",0,0,4,BASIC},
    [BASIC]={"Basic",0,0,5,NUMBERS},
    [CALCULUS]={"Calculus",0,0,5,DIFFERENTIALS},
    [ALGEBRA]={"Algebra",0,0,2,POLYNOMIALS},
    [GRAPHS]={"Graphs",0,0,3,PLANE},
    LEAF(NUMBERS,"Numbers","NUM",numbers),
    LEAF(FUNCTIONS,"Functions","FUN",functions),
    LEAF(OPERATORS,"Operators","OPS",operators),
    LEAF(CONSTANTS,"Constants and signals","SYM",constants),
    LEAF(POLYNOMIALS,"Polynomials","POLY",polynomials),
    LEAF(MATRICES,"Matrices","MAT",matrices),
    LEAF(DIFFERENTIALS,"Derivatives and integrals","CAL",cal_items),
    LEAF(TRANSFORMS,"Transforms","TRF",trf_items),
    LEAF(FOLDS,"Sums and products","SUM",sum_items),
    LEAF(SERIES_PAGE,"Series","SER",ser_items),
    LEAF(EQUATIONS,"Equations","EQN",eqn_items),
    LEAF(PLANE,"Two dimensional graphs","GPH",plane_items),
    LEAF(SPACE,"Three dimensional graphs","GPH",space_items),
    LEAF(DRAW,"Draw","DRW",draw_item),
    LEAF(VARIABLES,"Variables","VAR",variables),
};
static const unsigned char category[][7]={
    [BASIC]={16,16,124,16,16,0,31},[CALCULUS]={6,8,8,8,8,8,48},
    [ALGEBRA]={68,42,17,40,68,0,31},[GRAPHS]={8,9,10,127,40,72,8},
    [VARIABLES]={0,66,36,24,24,36,66},[NUMBERS]={20,20,127,20,127,20,20},
    [FUNCTIONS]={6,8,8,62,8,8,48},[OPERATORS]={0,18,36,72,36,18,0},
    [DIFFERENTIALS]={10,10,28,36,36,44,20},
    [TRANSFORMS]={31,48,16,60,16,80,32},
    [FOLDS]={127,64,32,16,32,64,127},
    [SERIES_PAGE]={0,1,2,4,8,16,127},
    [EQUATIONS]={0,65,34,28,34,65,0},
    [CONSTANTS]={0,63,82,18,18,34,33},[POLYNOMIALS]={71,33,23,5,23,32,64},
    [MATRICES]={99,65,85,65,85,65,99},[PLANE]={8,9,10,127,40,72,8},
    [SPACE]={31,51,85,121,73,78,120},[DRAW]={127,65,67,85,105,65,127}
};
#endif
