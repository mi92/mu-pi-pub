#!/usr/bin/env python3
"""Lane F (A-R680): sympy checks for GrowthLower.lean (cleared band inequalities, summation step, constants)."""
import os, sys, math
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'B_recurrence'))
from common import P_coeffs
from flint import fmpz_poly
Pc = P_coeffs()
k = sp.symbols('k')
P = [sum(c * k**j for j, c in enumerate(Pc[i])) for i in range(4)]
e = 40; s = 2**e
aLo, aHi = 41573624476644955, 41573624476644956
LamLo, LamHi = sp.Rational(aLo, s), sp.Rational(aHi, s)
L = lambda x: LamLo * (1 - 1/(2*x) - 1/x**2)
U = lambda x: LamHi * (1 - 1/(2*x) + 1/x**2)
S = 8 * s**3 * k**2 * (k+1)**2 * (k+2)**2
exprI = -P[0] - P[1]*U(k) - P[2]*U(k)*U(k+1) - P[3]*L(k+2)*U(k)*U(k+1)
exprII = P[3]*U(k+2)*L(k)*L(k+1) + P[0] + P[1]*L(k) + P[2]*L(k)*L(k+1)
uu = lambda x: 2*x**2 - x + 2; ll = lambda x: 2*x**2 - x - 2; sq = lambda x: x**2
PhiI = 8*s**3*sq(k)*sq(k+1)*sq(k+2)*(-P[0]) + 4*s**2*aHi*uu(k)*sq(k+1)*sq(k+2)*(-P[1]) \
     + 2*s*aHi**2*uu(k)*uu(k+1)*sq(k+2)*(-P[2]) - aHi**2*aLo*uu(k)*uu(k+1)*ll(k+2)*P[3]
PhiII = aHi*aLo**2*ll(k)*ll(k+1)*uu(k+2)*P[3] + 2*s*aLo**2*ll(k)*ll(k+1)*sq(k+2)*P[2] \
      + 4*s**2*aLo*ll(k)*sq(k+1)*sq(k+2)*P[1] + 8*s**3*sq(k)*sq(k+1)*sq(k+2)*P[0]
print("S*exprI == PhiI:", sp.expand(sp.cancel(S*exprI) - PhiI) == 0)
print("S*exprII == PhiII:", sp.expand(sp.cancel(S*exprII) - PhiII) == 0)
print("constants: 8 s^3 =", 8*s**3, "; 4 s^2 aHi =", 4*s**2*aHi, "; 2 s aHi^2 =", 2*s*aHi**2, "; aHi^2 aLo =", aHi**2*aLo)
print("           aHi aLo^2 =", aHi*aLo**2, "; 2 s aLo^2 =", 2*s*aLo**2, "; 4 s^2 aLo =", 4*s**2*aLo)
x = sp.symbols('x')
lhs = 2/(x-1) + (1 - 1/(1 - 1/(2*x) - 1/x**2)) + 1/(2*(x+1)) - 2/x
print("step numerator:", sp.factor(sp.together(lhs)))
print("check closed form:", sp.simplify(lhs - (x**3 + 5*x**2 - 6*x - 8)/(2*x*(x-1)*(x+1)*(2*x**2-x-2))) == 0)
c3, c4, c5 = 6099036995857, 199857486158198941, 6761900847144208490970
print("base k=3:", L(3) * c3 < c4 < U(3) * c3, " k=4:", L(4) * c4 < c5 < U(4) * c4)
lam = float(LamLo)
F3 = math.log(c3) - 3*math.log(lam) + math.log(3)/2
print("F(3) =", F3, " F(3)-1 =", F3 - 1, " bound used: 29+1/3-3*10.540357+1/2-1 =", 29 + 1/3 - 3*10.540357 + 0.5 - 1)
print("1.5*e^29 =", 1.5*math.e**29, "< c3:", 1.5*2.7182818286**29 < c3)
print("log LamHi - log LamLo =", math.log1p(1/aLo))
