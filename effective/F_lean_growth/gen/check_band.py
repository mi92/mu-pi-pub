#!/usr/bin/env python3
"""Lane F (A-R680): choose dyadic Lam_lo < lambda_3 < Lam_hi (denominator 2^e) such that the cleared band-step
polynomials Phi_I, Phi_II (integer coefficients) have all coefficients >= 0 after k = 3 + t; exact c_0..c_5."""
import os, sys
from fractions import Fraction as Fr
from flint import fmpz_poly, fmpq
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'B_recurrence'))
from common import P_coeffs, exact_c
Pc = P_coeffs()
P = [fmpz_poly(c) for c in Pc]
Q = [-P[0], -P[1], -P[2]]
cub = fmpz_poly([-(3**3) * 5**5, -115523712, -39647694848, 2**20])
k = fmpz_poly([0, 1])
uu = lambda s: fmpz_poly([2, -1, 2])(k + s)   # 2u(k+s) = 2(k+s)^2 - (k+s) + 2
ll = lambda s: fmpz_poly([-2, -1, 2])(k + s)  # 2l(k+s)
sq = lambda s: (k + s)**2
def phis(alo, ahi, e):
    PhiI = (8 * 2**(3*e)) * sq(0) * sq(1) * sq(2) * Q[0] + Q[1] * ahi * uu(0) * 4 * 2**(2*e) * sq(1) * sq(2) \
         + Q[2] * ahi**2 * uu(0) * uu(1) * 2 * 2**e * sq(2) - P[3] * ahi**2 * alo * uu(0) * uu(1) * ll(2)
    PhiII = P[3] * ahi * alo**2 * ll(0) * ll(1) * uu(2) - Q[2] * alo**2 * ll(0) * ll(1) * 2 * 2**e * sq(2) \
          - Q[1] * alo * ll(0) * 4 * 2**(2*e) * sq(1) * sq(2) - (8 * 2**(3*e)) * sq(0) * sq(1) * sq(2) * Q[0]
    return PhiI, PhiII
def shifted_ok(Phi, k0=3):
    co = [int(c) for c in Phi(k + k0).coeffs()]
    return all(c >= 0 for c in co), co
for e in (20, 24, 28, 30, 32, 36, 40, 48):
    # floor / ceil of lambda_3 * 2^e by bisection on integers
    lo, hi = 37810 * 2**e, 37812 * 2**e
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if cub(fmpq(mid, 2**e)) < 0: lo = mid
        else: hi = mid
    assert cub(fmpq(lo, 2**e)) < 0 < cub(fmpq(hi, 2**e))
    PhiI, PhiII = phis(lo, hi, e)
    okI, coI = shifted_ok(PhiI); okII, coII = shifted_ok(PhiII)
    negI = [j for j, c in enumerate(coI) if c < 0]; negII = [j for j, c in enumerate(coII) if c < 0]
    print(f"e={e}: alo={lo}, ahi={hi}; deg {PhiI.degree()},{PhiII.degree()}; (I) {okI} neg at {negI}; (II) {okII} neg at {negII}")
c = exact_c(6)
print("c_0..c_6:", [str(x) for x in c])
# recurrence check
def pev(co, n): return sum(Fr(ci) * n**j for j, ci in enumerate(co))
for n in range(3):
    print("rec n=%d:" % n, sum(pev(Pc[i], n) * c[n + i] for i in range(4)) == 0)
