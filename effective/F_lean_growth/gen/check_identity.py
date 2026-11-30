#!/usr/bin/env python3
"""Lane F (A-R680): check the reduced polynomial identity (**) that the Lean file Recurrence.lean proves.
(**)  sum_{i=0}^{3} P_i(n) z^{12-4i} N^i D^{12-4i} = D*(-(4n+12) g + z g' + n z M T) - 2(4n+11) z^2 g,
      D = z^2-2, g = radN*T, M = N' radN / N (a polynomial), T = certificate polynomial (lane B)."""
import os, sys
from flint import fmpz_poly
HERE = os.path.dirname(os.path.abspath(__file__))
B = os.path.join(HERE, '..', '..', 'B_recurrence')
sys.path.insert(0, B)
from common import P_coeffs
Pc = P_coeffs()
Tco = {}
for line in open(os.path.join(B, 'certificate.txt')):
    if line.startswith('T '):
        head, data = line.split(':'); Tco[int(head.split()[1])] = [int(x) for x in data.split()]
dS = max(Tco); degn = max(len(v) for v in Tco.values()) - 1
# T2[k] = z-polynomial coefficient of n^k
T2 = [fmpz_poly([Tco[j][k] if k < len(Tco[j]) else 0 for j in range(dS + 1)]) for k in range(degn + 1)]
z = fmpz_poly([0, 1])
N = (fmpz_poly([-1, 1]) * fmpz_poly([-2, 1]))**5 * fmpz_poly([2, -2, 1])**3
D = fmpz_poly([-2, 0, 1])
radN = fmpz_poly([-1, 1]) * fmpz_poly([-2, 1]) * fmpz_poly([2, -2, 1])
q, r = divmod(N.derivative() * radN, N)
assert r == 0
M = q
print("M =", M.coeffs())
# LHS as list over n-power j of z-polys
L = [fmpz_poly([]) for _ in range(16)]
for i in range(4):
    Bi = z**(12 - 4*i) * N**i * D**(12 - 4*i)
    for j in range(16):
        L[j] += Pc[i][j] * Bi
g = [radN * t for t in T2]          # n-power k
def get(lst, k):
    return lst[k] if 0 <= k < len(lst) else fmpz_poly([])
R = []
for j in range(16):
    gj, gj1 = get(g, j), get(g, j - 1)
    Tj1 = get(T2, j - 1)
    inner = (-12) * gj + (-4) * gj1 + z * gj.derivative() + z * M * Tj1
    R.append(D * inner + z**2 * ((-22) * gj + (-8) * gj1))
ok = all(L[j] == R[j] for j in range(16))
print("identity (**) holds:", ok)
print("deg_z LHS:", max(p.degree() for p in L), " deg_z RHS:", max(p.degree() for p in R))
print("max bits:", max(abs(int(c)).bit_length() for p in L for c in p.coeffs()))
