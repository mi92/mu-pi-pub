#!/usr/bin/env python3
"""Find the creative-telescoping certificate for the order-3 recurrence of c_n (A-R680 lane B).

Identity sought (in Q(n)(z)):   sum_{i=0}^3 P_i(n) f(z)^i / z  =  R'(n,z) + n R(n,z) f'(z)/f(z),
ansatz  R = Nrad(z) S(n,z) / (z^a (z^2-2)^b),  Nrad = (z-1)(z-2)(z^2-2z+2),  deg_z S <= dS.
Multiplying by z^{a+1}(z^2-2)^{b+1}:
   L_n[S] := (Nrad S)' z(z^2-2) - Nrad S (a(z^2-2) + 2b z^2) + n S W  =  sum_i P_i(n) N^i z^{a-4i} (z^2-2)^{b+1-4i},
where W := Nrad z (z^2-2) f'/f = (Nrad N'/N) z (z^2-2) - Nrad (12 z^2 - 8)  (a polynomial of degree <= 6).
Method: solve the (overdetermined) linear system over Q for integer n0, take a fixed nonsingular 43x43 row subset,
Cramer => S_j(n) = T_j(n)/Delta(n) with deg Delta <= #cols, deg T_j <= #cols - 1 + 15; interpolate, remove the gcd.
The output is only a CANDIDATE; prove_recurrence.py verifies the identity symbolically.
Usage: python3 find_certificate.py [a b]   (defaults a=12, b=11, which the pole orders force)."""
import sys, time
from flint import fmpz_poly, fmpq_poly, fmpz_mat, fmpq_mat, fmpq, fmpz
from common import P_coeffs, peval, N_coeffs

a = int(sys.argv[1]) if len(sys.argv) > 1 else 12
b = int(sys.argv[2]) if len(sys.argv) > 2 else 11
t0 = time.time()
z = fmpz_poly([0, 1])
N = fmpz_poly(N_coeffs())
Nrad = fmpz_poly([-1, 1]) * fmpz_poly([-2, 1]) * fmpz_poly([2, -2, 1])
Q, rem = divmod(Nrad * N.derivative(), N)
assert rem == 0 and Q.degree() == 3
u = z * (z * z - 2)                       # z(z^2-2)
W = Q * u - Nrad * (12 * z * z - 8)
print("W =", W)
nrows = a + 2 * b + 15
dS = a + 2 * b + 8
ncols = dS + 1
print(f"a={a} b={b} dS={dS}: {nrows} equations x {ncols} unknowns")

def coeffvec(p, L):
    c = [int(x) for x in p.coeffs()]
    assert len(c) <= L, (len(c), L)
    return c + [0] * (L - len(c))

Acols, Bcols = [], []
for j in range(ncols):
    zj = z ** j
    Acol = (Nrad * zj).derivative() * u - Nrad * zj * (a * (z * z - 2) + 2 * b * z * z)
    Bcol = zj * W
    Acols.append(coeffvec(Acol, nrows)); Bcols.append(coeffvec(Bcol, nrows))
Pc = P_coeffs()
rhs_basis = []
for i in range(4):
    e1, e2 = a - 4 * i, b + 1 - 4 * i
    assert e1 >= 0 and e2 >= 0
    rhs_basis.append(coeffvec(N ** i * z ** e1 * (z * z - 2) ** e2, nrows))

def system(n0):
    M = fmpz_mat(nrows, ncols, [Acols[j][r] + n0 * Bcols[j][r] for r in range(nrows) for j in range(ncols)])
    pv = [peval(Pc[i], n0) for i in range(4)]
    rhs = [sum(pv[i] * rhs_basis[i][r] for i in range(4)) for r in range(nrows)]
    return M, rhs

# full-system consistency + uniqueness at a few n0
for n0 in (1, 7, 31):
    M, rhs = system(n0)
    aug = fmpq_mat(nrows, ncols + 1, [M[r, j] if j < ncols else rhs[r] for r in range(nrows) for j in range(ncols + 1)])
    rk_aug = aug.rref()[1]
    rk = fmpq_mat(M).rref()[1]
    print(f"n0={n0}: rank M = {rk}, rank [M|rhs] = {rk_aug}  (consistent & unique iff both = {ncols})")
    if not (rk == ncols and rk_aug == ncols):
        print("ANSATZ FAILS at this (a,b)"); sys.exit(1)

# choose a row subset nonsingular at a test point
rows = None
for start in range(0, nrows - ncols + 1):
    cand = list(range(start, start + ncols))
    M, _ = system(13)
    if fmpz_mat(ncols, ncols, [M[r, j] for r in cand for j in range(ncols)]).det() != 0:
        rows = cand; break
print("row subset:", rows[0], "..", rows[-1])

npts = (ncols - 1 + 15) + 1 + 6          # deg T_j <= ncols-1+15; 6 extra check points
pts, Dvals, Tvals = [], [], []
n0 = 0
while len(pts) < npts:
    n0 += 1
    M, rhs = system(n0)
    Ms = fmpz_mat(ncols, ncols, [M[r, j] for r in rows for j in range(ncols)])
    Dl = Ms.det()
    if Dl == 0:
        print("  Delta vanishes at n0 =", n0, "(skipped)"); continue
    sol = fmpq_mat(Ms).solve(fmpq_mat(ncols, 1, [rhs[r] for r in rows]))
    # full-system residual check (all nrows equations)
    for r in range(nrows):
        assert sum(fmpq(M[r, j]) * sol[j, 0] for j in range(ncols)) == rhs[r], ("inconsistent", n0, r)
    T = [sol[j, 0] * Dl for j in range(ncols)]
    assert all(t.q == 1 for t in T)
    pts.append(n0); Dvals.append(Dl); Tvals.append([t.p for t in T])
print(f"solved at {len(pts)} points ({time.time()-t0:.1f}s)")

def interp(xs, ys, deg):
    """exact polynomial of degree <= deg through the first deg+1 points; checked on the rest."""
    k = deg + 1
    V = fmpq_mat(k, k, [fmpq(x) ** e for x in xs[:k] for e in range(k)])
    c = V.solve(fmpq_mat(k, 1, [fmpq(y) for y in ys[:k]]))
    p = fmpq_poly([c[e, 0] for e in range(k)])
    for x, y in zip(xs[k:], ys[k:]):
        assert p(fmpq(x)) == y, "interpolation check failed"
    return p

Dpoly = interp(pts, Dvals, ncols)
Tpolys = [interp(pts, [tv[j] for tv in Tvals], ncols - 1 + 15) for j in range(ncols)]
g = Dpoly
for t in Tpolys:
    g = g.gcd(t)
print("deg Delta =", Dpoly.degree(), " deg gcd =", g.degree(), " max deg T_j =", max(t.degree() for t in Tpolys))
delta = Dpoly // g
assert delta * g == Dpoly
Tred = [t // g for t in Tpolys]
assert all(tr * g == t for tr, t in zip(Tred, Tpolys))
# make delta, T integral & primitive with positive leading coefficient of delta
from math import lcm, gcd
den = 1
for p in [delta] + Tred:
    for c in p.coeffs():
        den = lcm(den, int(c.q))
deltaZ = [int((c * den).p) for c in delta.coeffs()]
TZ = [[int((c * den).p) for c in t.coeffs()] for t in Tred]
cont = 0
for v in [deltaZ] + TZ:
    for c in v:
        cont = gcd(cont, c)
sgn = 1 if deltaZ[-1] > 0 else -1
deltaZ = [sgn * c // cont for c in deltaZ]
TZ = [[sgn * c // cont for c in v] for v in TZ]
print("delta(n) =", fmpz_poly(deltaZ))
print("max deg_n T_j =", max(len(v) - 1 for v in TZ), "; max coefficient bits =", max(abs(c).bit_length() for v in TZ for c in v))

with open("certificate.txt", "w") as fh:
    fh.write("# A-R680 lane B: creative-telescoping certificate for the order-3 recurrence of c_n\n")
    fh.write("# Identity in Q(n)(z):  sum_{i=0}^{3} P_i(n) f(z)^i / z = d/dz R(n,z) + n R(n,z) f'(z)/f(z),\n")
    fh.write("#   f = N/(z^4 (z^2-2)^4),  N = ((z-1)(z-2))^5 (z^2-2z+2)^3,  P_i = ../../tools/recurrence_c_n.txt,\n")
    fh.write("#   R(n,z) = PREFACTOR(z) * S(n,z) / (z^a (z^2-2)^b),   S(n,z) = sum_j T_j(n) z^j / DELTA(n).\n")
    fh.write("# Format: 'a', 'b', 'PREFACTOR', 'DELTA' (integer coeffs of DELTA(n), low degree first),\n")
    fh.write("#   then one line 'T j : c_0 c_1 ... c_d' per j = 0..dS (integer coeffs of T_j(n), low degree first).\n")
    fh.write(f"a {a}\nb {b}\nPREFACTOR (z-1)*(z-2)*(z**2-2*z+2)\ndS {dS}\n")
    fh.write("DELTA " + " ".join(str(c) for c in deltaZ) + "\n")
    for j, v in enumerate(TZ):
        fh.write(f"T {j} : " + " ".join(str(c) for c in v) + "\n")
print(f"wrote certificate.txt ({time.time()-t0:.1f}s)")
