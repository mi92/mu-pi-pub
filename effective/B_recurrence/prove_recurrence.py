#!/usr/bin/env python3
"""A-R680 lane B — PROOF CHECK of the order-3 P-recurrence of c_n by creative telescoping.

Claim.  For every integer n >= 0:   P_0(n) c_n + P_1(n) c_{n+1} + P_2(n) c_{n+2} + P_3(n) c_{n+3} = 0,
where c_n = [z^{4n}] N(z)^n (z^2-2)^{-4n} = constant term of the Laurent expansion of f(z)^n at z = 0,
f(z) = N(z)/(z^4 (z^2-2)^4),  N(z) = ((z-1)(z-2))^5 (z^2-2z+2)^3,  and P_i = ../../tools/recurrence_c_n.txt.

Proof (checked below).  certificate.txt gives R(n,z) = (z-1)(z-2)(z^2-2z+2) T(n,z) / (DELTA(n) z^12 (z^2-2)^11),
T in Z[n,z], DELTA = 1.  Step 1 checks the identity in Q(n,z)
      (*)   sum_{i=0}^{3} P_i(n) f(z)^i / z  =  dR/dz + n R f'(z)/f(z).
For a fixed integer n >= 0 multiply (*) by f^n:  sum_i P_i(n) f^{n+i}/z = d/dz ( R(n,z) f(z)^n ), since
d/dz(R f^n) = (R' + n R f'/f) f^n.  Both sides are rational functions of z; take the coefficient of z^{-1} in their
Laurent expansions at z = 0.  On the right it is 0 (a derivative of a Laurent series has no z^{-1} term); on the left it
is sum_i P_i(n) [z^0] f^{n+i} = sum_i P_i(n) c_{n+i}.  DELTA = 1, so no value of n is excluded.  QED.

Checks:  [1a] (*) by sympy: cancel(LHS - RHS) == 0 with n, z symbols (literal definitions, sympy's own d/dz);
         [1b] independent re-check with python-flint: (*) cleared of denominators is a polynomial identity of degree
              <= 16 in n with coefficients in Z[z]; it is verified exactly in Z[z] at 41 integer values of n (> 16);
         [2]  sign pattern: all coefficients of P_0, P_1, P_2 are < 0 and all of P_3 are > 0, hence for every real
              n >= 0: P_0(n), P_1(n), P_2(n) < 0 < P_3(n);  forward recursion c_{n+3} = (|P_0|c_n+|P_1|c_{n+1}+|P_2|c_{n+2})/P_3;
         [3]  task 1: the recurrence holds for the exact c_n (power series) for n = 0..300 (needs c_0..c_303).
Ends with the line 'PASS' iff every check holds."""
import os, sys, time
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
t00 = time.time()
ok_all = True
def check(name, cond):
    global ok_all
    print(f"[{'ok' if cond else 'FAIL'}] {name}")
    ok_all = ok_all and bool(cond)

n, z = sp.symbols('n z')

# ---- the recurrence: read the tools file, compare with the copy in common.py
from common import P_STR
tools_file = os.path.join(HERE, '..', 'tools', 'recurrence_c_n.txt')   # in the archive of the round: ../../tools/ (the label below)
P_file = [sp.expand(sp.sympify(l.split('=', 1)[1])) for l in open(tools_file).read().strip().splitlines()]
P = [sp.expand(sp.sympify(s)) for s in P_STR]
check("P_i in common.py == ../../tools/recurrence_c_n.txt", len(P_file) == 4 and all(sp.expand(x - y) == 0 for x, y in zip(P, P_file)))
check("deg_n P_i = 15", all(sp.Poly(p, n).degree() == 15 for p in P))

# ---- the certificate
cert = {}
Tco = {}
for line in open(os.path.join(HERE, 'certificate.txt')):
    if line.startswith('#') or not line.strip():
        continue
    if line.startswith('T '):
        head, data = line.split(':')
        Tco[int(head.split()[1])] = [int(x) for x in data.split()]
    else:
        k, v = line.split(None, 1); cert[k] = v.strip()
a, b, dS = int(cert['a']), int(cert['b']), int(cert['dS'])
PREF = sp.sympify(cert['PREFACTOR'])
DELTA = sum(int(c) * n**e for e, c in enumerate(cert['DELTA'].split()))
check("certificate has T_0..T_dS", sorted(Tco) == list(range(dS + 1)))
T = sum(sum(c * n**e for e, c in enumerate(Tco[j])) * z**j for j in range(dS + 1))
degn_T = max(len(Tco[j]) - 1 for j in Tco)
print(f"certificate: a = {a}, b = {b}, PREFACTOR = {PREF}, DELTA = {DELTA}, deg_z T = {dS}, deg_n T = {degn_T}")

N = ((z - 1) * (z - 2))**5 * (z**2 - 2*z + 2)**3
f = N / (z**4 * (z**2 - 2)**4)
R = PREF * T / (DELTA * z**a * (z**2 - 2)**b)

# ---- [1a] sympy: literal identity, cancel(difference) == 0
t0 = time.time()
LHS = sum(P[i] * f**i / z for i in range(4))
RHS = sp.diff(R, z) + n * R * sp.diff(f, z) / f
diff_canc = sp.cancel(LHS - RHS)
check(f"[1a] sympy cancel(sum P_i f^i/z - (R' + n R f'/f)) == 0   ({time.time()-t0:.1f}s)", diff_canc == 0)

# ---- [1b] python-flint: cleared identity, exact in Z[z] for 41 integer n
#   multiply (*) by z^{a+1} (z^2-2)^{b+1} N DELTA (a, b >= 12, 11 make every term polynomial):
#   sum_i P_i N^{i+1} z^{a-4i} (z^2-2)^{b+1-4i} DELTA
#     = N [ (PREF T)' z (z^2-2) - PREF T (a (z^2-2) + 2 b z^2) ] + n PREF T [ N' z (z^2-2) - N (12 z^2 - 8) ],
#   using f'/f = N'/N - 4/z - 8z/(z^2-2).  Degree in n: LHS <= 15 + deg DELTA, RHS <= 1 + deg_n T.
from flint import fmpz_poly
from common import P_coeffs, peval, N_coeffs
t0 = time.time()
zz = fmpz_poly([0, 1]); u = zz * (zz * zz - 2)
Nf = fmpz_poly(N_coeffs())
PREFf = fmpz_poly([-1, 1]) * fmpz_poly([-2, 1]) * fmpz_poly([2, -2, 1])
check("PREFACTOR == (z-1)(z-2)(z^2-2z+2) == rad N", sp.expand(PREF - sp.Poly(list(reversed([int(c) for c in PREFf.coeffs()])), z).as_expr()) == 0)
check("N (sympy) == N (flint)", sp.expand(N - sp.Poly(list(reversed([int(c) for c in Nf.coeffs()])), z).as_expr()) == 0)
Pc = P_coeffs()
Dco = [int(c) for c in cert['DELTA'].split()]
assert a >= 12 and b >= 11
deg_bound = max(15 + len(Dco) - 1, 1 + degn_T)
pts = list(range(0, 41))
good = True
for n0 in pts:
    Tn = fmpz_poly([peval(Tco[j], n0) for j in range(dS + 1)])
    Dn = peval(Dco, n0)
    lhs = sum((fmpz_poly([peval(Pc[i], n0) * Dn]) * Nf ** (i + 1) * zz ** (a - 4 * i) * (zz * zz - 2) ** (b + 1 - 4 * i)
               for i in range(4)), fmpz_poly([0]))
    rhs = Nf * ((PREFf * Tn).derivative() * u - PREFf * Tn * (a * (zz * zz - 2) + 2 * b * zz * zz)) \
          + n0 * PREFf * Tn * (Nf.derivative() * u - Nf * (12 * zz * zz - 8))
    good = good and (lhs == rhs)
check(f"[1b] flint: cleared identity exact in Z[z] at n = 0..40 (41 > degree bound {deg_bound} in n)   ({time.time()-t0:.1f}s)",
      good and len(pts) > deg_bound)

# ---- DELTA has no root at integers n >= 0
check("DELTA(n) is a nonzero constant (no excluded n)", sp.Poly(DELTA, n).degree() == 0 and DELTA != 0)

# ---- [2] sign pattern of the P_i
cs = [sp.Poly(p, n).all_coeffs() for p in P]
check("[2] all coefficients of P_0, P_1, P_2 < 0, all coefficients of P_3 > 0 (=> P_0,P_1,P_2 < 0 < P_3 for n >= 0)",
      all(c < 0 for c in cs[0] + cs[1] + cs[2]) and all(c > 0 for c in cs[3]))
print("factored:")
for i, p in enumerate(P):
    print(f"  P_{i}(n) = {sp.factor(p)}")

# ---- [3] task 1: exact c_n, n = 0..303
from common import exact_c
t0 = time.time()
c = exact_c(303)
check("c_1, c_2, c_3 = 7345, 197269821, 6099036995857", (c[1], c[2], c[3]) == (7345, 197269821, 6099036995857))
check("c_n integer for n <= 303", all(x.denominator == 1 for x in c))
bad = [m for m in range(0, 301) if sum(peval(Pc[i], m) * c[m + i] for i in range(4)) != 0]
check(f"[3] recurrence holds for the exact c_n at n = 0..300 (failures: {bad})   ({time.time()-t0:.1f}s)", not bad)

print(f"total {time.time()-t00:.1f}s")
if ok_all:
    print("PASS: the order-3 recurrence sum_{i=0}^3 P_i(n) c_{n+i} = 0 is PROVED for all integers n >= 0 (certificate.txt)")
else:
    print("FAIL")
    sys.exit(1)
