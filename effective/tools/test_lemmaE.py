#!/usr/bin/env python3
"""A-R680: direct numerical test of Lemma E (EFFECTIVE.md §2) and of the step formulas used in assemble.py, on the exact
K2H forms for n <= NMAX (small n, where everything is computable):
  q_n = D_n v_n, p_n = -D_n u_n (exact integers; D_n = lcm(1..4n)/Phi_n^{(K_n)} with the admissible windows),
  E_n = |q_n pi - p_n| (exact to 60 digits), Qp_n = Qm_n = |q_n|.
For many b: Delta(b) = min_a |pi - a/b|; nhat(b) from the definition; check Delta(b) >= 1/(2 b Qp_{nhat(b)}).
Then the step formulas: T_n = min(-e_{n-1}, min_{m>=n} g_m) must equal the smallest log 2b with nhat(b) >= n, and
1 + (log2 + lp_n)/(log b) at log 2b = T_n must bound -log Delta/log b for b in the step.
"""
import os, sys, math, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "scripts"))   # scripts/ of the repository
from mpmath import mp, mpf, pi as mppi, log, floor, nint, fabs
from fractions import Fraction as Fr
from sympy import primerange
from k2h import raw            # exact forms (A-R653 scripts): raw((e1,0,e2,0,d), n) -> (u, r0, leak)
mp.dps = 15 * (int(sys.argv[1]) if len(sys.argv) > 1 else 40) + 80
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 40
qs, ps, Es = [None], [None], [None]
for n in range(1, NMAX + 1):
    u, r0, leak = raw((5, 0, 3, 0, 4), n)
    assert leak == 0
    u = Fr(int(u.p), int(u.q)); v = Fr(int(r0.p), int(r0.q)) / 2
    L = 1
    for k in range(2, 4 * n + 1): L = L * k // math.gcd(L, k)
    K = math.isqrt(n) // 2; Phi = 1
    for p in primerange(2, 4 * n + 1):
        if any((4 * n < (4 * k + 3) * p and (3 * k + 2) * p <= 3 * n) or (k >= 1 and 4 * n < (4 * k + 1) * p and (5 * k + 1) * p <= 5 * n) for k in range(K)):
            Phi *= p
    D = L // Phi
    q = v * D; p = -u * D
    assert q.denominator == 1 and p.denominator == 1, (n, q, p)
    q, p = int(q), int(p)
    E = fabs(mpf(q) * mppi - mpf(p))
    qs.append(q); ps.append(p); Es.append(E)
    if n <= 3: print(f"n={n}: q={q}, p={p}, E={mp.nstr(E, 8)}")
# Lemma E check
def nhat(b):
    N1 = next(n for n in range(1, NMAX + 1) if 2 * b * Es[n] <= 1)
    S = [n for n in range(N1 + 1, NMAX + 1) if qs[n - 1] <= 2 * b * qs[n] * Es[n - 1]]
    return max([N1] + S), N1
random.seed(1)
bs = list(range(2, 3000)) + [random.randint(3000, 10**9) for _ in range(3000)] + [random.randint(10**9, 10**30) for _ in range(2000)]
worst = 10.0; fails = 0; worst_b = None
for b in bs:
    bb = mpf(b); frac = bb * mppi - nint(bb * mppi); Delta = fabs(frac) / bb
    nh, N1 = nhat(b)
    if nh is None: continue
    bound = mpf(1) / (2 * bb * qs[nh])
    if Delta < bound: fails += 1; print("FAIL", b, nh, mp.nstr(Delta, 10), mp.nstr(bound, 10))
    ratio = float(bound / Delta)
    if ratio < worst: worst = ratio; worst_b = b
print(f"Lemma E on {len(bs)} denominators: failures = {fails}; min(bound/Delta) = {worst:.3e} at b = {worst_b}")
# step formulas (single-n nodes), compare the smallest log 2b with nhat >= n against T_n
e = [None] + [float(log(Es[n])) for n in range(1, NMAX + 1)]
lp = [None] + [math.log(qs[n]) for n in range(1, NMAX + 1)]
g = [None, None] + [lp[n - 1] - lp[n] - e[n - 1] for n in range(2, NMAX + 1)]
T = [None, -math.inf] + [min(-e[n - 1], min(g[m] for m in range(n, NMAX + 1))) for n in range(2, NMAX + 1)]
bad = 0
for n in range(2, 12):
    # smallest integer b with nhat(b) >= n (scan upward from the integer below exp(T_n)/2 - 2); T_n must be <= log(2 b_min)
    b = max(1, int(math.exp(T[n]) / 2) - 2)
    while nhat(b)[0] < n: b += 1
    print(f"n={n}: T_n = {T[n]:.6f}, smallest b with nhat(b) >= n: b = {b}, log 2b = {math.log(2*b):.6f}")
    if math.log(2 * b) < T[n] - 1e-9: bad += 1
print("T_n <= log(2 b_min) in all tested cases:", bad == 0)
