#!/usr/bin/env python3
"""End-to-end check of verify_assembly.py's HYBRID node bounds: on the small hybrid configuration hyb2_test.txt (X = 4e7+10, blocks
[1e7, 1e8], K = 30, w = 1e-3; psi(4n) analytic for every block, up to two windows per family analytic for the largest n) the verifier dumps
per block A_up, B_up, A_lo, B_lo with  L_n <= A_up + B_up n  and  L_n >= A_lo + B_lo n  for all n in the block (hyb2_nodes.txt).  Here the
TRUE L_n = log D_n^{(30)} (all 30 windows exact, psi exact) is computed from an independent sieve to 4e8 and the two inequalities are
checked at n = n_lo, mid, n_hi for a sample of blocks.  theta in int64 units of 2^-30 (error < 0.1); tol = 0.5."""
import math, numpy as np, time
t0 = time.time()
XS = 400_000_100
sieve = np.ones(XS + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(XS ** 0.5) + 1):
    if sieve[i]: sieve[i*i::i] = False
primes = np.nonzero(sieve)[0].astype(np.int64); del sieve
SC = 2 ** 30
cum = np.concatenate([[0], np.cumsum(np.floor(np.log(primes.astype(np.float64)) * SC).astype(np.int64))])
def theta(y): return cum[np.searchsorted(primes, y, side="right")]
pp = []
for p in primes[primes <= int(XS ** 0.5) + 1]:
    q = int(p) * int(p)
    while q <= XS: pp.append((q, math.floor(math.log(int(p)) * SC))); q *= int(p)
pp.sort(); ppx = np.array([a for a, b in pp], dtype=np.int64); ppl = np.concatenate([[0], np.cumsum([b for a, b in pp])]).astype(np.int64)
def psi(y): return theta(y) + ppl[int(np.searchsorted(ppx, y, side="right"))]
def L_exact(n, K):
    v = psi(4 * n)
    for k in range(K): v -= theta(3 * n // (3 * k + 2)) - theta(4 * n // (4 * k + 3))
    for k in range(1, K): v -= theta(5 * n // (5 * k + 1)) - theta(4 * n // (4 * k + 1))
    return v / SC
nodes = {}
for line in open("hyb2_nodes.txt"):
    if line.startswith("#"): continue
    t = line.replace("np.float64(", "").replace(")", "").split()
    nodes[int(t[0])] = (int(t[1]), int(t[2]), int(t[3]), float(t[4]), float(t[5]), float(t[6]), float(t[7]))
k0 = {}
for line in open("hyb2_test.txt"):
    if line.startswith("#"): continue
    t = line.split(); k0[int(t[0])] = (int(t[4]), int(t[5]), int(t[6]))
J = len(nodes); picks = sorted(set([0, 1, 2, J // 4, J // 2, 3 * J // 4, J - 3, J - 2, J - 1] + [j for j in range(J) if k0[j][1] >= 1][:2] + [j for j in range(J) if k0[j][1] >= 2][:2]))
bad = 0; cnt = 0
for j in picks:
    nlo, nhi, K, Au, Bu, Al, Bl = nodes[j]
    for n in (nlo, (nlo + nhi) // 2, nhi):
        L = L_exact(n, K); up = Au + Bu * n; lo = Al + Bl * n
        ok = (lo - 0.5 <= L <= up + 0.5); bad += (not ok); cnt += 1
        print(f"  j={j} [{nlo},{nhi}] K={K} psi_exact={k0[j][0]} k0={k0[j][1]},{k0[j][2]} n={n}: L_n={L:.3f}  lower={lo:.3f} upper={up:.3f}  slack {L-lo:.1f} / {up-L:.1f}  {'OK' if ok else 'VIOLATION'}")
print(f"verifier hybrid-bound check: {cnt} checks on {len(picks)} blocks, violations = {bad};  {time.time()-t0:.0f}s")
