#!/usr/bin/env python3
"""Brute-force containment check of sample blocks of the PRODUCTION tables R1 ([1e7,1e8), w = 1e-6, K_j = 1581..5000) and R2 (first part,
n <= 1.5e8, w = 2e-6, K_j = 5000..6123) against an independent sieve (numpy) with the per-block window count K_j = min(Kmax, floor(sqrt(n_lo)/2)):
for n in {n_lo, mid, n_hi}:  Lminus - tol <= L_n^{(K_j)} <= Lplus + tol,  L_n = psi(4n) - sum_{k<K}[theta(3n/(3k+2)) - theta(4n/(4k+3))]
- sum_{1<=k<K}[theta(5n/(5k+1)) - theta(4n/(4k+1))].  theta is accumulated as int64 in units of 2^-30 (truncated logs), so the brute-force
value errs by at most N 2^-30 (< 0.5 for N < 5e8 terms); tol = 1.0 is far below the block widths (>= 1e-5 n >= 100)."""
import sys, math, numpy as np, time
t0 = time.time()
XS = 600_000_000
sieve = np.ones(XS + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(XS ** 0.5) + 1):
    if sieve[i]: sieve[i*i::i] = False
primes = np.nonzero(sieve)[0].astype(np.int64); del sieve
SC = 2 ** 30
t = np.floor(np.log(primes.astype(np.float64)) * SC).astype(np.int64)
cum = np.concatenate([[0], np.cumsum(t)])            # exact int64 sums of truncated logs
print(f"sieve to {XS}: {len(primes)} primes, {time.time()-t0:.0f}s;  theta(1e8) ~ {cum[np.searchsorted(primes, 10**8, side='right')]/SC:.6f} (lane A: 99987730.018022)")
def theta(y): return cum[np.searchsorted(primes, y, side="right")]
def pi(y): return int(np.searchsorted(primes, y, side="right"))
pp = []
for p in primes[primes <= int(XS ** 0.5) + 1]:
    q = int(p) * int(p)
    while q <= XS: pp.append((q, math.floor(math.log(int(p)) * SC))); q *= int(p)
pp.sort(); ppx = np.array([a for a, b in pp], dtype=np.int64); ppl = np.concatenate([[0], np.cumsum([b for a, b in pp])]).astype(np.int64)
def psi(y):
    u = int(np.searchsorted(ppx, y, side="right")); return theta(y) + ppl[u], pi(y) + u
def L_exact(n, K):
    v, N = psi(4 * n)
    for k in range(K):
        yb, ya = 3 * n // (3 * k + 2), 4 * n // (4 * k + 3)
        v -= theta(yb) - theta(ya); N += pi(yb) + pi(ya)
    for k in range(1, K):
        yb, ya = 5 * n // (5 * k + 1), 4 * n // (4 * k + 1)
        v -= theta(yb) - theta(ya); N += pi(yb) + pi(ya)
    return v / SC, N
def check(fn, picks, Kmax):
    rows = {}
    with open(fn) as f:
        for line in f:
            if line.startswith("#"): continue
            tt = line.split(); j = int(tt[0])
            if j in picks: rows[j] = tt
            if j > max(picks): break
    bad = 0
    for j in sorted(rows):
        tt = rows[j]; nlo, nhi, K, pex, k0b, k0bp = int(tt[1]), int(tt[2]), int(tt[3]), int(tt[4]), int(tt[5]), int(tt[6]); Lp, Lm = float(tt[7]), float(tt[8])
        assert K == min(Kmax, math.isqrt(nlo) // 2) and pex == 1 and k0b == 0 and k0bp == 0, (K, pex, k0b, k0bp)
        assert 4 * nhi <= XS
        for n in (nlo, (nlo + nhi) // 2, nhi):
            v, N = L_exact(n, K)
            ok = (Lm - 1.0 <= v <= Lp + 1.0)
            bad += (not ok)
            print(f"  {fn.split('/')[-1][:9]} j={j} [{nlo},{nhi}] K={K} n={n}: L_n={v:.4f}  Lminus={Lm:.4f} Lplus={Lp:.4f}  slack: {v-Lm:.3f} / {Lp-v:.3f}  N={N}  {'OK' if ok else 'VIOLATION'}")
    return bad
bad = check("blocks_R1_1e7_1e8_w1e-6.txt", {0, 1, 2, 777777, 1500000, 2302585, 2302586}, 10000)
bad += check("blocks_R2_1e8_1e11_w2e-6.txt", {0, 1, 2, 60000, 120000, 190000}, 10000)
print(f"production brute-force check: violations = {bad};  {time.time()-t0:.0f}s")
