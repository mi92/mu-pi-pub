#!/usr/bin/env python3
"""Exact per-n multiplier for K2H (5,3,4): L_n = log D_n = psi(4n) - log Phi_n with ALL admissible windows
(k < K_n = floor(sqrt(n)/2), i.e. window primes p > sqrt(4n)), for n <= NMAX.  Saves logD (float64) to logD_<NMAX>.npy.
Prints per-decade extremes of d_n = L_n/n - (4 - varpi) and of the per-n exponent
   mu_n = 1 + (L_n + r n - log 2) / (-log 4 - n log rho - L_n)      (c_n <= e^{rn}, |J_n| <= 4 rho^n).
"""
import sys, math, time
import numpy as np
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 10**7
t0 = time.time()
X = 4 * NMAX + 10
sieve = np.ones(X + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(X**0.5) + 1):
    if sieve[i]: sieve[i*i::i] = False
primes = np.nonzero(sieve)[0]
del sieve
theta = np.zeros(X + 1); theta[primes] = np.log(primes.astype(np.float64)); theta = np.cumsum(theta)
psi4 = theta[4 * np.arange(1, NMAX + 1)].copy()          # theta(4n); add prime powers
for p in primes[primes <= int(X**0.5)]:
    pk = p * p
    while pk <= X:
        # psi(4n) += log p for all n with 4n >= pk
        n0 = (pk + 3) // 4
        if n0 <= NMAX: psi4[n0 - 1:] += math.log(p)
        pk *= p
print(f"sieve to {X}: {len(primes)} primes, {time.time()-t0:.1f}s", flush=True)
n = np.arange(1, NMAX + 1, dtype=np.int64)
logPhi = np.zeros(NMAX + 1)
Kmax = int(math.isqrt(NMAX) // 2) + 1
for k in range(0, Kmax + 1):
    nmin = 4 * (k + 1) ** 2
    if nmin > NMAX: break
    nn = n[nmin - 1:]
    a1 = (4 * nn) // (4 * k + 3); b1 = (3 * nn) // (3 * k + 2)
    logPhi[nmin:] += theta[b1] - theta[a1]
    if k >= 1:
        a2 = (4 * nn) // (4 * k + 1); b2 = (5 * nn) // (5 * k + 1)
        logPhi[nmin:] += theta[b2] - theta[a2]
    if k % 200 == 0: print(f"  k={k} {time.time()-t0:.0f}s", flush=True)
logD = psi4 - logPhi[1:]
np.save(f"logD_{NMAX}.npy", logD)
varpi = 0.2939598992160392; C = 4 - varpi
r = 10.5403551116962447518; lrho = math.log(1458809 / 10**9)
d = logD / n - C
mu = 1 + (logD + r * n - math.log(2)) / (-math.log(4) - n * lrho - logD)
print(f"total {time.time()-t0:.0f}s")
lo = 1
while lo <= NMAX:
    hi = min(lo * 10, NMAX)
    seg = slice(lo - 1, hi)
    print(f"n in [{lo},{hi}]: d min {d[seg].min():+.5f} (n={lo+d[seg].argmin()}) max {d[seg].max():+.5f} (n={lo+d[seg].argmax()});"
          f"  mu_n max {mu[seg].max():.5f} (n={lo+mu[seg].argmax()}), mu_n at hi {mu[hi-1]:.5f}")
    lo *= 10
# finer: max of mu_n over [n0, NMAX] for thresholds
for n0 in [10**4, 3*10**4, 10**5, 3*10**5, 10**6, 3*10**6]:
    if n0 < NMAX: print(f"max mu_n over [{n0}, {NMAX}] = {mu[n0-1:].max():.5f} at n={n0+mu[n0-1:].argmax()}")
