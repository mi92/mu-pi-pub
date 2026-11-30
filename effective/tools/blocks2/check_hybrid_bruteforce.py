#!/usr/bin/env python3
"""Brute-force check of theta_blocks2.c's HYBRID mode on a small range: recompute the included partial sums of 15 blocks of
hyb_test.txt (X = 4e8+10, blocks [1e8, 1e9], Kmax = 60, w = 1e-3) from a plain sieve, check the k0 counts and the psi flag against their
definitions, and check that the printed Lplus/Lminus enclose the brute-force values within the margin (plus float64 slack).
Usage: python3 check_hybrid_bruteforce.py hyb_test.txt   (the test file is produced by
       ./theta_blocks2 400000010 100000000 1000000000 60 1001 1000 hyb_test.txt hyb_report.txt)"""
import sys, math, numpy as np
fn = sys.argv[1] if len(sys.argv) > 1 else "hyb_test.txt"
X = 400000010; N = X + 1
sieve = np.ones(N + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(N ** 0.5) + 1):
    if sieve[i]: sieve[i*i::i] = False
primes = np.nonzero(sieve)[0]
cum = np.concatenate([[0.0], np.cumsum(np.log(primes.astype(np.float64)))])
def theta(y): return float(cum[np.searchsorted(primes, y, side="right")])
def pi(y): return int(np.searchsorted(primes, y, side="right"))
pp = []
for p in primes[primes <= int(N ** 0.5) + 1]:
    q = int(p) * int(p)
    while q <= N: pp.append((q, math.log(int(p)))); q *= int(p)
pp.sort(); ppx = np.array([a for a, b in pp]); ppl = np.concatenate([[0.0], np.cumsum([b for a, b in pp])])
def psi(y):
    u = int(np.searchsorted(ppx, y, side="right")); return theta(y) + float(ppl[u]), pi(y) + u
rows = [l.split() for l in open(fn) if not l.startswith("#")]
print("blocks:", len(rows))
bad = 0; checked = 0
for r in rows[::max(1, len(rows)//12)] + rows[-3:]:
    j, nlo, nhi, K, pex, k0b, k0bp = int(r[0]), int(r[1]), int(r[2]), int(r[3]), int(r[4]), int(r[5]), int(r[6])
    Lp, Lm = float(r[7]), float(r[8])
    assert K == min(60, math.isqrt(nlo) // 2), (K, nlo)
    assert pex == (4 * nhi <= X)
    c = 0
    while c < K and 3 * nhi >= (3 * c + 2) * (X + 1): c += 1
    assert c == k0b, (c, k0b)
    c = 0
    while 1 + c < K and 5 * nhi >= (5 * (c + 1) + 1) * (X + 1): c += 1
    assert c == k0bp, (c, k0bp)
    Sp = 0.0; Np = 0; Sm = 0.0; Nm = 0
    if pex:
        v, n_ = psi(4 * nhi); Sp += v; Np += n_
        v, n_ = psi(4 * nlo); Sm += v; Nm += n_
    for k in range(k0b, K):
        yb_lo, ya_hi = 3 * nlo // (3 * k + 2), 4 * nhi // (4 * k + 3)
        yb_hi, ya_lo = 3 * nhi // (3 * k + 2), 4 * nlo // (4 * k + 3)
        assert max(yb_lo, ya_hi, yb_hi, ya_lo) <= X
        Sp -= theta(yb_lo) - theta(ya_hi); Np += pi(yb_lo) + pi(ya_hi)
        Sm -= theta(yb_hi) - theta(ya_lo); Nm += pi(yb_hi) + pi(ya_lo)
    for k in range(1 + k0bp, K):
        yb_lo, ya_hi = 5 * nlo // (5 * k + 1), 4 * nhi // (4 * k + 1)
        yb_hi, ya_lo = 5 * nhi // (5 * k + 1), 4 * nlo // (4 * k + 1)
        assert max(yb_lo, ya_hi, yb_hi, ya_lo) <= X
        Sp -= theta(yb_lo) - theta(ya_hi); Np += pi(yb_lo) + pi(ya_hi)
        Sm -= theta(yb_hi) - theta(ya_lo); Nm += pi(yb_hi) + pi(ya_lo)
    Bc = 132 if 4 * nhi <= 72000000000 else 140
    mp = Np * Bc * 2.0 ** -53; mm = Nm * Bc * 2.0 ** -53
    tol = 2e-6 * max(1.0, abs(Sp))
    ok = (Lp >= Sp - tol) and (Lp <= Sp + mp + tol) and (Lm <= Sm + tol) and (Lm >= Sm - mm - tol)
    checked += 1; bad += (not ok)
    print(f"j={j} [{nlo},{nhi}] K={K} psi={pex} k0={k0b},{k0bp}: Lplus={Lp:.6f} brute={Sp:.6f} (+margin {mp:.2e}); Lminus={Lm:.6f} brute={Sm:.6f}  {'OK' if ok else 'MISMATCH'}")
print(f"hybrid brute-force check: {checked} blocks, mismatches = {bad}")
