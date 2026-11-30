#!/usr/bin/env python3
"""A-R680 lane B — rigorous ball enclosures of log c_n, n <= NMAX (default 10^7), by forward recursion in arb.

Recurrence (PROVED, prove_recurrence.py):  P_0(n)c_n + P_1(n)c_{n+1} + P_2(n)c_{n+2} + P_3(n)c_{n+3} = 0, n >= 0, with
P_0,P_1,P_2 having only negative and P_3 only positive coefficients, so for n >= 1
      c_{n+3} = (Q_0(n) c_n + Q_1(n) c_{n+1} + Q_2(n) c_{n+2}) / P_3(n),   Q_i := -P_i,  all of Q_i(n), P_3(n) > 0.
Start: c_1 = 7345, c_2 = 197269821, c_3 = 6099036995857 (exact). Q_i(n), P_3(n) are evaluated EXACTLY (fmpz_poly at an
integer); every arb operation (prec 128 bits) is a rigorous ball operation, so each computed ball contains the true c_n.
log of a ball is a ball containing log c_n; its endpoints (arb lower/upper) are converted to float64 and then moved one
ulp outward (np.nextafter), which is valid for any faithful double rounding.

OUTPUT (index convention!):  logc_lo_<tag>.npy, logc_hi_<tag>.npy : float64 arrays of length NMAX+1, INDEX = n,
   lo[n] <= log c_n <= hi[n] for 1 <= n <= NMAX;  entry 0 is log c_0 = log 1 = 0 (exact, lo[0] = hi[0] = 0.0).
   checkpoints_<tag>.txt : exact (mantissa, exponent) of mid and radius of the balls for c_m, m in {10^k} and the last
   three n (to restart the recursion), plus 30-digit enclosures of log c_m.
Checks: for n <= 300 the balls contain the exact c_n (power series) and lo/hi bracket log c_n (arb comparisons, 256 bits).
Usage: python3 enclosures.py [NMAX]"""
import sys, os, time, math
import numpy as np
from flint import arb, ctx, fmpz_poly, fmpz, fmpq

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from common import P_coeffs, exact_c

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 10**7
e10 = round(math.log10(NMAX))
tag = f"1e{e10}" if 10**e10 == NMAX else str(NMAX)
PREC = 128
ctx.prec = PREC
t0 = time.time()

Pc = P_coeffs()
assert all(c < 0 for i in range(3) for c in Pc[i]) and all(c > 0 for c in Pc[3])
Q0 = fmpz_poly([-c for c in Pc[0]]); Q1 = fmpz_poly([-c for c in Pc[1]]); Q2 = fmpz_poly([-c for c in Pc[2]])
P3 = fmpz_poly(Pc[3])

lo = np.empty(NMAX + 1, dtype=np.float64)
hi = np.empty(NMAX + 1, dtype=np.float64)
lo[0] = hi[0] = 0.0
KEEP = 300                                    # balls kept for the exact check
kept = [None, arb(7345), arb(197269821), arb(6099036995857)]
for k in (1, 2, 3):
    L = kept[k].log(); lo[k] = float(L.lower()); hi[k] = float(L.upper())
marks = {10**k for k in range(1, 9) if 10**k <= NMAX}
cps = {}
c_a, c_b, c_c = kept[1], kept[2], kept[3]     # c_m, c_{m+1}, c_{m+2}
minbits = 10**9
maxradlog = 0.0
report_every = max(NMAX // 10, 1)
for m in range(1, NMAX - 2):
    cn = (c_a * Q0(m) + c_b * Q1(m) + c_c * Q2(m)) / P3(m)
    k = m + 3
    L = cn.log()
    lo[k] = float(L.lower()); hi[k] = float(L.upper())
    rb = cn.rel_accuracy_bits()
    if rb < minbits:
        minbits = rb
    rl = float(L.rad())
    if rl > maxradlog:
        maxradlog = rl
    if k <= KEEP:
        kept.append(cn)
    if k in marks:
        cps[k] = cn
    c_a, c_b, c_c = c_b, c_c, cn
    if k % report_every == 0:
        print(f"  n = {k}: {time.time()-t0:.1f}s, min rel accuracy so far {minbits} bits", flush=True)
cps[NMAX - 2], cps[NMAX - 1], cps[NMAX] = c_a, c_b, c_c
t_rec = time.time() - t0
print(f"recursion to n = {NMAX}: {t_rec:.1f}s; minimum relative accuracy of the c_n balls: {minbits} bits "
      f"(max relative radius rad/mid < 2^-{minbits} = {2.0**-minbits:.3e}); max radius of the log c_n balls = {maxradlog:.3e}")

# outward rounding of the float conversions (one ulp; valid for any faithful rounding)
lo[1:] = np.nextafter(lo[1:], -np.inf)
hi[1:] = np.nextafter(hi[1:], np.inf)
assert np.all(lo[1:] < hi[1:]) and np.all(np.isfinite(lo)) and np.all(np.isfinite(hi))

# ---- check against the exact c_n, n <= 300
ce = exact_c(KEEP)
ctx.prec = 256
okc = all(kept[m].contains(arb(int(ce[m]))) for m in range(1, KEEP + 1))
okl = all((arb(float(lo[m])) < arb(int(ce[m])).log()) and (arb(int(ce[m])).log() < arb(float(hi[m]))) for m in range(1, KEEP + 1))
ctx.prec = PREC
print(f"check n <= {KEEP}: balls contain exact c_n: {okc}; lo[n] < log c_n < hi[n] (rigorous): {okl}")
assert okc and okl

# monotone sanity: log c_n increasing, supermultiplicativity spot-check  log c_{m+n} >= log c_m + log c_n
assert np.all(lo[2:] > hi[1:-1] - 1e9)   # trivial guard against NaN-like garbage
gap = lo[2:] - hi[1:-1]
print(f"min over n of (lo[n+1] - hi[n]) = {gap.min():.6f}  (c_n increasing iff > 0)")

np.save(os.path.join(HERE, f"logc_lo_{tag}.npy"), lo)
np.save(os.path.join(HERE, f"logc_hi_{tag}.npy"), hi)
print(f"wrote logc_lo_{tag}.npy, logc_hi_{tag}.npy (length {NMAX+1}, index = n)")

# ---- rigorous r = log lambda_3 by bisection on exact rationals (sign change of the cubic)
cub = fmpz_poly([-(3**3) * 5**5, -115523712, -39647694848, 2**20])
a_, b_ = fmpq(37810), fmpq(37812)
assert cub(a_) < 0 < cub(b_)
for _ in range(160):
    mid = (a_ + b_) / 2
    if cub(mid) < 0: a_ = mid
    else: b_ = mid
lam = arb(a_).union(arb(b_))
r = lam.log()
print(f"lambda_3 in {lam.str(30, radius=True)};  r = log lambda_3 = {r.str(30, radius=True)}")
assert r.overlaps(arb("10.5403551116962447518 +/- 1e-19"))

def dec_bounds(x, d):
    """rigorous decimal bounds (d digits after the point) of the arb x, rounded outward, from exact endpoints."""
    out = []
    for end, rnd in ((x.lower(), math.floor), (x.upper(), math.ceil)):
        mm, me = end.mid().man_exp()
        q = fmpq(int(mm)) * (fmpq(2) ** int(me) if int(me) >= 0 else fmpq(1, 2 ** (-int(me))))
        v = q * 10 ** d
        iv = int(v.p) // int(v.q) if rnd is math.floor else -((-int(v.p)) // int(v.q))
        sgn = "-" if iv < 0 else ""
        iv = abs(iv); ip, fp = divmod(iv, 10 ** d)
        out.append(f"{sgn}{ip}.{fp:0{d}d}")
    return out

with open(os.path.join(HERE, f"checkpoints_{tag}.txt"), "w") as fh:
    fh.write(f"# A-R680 lane B: ball enclosures of c_m (prec {PREC}); mid = mm*2^me, rad = rm*2^re (exact integers)\n")
    fh.write("# m  mm  me  rm  re  |  log c_m (30 digits)  |  r*m - log c_m\n")
    for m in sorted(cps):
        x = cps[m]
        mm, me = x.mid().man_exp(); rm, re_ = x.rad().man_exp()
        L = x.log()
        fh.write(f"{m} {mm} {me} {rm} {re_} | {L.str(30, radius=True)} | {(r * m - L).str(20, radius=True)}\n")
print("\nm, rigorous r*m - log c_m, and (r*m - log c_m) - 0.5 log m:")
for m in sorted(k for k in cps if k in marks):
    L = cps[m].log()
    d = r * m - L
    dl, du = dec_bounds(d, 22)
    el, eu = dec_bounds(d - arb(m).log() / 2, 12)
    print(f"  m = 10^{round(math.log10(m))}: r m - log c_m in [{dl}, {du}]   minus 0.5 log m in [{el}, {eu}]")
for m in sorted(k for k in cps if k in marks and k >= 10**6):
    L = cps[m].log()
    ll, lu = dec_bounds(L, 22)
    print(f"log c_{{{m}}} in [{ll}, {lu}]   (arb: {L.str(30, radius=True)})")
print(f"total {time.time()-t0:.1f}s")
