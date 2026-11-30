#!/usr/bin/env python3
"""A-R680 lane B (extra) — explicit two-sided bounds of log c_n valid for EVERY n >= 1.
Three parts: A (below) with dyadic Lam_lo < lambda_3 < Lam_hi and rational coefficients; B the same with
Lam_lo = Lam_hi = lambda_3 exactly (coefficients in Q(lambda_3); THEOREM B, stated with r = log lambda_3);
C elementary (band from k = 3 with exact c_3..c_5, summation from N0 = 300, exact c_n for n < 300).

Uses only: the PROVED recurrence (prove_recurrence.py), its positive form
    rho_{k+2} = F(k; rho_k, rho_{k+1}),  F(k; x, y) = q_2(k) + q_1(k)/y + q_0(k)/(x y),  q_i = -P_i/P_3 > 0,
for the ratios rho_k = c_{k+1}/c_k (F is decreasing in x and in y for x, y > 0), the rigorous balls of c_{N-2}, c_{N-1},
c_N (N = 10^7) from checkpoints_1e7.txt and the arrays logc_lo/hi_1e7.npy.

Band:  L_k = Lam_lo (1 - 1/(2k) - A/k^2) <= rho_k <= U_k = Lam_hi (1 - 1/(2k) + A/k^2)  for all k >= N-2,
with dyadic rationals Lam_lo < lambda_3 < Lam_hi (|Lam - lambda_3| < 2^-150) and A = 1.
Induction step (for every integer k >= N-2):
   (I)  F(k; U_k, U_{k+1}) >= L_{k+2}      (II)  F(k; L_k, L_{k+1}) <= U_{k+2}
cleared of the positive denominators P_3 x y k^2 (k+1)^2 (k+2)^2 these are polynomial inequalities Phi_I(k) >= 0,
Phi_II(k) >= 0 of degree 21 with rational coefficients; proved for all real k >= N-2 by showing that every coefficient
of Phi(N-2+t) (a polynomial in t) is > 0 (exact fmpq arithmetic). Base case: rho_{N-2}, rho_{N-1} in the band (arb).
Summation (log(1-x) >= -x - x^2 for 0 <= x <= 1/2, log(1-y) <= -y, integral comparison) gives for n >= N:
   n log Lam_lo - (1/2) log n - K_lo  <=  log c_n  <=  n log Lam_hi - (1/2) log n - K_hi,
   K_lo = N log Lam_lo - (1/2)log N - log c_N + (1/2 + A + (1/2 + A/N)^2)/(N-1),  K_hi = N log Lam_hi - (1/2)log N - log c_N - A/(N-1),
and for n <= N the arrays are used; the all-n constants are K_lo_all = max(K_lo, max_{n<N} [n log Lam_lo - (1/2)log n - lo[n]])
and K_hi_all = min(K_hi, min_{n<N} [n log Lam_hi - (1/2)log n - hi[n]]) (computed in arb for every n < N)."""
import os, sys, time, math
import numpy as np
from flint import arb, ctx, fmpq, fmpq_poly, fmpz, fmpz_poly

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from common import P_coeffs

t0 = time.time()
ctx.prec = 256
N = 10**7
A = fmpq(1)
nS = N - 2

# ---- dyadic brackets of lambda_3, widened by the bracket width on both sides
cub = fmpz_poly([-(3**3) * 5**5, -115523712, -39647694848, 2**20])
a_, b_ = fmpq(37810), fmpq(37812)
assert cub(a_) < 0 < cub(b_)
for _ in range(165):
    mid = (a_ + b_) / 2
    if cub(mid) < 0: a_ = mid
    else: b_ = mid
w = b_ - a_
Lam_lo, Lam_hi = a_ - w, b_ + w
assert cub(Lam_lo) < 0 < cub(Lam_hi)
print(f"Lam_lo < lambda_3 < Lam_hi, Lam_hi - Lam_lo = {arb(Lam_hi - Lam_lo).str(4)}")

# ---- the polynomial inequalities
Pc = P_coeffs()
P0, P1, P2, P3 = [fmpq_poly(c) for c in Pc]
nn = fmpq_poly([0, 1]); s1 = fmpq_poly([1, 1]); s2 = fmpq_poly([2, 1])
half = fmpq(1, 2)
u = nn * nn - half * nn + A           # U_k = Lam_hi u(k)/k^2
l = nn * nn - half * nn - A           # L_k = Lam_lo l(k)/k^2
u1, u2, l1, l2 = u(s1), u(s2), l(s1), l(s2)
sq = nn * nn * s1 * s1 * s2 * s2      # k^2 (k+1)^2 (k+2)^2
PhiI = (-P2) * Lam_hi**2 * u * u1 * s2 * s2 + (-P1) * Lam_hi * u * s1 * s1 * s2 * s2 + (-P0) * sq \
       - P3 * Lam_hi**2 * Lam_lo * u * u1 * l2
PhiII = P3 * Lam_lo**2 * Lam_hi * l * l1 * u2 + P2 * Lam_lo**2 * l * l1 * s2 * s2 + P1 * Lam_lo * l * s1 * s1 * s2 * s2 + P0 * sq

def all_pos_after_shift(Phi, x0):
    co = Phi(fmpq_poly([x0, 1])).coeffs()
    return all(c > 0 for c in co), len(co) - 1, min(co)

okI, dI, mI = all_pos_after_shift(PhiI, nS)
okII, dII, mII = all_pos_after_shift(PhiII, nS)
print(f"(I)  Phi_I(N-2+t): degree {dI}, all coefficients > 0: {okI}")
print(f"(II) Phi_II(N-2+t): degree {dII}, all coefficients > 0: {okII}")
# information only: smallest decade from which the same Descartes certificate already works
for x0 in (3, 10, 100, 1000, 10**4, 10**5, 10**6):
    print(f"     start k0 = {x0}: (I) {all_pos_after_shift(PhiI, x0)[0]}, (II) {all_pos_after_shift(PhiII, x0)[0]}")
assert okI and okII

# ---- base case from the checkpoint balls
def load_ball(line):
    m, mm, me, rm, re_ = line.split('|')[0].split()
    return int(m), arb(arb((fmpz(int(mm)), fmpz(int(me)))), arb((fmpz(int(rm)), fmpz(int(re_)))))
balls = {}
for line in open(os.path.join(HERE, 'checkpoints_1e7.txt')):
    if line.startswith('#'): continue
    m, x = load_ball(line); balls[m] = x
cNm2, cNm1, cN = balls[N - 2], balls[N - 1], balls[N]
L_of = lambda k: arb(Lam_lo * (1 - fmpq(1, 2 * k) - A / k**2))
U_of = lambda k: arb(Lam_hi * (1 - fmpq(1, 2 * k) + A / k**2))
rho0, rho1 = cNm1 / cNm2, cN / cNm1
base = (L_of(N - 2) < rho0 < U_of(N - 2)) and (L_of(N - 1) < rho1 < U_of(N - 1))
print(f"base case rho_(N-2), rho_(N-1) in the band: {base}")
assert base
# position of the true ratios inside the band, in units of Lam/k^2 (should be about beta = 3/8 + 0.0084)
lam = arb(Lam_lo).union(arb(Lam_hi))
for k, rho in ((N - 2, rho0), (N - 1, rho1)):
    beta = (rho / lam - 1 + arb(1) / (2 * k)) * k * k
    print(f"   k = {k}: k^2 (rho_k/lambda - 1 + 1/(2k)) = {beta.str(8)}")

# ---- constants for n >= N
logcN = cN.log()
lLo, lHi = arb(Lam_lo).log(), arb(Lam_hi).log()
E_lo = arb(half + A + (half + A / N)**2) / (N - 1)
K_lo = N * lLo - arb(N).log() / 2 - logcN + E_lo
K_hi = N * lHi - arb(N).log() / 2 - logcN - arb(A) / (N - 1)
print(f"n >= N: K_lo = {K_lo.str(15)},  K_hi = {K_hi.str(15)}")

# ---- n < N from the arrays, every n, in arb (prec 128 suffices: values ~1e8, errors ~1e-30)
ctx.prec = 128
lo = np.load(os.path.join(HERE, 'logc_lo_1e7.npy')); hi = np.load(os.path.join(HERE, 'logc_hi_1e7.npy'))
assert lo.size == N + 1 and hi.size == N + 1
lLo128, lHi128 = arb(Lam_lo).log(), arb(Lam_hi).log()
gmax = None; gmin = None; nmax = nmin = None
t1 = time.time()
for n in range(1, N):
    hl = arb(n).log() / 2
    g1 = n * lLo128 - hl - arb(float(lo[n]))      # >= n log Lam_lo - (1/2)log n - log c_n
    g2 = n * lHi128 - hl - arb(float(hi[n]))      # <= n log Lam_hi - (1/2)log n - log c_n
    if gmax is None or g1.upper() > gmax:
        gmax = g1.upper(); nmax = n
    if gmin is None or g2.lower() < gmin:
        gmin = g2.lower(); nmin = n
print(f"n < N: max of upper(n log Lam_lo - log n/2 - lo[n]) = {gmax.str(15)} at n = {nmax};  "
      f"min of lower(n log Lam_hi - log n/2 - hi[n]) = {gmin.str(15)} at n = {nmin}   ({time.time()-t1:.1f}s)")
ctx.prec = 256
K_lo_all = gmax if gmax > K_lo.upper() else K_lo.upper()
K_hi_all = gmin if gmin < K_hi.lower() else K_hi.lower()

def dec(x, d, up):
    mm, me = x.mid().man_exp() if x.is_exact() else (x.upper() if up else x.lower()).mid().man_exp()
    q = fmpq(int(mm)) * (fmpq(2) ** int(me) if int(me) >= 0 else fmpq(1, 2 ** (-int(me))))
    v = q * 10**d
    iv = -((-int(v.p)) // int(v.q)) if up else int(v.p) // int(v.q)
    ip, fp = divmod(abs(iv), 10**d)
    return ("-" if iv < 0 else "") + f"{ip}.{fp:0{d}d}"

Klo_s = dec(arb(K_lo_all), 10, True)       # rounded up   (a larger K_lo is still valid)
Khi_s = dec(arb(K_hi_all), 10, False)      # rounded down (a smaller K_hi is still valid)
Klo_tail_s = dec(arb(K_lo.upper()), 10, True)   # sharper lower-bound constant, valid for n >= N only
r = lam.log()
print("\nTHEOREM (all n >= 1, rigorous):")
print(f"  n log Lam_lo - (1/2) log n - {Klo_s}  <=  log c_n  <=  n log Lam_hi - (1/2) log n - {Khi_s}")
print(f"  where Lam_lo < lambda_3 < Lam_hi are dyadic, log Lam_hi - log Lam_lo < {float((lHi - lLo).upper()):.2e};")
print(f"  i.e. c_n >= e^-{Klo_s} Lam_lo^n / sqrt(n)  and  c_n <= e^-{Khi_s} Lam_hi^n / sqrt(n)."
      f"  e^-K: {(-arb(fmpq(int(Klo_s.replace('.', '')), 10**10))).exp().str(8)}, {(-arb(fmpq(int(Khi_s.replace('.', '')), 10**10))).exp().str(8)}")
print(f"  for n >= N = 10^7 the lower-bound constant improves to K_lo_tail = {Klo_tail_s}")
print(f"  r = log lambda_3 = {r.str(25)}")
# ---- sanity (not part of the proof): restart the recursion from the checkpoint balls for 10^6 more steps and
#      check the all-n bounds at every n in (N, N + 10^6]; also re-derive c_{N-2..N} consistency
ctx.prec = 128
from flint import fmpz_poly as _fp
Q0 = _fp([-c for c in Pc[0]]); Q1 = _fp([-c for c in Pc[1]]); Q2 = _fp([-c for c in Pc[2]]); PP3 = _fp(Pc[3])
ca, cb, cc = cNm2, cNm1, cN
KloA, KhiA = arb(fmpq(int(Klo_s.replace('.', '')), 10**10)), arb(fmpq(int(Khi_s.replace('.', '')), 10**10))
okS = True; worst_lo = None; worst_hi = None
for m in range(N - 2, N - 2 + 10**6):
    cn_ = (ca * Q0(m) + cb * Q1(m) + cc * Q2(m)) / PP3(m)
    k = m + 3
    Lk = cn_.log(); hl = arb(k).log() / 2
    lower_b = k * lLo128 - hl - KloA; upper_b = k * lHi128 - hl - KhiA
    if not (lower_b < Lk < upper_b): okS = False; break
    ca, cb, cc = cb, cc, cn_
print(f"sanity: restart from checkpoints, n = N+1..N+10^6: all-n bounds hold for every n: {okS}; "
      f"at n = {k}: log c_n - lower = {(Lk - lower_b).str(6)}, upper - log c_n = {(upper_b - Lk).str(6)}")
assert okS
ctx.prec = 256
# =====================================================================================================
# PART B: the same induction with Lam_lo = Lam_hi = lambda_3 EXACTLY (bounds stated with r = log lambda_3 itself).
# The cubic C is irreducible over Q (flint factor), so 1, lam, lam^2 is a Q-basis of Q(lam): an element
# h0 + h1 lam + h2 lam^2 is 0 iff h0 = h1 = h2 = 0; otherwise its sign is certified by arb at 2000 bits.
# Phi(k) = H0(k) + H1(k) lam + H2(k) lam^2 after reducing lam^3 = (39647694848 lam^2 + 115523712 lam + 84375)/2^20.
assert len(cub.factor()[1]) == 1 and cub.factor()[1][0][1] == 1 and cub.factor()[1][0][0].degree() == 3
ctx.prec = 2000
aa, bb = fmpq(37810), fmpq(37812)
for _ in range(2100):
    mid = (aa + bb) / 2
    if cub(mid) < 0: aa = mid
    else: bb = mid
lamX = arb(aa).union(arb(bb))
c2, c1, c0 = fmpq(39647694848, 2**20), fmpq(115523712, 2**20), fmpq(84375, 2**20)
assert (lamX**3 - (c2 * lamX**2 + c1 * lamX + c0)).contains(0)
def descartes_K(G, x0):
    """G = [G0, G1, G2, G3] (fmpq_poly in k): Phi = sum_j G_j lam^j. True iff every coefficient of Phi(x0 + t), as an
    element of Q(lam), is zero or certified > 0, and the constant coefficient is > 0."""
    H = [G[0] + G[3] * c0, G[1] + G[3] * c1, G[2] + G[3] * c2]
    sh = [h(fmpq_poly([x0, 1])) for h in H]
    deg = max(h.degree() for h in sh)
    nz = 0
    for k in range(deg + 1):
        hk = [h.coeffs()[k] if k <= h.degree() else fmpq(0) for h in sh]
        if all(v == 0 for v in hk):
            if k == 0: return False, deg, nz
            continue
        val = arb(hk[0]) + arb(hk[1]) * lamX + arb(hk[2]) * lamX**2
        if not (val > 0): return False, deg, nz
        nz += 1
    return True, deg, nz
GI = [(-P0) * sq, (-P1) * u * s1 * s1 * s2 * s2, (-P2) * u * u1 * s2 * s2, (-P3) * u * u1 * l2]
GII = [P0 * sq, P1 * l * s1 * s1 * s2 * s2, P2 * l * l1 * s2 * s2, P3 * l * l1 * u2]
okBI, dBI, zBI = descartes_K(GI, nS)
okBII, dBII, zBII = descartes_K(GII, nS)
print(f"\nPART B (exact lambda_3): (I) all coefficients of Phi_I(N-2+t) zero or > 0: {okBI} ({zBI} nonzero of {dBI+1}); "
      f"(II): {okBII} ({zBII} nonzero of {dBII+1})")
for x0 in (3, 10, 100):
    print(f"     start k0 = {x0}: (I) {descartes_K(GI, x0)[0]}, (II) {descartes_K(GII, x0)[0]}")
assert okBI and okBII
Lx = lambda k: lamX * (1 - arb(fmpq(1, 2 * k)) - arb(A / k**2))
Ux = lambda k: lamX * (1 - arb(fmpq(1, 2 * k)) + arb(A / k**2))
baseB = (Lx(N - 2) < rho0 < Ux(N - 2)) and (Lx(N - 1) < rho1 < Ux(N - 1))
print(f"PART B base case: {baseB}")
assert baseB
ctx.prec = 256
rB = lamX.log()
K_loB = N * rB - arb(N).log() / 2 - logcN + E_lo
K_hiB = N * rB - arb(N).log() / 2 - logcN - arb(A) / (N - 1)
ctx.prec = 128
rB128 = rB
gmaxB = None; gminB = None; nmaxB = nminB = None
for n in range(1, N):
    hl = arb(n).log() / 2
    base_ = n * rB128 - hl
    g1 = base_ - arb(float(lo[n])); g2 = base_ - arb(float(hi[n]))
    if gmaxB is None or g1.upper() > gmaxB: gmaxB = g1.upper(); nmaxB = n
    if gminB is None or g2.lower() < gminB: gminB = g2.lower(); nminB = n
ctx.prec = 256
K_lo_allB = gmaxB if gmaxB > K_loB.upper() else K_loB.upper()
K_hi_allB = gminB if gminB < K_hiB.lower() else K_hiB.lower()
KloB_s = dec(arb(K_lo_allB), 10, True); KhiB_s = dec(arb(K_hi_allB), 10, False)
KloB_tail_s = dec(arb(K_loB.upper()), 10, True)
print(f"PART B: n >= N: K_lo = {K_loB.str(15)}, K_hi = {K_hiB.str(15)};  n < N: max at n = {nmaxB}: {gmaxB.str(15)}, "
      f"min at n = {nminB}: {gminB.str(15)}")
print("\nTHEOREM B (all n >= 1, rigorous; r = log lambda_3 exactly):")
print(f"  r n - (1/2) log n - {KloB_s}  <=  log c_n  <=  r n - (1/2) log n - {KhiB_s}")
print(f"  i.e. {(-arb(fmpq(int(KloB_s.replace('.', '')), 10**10))).exp().str(10)} * lambda_3^n / sqrt(n) <= c_n <= "
      f"{(-arb(fmpq(int(KhiB_s.replace('.', '')), 10**10))).exp().str(10)} * lambda_3^n / sqrt(n);  for n >= 10^7 the lower "
      f"constant improves to {KloB_tail_s}")
# =====================================================================================================
# PART C (elementary, Lean-friendly): no 10^7 recursion. The Descartes certificates of PART B hold from k0 = 3;
# base case rho_3, rho_4 in the band from the exact c_3, c_4, c_5; then the band holds for all k >= 3, and the
# summation is started at N0 = 300 with the exact c_300; for n < 300 the exact c_n are used.
from common import exact_c
okC = descartes_K(GI, 3)[0] and descartes_K(GII, 3)[0]
ctx.prec = 2000
ce = exact_c(300)
baseC = all(Lx(k) < arb(int(ce[k + 1])) / arb(int(ce[k])) < Ux(k) for k in (3, 4))
ctx.prec = 256
N0 = 300
lc0 = arb(int(ce[N0])).log()
E0 = arb(half + A + (half + A / N0)**2) / (N0 - 1)
K_loC = N0 * rB - arb(N0).log() / 2 - lc0 + E0
K_hiC = N0 * rB - arb(N0).log() / 2 - lc0 - arb(A) / (N0 - 1)
gC = [n * rB - arb(n).log() / 2 - arb(int(ce[n])).log() for n in range(1, N0)]
K_lo_allC = max([K_loC.upper()] + [g.upper() for g in gC])
K_hi_allC = min([K_hiC.lower()] + [g.lower() for g in gC])
KloC_s = dec(arb(K_lo_allC), 10, True); KhiC_s = dec(arb(K_hi_allC), 10, False)
print(f"\nPART C (elementary): Descartes from k0 = 3: {okC}; base case rho_3, rho_4 in band (exact c_3..c_5): {baseC}")
assert okC and baseC
print(f"  n >= 300: K_lo = {K_loC.str(12)}, K_hi = {K_hiC.str(12)}")
print(f"THEOREM C (all n >= 1, from exact c_n, n <= 300, only):  r n - (1/2)log n - {KloC_s} <= log c_n <= r n - (1/2)log n - {KhiC_s}")
with open(os.path.join(HERE, 'alln_bounds.txt'), 'w') as fh:
    fh.write("# A-R680 lane B: explicit bounds of log c_n valid for every n >= 1 (alln_bounds.py)\n")
    fh.write(f"Lam_lo = {Lam_lo.p}/{Lam_lo.q}\nLam_hi = {Lam_hi.p}/{Lam_hi.q}\n")
    fh.write(f"K_lo = {Klo_s}\nK_hi = {Khi_s}\nK_lo_tail = {Klo_tail_s}   # valid for n >= 10^7 in place of K_lo\n")
    fh.write("# n log Lam_lo - 0.5 log n - K_lo <= log c_n <= n log Lam_hi - 0.5 log n - K_hi  for all n >= 1\n")
    fh.write("# PART B (exact lambda_3, r = log lambda_3):  r n - 0.5 log n - KB_lo <= log c_n <= r n - 0.5 log n - KB_hi, all n >= 1\n")
    fh.write(f"KB_lo = {KloB_s}\nKB_hi = {KhiB_s}\nKB_lo_tail = {KloB_tail_s}   # valid for n >= 10^7 in place of KB_lo\n")
    fh.write("# PART C (elementary: band from k = 3, exact c_n for n <= 300 only), same form with r, all n >= 1\n")
    fh.write(f"KC_lo = {KloC_s}\nKC_hi = {KhiC_s}\n")
print(f"wrote alln_bounds.txt; total {time.time()-t0:.1f}s")
