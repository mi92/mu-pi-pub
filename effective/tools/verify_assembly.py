#!/usr/bin/env python3
"""verify_assembly.py -- A-R680 phase 3 (2026-10-21): INDEPENDENT re-verification, in ball arithmetic (Arb via python-flint),
of the assembly of Lemma E for pi.  Written without reusing the code of tools/assemble.py; the only shared inputs are the
block file of lane A (prime table), the dyadic bracket of lambda_3 (lane F / Lean), rho = 1458809/10^9 (Decay.lean) and the
published estimates (Buethe 2018 Thm 2; Johnston 2021 Cor. 3.3 = Buethe 2016 Thm 2 with T = 3e12; Broadbent et al. 2021
Table 14 rows log X = 50, 60, and Mathlib's psi(x) - theta(x) <= 2 sqrt(x) log x).

Every comparison below is a certified ball comparison (python-flint's `<=` returns True only if it holds for all members of
the balls); every per-node number is stored as an outward-rounded double, so that the real-number sequences E_n, Q^+_n, Q^-_n
of Lemma E are DEFINED by the stored doubles and the balls merely enclose them.

Setup (paper, Section 10.2): q_n = D_n^{(K_n)} c_n/2, p_n = -D_n^{(K_n)} u_n, |q_n pi - p_n| <= 4 rho^n D_n^{(K_n)}.
With L_n = log D_n^{(K_n)}, log c_n in [gamma^-_n, gamma^+_n] (Lean: cPS_lower / cPS_upper, n >= 3),
   e_n   = log 4 + n log rho + L^+_n           >= log |q_n pi - p_n|,
   l^+_n = L^+_n + gamma^+_n - log 2           >= log |q_n|,
   l^-_n = L^-_n + gamma^-_n - log 2           <= log |q_n|.
NODES: consecutive ranges [n_lo, n_hi] of n (from n = 10^7 on) carrying affine bounds  L_n <= A_up + B_up n,  L_n >= A_lo + B_lo n:
   blocks of lane A (10^7 <= n <= 10^11, K = 1000; B = 0),
   analytic nodes (n > 10^11): B_up = 4 - varpi_K (lower end), A_up = R(n_hi); B_lo = 4 - varpi_K (upper end), A_lo = -R'(n_hi),
   with the MONOTONE envelopes of the published error terms (the Broadbent row 60 is smaller than row 50, so E(y) is not
   increasing at y = e^60; the envelope sup_{y' <= y} E(y') is used -- assemble.py used E(y) itself there),
   a final tail node [N_A + 1, infinity) with uniform affine bounds.
ENVELOPES (Lemma E needs E nonincreasing and Q^+ nondecreasing):
   ehat_j(n) = max(e_j(n), C_j), C_j = sup of e over all later nodes = max(e_{j+1}(n_lo(j+1)), C_{j+1})  (backward recursion),
   lhat_j(n) = max(l_j(n), D_j), D_j = sup of l over all earlier nodes = max(l_{j-1}(n_hi(j-1)), D_{j-1})  (forward recursion).
   Both are piecewise affine on a node with one kink each; the kinks are extra evaluation points.
THE CERTIFICATE (differs from assemble.py's node-step argument):
   nhat(b) = n  implies  log 2b >= T_n := min(-ehat_{n-1}, g_n),  g_n = l^-_{n-1} - lhat_n - ehat_{n-1}    [Lemma E, both cases],
   hence mu_eff(b) = 1 + (log 2 + lhat_n)/log b <= M_n := 1 + (log 2 + lhat_n)/(T_n - log 2) = max(M^A_n, M^G_n),
   M^A_n = 1 + (log 2 + lhat_n)/(-ehat_{n-1} - log 2),  M^G_n = 1 + (log 2 + lhat_n)/(g_n - log 2).
   On every piece of [n_lo + 1, n_hi] on which ehat_{n-1} and lhat_n are affine, both are ratios of affine functions of n with
   positive denominators, hence monotone, so the maximum over the node is attained at the ends of the pieces (n_lo + 1, n_hi and
   the integers next to the kinks); n = n_lo is evaluated with the previous node (n - 1 in it).
   For b >= B:  N_1(b) >= n* := min{n : ehat_n <= -log 2B}, so  sup_{b >= B} mu_eff(b) <= max_{n >= n*} M_n.
   nhat(b) = n  also implies  log 2b <= Tsuf_{n+1} := min(-ehat_n, inf_{m >= n+1} g_m), so the largest b on the steps of a node
   with mu_eff(b) >= mu is at most exp(min((log 2 + lhat_{n_hi})/(mu - 1), Tsuf_{n_hi + 1} - log 2)).
   Tsuf is enclosed from both sides: its UPPER bound enters this cap, its LOWER bound the coverage of the tail (until
   2026-11-27 the cap used the lower bound, which is the wrong direction for a cap; the two differ by one rounding of a double).
   Tail (n > N_A): T_n >= affine lower bound, so every b with nhat(b) > N_A exceeds the threshold where the Lean theorems
   (pi_effective_6_0482_from for E1; exponent_of_exp_bounds with the uniform bounds for n >= N_T for the table) take over.

Usage:  python3 verify_assembly.py --blocks blocks_1e7_1e11.txt --mode e1     (N_A = 1.2e11; ~3 min)
        python3 verify_assembly.py --blocks blocks_1e7_1e11.txt --mode table  (N_A = 1e37; ~15 min)
"""
import sys, math, time, argparse, gzip
import numpy as np
from fractions import Fraction
from flint import arb, fmpq, ctx

ctx.prec = 256
ap = argparse.ArgumentParser()
ap.add_argument("--blocks", required=True, nargs="+", help="block files (lane A format, or theta_blocks2 9-column format), in order of n")
ap.add_argument("--first-n", type=int, default=10**7, help="first n of the block files (the sequences of Lemma E start here)")
ap.add_argument("--logqk", default="30498472.898", help="lower bound of log q_K (continued fraction covers 2 <= b < q_K)")
ap.add_argument("--lean-log10", default="122680112078", help="log10 of the b from which a Lean theorem certifies the exponent mu1 (E1 filter)")
ap.add_argument("--mode", choices=["e1", "table"], default="e1")
ap.add_argument("--mu1", default="6.0482", help="exponent of Theorem E1 (the Lean theorem at --lean-log10 must certify it)")
ap.add_argument("--laneB", action="store_true", help="use lane B's Theorem C constants for log c_n instead of the Lean-proved ones")
ap.add_argument("--NA", default=None, help="end of the explicit nodes (default 1.2e11 for e1, 1e37 for table)")
ap.add_argument("--out", default=None)
ap.add_argument("--dump-nodes", default=None, help="write the per-block affine bounds (j n_lo n_hi K A_up B_up A_lo B_lo) to this file (for checks)")
args = ap.parse_args()
t0 = time.time()
LOG = open(args.out, "w") if args.out else None
def P(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True)
    if LOG: LOG.write(s + "\n"); LOG.flush()

# ------------------------------------------------------------------ helpers
U53 = 2.0 ** -53
def up(x):      # a double >= every member of the ball x (exact arb(f) >= x.upper())
    xu = x.upper(); f = float(xu)
    while arb(f) < xu: f = math.nextafter(f, math.inf)
    assert arb(f) >= xu
    return f
def dn(x):
    xl = x.lower(); f = float(xl)
    while arb(f) > xl: f = math.nextafter(f, -math.inf)
    assert arb(f) <= xl
    return f
def ceil_up(x):   # an integer >= every member of x
    return int(x.upper().ceil().unique_fmpz())
def floor_dn(x):
    return int(x.lower().floor().unique_fmpz())
def amax(a, b): return a.max(b)
def amin(a, b): return a.min(b)
def A(x): return arb(x)
def certified_le(a, b): return bool(a <= b)
def show(x, d=12):   # print the ball
    return x.str(d, radius=True)

LOG2 = A(2).log(); LOG4 = A(4).log(); LOG10 = A(10).log()
RHO = A(fmpq(1458809, 10**9)); LOGRHO = RHO.log()                 # |J_n| <= 4 rho^n for all n >= 1 (Decay.lean, J534_norm_le)
LAM_LO = A(fmpq(41573624476644955, 2**40)); LAM_HI = LAM_LO + A(fmpq(1, 2**40))   # lane F: Lam_lo < lambda_3 < Lam_hi (Lean)
# certify the bracket of the dominant root of 2^20 x^3 - 39647694848 x^2 - 115523712 x - 3^3 5^5 (exact rational arithmetic)
def cubic(x): return 2**20 * x**3 - 39647694848 * x**2 - 115523712 * x - 3**3 * 5**5
_lo = Fraction(41573624476644955, 2**40); _hi = _lo + Fraction(1, 2**40)
assert cubic(_lo) < 0 < cubic(_hi), "lambda_3 bracket"
_vertex = Fraction(39647694848, 3 * 2**20)      # larger root of the derivative is below this + ... : derivative positive beyond
assert 3 * 2**20 * _lo**2 - 2 * 39647694848 * _lo - 115523712 > 0 and _lo > _vertex, "cubic increasing on [Lam_lo, oo)"
R_LO = LAM_LO.log(); R_HI = LAM_HI.log()                           # r = log lambda_3 in [R_LO, R_HI]
if args.laneB:   # lane B THEOREM C (every n >= 1): r n - log(n)/2 - 1.6385800231 <= log c_n <= r n - log(n)/2 - 1.6264546152
    GAM_LO_C, GAM_HI_C, GAM_HI_HALFLOG = A("1.6385800231"), A("1.6264546152"), True
else:            # Lean: cPS_lower (n >= 3): exp(log Lam_lo n - log n/2 - 3) <= c_n;  cPS_upper (n >= 3): c_n <= Lam_hi^n
    GAM_LO_C, GAM_HI_C, GAM_HI_HALFLOG = A(3), A(0), False
P(f"# verify_assembly.py  mode={args.mode}  prec={ctx.prec}  growth={'laneB' if args.laneB else 'Lean (cPS_lower/cPS_upper)'}")
P(f"# log rho = {show(LOGRHO)}   log Lam_lo = {show(R_LO, 20)}   log Lam_hi - log Lam_lo = {show(R_HI - R_LO, 3)}")

# ------------------------------------------------------------------ published estimates for theta and psi (integer arguments)
Y1 = 10**19                     # Buethe 2018 Thm 2: (1.5) |x - psi(x)| <= 0.94 sqrt x (11 < x <= 1e19); (1.6) x - theta(x) <= 1.95 sqrt x
                                # for INTEGERS 1423 <= x <= 1e19 (false for real x in (1426.47, 1427)); (1.7) theta(x) < x (1 <= x <= 1e19)
Y2 = Fraction(1101, 1000) * 10**26   # Johnston 2021 Cor. 3.3: |theta(x) - x|, |psi(x) - x| < sqrt(x) log^2(x)/(8 pi) for 599 (59) <= x <= 1.101e26
E60 = A(60).exp()               # Broadbent et al. 2021 Table 14: (1 - m0) x < theta(x) < (1 + M0) x for x > X0
M0_50, m0_50 = A("1.1199e-9"), A("1.1344e-9")      # row log X0 = 50 (used for y > 1.101e26 > e^50)
M0_60, m0_60 = A("1.2215e-11"), A("1.2312e-11")    # row log X0 = 60
C_DN_E60 = m0_50 * E60          # sup of the row-50 bound just below e^60: the monotone envelope of E_dn/E_up for y > e^60
C_UP_E60 = M0_50 * E60
PI8 = 8 * arb.pi()
def rh_term(y):   # sqrt(y) log^2(y)/(8 pi)
    return y.sqrt() * y.log() ** 2 / PI8
def yrange(y_int):   # range index of an integer endpoint y: 1: <= 1e19, 2: <= 1.101e26, 3: <= e^60, 4: > e^60
    if y_int <= Y1: return 1
    if y_int <= Y2: return 2
    if A(y_int) <= E60: return 3
    assert A(y_int) > E60
    return 4
def Ebar_dn_int(y):   # theta(y) >= y - Ebar_dn(y), monotone envelope, integer y >= 1423
    r = yrange(y); ya = A(y)
    if r == 1: return A("1.95") * ya.sqrt()
    if r == 2: return rh_term(ya)
    if r == 3: return m0_50 * ya
    return amax(m0_60 * ya, C_DN_E60)
def Ebar_up_int(y):   # theta(y) <= y + Ebar_up(y)
    r = yrange(y); ya = A(y)
    if r == 1: return A(0)
    if r == 2: return rh_term(ya)
    if r == 3: return M0_50 * ya
    return amax(M0_60 * ya, C_UP_E60)
def Psibar_up_int(x):   # psi(x) <= x + Psibar_up(x); x = 4n > 11; beyond 1.101e26: psi <= theta + 2 sqrt x log x (Mathlib psi_sub_theta_le)
    r = yrange(x); xa = A(x)
    if r == 1: return A("0.94") * xa.sqrt()
    if r == 2: return rh_term(xa)
    return Ebar_up_int(x) + 2 * xa.sqrt() * xa.log()
def Psibar_dn_int(x):   # psi(x) >= x - Psibar_dn(x); beyond 1.101e26: psi >= theta
    r = yrange(x); xa = A(x)
    if r == 1: return A("0.94") * xa.sqrt()
    if r == 2: return rh_term(xa)
    return Ebar_dn_int(x)

# ------------------------------------------------------------------ window families and their prefix sums (float64 + rigorous margins)
# windows: k in [0, K): primes in (floor(4n/(4k+3)), floor(3n/(3k+2))];  k in [1, K): (floor(4n/(4k+1)), floor(5n/(5k+1))]
# varpi_K = sum_{k<K} 1/((3k+2)(4k+3)) + sum_{1<=k<K} 1/((5k+1)(4k+1))   (= sum (beta_k - alpha_k) exactly)
KMAX = 10**7 + 2 if args.mode == "table" else 2 * 10**4
kk = np.arange(0, KMAX, dtype=np.float64)
FAM = {}   # name -> (cnum, cden, kmin, prefix of c_k, prefix of sqrt(c_k))
def prefix(terms):
    return np.concatenate([[0.0], np.cumsum(terms)])
for name, cnum, cden, kmin in (("b1", 3, 2, 0), ("a1", 4, 3, 0), ("b2", 5, 1, 1), ("a2", 4, 1, 1)):
    terms = cnum / (cnum * kk + cden)
    if kmin == 1: terms[0] = 0.0
    FAM[name] = (cnum, cden, kmin, prefix(terms), prefix(np.sqrt(terms)))
w1 = 1.0 / ((3 * kk + 2) * (4 * kk + 3)); w2 = 1.0 / ((5 * kk + 1) * (4 * kk + 1)); w2[0] = 0.0
W1, W2 = prefix(w1), prefix(w2)
del kk, w1, w2
def psum(Parr, ka, kb):
    """rigorous enclosure of the sum of the terms k in [ka, kb) from the float64 prefix array P (sequential cumsum of positive,
    correctly rounded terms, each with <= 2 roundings): |P[k] - true| <= (k+4) 2^-53 P[k]; the difference is formed in arb."""
    if kb <= ka: return A(0)
    Pb, Pa = float(Parr[kb]), float(Parr[ka]); m = (kb + 4) * U53
    err = m * (Pa + Pb)
    return (A(Pb) - A(Pa)) + arb(0, err)
def varpi_bounds(K):   # ball enclosing varpi_K
    return psum(W1, 0, K) + psum(W2, 1, K)
def count_above(cnum, cden, kmin, K, nh, Y):
    """number of windows k in [kmin, K) of this family with endpoint coefficient c_k n_hi > Y, rounded UP (safe: a window put in
    the higher range gets the larger envelope bound)."""
    x = (A(cnum) * nh / Y - cden) / cnum     # k < x
    c = ceil_up(x)
    return min(max(c, kmin), K)
def window_sum(nh, K, fam, which):
    """sum over the windows of family fam of Ebar_which(c_k n_hi), via the range classification at n_hi."""
    cnum, cden, kmin, Pc, Ps = FAM[fam]
    nha = A(nh)
    k3 = count_above(cnum, cden, kmin, K, nha, E60)
    k2 = max(k3, count_above(cnum, cden, kmin, K, nha, A(fmpq(Y2.numerator, Y2.denominator))))
    k1 = max(k2, count_above(cnum, cden, kmin, K, nha, A(Y1)))
    sq = nha.sqrt(); tot = A(0)
    if which == "dn":
        tot += A("1.95") * sq * psum(Ps, k1, K)
        tot += sq * (A(fmpq(3, 2)) * nha).log() ** 2 / PI8 * psum(Ps, k2, k1)
        tot += m0_50 * nha * psum(Pc, k3, k2)
        tot += m0_60 * nha * psum(Pc, kmin, k3) + C_DN_E60 * max(0, k3 - kmin)
    else:
        tot += sq * (A(fmpq(3, 2)) * nha).log() ** 2 / PI8 * psum(Ps, k2, k1)
        tot += M0_50 * nha * psum(Pc, k3, k2)
        tot += M0_60 * nha * psum(Pc, kmin, k3) + C_UP_E60 * max(0, k3 - kmin)
    return tot
def R_up(nh, K):    # L_n <= (4 - varpi_K) n + R_up(n_hi) for n <= n_hi
    return Psibar_up_int(4 * nh) + (2 * K - 1) + window_sum(nh, K, "b1", "dn") + window_sum(nh, K, "b2", "dn") \
           + window_sum(nh, K, "a1", "up") + window_sum(nh, K, "a2", "up")
def R_dn(nh, K):    # L_n >= (4 - varpi_K) n - R_dn(n_hi)
    return Psibar_dn_int(4 * nh) + (2 * K - 1) + window_sum(nh, K, "b1", "up") + window_sum(nh, K, "b2", "up") \
           + window_sum(nh, K, "a1", "dn") + window_sum(nh, K, "a2", "dn")
def node_ok(nl, K):   # side conditions: removability (n >= 4K^2) and every endpoint >= 1423 (smallest: floor(4n/(4K-1)))
    return K >= 1 and 4 * K * K <= nl and (4 * nl) // (4 * K - 1) >= 1423
# float estimate of U(n)/n for the choice of K (any K is valid; the choice only affects the quality of the bound)
def R_up_float(nh, K):
    tot = 0.94 * math.sqrt(4 * nh) if 4 * nh <= Y1 else math.sqrt(4 * nh) * math.log(4 * nh) ** 2 / (8 * math.pi) if 4 * nh <= Y2 else 1.2e-9 * 4 * nh
    tot += 2 * K - 1
    for fam in ("b1", "b2", "a1", "a2"):
        cnum, cden, kmin, Pc, Ps = FAM[fam]
        dnw = fam[0] == "b"
        x1 = (cnum * nh / Y1 - cden) / cnum; k1 = min(max(math.ceil(x1), kmin), K)
        x2 = (cnum * nh / float(Y2) - cden) / cnum; k2 = min(max(math.ceil(x2), kmin), K)
        if dnw: tot += 1.95 * math.sqrt(nh) * (Ps[K] - Ps[k1])
        tot += math.sqrt(nh) * math.log(1.5 * nh) ** 2 / (8 * math.pi) * (Ps[k1] - Ps[k2]) + 1.14e-9 * nh * (Pc[k2] - Pc[kmin])
    return tot
def choose_K(nl, nh):
    best = None
    cbrt = nl ** (1 / 3)
    for c in (0.03, 0.06, 0.1, 0.15, 0.25, 0.4, 0.7, 1.2, 2.0):
        K = max(2, int(c * cbrt)); K = min(K, KMAX - 2, int(math.isqrt(nl) // 2))
        if not node_ok(nl, K): continue
        val = (4 - (W1[K] + W2[K])) * nh + R_up_float(nh, K)
        if best is None or val < best[0]: best = (val, K)
    return best[1]

# ------------------------------------------------------------------ uniform (affine in n) bounds for ALL n >= N with K windows
def uniform_rates(N, K):
    """returns balls (s_plus, s_minus) with  L_n <= s_plus n  and  L_n >= s_minus n  for every n >= N (K windows, integer n)."""
    Na = A(N)
    ymin = (4 * N) // (4 * K - 1)         # smallest endpoint (integer); all endpoints y >= ymin
    assert ymin >= 1423
    def sup_rel(kind):   # sup over y >= ymin of Ebar_kind(y)/y
        cands = []
        if ymin <= Y1 and kind == "dn": cands.append(A("1.95") / A(ymin).sqrt())
        if ymin <= Y2:
            y0 = A(max(ymin, Y1)); cands.append(y0.log() ** 2 / (PI8 * y0.sqrt()))     # decreasing in y for y >= e^4
        if A(ymin) <= E60: cands.append(m0_50 if kind == "dn" else M0_50)
        yy = amax(A(ymin), E60)
        cands.append(amax(m0_60 if kind == "dn" else M0_60, (C_DN_E60 if kind == "dn" else C_UP_E60) / yy))
        out = cands[0]
        for c in cands[1:]: out = amax(out, c)
        return out
    rel_dn, rel_up = sup_rel("dn"), sup_rel("up")
    def sup_psi(kind):   # sup over x >= 4N of Psibar_kind(x)/x
        x0 = 4 * N; cands = []
        if x0 <= Y1: cands.append(A("0.94") / A(x0).sqrt())
        if x0 <= Y2:
            xa = A(max(x0, Y1)); cands.append(xa.log() ** 2 / (PI8 * xa.sqrt()))
        xa = A(max(x0, int(Y2)))
        extra = 2 * xa.log() / xa.sqrt() if kind == "up" else A(0)     # 2 sqrt x log x / x, decreasing for x >= e^2
        cands.append(sup_rel_from(kind, max(x0, int(Y2) + 1)) + extra)
        out = cands[0]
        for c in cands[1:]: out = amax(out, c)
        return out
    def sup_rel_from(kind, y0):
        cands = []
        if A(y0) <= E60: cands.append(m0_50 if kind == "dn" else M0_50)
        yy = amax(A(y0), E60)
        cands.append(amax(m0_60 if kind == "dn" else M0_60, (C_DN_E60 if kind == "dn" else C_UP_E60) / yy))
        out = cands[0]
        for c in cands[1:]: out = amax(out, c)
        return out
    psi_up, psi_dn = sup_psi("up"), sup_psi("dn")
    Sb = psum(FAM["b1"][3], 0, K) + psum(FAM["b2"][3], 1, K)
    Sa = psum(FAM["a1"][3], 0, K) + psum(FAM["a2"][3], 1, K)
    vp = varpi_bounds(K)
    s_plus = 4 - vp + 4 * psi_up + A(2 * K - 1) / Na + rel_dn * Sb + rel_up * Sa     # psi(4n) <= 4n + Psibar_up(4n) <= 4n + 4 n psi_up  (the 4 was missing until 2026-11-22: CHANGELOG.md)
    s_minus = 4 - vp - 4 * psi_dn - A(2 * K - 1) / Na - rel_up * Sb - rel_dn * Sa    # psi(4n) >= 4n - Psibar_dn(4n) >= 4n - 4 n psi_dn
    return s_plus, s_minus, vp, rel_dn, rel_up

# ------------------------------------------------------------------ node list
# block files: lane A format (j n_lo n_hi Lplus Lminus; K = 1000, everything exact) or theta_blocks2 format
# (j n_lo n_hi K_j psi_exact k0_beta k0_betap Lplus Lminus; Lplus/Lminus are the exact partial sums over the INCLUDED terms,
# psi(4n) included iff psi_exact, family-1 windows k >= k0_beta, family-2 windows k >= 1 + k0_betap; the excluded terms are
# bounded analytically below).  Lplus >= included part of L_n and Lminus <= included part, for every n of the block.
def f_up(x):  return math.nextafter(x, math.inf)     # the parsed double is correctly rounded; one ulp outward is a bound
def f_dn(x):  return math.nextafter(x, -math.inf)
blocks = []    # (n_lo, n_hi, K, psi_exact, k0b, k0bp, Lp_up, Lm_dn)
for fn in args.blocks:
    opener = gzip.open if fn.endswith(".gz") else open
    cnt = 0
    with opener(fn, "rt") as f:
        for line in f:
            if line.startswith("#") or not line.strip(): continue
            t = line.split()
            if len(t) == 5:
                blocks.append((int(t[1]), int(t[2]), 1000, 1, 0, 0, f_up(float(t[3])), f_dn(float(t[4]))))
            else:
                blocks.append((int(t[1]), int(t[2]), int(t[3]), int(t[4]), int(t[5]), int(t[6]), f_up(float(t[7])), f_dn(float(t[8]))))
            cnt += 1
    P(f"#   {fn.split('/')[-1]}: {cnt} blocks, n in [{blocks[-cnt][0]}, {blocks[-1][1]}]")
blocks.sort(key=lambda b: b[0])
assert blocks[0][0] == args.first_n and all(blocks[i + 1][0] == blocks[i][1] + 1 for i in range(len(blocks) - 1)), "blocks not contiguous"
assert all(4 * b[2] * b[2] <= b[0] and b[2] >= 1 for b in blocks), "window count not admissible"
N_BLK_END = blocks[-1][1]
NHYB = sum(1 for b in blocks if b[3] == 0 or b[4] > 0 or b[5] > 0)
P(f"# blocks: {len(blocks)} contiguous, n in [{blocks[0][0]}, {N_BLK_END}], K from {blocks[0][2]} to {blocks[-1][2]}; hybrid blocks: {NHYB};  {time.time()-t0:.0f}s")

NA = int(float(args.NA)) if args.NA else (12 * 10**10 if args.mode == "e1" else 10**37)
def grid_width(n):
    if args.mode == "e1": return Fraction(1, 10**5)
    if n < 10**14: return Fraction(1, 10**5)
    if n < 10**20: return Fraction(1, 10**4)
    return Fraction(1, 10**3)
FINE = []   # (n_from, n_to, width) refinement windows in table mode
if args.mode == "table":
    for nc in (1.17e11, 3.33e11, 1.67e12, 6.26e12, 6.85e13, 5.05e14, 3.44e15, 2.04e16, 1.49e17, 3.59e18, 2.38e19, 1.29e26):
        FINE.append((int(nc * 0.85), int(nc * 1.15), Fraction(1, 10**5)))
def width_at(n):
    w = grid_width(n)
    for a, b, wf in FINE:
        if a <= n <= b: w = min(w, wf)
    return w
anodes = []   # (n_lo, n_hi, K)
n = N_BLK_END + 1
while n <= NA:
    w = width_at(n)
    nh = min(n + int(n * w), NA)
    if nh < n: nh = n
    anodes.append((n, nh))
    n = nh + 1
P(f"# analytic nodes: {len(anodes)}, n in [{anodes[0][0]}, {anodes[-1][1]}];  N_A = {NA}")

# per-node affine data (doubles, outward): A_up, B_up, A_lo, B_lo  with  L_n <= A_up + B_up n,  L_n >= A_lo + B_lo n
NB = len(blocks); NAN = len(anodes); NN = NB + NAN
n_lo = np.zeros(NN, dtype=object); n_hi = np.zeros(NN, dtype=object)
A_up = np.zeros(NN); B_up = np.zeros(NN); A_lo = np.zeros(NN); B_lo = np.zeros(NN); Kw = np.zeros(NN, dtype=np.int64)
def hybrid_parts(nh, k0b, k0bp, psi_an):
    """analytic bounds for the excluded terms of a hybrid block, valid for every n <= n_hi:
       upper: sum_{excluded k} [-(beta_k - alpha_k) n + 1 + Ebar_dn(beta_k n) + Ebar_up(alpha_k n)] + [psi analytic]: 4n + Psibar_up(4n)
       lower: sum_{excluded k} [-(beta_k - alpha_k) n - 1 - Ebar_up(beta_k n) - Ebar_dn(alpha_k n)] + [psi analytic]: 4n - Psibar_dn(4n)
       returned as (dA_up, dB_up, dA_lo, dB_lo): the linear part in dB, the constants (taken at n_hi, all increasing in n) in dA."""
    lin = -(psum(W1, 0, k0b) + psum(W2, 1, k0bp + 1)) + (4 if psi_an else 0)
    cu = A(k0b + k0bp); cl = -A(k0b + k0bp)
    if k0b > 0:
        cu += window_sum(nh, k0b, "b1", "dn") + window_sum(nh, k0b, "a1", "up")
        cl -= window_sum(nh, k0b, "b1", "up") + window_sum(nh, k0b, "a1", "dn")
    if k0bp > 0:
        cu += window_sum(nh, k0bp + 1, "b2", "dn") + window_sum(nh, k0bp + 1, "a2", "up")
        cl -= window_sum(nh, k0bp + 1, "b2", "up") + window_sum(nh, k0bp + 1, "a2", "dn")
    if psi_an:
        cu += Psibar_up_int(4 * nh); cl -= Psibar_dn_int(4 * nh)
    return cu, lin, cl, lin
for i, (nl, nh, Kj, pex, k0b, k0bp, xp, xm) in enumerate(blocks):
    n_lo[i], n_hi[i], Kw[i] = nl, nh, Kj
    if pex == 1 and k0b == 0 and k0bp == 0:
        A_up[i], A_lo[i] = xp, xm
    else:
        cu, lu, cl, ll = hybrid_parts(nh, k0b, k0bp, pex == 0)
        A_up[i] = up(A(xp) + cu); B_up[i] = up(lu); A_lo[i] = dn(A(xm) + cl); B_lo[i] = dn(ll)
    if i % 1000000 == 0: P(f"#   block {i} (n_lo = {nl}, K = {Kj}, hybrid = {not (pex == 1 and k0b == 0 and k0bp == 0)});  {time.time()-t0:.0f}s")
sK_cache = {}
def s_bounds(K):
    if K not in sK_cache:
        vp = varpi_bounds(K)
        sK_cache[K] = (up(4 - vp), dn(4 - vp))
    return sK_cache[K]
t1 = time.time()
for i, (nl, nh) in enumerate(anodes):
    K = choose_K(nl, nh)
    assert node_ok(nl, K)
    su, sl = s_bounds(K)
    j = NB + i
    n_lo[j], n_hi[j], Kw[j] = nl, nh, K
    B_up[j], B_lo[j] = su, sl
    A_up[j] = up(R_up(nh, K)); A_lo[j] = dn(-R_dn(nh, K))
    if i % 20000 == 0: P(f"#   analytic node {i}: n_lo = {nl}, K = {K}, A_up = {A_up[j]:.6g}, A_lo = {A_lo[j]:.6g}, s_up - s_lo = {su-sl:.3e}   {time.time()-t0:.0f}s")
P(f"# per-node bounds done; {time.time()-t1:.0f}s")
if args.dump_nodes:
    with open(args.dump_nodes, "w") as fd:
        fd.write("# j n_lo n_hi K A_up B_up A_lo B_lo   (L_n <= A_up + B_up n, L_n >= A_lo + B_lo n for n in [n_lo, n_hi]; blocks only)\n")
        for j in range(NB): fd.write(f"{j} {n_lo[j]} {n_hi[j]} {Kw[j]} {A_up[j]!r} {B_up[j]!r} {A_lo[j]!r} {B_lo[j]!r}\n")
    P(f"# dumped {NB} block bounds to {args.dump_nodes}")

# tail node [N_A + 1, oo): uniform affine bounds with K_T = K of the last node
K_T = int(Kw[NN - 1])
s_plusT, s_minusT, vpT, rdT, ruT = uniform_rates(NA + 1, K_T)
P(f"# tail n > N_A: K_T = {K_T}, s_plus - (4 - varpi_K) = {show(s_plusT - (4 - vpT), 4)}, s_minus - (4 - varpi_K) = {show(s_minusT - (4 - vpT), 4)}")

# ------------------------------------------------------------------ the affine sequences per node (balls from the stored doubles)
# e_j(n) = log 4 + A_up + (log rho + B_up) n ;  l_j(n) = A_up + B_up n + gamma^+_j(n) - log 2 ;  lm_j(n) = A_lo + B_lo n + gamma^-_j(n) - log 2
# gamma^+_j(n) = n log Lam_hi [- log(n_lo)/2 - K_HI in laneB mode] ;  gamma^-_j(n) = n log Lam_lo - log(n_hi)/2 - C_lo
HL_LO = {}; HL_HI = {}
def half_log(n):
    return A(n).log() / 2
def e_coef(j):      # (a, b): e_j(n) = a + b n
    return LOG4 + A(float(A_up[j])), LOGRHO + A(float(B_up[j]))
def l_coef(j):
    a = A(float(A_up[j])) - LOG2
    if GAM_HI_HALFLOG: a = a - half_log(n_lo[j]) - GAM_HI_C
    return a, A(float(B_up[j])) + R_HI
def lm_coef(j):
    return A(float(A_lo[j])) - LOG2 - half_log(n_hi[j]) - GAM_LO_C, A(float(B_lo[j])) + R_LO
def tail_coefs():
    """affine bounds for n >= N_A + 1: e <= eA + eB n, l^+ <= lA + lB n, l^- >= mA + mB n (log n <= log N + (n - N)/N)."""
    N = NA + 1; Na = A(N)
    eA, eB = LOG4, LOGRHO + s_plusT
    lA, lB = -LOG2, s_plusT + R_HI
    if GAM_HI_HALFLOG: lA = lA - half_log(N) - GAM_HI_C          # -log(n)/2 <= -log(N)/2 for n >= N
    mA = -LOG2 - GAM_LO_C - (half_log(N) - A(fmpq(1, 2)))         # -log(n)/2 >= -(log N - 1 + n/N)/2
    mB = s_minusT + R_LO - A(fmpq(1, 2)) / Na
    return eA, eB, lA, lB, mA, mB
eA_T, eB_T, lA_T, lB_T, mA_T, mB_T = tail_coefs()
assert certified_le(eB_T - mB_T, A(-1)), "E_n/Q^-_n -> 0 (decay) fails?"
assert certified_le(eB_T, A(-1)) and certified_le(A(0), lB_T)

# ------------------------------------------------------------------ pass 1 (backward): C_j = sup over all later n of e_n (nonincreasing envelope)
# ehat_j(n) = max(e_j(n), C_j) for n in node j, C_j = max(e_{j+1}(n_lo(j+1)), C_{j+1}); C_last = e_T(N_A + 1) (tail decreasing).
# ehat is nonincreasing (affine-decreasing piece, then constant), >= e, and ehat_j(n_hi) >= C_j = ehat_{j+1}(n_lo(j+1)).
Cenv = np.zeros(NN)
c = eA_T + eB_T * A(NA + 1)
for j in range(NN - 1, -1, -1):
    Cenv[j] = up(c)
    a, b = e_coef(j)
    c = amax(a + b * A(n_lo[j]), A(float(Cenv[j])))
P(f"# pass 1 (ehat envelope) done;  {time.time()-t0:.0f}s")
def ehat(j, n):
    a, b = e_coef(j); return amax(a + b * A(n), A(float(Cenv[j])))
def ehat_T(n): return eA_T + eB_T * A(n)

# ------------------------------------------------------------------ pass 2a (forward): D_j = sup over all earlier n of l_n (nondecreasing envelope)
# lhat_j(n) = max(l_j(n), D_j), D_j = max(l_{j-1}(n_hi(j-1)), D_{j-1}); node 0: lhat = l (sequences start at n = 10^7).
Denv = np.full(NN, -np.inf)
d = None
for j in range(NN):
    if d is not None: Denv[j] = up(d)
    a, b = l_coef(j)
    lend = a + b * A(n_hi[j])
    d = lend if d is None else amax(lend, d)
D_T = up(d)
P(f"# pass 2a (lhat envelope) done; nodes where the earlier maximum exceeds l(n_lo): {int(sum(1 for j in range(NN) if Denv[j] > -np.inf and Denv[j] > A_up[j] + B_up[j]*float(n_lo[j]) + float(R_HI)*float(n_lo[j]) - 0.7))};  {time.time()-t0:.0f}s")
def lhat(j, n):
    a, b = l_coef(j); v = a + b * A(n)
    return v if Denv[j] == -np.inf else amax(v, A(float(Denv[j])))
def lhat_T(n): return amax(lA_T + lB_T * A(n), A(float(D_T)))
def lm(j, n):
    a, b = lm_coef(j); return a + b * A(n)
def lm_T(n): return mA_T + mB_T * A(n)

MU1 = A(args.mu1)
Mnode_up = np.full(NN, -1.0)       # upper bound of max_{n in node} M_n; in the nodes that reach n* the maximum is over n >= n* only
gmin_dn = np.zeros(NN)             # lower bound of min_{n in node} g_n
gmin_up = np.zeros(NN)             # upper bound of the minimum of g over the evaluated n of the node (hence of the infimum over the node)
lhat_hi_up = np.zeros(NN)          # upper bound of lhat at n_hi
mehat_hi_dn = np.zeros(NN)         # lower bound of -ehat at n_hi
mehat_hi_up = np.zeros(NN)         # upper bound of -ehat at n_hi
def ratio_M(num, den):   # 1 + num/den with certified den > 0
    assert certified_le(A(1), den), "denominator not certified positive"
    return 1 + num / den
def kink_points(j):
    """integers near the kinks of ehat_{n-1} (as values of n) and of lhat_n inside node j."""
    pts = set()
    a, b = e_coef(j)
    if certified_le(A(float(Cenv[j])), a + b * A(n_lo[j])):      # e_j(n_lo) >= C_j: a kink m_k with e_j(m) >= C_j iff m <= m_k
        mk = (A(float(Cenv[j])) - a) / b
        for m in range(floor_dn(mk) - 1, ceil_up(mk) + 2): pts.add(m + 1)
    if Denv[j] > -np.inf:
        a, b = l_coef(j)
        if certified_le(a + b * A(n_lo[j]), A(float(Denv[j]))):  # l_j(n_lo) <= D_j: kink n_l with l_j(n) >= D_j iff n >= n_l
            nl_ = (A(float(Denv[j])) - a) / b
            for m in range(floor_dn(nl_) - 1, ceil_up(nl_) + 2): pts.add(m)
    return pts
def node_quantities(j, n_start=None):
    """(M, gmin) for node j, M = max over n in node (n >= n_start) of max(M^A_n, M^G_n), gmin = min over the node of g_n.
    Every function involved is piecewise affine in n with kinks only at the points of kink_points(j), so the extrema over a
    piece are at its ends; all ends are evaluated."""
    nl, nh = n_lo[j], n_hi[j]
    n0 = nl if n_start is None else max(nl, n_start)
    S = {n0, nh}
    if n0 + 1 <= nh: S.add(n0 + 1)
    for p in kink_points(j):
        for q in (p - 1, p, p + 1):
            if n0 <= q <= nh: S.add(q)
    vals = []; gm = None; tm = None
    for n in sorted(S):
        if n == nl:
            if j == 0:                   # first n of the sequences: no predecessor; if nhat(b) = first_n then only b >= q_K is known
                ln = lhat(j, nl); vals.append(ratio_M(LOG2 + ln, LOGQK)); continue
            em1 = ehat(j - 1, nl - 1); lmm1 = lm(j - 1, nl - 1)
        else:
            em1 = ehat(j, n - 1); lmm1 = lm(j, n - 1)
        ln = lhat(j, n)
        g = lmm1 - ln - em1
        vals.append(ratio_M(LOG2 + ln, -em1 - LOG2)); vals.append(ratio_M(LOG2 + ln, g - LOG2))
        gm = g if gm is None else amin(gm, g)
        tn = amin(-em1, g); tm = tn if tm is None else amin(tm, tn)      # T_n = min(-ehat_{n-1}, g_n)
    M = vals[0]
    for v in vals[1:]: M = amax(M, v)
    return M, gm, tm

# ------------------------------------------------------------------ the first index n* for b >= B (continued-fraction bound)
LOGQK = A(args.logqk)               # lower bound of log q_K (lane C: 30498472.898 for P = 8.8e7 bits; phase 4: the extended run)
thr = -(LOG2 + LOGQK)               # N_1(b) >= n* := min{n : ehat_n <= thr} for every b >= q_K
nstar = None
for j in range(NN):
    if certified_le(ehat(j, n_hi[j]), thr):
        a, b = e_coef(j); x = (thr - a) / b          # e_j(n) <= thr  <=>  n >= x  (b < 0); C_j <= thr holds since ehat(n_hi) <= thr
        nstar = max(n_lo[j], floor_dn(x))            # lower bound of the true n* (conservative: more n to check)
        jstar = j
        break
assert nstar is not None
if nstar == args.first_n: P("# NOTE: n* = first n of the sequences: the step n = first_n is bounded with log b >= log q_K only")
chk = ehat(jstar, nstar - 1) if nstar - 1 >= n_lo[jstar] else ehat(jstar - 1, nstar - 1)
P(f"# n* = {nstar} (node {jstar}, n_lo = {n_lo[jstar]}): N_1(b) >= n* for every b >= q_K = e^{{{float(LOGQK):.6e}}};  ehat(n*-1) > -log(2 q_K): {bool(chk > thr)}")

# ------------------------------------------------------------------ pass 2b: node maxima and g-minima
t2 = time.time()
_fl = Fraction(args.lean_log10); LOG_BL = A(fmpq(_fl.numerator, _fl.denominator)) * LOG10   # B_L = 10^(lean_log10): a Lean theorem certifies mu1 for b >= B_L
Tmin_dn = np.zeros(NN)
E1max = None; E1arg = None; E1last = None
for j in range(NN):
    if n_hi[j] < nstar:
        M, gm, tm = node_quantities(j)
    else:
        M, gm, tm = node_quantities(j, nstar)
        # the node can host nhat(b) for some b < B_L only if T_n < log 2B_L for some n in it
        if not certified_le(LOG2 + LOG_BL, tm):
            E1last = j
            if E1max is None or M.upper() > E1max.upper(): E1max, E1arg = M, j
    Tmin_dn[j] = dn(tm)
    Mnode_up[j] = up(M); gmin_dn[j] = dn(gm); gmin_up[j] = up(gm)
    lhat_hi_up[j] = up(lhat(j, n_hi[j])); mehat_hi_dn[j] = dn(-ehat(j, n_hi[j])); mehat_hi_up[j] = up(-ehat(j, n_hi[j]))
    if j % 200000 == 0: P(f"#   pass 2b node {j} (n_lo = {n_lo[j]}): M = {Mnode_up[j]:.7f};  {time.time()-t0:.0f}s")
# tail node: g at N_A + 1 (previous = last node) and the affine piece beyond (lhat_T may have its own kink: evaluate both forms)
jl = NN - 1
em1 = ehat(jl, NA); lmm1 = lm(jl, NA)
g_T1 = lmm1 - lhat_T(NA + 1) - em1
g_T2 = lm_T(NA + 1) - lhat_T(NA + 2) - ehat_T(NA + 1)      # from here on: g_T(n) = lm_T(n-1) - lhat_T(n) - e_T(n-1)
# on the tail, lhat_T = max(affine increasing, D_T): g_T is affine with slope mB_T - lB_T - eB_T where lhat_T is affine, and
# with slope mB_T - eB_T where lhat_T = D_T; both slopes are certified >= 0, so the minimum over n >= N_A + 2 is at N_A + 2.
# (The second assertion was added on 2026-11-27; before, the first slope was stated in this comment without a check.)
assert certified_le(A(0), mB_T - eB_T)
assert certified_le(A(0), mB_T - lB_T - eB_T)
gmin_T = amin(g_T1, g_T2)
P(f"# pass 2b done; {time.time()-t2:.0f}s")

# ------------------------------------------------------------------ pass 3 (backward): Gsuf_j = inf_{m in nodes >= j} g_m, Tsuf at node ends
# Two enclosures: Gsuf_dn[j] <= inf_{m in nodes >= j} g_m <= Gsuf_up[j].  Lower: the per-node minima are minima over all n
# of the node (g is monotone between the evaluated points).  Upper: the infimum is at most the value at any evaluated n; on the
# tail it is at most min(g(N_A + 1), g(N_A + 2)).
Gsuf_dn = np.zeros(NN + 1); Gsuf_up = np.zeros(NN + 1)
Gsuf_dn[NN] = dn(gmin_T); Gsuf_up[NN] = up(gmin_T)
for j in range(NN - 1, -1, -1):
    Gsuf_dn[j] = min(gmin_dn[j], Gsuf_dn[j + 1])
    Gsuf_up[j] = min(gmin_up[j], Gsuf_up[j + 1])
# Tsuf_{n_hi(j)+1} = min(-ehat_j(n_hi), Gsuf_{j+1}): the UPPER bound is the cap of log 2b in the table of b0 below
# (correction of 2026-11-27: the cap used Tsuf_next_dn); the lower bound is kept for the comparison printed here.
Tsuf_next_dn = np.minimum(mehat_hi_dn, Gsuf_dn[1:])
Tsuf_next_up = np.minimum(mehat_hi_up, Gsuf_up[1:])
assert np.all(Tsuf_next_dn <= Tsuf_next_up)
P(f"# Tsuf at the node ends: upper and lower bound differ by at most {np.max((Tsuf_next_up - Tsuf_next_dn) / np.abs(Tsuf_next_dn)):.3e} (relative)")
Tsuf_tail = amin(-ehat(jl, NA), A(float(Gsuf_dn[NN])))     # Tsuf_{N_A+1}


# ------------------------------------------------------------------ results: Theorem E1
P("")
P("=== Theorem E1: sup over q_K <= b < B_L of mu_eff(b) ===")
P(f"nodes that can host nhat(b) for some b < B_L: up to node {E1last} (n_hi = {n_hi[E1last]}); beyond it T_n >= log 2B_L for every n")
P(f"max over n >= n* in these nodes of M_n  <=  {show(E1max, 10)}   (upper end {up(E1max):.9f}; attained at node {E1arg}, n_lo = {n_lo[E1arg]}, n_hi = {n_hi[E1arg]}, K = {Kw[E1arg]})")
P(f"certified  max M_n <= {args.mu1}:  {certified_le(E1max, MU1)}")
jb = int(np.argmax(np.where(np.arange(NN) < NB, Mnode_up, -1.0)))
# Label corrected on 2026-11-20 (numbers unchanged). The recorded logs verify/verify4_*.log print the earlier label
# "block region: max M_node (n >= n*)", which was wrong: this maximum runs over ALL blocks, and for a block that lies
# wholly below n* the node bound is not restricted to n >= n*. Such blocks are not used for Theorem E1 (b < q_K is covered
# by the continued fraction); the certified maximum over n >= n* is the line "max over n >= n* ..." above.
P(f"block region, all blocks (blocks wholly below n* included, not restricted to n >= n*): max M_node = {Mnode_up[jb]:.7f} at node {jb} [{n_lo[jb]}, {n_hi[jb]}], K = {Kw[jb]}")
for j in (NB - 1, NB, NB + 1, NB + 2, E1arg):
    P(f"  node {j} [{n_lo[j]}, {n_hi[j]}], K = {Kw[j]}: M_node <= {Mnode_up[j]:.7f}, T_min >= {Tmin_dn[j]:.6e}")
P(f"tail: every b with nhat(b) > N_A has log 2b >= Tsuf_(N_A+1) >= {show(Tsuf_tail, 6)};  log(2 B_L) = {show(LOG2 + LOG_BL, 6)};  certified Tsuf >= log 2B_L: {certified_le(LOG2 + LOG_BL, Tsuf_tail)}")
# per-decade diagnostics (node containing n = 10^k)
P("per-decade node bounds (node containing n = 10^k; M restricted to n >= n* in the nodes that reach n*, unrestricted in the nodes wholly below n*):")
for k in range(7, 38):
    x = 10**k
    if x < n_lo[0] or x > n_hi[NN - 1]: continue
    # find node (binary search on n_lo)
    lo, hi = 0, NN - 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if n_lo[mid] <= x: lo = mid
        else: hi = mid - 1
    j = lo
    P(f"  n = 10^{k}: node {j} [{n_lo[j]}, {n_hi[j]}], K = {Kw[j]}, M_node <= {Mnode_up[j]:.7f}, (A_up/n + B_up) - (4 - varpi) = {(A_up[j]/float(n_lo[j]) + B_up[j]) - (4 - 0.2939598992160392):+.3e}, C - e(n_hi) = {Cenv[j] - (float(LOG4) + A_up[j] + (float(LOGRHO) + B_up[j]) * float(n_hi[j])):.4g}")

# ------------------------------------------------------------------ results: Table (b0 of mu) and the tail constants
P("")
P("=== Tail for the exponent form (n >= N_T = 10^30, K_T = 10^7): kappa_T, Lambda_T ===")
N_T, K_T2 = 10**30, 10**7
if KMAX - 2 >= K_T2:
    sp, sm, vp, rd, ru = uniform_rates(N_T, K_T2)
    tau = -LOGRHO - sp; sig_p = sp + R_HI
    sig_m = sm + R_LO - (half_log(N_T) + GAM_LO_C + LOG2) / A(N_T)
    assert certified_le(sig_m, sig_p) and certified_le(sig_p, sig_m + tau) and certified_le(A(0), sig_p)
    kappa_T = 1 + sig_p / (tau - (sig_p - sig_m))
    Lambda_T = kappa_T * LOG2 + sig_p * (A(N_T) + 2 + (LOG4 + sig_p) / (tau - (sig_p - sig_m)))
    # Label corrected on 2026-11-20 (numbers unchanged): both rates are printed relative to 4 - varpi_K with K = K_T,
    # not relative to 4 - varpi as the recorded log verify/verify4_table.log says (varpi - varpi_K = 1.33e-8 for K = 10^7).
    P(f"s_plus - (4 - varpi_K) = {show(sp - (4 - vp), 4)}, s_minus - (4 - varpi_K) = {show(sm - (4 - vp), 4)}, rel_dn = {show(rd, 5)}, rel_up = {show(ru, 5)}")
    P(f"kappa_T = {show(kappa_T, 12)}   Lambda_T = {show(Lambda_T, 8)}")
    P(f"certified kappa_T <= 6.0445887: {certified_le(kappa_T, A('6.0445887'))};  Lambda_T <= 1.4247e31: {certified_le(Lambda_T, A('1.4247e31'))}")
else:
    kappa_T = Lambda_T = None
    P("(skipped: KMAX too small in this mode)")

P("")
P("=== Table: upper bounds for log10 b0(mu) = log10(1 + max{b : mu_eff(b) >= mu}) ===")
P("(nodes with M_node >= mu contribute min(cap, Tsuf_next - log 2); cap = (log 2 + lhat(n_hi))/(mu - 1); tail coverage checked)")
rows = ["6.3", "6.2", "6.1", "6.08", "6.06", "6.05", "6.0482", "6.048", "6.047", "6.046", "6.0455", "6.045", "6.0448", "6.0447", "6.04465", "6.04462", "6.0446", "6.044595", "6.04459"]
for mus in rows:
    mu = A(mus)
    sel = Mnode_up >= float(mus) - 1e-12      # nodes NOT certified below mu (Mnode_up is an upper bound; conservative)
    best = None; bestj = None
    for j in np.nonzero(sel)[0]:
        cap = (LOG2 + A(float(lhat_hi_up[j]))) / (mu - 1)
        val = amin(cap, A(float(Tsuf_next_up[j])) - LOG2)
        if best is None or val.upper() > best.upper(): best, bestj = val, int(j)
    if best is None:
        P(f"  mu = {mus}: no node with M_node >= mu")
        continue
    log10b0 = (best.exp() + 1).log() / LOG10 if best < A(700) else (best + A(1e-300)) / LOG10   # log10(e^X + 1) <= X/log 10 + e^-X
    # tail coverage: Lean chain / exponent form threshold must be <= Tsuf_(N_A+1) - log 2
    cov = ""
    if kappa_T is not None and certified_le(kappa_T, mu):
        thrT = Lambda_T / (mu - kappa_T)
        cov = f"tail: log b_T = {show(thrT, 4)} <= Tsuf - log2: {certified_le(thrT, Tsuf_tail - LOG2)}"
    elif args.mode == "e1":
        cov = "(tail beyond N_A not evaluated in e1 mode)"
    P(f"  mu = {mus}: log10 b0 <= {up(log10b0 + A(1e-12) * log10b0):.6g}   (node {bestj}, n_lo = {n_lo[bestj]}, K = {Kw[bestj]}, M_node <= {Mnode_up[bestj]:.7f});  {cov}")
P(f"\ndone {time.time()-t0:.0f}s")
if LOG: LOG.close()
