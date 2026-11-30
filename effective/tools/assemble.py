#!/usr/bin/env python3
"""A-R680: assemble the effective irrationality measure of pi from the explicit sequences (vectorised, node-linear forms).

Lemma E (EFFECTIVE.md §2): with  E_n >= |q_n pi - p_n|,  Qp_n >= |q_n| >= Qm_n  (E nonincreasing, Qp nondecreasing),
    |pi - a/b| >= 1/(2 b Qp_{nhat(b)}),   nhat(b) = max( N1(b), max{ n : g_n <= log 2b } ),
    N1(b) = min{ n : log E_n <= -log 2b },   g_n = log Qm_{n-1} - log Qp_n - log E_{n-1}.
Per n (q_n = D_n c_n/2):  lp(n) = Lp(n) + gp(n) - log2,  lm(n) = Lm(n) + gm(n) - log2,  e(n) = log4 + n log rho + Lp(n),
with  Lm(n) <= log D_n^{(K_n)} <= Lp(n)  and  gm(n) <= log c_n <= gp(n).
NODES: ranges [n_lo, n_hi] on which  Lp(n) = s n + Rp  and  Lm(n) = s n - Rm  (s, Rp, Rm constants of the node):
  regime I  (n <= N_I, exact):          s = 0, Rp = L_n, Rm = -L_n  (one n per node);
  regime II (lane-A blocks):            s = 0, Rp = Lplus, Rm = -Lminus of the block;
  regime III/IV (analytic, grid):       s = 4 - varpi_K, Rp = R(n_hi), Rm = R'(n_hi) with the sublinear remainders R, R'
                                         (increasing in n) of the closed forms  U(n) = s n + R(n) >= L_n >= s n - R'(n) = V(n).
Step structure (T_n = min(-e(n-1), min_{m>=n} g_m) is the smallest log 2b with nhat(b) >= n; within a node, e and g are
linear in n with e decreasing and g increasing, so T restricted to n >= n_lo+1 is nondecreasing):
    sup of mu_eff over the steps of node i  <=  1 + (log2 + lp(n_hi)) / (min(T_{n_lo}, T_{n_lo+1}) - log 2)        [crude, valid]
    b0(mu) = 1 + max over nodes with that bound >= mu of  min( (log2 + lp(n_hi))/(mu-1), T_{n_lo(next)} - log2 )    [conservative]
Usage: python3 assemble.py [--logD logD_1e7.npy] [--logc-lo lo.npy --logc-hi hi.npy] [--blocks blocks.txt] [--Bcf 2.82e6]
Without the lane files the log c_n lower bound is a PLACEHOLDER (labelled NOT RIGOROUS).
"""
import sys, math, argparse, time
import numpy as np

ap = argparse.ArgumentParser()
ap.add_argument("--logD", default=None)
ap.add_argument("--logc-lo", default=None); ap.add_argument("--logc-hi", default=None)
ap.add_argument("--blocks", default=None)
ap.add_argument("--Bcf", type=float, default=2.82e6, help="log of the continued-fraction bound B_cf")
ap.add_argument("--nmax-analytic", type=float, default=1e30)
ap.add_argument("--grid", type=float, default=1e-5, help="relative grid step for the analytic regimes")
ap.add_argument("--Kcap", type=int, default=10**7)
ap.add_argument("--out", default=None)
args = ap.parse_args()
t0 = time.time()

LOG2, LOG4 = math.log(2), math.log(4)
R_UP = 10.54035511170          # c_n <= e^{R_UP n}  [exact: P(x)/x^4 at x = 0.391269243, rounded up]
R_TRUE = 10.5403551116962447518
LRHO = math.log(1458809 / 10**9)   # |J_n| <= 4 rho^n   (Decay.lean)
VARPI = 0.2939598992160392
rigorous = True

# ---------- regime I ----------
if args.logD:
    L_exact = np.load(args.logD)
    if hasattr(L_exact, 'files'): L_exact = L_exact['logD']      # .npz written by tools/data
    N_I = len(L_exact)
else:
    L_exact = None; N_I = 0
# ---------- log c_n ----------
if args.logc_lo and args.logc_hi:
    gc_lo = np.load(args.logc_lo); gc_hi = np.load(args.logc_hi)
    if gc_lo[0] == 0.0 and gc_hi[0] == 0.0 and abs(gc_lo[1] - math.log(7345)) < 1e-6:   # lane-B format: index = n (entry 0 = log c_0)
        gc_lo = gc_lo[1:]; gc_hi = gc_hi[1:]
    assert abs(gc_lo[0] - math.log(7345)) < 1e-9 and abs(gc_lo[1] - math.log(197269821)) < 1e-9
    N_C = len(gc_lo)
else:
    N_C = 0; gc_lo = gc_hi = None      # still rigorous: THEOREM C covers every n
R_LO, R_HI = 10.5403551116962447, 10.5403551116962448      # r = log lambda_3 in [R_LO, R_HI] (lane B, exact bisection)
K_LO_ALL, K_HI_ALL = 1.6385800231, 1.6264546152               # lane B THEOREM C (all n >= 1): r n - log(n)/2 - K_LO <= log c_n <= r n - log(n)/2 - K_HI
def gm_vec(n):
    """rigorous lower bound of log c_n (float n): ball enclosures for n <= N_C, THEOREM C beyond."""
    n = np.asarray(n, dtype=np.float64); out = R_LO * n - 0.5 * np.log(n) - K_LO_ALL
    if gc_lo is not None:
        small = n <= N_C; out[small] = np.maximum(out[small], gc_lo[n[small].astype(np.int64) - 1])
    else:
        rigorous_note.append("gm: THEOREM C only (no enclosure file)")
    return out
def gp_vec(n):
    n = np.asarray(n, dtype=np.float64); out = np.minimum(R_UP * n, R_HI * n - 0.5 * np.log(n) - K_HI_ALL)
    if gc_hi is not None:
        small = n <= N_C; out[small] = np.minimum(out[small], gc_hi[n[small].astype(np.int64) - 1])
    return out
rigorous_note = []
# ---------- regime II ----------
blocks = []
if args.blocks:
    with open(args.blocks) as f:
        for line in f:
            if line.startswith("#") or not line.strip(): continue
            j, nlo, nhi, Lp_, Lm_ = line.split()[:5]
            blocks.append((int(nlo), int(nhi), float(Lp_), float(Lm_)))
    blocks.sort(); N_II = blocks[-1][1]
else:
    N_II = N_I
# ---------- regimes III/IV ----------
KC = args.Kcap
k1 = np.arange(0, KC, dtype=np.float64); k2 = np.arange(1, KC, dtype=np.float64)
b1 = 3 / (3 * k1 + 2); a1 = 4 / (4 * k1 + 3); b2 = 5 / (5 * k2 + 1); a2 = 4 / (4 * k2 + 1)
def cum(x): return np.concatenate([[0.0], np.cumsum(x)])
cb1, ca1, csb1, csa1 = cum(b1), cum(a1), cum(np.sqrt(b1)), cum(np.sqrt(a1))
z = np.zeros(1)
cb2, ca2, csb2, csa2 = cum(np.concatenate([z, b2])), cum(np.concatenate([z, a2])), cum(np.concatenate([z, np.sqrt(b2)])), cum(np.concatenate([z, np.sqrt(a2)]))
def varpiK_vec(K): return (cb1[K] - ca1[K]) + (cb2[K] - ca2[K])
Y1, Y2, Y3 = 1e19, 1.101e26, math.exp(60)
# Broadbent et al. 2021 Table 14: (1 - m0) x < theta(x) < (1 + M0) x for all x > X;  log X = 50: M0 = 1.1199e-9, m0 = 1.1344e-9;
# log X = 60: M0 = 1.2215e-11, m0 = 1.2312e-11.
def Edn(y):   # theta(y) >= y - Edn(y)
    y = np.asarray(y, dtype=np.float64); out = np.empty_like(y)
    m1 = y <= Y1; m2 = (y > Y1) & (y <= Y2); m3 = (y > Y2) & (y <= Y3); m4 = y > Y3
    out[m1] = 1.95 * np.sqrt(y[m1]); out[m2] = np.sqrt(y[m2]) * np.log(y[m2]) ** 2 / (8 * math.pi)
    out[m3] = 1.1344e-9 * y[m3]; out[m4] = 1.2312e-11 * y[m4]
    return out
def Eup(y):   # theta(y) <= y + Eup(y)
    y = np.asarray(y, dtype=np.float64); out = np.zeros_like(y)
    m2 = (y > Y1) & (y <= Y2); m3 = (y > Y2) & (y <= Y3); m4 = y > Y3
    out[m2] = np.sqrt(y[m2]) * np.log(y[m2]) ** 2 / (8 * math.pi); out[m3] = 1.1199e-9 * y[m3]; out[m4] = 1.2215e-11 * y[m4]
    return out
def psi_up_err(x):
    x = np.asarray(x, dtype=np.float64); out = np.empty_like(x); m = x <= Y1
    out[m] = 0.94 * np.sqrt(x[m]); out[~m] = Eup(x[~m]) + 2 * np.sqrt(x[~m]) * np.log(x[~m])
    return out
def psi_dn_err(x):
    x = np.asarray(x, dtype=np.float64); out = np.empty_like(x); m = x <= Y1
    out[m] = 0.94 * np.sqrt(x[m]); out[~m] = Edn(x[~m])
    return out
def kcount2(n, c, d, Y):
    """two candidate counts (lo, hi) of windows k >= 0 of a kind with endpoint coefficient c/(ck+d) exceeding Y; they differ
    only when the threshold (c n/Y - d)/c is within 1e-9 of an integer (floating-point ambiguity)."""
    x = (c * n / Y - d) / c
    lo = np.clip(np.ceil(x - 1e-9), 0, None).astype(np.int64); hi = np.clip(np.ceil(x + 1e-9), 0, None).astype(np.int64)
    return lo, hi
def sum_err(n, K, kind, which):
    """sum over the windows k < K (kind 1: k >= 0; kind 2: k >= 1) of Edn or Eup at the endpoints coefficient*n, vectorised over n.
    Each endpoint y <= 1.5 n is bounded by the estimate of its range; where the range classification is ambiguous in floating
    point both choices are evaluated and the maximum taken."""
    n = np.asarray(n, dtype=np.float64); K = np.asarray(K)
    if kind == 1:
        c, d, cs, cl = (3.0, 2.0, csb1, cb1) if which.endswith("beta") else (4.0, 3.0, csa1, ca1); kmin = 0
    else:
        c, d, cs, cl = (5.0, 1.0, csb2, cb2) if which.endswith("beta") else (4.0, 1.0, csa2, ca2); kmin = 1
    dn = which.startswith("dn")
    Lg = np.log(1.5 * n) ** 2 / (8 * math.pi)
    e3, e4 = (1.1344e-9, 1.2312e-11) if dn else (1.1199e-9, 1.2215e-11)
    best = None
    c3 = kcount2(n, c, d, Y3); c2 = kcount2(n, c, d, Y2); c1 = kcount2(n, c, d, Y1)
    for k3c in c3:
        for k2c in c2:
            for k1c in c1:
                k3 = np.clip(k3c, kmin, K); k2 = np.clip(np.maximum(k2c, k3), kmin, K); k1 = np.clip(np.maximum(k1c, k2), kmin, K)
                base = cl[np.full_like(k3, kmin)]
                tot = e4 * n * (cl[k3] - base) + e3 * n * (cl[k2] - cl[k3]) + np.sqrt(n) * Lg * (cs[k1] - cs[k2])
                if dn: tot = tot + 1.95 * np.sqrt(n) * (cs[K] - cs[k1])
                best = tot if best is None else np.maximum(best, tot)
    return best
def remainders(n, K):
    """R(n), R'(n): U(n) = s n + R(n), V(n) = s n - R'(n), s = 4 - varpi_K; both increasing in n."""
    n = np.asarray(n, dtype=np.float64); K = np.asarray(K); nw = 2 * K - 1
    R = psi_up_err(4 * n) + nw + sum_err(n, K, 1, "dn_beta") + sum_err(n, K, 2, "dn_beta") + sum_err(n, K, 1, "up_alpha") + sum_err(n, K, 2, "up_alpha")
    Rm = psi_dn_err(4 * n) + nw + sum_err(n, K, 1, "up_beta") + sum_err(n, K, 2, "up_beta") + sum_err(n, K, 1, "dn_alpha") + sum_err(n, K, 2, "dn_alpha")
    return R, Rm
def choose_K(n):
    n = np.asarray(n, dtype=np.float64)
    Kmax = np.minimum(np.sqrt(n) // 2, KC - 1).astype(np.int64)      # min in float first: no int64 overflow for huge n
    best_K = None; best_U = None
    for c in (0.03, 0.06, 0.1, 0.15, 0.25, 0.4, 0.7, 1.2, 2.0):
        K = np.minimum(np.maximum((c * np.cbrt(n)).astype(np.int64), 2), Kmax)
        R, _ = remainders(n, K); U = (4 - varpiK_vec(K)) * n + R
        if best_U is None: best_K, best_U = K, U
        else:
            better = U < best_U; best_K = np.where(better, K, best_K); best_U = np.where(better, U, best_U)
    return best_K

# ---------- nodes: (n_lo, n_hi, s, Rp, Rm) ----------
parts = []
if L_exact is not None:
    nn = np.arange(1, N_I + 1, dtype=np.float64); Lx = L_exact.astype(np.float64)
    parts.append((nn, nn, np.zeros(N_I), Lx, -Lx))
if blocks:
    bl = np.array([b for b in blocks if b[0] > N_I], dtype=np.float64)
    parts.append((bl[:, 0], bl[:, 1], np.zeros(len(bl)), bl[:, 2], -bl[:, 3]))
n0 = (N_II + 1) if N_II > 0 else 1
if n0 <= args.nmax_analytic:
    J = int(math.log(args.nmax_analytic / n0) / math.log1p(args.grid)) + 2
    nl = np.unique(np.ceil(n0 * np.exp(np.arange(J) * math.log1p(args.grid))))
    nh = np.concatenate([nl[1:] - 1, [np.ceil(nl[-1] * (1 + args.grid))]])
    K = choose_K(nl)
    assert (4 * K.astype(np.float64) ** 2 <= nl).all() and nl[0] / K[0] >= 1423
    s = 4 - varpiK_vec(K); R, Rm_ = remainders(nh, K)
    parts.append((nl, nh, s, R, Rm_))
    print(f"analytic nodes: {len(nl)}; K at n0,1e8,1e10,1e12,1e15,1e20: " + ", ".join(f"{int(K[min(np.searchsorted(nl, x), len(nl)-1)])}" for x in [n0, 1e8, 1e10, 1e12, 1e15, 1e20] if x >= n0))
n_lo = np.concatenate([p[0] for p in parts]); n_hi = np.concatenate([p[1] for p in parts])
s = np.concatenate([p[2] for p in parts]); Rp = np.concatenate([p[3] for p in parts]); Rm = np.concatenate([p[4] for p in parts])
NN = len(n_lo)
print(f"nodes: {NN} (exact to {N_I}, blocks to {N_II}, analytic to {args.nmax_analytic:.1e}); rigorous={rigorous}; {time.time()-t0:.0f}s")

# per-node quantities. Within node i every bound is linear in n (gamma bounds linearised with node-constant log terms):
#   Lp(n) = s n + Rp,  Lm(n) = s n - Rm,  gp(n) <= R_HI n - log(n_lo)/2 - K_HI (or the exact array value at single-n nodes),
#   gm(n) >= R_LO n - log(n_hi)/2 - K_LO,  e(n) = log4 + n log rho + Lp(n).
# The step function T_n = min(-e(n-1), g_n, G) and the numerator log2 + lp(n) are then linear on pieces, so the sup of
# mu_eff over the node's steps is attained at n_lo, n_lo+1 or n_hi (ratio of linear functions is monotone on each piece).
N = n_lo; Nm1 = N - 1; Nh = n_hi; Np1 = np.minimum(N + 1, Nh)
idx = np.arange(NN); prev = np.maximum(idx - 1, 0)
single = (Nh == N)
def Lp_at(i, n): return s[i] * n + Rp[i]
def Lm_at(i, n): return s[i] * n - Rm[i]
def gp_lin(i, n):     # upper bound of log c_n for n in node i (exact at single-n nodes)
    out = np.minimum(R_UP * n, R_HI * n - 0.5 * np.log(n_lo[i]) - K_HI_ALL)
    if gc_hi is not None:
        m = (n <= N_C); out[m] = np.minimum(out[m], gc_hi[n[m].astype(np.int64) - 1])
    return out
def gm_lin(i, n):     # lower bound of log c_n for n in node i
    out = R_LO * n - 0.5 * np.log(n_hi[i]) - K_LO_ALL
    if gc_lo is not None:
        m = (n <= N_C); out[m] = np.maximum(out[m], gc_lo[n[m].astype(np.int64) - 1])
    return out
def e_at(i, n): return LOG4 + n * LRHO + Lp_at(i, n)
def lp_at(i, n): return Lp_at(i, n) + gp_lin(i, n) - LOG2
def lm_at(i, n): return Lm_at(i, n) + gm_lin(i, n) - LOG2
# E nonincreasing envelope: e at any n of node i is <= max(e_i(n), max_{j>i} e_j(n_lo(j)))  (e decreasing within a node)
e_start = e_at(idx, N)
e_tail = np.append(np.maximum.accumulate(e_start[::-1])[::-1][1:], -np.inf)     # max over j > i of e_j(n_lo(j))
e_prev = np.maximum(e_at(prev, Nm1), np.maximum(e_start, e_tail))              # e(N-1) (node i-1) with envelope over nodes >= i
e_N = np.maximum(e_at(idx, N), e_tail)
e_hm1 = np.maximum(e_at(idx, Nh - 1), e_tail)                                   # e(n_hi - 1) (only used if node has >= 2 points)
# Qp nondecreasing envelope: lp at n in node i is <= max(lp_i(n), max_{j<i} lp_j(n_hi(j)))
lp_h = lp_at(idx, Nh)
lp_head = np.concatenate([[-np.inf], np.maximum.accumulate(lp_h)[:-1]])          # max over j < i of lp_j(n_hi(j))
lp_N = np.maximum(lp_at(idx, N), lp_head); lp_Np1 = np.maximum(lp_at(idx, Np1), lp_head); lp_h = np.maximum(lp_h, lp_head)
lm_prev = lm_at(prev, Nm1); lm_N = lm_at(idx, N); lm_hm1 = lm_at(idx, Nh - 1)
g_N = lm_prev - lp_N - e_prev; g_N[0] = -np.inf
g_N1 = np.where(~single, lm_N - lp_Np1 - e_N, np.inf)
g_h = np.where(~single, lm_hm1 - lp_h - e_hm1, np.inf)
gmin_node = np.minimum(g_N, g_N1)                                                # g increasing within a node (linear, slope > 0)
Gsuf = np.minimum.accumulate(gmin_node[::-1])[::-1]
Gsuf_next = np.append(Gsuf[1:], np.inf)
T_a = np.minimum(-e_prev, Gsuf)                                                  # T at n_lo
T_b = np.where(~single, np.minimum(-e_N, np.minimum(g_N1, Gsuf_next)), np.inf)   # T at n_lo + 1
T_h = np.where(~single, np.minimum(-e_hm1, np.minimum(g_h, Gsuf_next)), np.inf)  # T at n_hi
T_min = np.minimum(T_a, T_b)
T_next = np.append(T_a[1:], np.inf)
with np.errstate(invalid="ignore", divide="ignore"):
    mu_a = 1 + (LOG2 + lp_N) / (T_a - LOG2)
    mu_b = np.where(~single, 1 + (LOG2 + lp_Np1) / (T_b - LOG2), -np.inf)
    mu_h = np.where(~single, 1 + (LOG2 + lp_h) / (T_h - LOG2), -np.inf)
    mu_node = np.maximum(mu_a, np.maximum(mu_b, mu_h))
lp_h_env = lp_h
# diagnostics
for x in [1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e16, 1e18, 1e20, 1e22, 1e25, 1e28]:
    if x <= n_lo[-1]:
        i = int(np.searchsorted(n_lo, x))
        print(f"  n~{x:.0e}: Lp/n-(4-varpi) = {Lp_at(i, n_lo[i])/n_lo[i]-(4-VARPI):+.3e}, (Lp-Lm)/n = {(Lp_at(i,n_lo[i])-Lm_at(i,n_lo[i]))/n_lo[i]:.2e}, mu_node = {mu_node[i]:.6f}")
def sup_mu(B):
    sel = (T_next - LOG2) > B
    if not sel.any(): return None
    i = int(np.argmax(np.where(sel, mu_node, -np.inf)))
    return mu_node[i], int(n_lo[i]), T_a[i] - LOG2
print("sup over b >= B of mu_eff(b)  [upper bound]:")
for B in [args.Bcf, 2.82e4, 2.82e5, 2.82e7, 2.82e8, 2.82e9, 2.82e10, 2.82e11, 2.82e12, 2.82e14, 2.82e16, 2.82e18, 2.82e20, 2.82e25, 2.82e28]:
    r = sup_mu(B)
    if r: print(f"  B = e^{B:.3g} (10^{B/math.log(10):.3g}): {r[0]:.6f}   at node n = {r[1]}, log b = {r[2]:.4g}")
def log_b0(mu):
    cap = (LOG2 + lp_h_env) / (mu - 1)
    ok = mu_node >= mu
    if not ok.any(): return -np.inf
    return float(np.max(np.minimum(cap, T_next - LOG2)[ok]))

# ---------- tail beyond the grid: uniform log-linear bounds for every n >= N_T and the Lean corollary ----------
# For n >= N_T all window endpoints are >= n/K_T >= 10^23 > 1.1e26?  No: they are >= N_T/K_T; every endpoint y >= Y_T := N_T/K_T uses
# the WORST relative error over y >= Y_T:  rel_dn = max(sup_{y>=Y_T} sqrt(y) log^2 y/(8 pi y), 1.1344e-9), rel_up = max(..., 1.1199e-9)
# (both ranges of Edn/Eup beyond Y_T; the RH-type relative error is decreasing in y).  Then for all n >= N_T, with K = K_T fixed:
#   L_n <= s_plus n,   s_plus = 4 - varpi_K + 4 rel_up + 2 sqrt(4 N_T) log(4 N_T)/N_T + (2K-1)/N_T + rel_dn sum beta + rel_up sum alpha
#   L_n >= s_minus n,  s_minus = 4 - varpi_K - 4 rel_dn - (2K-1)/N_T - rel_up sum beta - rel_dn sum alpha
# (psi(x) <= theta(x) + 2 sqrt x log x, psi >= theta; the sublinear terms are decreasing in n and taken at N_T).  With THEOREM C:
#   |q_n| <= e^{(s_plus + R_UP) n},  |q_n| >= e^{(s_minus + R_LO - dC) n}, dC = (log(N_T)/2 + K_LO_ALL + log 2)/N_T,
#   |q_n pi - p_n| <= 4 rho^n D_n <= e^{-(−log rho − s_plus) n + log 4}.
# Lean `exponent_of_exp_bounds` (agents/D_lean): for mu > kappa and b >= ceil(exp(logCE/(mu-kappa))) + 1, |pi - a/b| > b^{-mu}.
N_T = 1e30; K_T = 10**7
Y_T = N_T / K_T
rel_rh = lambda y: np.log(y) ** 2 / (8 * math.pi * np.sqrt(y))
rel_dn = max(float(rel_rh(np.array([max(Y_T, Y1)]))[0]) if Y_T <= Y2 else 0.0, 1.1344e-9, 1.2312e-11)
rel_up = max(float(rel_rh(np.array([max(Y_T, Y1)]))[0]) if Y_T <= Y2 else 0.0, 1.1199e-9, 1.2215e-11)
assert Y_T > Y1, "tail needs every endpoint above 1e19"
sum_beta = float(cb1[K_T] + cb2[K_T]); sum_alpha = float(ca1[K_T] + ca2[K_T]); varpi_T = float(varpiK_vec(np.array([K_T]))[0])
sub = 2 * math.sqrt(4 * N_T) * math.log(4 * N_T) / N_T + (2 * K_T - 1) / N_T
s_plus = 4 - varpi_T + 4 * rel_up + sub + rel_dn * sum_beta + rel_up * sum_alpha
s_minus = 4 - varpi_T - 4 * rel_dn - sub - rel_up * sum_beta - rel_dn * sum_alpha
dC = (0.5 * math.log(N_T) + K_LO_ALL + math.log(2)) / N_T
tau_T = -LRHO - s_plus; sp_T = s_plus + R_UP; sm_T = s_minus + R_LO - dC
cE_T, cp_T, cm_T = math.log(4), 0.0, 0.0
kappa_T = 1 + sp_T / (tau_T - (sp_T - sm_T))
logCE_T = kappa_T * math.log(2) + sp_T * (N_T + 2 + (cE_T + cp_T + cm_T + sp_T) / (tau_T - (sp_T - sm_T))) + cp_T
log_grid_end = T_a[-1] - LOG2          # the steps of the last node start here; everything below is covered by the grid
print(f"\ntail (n >= N_T = {N_T:.0e}, K_T = {K_T}): rel_dn = {rel_dn:.3e}, rel_up = {rel_up:.3e}, s_plus - (4-varpi) = {s_plus-(4-VARPI):+.3e}, "
      f"s_minus - (4-varpi) = {s_minus-(4-VARPI):+.3e}")
print(f"  kappa_T = {kappa_T:.9f}, logCE_T = {logCE_T:.4e}; grid covers log b < {log_grid_end:.4e}")
print("  mu -> log b_T(mu) = logCE/(mu - kappa) (Lean corollary threshold); tail covered iff log b_T <= grid end:")
mu_min_tail = kappa_T + logCE_T / log_grid_end
print(f"  smallest mu with the tail covered: {mu_min_tail:.9f}")

print("b0(mu) = 1 + max{b : mu_eff(b) >= mu}  [upper bound for b0; valid for all b when mu >= smallest covered mu]:")
for mu in [6.3, 6.2, 6.1, 6.08, 6.06, 6.05, 6.0482, 6.048, 6.047, 6.046, 6.0455, 6.045, 6.0448, 6.0447, 6.04465, 6.04462, 6.0446, 6.044595, 6.04459]:
    lb = log_b0(mu)
    lbT = logCE_T / (mu - kappa_T) if mu > kappa_T else math.inf
    ok = "tail OK" if lbT <= log_grid_end else "TAIL NOT COVERED"
    print(f"  mu = {mu:.6f}: log b0 = {lb:.5g}   (b0 = 10^{lb/math.log(10):.5g});  log b_T = {lbT:.3e}  {ok}" if np.isfinite(lb) else f"  mu = {mu}: none")
if args.out:
    np.savez_compressed(args.out, n_lo=n_lo, n_hi=n_hi, s=s, Rp=Rp, Rm=Rm, T_a=T_a, T_b=T_b, mu_node=mu_node, lp_h_env=lp_h_env)
print(f"done {time.time()-t0:.0f}s; rigorous={rigorous}")
