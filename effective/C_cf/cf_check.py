#!/usr/bin/env python3
"""
cf_check.py -- A-R680 lane C: rigorous continued fraction of pi and the small-denominator check.

Deterministic; prints every number reported in CF.md.

Usage
  python3 cf_check.py                         # full run, P = 8_800_000 bits
  python3 cf_check.py --prec 88000 --naive    # 1/100 run, also plain Euclid on both bounds (cross-check)
  python3 cf_check.py --prec 880000 --naive --mpfr
  python3 cf_check.py --mpfr                  # full run + independent MPFR enclosure, prefixes compared

Method (exact integer arithmetic with gmpy2 except where "arb" is said; arb = python-flint 0.8 ball arithmetic)
  1. Enclosure. x = arb.pi() at P bits is a ball [m 2^e +- r 2^f] that contains pi (Arb guarantee).
     L = m 2^e - r 2^f and U = m 2^e + r 2^f are computed EXACTLY (common power-of-two denominator), so L < pi < U.
     Optional second, independent enclosure: MPFR const_pi rounded down / up (correct rounding, MPFR spec).
  2. Continued fraction. The common prefix of the CF expansions of L and U (Euclid run in lockstep on both).
     Rigour: for integers c_0..c_j the set S(c_0..c_j) of reals whose CF algorithm outputs c_0..c_j as its first
     j+1 partial quotients is an interval (induction: S = c_0 + 1/(S' cap (1,oo))), so every real between two
     members -- in particular pi between L and U -- is a member.
     Speed (Lehmer-type acceleration, same rigour): the current pair of complete quotients A/B, C/D (huge integers)
     is enclosed by the WIDER interval [min(a/(b+1), c/(d+1)), max((a+1)/b, (c+1)/d)] with a = A>>s etc. (T-bit
     numbers); the common prefix of the two small endpoints is (by the same convexity) a common prefix of A/B and
     C/D; the big remainders are then updated exactly by the inverse 2x2 matrix.  When a stage yields nothing, one
     exact lockstep step is taken on the big numbers; the loop ends exactly where the CFs of L and U diverge, i.e.
     the output IS the common prefix of CF(L) and CF(U).  --naive recomputes it by plain lockstep Euclid.
  3. Certificate (independent of step 2's code path): [[p_K,p_{K-1}],[q_K,q_{K-1}]] = prod_{i=0..K} [[a_i,1],[1,0]]
     by a product tree; check det = (-1)^(K+1) and that L and U lie STRICTLY between p_K/q_K and
     (p_K+p_{K-1})/(q_K+q_{K-1}).  Cylinder theorem: then pi = (p_K y + p_{K-1})/(q_K y + q_{K-1}) with y > 1, i.e.
     pi = [a_0; a_1, ..., a_K, y], so a_0..a_K are the first K+1 partial quotients of pi.
  4. log q_k for every k <= K as arb balls (prec 128) from q_k/q_{k-1} = a_k + q_{k-2}/q_{k-1} (q_0 = 1),
     log q_k = sum_{i<=k} log(q_i/q_{i-1}); cross-checked against the exact q_K of step 3.
  5. Checks: for 1 <= k <= K-1: (mu - 2) log q_k > log(a_{k+1} + 2) for mu = 6.05 (arb comparison, rigorous);
     max_k log(a_{k+1}+2)/log q_k (rigorous upper bounds; arg max); thresholds B_cf; b = 2..6 directly.
"""
import argparse
import gzip
import hashlib
import heapq
import math
import os
import resource
import sys
import time
from array import array

import gmpy2
from gmpy2 import mpz
from flint import arb, ctx

LIT_PREFIX = [3, 7, 15, 1, 292, 1, 1, 1, 2, 1, 3, 1, 14, 2, 1, 1, 2, 2, 2, 2, 1, 84]  # brief / OEIS A001203
LIT_431 = 20776                                                                       # a_431 (a_0 = 3 convention)

T0_WALL = time.time()


def cpu():
    ru = resource.getrusage(resource.RUSAGE_SELF)
    return ru.ru_utime + ru.ru_stime


def out(msg=""):
    print(msg, flush=True)


def stamp(label, t_wall, t_cpu):
    out(f"  [time] {label}: wall {time.time() - t_wall:.2f} s, cpu {cpu() - t_cpu:.2f} s")


# ----------------------------------------------------------------------------------------------------------------
# 1. Enclosures
# ----------------------------------------------------------------------------------------------------------------
def log2_int(z):
    """float log2 of a positive integer (top 64 bits + exponent; reporting only)."""
    z = mpz(z)
    sh = max(0, z.bit_length() - 64)
    return math.log2(int(z >> sh)) + sh


def dyadic_cmp(m1, e1, m2, e2):
    """sign of m1*2^e1 - m2*2^e2 (exact)."""
    e = min(e1, e2)
    a = mpz(m1) << (e1 - e)
    b = mpz(m2) << (e2 - e)
    return (a > b) - (a < b)


def enclosure_arb(P):
    old = ctx.prec
    ctx.prec = P
    try:
        x = arb.pi()
        m, e = x.mid().man_exp()
        r, f = x.rad().man_exp()
        lm, le = x.lower().man_exp()
        um, ue = x.upper().man_exp()
    finally:
        ctx.prec = old
    m, r, e, f = mpz(int(m)), mpz(int(r)), int(e), int(f)
    lm, le, um, ue = mpz(int(lm)), int(le), mpz(int(um)), int(ue)
    E = max(0, -e, -f)
    den = mpz(1) << E
    mid = m << (e + E)
    rad = r << (f + E)
    L, U = mid - rad, mid + rad
    assert r > 0 and L > 0 and L < U
    # sanity: Arb's own outward-rounded bounds bracket [L, U]:  lower() <= L,  U <= upper()
    assert dyadic_cmp(lm, le, L, -E) <= 0 and dyadic_cmp(U, -E, um, ue) <= 0
    info = dict(mid_bits=m.bit_length(), e=e, rad_man=int(r), f=f, E=E,
                width_log2=log2_int(U - L) - E)
    return L, U, den, info


def enclosure_mpfr(P):
    with gmpy2.context(precision=P, round=gmpy2.RoundDown):
        lo = gmpy2.const_pi()
    with gmpy2.context(precision=P, round=gmpy2.RoundUp):
        hi = gmpy2.const_pi()
    n1, d1 = lo.as_integer_ratio()
    n2, d2 = hi.as_integer_ratio()
    den = max(d1, d2)              # both powers of two
    L, U = n1 * (den // d1), n2 * (den // d2)
    assert L < U
    return mpz(L), mpz(U), mpz(den)


# ----------------------------------------------------------------------------------------------------------------
# 2. Continued fraction: common prefix of CF(A/B) and CF(C/D)
# ----------------------------------------------------------------------------------------------------------------
def cf_lockstep(A, B, C, D, acc, maxterms=None):
    """Plain Euclid in lockstep on A/B and C/D; appends the common partial quotients to acc.
    Returns (A, B, C, D, finished) where finished = the expansions diverged or one of them ended."""
    fdm = gmpy2.f_divmod
    n = 0
    while B and D:
        c1, r1 = fdm(A, B)
        c2, r2 = fdm(C, D)
        if c1 != c2:
            return A, B, C, D, True
        acc.append(int(c1))
        A, B, C, D = B, r1, D, r2
        n += 1
        if maxterms is not None and n >= maxterms:
            return A, B, C, D, False
    return A, B, C, D, True


def prefix2_small(n1, d1, n2, d2):
    """Common CF prefix of n1/d1 and n2/d2 (moderate-size integers) and N = prod [[c,1],[1,0]] = [[p1,p0],[q1,q0]]."""
    fdm = gmpy2.f_divmod
    qs = []
    p1, p0, q1, q0 = mpz(1), mpz(0), mpz(0), mpz(1)
    while d1 and d2:
        c1, r1 = fdm(n1, d1)
        c2, r2 = fdm(n2, d2)
        if c1 != c2:
            break
        qs.append(c1)
        n1, d1, n2, d2 = d1, r1, d2, r2
        p1, p0 = c1 * p1 + p0, p1
        q1, q0 = c1 * q1 + q0, q1
    return qs, p1, p0, q1, q0


def cf_prefix_fast(A, B, C, D, T):
    """Exactly the common prefix of CF(A/B) and CF(C/D) (A, B, C, D > 0), Lehmer-type accelerated (see header)."""
    acc = []
    stages = exact_steps = 0
    while True:
        if not (B and D):
            break
        nb = min(B.bit_length(), D.bit_length())
        s = nb - T
        if s <= 0:                                     # small: finish exactly
            cf_lockstep(A, B, C, D, acc)
            break
        a, b, c, d = A >> s, B >> s, C >> s, D >> s    # a 2^s <= A < (a+1) 2^s, etc.;  b, d >= 2^(T-1)
        # lower end: min(a/(b+1), c/(d+1)); upper end: max((a+1)/b, (c+1)/d)
        if a * (d + 1) <= c * (b + 1):
            ln, ld = a, b + 1
        else:
            ln, ld = c, d + 1
        if (a + 1) * d >= (c + 1) * b:
            hn, hd = a + 1, b
        else:
            hn, hd = c + 1, d
        qs, p1, p0, q1, q0 = prefix2_small(ln, ld, hn, hd)
        j = len(qs)
        if j == 0:
            A, B, C, D, done = cf_lockstep(A, B, C, D, acc, maxterms=1)
            exact_steps += 1
            if done:
                break
            continue
        # [A; B] = N [A_j; B_j],  N^{-1} = (-1)^j [[q0, -p0], [-q1, p1]]
        if j & 1:
            A, B = p0 * B - q0 * A, q1 * A - p1 * B
            C, D = p0 * D - q0 * C, q1 * C - p1 * D
        else:
            A, B = q0 * A - p0 * B, p1 * B - q1 * A
            C, D = q0 * C - p0 * D, p1 * D - q1 * C
        # complete quotients after >= 1 step are > 1 (or the expansion ended: remainder 0)
        assert A > B >= 0 and C > D >= 0, "stage invariant violated"
        acc.extend(int(x) for x in qs)
        stages += 1
    return acc, stages, exact_steps


def _lockstep_matrix(A, B, C, D, acc):
    """Plain lockstep Euclid to the end; appends quotients to acc; returns (N, (A, B, C, D))."""
    fdm = gmpy2.f_divmod
    p1, p0, q1, q0 = mpz(1), mpz(0), mpz(0), mpz(1)
    while B and D:
        c1, r1 = fdm(A, B)
        c2, r2 = fdm(C, D)
        if c1 != c2:
            break
        acc.append(c1)
        A, B, C, D = B, r1, D, r2
        p1, p0 = c1 * p1 + p0, p1
        q1, q0 = c1 * q1 + q0, q1
    return (p1, p0, q1, q0), (A, B, C, D)


def cf_solve(A, B, C, D, acc, base=1 << 13):
    """EXACT common prefix of CF(A/B) and CF(C/D) (B, D > 0), appended to acc; recursive (half-gcd type).
    Returns N = (p1, p0, q1, q0) with [A;B] = N [A';B'], [C;D] = N [C';D'] and the remainders (A', B', C', D').
    Each stage: truncate to the top half (T = n/2 bits) -- this only WIDENS the interval -- solve the small
    problem recursively (its exact common prefix is a common prefix of every real in the widened interval:
    convexity of cylinder sets), apply the inverse matrix exactly.  No progress -> one exact lockstep step."""
    fdm = gmpy2.f_divmod
    P1, P0, Q1, Q0 = mpz(1), mpz(0), mpz(0), mpz(1)
    while B and D:
        n = min(B.bit_length(), D.bit_length())
        if n <= base:
            (p1, p0, q1, q0), (A, B, C, D) = _lockstep_matrix(A, B, C, D, acc)
            P1, P0, Q1, Q0 = P1 * p1 + P0 * q1, P1 * p0 + P0 * q0, Q1 * p1 + Q0 * q1, Q1 * p0 + Q0 * q0
            break
        s = n - n // 2
        a, b, c, d = A >> s, B >> s, C >> s, D >> s
        if a * (d + 1) <= c * (b + 1):
            ln, ld = a, b + 1
        else:
            ln, ld = c, d + 1
        if (a + 1) * d >= (c + 1) * b:
            hn, hd = a + 1, b
        else:
            hn, hd = c + 1, d
        j0 = len(acc)
        (p1, p0, q1, q0), _ = cf_solve(ln, ld, hn, hd, acc, base)
        j = len(acc) - j0
        if j == 0:
            c1, r1 = fdm(A, B)
            c2, r2 = fdm(C, D)
            if c1 != c2:
                break
            acc.append(c1)
            A, B, C, D = B, r1, D, r2
            P1, P0 = c1 * P1 + P0, P1
            Q1, Q0 = c1 * Q1 + Q0, Q1
            continue
        if j & 1:
            A, B = p0 * B - q0 * A, q1 * A - p1 * B
            C, D = p0 * D - q0 * C, q1 * C - p1 * D
        else:
            A, B = q0 * A - p0 * B, p1 * B - q1 * A
            C, D = q0 * C - p0 * D, p1 * D - q1 * C
        assert A > B >= 0 and C > D >= 0, "stage invariant violated"
        P1, P0, Q1, Q0 = P1 * p1 + P0 * q1, P1 * p0 + P0 * q0, Q1 * p1 + Q0 * q1, Q1 * p0 + Q0 * q0
    return (P1, P0, Q1, Q0), (A, B, C, D)


def cf_full(n, d):
    """Full CF of n/d (for tests / divergence info)."""
    acc = []
    while d:
        c, r = gmpy2.f_divmod(n, d)
        acc.append(int(c))
        n, d = d, r
    return acc


# ----------------------------------------------------------------------------------------------------------------
# 3. Certificate
# ----------------------------------------------------------------------------------------------------------------
def matprod_quotients(qs, chunk=128):
    """prod_{c in qs} [[c,1],[1,0]] = [[p1,p0],[q1,q0]] by sequential leaves + binary product tree."""
    mats = []
    for i in range(0, len(qs), chunk):
        p1, p0, q1, q0 = mpz(1), mpz(0), mpz(0), mpz(1)
        for c in qs[i:i + chunk]:
            p1, p0 = c * p1 + p0, p1
            q1, q0 = c * q1 + q0, q1
        mats.append((p1, p0, q1, q0))
    while len(mats) > 1:
        nxt = []
        for i in range(0, len(mats) - 1, 2):
            (a, b, c, d), (e, f, g, h) = mats[i], mats[i + 1]
            nxt.append((a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h))
        if len(mats) & 1:
            nxt.append(mats[-1])
        mats = nxt
    return mats[0]


def strictly_between(xn, xd, e1n, e1d, e2n, e2d):
    """x = xn/xd strictly between e1 = e1n/e1d and e2 = e2n/e2d (all denominators > 0)."""
    s1 = (xn * e1d > e1n * xd) - (xn * e1d < e1n * xd)
    s2 = (xn * e2d > e2n * xd) - (xn * e2d < e2n * xd)
    return s1 * s2 < 0


def log10_int(z):
    """float log10 of a positive integer (top 64 bits + exponent; for reporting)."""
    z = mpz(z)
    sh = max(0, z.bit_length() - 64)
    return math.log10(int(z >> sh)) + sh * math.log10(2.0)


# ----------------------------------------------------------------------------------------------------------------
# main
# ----------------------------------------------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--prec", type=int, default=8_800_000, help="precision P in bits for arb.pi()")
    ap.add_argument("--T", type=int, default=1 << 15, help="truncation size (bits) of the single-level method")
    ap.add_argument("--method", choices=["rec", "fast"], default="rec",
                    help="rec = recursive half-size truncation (default); fast = single-level, T-bit truncation")
    ap.add_argument("--also", choices=["", "rec", "fast"], default="", help="also run the other method and compare")
    ap.add_argument("--naive", action="store_true", help="also plain lockstep Euclid on L, U and compare")
    ap.add_argument("--mpfr", action="store_true", help="also CF prefix from the MPFR enclosure and compare")
    ap.add_argument("--mu", type=str, default="6.05", help="mu_1 to verify (decimal string)")
    ap.add_argument("--save-terms", type=str, default="", help="write a_0..a_K (one per line) to this .gz file")
    ap.add_argument("--npy", type=str, default="", help="compare with an earlier (non-ball) CF of pi stored as .npy")
    args = ap.parse_args()
    P, T = args.prec, args.T
    out(f"cf_check.py  P = {P} bits  T = {T}  python-flint arb + gmpy2 {gmpy2.version()} (GMP {gmpy2.mp_version()},"
        f" MPFR {gmpy2.mpfr_version()})")

    # ---- 1. enclosure ------------------------------------------------------------------------------------------
    tw, tc = time.time(), cpu()
    L, U, den, info = enclosure_arb(P)
    out(f"[1] arb.pi() at {P} bits: mid = m*2^{info['e']} ({info['mid_bits']}-bit m), rad = {info['rad_man']}*2^{info['f']}")
    out(f"    exact rationals L = (mid-rad), U = (mid+rad) over 2^{info['E']};  log2(U-L) = {info['width_log2']:.3f}")
    stamp("enclosure", tw, tc)

    # ---- 2. continued fraction ---------------------------------------------------------------------------------
    tw, tc = time.time(), cpu()
    def run_method(meth, Lx, Ux, dx):
        if meth == "fast":
            q_, st_, ex_ = cf_prefix_fast(Lx, dx, Ux, dx, T)
            q_ = array("q", q_)
            return q_, f"single-level, T = {T}: {st_} stages, {ex_} exact single steps"
        q_ = array("q")                                  # int64 storage (overflow would raise)
        (P1_, P0_, Q1_, Q0_), _ = cf_solve(Lx, dx, Ux, dx, q_)
        return q_, f"recursive; solver matrix q_K has {Q1_.bit_length()} bits"
    qs, how = run_method(args.method, L, U, den)
    K = len(qs) - 1
    out(f"[2] accelerated lockstep Euclid ({args.method}): {len(qs)} common partial quotients a_0..a_K, K = {K}  ({how})")
    stamp(f"CF ({args.method})", tw, tc)
    if args.also and args.also != args.method:
        tw, tc = time.time(), cpu()
        qs_o, how_o = run_method(args.also, L, U, den)
        out(f"[2a] other method ({args.also}): {len(qs_o)} terms ({how_o}); identical: {qs_o == qs}")
        stamp(f"CF ({args.also})", tw, tc)
        assert qs_o == qs
        del qs_o
    h = hashlib.sha256((",".join(map(str, qs))).encode()).hexdigest()
    out(f"    sha256 of 'a_0,a_1,...,a_K' (decimal, comma-separated) = {h}")

    if args.naive:
        tw, tc = time.time(), cpu()
        acc = []
        cf_lockstep(L, den, U, den, acc)
        same = (array("q", acc) == qs)
        out(f"[2n] plain lockstep Euclid: {len(acc)} terms; identical to accelerated: {same}")
        stamp("CF (plain Euclid)", tw, tc)
        assert same

    # divergence information (where CF(L) and CF(U) part): next quotients of the two remainders
    # (recomputed cheaply from the certificate matrix below)

    # literature cross-check
    lit_ok = list(qs[:len(LIT_PREFIX)]) == LIT_PREFIX
    out(f"    first {len(LIT_PREFIX)} terms = {list(qs[:len(LIT_PREFIX)])}  match literature: {lit_ok}")
    if K >= 431:
        out(f"    a_431 = {qs[431]}  (literature 20776): {qs[431] == LIT_431}")
    assert lit_ok and (K < 431 or qs[431] == LIT_431)

    if args.npy:
        import numpy as np
        arr = np.load(args.npy, allow_pickle=False)
        n = min(len(arr), len(qs))
        same = all(int(arr[i]) == qs[i] for i in range(n))
        out(f"[2x] earlier CF file {os.path.basename(args.npy)}: {len(arr)} terms; first {n} identical to this prefix: {same}")
        assert same

    # ---- 3. certificate ----------------------------------------------------------------------------------------
    tw, tc = time.time(), cpu()
    pK, pK1, qK, qK1 = matprod_quotients(qs)
    det = pK * qK1 - pK1 * qK
    det_ok = det == (-1) ** (K + 1)
    e1n, e1d = pK, qK
    e2n, e2d = pK + pK1, qK + qK1
    inL = strictly_between(L, den, e1n, e1d, e2n, e2d)
    inU = strictly_between(U, den, e1n, e1d, e2n, e2d)
    out(f"[3] certificate: det(p_K q_(K-1) - p_(K-1) q_K) = (-1)^(K+1): {det_ok};"
        f"  L strictly inside cylinder: {inL};  U strictly inside: {inU}")
    # complete quotients y_L, y_U of L, U at index K+1: L = (p_K y + p_{K-1})/(q_K y + q_{K-1}) => y = (p_{K-1} - q_{K-1} L)/(q_K L - p_K)
    yLn, yLd = pK1 * den - qK1 * L, qK * L - pK * den
    yUn, yUd = pK1 * den - qK1 * U, qK * U - pK * den
    if yLd < 0:
        yLn, yLd = -yLn, -yLd
    if yUd < 0:
        yUn, yUd = -yUn, -yUd
    nL, nU = yLn // yLd, yUn // yUd
    out(f"    next partial quotient a_(K+1): from L -> {int(nL)}, from U -> {int(nU)}  (they differ: {nL != nU})")
    log10qK = log10_int(qK)
    out(f"    q_K: {qK.bit_length()} bits, log10 q_K = {log10qK:.6f};  log10 q_(K-1) = {log10_int(qK1):.6f}")
    stamp("certificate", tw, tc)
    assert det_ok and inL and inU

    # ---- 1b/2b. independent MPFR enclosure ---------------------------------------------------------------------
    if args.mpfr:
        tw, tc = time.time(), cpu()
        L2, U2, den2 = enclosure_mpfr(P)
        qs2, _how2 = run_method(args.method, L2, U2, den2)
        m = 0
        while m < min(len(qs), len(qs2)) and qs[m] == qs2[m]:
            m += 1
        out(f"[2m] MPFR enclosure (const_pi RoundDown/RoundUp, {P} bits): {len(qs2)} common terms;"
            f" agrees with the arb prefix on the first {m} terms (min length {min(len(qs), len(qs2))})")
        stamp("MPFR cross-check", tw, tc)
        assert m == min(len(qs), len(qs2))
        del L2, U2, den2, qs2

    # ---- 4./5. log q_k and the checks --------------------------------------------------------------------------
    tw, tc = time.time(), cpu()
    if max(qs[1:]) >= 2 ** 63:
        raise SystemExit("partial quotient >= 2^63; array storage assumption broken")
    ctx.prec = 128
    mu = arb(args.mu)                    # ball containing the decimal mu_1
    mu2 = mu - 2
    lncache = {}

    def ln_int(n):
        v = lncache.get(n)
        if v is None:
            v = arb(n).log()
            if n < 100000:
                lncache[n] = v
        return v

    thresholds = [282000.0, 2820000.0, 28200000.0]       # B_cf = e^X
    thr_arb = [arb(int(x)) for x in thresholds]
    kstar = {x: None for x in thresholds}
    kstar_amb = {x: False for x in thresholds}
    best_hi = [(-1.0, -1, 0.0)] * 5                      # top 5 by rigorous upper bound of the ratio
    fails = 0
    nchecked = 0
    k0_list = [1, 2, 4, 5, 10, 100, 1000]
    run_max_after = {k0: (-1.0, -1) for k0 in k0_list}
    max_ratio_upto = {x: (-1.0, -1) for x in thresholds}
    # q_1 / q_0 = a_1
    r = arb(qs[1])
    S = r.log()                                          # S = log q_1
    S_list_samples = {}
    for k in range(1, K):                                # k = 1 .. K-1 (needs a_{k+1})
        a_next = qs[k + 1]
        t = ln_int(a_next + 2)
        # rigorous check (mu - 2) log q_k > log(a_{k+1} + 2)
        if not (mu2 * S > t):
            fails += 1
        nchecked += 1
        ratio = t / S
        rhi = float(ratio.upper())
        # float(upper) rounds to nearest; inflate by 1 ulp-ish to keep an upper bound
        rhi = math.nextafter(rhi, math.inf)
        if rhi > best_hi[-1][0]:
            best_hi.append((rhi, k, float(S.mid())))
            best_hi.sort(key=lambda z: -z[0])
            best_hi = best_hi[:5]
        for k0 in k0_list:
            if k >= k0 and rhi > run_max_after[k0][0]:
                run_max_after[k0] = (rhi, k)
        for x, xa in zip(thresholds, thr_arb):
            if S < xa:
                kstar[x] = k
                if rhi > max_ratio_upto[x][0]:
                    max_ratio_upto[x] = (rhi, k)
            elif not (S >= xa):
                kstar_amb[x] = True
        if k in (1, 2, 3, 4, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 20000000) or k == K - 1:
            S_list_samples[k] = S
        # advance: r_{k+1} = q_{k+1}/q_k = a_{k+1} + 1/r_k ; S = log q_{k+1}
        r = arb(a_next) + 1 / r
        S = S + r.log()
    S_K = S                                              # log q_K
    stamp("log q_k recursion + checks", tw, tc)

    out(f"[4] log q_K (arb recursion) = {S_K.str(20)}  ->  log10 q_K = {(S_K / arb(10).log()).str(15)}")
    out(f"    consistency with exact q_K: |log10 q_K(arb) - log10 q_K(exact int)| = "
        f"{abs(float((S_K / arb(10).log()).mid()) - log10qK):.3e}")
    for k, Sk in sorted(S_list_samples.items()):
        out(f"    log q_{k} = {Sk.str(15)}")

    out(f"[5] check (mu_1 - 2) log q_k > log(a_(k+1)+2), mu_1 = {args.mu}, for all 1 <= k <= K-1 = {K-1}:"
        f" {nchecked} checked, {fails} failures")
    out("    top ratios log(a_(k+1)+2)/log q_k (rigorous upper bounds):")
    for rv, k, Sk in best_hi:
        qk = int(matprod_quotients(qs[:k + 1])[2]) if k <= 40 else None
        out(f"      k = {k:>8}: ratio <= {rv:.12f}   log q_k = {Sk:.6f}"
            f"{'  q_k = %d' % qk if qk is not None else ''}  a_(k+1) = {qs[k + 1]}")
    ex = (arb(17).log() / arb(7).log())
    out(f"    exact max at k = 1: log(17)/log(7) = {ex.str(25)}   ->  2 + max = {(ex + 2).str(25)}")
    for k0 in k0_list:
        out(f"    max over k >= {k0:>5}: {run_max_after[k0][0]:.12f} at k = {run_max_after[k0][1]}")

    # ---- B_cf thresholds ---------------------------------------------------------------------------------------
    for x in thresholds:
        ks = kstar[x]
        cover = float(S_K.lower()) >= x
        if ks is not None and ks < K - 1 and cover:
            out(f"    B_cf = e^{x:.4g} = 10^{x / math.log(10):.6g}: largest k with q_k < B_cf: k* = {ks}"
                f" (a_(k*+1) = {qs[ks + 1]}); covered by prefix (log q_K = {float(S_K.mid()):.6g} >= {x:.4g});"
                f" max ratio over 1<=k<=k*: {max_ratio_upto[x][0]:.12f} at k = {max_ratio_upto[x][1]};"
                f" ambiguous comparisons: {kstar_amb[x]}")
        else:
            out(f"    B_cf = e^{x:.4g} = 10^{x / math.log(10):.6g}: NOT covered: log q_K = {float(S_K.mid()):.6g} < {x:.4g}"
                f" -> the computed prefix ends below B_cf (would need P >~ {int(2 * x / math.log(2) * 1.002)} bits)")

    # ---- small b = 2..6 directly; sharp exponent over the whole range --------------------------------------------
    ctx.prec = 128
    pi = arb.pi()
    worst = None
    for b in range(2, 7):
        a = int(math.floor(math.pi * b + 0.5))
        cands = [abs(pi - arb(aa) / b) for aa in (a - 1, a, a + 1)]
        dist = min(cands, key=lambda z: float(z.mid()))
        assert all((z >= dist) or z.overlaps(dist) for z in cands) and all(
            (z > dist) for z in cands if z is not dist)   # the nearest numerator is unambiguous
        need = -dist.log() / arb(b).log()     # mu must exceed this
        out(f"    b = {b}: min_a |pi - a/b| = {dist.str(12)}  ->  needs mu > {need.str(12)};"
            f"  brief's crude (pi-3)/b bound needs mu > {(1 + (-(pi - 3).log()) / arb(b).log()).str(12)}")
        if worst is None or float(need.mid()) > float(worst[0].mid()):
            worst = (need, b)
    out(f"    range 2 <= b <= 6: needs mu > {worst[0].str(12)} (b = {worst[1]})")
    # sharp exponent at the convergents: e_k = -log|pi - p_k/q_k| / log q_k  (k = 1, 3), which dominate
    for (pn, qn) in ((22, 7), (333, 106), (355, 113), (103993, 33102)):
        ek = -(abs(pi - arb(pn) / qn)).log() / arb(qn).log()
        out(f"    convergent {pn}/{qn}: -log|pi - p/q| / log q = {ek.str(15)}")

    # ---- statistics (sanity, not used for rigour) --------------------------------------------------------------
    amax = max(qs[1:])
    imax = qs.index(amax, 1)
    out(f"[6] max a_k (1 <= k <= K) = {amax} at k = {imax}")
    rec = []
    cur = 0
    for i, a in enumerate(qs):
        if i >= 1 and a > cur:
            cur = a
            rec.append((i, a))
    out(f"    record partial quotients (k, a_k), k >= 1: {rec}")
    top = heapq.nlargest(12, ((a, i) for i, a in enumerate(qs) if i >= 1))
    out(f"    12 largest (a_k, k): {top}")
    n1 = sum(1 for a in qs[1:] if a == 1)
    out(f"    Levy check: log q_K / K = {float(S_K.mid()) / K:.8f}  (pi^2/(12 ln 2) = {math.pi**2 / (12 * math.log(2)):.8f})")
    gm = math.exp(math.fsum(math.log(a) for a in qs[1:]) / K)
    out(f"    Khinchin check: geometric mean of a_1..a_K = {gm:.6f}  (K_0 = 2.685452);"
        f"  fraction of 1s = {n1 / K:.6f} (log2(4/3) = {math.log2(4 / 3):.6f})")

    if args.save_terms:
        with gzip.open(args.save_terms, "wt") as fh:
            fh.write("\n".join(map(str, qs)) + "\n")
        out(f"    wrote {len(qs)} terms to {args.save_terms}")

    assert best_hi[0][1] == 1 and ex.upper() <= best_hi[0][0] + 1e-15
    assert all(rv < float(ex.lower()) for rv, k, _ in best_hi[1:])     # k = 1 is the strict maximiser
    assert fails == 0
    tot = cpu()
    out(f"SUMMARY K={K} log10qK={log10qK:.6f} maxratio={ex.str(15)} (k=1: log17/log7; next k={best_hi[1][1]}:"
        f" <= {best_hi[1][0]:.9f}) fails={fails} max_a={amax}@{imax} cpu={tot:.1f} wall={time.time() - T0_WALL:.1f}")


if __name__ == "__main__":
    main()
