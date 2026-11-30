# CF.md — A-R680 lane C: rigorous continued fraction of π and the small-denominator check

Lane C of round A-R680 (2026-10-21). Script: `cf_check.py` (this directory; deterministic, prints every number below).
Run outputs: `run_P8800000_final.out` (the brief's run, P = 8.8·10⁶ bits), `run_P88000000.out` (extension, P = 8.8·10⁷),
`run_P88000.out`, `run_P880000.out` (1/100 and 1/10 timing and cross-check runs), `run_P8800000.out`,
`run_P8800000_rec.out` (earlier full-P runs of the same computation). Log: `LOG.md`.

## 0. Results in one screen

| | brief's run, P = 8 800 000 bits | extension, P = 88 000 000 bits |
|---|---|---|
| rigorous partial quotients a_0 … a_K (K+1 terms) | K = **2 570 066** | K = **25 697 843** |
| log10 q_K (q_K exact, from the certificate) | **1 324 529.641761** (q_K has 4 399 993 bits) | **13 245 318.486112** (q_K has 43 999 996 bits) |
| log q_K (natural, arb ball) | 3 049 842.2083473120829 ± 3·10⁻¹⁴ | 30 498 472.898080009171 ± 5·10⁻¹³ |
| max a_k, 1 ≤ k ≤ K (index) | 12 996 958 (k = 453 293) | 878 783 625 (k = 11 504 930) |
| max_{1≤k<K} log(a_{k+1}+2)/log q_k | **log 17/log 7 = 1.455983641090347595942…** (k = 1) | same (k = 1) |
| second largest | log 294/log 113 = 1.2022664493 (k = 3) | same |
| max over k ≥ 4 / ≥ 100 / ≥ 1000 | 0.196872 (k = 20) / 0.027426 (k = 117) / 0.004477 (k = 1000) | same |
| test q_k^{μ₁−2} > a_{k+1}+2, μ₁ = 6.05, all 1 ≤ k ≤ K−1 | 2 570 065 checked, **0 failures** | 25 697 842 checked, **0 failures** |
| B_cf = e^{2.82·10⁵} = 10^{122 471.0}: largest k with q_k < B_cf | k* = 237 810 (a_{k*+1} = 1) | same |
| B_cf = e^{2.82·10⁶} = 10^{1 224 710.4}: largest k with q_k < B_cf | k* = 2 376 172 (a_{k*+1} = 5) | same |
| B_cf = e^{2.82·10⁷} = 10^{12 247 104}: largest k with q_k < B_cf | **not covered** (log q_K = 3.05·10⁶ < 2.82·10⁷) | k* = 23 761 243 (a_{k*+1} = 1); **covered** (log q_K = 3.0498·10⁷) |
| CPU (whole script) | 31.4 s | 237.3 s |

K is the index of the last certified partial quotient (a_0..a_K certified, K+1 terms). The extension's prefix contains
the brief's; the DONE line in `LOG.md` reports the extension.

**Statement verified (brief's run).** For all integers a and all integers b with 2 ≤ b < q_K = 10^{1 324 529.6417…}
(K = 2 570 066):

  |π − a/b| > b^{−μ} for every μ ≥ 2 + max_{1≤k<K} log(a_{k+1}+2)/log q_k = 2 + log 17/log 7 = **3.455983641090347595942…**

In particular for μ₁ = 6.05 (or any μ₁ ≥ 3.456 the other lanes may fix). The range 2 ≤ b ≤ 6 is checked directly
(§3; it needs only μ > 2.8202). The extension proves the same statement for 2 ≤ b < q_K = 10^{13 245 318.486} (K = 25 697 843),
which covers B_cf = e^{2.82·10⁷} as well (§4).

**Correction to the brief.** The expectation "max_k log(a_{k+1}+2)/log q_k < 1, so even μ₁ = 3 would do" is false: the
max is 1.456 (k = 1: q_1 = 7, a_2 = 15) and the runner-up 1.202 (k = 3: q_3 = 113, a_4 = 292); k = 2 gives 0.236 and
every k ≥ 4 gives ≤ 0.197.
And μ = 3 is false outright on this range: |π − 22/7| = 0.0012645 < 7^{−3} = 0.0029155 (also |π − 355/113| = 2.67·10⁻⁷ <
113^{−3}). The sharp exponent of the range is μ* = −log(22/7 − π)/log 7 = **3.42928833728180…**: for 2 ≤ b < q_K,
|π − a/b| > b^{−μ} for all a holds **iff μ > μ*** (§3). Irrelevant for μ₁ ≈ 6.05 — the check is a formality there —
but the record should not say "μ = 3".

## 1. Method

**Enclosure.** `arb.pi()` (python-flint 0.8 = FLINT/Arb `arb_const_pi`) at `ctx.prec = P` returns a ball
[m·2^e ± r·2^f] guaranteed to contain π. P = 8 800 000: m has 8 800 000 bits, e = −8 799 998, r = 536 870 913,
f = −8 800 027. The script forms **exactly** (gmpy2 integers over the common denominator 2^{8 800 027})
L = m2^e − r2^f and U = m2^e + r2^f, so L < π < U, U − L = 2^{−8 799 997.000}; sanity: Arb's own outward-rounded
`lower()`/`upper()` bracket [L, U].

**Continued fraction = common prefix of CF(L) and CF(U).** Both are rationals, Euclid runs on their exact
numerators/denominators in lockstep and stops at the first disagreement (brief's run: L continues with 40, U with 39;
extension: 20 vs 32).
Rigour is Lemma 1 below. Plain Euclid is quadratic (P/10: 3.6 s; P: ≈ 6 min extrapolated; EXP-112 needed 986 s for
4·10⁶ digits). The script therefore computes *the same list* with a Lehmer/half-gcd-type acceleration that needs no
extra hypothesis: the current pair of complete quotients A/B, C/D (huge integers) is enclosed in the WIDER interval
[min(a/(b+1), c/(d+1)), max((a+1)/b, (c+1)/d)], a = ⌊A/2^s⌋ etc. (top-half bits); the exact common prefix of the two
small endpoints (found recursively) is, by Lemma 1, a common prefix of every real in that interval, hence of A/B and
C/D; the big remainders are then updated exactly, [A′;B′] = N^{−1}[A;B] with N = Π[[c,1],[1,0]] (det ±1, and the
assertion A′ > B′ ≥ 0 is checked at every stage). When a stage yields nothing, one exact lockstep step is taken; the
loop ends exactly where CF(L) and CF(U) diverge. Two implementations (`--method rec`, recursive; `--method fast`,
single-level with T = 2^15-bit truncation) and plain Euclid (`--naive`) give **identical lists** at P/100 and P/10
(all three) and at P (rec vs fast; sha256 of "a_0,…,a_K" = `eb172bbf547f36f5ad13673fe062648f4a47ceac73e2f98bb3c33c625280ffb7`).

**Certificate, independent of the code that produced the list (Lemma 2).** From the list alone the script recomputes
[[p_K, p_{K−1}],[q_K, q_{K−1}]] = Π_{i=0}^{K} [[a_i,1],[1,0]] by a product tree, checks p_Kq_{K−1} − p_{K−1}q_K =
(−1)^{K+1}, and checks by exact cross-multiplication that L and U lie STRICTLY between p_K/q_K and
(p_K+p_{K−1})/(q_K+q_{K−1}). Both hold (P = 8.8·10⁶ and 8.8·10⁷). This alone proves that a_0, …, a_K are the first
K+1 partial quotients of π, whatever the CF code did.

**Independent cross-checks (not needed for rigour).** (i) MPFR (gmpy2 `const_pi` under RoundDown/RoundUp; correctly
rounded by MPFR's specification) gives a second, independent enclosure; its common prefix is identical to the Arb one
(same length 2 570 067 at P = 8.8·10⁶; identical, 25 697 844 terms, at P = 8.8·10⁷). (ii) The archive's earlier,
non-ball-arithmetic CF of π,
`experiments/exp071_pi_cf.npy` (970 562 terms from mpmath π, EXP-071/077), agrees on all 970 562 terms.
(iii) Literature: a_0..a_21 = 3; 7, 15, 1, 292, 1, 1, 1, 2, 1, 3, 1, 14, 2, 1, 1, 2, 2, 2, 2, 1, 84 ✓; a_431 = 20776 ✓.
(iv) Record partial quotients (k, a_k) = (1, 7), (2, 15), (4, 292), (307, 436), (431, 20776), (28421, 78629),
(156381, 179136), (267313, 528210), (453293, 12996958) — identical to the archive's EXP-112 record list
(`experiments/exp112_pi_records.csv`, 3.88·10⁶ terms, mpmath-based); the extension adds (11504930, 878783625), the
known record 878 783 625 of π's CF (OEIS A033089; recalled from memory, not re-checked online).
(v) Statistics: log q_K/K = 1.18667856 (Lévy
π²/(12 log 2) = 1.18656911); geometric mean of a_1..a_K = 2.685573 (Khinchin 2.685452); share of 1s 0.414868
(log₂(4/3) = 0.415037); extension: 1.18681062, 2.686283, 0.414889.

**log q_k for every k (rigorous).** q_k/q_{k−1} = a_k + q_{k−2}/q_{k−1} (q_0 = 1, q_{−1} = 0), so in Arb ball arithmetic
(128 bits) r_1 = a_1, r_k = a_k + 1/r_{k−1}, log q_k = Σ_{i≤k} log r_i — balls that contain the true values. At k = K the
ball agrees with log of the exact q_K from the certificate to 2.3·10⁻¹⁰ in log10 (extension: 1.9·10⁻⁹; float rounding of
the latter).
The test (μ₁ − 2)·log q_k > log(a_{k+1}+2) is an Arb comparison (true only if it holds on the whole ball); the ratios
are reported as rigorous upper bounds (upper end of the ball, rounded up to a double).

Trust base: Arb's `arb_const_pi` and GMP integer arithmetic. An error would require Arb and MPFR to be wrong in the same
way (they produce the same prefix), and the certificate to be passed by a wrong list.

## 2. The lemmas (classical; self-contained proofs so nothing rests on theorem numbering)

References: A. Ya. Khinchin, *Continued Fractions* (Chicago 1964), Ch. I (§§2–6: convergents, best approximations of the
second kind, the bounds 1/(q_k(q_k+q_{k+1})) < |θ − p_k/q_k| < 1/(q_kq_{k+1})); G. H. Hardy & E. M. Wright,
*An Introduction to the Theory of Numbers*, Ch. X (continued fractions, approximation by convergents).

**Lemma 1 (cylinders are intervals).** For integers c_0, …, c_j let S(c_0..c_j) be the set of real x on which the CF
algorithm (x_0 = x, x_{i+1} = 1/(x_i − ⌊x_i⌋), requiring x_i ∉ ℤ for i < j) outputs ⌊x_i⌋ = c_i for i = 0..j. Then S is
an interval. *Proof.* S(c_0) = [c_0, c_0+1); for j ≥ 1, S(c_0..c_j) = φ(S(c_1..c_j) ∩ (1, ∞)) with φ(y) = c_0 + 1/y,
continuous and monotone on (1, ∞); the image of an interval is an interval. ∎ Hence if L < π < U and Euclid on L and on
U both output c_0..c_j, then the CF of π begins with c_0..c_j.

**Lemma 2 (cylinder certificate).** Let a_0 ∈ ℤ, a_1, …, a_K ≥ 1, [[p_K,p_{K−1}],[q_K,q_{K−1}]] = Π_{i=0}^K [[a_i,1],[1,0]].
If x lies strictly between p_K/q_K and (p_K+p_{K−1})/(q_K+q_{K−1}), then x = (p_K y + p_{K−1})/(q_K y + q_{K−1}) for a
unique y > 1, i.e. x = [a_0; a_1, …, a_K, y], and the first K+1 partial quotients of x are a_0..a_K. *Proof.* The Möbius
map y ↦ (p_Ky + p_{K−1})/(q_Ky + q_{K−1}) (determinant ±1) is a continuous monotone bijection from (1, ∞) onto the open
interval between its values at y = 1 and y = ∞. For y > 1, a_K + 1/y ∈ (a_K, a_K + 1); inductively every complete
quotient [a_i; a_{i+1}, …, y] lies in (a_i, a_i + 1) because [a_{i+1}; …, y] > 1 (a_{i+1} ≥ 1); so ⌊·⌋ returns a_i. ∎

**Lemma 3 (Lagrange; convergents are best approximations).** θ irrational, convergents p_k/q_k (k ≥ 0), integers a, b
with 1 ≤ b < q_{k+1}. Then |bθ − a| ≥ |q_kθ − p_k|. *Proof.* p_{k+1}q_k − p_kq_{k+1} = ±1, so a = xp_k + yp_{k+1},
b = xq_k + yq_{k+1} with x, y ∈ ℤ. y = 0: b = xq_k with x ≥ 1, |bθ − a| = x|q_kθ − p_k|. x = 0: b = yq_{k+1} ≥ q_{k+1},
impossible. Otherwise x, y have opposite signs (x, y > 0 ⇒ b ≥ q_k + q_{k+1}; x, y < 0 ⇒ b < 0), and q_kθ − p_k,
q_{k+1}θ − p_{k+1} have opposite signs (convergents alternate around θ); so the two terms of
bθ − a = x(q_kθ − p_k) + y(q_{k+1}θ − p_{k+1}) have the same sign and |bθ − a| ≥ |x|·|q_kθ − p_k|. ∎

**Lemma 4.** |q_kθ − p_k| = 1/(θ_{k+1}q_k + q_{k−1}) > 1/(q_k + q_{k+1}), θ_{k+1} ∈ (a_{k+1}, a_{k+1}+1) the complete
quotient. *Proof.* θ = (θ_{k+1}p_k + p_{k−1})/(θ_{k+1}q_k + q_{k−1}) and p_kq_{k−1} − p_{k−1}q_k = ±1; θ_{k+1} < a_{k+1}+1. ∎

**Criterion (the brief's).** k ≥ 1, q_k ≤ b < q_{k+1}, a ∈ ℤ, μ ≥ 1:
|π − a/b| ≥ |q_kπ − p_k|/b > 1/(b(q_k + q_{k+1})) ≥ 1/(b(a_{k+1}+2)q_k) ≥ 1/(b·q_k^{μ−1}) ≥ b^{−μ}
as soon as q_k^{μ−2} ≥ a_{k+1} + 2 (q_{k+1} + q_k = (a_{k+1}+1)q_k + q_{k−1} ≤ (a_{k+1}+2)q_k; b ≥ q_k). The ranges
[q_k, q_{k+1}), 1 ≤ k ≤ K−1, tile [7, q_K); the condition for all of them is μ ≥ 2 + max_{1≤k<K} log(a_{k+1}+2)/log q_k.

## 3. Small b, and the sharp exponent of the range

2 ≤ b ≤ 6 (k = 0, q_0 = 1, the criterion is void there) — direct Arb evaluation of min_a |π − a/b|:

| b | nearest a/b | min_a \|π − a/b\| | needs μ > | brief's crude bound (π−3)/b needs μ > |
|---|---|---|---|---|
| 2 | 6/2 | 0.141592653590 | **2.82018168049** | 3.82018168049 |
| 3 | 9/3 | 0.141592653590 | 1.77933653270 | 2.77933653270 |
| 4 | 13/4 | 0.108407346410 | 1.60273278409 | 2.41009084024 |
| 5 | 16/5 | 0.0584073464102 | 1.76478606625 | 2.21458613929 |
| 6 | 19/6 | 0.0250740130769 | 2.05715296504 | 2.09099520001 |

So 2 ≤ b ≤ 6 needs μ > 2.8202 (the brief's |bπ − a| ≥ π − 3 route needs μ > 3.8202 — also fine for μ₁ = 6.05).

**Sharp exponent.** By Lemmas 3–4, for q_k ≤ b < q_{k+1} (k ≥ 1): −log min_a|π − a/b| / log b ≤ e_k :=
−log|π − p_k/q_k|/log q_k = 2 + log(θ_{k+1} + q_{k−1}/q_k)/log q_k < 2 + log(a_{k+1}+2)/log q_k, with equality at b = q_k
(strict inequality for b > q_k). Arb values: e_1 = **3.42928833728180** (22/7), e_2 = 2.01439906055985 (333/106),
e_3 = 3.20195874260656 (355/113), e_4 = 2.04390537059766 (103993/33102); for k ≥ 2, e_k < 2 + 1.2023 = 3.2023 < e_1.
Hence on 2 ≤ b < q_K the best exponent is μ* = e_1 = −log(22/7 − π)/log 7 = 3.4292883372818…, attained at b = 7:
|π − a/b| > b^{−μ} for all a and all 2 ≤ b < q_K **iff** μ > μ*.

## 4. B_cf and coverage

The analytic proof (other lanes) handles b ≥ B_cf; this lane covers 2 ≤ b < q_K. Coverage needs q_K ≥ B_cf (then every
b < B_cf lies in some [q_k, q_{k+1}) with k ≤ K−1, all checked):

* B_cf = e^{2.82·10⁶} (the brief's value; = 10^{1 224 710.4}): covered by the brief's run, log q_K = 3 049 842.2 >
  2 820 000 (8.2% margin); largest k with q_k < B_cf is k* = 2 376 172, a_{k*+1} = 5.
* B_cf = e^{2.82·10⁵}: k* = 237 810, a_{k*+1} = 1.
* B_cf = e^{2.82·10⁷} (= 10^{12 247 104}): beyond the brief's prefix (it would need P ≳ 8.15·10⁷ bits). The extension run
  at P = 8.8·10⁷ bits covers it: log q_K = 30 498 472.9 > 28 200 000 (8.2% margin); the largest k with
  q_k < e^{2.82·10⁷} is k* = 23 761 243, a_{k*+1} = 1; the test holds for every k ≤ K−1, so 2 ≤ b < e^{2.82·10⁷} is
  settled.
* Relevance (from `EFFECTIVE.md` §4, read-only): the per-n exponents there are max 6.0486 over n ≥ 10⁶ but 6.0454 at
  n = 10⁷; if B_cf = e^{2.82·10⁷} corresponds to n = 10⁷ as e^{2.82·10⁶} does to n = 10⁶, the extended prefix lets the
  assembly start the analytic range at n ≈ 10⁷ instead of 10⁶ — the orchestrator should check that identification.

## 5. Timing (MacBook, one core, battery)

* P/100 = 88 000 bits: whole script 0.3 s CPU (CF step 0.02–0.05 s for all three methods).
* P/10 = 880 000 bits: 5–7 s CPU (CF: recursive 0.32 s, single-level 0.45 s, plain Euclid 3.6 s).
* P = 8 800 000 bits (`run_P8800000_final.out`): arb.pi 0.50 s; CF recursive 4.4 s (single-level re-check 13.1 s;
  plain Euclid ≈ 6 min extrapolated, not run); certificate 1.2 s; MPFR cross-check 6.5 s; log q_k + all checks 4.7 s;
  whole script 31.4 s CPU (≈ 18 s without the single-level re-check), 0.36 GB RSS.
* P = 88 000 000 bits (`run_P88000000.out`): arb.pi 7.5 s; CF recursive 62.1 s; certificate 15.6 s; MPFR cross-check
  100.5 s; log q_k + all checks 44.8 s; whole script 237.3 s CPU, 2.93 GB RSS. (Single-level method: not run at this
  size — its cost grows ∝ P².)

## 6. For the assembly / Lean plan

* What the assembly may cite: "for all integers a and 2 ≤ b < q_K, |π − a/b| > b^{−μ} for every μ ≥ 3.4560 (indeed every
  μ > 3.42929)", with q_K = 10^{1 324 529.64} (K = 2 570 066) from the brief's run, or q_K = 10^{13 245 318.486}
  (K = 25 697 843) from the extension. It needs only μ₁ ≥ 3.456; it never constrains μ₁ ≈ 6.05.
* Lean (for lane D; not attempted here): Lemmas 1–4 are short and elementary (which of them Mathlib's continued-fraction
  library already provides is for lane D to check). The computational content is (a) the Arb enclosure of π (a trusted
  external computation, or a formally verified π bound), (b) the list a_0..a_K with the certificate of Lemma 2 (exact
  products of ~4.4·10⁶-bit integers — far beyond kernel evaluation; honestly stated as a computational hypothesis with
  `cf_check.py` as evidence), (c) the finite maximum of the ratio. For a μ₁ near 6, (c) needs almost nothing:
  q_k ≥ F_{k+1} ≥ φ^{k−1} and a_{k+1} ≤ max a gives log(a_{k+1}+2)/log q_k ≤ log(max a + 2)/((k−1) log φ), which is
  < μ₁ − 2 = 4.05 for k ≥ 10 when max a ≤ 1.3·10⁷ (brief's prefix: max a = 12 996 958), and for k ≥ 12 when
  max a ≤ 8.8·10⁸ (extension: 878 783 625); k = 1..9 (resp. 1..11) are exact integer checks q_k^{μ₁−2} ≥ a_{k+1}+2
  (q_k ≤ 1.8·10⁶ there; the worst, k = 1: 7^{4.05} ≈ 2.6·10³ ≥ 17).
