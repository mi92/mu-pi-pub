# A-R680 — The bound μ(π) ≤ 6.0446 made effective (orchestrator write-up, 2026-10-21, 13:30)

Every number marked [exact] was computed by a script in this round (`tools/`, `agents/*/`) in exact, integer or ball
arithmetic with the error accounted for; every estimate marked [lit] is a published explicit theorem quoted from the primary
in `lit/`. Reproduction: §7.

## 0. Results

Let π be approximated by fractions a/b (a ∈ ℤ, b ∈ ℕ, b ≥ 1). The paper `mu_pi/paper/K2H_paper_v4.pdf` (A-R653) proves
μ(π) ≤ 6.0446, i.e. for every μ > 6.0446 there is a b₀(μ) with |π − a/b| > b^{−μ} for all b ≥ b₀(μ) — with no value for b₀.

**Theorem 1 (uniform, effective).** For all integers a and all integers b ≥ 2:
    |π − a/b| > b^{−6.0455}   (phase 4, §9; the first version of this round had 6.0482),   in particular   |π − a/b| > b^{−6.05}.
(Mahler 1953: b^{−42} for all b ≥ 2; the later bounds 8.0161, 7.6063, 7.1032, 7.1019, 6.0446 were all "for b ≥ b₀" without a b₀.)

**Theorem 2 (explicit b₀).** For every μ > 6.04459 there is an explicit b₀(μ), computed by `tools/assemble.py`
(`tools/assemble_final2.log`), with |π − a/b| > b^{−μ} for all a and all b ≥ b₀(μ) (values rounded UP in the last digit):

| μ | b₀(μ) ≤ | | μ | b₀(μ) ≤ |
|---|---|---|---|---|
| ≥ 6.0482 | 2 (Theorem 1) | | 6.0450 | 10^{8.3954·10¹³} |
| 6.0480 | 10^{1.4298·10¹¹} | | 6.0448 | 10^{6.1975·10¹⁴} |
| 6.0470 | 10^{4.0821·10¹¹} | | 6.0447 | 10^{4.2233·10¹⁵} |
| 6.0460 | 10^{2.0540·10¹²} | | 6.04465 | 10^{2.5016·10¹⁶} |
| 6.0455 | 10^{7.6719·10¹²} | | 6.0446 | 10^{4.0137·10¹⁸} (§8) |
|  |  | | 6.04459 | 10^{1.6254·10²⁶} (§8) |

The exponent of the proof tends to the floor 1 + (r + C)/(−log ρ − C) = 6.044588… (r = 10.5403551…, C = 4 − ϖ = 3.7060401…,
ρ = 1458809/10⁹ the certified contour constant; the paper's exact-rate value 6.0445859… uses the saddle value s = 6.5301361…
instead of ρ). The b₀ of the table come from the computed node grid (n ≤ 10³⁸, i.e. log b < 2.82·10³⁸); for larger b the
uniform tail bound of §3.4 (Lean corollary `exponent_of_exp_bounds` with κ_T = 6.044588604) applies for every μ ≥ 6.0445887,
and its threshold lies inside the grid for every μ in the table ("tail OK" in the log) — so there is no gap at any b.

**What is used.** The K2H linear forms and the four explicit ingredients of the paper (|J_n| ≤ 4ρⁿ, integrality,
windows, c_n ≤ 37811ⁿ); an effective per-n form of Hata's lemma (§2); for the multiplier: an exact prime table to 4·10¹¹
and, beyond, the explicit prime-number-theorem estimates of Büthe (2018), Büthe–Johnston (2016/2021), Broadbent–Kadiri–
Lumley–Ng–Wilk (2021) [lit]; for the growth of c_n: the P-recurrence of c_n, proved by a creative-telescoping certificate,
and an explicit two-sided bound valid for every n (§3.1); for 2 ≤ b < 10^{13 245 318}: 25.7 million rigorously certified
partial quotients of π (§3.3). No numerical asymptotics, no limits.

## 1. Where the published proof is ineffective (read from the Lean sources)

`formal/RecMath/RecMath/PiMeasure/`: (a) `K2H/MultRate.lean: DmultK_rate` derives the size of D_n^{(K)} from
`Tendsto (θ x / x) → 1` with no rate — the ONLY use of the prime number theorem; (b) `K2H/Growth.lean: cPS_growth` gets the
lower bound c_n ≥ e^{(r−η)n} from Fekete's lemma (no n₁(η)); (c) `HataLemma.lean: key_bound` hides b₀ in an η → 0 limit,
using the lower bound on |q_n| once, to exclude a/b = p_N/q_N. Explicit for all n ≥ 1 already: `Decay.lean: J534_norm_le`
(|J_n| ≤ 4ρⁿ), `Growth.lean: cPS_le` (c_n ≤ 37811ⁿ), `Integrality.lean: theoremA`, `MultRate.lean: windowPrime_removable`.

## 2. The effective lemma (replaces Hata's lemma; the same argument with the constants kept)

**Lemma E.** Let θ be irrational. For n ≥ 1 let q_n ≠ 0, p_n be integers and E_n, Q⁺_n, Q⁻_n > 0 numbers with
|q_nθ − p_n| ≤ E_n and Q⁻_n ≤ |q_n| ≤ Q⁺_n, (E_n) nonincreasing, (Q⁺_n) nondecreasing, E_n/Q⁻_n → 0. For integers a, b ≥ 1 let
Δ = |θ − a/b| and N₁(b) := min{n : 2bE_n ≤ 1}. Then
    Δ ≥ 1/(2b·Q⁺_{n̂(b)}),   n̂(b) := max({N₁(b)} ∪ {n > N₁(b) : Q⁻_{n−1} ≤ 2b·Q⁺_n·E_{n−1}}).
*Proof.* For n ≥ N₁(b): q_na − p_nb = b(q_nθ − p_n) − q_n(bθ − a). If this integer is ≠ 0 then 1 ≤ bE_n + Q⁺_n bΔ ≤ ½ + Q⁺_n bΔ,
so Δ ≥ 1/(2bQ⁺_n); if it is 0 then a/b = p_n/q_n and Δ ≤ E_n/Q⁻_n. Let n' be the least n ≥ N₁(b) with Δ > E_n/Q⁻_n (exists);
then Δ ≥ 1/(2bQ⁺_{n'}). If n' > N₁(b), the index n'−1 satisfies Δ ≤ E_{n'−1}/Q⁻_{n'−1}, so 1/(2bQ⁺_{n'}) ≤ E_{n'−1}/Q⁻_{n'−1}, i.e.
n' is in the set, n' ≤ n̂(b), and Q⁺ is nondecreasing. ∎  (Lean: `agents/D_lean/`, lane D.)
Asymptotically, with E_n ≈ e^{−τn}, Q⁺_n ≈ e^{σ⁺n}, Q⁻_n ≈ e^{σ⁻n}: exponent 1 + σ⁺/(τ − (σ⁺ − σ⁻)) — slack in the lower
bound of |q_n| is subtracted from τ, so it costs as much as slack in τ. Direct numerical test of the lemma on the exact forms
n ≤ 40 and 7 998 denominators up to 10³⁰: 0 failures (`tools/test_lemmaE.py`, log `tools/test_lemmaE.log`) [exact].

**Reading off the numbers.** ℓ⁺_n = log Q⁺_n, ℓ⁻_n = log Q⁻_n, e_n = log E_n, g_n := ℓ⁻_{n−1} − ℓ⁺_n − e_{n−1},
T_n := min(−e_{n−1}, min_{m≥n} g_m) = the smallest log 2b with n̂(b) ≥ n. On the step n̂(b) = n the bound is
μ_eff(b) = (log 2b + ℓ⁺_n)/log b, decreasing in b; hence
    sup_{b ≥ B} μ_eff(b) = max over the steps reaching b ≥ B of 1 + (log 2 + ℓ⁺_n)/(T_n − log 2),
    b₀(μ) = 1 + max{b : μ_eff(b) ≥ μ}.
`tools/assemble.py` evaluates this on "nodes" (ranges of n carrying one pair of bounds, linear in n within the node; the
sup over a node's steps is attained at its ends, ratio of linear functions) and prints the two tables [exact].

## 3. The explicit sequences for the K2H forms: q_n = D_n^{(K_n)} c_n/2, p_n = −D_n^{(K_n)} u_n, E_n = 4ρⁿ D_n^{(K_n)}
K_n = min(K, ⌊√n/2⌋) windows (all their primes are removable: `windowPrime_removable`, n ≥ 4K²). Writing L_n = log D_n^{(K_n)}:
ℓ⁺_n = L⁺_n + γ⁺_n − log 2, ℓ⁻_n = L⁻_n + γ⁻_n − log 2, e_n = log 4 + n log ρ + L⁺_n, where L⁻ ≤ L ≤ L⁺ and γ⁻ ≤ log c_n ≤ γ⁺.

### 3.1 log c_n  (lane B, `agents/B_recurrence/RESULT.md`, `alln_bounds.out`) [exact]
* c_n satisfies P₀(n)c_n + P₁(n)c_{n+1} + P₂(n)c_{n+2} + P₃(n)c_{n+3} = 0 (order 3, degree 15, `tools/recurrence_c_n.txt`),
  PROVED: Σ_i P_i(n) f(z)^i/z = ∂_z R + nR f′/f with R = (z−1)(z−2)(z²−2z+2)·T(n,z)/(z¹²(z²−2)¹¹), deg_z T = 42, deg_n T = 14
  (`certificate.txt`; verified symbolically by sympy and independently in exact flint arithmetic at 41 values of n,
  `prove_recurrence.py` → PASS); multiplying by fⁿ and taking the residue at 0 gives the recurrence. The characteristic
  polynomial is the paper's cubic 2²⁰λ³ − 39647694848λ² − 115523712λ − 3³5⁵; P₀, P₁, P₂ < 0 < P₃ for n ≥ 0.
* THEOREM C (every n ≥ 1): r·n − ½ log n − 1.6385800231 ≤ log c_n ≤ r·n − ½ log n − 1.6264546152, r = log λ₃ =
  10.5403551116962447518012… (lane B's ball: ± 1.1·10⁻²⁹). Proof: interval induction on ρ_k = c_{k+1}/c_k with the band
  λ₃(1 − 1/(2k) ∓ 1/k²): the induction step is a pair of degree-21 polynomial inequalities in k, certified for all k ≥ 3 by
  positivity of every coefficient after the shift k = 3 + t (exact arithmetic in ℚ(λ₃)); base case from the exact c₃, c₄, c₅; then
  telescoping with log(1−x) ≥ −x − x², log(1−y) ≤ −y and integral comparison. (Part C of `alln_bounds.py`; Part B, with the
  10⁷-enclosures `logc_lo/hi_1e7.npy` of ball radius < 2⁻¹⁰¹, gives the sharper constants 1.6297711476 / 1.6297708725 for n ≥ 10⁷,
  not needed.)
* Used: γ⁺_n = min(r'n, r_hi n − ½ log n − 1.6264546152) with r' = 10.54035511170 (c_n ≤ (P(x)/x⁴)ⁿ at x = 0.391269243,
  `cPS_le`-type bound), γ⁻_n = r_lo n − ½ log n − 1.6385800231 (and the enclosures for n ≤ 10⁷).

### 3.2 L_n = ψ(4n) − Σ_{k<K}[θ(⌊3n/(3k+2)⌋) − θ(⌊4n/(4k+3)⌋)] − Σ_{1≤k<K}[θ(⌊5n/(5k+1)⌋) − θ(⌊4n/(4k+1)⌋)]
(i) n ≤ 10⁷: exact, all admissible windows, prime table to 4·10⁷ (`tools/explore_D.py` [exact]; four values re-derived by lane A
    to 10⁻⁶). Only needed as the previous node of n = 10⁷+1: these b are covered by §3.3.
(ii) 10⁷ < n ≤ 10¹¹ (lane A, `agents/A_sieve/blocks_1e7_1e11.txt`, 921 039 blocks [n_lo, n_hi] of relative width 10⁻⁵, K = 1000):
    with θ, ψ nondecreasing,  L⁺ = ψ(4n_hi) − Σ_k[θ(⌊β_k n_lo⌋) − θ(⌊α_k n_hi⌋)]  and  L⁻ = ψ(4n_lo) − Σ_k[θ(⌊β_k n_hi⌋) − θ(⌊α_k n_lo⌋)]
    bound L_n for every n in the block. Exact prime table to 4·10¹¹ (segmented sieve, `theta_blocks.c`, 443 s CPU in all), sums of
    the libm values of log p taken EXACTLY in 128-bit fixed point, error ≤ N·2⁻⁴⁸ (N = number of terms) plus a margin
    (4B+32)·N·2⁻⁵³ added outward. Checks 28/28 (`CHECKS.md`): π(10^k), k ≤ 11; θ(x), ψ(x) − θ(x) against Dusart's tables
    (40 rows in check 3); exact L_n at four n (to 10⁻⁶; diffs ≤ 3.4·10⁻⁷); numpy re-computation of blocks near 10⁷; containment of exact single-n values in their blocks;
    bit-identical overlap of the 10¹⁰ and 10¹¹ tables; libm log ≤ 1 ulp on 2.8·10⁵ samples. Loss ≈ (4 + Σ_k(α_k + β_k))·10⁻⁵ ≈ 2·10⁻⁴ n
    (blocking) + 2n/(15K) ≈ 1.3·10⁻⁴ n (dropped windows).
(iii) n > 10¹¹ (closed forms, `assemble.py: remainders`): for a window with endpoints y = ⌊β n⌋ > y' = ⌊α n⌋,
    θ(y) ≥ y − 1 − E_dn(y), θ(y') ≤ y' + E_up(y'), so  L_n ≤ U(n) := (4 − ϖ_K)n + ψ_up(4n) + (2K−1) + Σ_k[E_dn(β_k n) + E_up(α_k n)],
    and symmetrically  L_n ≥ V(n) := (4 − ϖ_K)n − ψ_dn(4n) − (2K−1) − Σ_k[E_up(β_k n) + E_dn(α_k n)],  where [lit]
    * y ≤ 10¹⁹: E_dn(y) = 1.95√y, E_up(y) = 0, ψ_up(x) = ψ_dn(x) = 0.94√x — Büthe, Math. Comp. 87 (2018) 1991–2009, Thm 2:
      |x − ψ(x)| ≤ 0.94√x (11 < x ≤ 10¹⁹), x − θ(x) ≤ 1.95√x (1423 ≤ x ≤ 10¹⁹), x − θ(x) > 0.05√x (1 ≤ x ≤ 10¹⁹) [lit/1511.02032.txt:75-81];
      CAVEAT (found by lane G, confirmed by the orchestrator [exact]): (1.6) as printed is false for REAL x just below 1427 (θ is constant on
      [1423, 1427) and (x − θ(x))/√x → 1.9636 as x → 1427⁻); it holds for every INTEGER m ≥ 1423 (max ratio 1.9378 at m = 1426; checked
      directly for m < 10⁷, which is the range Büthe covers "by a direct computation", lit/1511.02032.txt:962; the analytic part covers
      x ≥ 10⁷) and for every real x ≥ 1427. All uses here are at integer arguments (⌊βn⌋, 4n), so nothing changes; the Lean hypothesis
      `HypB2` of lane G is the integer form.
    * 10¹⁹ < y ≤ 1.101·10²⁶: E_dn = E_up = √y log²y/(8π) — Büthe, Math. Comp. 85 (2016) Thm 2 (partial RH) with the verification
      height T = 3·10¹² of Platt–Trudgian 2021: Johnston, Prop. 3.1 and Cor. 3.3 [lit/johnston2021.txt:163-192,534]; log²y ≤ log²(1.5n);
    * y > 1.101·10²⁶: E = ε·y with (m₀, M₀) = (1.1344·10⁻⁹, 1.1199·10⁻⁹) for y > e⁵⁰ and (1.2312·10⁻¹¹, 1.2215·10⁻¹¹) for y > e⁶⁰ —
      Broadbent–Kadiri–Lumley–Ng–Wilk, Math. Comp. 90 (2021), Table 14 ((1 − m₀)x < θ(x) < (1 + M₀)x for x > X) [lit/broadbent2020.txt];
      ψ(x) ≤ θ(x) + 2√x log x (Mathlib `Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log`).
    K = K(n) ≈ c·n^{1/3} is chosen per n among nine candidates (any K is valid); the window-range classification is evaluated for
    both roundings of each threshold and the larger bound kept. Nodes: geometric grid of relative width 10⁻⁵ up to n = 10³⁸ (6.2·10⁶ nodes);
    within a node U(n) ≤ (4 − ϖ_K)n + R(n_hi), V(n) ≥ (4 − ϖ_K)n − R'(n_hi) (R, R' increasing), so the bounds are linear in n.
    Node exponent minus the floor 6.044588 [exact, `assemble_final2.log`]: 3.6·10⁻³ at n = 10¹¹, 1.7·10⁻³ at 10¹², 7.8·10⁻⁴ at 10¹³,
    3.6·10⁻⁴ at 10¹⁴, 7.9·10⁻⁵ at 10¹⁶, 1.7·10⁻⁵ at 10¹⁸, 5·10⁻⁶ at 10²⁰, 2·10⁻⁶ at 10²² (heuristically ≈ 15·n^{−1/3}).

### 3.4 The tail beyond the grid (every n ≥ N_T = 10³⁰; `assemble.py`, "tail" section) [exact + lit]
With K_T = 10⁷ windows every endpoint is ≥ N_T/K_T = 10²³, where the worst relative error of §3.2(iii) is rel_dn = 1.1344·10⁻⁹,
rel_up = 1.1199·10⁻⁹ (the Broadbent row log X = 50; the RH-type error is smaller there). Hence for all n ≥ N_T:
L_n ≤ s₊n with s₊ = 4 − ϖ_{K_T} + 4·rel_up + 2√(4N_T)log(4N_T)/N_T + (2K_T−1)/N_T + rel_dn·Σβ_k + rel_up·Σα_k = (4 − ϖ) + 9.38·10⁻⁸,
L_n ≥ s₋n with s₋ = (4 − ϖ) − 6.72·10⁻⁸; with THEOREM C: |q_n| ≤ e^{(s₊ + r')n}, |q_n| ≥ e^{(s₋ + r − 3.7·10⁻²⁹)n}, |q_nπ − p_n| ≤ e^{−(−log ρ − s₊)n + log 4}.
The Lean theorem `exponent_of_exp_bounds` (§5) then gives, for every μ > κ_T := 1 + σ⁺/(τ − (σ⁺ − σ⁻)) = 6.044588604 and every
b ≥ b_T(μ) := ⌈exp(logCE/(μ − κ_T))⌉ + 1, logCE = 1.4246·10³¹: |π − a/b| > b^{−μ}. For every μ ≥ 6.0445887 the threshold b_T(μ) lies
inside the grid (log b_T ≤ 2.82·10³⁸), so the grid and the tail together cover every b: for b₀(μ) ≤ b < b_T(μ) the node
computation shows μ_eff(b) < μ (that is how b₀(μ) is defined), and for b ≥ b_T(μ) the tail bound applies.

### 3.3 Small b: the continued fraction of π (lane C, `agents/C_cf/CF.md`) [exact]
A rigorous enclosure L < π < U (Arb, 8.8·10⁷ bits; MPFR independently) and the common prefix of the continued fractions of
L and U give a₀, …, a_K, K = 25 697 843, certified from the list alone (cylinder certificate: L, U strictly between p_K/q_K and
(p_K + p_{K−1})/(q_K + q_{K−1})). For q_k ≤ b < q_{k+1}: |π − a/b| ≥ |q_kπ − p_k|/b > 1/(b(q_k + q_{k+1})) ≥ 1/(b(a_{k+1}+2)q_k), hence
|π − a/b| > b^{−μ} once μ ≥ 2 + log(a_{k+1}+2)/log q_k; the maximum of the ratio is log 17/log 7 (k = 1); 2 ≤ b ≤ 6 directly.
Result: for all a and 2 ≤ b < q_K = 10^{13 245 318.49}: |π − a/b| > b^{−μ} for every μ > 3.4293 (sharp, b = 7). (My brief's
"μ = 3 would do" was wrong — 22/7.) The analytic part (§2–3.2) takes over at b ≥ q_K = e^{3.0498·10⁷}, i.e. n̂ ≥ 1.08·10⁷.

## 4. Why not 6.0446 for all b, and why not a sieve to 10¹²
The exact multiplier fluctuates: d_n = L_n/n − (4 − ϖ) reaches +0.0419 (n = 1712), +0.0187 (14311), +0.0058 (117180), +0.0019
(1107624) [exact]; the per-n exponent moves by ≈ 2.14·d_n, so the forms alone give ≥ 6.08 near b ≈ 10^{17 000} — the continued
fraction covers that range. Above n = 1.08·10⁷ the uniform exponent is set by the first n where the published estimates replace
the prime table (6.0482 at n = 10¹¹); a table to 4·10¹² (≈ 75 min CPU) would give ≈ 6.0463, to 4·10¹³ ≈ 6.0454.

## 5. Lean (lane D, DONE 13:50; `agents/D_lean/RESULT.md`)
`formal/RecMath/RecMath/PiMeasure/Effective/HataEffective.lean` (482 lines; builds with `lake build
RecMath.PiMeasure.Effective.HataEffective`; `#print axioms` = propext, Classical.choice, Quot.sound; no sorry). Proved:
* `lemmaE` — Lemma E exactly as in §2 (hypotheses: |q_nθ − p_n| ≤ E_n, 0 < Q⁻_n ≤ |q_n| ≤ Q⁺_n, E antitone, Q⁺ monotone, E_n/Q⁻_n takes
  arbitrarily small values; conclusion 1/(2b·Q⁺_{n̂}) ≤ |θ − a/b| for every upper bound n̂ of S ∪ {N₁}); `lemmaE_core` — the same with
  every hypothesis required only for n ≥ N₁ and no irrationality (decay at one index suffices); the one-index `dichotomy`.
* `measure_of_exp_bounds`, `exponent_of_exp_bounds`, `exponentLE_of_exp_bounds` — the exponent form: from E_n ≤ e^{−τn+c_E},
  Q⁺_n ≤ e^{σ⁺n+c⁺}, Q⁻_n ≥ e^{σ⁻n−c⁻} (n ≥ n₁) the bound |θ − a/b| ≥ e^{−logCE}·b^{−κ}, κ = 1 + σ⁺/(τ − (σ⁺ − σ⁻)), with the explicit
  constant logCE(τ, σ⁺, σ⁻, c_E, c⁺, c⁻, n₁) = κ log 2 + σ⁺(n₁ + 2 + (c_E + c⁺ + c⁻ + σ⁺)/(τ − (σ⁺ − σ⁻))) + c⁺ — i.e. an explicit
  b₀ for every μ > κ, and `ExponentLE θ μ`.
Phase 2 (same day, lanes F and G, both rebuilt by the orchestrator; no sorry, standard axioms):
* `Effective/Recurrence.lean` (lane F, 867 lines): `cPS_rec` — the recurrence P₀(n)c_n + … + P₃(n)c_{n+3} = 0 for every n ≥ 0, proved from
  lane B's certificate as an identity of integer coefficient lists checked by kernel evaluation (`decide +kernel`, no axioms) and the
  power-series step with Mathlib's `PowerSeries.derivative`; exact values `cPS_zero … cPS_five` (c₁ = 7345, c₂ = 197269821, …).
* `Effective/GrowthLower.lean` (lane F, 516 lines): the band induction (THEOREM C's Part C with the dyadic bracket
  Λ_lo = 41573624476644955/2⁴⁰ < λ₃ < Λ_lo + 2⁻⁴⁰, certificate from k = 3) and `cPS_lower : ∀ n ≥ 3, exp(log Λ_lo·n − log n/2 − 3) ≤ c_n`
  (slope r_lo = r − 1.6·10⁻¹⁷; the constant 3 instead of 1.6386 is irrelevant for the rates).
* `Effective/MultBounds.lean` (lane G, 591 lines) and `VarpiBounds.lean`: with the published estimates as named hypotheses `HypB1` (Büthe (1.5)),
  `HypB2` (Büthe (1.6) at INTEGER arguments, see the caveat in §3.2), `HypB4` (Broadbent Cor. 2.1), `HypB5` (Broadbent Table 14, row 19 log 10):
  `log_DmultK_le/ge : Vbound n K ≤ log(DmultK K n) ≤ Ubound n K` for K ≥ 1, n ≥ 1423K, where Ubound/Vbound are the closed forms of §3.2(iii)
  with the uniform error constants 10⁻⁷ (ψ), 1.9667·10⁻⁸, 1.93378·10⁻⁸ (the RH-type bound of Büthe 2016/Johnston is not needed in Lean: Broadbent's
  rows cover y > 10¹⁹ at a cost of ≈ 3·10⁻⁶ in the exponent); closed-form bounds `SBeta_le`, `SAlpha_le` (≤ √(3/2) + 4√K), `Bsum_le`, `Asum_le`.
  One edit of an existing file: `K2H/MultRate.lean`, `log_PhiK_eq` and `log_DmultK_eq` made public (diff in `agents/G_lean_mult/LOG.md`).
Lane H (DONE 16:30, rebuilt by the orchestrator; no sorry, standard axioms): `Effective/Main.lean` (873 lines) — the effective theorem
assembled from the modules above with the K2H forms q_n = D_n^{(K)}c_n/2 (`exists_forms`): `pi_effective (hB1 hB2 hB4 hB5) (K n₁)
(hK : 1 ≤ K) (hK9 : K ≤ 10⁹) (h1 : 4K² ≤ n₁) (h2 : 1423K ≤ n₁) : ∀ μ > kappaE τ σ⁺ σ⁻, ∀ b ≥ ⌈exp(logCE …/(μ − kappaE …))⌉ + 1, ∀ a,
b^{−μ} < |π − a/b|` with τ = 6.530134 − s₊(K,n₁), σ⁺ = s₊ + 10.540357, σ⁻ = s₋ + log Λ_lo − (3 + log 2 + ½ log n₁)/n₁ (s± the closed forms
of lane G with the sublinear terms taken at n₁); numeric instances at K = 256, n₁ = 10¹¹: `pi_effective_explicit : ∀ μ > 6.0481, ∀ b ≥
⌈exp(1.424733·10¹²/(μ − 6.0481))⌉ + 1, …`, `pi_effective_6_05_pow10 : ∀ b ≥ 10^{3.26·10¹⁴}, |π − a/b| > b^{−6.05}`, `pi_effective_6_1_pow10 :
∀ b ≥ 10^{1.195·10¹³}, … > b^{−6.1}`, `pi_measure_6_0481 : e^{−1.424733·10¹²}·b^{−6.0481} ≤ |π − a/b|` for all b ≥ 1. `RecMath.lean` now imports
the six Effective modules. Lane H continuation (DONE 16:03; rebuilt by the orchestrator: `lake build RecMath` 8523 jobs, standalone `mu_pi/lean` 8504 jobs; no sorry,
standard axioms): `Effective/HataEffectiveSharp.lean` (192 lines) — the sharpened exponent form `measure_of_exp_bounds_sharp`,
`exponent_of_exp_bounds_sharp` (constant logCESharp without the σ⁺n₁ term, valid for log 2b ≥ τn₁ − c_E); `Effective/MainClosed.lean`
(1192 lines, generated by `agents/H_lean_main/checks/gen_mainclosed.py`) — `cPS_upper : c_n ≤ Λ_hiⁿ` (n ≥ 3), `rho_le_sharp : ρ ≤
e^{−6.5301349}`, `varpiK_ge_sharp` (K ≥ 20), `exists_forms_closed` (τ = 6.5301349 − s₊, σ⁺ = s₊ + log Λ_hi), and the CLOSED FORM
`pi_effective_closed (hB1 hB2 hB4 hB5) (μ) (hμ : 6.04459707 < μ) : ∀ b ≥ ⌈exp(1.4246398·10³¹/(μ − 6.04459707))⌉₊ + 1, ∀ a, b^{−μ} <
|π − a/b|` (instance K = 2¹⁹, n₁ = 10³⁰; κ₀ = 6.04459707 is 8.5·10⁻⁶ above the floor of §4 because Lean uses Broadbent's row 19 log 10
and c_ψ = 10⁻⁷ at every endpoint beyond 10¹⁹ instead of the finer rows of §3.2(iii)); `pi_effective_6_0446` (μ = 6.0446); the chain
`pi_effective_range_rX` / `_rX_pow10` (sharpened form, threshold b ≥ ⌈e^{2.82409618·n₁}⌉ + 1 resp. a power of ten above it): (K, n₁) =
(20, 10⁷): b ≥ 10^{12268013} → exponent 6.1320388; (25, 10⁸): 10^{122680113} → 6.0812937; (55, 10⁹): 10^{1226801122} → 6.0611565;
(118, 10¹⁰): 10^{12268011209} → 6.0521393; (253, 10¹¹): 10^{122680112078} → 6.0480524; (2¹⁹, 10³⁰): 10^{1226801120764552562988705473503}
→ 6.04459708; corollaries `pi_effective_6_0482_from` (b ≥ 10^{122680112078}: the paper's 6.0482) and `pi_effective_6_0446_from`.
`RecMath.lean` imports all eight Effective modules (4881 lines in all).
Hence Theorem 2 (§0) is machine-checked in the closed form with the constants (6.04459707, 1.4246398·10³¹) — the paper's Theorem E2 now
states exactly these — and Theorem 1 is machine-checked for b ≥ 10^{122 680 112 078}. Still outside Lean: the finite tables (prime table
to 4·10¹¹, continued fraction) and the assembly, hence Theorem 1 for smaller b (Lean gives only the chain's weaker exponents between
10^{1.2·10⁷} and 10^{1.2·10¹¹} and nothing below 10^{12268013}; the forms alone are useless for small b: even at b = 2 the first usable
index is n̂ ≈ 7, exponent above 100), the mid-range b₀ values of §0 and the finer floor 6.0445887 of §3.4.

## 6. Trust base and residual risks
Lemma E (elementary; tested numerically; proved in Lean, §5). Published estimates: Büthe 2018 Thm 2, Büthe 2016 Thm 2 + Johnston
2021 Cor. 3.3, Broadbent et al. 2021 Table 14 / Cor. 2.1 (quoted from the primaries in `lit/`). Computations: lane A (C, exact
integer sums, 28 checks), lane B (sympy + flint certificate check; arb), lane C (Arb/MPFR enclosures, self-certifying list),
`tools/assemble.py` (numpy; the node bookkeeping is the one place where an orchestrator error would not be caught by a lane —
it was checked against the direct definition on the small-n forms, `tools/test_lemmaE.py`). Floating point in `assemble.py`
is double precision on quantities of size ≤ 10³⁹ with relative effects ≤ 10⁻¹³ in the rates; the printed thresholds are rounded
outward only to 5 significant digits — read b₀ as "10^{…} (rounded up)". The exact L_n for n ≤ 10⁷ come from one numpy program
(four values independently confirmed) and only enter the previous-node term at n = 10⁷ + 1. The writer lane's audit of this
document (`agents/E_writer/LOG.md`, items D1–D11) found the floor misprinted as 6.044586 (now 6.044588), display roundings, and the
missing tail beyond the grid (now §3.4); all corrected here on 2026-10-21 14:05.

## 7. Reproduction (all from this directory; total ≈ 15 min CPU)
`python3 tools/explore_D.py 10000000` (3 min; writes logD_10000000.npy; a compressed copy is `tools/data/logD_10000000.npz`) ·
lane A: compile line in `agents/A_sieve/LOG.md` (clang -O3 …), runs 50 s + 7 min · lane B: `python3 find_certificate.py && python3
prove_recurrence.py && python3 enclosures.py && python3 alln_bounds.py` (2 min) · lane C: `python3 cf_check.py --prec 88000000 --mpfr`
(4 min) · `python3 tools/assemble.py --logD tools/data/logD_10000000.npz --logc-lo agents/B_recurrence/logc_lo_1e7.npy --logc-hi
agents/B_recurrence/logc_hi_1e7.npy --blocks agents/A_sieve/blocks_1e7_1e11.txt --Bcf 3.0498e7 --nmax-analytic 1e38` (2 min;
output `tools/assemble_final2.log`). Lean: `cd formal/RecMath && lake build RecMath.PiMeasure.Effective.HataEffective`.

## 8. Phase 3 (2026-10-21 evening): the assembly repeated independently in ball arithmetic [exact]
`tools/verify_assembly.py` (python-flint/Arb, 256 bits; logs `tools/verify/verify_e1.log`, `verify_table.log`) re-derives the results of §0
from Lemma E without reusing `assemble.py`: sequences from n = 10⁷ on, exact monotone envelopes, the Lean-proved growth bounds, the monotone
envelope sup_{y'≤y} E(y') of the published error terms, and the certificate n̂(b) = n ⇒ log 2b ≥ min(−e_{n−1}, g_n) ⇒ μ_eff(b) ≤ M_n (max of two
ratios of piecewise affine functions per node); every comparison certified for all members of the balls. Results: for q_K ≤ b < 10^{122680112078},
max M_n = 6.048178983 ± 5.7·10⁻¹¹ at n = 10¹¹ + 1 (n* = 10 801 080) — Theorem 1 CONFIRMED (certified ≤ 6.0482; Lean covers larger b, the
continued fraction smaller b); κ_T = 6.04458858 ± 3·10⁻⁹, Λ_T = 1.4246395·10³¹ confirmed; Table of §0 confirmed row by row to 5 digits
(1.42971e11, 4.08197e11, 2.05394e12, 7.67182e12, 8.39527e13, 6.19742e14, 4.22316e15, 2.50153e16, 1.83246e17 in log₁₀) with two changes:
6.0446 → 10^{4.0137·10¹⁸} (the per-n certificate is sharper than the node-step bound) and 6.04459 → 10^{1.6254·10²⁶} (the assembly's value
1.5816·10²⁶ rests on a non-rigorous step, (a) below). Two rigor gaps of `assemble.py`, both without effect on any other printed number:
(a) its node remainders R, R' are evaluated at n_hi with the range classification of n_hi, but Broadbent's row log X₀ = 60 (used for y > e⁶⁰)
is 92 times smaller than row 50, so the bound is not monotone in n at endpoints crossing e⁶⁰ — nodes with n > 7·10²⁵, exponent effect < 2·10⁻⁸;
(b) block 0 ([10⁷, 10⁷+99]) is dropped (`b[0] > N_I`), so the 99 values 10⁷ < n < 10⁷+100 carry no node and the "previous node" of the first
kept block uses L_{10⁷} — affects only b < q_K. A bug in the FIRST version of `verify_assembly.py` (Johnston threshold typed as 1.101·10²³,
valid but weaker; log kept as `verify_table_Y2bug.log`) was found by this comparison and fixed before the final run. Runtime: 100 s (e1 mode,
N_A = 1.2·10¹¹) + 352 s (table mode, N_A = 10³⁷, 1 061 188 analytic nodes).

## 9. Phase 4 (2026-10-21 22:00 – 22 Oct 00:30): the uniform exponent improved to 6.0455 [exact + lit + Lean]
**Result.** For all a and all b ≥ 2: |π − a/b| > b^{−6.0455} (Theorem 1 of §0 improved from 6.0482). Certified supremum of the exponent of the
forms over the computational range: 6.045435237 ± 10⁻¹⁰, at n = 42 140 967 (`tools/verify/verify4_e1.log`). b₀(6.045) ≤ 10^{1.3636·10¹¹}
(was 10^{8.4·10¹³}); the rows ≤ 6.0448 of the b₀ table are unchanged (`verify4_table.log`).

**Why 6.0482 was what it was, and what moved.** The exponent of a step n of Lemma E is ≈ floor + 2.12·d_n + (losses), where d_n = L_n/n − (4 − ϖ)
is the actual fluctuation of the multiplier (it decays roughly like n^{−1/2}: ≈ 4·10⁻⁴ near 10⁷, ≈ 10⁻⁴ near 10⁸, ≈ 10⁻⁵ at 10¹⁰) and the losses
were: the block width w (the block bound L⁺ exceeds L_n by up to ≈ 36·w·n, entering ℓ⁺ and, through g, T: ≈ +7·10⁻⁴ in the exponent at w = 10⁻⁵),
the dropped windows beyond K (2n/(15K): +2.8·10⁻⁴ at K = 1000), and the hand-over to the closed forms at n = 10¹¹, where Büthe's √-terms at 2K−1
endpoints cost ≈ 1.4·10⁻³·n (+3.6·10⁻³: this set 6.0482). Four changes, all reusing the 4·10¹¹ prime table:
1. **Finer blocks, more windows** (`tools/blocks2/theta_blocks2.c`, from lane A's program; parameters NLO, w = WNUM/WDEN − 1, Kmax; per-block
   K_j = min(Kmax, ⌊√n_lo/2⌋)): [10⁷, 10⁸) w = 10⁻⁶ (2 302 587 blocks, K_j from 1581), [10⁸, 10¹¹] w = 2·10⁻⁶ (3 453 882 blocks, K_j = 5000 … 10⁴).
   Regression: bit-identical with lane A's file on 69 315 common blocks; the single-n evaluations and the 18 BLOCKCHECKs identical.
2. **Hybrid range 10¹¹ < n ≤ 10¹⁴** (w = 3·10⁻⁶, 2 302 589 blocks, K_j = 10⁴): a window k is taken from the table iff its largest query
   ⌊β_k n_hi⌋ ≤ X = 4·10¹¹ (i.e. k ≥ k₀(j), k₀ ≤ 250), ψ(4n) iff 4n_hi ≤ X; the file stores the exact partial sums over the included terms and
   k₀, and `verify_assembly.py` adds the analytic bounds for the excluded terms (all arguments < 10¹⁹: only Büthe's 1.95√y and 0.94√x enter;
   relative error ≈ 2.2·10⁻⁵, independent of n as long as k₀ < K_j). Checked against a brute-force sieve on 15 blocks of a small hybrid run
   (`check_hybrid_bruteforce.py`, 0 mismatches). A 128-bit overflow in the block-boundary recurrence for n > 1.8·10¹³ (new parameter range) was
   found by the "Jcap" abort and fixed (56 fractional bits; regression re-checked). CPU: 168 + 1261 + 2165 s.
3. **Continued fraction to 2.6·10⁸ bits** (`tools/cf_ext/run_P260000000.out`, lane C's `cf_check.py`): K = 75 928 239 certified partial
   quotients, log q_K = 90 109 131.406349 ± 1.2·10⁻¹³ (q_K = 10^{39 133 898.54}), certificate and MPFR cross-check pass, the test for μ₁ = 6.045
   holds for all 75 928 238 indices, max ratio still log 17/log 7 at k = 1; 885 s, 8.2 GB. Hence n* = 31 907 390 (was 10 801 080), past the worst
   fluctuation of the blocks at n ≈ 1.7·10⁷ (M = 6.0469 there, now covered by the continued fraction).
4. **Lean ladder r12–r16** (`tools/lean_ladder/gen_mainclosed2.py` = lane H's generator with five more instances; K chosen by `scan_K.out`):
   6.04618879 for b ≥ 10^{1 226 801 120 766}, 6.04533032 (10^{1.2268·10¹³}), 6.04493479 (10^{122 680 112 076 457}), 6.04475228 (10^{1.2268·10¹⁵}),
   6.04466801 (10^{1.2268·10¹⁶}); corollary `pi_effective_6_0455_from` (b ≥ 10^{122 680 112 076 457}). `lake build` OK, 57 #print axioms all
   standard, no sorry; MainClosed.lean 1 589 lines, Effective/ 5 274 lines in all. The formal anchor for Theorem 1 is now the instance (2784, 10¹⁴).

**Assembly (ball arithmetic, `tools/verify_assembly.py` v2).** 8 059 058 blocks + analytic grid from 10¹⁴ (to 1.2·10¹⁴ for Theorem 1, to 10³⁷ for
the table); sequences from n = 10⁷; the certificate of §8 with the Lean anchor B_L = 10^{122 680 112 076 457}: nodes with
min(−e_{n−1}, g_n) ≥ log 2B_L excluded. Per-decade node bounds (n ≥ n*): 6.04488 (10⁸), 6.04487 (10⁹), 6.04489 (10¹⁰), 6.04490 (10¹¹), 6.04495
(10¹²), 6.04489 (10¹³), 6.04486 (10¹⁴); the maximum 6.045435 sits at n = 4.2·10⁷, i.e. it is the multiplier's own fluctuation just above n*.
Run times 745 s (e1) and 843 s (table). The tail constants are unchanged (κ_T = 6.04458858 ± 3·10⁻⁹, Λ_T = 1.4246395·10³¹).
**Honest trust statement:** the new tables were assembled by the ball-arithmetic program only; the double-precision `assemble.py` cannot read
the new format. Its logic was cross-validated against the ball program on the coarse tables (both 6.048179). The block program itself has the
regression and the brute-force checks above.

**Theorem 1 (6.0455), trust base:** b < q_K = 10^{39 133 898}: continued fraction (self-certifying); q_K ≤ b < 10^{122 680 112 076 457}: Lemma E (Lean)
+ growth bounds (Lean) + Büthe 2018 (1.5), (1.6 at integers) + prime table/block tables (C, checks above) + ball-arithmetic assembly;
b ≥ 10^{122 680 112 076 457}: Lean (`pi_effective_6_0455_from`, under HypB1/B2/B4/B5).

**What would move it further.** The exponent is now set by d_n just above n*: doubling the continued fraction (5.2·10⁸ bits, 16 GB, 35 min) → n* ≈
6.4·10⁷ → ≈ 6.0453; 10⁹ bits (33 GB) → ≈ 6.0452 [both corrected 2026-11-22, were 6.0451 and 6.0450: `../CHANGELOG.md`]. 6.0446 for ALL b is out of reach (it would suffice to certify the continued fraction up to denominators of size 10^(4.0137·10¹⁸), the entry b₀(6.0446) of the table, that is n* ≈ 3·10¹⁸) [corrected 2026-11-27: this said "n* ≈ 10¹⁰ would be needed"; the paper has had the right statement since 2026-11-20]. The b₀ rows ≤ 6.0448 are set by the
closed forms beyond 10¹⁴; a hybrid range to 10¹⁵ (needs K_j ≈ 10⁵, 10× the queries) would lower b₀(6.0448) somewhat, b₀(6.0446) not at all.
The block tables (650 MB) are not in the repository; `theta_blocks2.c` regenerates them in one hour (commands in `tools/blocks2/report_R*.txt` headers).

**Checks added 22 Oct 01:00 (both pass; `tools/blocks2/check_*.{py,out}`).** (a) Thirteen sample blocks of the production tables R1 and R2
(K_j = 1581 … 6046, three n each) are enclosed by their printed Lplus/Lminus according to an independent numpy sieve to 6·10⁸ (39/39; slacks
symmetric at n_lo/n_hi as expected from the block construction). (b) The verifier's hybrid node bounds (A_up + B_up n ≥ L_n ≥ A_lo + B_lo n,
dumped with `--dump-nodes`) enclose the true log D_n^{(30)} from an independent sieve on a small hybrid configuration (X = 4·10⁷, n ∈ [10⁷, 10⁸],
blocks with k₀ = (1,0), (1,1), (2,1), (2,2) and analytic ψ; 39/39). With these, every computational step of Theorem 1 is either repeated
independently or checked against a brute-force oracle on samples; what remains is trust in the four refereed estimates, the prime table's
own 28 checks and the one-ulp (in fact four-ulp average) premise on the library logarithm.

**Added 27 Nov 2026: the logarithms are no longer a premise.** With the check of `tools/blocks2/certificate/` the generator proves
|x − log p| ≤ 2⁻⁴⁸ for every library value x before it is added (31 183 452 972 values in the three runs; an integer estimate of 2⁵³ log p
from MPFR-certified anchors, MPFR itself where that does not decide, which did not occur), and the three tables come out identical to those
of 21/22 Oct, row for row. An independent pass over all 15 581 005 661 primes below the sieve end with Arb finds 0.500121 units in the last
place as the largest error (`tools/blocks2/certificate/checks/`). The sampled test of §3 (2.8·10⁵ values) is superseded by this.
