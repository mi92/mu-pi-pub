# RESULT — lane G (A-R680): explicit two-sided bounds for log D_n^{(K)} in Lean 4 / Mathlib

**Verdict.** Proved, no `sorry`, axioms `[propext, Classical.choice, Quot.sound]`:
for every K ≥ 1 and every n ≥ 1423·K,
`Vbound n K ≤ log (DmultK K n) ≤ Ubound n K`, with U and V exactly the U(n,K), V(n,K) of the brief, the published estimates
taken as named hypotheses. The square-root sums are also bounded in closed form (Sβ(K), Sα(K) ≤ √(3/2) resp. √(4/3) + 4√K).
Extras: closed-form bounds for B(K), A(K); two-sided bounds for varpiK K for every K ≥ 20; exp forms.

## 0. ALERT — Büthe's (1.6) as printed is false for real x, so (B2) of the brief is false in Lean

Büthe 2018, Thm 2 (1.6) (`../../lit/1511.02032.txt:79`): "x − ϑ(x) ≤ 1.95√x for 1423 ≤ x ≤ 10¹⁹". 1423 and 1427 are
consecutive primes, so ϑ(x) = ϑ(1423) = 1352.8227495… on [1423, 1427), and x − ϑ(x) → 1427 − 1352.8227 = 74.17725 >
1.95·√1427 = 73.66252 as x → 1427⁻. The inequality fails for every x ∈ (1426.471, 1427) (sup of (x − ϑ(x))/√x on [1423, 1427)
is 1.963626). Checked with an exact sieve, sympy `primerange` + `math.fsum`, and mpmath at 40 digits (`checks/check_b2.py`,
`checks/check_b2.out`). Consequently:
* the brief's (B2), `∀ x : ℝ, 1423 ≤ x → x ≤ 10¹⁹ → x − θ x ≤ 1.95 √x`, is a FALSE proposition about Mathlib's
  `Chebyshev.theta`. Any Lean theorem taking it as a hypothesis would be vacuous;
* the brief's packaged (E-dn) "∀ x ≥ 1423 (real): θ x ≥ x − 1.95√x − 1.9667·10⁻⁸x" is false too (x = 1426.9:
  θ = 1352.82 < 1353.24).

True versions, checked by direct computation on [1423, 10⁷]. For x ≥ 10⁷ Büthe's analytic proof covers every real x.
* the **integer form**: m − θ(m) ≤ 1.95√m for every integer 1423 ≤ m. The largest ratio is 1.937833, at m = 1426;
* the real form from 1427: the sup of the ratio is 1.937221 (x → 19373⁻).

1423 is exactly the threshold for integer arguments: the largest integer failure is m = 1422 (1422 − θ(1422) = 76.44 >
73.53), and 1420, 1421 also fail. This suggests that Büthe's direct computation for x < 10⁷ was done at integers. In
that case the integer form is precisely what he verified.

**Decision.** `HypB2` is the integer form. That is enough here, because θ is only evaluated at natural numbers:
`log_PhiK_eq` evaluates it at ⌊βn⌋ and the ψ term is ψ(4n). So the brief's U, V and its threshold 1423·K ≤ n are
unchanged. Real-variable (E-dn) and (Ψ-dn) lemmas are also given, with an extra −1.
**Impact elsewhere.** None on the round's numbers: EFFECTIVE.md §3.2(iii) applies (1.6) only at y ≫ 1427. But the paper or
journal section and lane H should cite (1.6) "for integers x ≥ 1423" or "for real x ≥ 1427". Recommendation: add a footnote.
The other hypotheses were also checked numerically on (11, 10⁷] (`checks/check_hyps.out`):
* B1 holds for real x (sup (x−ψ)/√x = 0.8518, sup (ψ−x)/√x = 0.7102);
* B3 holds (θ(p) < p);
* (1.7) holds (min (p − θ(p))/√p = 0.408).
The conclusion V ≤ log D ≤ U was also checked numerically at 15 points (K = 1…700, n = 1423…10⁶, including n = 1423K), all OK
(`checks/check_UV.out`).

## 1. Files, builds
* `formal/RecMath/RecMath/PiMeasure/Effective/MultBounds.lean` (591 lines, new). Build:
  `cd formal/RecMath && lake build RecMath.PiMeasure.Effective.MultBounds` takes 14 s (wall 19 s). It imports
  `RecMath.PiMeasure.K2H.MultRate`.
* `formal/RecMath/RecMath/PiMeasure/Effective/VarpiBounds.lean` (168 lines, new, optional extra). Build:
  `lake build RecMath.PiMeasure.Effective.VarpiBounds` takes 13 s. It imports `MultRate` only.
* The one permitted edit is in `formal/RecMath/RecMath/PiMeasure/K2H/MultRate.lean`: the word `private` is removed from
  `log_PhiK_eq` (l. 277) and `log_DmultK_eq` (l. 317) and nothing else. The exact diff and sha256 before/after are in LOG.md.
  The helpers those two lemmas use need no change, because a private lemma used only inside a proof is fine.
  `lake build RecMath.PiMeasure.K2H.MultRate` took 21 s, and the axioms of `DmultK_rate`/`varpiK_lower` are unchanged.
  Downstream `K2H/Main.lean` is not rebuilt; it will recompile on its next build, and there is no name clash.
* Both builds have 0 warnings and no `sorry`. `#print axioms` is at the end of each file and gives standard axioms for every
  main statement. The 23 generic helper lemmas are `private`, to avoid clashes in the shared namespace `PiMeasure.Effective`.

## 2. Hypotheses (namespace `PiMeasure.Effective`; θ = `Chebyshev.theta`, ψ = `Chebyshev.psi`)
```lean
def HypB1 : Prop := ∀ x : ℝ, 11 < x → x ≤ 10 ^ 19 → |x - Chebyshev.psi x| ≤ 0.94 * √x          -- Büthe 2018 (1.5)
def HypB2 : Prop :=                                                                              -- Büthe 2018 (1.6), integers
  ∀ m : ℕ, 1423 ≤ m → (m : ℝ) ≤ 10 ^ 19 → (m : ℝ) - Chebyshev.theta m ≤ 1.95 * √(m : ℝ)
def HypB3 : Prop := ∀ x : ℝ, 1 ≤ x → x ≤ 10 ^ 19 → Chebyshev.theta x ≤ x                      -- Büthe (1.7) weak; UNUSED
def HypB4 : Prop := ∀ x : ℝ, 0 ≤ x → Chebyshev.theta x ≤ (1 + 1.93378e-8) * x                -- BKLNW 2021 Cor. 2.1
def HypB5 : Prop := ∀ x : ℝ, 10 ^ 19 < x → (1 - 1.9667e-8) * x < Chebyshev.theta x          -- BKLNW Table 14, 19 log 10
```
B4 and B5 were checked against `../../lit/broadbent2020.txt:199-207` and `:1716-1725`. The upper bound uses B1, B2, B4, B5;
the lower bound uses B2, B4, B5 (no B1). No statement uses B3.

## 3. Packaged estimates
```lean
theorem theta_le_up (hB4 : HypB4) {x : ℝ} (hx : 0 ≤ x) : Chebyshev.theta x ≤ x + 1.93378e-8 * x          -- (E-up)
theorem theta_ge_dn_nat (hB2 : HypB2) (hB5 : HypB5) {m : ℕ} (hm : 1423 ≤ m) :                             -- (E-dn)
    (m : ℝ) - 1.95 * √(m : ℝ) - 1.9667e-8 * m ≤ Chebyshev.theta m
theorem theta_ge_dn (hB2 : HypB2) (hB5 : HypB5) {x : ℝ} (hx : 1423 ≤ x) :                                 -- real, −1
    x - 1 - 1.95 * √x - 1.9667e-8 * x ≤ Chebyshev.theta x
theorem log_le_sqrt_of_ge {x : ℝ} (hx : 10 ^ 19 ≤ x) : Real.log x ≤ 4e-8 * √x
theorem psi_le_up (hB1 : HypB1) (hB4 : HypB4) {x : ℝ} (hx : 11 < x) :                                      -- (Ψ-up)
    Chebyshev.psi x ≤ x + 0.94 * √x + 1e-7 * x
theorem psi_ge_dn_nat (hB2 : HypB2) (hB5 : HypB5) {m : ℕ} (hm : 1423 ≤ m) :                                -- (Ψ-dn)
    (m : ℝ) - 1.95 * √(m : ℝ) - 1.9667e-8 * m ≤ Chebyshev.psi m
theorem psi_ge_dn (hB2 : HypB2) (hB5 : HypB5) {x : ℝ} (hx : 1423 ≤ x) :                                   -- real, −1
    x - 1 - 1.95 * √x - 1.9667e-8 * x ≤ Chebyshev.psi x
```
How (Ψ-up) is proved:
* c_ψ = 10⁻⁷;
* for x ≤ 10¹⁹ it comes from B1;
* for x > 10¹⁹: ψ ≤ θ + 2√x log x (Mathlib `psi_sub_theta_le`), then B4, then 2√x log x ≤ 8·10⁻⁸x. The last step uses
  `log_le_sqrt_of_ge`: log y ≤ y − 1 at y = √x/10⁸, with log 10 < 4 log 2 and Mathlib's `log_two_lt_d9`.

The per-window lemmas are generic, with (E-dn) at the endpoint as a hypothesis:
* `window_lower (hB4) : 0 ≤ β → βn−1 < y → y ≤ βn → 0 ≤ y' → y' ≤ αn → (y − 1.95√y − 1.9667e-8·y ≤ θ y) →
  (β−α)n − 1 − 1.95√n√β − 1.9667e-8·nβ − 1.93378e-8·nα ≤ θ y − θ y'`;
* `window_upper (hB4)`: symmetrically, θ y − θ y' ≤ (β−α)n + 1 + 1.95√n√α + 1.9667e-8·nα + 1.93378e-8·nβ.

## 4. Main theorems
```lean
noncomputable def Bsum (K : ℕ) : ℝ :=   -- B(K) = Σ β_k
  ∑ k ∈ Finset.range K, (3 : ℝ) / (3 * k + 2) + ∑ k ∈ Finset.Ico 1 K, (5 : ℝ) / (5 * k + 1)
noncomputable def Asum (K : ℕ) : ℝ :=   -- A(K) = Σ α_k
  ∑ k ∈ Finset.range K, (4 : ℝ) / (4 * k + 3) + ∑ k ∈ Finset.Ico 1 K, (4 : ℝ) / (4 * k + 1)
noncomputable def SBeta (K : ℕ) : ℝ :=  -- Sβ(K) = Σ √β_k
  ∑ k ∈ Finset.range K, √((3 : ℝ) / (3 * k + 2)) + ∑ k ∈ Finset.Ico 1 K, √((5 : ℝ) / (5 * k + 1))
noncomputable def SAlpha (K : ℕ) : ℝ := -- Sα(K) = Σ √α_k
  ∑ k ∈ Finset.range K, √((4 : ℝ) / (4 * k + 3)) + ∑ k ∈ Finset.Ico 1 K, √((4 : ℝ) / (4 * k + 1))
theorem varpiK_eq_Bsum_sub_Asum (K : ℕ) : varpiK K = Bsum K - Asum K

noncomputable def Ubound (n K : ℕ) : ℝ :=
  (4 - varpiK K) * n + 0.94 * √(4 * n) + 1e-7 * (4 * n) + (2 * K - 1) + 1.95 * √n * SBeta K +
    1.9667e-8 * n * Bsum K + 1.93378e-8 * n * Asum K
noncomputable def Vbound (n K : ℕ) : ℝ :=
  (4 - varpiK K) * n - 1.95 * √(4 * n) - 1.9667e-8 * (4 * n) - (2 * K - 1) -
    1.93378e-8 * n * Bsum K - 1.95 * √n * SAlpha K - 1.9667e-8 * n * Asum K

theorem log_DmultK_le (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (K n : ℕ) (hK : 1 ≤ K) (hn : 1423 * K ≤ n) : Real.log (DmultK K n) ≤ Ubound n K
theorem log_DmultK_ge (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (K n : ℕ) (hK : 1 ≤ K) (hn : 1423 * K ≤ n) : Vbound n K ≤ Real.log (DmultK K n)
```
(`2 * K - 1` is real subtraction, and the literals elaborate to 19667e-12 and 193378e-13; both checked with `#print`.)
Shape vs the brief: the brief's hypothesis `4 * K ^ 2 ≤ n` is **dropped**. It is only needed for the removability of the
window primes (`windowPrime_removable`), not for these inequalities, so the theorems are stronger. Callers simply omit that
argument.

**Square-root sums.** Both hold for K ≥ 1:
* `SBeta_le : SBeta K ≤ √(3/2) + 4 * √K`;
* `SAlpha_le : SAlpha K ≤ √(4/3) + 4 * √K`.

The proof rewrites √(a/(ak+b)) = 1/√(k + b/a) and telescopes with 1/√x ≤ 2(√x − √(x−1)) for x ≥ 1.

`Ubound'`, `Vbound'` are U and V with Sβ, Sα replaced by these closed forms. The related theorems are
`Ubound_le_Ubound'`, `Vbound'_le_Vbound`, `log_DmultK_le' : log D ≤ Ubound' n K` and `log_DmultK_ge' : Vbound' n K ≤ log D`
(same hypotheses).

## 5. Extras (beyond the brief, for lane H)
* **B(K), A(K) in closed form.** The brief says norm_num can evaluate them, but that is infeasible for K = 10⁵ (Main.lean)
  or K = 10⁷ (EFFECTIVE.md §3.4). Both hold for K ≥ 1, by telescoping 1/x ≤ log x − log(x−1):
  * `Bsum_le : Bsum K ≤ 3/2 + 2 log K + log (3/2) + log 5`;
  * `Asum_le : Asum K ≤ 4/3 + 2 log K + log (4/3) + log 4`.

  At K = 10⁵ the bounds are 26.54 and 26.03, against true values 24.63 and 24.34: a loss of ≈ 7·10⁻⁸·n in U and V.
  `Bsum_nonneg` and `Asum_nonneg` are also proved.
* **varpiK for every K ≥ 20** (`VarpiBounds.lean`):
  * `varpiK_ge : 0.29395901 − (1/12)/(K + 43/200) − (1/20)/(K − 67/250) ≤ varpiK K`;
  * `varpiK_le : varpiK K ≤ 0.29396128 − (1/12)/(K + 5/24) − (1/20)/(K − 11/40)`;
  * `varpiK_le_const : varpiK K ≤ 0.29396128`.

  At K = 10⁵ this gives 0.29395768 ≤ ϖ ≤ 0.29395995, true 0.29395857. MultRate's `varpiK_lower` gives 0.293957.
  The proof takes 20 head terms by norm_num and telescopes the tails. The upper shifts were verified symbolically and the
  constants in exact rationals.
* **Exp form**, as in `DmultK_rate`:
  * `DmultK_le_exp : (DmultK K n : ℝ) ≤ exp (Ubound n K)`;
  * `exp_le_DmultK : exp (Vbound n K) ≤ DmultK K n`.

## 6. What is NOT proved / caveats
* B1, B2, B4, B5 themselves are hypotheses, not proved in Lean. B2 is the integer form: see §0.
* No final "rate" statement, of the form log D ≤ (4 − ϖ + η)n for n ≥ n₁(η). That is assembly (lane H), done from U and V
  together with `SBeta_le`, `Bsum_le`, `Asum_le`, `varpiK_ge`/`varpiK_le` and bounds on √n/n.
* c_ψ = 10⁻⁷ is not optimised; ≈ 4.8·10⁻⁸ would do. The cost is ≈ 2·10⁻⁷·n of slack in U. The lower bound uses 1.95√(4n),
  as in the brief; B1 would give 0.94√(4n) for 4n ≤ 10¹⁹.
* The B2 misprint (§0) is established numerically; it is not formalised in Lean, because refuting the printed form would
  need an exact upper bound on log(1426#).
