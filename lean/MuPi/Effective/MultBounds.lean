import MuPi.K2H.MultRate

/-!
# Explicit two-sided bounds for `log (DmultK K n)` (round A-R680, lane G)

The only ineffective step of the K2H multiplier estimate is `PiMeasure.DmultK_rate`
(`K2H/MultRate.lean`), which uses `θ(x)/x → 1` without a rate.  Here it is replaced by explicit
bounds, valid for every `K ≥ 1` and every `n ≥ 1423 K`, derived from published explicit prime
estimates which are taken as *named hypotheses* (they are theorems in the literature, not in
Mathlib):

* `HypB1` — Büthe, Math. Comp. 87 (2018), Thm 2 (1.5): `|x - ψ x| ≤ 0.94 √x` for `11 < x ≤ 10¹⁹`;
* `HypB2` — Büthe 2018 (1.6) **at integer arguments**: `m - θ m ≤ 1.95 √m` for integers
  `1423 ≤ m ≤ 10¹⁹` (the printed real-variable form is false for `x ∈ (1426.47, 1427)`,
  see `HypB2`);
* `HypB3` — Büthe 2018 (1.7), weak form: `θ x ≤ x` for `1 ≤ x ≤ 10¹⁹` (stated, not needed);
* `HypB4` — Broadbent–Kadiri–Lumley–Ng–Wilk, Math. Comp. 90 (2021), Cor. 2.1:
  `θ x ≤ (1 + 1.93378·10⁻⁸) x` for `x ≥ 0`;
* `HypB5` — Broadbent et al. 2021, Table 14, row `log X = 19 log 10`:
  `(1 - 1.9667·10⁻⁸) x < θ x` for `x > 10¹⁹`.

Packaged estimates (valid for all large `x`):
* `theta_le_up`  (E-up): `θ x ≤ x + 1.93378·10⁻⁸ x` for `x ≥ 0`;
* `theta_ge_dn_nat` (E-dn): `m - 1.95 √m - 1.9667·10⁻⁸ m ≤ θ m` for integers `m ≥ 1423`
  (`theta_ge_dn`: for real `x ≥ 1423` with an extra `- 1`);
* `psi_le_up`    (Ψ-up): `ψ x ≤ x + 0.94 √x + 10⁻⁷ x` for `x > 11`
  (for `x > 10¹⁹` via Mathlib's `ψ x - θ x ≤ 2 √x log x` and `log x ≤ 4·10⁻⁸ √x`);
* `psi_ge_dn_nat` (Ψ-dn): `m - 1.95 √m - 1.9667·10⁻⁸ m ≤ θ m ≤ ψ m` for integers `m ≥ 1423`
  (`psi_ge_dn`: real `x ≥ 1423`, extra `- 1`).

Main results (`Ubound`, `Vbound` are the explicit `U(n,K)`, `V(n,K)` of the brief):
* `log_DmultK_le` : `log (DmultK K n) ≤ Ubound n K`;
* `log_DmultK_ge` : `Vbound n K ≤ log (DmultK K n)`;
* `SBeta_le`, `SAlpha_le` : `Sβ(K) ≤ √(3/2) + 4 √K`, `Sα(K) ≤ √(4/3) + 4 √K`, and the corollaries
  `log_DmultK_le'`, `log_DmultK_ge'` with these square-root sums replaced by the closed forms;
* `Bsum_le`, `Asum_le` : `B(K) ≤ 3/2 + 2 log K + log (3/2) + log 5`,
  `A(K) ≤ 4/3 + 2 log K + log (4/3) + log 4` (for large concrete `K`, where `norm_num` cannot sum).

`HypB3` is stated for completeness but not used (`HypB4` covers `x ≤ 10¹⁹` too); the lower bound
does not use `HypB1`.  The hypothesis `4 K² ≤ n` of the brief (removability of the window primes)
is not needed for these inequalities.
-/

open Real

namespace PiMeasure.Effective

/-! ## The published estimates, as named hypotheses -/

/-- (B1) Büthe, Math. Comp. 87 (2018), Theorem 2, (1.5). -/
def HypB1 : Prop := ∀ x : ℝ, 11 < x → x ≤ 10 ^ 19 → |x - Chebyshev.psi x| ≤ 0.94 * √x

/-- (B2) Büthe, Math. Comp. 87 (2018), Theorem 2, (1.6), **at integer arguments**:
`m - θ m ≤ 1.95 √m` for all integers `1423 ≤ m ≤ 10¹⁹`.

The printed real-variable form `∀ x : ℝ, 1423 ≤ x → x ≤ 10¹⁹ → x - θ x ≤ 1.95 √x` is FALSE:
`1423 < 1427` are consecutive primes, `θ x = θ 1423 = 1352.82274…` on `[1423, 1427)`, and
`x - θ x → 74.17725… > 1.95 √1427 = 73.66252…` as `x → 1427⁻` (it fails for `x ∈ (1426.47, 1427)`).
Taking it as a hypothesis would make every statement below vacuous.  The integer form holds on
`[1423, 10⁷]` by direct computation (largest ratio `(m - θ m)/√m = 1.937833`, at `m = 1426`), and
for `x ≥ 10⁷` Büthe's analytic proof applies to every real `x`.  Only the integer form is needed:
`θ` is evaluated at natural numbers only (`log_PhiK_eq`, `ψ(4n)`). -/
def HypB2 : Prop :=
  ∀ m : ℕ, 1423 ≤ m → (m : ℝ) ≤ 10 ^ 19 → (m : ℝ) - Chebyshev.theta m ≤ 1.95 * √(m : ℝ)

/-- (B3) Büthe, Math. Comp. 87 (2018), Theorem 2, (1.7), weak form (not needed below). -/
def HypB3 : Prop := ∀ x : ℝ, 1 ≤ x → x ≤ 10 ^ 19 → Chebyshev.theta x ≤ x

/-- (B4) Broadbent–Kadiri–Lumley–Ng–Wilk, Math. Comp. 90 (2021), Corollary 2.1. -/
def HypB4 : Prop := ∀ x : ℝ, 0 ≤ x → Chebyshev.theta x ≤ (1 + 1.93378e-8) * x

/-- (B5) Broadbent–Kadiri–Lumley–Ng–Wilk 2021, Table 14, row `log X₀ = 19 log 10`
(`m₀ = 1.9667·10⁻⁸`). -/
def HypB5 : Prop := ∀ x : ℝ, 10 ^ 19 < x → (1 - 1.9667e-8) * x < Chebyshev.theta x

/-! ## Packaged estimates for `θ` and `ψ` -/

/-- (E-up) `θ x ≤ x + 1.93378·10⁻⁸ x` for all `x ≥ 0`. -/
theorem theta_le_up (hB4 : HypB4) {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.theta x ≤ x + 1.93378e-8 * x := by
  have := hB4 x hx
  linarith

/-- (E-dn) at integers: `θ m ≥ m - 1.95 √m - 1.9667·10⁻⁸ m` for all integers `m ≥ 1423`. -/
theorem theta_ge_dn_nat (hB2 : HypB2) (hB5 : HypB5) {m : ℕ} (hm : 1423 ≤ m) :
    (m : ℝ) - 1.95 * √(m : ℝ) - 1.9667e-8 * m ≤ Chebyshev.theta m := by
  have hs : 0 ≤ √(m : ℝ) := Real.sqrt_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rcases le_or_gt (m : ℝ) (10 ^ 19) with h | h
  · have := hB2 m hm h
    linarith
  · have := hB5 m h
    linarith

/-- (E-dn) for real `x ≥ 1423`, losing one unit to `⌊x⌋`: `θ x ≥ x - 1 - 1.95 √x - 1.9667·10⁻⁸ x`.
(Without the `- 1` the statement is false for `x ∈ (1426.47, 1427)`, see `HypB2`.) -/
theorem theta_ge_dn (hB2 : HypB2) (hB5 : HypB5) {x : ℝ} (hx : 1423 ≤ x) :
    x - 1 - 1.95 * √x - 1.9667e-8 * x ≤ Chebyshev.theta x := by
  have hx0 : 0 ≤ x := by linarith
  have hfl : 1423 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h := theta_ge_dn_nat hB2 hB5 hfl
  rw [Chebyshev.theta_eq_theta_coe_floor x]
  have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have h2 : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
  have h3 : √(⌊x⌋₊ : ℝ) ≤ √x := Real.sqrt_le_sqrt h1
  linarith

/-- `log x ≤ 4·10⁻⁸ √x` for `x ≥ 10¹⁹` (elementary: `log y ≤ y - 1` at `y = √x / 10⁸`). -/
theorem log_le_sqrt_of_ge {x : ℝ} (hx : 10 ^ 19 ≤ x) : Real.log x ≤ 4e-8 * √x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hs0 : 0 < √x := Real.sqrt_pos.mpr hx0
  -- `√x ≥ 3·10⁹`
  have hs3 : (3e9 : ℝ) ≤ √x := by
    have h := Real.sqrt_le_sqrt (show ((3e9 : ℝ)) ^ 2 ≤ x by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  -- `log x = 2 log √x`
  have hlog : Real.log x = 2 * Real.log √x := by
    rw [Real.log_sqrt hx0.le]
    ring
  -- `log √x ≤ √x/10⁸ - 1 + log 10⁸`
  have h1 : Real.log (√x / 10 ^ 8) ≤ √x / 10 ^ 8 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hs0.ne' (by norm_num)] at h1
  -- `log 10⁸ = 8 log 10 < 8 · 4 log 2 < 22.2`
  have h10 : Real.log (10 ^ 8 : ℝ) = 8 * Real.log 10 := by
    rw [Real.log_pow]
    norm_num
  have h16 : Real.log (10 : ℝ) < 4 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hl2 := Real.log_two_lt_d9
  rw [h10] at h1
  rw [hlog]
  nlinarith

/-- (Ψ-up) `ψ x ≤ x + 0.94 √x + 10⁻⁷ x` for all `x > 11`. -/
theorem psi_le_up (hB1 : HypB1) (hB4 : HypB4) {x : ℝ} (hx : 11 < x) :
    Chebyshev.psi x ≤ x + 0.94 * √x + 1e-7 * x := by
  have hs : 0 ≤ √x := Real.sqrt_nonneg x
  rcases le_or_gt x (10 ^ 19) with h | h
  · have h1 := (abs_le.mp (hB1 x hx h)).1
    linarith
  · have h1 := Chebyshev.psi_sub_theta_le (x := x) (by linarith)
    have h2 := hB4 x (by linarith)
    have h3 := log_le_sqrt_of_ge h.le
    have hsq : √x * √x = x := Real.mul_self_sqrt (by linarith)
    have h4 : 2 * √x * Real.log x ≤ 8e-8 * x := by
      calc 2 * √x * Real.log x ≤ 2 * √x * (4e-8 * √x) := by gcongr
        _ = 8e-8 * (√x * √x) := by ring
        _ = 8e-8 * x := by rw [hsq]
    linarith

/-- (Ψ-dn) at integers: `ψ m ≥ θ m ≥ m - 1.95 √m - 1.9667·10⁻⁸ m` for all integers `m ≥ 1423`. -/
theorem psi_ge_dn_nat (hB2 : HypB2) (hB5 : HypB5) {m : ℕ} (hm : 1423 ≤ m) :
    (m : ℝ) - 1.95 * √(m : ℝ) - 1.9667e-8 * m ≤ Chebyshev.psi m :=
  (theta_ge_dn_nat hB2 hB5 hm).trans (Chebyshev.theta_le_psi _)

/-- (Ψ-dn) for real `x ≥ 1423`: `ψ x ≥ θ x ≥ x - 1 - 1.95 √x - 1.9667·10⁻⁸ x`. -/
theorem psi_ge_dn (hB2 : HypB2) (hB5 : HypB5) {x : ℝ} (hx : 1423 ≤ x) :
    x - 1 - 1.95 * √x - 1.9667e-8 * x ≤ Chebyshev.psi x :=
  (theta_ge_dn hB2 hB5 hx).trans (Chebyshev.theta_le_psi x)

/-! ## One window -/

/-- `⌊m/d⌋ > m/d - 1` (natural-number division). -/
private lemma natDiv_gt (m d : ℕ) : (m : ℝ) / d - 1 < ((m / d : ℕ) : ℝ) := by
  have h : ⌊(m : ℝ) / d⌋₊ = m / d := Nat.floor_div_eq_div m d
  rw [← h]
  linarith [Nat.lt_floor_add_one ((m : ℝ) / d)]

/-- One window, lower bound for `θ(⌊βn⌋) - θ(⌊αn⌋)` (used for the upper bound of `log D`):
if `βn - 1 < y ≤ βn`, `0 ≤ y' ≤ αn` and (E-dn) holds at `y`, then
`θ y - θ y' ≥ (β - α) n - 1 - 1.95 √n √β - 1.9667·10⁻⁸ n β - 1.93378·10⁻⁸ n α`. -/
theorem window_lower (hB4 : HypB4) {y y' β α n : ℝ}
    (hβ : 0 ≤ β) (hy1 : β * n - 1 < y) (hy2 : y ≤ β * n) (hy'0 : 0 ≤ y') (hy' : y' ≤ α * n)
    (hdn : y - 1.95 * √y - 1.9667e-8 * y ≤ Chebyshev.theta y) :
    (β - α) * n - 1 - 1.95 * √n * √β - 1.9667e-8 * n * β - 1.93378e-8 * n * α ≤
      Chebyshev.theta y - Chebyshev.theta y' := by
  have hup := theta_le_up hB4 hy'0
  have hsq : √y ≤ √β * √n := by
    rw [← Real.sqrt_mul hβ]
    exact Real.sqrt_le_sqrt hy2
  linarith

/-- One window, upper bound for `θ(⌊βn⌋) - θ(⌊αn⌋)` (used for the lower bound of `log D`):
if `0 ≤ y ≤ βn`, `αn - 1 < y' ≤ αn` and (E-dn) holds at `y'`, then
`θ y - θ y' ≤ (β - α) n + 1 + 1.95 √n √α + 1.9667·10⁻⁸ n α + 1.93378·10⁻⁸ n β`. -/
theorem window_upper (hB4 : HypB4) {y y' β α n : ℝ}
    (hα : 0 ≤ α) (hy0 : 0 ≤ y) (hy : y ≤ β * n) (hy'1 : α * n - 1 < y') (hy'2 : y' ≤ α * n)
    (hdn : y' - 1.95 * √y' - 1.9667e-8 * y' ≤ Chebyshev.theta y') :
    Chebyshev.theta y - Chebyshev.theta y' ≤
      (β - α) * n + 1 + 1.95 * √n * √α + 1.9667e-8 * n * α + 1.93378e-8 * n * β := by
  have hup := theta_le_up hB4 hy0
  have hsq : √y' ≤ √α * √n := by
    rw [← Real.sqrt_mul hα]
    exact Real.sqrt_le_sqrt hy'2
  linarith

/-! ## Sums over the windows -/

/-- `B(K) = Σ β_k` over the windows (kind 1: `β_k = 3/(3k+2)`, `k < K`; kind 2: `β_k = 5/(5k+1)`,
`1 ≤ k < K`). -/
noncomputable def Bsum (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, (3 : ℝ) / (3 * k + 2) + ∑ k ∈ Finset.Ico 1 K, (5 : ℝ) / (5 * k + 1)

/-- `A(K) = Σ α_k` over the windows (kind 1: `α_k = 4/(4k+3)`, `k < K`; kind 2: `α_k = 4/(4k+1)`,
`1 ≤ k < K`). -/
noncomputable def Asum (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, (4 : ℝ) / (4 * k + 3) + ∑ k ∈ Finset.Ico 1 K, (4 : ℝ) / (4 * k + 1)

/-- `Sβ(K) = Σ √β_k`. -/
noncomputable def SBeta (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, √((3 : ℝ) / (3 * k + 2)) +
    ∑ k ∈ Finset.Ico 1 K, √((5 : ℝ) / (5 * k + 1))

/-- `Sα(K) = Σ √α_k`. -/
noncomputable def SAlpha (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, √((4 : ℝ) / (4 * k + 3)) +
    ∑ k ∈ Finset.Ico 1 K, √((4 : ℝ) / (4 * k + 1))

theorem varpiK_eq_Bsum_sub_Asum (K : ℕ) : varpiK K = Bsum K - Asum K := by
  unfold varpiK Bsum Asum
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

/-- The explicit upper bound `U(n,K)` for `log D_n^{(K)}`. -/
noncomputable def Ubound (n K : ℕ) : ℝ :=
  (4 - varpiK K) * n + 0.94 * √(4 * n) + 1e-7 * (4 * n) + (2 * K - 1) + 1.95 * √n * SBeta K +
    1.9667e-8 * n * Bsum K + 1.93378e-8 * n * Asum K

/-- The explicit lower bound `V(n,K)` for `log D_n^{(K)}`. -/
noncomputable def Vbound (n K : ℕ) : ℝ :=
  (4 - varpiK K) * n - 1.95 * √(4 * n) - 1.9667e-8 * (4 * n) - (2 * K - 1) -
    1.93378e-8 * n * Bsum K - 1.95 * √n * SAlpha K - 1.9667e-8 * n * Asum K

/-- Summing a window bound of the shape `f k · n - c₁ - c₂ g k - c₃ h k - c₄ l k`. -/
private lemma sum_form_sub (s : Finset ℕ) (f g h l : ℕ → ℝ) (n c₁ c₂ c₃ c₄ : ℝ) :
    ∑ k ∈ s, (f k * n - c₁ - c₂ * g k - c₃ * h k - c₄ * l k) =
      (∑ k ∈ s, f k) * n - s.card * c₁ - c₂ * ∑ k ∈ s, g k - c₃ * ∑ k ∈ s, h k -
        c₄ * ∑ k ∈ s, l k := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]

/-- Summing a window bound of the shape `f k · n + c₁ + c₂ g k + c₃ h k + c₄ l k`. -/
private lemma sum_form_add (s : Finset ℕ) (f g h l : ℕ → ℝ) (n c₁ c₂ c₃ c₄ : ℝ) :
    ∑ k ∈ s, (f k * n + c₁ + c₂ * g k + c₃ * h k + c₄ * l k) =
      (∑ k ∈ s, f k) * n + s.card * c₁ + c₂ * ∑ k ∈ s, g k + c₃ * ∑ k ∈ s, h k +
        c₄ * ∑ k ∈ s, l k := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]

/-- `⌊a n/(a k + c)⌋` as a real number lies in `((a/(ak+c)) n - 1, (a/(ak+c)) n]`. -/
private lemma endpoint_bounds (a c k n : ℕ) :
    (a : ℝ) / (a * k + c) * n - 1 < ((a * n / (a * k + c) : ℕ) : ℝ) ∧
      ((a * n / (a * k + c) : ℕ) : ℝ) ≤ (a : ℝ) / (a * k + c) * n := by
  have e : (a : ℝ) / (a * k + c) * n = ((a * n : ℕ) : ℝ) / ((a * k + c : ℕ) : ℝ) := by
    push_cast
    ring
  rw [e]
  exact ⟨natDiv_gt _ _, Nat.cast_div_le⟩

/-! ## The main bounds -/

theorem log_DmultK_le (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (K n : ℕ) (hK : 1 ≤ K) (hn : 1423 * K ≤ n) :
    Real.log (DmultK K n) ≤ Ubound n K := by
  have hnR : (1423 : ℝ) ≤ n := by
    have : 1423 ≤ n := by omega
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ n := by linarith
  rw [log_DmultK_eq, log_PhiK_eq]
  have e4 : ((4 * n : ℕ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
  rw [e4]
  have hψ := psi_le_up hB1 hB4 (x := 4 * (n : ℝ)) (by linarith)
  -- windows of the first kind
  have h1 : ∑ k ∈ Finset.range K, (((3 : ℝ) / (3 * k + 2) - 4 / (4 * k + 3)) * n - 1 -
        1.95 * √n * √((3 : ℝ) / (3 * k + 2)) - 1.9667e-8 * n * ((3 : ℝ) / (3 * k + 2)) -
        1.93378e-8 * n * ((4 : ℝ) / (4 * k + 3))) ≤
      ∑ k ∈ Finset.range K, (Chebyshev.theta ((3 * n / (3 * k + 2) : ℕ) : ℝ) -
        Chebyshev.theta ((4 * n / (4 * k + 3) : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hk' : k < K := Finset.mem_range.mp hk
    obtain ⟨hb1, hb2⟩ := endpoint_bounds 3 2 k n
    obtain ⟨-, ha2⟩ := endpoint_bounds 4 3 k n
    push_cast at hb1 hb2 ha2
    have h1423 : 1423 ≤ 3 * n / (3 * k + 2) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    exact window_lower hB4 (by positivity) hb1 hb2 (Nat.cast_nonneg _) ha2
      (theta_ge_dn_nat hB2 hB5 h1423)
  -- windows of the second kind
  have h2 : ∑ k ∈ Finset.Ico 1 K, (((5 : ℝ) / (5 * k + 1) - 4 / (4 * k + 1)) * n - 1 -
        1.95 * √n * √((5 : ℝ) / (5 * k + 1)) - 1.9667e-8 * n * ((5 : ℝ) / (5 * k + 1)) -
        1.93378e-8 * n * ((4 : ℝ) / (4 * k + 1))) ≤
      ∑ k ∈ Finset.Ico 1 K, (Chebyshev.theta ((5 * n / (5 * k + 1) : ℕ) : ℝ) -
        Chebyshev.theta ((4 * n / (4 * k + 1) : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hk' : k < K := (Finset.mem_Ico.mp hk).2
    obtain ⟨hb1, hb2⟩ := endpoint_bounds 5 1 k n
    obtain ⟨-, ha2⟩ := endpoint_bounds 4 1 k n
    push_cast at hb1 hb2 ha2
    have h1423 : 1423 ≤ 5 * n / (5 * k + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    exact window_lower hB4 (by positivity) hb1 hb2 (Nat.cast_nonneg _) ha2
      (theta_ge_dn_nat hB2 hB5 h1423)
  rw [sum_form_sub] at h1 h2
  rw [Finset.card_range] at h1
  rw [Nat.card_Ico, Nat.cast_sub hK, Nat.cast_one] at h2
  unfold Ubound SBeta Bsum Asum varpiK
  linarith

theorem log_DmultK_ge (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (K n : ℕ) (hK : 1 ≤ K) (hn : 1423 * K ≤ n) :
    Vbound n K ≤ Real.log (DmultK K n) := by
  have hnR : (1423 : ℝ) ≤ n := by
    have : 1423 ≤ n := by omega
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ n := by linarith
  rw [log_DmultK_eq, log_PhiK_eq]
  have hψ := psi_ge_dn_nat hB2 hB5 (m := 4 * n) (by omega)
  have e4 : ((4 * n : ℕ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
  rw [e4] at hψ ⊢
  -- windows of the first kind
  have h1 : ∑ k ∈ Finset.range K, (Chebyshev.theta ((3 * n / (3 * k + 2) : ℕ) : ℝ) -
        Chebyshev.theta ((4 * n / (4 * k + 3) : ℕ) : ℝ)) ≤
      ∑ k ∈ Finset.range K, (((3 : ℝ) / (3 * k + 2) - 4 / (4 * k + 3)) * n + 1 +
        1.95 * √n * √((4 : ℝ) / (4 * k + 3)) + 1.9667e-8 * n * ((4 : ℝ) / (4 * k + 3)) +
        1.93378e-8 * n * ((3 : ℝ) / (3 * k + 2))) := by
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hk' : k < K := Finset.mem_range.mp hk
    obtain ⟨-, hb2⟩ := endpoint_bounds 3 2 k n
    obtain ⟨ha1, ha2⟩ := endpoint_bounds 4 3 k n
    push_cast at hb2 ha1 ha2
    have h1423 : 1423 ≤ 4 * n / (4 * k + 3) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    exact window_upper hB4 (by positivity) (Nat.cast_nonneg _) hb2 ha1 ha2
      (theta_ge_dn_nat hB2 hB5 h1423)
  -- windows of the second kind
  have h2 : ∑ k ∈ Finset.Ico 1 K, (Chebyshev.theta ((5 * n / (5 * k + 1) : ℕ) : ℝ) -
        Chebyshev.theta ((4 * n / (4 * k + 1) : ℕ) : ℝ)) ≤
      ∑ k ∈ Finset.Ico 1 K, (((5 : ℝ) / (5 * k + 1) - 4 / (4 * k + 1)) * n + 1 +
        1.95 * √n * √((4 : ℝ) / (4 * k + 1)) + 1.9667e-8 * n * ((4 : ℝ) / (4 * k + 1)) +
        1.93378e-8 * n * ((5 : ℝ) / (5 * k + 1))) := by
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hk' : k < K := (Finset.mem_Ico.mp hk).2
    obtain ⟨-, hb2⟩ := endpoint_bounds 5 1 k n
    obtain ⟨ha1, ha2⟩ := endpoint_bounds 4 1 k n
    push_cast at hb2 ha1 ha2
    have h1423 : 1423 ≤ 4 * n / (4 * k + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    exact window_upper hB4 (by positivity) (Nat.cast_nonneg _) hb2 ha1 ha2
      (theta_ge_dn_nat hB2 hB5 h1423)
  rw [sum_form_add] at h1 h2
  rw [Finset.card_range] at h1
  rw [Nat.card_Ico, Nat.cast_sub hK, Nat.cast_one] at h2
  unfold Vbound SAlpha Bsum Asum varpiK
  linarith

/-! ## Closed-form bounds for the square-root sums `Sβ(K)`, `Sα(K)` -/

/-- `1/√x ≤ 2(√x - √(x-1))` for `x ≥ 1`. -/
private lemma inv_sqrt_le_two_mul_sub {x : ℝ} (hx : 1 ≤ x) : 1 / √x ≤ 2 * (√x - √(x - 1)) := by
  have hx0 : 0 < x := by linarith
  have hs : 0 < √x := Real.sqrt_pos.mpr hx0
  have hss : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hrs : √(x - 1) * √x ≤ x - 1 / 2 := by
    rw [← Real.sqrt_mul (by linarith), Real.sqrt_le_left (by linarith)]
    nlinarith
  rw [div_le_iff₀ hs]
  nlinarith

/-- Telescoping: `∑_{1 ≤ k < K} 1/√(k + c) ≤ 2√(K - 1 + c) - 2√c` for `c ≥ 0`, `K ≥ 1`. -/
private lemma sum_inv_sqrt_le (c : ℝ) (hc : 0 ≤ c) (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Ico 1 K, 1 / √((k : ℝ) + c) ≤ 2 * √((K : ℝ) - 1 + c) - 2 * √c := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h := inv_sqrt_le_two_mul_sub (x := (m : ℝ) + c) (by linarith)
    have e1 : (m : ℝ) + c - 1 = (m : ℝ) - 1 + c := by ring
    have e2 : ((m + 1 : ℕ) : ℝ) - 1 + c = (m : ℝ) + c := by push_cast; ring
    rw [e1] at h
    rw [e2]
    linarith

/-- `√(a/(a k + b)) = 1/√(k + b/a)`. -/
private lemma sqrt_div_eq (a b k : ℝ) (ha : 0 < a) (hb : 0 < b) (hk : 0 ≤ k) :
    √(a / (a * k + b)) = 1 / √(k + b / a) := by
  have h1 : 0 < a * k + b := by positivity
  have h2 : 0 < k + b / a := by positivity
  have h : a / (a * k + b) = (k + b / a)⁻¹ := by
    field_simp
  rw [h, Real.sqrt_inv, one_div]

/-- One family of windows: `∑_{1 ≤ k < K} √(a/(ak+b)) ≤ 2√K` for `0 < b ≤ a`. -/
private lemma sum_sqrt_window_le (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) (K : ℕ)
    (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Ico 1 K, √(a / (a * k + b)) ≤ 2 * √(K : ℝ) := by
  have hc : 0 ≤ b / a := by positivity
  have hc1 : b / a ≤ 1 := (div_le_one ha).mpr hba
  rw [Finset.sum_congr rfl (fun (k : ℕ) _ => sqrt_div_eq a b (k : ℝ) ha hb (Nat.cast_nonneg k))]
  have h := sum_inv_sqrt_le (b / a) hc K hK
  have h2 : √((K : ℝ) - 1 + b / a) ≤ √(K : ℝ) := Real.sqrt_le_sqrt (by linarith)
  have h3 : 0 ≤ √(b / a) := Real.sqrt_nonneg _
  linarith

/-- `Sβ(K) ≤ √(3/2) + 2√K + 2√K`. -/
theorem SBeta_le (K : ℕ) (hK : 1 ≤ K) : SBeta K ≤ √(3 / 2) + 4 * √(K : ℝ) := by
  unfold SBeta
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < K)]
  have h1 := sum_sqrt_window_le 3 2 (by norm_num) (by norm_num) (by norm_num) K hK
  have h2 := sum_sqrt_window_le 5 1 (by norm_num) (by norm_num) (by norm_num) K hK
  simp only [Nat.cast_zero, mul_zero, zero_add]
  linarith

/-- `Sα(K) ≤ √(4/3) + 2√K + 2√K`. -/
theorem SAlpha_le (K : ℕ) (hK : 1 ≤ K) : SAlpha K ≤ √(4 / 3) + 4 * √(K : ℝ) := by
  unfold SAlpha
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < K)]
  have h1 := sum_sqrt_window_le 4 3 (by norm_num) (by norm_num) (by norm_num) K hK
  have h2 := sum_sqrt_window_le 4 1 (by norm_num) (by norm_num) (by norm_num) K hK
  simp only [Nat.cast_zero, mul_zero, zero_add]
  linarith

/-! ## Closed-form bounds for `B(K)`, `A(K)` (optional: for large concrete `K`) -/

/-- `1/x ≤ log x - log (x - 1)` for `x > 1`. -/
private lemma inv_le_log_sub_log {x : ℝ} (hx : 1 < x) : 1 / x ≤ Real.log x - Real.log (x - 1) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx1 hx0)
  rw [Real.log_div hx1.ne' hx0.ne'] at h
  have e : (x - 1) / x - 1 = -(1 / x) := by
    field_simp
    ring
  linarith

/-- Telescoping: `∑_{1 ≤ k < K} 1/(k + c) ≤ log (K - 1 + c) - log c` for `c > 0`, `K ≥ 1`. -/
private lemma sum_inv_le_log (c : ℝ) (hc : 0 < c) (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Ico 1 K, 1 / ((k : ℝ) + c) ≤ Real.log ((K : ℝ) - 1 + c) - Real.log c := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h := inv_le_log_sub_log (x := (m : ℝ) + c) (by linarith)
    have e1 : (m : ℝ) + c - 1 = (m : ℝ) - 1 + c := by ring
    have e2 : ((m + 1 : ℕ) : ℝ) - 1 + c = (m : ℝ) + c := by push_cast; ring
    rw [e1] at h
    rw [e2]
    linarith

/-- `a/(a k + b) = 1/(k + b/a)`. -/
private lemma div_eq_one_div_add (a b k : ℝ) (ha : 0 < a) (hb : 0 < b) (hk : 0 ≤ k) :
    a / (a * k + b) = 1 / (k + b / a) := by
  have h1 : 0 < a * k + b := by positivity
  have h2 : 0 < k + b / a := by positivity
  field_simp

/-- One family of windows: `∑_{1 ≤ k < K} a/(ak+b) ≤ log K + log (a/b)` for `0 < b ≤ a`. -/
private lemma sum_window_le_log (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) (K : ℕ)
    (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Ico 1 K, a / (a * k + b) ≤ Real.log K + Real.log (a / b) := by
  have hc : 0 < b / a := by positivity
  have hc1 : b / a ≤ 1 := (div_le_one ha).mpr hba
  rw [Finset.sum_congr rfl
    (fun (k : ℕ) _ => div_eq_one_div_add a b (k : ℝ) ha hb (Nat.cast_nonneg k))]
  have h := sum_inv_le_log (b / a) hc K hK
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h2 : Real.log ((K : ℝ) - 1 + b / a) ≤ Real.log K :=
    Real.log_le_log (by linarith) (by linarith)
  have h3 : Real.log (a / b) = -Real.log (b / a) := by
    rw [← Real.log_inv, inv_div]
  linarith

/-- `B(K) ≤ 3/2 + 2 log K + log (3/2) + log 5`. -/
theorem Bsum_le (K : ℕ) (hK : 1 ≤ K) :
    Bsum K ≤ 3 / 2 + 2 * Real.log K + Real.log (3 / 2) + Real.log 5 := by
  unfold Bsum
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < K)]
  have h1 := sum_window_le_log 3 2 (by norm_num) (by norm_num) (by norm_num) K hK
  have h2 := sum_window_le_log 5 1 (by norm_num) (by norm_num) (by norm_num) K hK
  rw [div_one] at h2
  simp only [Nat.cast_zero, mul_zero, zero_add]
  linarith

/-- `A(K) ≤ 4/3 + 2 log K + log (4/3) + log 4`. -/
theorem Asum_le (K : ℕ) (hK : 1 ≤ K) :
    Asum K ≤ 4 / 3 + 2 * Real.log K + Real.log (4 / 3) + Real.log 4 := by
  unfold Asum
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < K)]
  have h1 := sum_window_le_log 4 3 (by norm_num) (by norm_num) (by norm_num) K hK
  have h2 := sum_window_le_log 4 1 (by norm_num) (by norm_num) (by norm_num) K hK
  rw [div_one] at h2
  simp only [Nat.cast_zero, mul_zero, zero_add]
  linarith

theorem Bsum_nonneg (K : ℕ) : 0 ≤ Bsum K := by
  unfold Bsum
  have h1 : 0 ≤ ∑ k ∈ Finset.range K, (3 : ℝ) / (3 * k + 2) :=
    Finset.sum_nonneg (fun k _ => by positivity)
  have h2 : 0 ≤ ∑ k ∈ Finset.Ico 1 K, (5 : ℝ) / (5 * k + 1) :=
    Finset.sum_nonneg (fun k _ => by positivity)
  linarith

theorem Asum_nonneg (K : ℕ) : 0 ≤ Asum K := by
  unfold Asum
  have h1 : 0 ≤ ∑ k ∈ Finset.range K, (4 : ℝ) / (4 * k + 3) :=
    Finset.sum_nonneg (fun k _ => by positivity)
  have h2 : 0 ≤ ∑ k ∈ Finset.Ico 1 K, (4 : ℝ) / (4 * k + 1) :=
    Finset.sum_nonneg (fun k _ => by positivity)
  linarith

/-! ## The main bounds with the square-root sums in closed form -/

/-- `U(n,K)` with `Sβ(K)` replaced by `√(3/2) + 4√K`. -/
noncomputable def Ubound' (n K : ℕ) : ℝ :=
  (4 - varpiK K) * n + 0.94 * √(4 * n) + 1e-7 * (4 * n) + (2 * K - 1) +
    1.95 * √n * (√(3 / 2) + 4 * √K) + 1.9667e-8 * n * Bsum K + 1.93378e-8 * n * Asum K

/-- `V(n,K)` with `Sα(K)` replaced by `√(4/3) + 4√K`. -/
noncomputable def Vbound' (n K : ℕ) : ℝ :=
  (4 - varpiK K) * n - 1.95 * √(4 * n) - 1.9667e-8 * (4 * n) - (2 * K - 1) -
    1.93378e-8 * n * Bsum K - 1.95 * √n * (√(4 / 3) + 4 * √K) - 1.9667e-8 * n * Asum K

theorem Ubound_le_Ubound' (n K : ℕ) (hK : 1 ≤ K) : Ubound n K ≤ Ubound' n K := by
  have hS := SBeta_le K hK
  have hs : 0 ≤ 1.95 * √(n : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left hS hs
  unfold Ubound Ubound'
  linarith

theorem Vbound'_le_Vbound (n K : ℕ) (hK : 1 ≤ K) : Vbound' n K ≤ Vbound n K := by
  have hS := SAlpha_le K hK
  have hs : 0 ≤ 1.95 * √(n : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left hS hs
  unfold Vbound Vbound'
  linarith

theorem log_DmultK_le' (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (K n : ℕ) (hK : 1 ≤ K) (hn : 1423 * K ≤ n) :
    Real.log (DmultK K n) ≤ Ubound' n K :=
  (log_DmultK_le hB1 hB2 hB4 hB5 K n hK hn).trans (Ubound_le_Ubound' n K hK)

theorem log_DmultK_ge' (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (K n : ℕ) (hK : 1 ≤ K) (hn : 1423 * K ≤ n) :
    Vbound' n K ≤ Real.log (DmultK K n) :=
  (Vbound'_le_Vbound n K hK).trans (log_DmultK_ge hB2 hB4 hB5 K n hK hn)

/-! ## Exponential form (as in `DmultK_rate`) -/

private lemma DmultK_pos' (K n : ℕ) : 0 < DmultK K n := by
  have hΦ : 0 < PhiK K n := Finset.prod_pos (fun _ hp => (Finset.mem_filter.mp hp).2.1.pos)
  exact Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos _) (PhiK_dvd_lcmUpto K n)) hΦ

theorem DmultK_le_exp (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (K n : ℕ) (hK : 1 ≤ K) (hn : 1423 * K ≤ n) :
    (DmultK K n : ℝ) ≤ Real.exp (Ubound n K) := by
  have hD : (0 : ℝ) < DmultK K n := by exact_mod_cast DmultK_pos' K n
  rw [← Real.exp_log hD]
  exact Real.exp_le_exp.mpr (log_DmultK_le hB1 hB2 hB4 hB5 K n hK hn)

theorem exp_le_DmultK (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (K n : ℕ) (hK : 1 ≤ K) (hn : 1423 * K ≤ n) :
    Real.exp (Vbound n K) ≤ (DmultK K n : ℝ) := by
  have hD : (0 : ℝ) < DmultK K n := by exact_mod_cast DmultK_pos' K n
  rw [← Real.exp_log hD]
  exact Real.exp_le_exp.mpr (log_DmultK_ge hB2 hB4 hB5 K n hK hn)

end PiMeasure.Effective

#print axioms PiMeasure.Effective.theta_le_up
#print axioms PiMeasure.Effective.theta_ge_dn_nat
#print axioms PiMeasure.Effective.theta_ge_dn
#print axioms PiMeasure.Effective.psi_le_up
#print axioms PiMeasure.Effective.psi_ge_dn_nat
#print axioms PiMeasure.Effective.psi_ge_dn
#print axioms PiMeasure.Effective.log_DmultK_le
#print axioms PiMeasure.Effective.log_DmultK_ge
#print axioms PiMeasure.Effective.SBeta_le
#print axioms PiMeasure.Effective.SAlpha_le
#print axioms PiMeasure.Effective.log_DmultK_le'
#print axioms PiMeasure.Effective.log_DmultK_ge'
#print axioms PiMeasure.Effective.Bsum_le
#print axioms PiMeasure.Effective.Asum_le
#print axioms PiMeasure.Effective.DmultK_le_exp
#print axioms PiMeasure.Effective.exp_le_DmultK
