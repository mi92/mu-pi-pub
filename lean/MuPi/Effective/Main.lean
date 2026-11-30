import MuPi.Effective.HataEffective
import MuPi.Effective.GrowthLower
import MuPi.Effective.MultBounds
import MuPi.Effective.VarpiBounds
import MuPi.K2H.Forms
import MuPi.K2H.Decay

/-!
# The effective irrationality measure of `π` (round A-R680, lane H)

Assembly of the effective modules into an irrationality measure of `π` with an explicit
threshold `b₀`.  The K2H linear forms of `K2H/` are used with the truncated multiplier
`D_n = DmultK K n`:

* `q_n = D_n · c_n/2`, `p_n = -D_n u_n` (integers for `n ≥ 4K²`, `n ≥ 1`: `linear_forms`,
  `Dmult_dvd_DmultK_eff`), `q_n π - p_n = D_n J_n`;
* `|J_n| ≤ 4ρⁿ ≤ 4 e^{-6.530134 n}` (`J534_norm_le`, `rho_le`);
* `c_n ≤ 37811ⁿ ≤ e^{10.540357 n}` (`Growth.cPS_le`, `Growth.exp_bound`) and
  `c_n ≥ exp (r_lo n - (log n)/2 - 3)`, `r_lo = log Λ_lo` (`cPS_lower`, lane F);
* `V(n,K) ≤ log D_n ≤ U(n,K)` for `n ≥ 1423 K` (`exp_le_DmultK`, `DmultK_le_exp`, lane G), under
  the published prime estimates `HypB1`, `HypB2` (integer form), `HypB4`, `HypB5`;
* the sublinear terms of `U`, `V` (`√n`, constants) and of the lower bound of `c_n` (`log n`,
  constants) are bounded by their value at `n₁` times `n/n₁` (`sqrt_le_lin`, `const_le_lin`,
  `log_le_lin`), giving the log-linear bounds of `exponent_of_exp_bounds` (lane D) with
  `τ = 6.530134 - s₊`, `σ⁺ = s₊ + 10.540357`, `σ⁻ = s₋ + r_lo - (3 + log 2 + (log n₁)/2)/n₁`,
  `c_E = log 4`, `c⁺ = c⁻ = 0` (`sPlus`, `sMinus`, `tauE`, `sigP`, `sigM`).

Main statements (all under the hypotheses `HypB1 HypB2 HypB4 HypB5` of lane G):
* `exists_forms` — the integer sequences `q`, `p` with the three log-linear bounds for `n ≥ n₁`,
  and `0 ≤ σ⁺`, `σ⁻ ≤ σ⁺` (derived from the bounds themselves, via `|q n₁| ≥ 1`);
* `pi_effective_of_gap` — the general theorem for any `K ≥ 1`, `n₁ ≥ 4K²`, `n₁ ≥ 1423 K`, under the
  gap condition `σ⁺ - σ⁻ < τ`; `pi_measure_of_gap` — the same as `|π - a/b| ≥ e^{-logCE} b^{-κ}`
  for every `b ≥ 1`;
* `gap_of_le` — the gap condition holds for every `1 ≤ K ≤ 10⁹` and `n₁ ≥ 1423 K` (it fails for
  astronomically large `K`: the terms `≈ 8·10⁻⁸ n log K` of `U`, `V` grow with `K`);
* `pi_effective` — the general theorem in the form of the brief (`1 ≤ K ≤ 10⁹`);
* `pi_effective_6_05` — `|π - a/b| > b^{-6.05}` for every `b ≥ ⌈e^{7.5·10¹⁴}⌉₊ + 1`
  (`K = 256`, `n₁ = 10¹¹`, `κ ≤ 6.0481`, `logCE ≤ 1.424733·10¹²`); `pi_effective_6_05_pow10` —
  the same for every `b ≥ 10^(3.26·10¹⁴)`;
* `pi_effective_6_1` — `|π - a/b| > b^{-6.1}` for every `b ≥ ⌈e^{2.75·10¹³}⌉₊ + 1`;
  `pi_effective_6_1_pow10` — the same for every `b ≥ 10^(1.195·10¹³)`;
* `pi_effective_explicit` — `|π - a/b| > b^{-μ}` for every `μ > 6.0481` and every
  `b ≥ ⌈exp (1.424733·10¹²/(μ - 6.0481))⌉₊ + 1`;
* `pi_measure_6_0481` — `|π - a/b| ≥ e^{-1.424733·10¹²} b^{-6.0481}` for every `b ≥ 1`.

`K2H/Main.lean` is not imported (its olean predated lane G's de-privatisation in `MultRate.lean`);
the two lemmas needed from it are re-proved here (`Dmult_dvd_DmultK_eff`, `DmultK_pos_eff`).
-/

open Real

namespace PiMeasure.Effective

/-! ## 1. The multiplier clears the denominators (as in `K2H/Main.lean`) -/

lemma PhiK_dvd_Phi_eff {K n : ℕ} (hn : 4 * K ^ 2 ≤ n) : PhiK K n ∣ Phi n := by
  unfold PhiK Phi
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, windowPrime_removable hn hp.2⟩

lemma PhiK_pos_eff (K n : ℕ) : 0 < PhiK K n :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.1 hp).2.1.pos

lemma Dmult_dvd_DmultK_eff {K n : ℕ} (hn : 4 * K ^ 2 ≤ n) : Dmult n ∣ DmultK K n := by
  obtain ⟨E, hE⟩ := PhiK_dvd_Phi_eff hn
  have h1 : Phi n * Dmult n = Nat.lcmUpto (4 * n) := Nat.mul_div_cancel' (Phi_dvd_lcmUpto n)
  refine ⟨E, ?_⟩
  unfold DmultK
  rw [← h1, hE, mul_assoc, Nat.mul_div_cancel_left _ (PhiK_pos_eff K n)]
  ring

lemma DmultK_pos_eff (K n : ℕ) : 0 < DmultK K n :=
  Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos _) (PhiK_dvd_lcmUpto K n)) (PhiK_pos_eff K n)

/-! ## 2. Sublinear terms are bounded linearly from `n₁` on -/

/-- `√x ≤ (√x₁ / x₁) · x` for `0 < x₁ ≤ x` (`√x / x` is antitone). -/
lemma sqrt_le_lin {x₁ x : ℝ} (h0 : 0 < x₁) (h : x₁ ≤ x) : √x ≤ √x₁ * x / x₁ := by
  rw [le_div_iff₀ h0]
  have hx : 0 ≤ x := by linarith
  have h1 : √x₁ ≤ √x := Real.sqrt_le_sqrt h
  have e1 : √x₁ * √x₁ = x₁ := Real.mul_self_sqrt h0.le
  have e2 : √x * √x = x := Real.mul_self_sqrt hx
  have hs1 : 0 ≤ √x₁ := Real.sqrt_nonneg _
  have hs2 : 0 ≤ √x := Real.sqrt_nonneg _
  calc √x * x₁ = √x * (√x₁ * √x₁) := by rw [e1]
    _ = (√x₁ * √x) * √x₁ := by ring
    _ ≤ (√x₁ * √x) * √x := mul_le_mul_of_nonneg_left h1 (mul_nonneg hs1 hs2)
    _ = √x₁ * (√x * √x) := by ring
    _ = √x₁ * x := by rw [e2]

/-- `√(c x) ≤ (√(c x₁) / x₁) · x` for `c ≥ 0`, `0 < x₁ ≤ x`. -/
lemma sqrt_mul_le_lin {c x₁ x : ℝ} (hc : 0 ≤ c) (h0 : 0 < x₁) (h : x₁ ≤ x) :
    √(c * x) ≤ √(c * x₁) * x / x₁ := by
  rw [Real.sqrt_mul hc, Real.sqrt_mul hc]
  have h1 := sqrt_le_lin h0 h
  calc √c * √x ≤ √c * (√x₁ * x / x₁) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg c)
    _ = √c * √x₁ * x / x₁ := by ring

/-- A constant `c ≥ 0` is at most `(c / x₁) · x` for `0 < x₁ ≤ x`. -/
lemma const_le_lin {c x₁ x : ℝ} (hc : 0 ≤ c) (h0 : 0 < x₁) (h : x₁ ≤ x) : c ≤ c * x / x₁ := by
  rw [le_div_iff₀ h0]
  exact mul_le_mul_of_nonneg_left h hc

/-- `log x ≤ (log x₁ / x₁) · x` for `3 ≤ x₁ ≤ x` (`log x / x` is antitone on `[e, ∞)`). -/
lemma log_le_lin {x₁ x : ℝ} (h3 : 3 ≤ x₁) (h : x₁ ≤ x) :
    Real.log x ≤ Real.log x₁ * x / x₁ := by
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hx1 : x₁ ∈ Set.Ici (Real.exp 1) := Set.mem_Ici.2 (le_trans he h3)
  have hx : x ∈ Set.Ici (Real.exp 1) := Set.mem_Ici.2 (le_trans (le_trans he h3) h)
  have hanti : Real.log x / x ≤ Real.log x₁ / x₁ := Real.log_div_self_antitoneOn hx1 hx h
  have h0 : 0 < x₁ := by linarith
  have h0' : 0 < x := by linarith
  rw [div_le_div_iff₀ h0' h0] at hanti
  rw [le_div_iff₀ h0]
  linarith

/-! ## 3. The explicit constants -/

/-- The slope `s₊(K, n₁)` of `U(n,K) ≤ s₊ n` (`n ≥ n₁`, `Ubound_le_lin`). -/
noncomputable def sPlus (K n₁ : ℕ) : ℝ :=
  (4 - varpiK K) + (0.94 * √(4 * n₁) + (2 * K - 1) + 1.95 * √n₁ * SBeta K) / n₁ +
    1e-7 * 4 + 1.9667e-8 * Bsum K + 1.93378e-8 * Asum K

/-- The slope `s₋(K, n₁)` of `s₋ n ≤ V(n,K)` (`n ≥ n₁`, `lin_le_Vbound`). -/
noncomputable def sMinus (K n₁ : ℕ) : ℝ :=
  (4 - varpiK K) - (1.95 * √(4 * n₁) + (2 * K - 1) + 1.95 * √n₁ * SAlpha K) / n₁ -
    1.9667e-8 * 4 - 1.93378e-8 * Bsum K - 1.9667e-8 * Asum K

/-- `τ = 6.530134 - s₊` (decay rate of `q_n π - p_n`; `-log ρ ≥ 6.530134`). -/
noncomputable def tauE (K n₁ : ℕ) : ℝ := 6.530134 - sPlus K n₁

/-- `σ⁺ = s₊ + 10.540357` (`c_n ≤ 37811ⁿ ≤ e^{10.540357 n}`). -/
noncomputable def sigP (K n₁ : ℕ) : ℝ := sPlus K n₁ + 10.540357

/-- `σ⁻ = s₋ + r_lo - (3 + log 2 + (log n₁)/2)/n₁`, `r_lo = log Λ_lo`. -/
noncomputable def sigM (K n₁ : ℕ) : ℝ :=
  sMinus K n₁ + Real.log (LamLo : ℝ) - (3 + Real.log 2 + Real.log n₁ / 2) / n₁

lemma SBeta_nonneg (K : ℕ) : 0 ≤ SBeta K := by unfold SBeta; positivity

lemma SAlpha_nonneg (K : ℕ) : 0 ≤ SAlpha K := by unfold SAlpha; positivity

lemma Ubound_le_lin (K n₁ n : ℕ) (hK : 1 ≤ K) (h1 : 1 ≤ n₁) (hn : n₁ ≤ n) :
    Ubound n K ≤ sPlus K n₁ * n := by
  have h0 : (0 : ℝ) < n₁ := by exact_mod_cast h1
  have hn' : (n₁ : ℝ) ≤ n := by exact_mod_cast hn
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have ha : √(4 * (n : ℝ)) ≤ √(4 * (n₁ : ℝ)) * n / n₁ := sqrt_mul_le_lin (by norm_num) h0 hn'
  have hb : (2 * (K : ℝ) - 1) ≤ (2 * K - 1) * n / n₁ := const_le_lin (by linarith) h0 hn'
  have hc : √(n : ℝ) * SBeta K ≤ (√(n₁ : ℝ) * n / n₁) * SBeta K :=
    mul_le_mul_of_nonneg_right (sqrt_le_lin h0 hn') (SBeta_nonneg K)
  have e : sPlus K n₁ * n = (4 - varpiK K) * n + 0.94 * (√(4 * (n₁ : ℝ)) * n / n₁) +
      (2 * K - 1) * n / n₁ + 1.95 * ((√(n₁ : ℝ) * n / n₁) * SBeta K) + 1e-7 * (4 * n) +
      1.9667e-8 * n * Bsum K + 1.93378e-8 * n * Asum K := by
    unfold sPlus; ring
  rw [e]
  unfold Ubound
  nlinarith [ha, hb, hc]

lemma lin_le_Vbound (K n₁ n : ℕ) (hK : 1 ≤ K) (h1 : 1 ≤ n₁) (hn : n₁ ≤ n) :
    sMinus K n₁ * n ≤ Vbound n K := by
  have h0 : (0 : ℝ) < n₁ := by exact_mod_cast h1
  have hn' : (n₁ : ℝ) ≤ n := by exact_mod_cast hn
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have ha : √(4 * (n : ℝ)) ≤ √(4 * (n₁ : ℝ)) * n / n₁ := sqrt_mul_le_lin (by norm_num) h0 hn'
  have hb : (2 * (K : ℝ) - 1) ≤ (2 * K - 1) * n / n₁ := const_le_lin (by linarith) h0 hn'
  have hc : √(n : ℝ) * SAlpha K ≤ (√(n₁ : ℝ) * n / n₁) * SAlpha K :=
    mul_le_mul_of_nonneg_right (sqrt_le_lin h0 hn') (SAlpha_nonneg K)
  have e : sMinus K n₁ * n = (4 - varpiK K) * n - 1.95 * (√(4 * (n₁ : ℝ)) * n / n₁) -
      (2 * K - 1) * n / n₁ - 1.95 * ((√(n₁ : ℝ) * n / n₁) * SAlpha K) - 1.9667e-8 * (4 * n) -
      1.93378e-8 * n * Bsum K - 1.9667e-8 * n * Asum K := by
    unfold sMinus; ring
  rw [e]
  unfold Vbound
  nlinarith [ha, hb, hc]

/-! ## 4. The general theorem -/

/-- **The K2H forms with explicit log-linear bounds.** Under `HypB1`, `HypB2` (integer form),
`HypB4`, `HypB5`, for `K ≥ 1`, `4K² ≤ n₁`, `1423 K ≤ n₁` there are integer sequences `q`, `p`
(`q n = D_n c_n/2`, `p n = -D_n u_n` for `n ≥ n₁`) with, for every `n ≥ n₁`,
`|q n π - p n| ≤ exp (-τ n + log 4)`, `exp (σ⁻ n) ≤ |q n| ≤ exp (σ⁺ n)`
(`τ = tauE K n₁`, `σ^± = sigP/sigM K n₁`), and `0 ≤ σ⁺`, `σ⁻ ≤ σ⁺`. -/
theorem exists_forms (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (K n₁ : ℕ) (hK : 1 ≤ K) (h1 : 4 * K ^ 2 ≤ n₁) (h2 : 1423 * K ≤ n₁) :
    ∃ q p : ℕ → ℤ,
      (∀ n : ℕ, n₁ ≤ n →
        |(q n : ℝ) * Real.pi - p n| ≤ Real.exp (-(tauE K n₁) * n + Real.log 4)) ∧
      (∀ n : ℕ, n₁ ≤ n → Real.exp (sigM K n₁ * n - 0) ≤ |(q n : ℝ)|) ∧
      (∀ n : ℕ, n₁ ≤ n → |(q n : ℝ)| ≤ Real.exp (sigP K n₁ * n + 0)) ∧
      0 ≤ sigP K n₁ ∧ sigM K n₁ ≤ sigP K n₁ := by
  have hn₁ : 1423 ≤ n₁ := by omega
  have hn₁R : (1423 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hn₁0 : (0 : ℝ) < n₁ := by linarith
  -- the linear forms `J_n = u_n + (c_n/2) π`
  choose u hu using linear_forms
  -- the integers `q n = D_n c_n/2` and `p' n = D_n u_n` (for `n ≥ n₁`)
  have hv : ∀ n, ∃ k : ℤ, n₁ ≤ n → (DmultK K n : ℝ) * ((cPS n / 2 : ℚ) : ℝ) = (k : ℝ) := by
    intro n
    by_cases hn : n₁ ≤ n
    · obtain ⟨k, hk⟩ := (hu n).2.2 (by omega)
      obtain ⟨E, hE⟩ := Dmult_dvd_DmultK_eff (le_trans h1 hn)
      refine ⟨E * k, fun _ => ?_⟩
      have hq : (DmultK K n : ℚ) * (cPS n / 2) = ((E * k : ℤ) : ℚ) := by
        rw [hE]
        push_cast
        linear_combination (E : ℚ) * hk
      exact_mod_cast hq
    · exact ⟨0, fun h => absurd h hn⟩
  have hw : ∀ n, ∃ k : ℤ, n₁ ≤ n → (DmultK K n : ℝ) * ((u n : ℚ) : ℝ) = (k : ℝ) := by
    intro n
    by_cases hn : n₁ ≤ n
    · obtain ⟨k, hk⟩ := (hu n).2.1 (by omega)
      obtain ⟨E, hE⟩ := Dmult_dvd_DmultK_eff (le_trans h1 hn)
      refine ⟨E * k, fun _ => ?_⟩
      have hq : (DmultK K n : ℚ) * u n = ((E * k : ℤ) : ℚ) := by
        rw [hE]
        push_cast
        linear_combination (E : ℚ) * hk
      exact_mod_cast hq
    · exact ⟨0, fun h => absurd h hn⟩
  choose q hq using hv
  choose p' hp' using hw
  have hD0 : ∀ n, (0 : ℝ) < (DmultK K n : ℝ) := fun n => by exact_mod_cast DmultK_pos_eff K n
  -- upper bound of the multiplier: `D_n ≤ exp (s₊ n)` for `n ≥ n₁`
  have hDup : ∀ n, n₁ ≤ n → (DmultK K n : ℝ) ≤ Real.exp (sPlus K n₁ * n) := fun n hn =>
    (DmultK_le_exp hB1 hB2 hB4 hB5 K n hK (le_trans h2 hn)).trans
      (Real.exp_le_exp.2 (Ubound_le_lin K n₁ n hK (by omega) hn))
  -- (E) the linear forms are small
  have he : ∀ n : ℕ, n₁ ≤ n → |(q n : ℝ) * Real.pi - ((-p' n : ℤ) : ℝ)| ≤
      Real.exp (-(tauE K n₁) * n + Real.log 4) := by
    intro n hn
    have hJ : ‖J534 n‖ = |((u n : ℚ) : ℝ) + ((cPS n / 2 : ℚ) : ℝ) * Real.pi| := by
      rw [(hu n).1]
      have : (((u n : ℚ) : ℂ) + ((cPS n / 2 : ℚ) : ℂ) * (Real.pi : ℂ))
          = ((((u n : ℚ) : ℝ) + ((cPS n / 2 : ℚ) : ℝ) * Real.pi : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    have hform : (q n : ℝ) * Real.pi - ((-p' n : ℤ) : ℝ)
        = (DmultK K n : ℝ) * (((u n : ℚ) : ℝ) + ((cPS n / 2 : ℚ) : ℝ) * Real.pi) := by
      rw [Int.cast_neg, ← hq n hn, ← hp' n hn]
      ring
    rw [hform, abs_mul, abs_of_pos (hD0 n), ← hJ]
    have hJn : ‖J534 n‖ ≤ 4 * Real.exp (-6.530134 * n) := by
      obtain ⟨c, u₀, G₀, hG₀, -⟩ := exists_rational_primPair n
      have h := J534_norm_le n (G := G₀) (c := (c : ℂ)) hG₀
      have hρ : rho ^ n ≤ Real.exp (-6.530134 * n) := by
        calc rho ^ n ≤ (Real.exp (-6.530134)) ^ n := pow_le_pow_left₀ rho_pos.le rho_le n
          _ = Real.exp (-6.530134 * n) := by
              rw [← Real.exp_nat_mul]
              congr 1
              ring
      linarith [mul_le_mul_of_nonneg_left hρ (by norm_num : (0 : ℝ) ≤ 4)]
    have hexp : Real.exp (sPlus K n₁ * n) * Real.exp (-6.530134 * n)
        = Real.exp (-(tauE K n₁) * n) := by
      rw [← Real.exp_add]
      congr 1
      unfold tauE
      ring
    calc (DmultK K n : ℝ) * ‖J534 n‖
        ≤ Real.exp (sPlus K n₁ * n) * (4 * Real.exp (-6.530134 * n)) :=
          mul_le_mul (hDup n hn) hJn (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-(tauE K n₁) * n + Real.log 4) := by
          rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4), ← hexp]
          ring
  -- (Q⁺) upper bound of `|q n|`
  have hqp : ∀ n : ℕ, n₁ ≤ n → |(q n : ℝ)| ≤ Real.exp (sigP K n₁ * n + 0) := by
    intro n hn
    rw [← hq n hn, abs_mul, abs_of_pos (hD0 n)]
    have hc : (0 : ℝ) < (cPS n : ℝ) := by exact_mod_cast cPS_pos n
    have hvn : |((cPS n / 2 : ℚ) : ℝ)| ≤ Real.exp (10.540357 * n) := by
      have e : ((cPS n / 2 : ℚ) : ℝ) = (cPS n : ℝ) / 2 := by push_cast; ring
      rw [e, abs_of_pos (by positivity)]
      have h37 : (cPS n : ℝ) ≤ (37811 : ℝ) ^ n := by exact_mod_cast Growth.cPS_le n
      have h37' : (37811 : ℝ) ^ n ≤ Real.exp (10.540357 * n) := by
        rw [show (10.540357 : ℝ) * n = n * 10.540357 by ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) Growth.exp_bound n
      linarith
    calc (DmultK K n : ℝ) * |((cPS n / 2 : ℚ) : ℝ)|
        ≤ Real.exp (sPlus K n₁ * n) * Real.exp (10.540357 * n) :=
          mul_le_mul (hDup n hn) hvn (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (sigP K n₁ * n + 0) := by
          rw [← Real.exp_add]
          congr 1
          unfold sigP
          ring
  -- (Q⁻) lower bound of `|q n|`
  have hqm : ∀ n : ℕ, n₁ ≤ n → Real.exp (sigM K n₁ * n - 0) ≤ |(q n : ℝ)| := by
    intro n hn
    have hnR : (n₁ : ℝ) ≤ n := by exact_mod_cast hn
    rw [← hq n hn, abs_mul, abs_of_pos (hD0 n)]
    have e : ((cPS n / 2 : ℚ) : ℝ) = (cPS n : ℝ) / 2 := by push_cast; ring
    have hc : (0 : ℝ) < (cPS n : ℝ) := by exact_mod_cast cPS_pos n
    rw [e, abs_of_pos (by positivity)]
    have hDlo : Real.exp (sMinus K n₁ * n) ≤ (DmultK K n : ℝ) :=
      (Real.exp_le_exp.2 (lin_le_Vbound K n₁ n hK (by omega) hn)).trans
        (exp_le_DmultK hB2 hB4 hB5 K n hK (le_trans h2 hn))
    have hclo := cPS_lower n (by omega)
    have hlog := log_le_lin (by linarith : (3 : ℝ) ≤ n₁) hnR
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hconst := const_le_lin (by positivity : (0 : ℝ) ≤ 3 + Real.log 2) hn₁0 hnR
    have hlin : sigM K n₁ * n ≤
        sMinus K n₁ * n + (Real.log (LamLo : ℝ) * n - Real.log n / 2 - 3) - Real.log 2 := by
      have e2 : sigM K n₁ * n = sMinus K n₁ * n + Real.log (LamLo : ℝ) * n -
          ((3 + Real.log 2) * n / n₁ + (Real.log n₁ * n / n₁) / 2) := by
        unfold sigM
        ring
      rw [e2]
      linarith
    have h2' : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
    calc Real.exp (sigM K n₁ * n - 0)
        ≤ Real.exp (sMinus K n₁ * n + (Real.log (LamLo : ℝ) * n - Real.log n / 2 - 3) -
            Real.log 2) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (sMinus K n₁ * n) *
            Real.exp (Real.log (LamLo : ℝ) * n - Real.log n / 2 - 3) / 2 := by
          rw [Real.exp_sub, Real.exp_add, h2']
      _ ≤ (DmultK K n : ℝ) * ((cPS n : ℝ) / 2) := by
          have := mul_le_mul hDlo hclo (Real.exp_pos _).le (hD0 n).le
          linarith
  -- the remaining side conditions, from the bounds at `n = n₁`
  have hq1 := hqm n₁ le_rfl
  have hq2 := hqp n₁ le_rfl
  have hσ : sigM K n₁ ≤ sigP K n₁ := by
    have h := Real.exp_le_exp.1 (hq1.trans hq2)
    have h' : sigM K n₁ * n₁ ≤ sigP K n₁ * n₁ := by linarith
    exact le_of_mul_le_mul_right h' hn₁0
  have hσp : 0 ≤ sigP K n₁ := by
    have hne : q n₁ ≠ 0 := by
      intro h0
      have h0' : (q n₁ : ℝ) = 0 := by exact_mod_cast h0
      rw [h0', abs_zero] at hq1
      exact absurd hq1 (not_le.2 (Real.exp_pos _))
    have h1' : (1 : ℝ) ≤ |(q n₁ : ℝ)| := by
      have := Int.one_le_abs hne
      exact_mod_cast this
    have h := Real.one_le_exp_iff.1 (h1'.trans hq2)
    have h' : 0 * (n₁ : ℝ) ≤ sigP K n₁ * n₁ := by linarith
    exact le_of_mul_le_mul_right h' hn₁0
  exact ⟨q, fun n => -p' n, he, hqm, hqp, hσp, hσ⟩

/-- **Effective irrationality measure of `π`, general form.** Under the published prime
estimates `HypB1`, `HypB2` (integer form), `HypB4`, `HypB5`, for every `K ≥ 1` and `n₁` with
`4K² ≤ n₁`, `1423 K ≤ n₁` and the gap condition `σ⁺ - σ⁻ < τ`, every `μ > κ` and every
`b ≥ ⌈exp (logCE/(μ - κ))⌉₊ + 1`: `|π - a/b| > b^{-μ}`, where `κ = kappaE τ σ⁺ σ⁻`,
`τ = tauE K n₁`, `σ⁺ = sigP K n₁`, `σ⁻ = sigM K n₁` and `logCE` is lane D's explicit constant with
`c_E = log 4`, `c⁺ = c⁻ = 0`. -/
theorem pi_effective_of_gap (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (K n₁ : ℕ) (hK : 1 ≤ K) (h1 : 4 * K ^ 2 ≤ n₁) (h2 : 1423 * K ≤ n₁)
    (hgap : sigP K n₁ - sigM K n₁ < tauE K n₁) :
    ∀ μ : ℝ, kappaE (tauE K n₁) (sigP K n₁) (sigM K n₁) < μ →
      ∀ b : ℕ, ⌈Real.exp (logCE (tauE K n₁) (sigP K n₁) (sigM K n₁) (Real.log 4) 0 0 n₁ /
          (μ - kappaE (tauE K n₁) (sigP K n₁) (sigM K n₁)))⌉₊ + 1 ≤ b →
        ∀ a : ℤ, (b : ℝ) ^ (-μ) < |Real.pi - a / b| := by
  intro μ hμ
  obtain ⟨q, p, he, hqm, hqp, hσp, hσ⟩ := exists_forms hB1 hB2 hB4 hB5 K n₁ hK h1 h2
  -- Lemma E, exponent form (lane D)
  have hmain := exponent_of_exp_bounds Real.pi irrational_pi q p
    (tauE K n₁) (sigP K n₁) (sigM K n₁) (Real.log 4) 0 0 n₁ hσp hσ hgap
    (Real.log_nonneg (by norm_num)) le_rfl le_rfl he hqm hqp
    (μ - kappaE (tauE K n₁) (sigP K n₁) (sigM K n₁)) (by linarith)
  intro b hb a
  have h := hmain b hb a
  rwa [show kappaE (tauE K n₁) (sigP K n₁) (sigM K n₁) +
      (μ - kappaE (tauE K n₁) (sigP K n₁) (sigM K n₁)) = μ by ring] at h

/-- **Effective irrationality measure of `π`, every `b ≥ 1`.** Under the hypotheses of
`pi_effective_of_gap`: `|π - a/b| ≥ exp (-logCE) · b^{-κ}` for every `b ≥ 1` and every `a`. -/
theorem pi_measure_of_gap (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (K n₁ : ℕ) (hK : 1 ≤ K) (h1 : 4 * K ^ 2 ≤ n₁) (h2 : 1423 * K ≤ n₁)
    (hgap : sigP K n₁ - sigM K n₁ < tauE K n₁) (b : ℕ) (hb : 1 ≤ b) (a : ℤ) :
    Real.exp (-logCE (tauE K n₁) (sigP K n₁) (sigM K n₁) (Real.log 4) 0 0 n₁) *
      (b : ℝ) ^ (-kappaE (tauE K n₁) (sigP K n₁) (sigM K n₁)) ≤ |Real.pi - a / b| := by
  obtain ⟨q, p, he, hqm, hqp, hσp, hσ⟩ := exists_forms hB1 hB2 hB4 hB5 K n₁ hK h1 h2
  exact measure_of_exp_bounds Real.pi irrational_pi q p
    (tauE K n₁) (sigP K n₁) (sigM K n₁) (Real.log 4) 0 0 n₁ hσp hσ hgap
    (Real.log_nonneg (by norm_num)) le_rfl le_rfl he hqm hqp b hb a

/-! ## 5. Numerics for `K = 256`, `n₁ = 10¹¹` -/

/-- `r_lo = log Λ_lo ≥ 10.540355` (`exp 10.540355 ≤ e¹⁰ · T₁₂(0.540355) ≤ Λ_lo`, Taylor bound
`Real.exp_bound'`, margin `0.0042`). -/
lemma log_LamLo_ge : (10.540355 : ℝ) ≤ Real.log (LamLo : ℝ) := by
  have hL : (0 : ℝ) < LamLo := by exact_mod_cast LamLo_pos
  rw [Real.le_log_iff_exp_le hL]
  have h3 : Real.exp 10.540355 = Real.exp 1 ^ 10 * Real.exp 0.540355 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    norm_num
  have h1 : Real.exp 1 ^ 10 ≤ (2.7182818286 : ℝ) ^ 10 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 10
  have h2 := Real.exp_bound' (x := 0.540355) (by norm_num) (by norm_num) (n := 12) (by norm_num)
  have hLam : ((LamLo : ℚ) : ℝ) = 41573624476644955 / 2 ^ 40 := by
    rw [LamLo]
    push_cast; ring
  rw [h3, hLam]
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
  refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

/-- `log 10¹¹ ≤ 26` (`10¹¹ ≤ 2.7182818283²⁶ ≤ e²⁶`). -/
lemma log_1e11_le : Real.log (100000000000 : ℝ) ≤ 26 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have e : Real.exp 26 = Real.exp 1 ^ 26 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [e]
  calc (100000000000 : ℝ) ≤ 2.7182818283 ^ 26 := by norm_num
    _ ≤ Real.exp 1 ^ 26 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 26

lemma sqrt_4e11_le : √(4 * (100000000000 : ℝ)) ≤ 632456 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

lemma sqrt_1e11_le : √(100000000000 : ℝ) ≤ 316228 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

lemma sqrt_three_halves_le : √(3 / 2 : ℝ) ≤ 1.2248 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

lemma sqrt_four_thirds_le : √(4 / 3 : ℝ) ≤ 1.1548 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

lemma sqrt_256 : √((256 : ℕ) : ℝ) = 16 := by
  rw [show ((256 : ℕ) : ℝ) = 16 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

lemma log_256 : Real.log ((256 : ℕ) : ℝ) = 8 * Real.log 2 := by
  rw [show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
  norm_num

lemma cast_1e11 : ((100000000000 : ℕ) : ℝ) = 100000000000 := by norm_num

lemma cast_256 : ((256 : ℕ) : ℝ) = 256 := by norm_num

/-- `ϖ_256 ≥ 0.2934382` (from lane G's `varpiK_ge`). -/
lemma varpiK_256_ge : (0.2934382 : ℝ) ≤ varpiK 256 := by
  refine le_trans ?_ (varpiK_ge 256 (by norm_num))
  norm_num

lemma SBeta_256_le : SBeta 256 ≤ 65.2248 := by
  have h := SBeta_le 256 (by norm_num)
  rw [sqrt_256] at h
  linarith [sqrt_three_halves_le]

lemma SAlpha_256_le : SAlpha 256 ≤ 65.1548 := by
  have h := SAlpha_le 256 (by norm_num)
  rw [sqrt_256] at h
  linarith [sqrt_four_thirds_le]

lemma Bsum_256_le : Bsum 256 ≤ 17.0904 := by
  have h := Bsum_le 256 (by norm_num)
  rw [log_256] at h
  have h1 := Real.log_two_lt_d9
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
  linarith

lemma Asum_256_le : Asum 256 ≤ 15.758 := by
  have h := Asum_le 256 (by norm_num)
  rw [log_256] at h
  have h1 := Real.log_two_lt_d9
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  linarith

lemma sPlus_num : sPlus 256 100000000000 ≤ (4 - varpiK 256) + 0.0004093 := by
  unfold sPlus
  rw [cast_1e11, cast_256]
  have hs1 := sqrt_4e11_le
  have hprod : √(100000000000 : ℝ) * SBeta 256 ≤ 316228 * 65.2248 :=
    mul_le_mul sqrt_1e11_le SBeta_256_le (SBeta_nonneg 256) (by norm_num)
  have hB := Bsum_256_le
  have hA := Asum_256_le
  set a := √(4 * (100000000000 : ℝ)) with ha
  set c := √(100000000000 : ℝ) * SBeta 256 with hc
  have e : 1.95 * √(100000000000 : ℝ) * SBeta 256 = 1.95 * c := by rw [hc]; ring
  rw [e]
  have hfrac : (0.94 * a + (2 * 256 - 1) + 1.95 * c) / 100000000000 ≤
      40815600 / 100000000000 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  linarith

lemma sPlus_ge : (4 - varpiK 256) ≤ sPlus 256 100000000000 := by
  unfold sPlus
  rw [cast_1e11, cast_256]
  have hs1 := Real.sqrt_nonneg (4 * (100000000000 : ℝ))
  have hprod := mul_nonneg (Real.sqrt_nonneg (100000000000 : ℝ)) (SBeta_nonneg 256)
  have hB := Bsum_nonneg 256
  have hA := Asum_nonneg 256
  set a := √(4 * (100000000000 : ℝ)) with ha
  set c := √(100000000000 : ℝ) * SBeta 256 with hc
  have e : 1.95 * √(100000000000 : ℝ) * SBeta 256 = 1.95 * c := by rw [hc]; ring
  rw [e]
  have hfrac : 0 ≤ (0.94 * a + (2 * 256 - 1) + 1.95 * c) / 100000000000 :=
    div_nonneg (by linarith) (by norm_num)
  linarith

lemma sMinus_num : (4 - varpiK 256) - 0.0004149 ≤ sMinus 256 100000000000 := by
  unfold sMinus
  rw [cast_1e11, cast_256]
  have hs1 := sqrt_4e11_le
  have hprod : √(100000000000 : ℝ) * SAlpha 256 ≤ 316228 * 65.1548 :=
    mul_le_mul sqrt_1e11_le SAlpha_256_le (SAlpha_nonneg 256) (by norm_num)
  have hB := Bsum_256_le
  have hA := Asum_256_le
  set a := √(4 * (100000000000 : ℝ)) with ha
  set c := √(100000000000 : ℝ) * SAlpha 256 with hc
  have e : 1.95 * √(100000000000 : ℝ) * SAlpha 256 = 1.95 * c := by rw [hc]; ring
  rw [e]
  have hfrac : (1.95 * a + (2 * 256 - 1) + 1.95 * c) / 100000000000 ≤
      41411500 / 100000000000 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  linarith

lemma sigM_num : sMinus 256 100000000000 + 10.540355 - 0.00000000017 ≤ sigM 256 100000000000 := by
  unfold sigM
  rw [cast_1e11]
  have h1 := log_LamLo_ge
  have h2 := log_1e11_le
  have h3 := Real.log_two_lt_d9
  linarith

/-- The gap: `τ - (σ⁺ - σ⁻) ≥ 2.82233` at `K = 256`, `n₁ = 10¹¹`. -/
lemma t_num : (2.82233 : ℝ) ≤
    tauE 256 100000000000 - (sigP 256 100000000000 - sigM 256 100000000000) := by
  have h1 := sPlus_num
  have h2 := sMinus_num
  have h3 := sigM_num
  have h4 := varpiK_256_ge
  unfold tauE sigP
  linarith

lemma sigP_num : sigP 256 100000000000 ≤ 14.247329 := by
  have h1 := sPlus_num
  have h4 := varpiK_256_ge
  unfold sigP
  linarith

lemma sigP_num_ge : 14 ≤ sigP 256 100000000000 := by
  have h1 := sPlus_ge
  have h4 := varpiK_le_const 256 (by norm_num)
  unfold sigP
  linarith

/-- `κ ≤ 6.0481` at `K = 256`, `n₁ = 10¹¹` (exact value of the bound: `6.048060…`). -/
lemma kappa_num :
    kappaE (tauE 256 100000000000) (sigP 256 100000000000) (sigM 256 100000000000) ≤ 6.0481 := by
  have ht := t_num
  have hs := sigP_num
  unfold kappaE
  have hpos : (0 : ℝ) <
      tauE 256 100000000000 - (sigP 256 100000000000 - sigM 256 100000000000) := by linarith
  have hq : sigP 256 100000000000 /
      (tauE 256 100000000000 - (sigP 256 100000000000 - sigM 256 100000000000)) ≤ 5.0481 := by
    rw [div_le_iff₀ hpos]
    linarith
  linarith

/-- `logCE ≤ 1.424733·10¹²` at `K = 256`, `n₁ = 10¹¹`. -/
lemma logCE_num :
    logCE (tauE 256 100000000000) (sigP 256 100000000000) (sigM 256 100000000000)
      (Real.log 4) 0 0 100000000000 ≤ 1.424733e12 := by
  have ht := t_num
  have hs := sigP_num
  have hs0 := sigP_num_ge
  have hk := kappa_num
  have hpos : (0 : ℝ) <
      tauE 256 100000000000 - (sigP 256 100000000000 - sigM 256 100000000000) := by linarith
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hl4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hX : (Real.log 4 + 0 + 0 + sigP 256 100000000000) /
      (tauE 256 100000000000 - (sigP 256 100000000000 - sigM 256 100000000000)) ≤ 7 := by
    rw [div_le_iff₀ hpos]
    linarith
  have hX0 : 0 ≤ (Real.log 4 + 0 + 0 + sigP 256 100000000000) /
      (tauE 256 100000000000 - (sigP 256 100000000000 - sigM 256 100000000000)) :=
    div_nonneg (by linarith) hpos.le
  unfold logCE
  rw [cast_1e11]
  have hp1 := mul_le_mul hk hl2.le hl2' (by norm_num : (0 : ℝ) ≤ 6.0481)
  have hp2 := mul_le_mul hs (by linarith : (100000000000 : ℝ) + 2 + (Real.log 4 + 0 + 0 +
      sigP 256 100000000000) /
      (tauE 256 100000000000 - (sigP 256 100000000000 - sigM 256 100000000000)) ≤
      100000000000 + 2 + 7) (by linarith) (by norm_num : (0 : ℝ) ≤ 14.247329)
  linarith

/-! ## 6. The numeric corollaries -/

/-- **`μ = 6.05` with an explicit threshold.** Under the published prime estimates `HypB1`,
`HypB2` (integer form), `HypB4`, `HypB5`: for every `b ≥ ⌈exp (7.5·10¹⁴)⌉₊ + 1` and every `a`,
`|π - a/b| > b^{-6.05}`. (`K = 256`, `n₁ = 10¹¹`, `κ ≤ 6.0481`, `logCE ≤ 1.424733·10¹²`,
`logCE/(6.05 - κ) ≤ 1.424733·10¹²/0.0019 ≤ 7.5·10¹⁴`.) -/
theorem pi_effective_6_05 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, ⌈Real.exp 7.5e14⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.05 : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  have ht := t_num
  have hk := kappa_num
  have hL := logCE_num
  have hgap : sigP 256 100000000000 - sigM 256 100000000000 < tauE 256 100000000000 := by
    linarith
  refine pi_effective_of_gap hB1 hB2 hB4 hB5 256 100000000000 (by norm_num) (by norm_num)
    (by norm_num) hgap 6.05 (by linarith) b (le_trans ?_ hb) a
  apply Nat.add_le_add_right
  apply Nat.ceil_le_ceil
  apply Real.exp_le_exp.2
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- **`μ = 6.1` with an explicit threshold**: `|π - a/b| > b^{-6.1}` for every
`b ≥ ⌈exp (2.75·10¹³)⌉₊ + 1` (same constants; `1.424733·10¹²/0.0519 ≤ 2.75·10¹³`). -/
theorem pi_effective_6_1 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, ⌈Real.exp 2.75e13⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.1 : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  have ht := t_num
  have hk := kappa_num
  have hL := logCE_num
  have hgap : sigP 256 100000000000 - sigM 256 100000000000 < tauE 256 100000000000 := by
    linarith
  refine pi_effective_of_gap hB1 hB2 hB4 hB5 256 100000000000 (by norm_num) (by norm_num)
    (by norm_num) hgap 6.1 (by linarith) b (le_trans ?_ hb) a
  apply Nat.add_le_add_right
  apply Nat.ceil_le_ceil
  apply Real.exp_le_exp.2
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- **Every `b ≥ 1`, explicit constant.** `|π - a/b| ≥ exp (-1.424733·10¹²) · b^{-6.0481}` for
every `b ≥ 1` and every `a` (`K = 256`, `n₁ = 10¹¹`). -/
theorem pi_measure_6_0481 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (b : ℕ) (hb : 1 ≤ b) (a : ℤ) :
    Real.exp (-1.424733e12) * (b : ℝ) ^ (-(6.0481 : ℝ)) ≤ |Real.pi - a / b| := by
  have ht := t_num
  have hk := kappa_num
  have hL := logCE_num
  have hgap : sigP 256 100000000000 - sigM 256 100000000000 < tauE 256 100000000000 := by
    linarith
  have h := pi_measure_of_gap hB1 hB2 hB4 hB5 256 100000000000 (by norm_num) (by norm_num)
    (by norm_num) hgap b hb a
  refine le_trans ?_ h
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  apply mul_le_mul (Real.exp_le_exp.2 (by linarith)) _ (by positivity) (Real.exp_pos _).le
  exact Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)

/-! ## 7. The gap condition for every `1 ≤ K ≤ 10⁹`, and the general theorem -/

/-- `ϖ_K ≥ 0`: every window term `3/(3k+2) - 4/(4k+3)`, `5/(5k+1) - 4/(4k+1)` is positive. -/
lemma varpiK_nonneg (K : ℕ) : 0 ≤ varpiK K := by
  unfold varpiK
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro k _
    have h1 : (3 : ℝ) * k + 2 ≠ 0 := by positivity
    have h2 : (4 : ℝ) * k + 3 ≠ 0 := by positivity
    rw [div_sub_div _ _ h1 h2]
    apply div_nonneg
    · nlinarith
    · positivity
  · apply Finset.sum_nonneg
    intro k _
    have h1 : (5 : ℝ) * k + 1 ≠ 0 := by positivity
    have h2 : (4 : ℝ) * k + 1 ≠ 0 := by positivity
    rw [div_sub_div _ _ h1 h2]
    apply div_nonneg
    · nlinarith
    · positivity

/-- `log K ≤ 21` for `1 ≤ K ≤ 10⁹` (`10⁹ ≤ 2.7182818283²¹ ≤ e²¹`). -/
lemma log_le_21 {K : ℕ} (hK : 1 ≤ K) (hK9 : K ≤ 10 ^ 9) : Real.log K ≤ 21 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  rw [Real.log_le_iff_le_exp hK0]
  have e : Real.exp 21 = Real.exp 1 ^ 21 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [e]
  have hK9' : (K : ℝ) ≤ 10 ^ 9 := by exact_mod_cast hK9
  calc (K : ℝ) ≤ 10 ^ 9 := hK9'
    _ ≤ 2.7182818283 ^ 21 := by norm_num
    _ ≤ Real.exp 1 ^ 21 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 21

/-- **The gap condition** `σ⁺ - σ⁻ < τ` holds for every `1 ≤ K ≤ 10⁹` and every `n₁ ≥ 1423 K`.
Crude bounds suffice: `ϖ_K ≥ 0`, `√n₁ ≤ n₁/37`, `√(n₁ K) ≤ n₁/37`, the sublinear parts of
`s₊`, `s₋` are `≤ 0.33`, `≤ 0.38`, `B(K), A(K) ≤ 48`, `(3 + log 2 + (log n₁)/2)/n₁ ≤ 0.51`,
`log Λ_lo ≥ 10.540355`; then `σ⁺ - σ⁻ - τ ≤ -0.98`. (For astronomically large `K` the condition
fails: the terms `≈ 8·10⁻⁸ n log K` of `U`, `V` grow without bound.) -/
lemma gap_of_le (K n₁ : ℕ) (hK : 1 ≤ K) (hK9 : K ≤ 10 ^ 9) (h2 : 1423 * K ≤ n₁) :
    sigP K n₁ - sigM K n₁ < tauE K n₁ := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hn : (1423 : ℝ) * K ≤ n₁ := by exact_mod_cast h2
  have hn0 : (1423 : ℝ) ≤ n₁ := by linarith
  have hpos : (0 : ℝ) < n₁ := by linarith
  have hs0 : 0 ≤ √(n₁ : ℝ) := Real.sqrt_nonneg _
  have hA1 : √(n₁ : ℝ) ≤ n₁ / 37 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hA4 : √(4 * (n₁ : ℝ)) ≤ 2 * (n₁ / 37) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hA2 : √(n₁ : ℝ) * √(K : ℝ) ≤ n₁ / 37 := by
    rw [← Real.sqrt_mul hpos.le, Real.sqrt_le_left (by positivity)]
    have h1369 : (1369 : ℝ) * K ≤ n₁ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1369 hpos.le]
  have hSB : √(n₁ : ℝ) * SBeta K ≤ 1.2248 * (n₁ / 37) + 4 * (n₁ / 37) := by
    have h := mul_le_mul_of_nonneg_left (SBeta_le K hK) hs0
    have h' := mul_le_mul_of_nonneg_left sqrt_three_halves_le hs0
    set r := √(3 / 2 : ℝ)
    set sK := √(K : ℝ)
    nlinarith
  have hSA : √(n₁ : ℝ) * SAlpha K ≤ 1.1548 * (n₁ / 37) + 4 * (n₁ / 37) := by
    have h := mul_le_mul_of_nonneg_left (SAlpha_le K hK) hs0
    have h' := mul_le_mul_of_nonneg_left sqrt_four_thirds_le hs0
    set r := √(4 / 3 : ℝ)
    set sK := √(K : ℝ)
    nlinarith
  have hsubP : (0.94 * √(4 * (n₁ : ℝ)) + (2 * K - 1) + 1.95 * √(n₁ : ℝ) * SBeta K) / n₁ ≤
      0.33 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have hsubM : (1.95 * √(4 * (n₁ : ℝ)) + (2 * K - 1) + 1.95 * √(n₁ : ℝ) * SAlpha K) / n₁ ≤
      0.38 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have hlogK := log_le_21 hK hK9
  have hB : Bsum K ≤ 48 := by
    have h := Bsum_le K hK
    have h2' := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  have hA : Asum K ≤ 48 := by
    have h := Asum_le K hK
    have h2' := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hE : (3 + Real.log 2 + Real.log n₁ / 2) / n₁ ≤ 0.51 := by
    rw [div_le_iff₀ hpos]
    have h1 := Real.log_le_sub_one_of_pos hpos
    have h2' := Real.log_two_lt_d9
    linarith
  have hv := varpiK_nonneg K
  have hr := log_LamLo_ge
  unfold sigP sigM tauE sPlus sMinus
  set P := (0.94 * √(4 * (n₁ : ℝ)) + (2 * K - 1) + 1.95 * √(n₁ : ℝ) * SBeta K) / n₁ with hP
  set M := (1.95 * √(4 * (n₁ : ℝ)) + (2 * K - 1) + 1.95 * √(n₁ : ℝ) * SAlpha K) / n₁ with hM
  set E := (3 + Real.log 2 + Real.log n₁ / 2) / n₁ with hE'
  linarith

/-- **Effective irrationality measure of `π`** (the general theorem, in the form of the brief).
Under the published prime estimates `HypB1`, `HypB2` (integer form), `HypB4`, `HypB5`: for all
`K, n₁` with `1 ≤ K ≤ 10⁹`, `4K² ≤ n₁`, `1423 K ≤ n₁`, and
`τ = 6.530134 - s₊`, `σ⁺ = s₊ + 10.540357`, `σ⁻ = s₋ + log Λ_lo - (3 + log 2 + (log n₁)/2)/n₁`,
`c_E = log 4`, `c⁺ = c⁻ = 0` (`s₊ = sPlus K n₁`, `s₋ = sMinus K n₁`, explicit real expressions
of `K`, `n₁`): for every `μ > κ = kappaE τ σ⁺ σ⁻ = 1 + σ⁺/(τ - (σ⁺ - σ⁻))`, every
`b ≥ ⌈exp (logCE/(μ - κ))⌉₊ + 1` and every integer `a`, `|π - a/b| > b^{-μ}`. -/
theorem pi_effective (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (K n₁ : ℕ) (hK : 1 ≤ K) (hK9 : K ≤ 10 ^ 9) (h1 : 4 * K ^ 2 ≤ n₁) (h2 : 1423 * K ≤ n₁)
    (τ σp σm cE cp cm : ℝ) (hτ : τ = 6.530134 - sPlus K n₁)
    (hσp : σp = sPlus K n₁ + 10.540357)
    (hσm : σm = sMinus K n₁ + Real.log (LamLo : ℝ) - (3 + Real.log 2 + Real.log n₁ / 2) / n₁)
    (hcE : cE = Real.log 4) (hcp : cp = 0) (hcm : cm = 0) :
    ∀ μ : ℝ, kappaE τ σp σm < μ →
      ∀ b : ℕ, ⌈Real.exp (logCE τ σp σm cE cp cm n₁ / (μ - kappaE τ σp σm))⌉₊ + 1 ≤ b →
        ∀ a : ℤ, (b : ℝ) ^ (-μ) < |Real.pi - a / b| := by
  subst hτ hσp hσm hcE hcp hcm
  exact pi_effective_of_gap hB1 hB2 hB4 hB5 K n₁ hK h1 h2 (gap_of_le K n₁ hK hK9 h2)

/-! ## 8. Explicit `b₀(μ)` for every `μ > 6.0481`; thresholds as powers of ten -/

/-- **Every `μ > 6.0481`, explicit threshold.** Under `HypB1`, `HypB2` (integer form), `HypB4`,
`HypB5`: `|π - a/b| > b^{-μ}` for every `b ≥ ⌈exp (1.424733·10¹² / (μ - 6.0481))⌉₊ + 1`
(`K = 256`, `n₁ = 10¹¹`). -/
theorem pi_effective_explicit (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (μ : ℝ) (hμ : 6.0481 < μ) :
    ∀ b : ℕ, ⌈Real.exp (1.424733e12 / (μ - 6.0481))⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-μ) < |Real.pi - a / b| := by
  intro b hb a
  have ht := t_num
  have hk := kappa_num
  have hL := logCE_num
  have hgap : sigP 256 100000000000 - sigM 256 100000000000 < tauE 256 100000000000 := by
    linarith
  refine pi_effective_of_gap hB1 hB2 hB4 hB5 256 100000000000 (by norm_num) (by norm_num)
    (by norm_num) hgap μ (by linarith) b (le_trans ?_ hb) a
  apply Nat.add_le_add_right
  apply Nat.ceil_le_ceil
  apply Real.exp_le_exp.2
  exact div_le_div₀ (by norm_num) hL (by linarith) (by linarith)

/-- `log 10 ≥ 2.302` (`exp 2.302 ≤ e² · T₈(0.302) ≤ 10`). -/
lemma log_ten_ge : (2.302 : ℝ) ≤ Real.log 10 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h3 : Real.exp 2.302 = Real.exp 1 ^ 2 * Real.exp 0.302 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    norm_num
  have h1 : Real.exp 1 ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2
  have h2 := Real.exp_bound' (x := 0.302) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  rw [h3]
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
  refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

/-- `⌈exp c⌉₊ + 1 ≤ 10 ^ m` whenever `0 ≤ c` and `c + 2 ≤ 2.302 m` (the power is never
evaluated). -/
lemma ceil_exp_add_one_le_pow (c : ℝ) (m : ℕ) (hc : 0 ≤ c) (h : c + 2 ≤ 2.302 * m) :
    ⌈Real.exp c⌉₊ + 1 ≤ 10 ^ m := by
  have hlog := log_ten_ge
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h10 : ((10 ^ m : ℕ) : ℝ) = Real.exp (m * Real.log 10) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num
  have h1 : Real.exp c + 2 ≤ Real.exp (c + 2) := by
    rw [Real.exp_add]
    have hc1 : (1 : ℝ) ≤ Real.exp c := Real.one_le_exp hc
    have he : (2 : ℝ) + 1 ≤ Real.exp 2 := Real.add_one_le_exp 2
    nlinarith
  have h2 : Real.exp (c + 2) ≤ Real.exp (m * Real.log 10) := Real.exp_le_exp.2 (by nlinarith)
  have h3 : (⌈Real.exp c⌉₊ : ℝ) < Real.exp c + 1 := Nat.ceil_lt_add_one (Real.exp_pos c).le
  have h4 : ((⌈Real.exp c⌉₊ + 1 : ℕ) : ℝ) ≤ ((10 ^ m : ℕ) : ℝ) := by
    rw [h10, Nat.cast_add, Nat.cast_one]
    linarith
  exact Nat.cast_le.mp h4

/-- **`μ = 6.05`, power-of-ten threshold**: `|π - a/b| > b^{-6.05}` for every
`b ≥ 10^(3.26·10¹⁴)`. -/
theorem pi_effective_6_05_pow10 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ 326000000000000 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.05 : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  refine pi_effective_6_05 hB1 hB2 hB4 hB5 b (le_trans ?_ hb) a
  apply ceil_exp_add_one_le_pow _ _ (by norm_num)
  norm_num

/-- **`μ = 6.1`, power-of-ten threshold**: `|π - a/b| > b^{-6.1}` for every
`b ≥ 10^(1.195·10¹³)`. -/
theorem pi_effective_6_1_pow10 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ 11950000000000 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.1 : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  refine pi_effective_6_1 hB1 hB2 hB4 hB5 b (le_trans ?_ hb) a
  apply ceil_exp_add_one_le_pow _ _ (by norm_num)
  norm_num

end PiMeasure.Effective

#print axioms PiMeasure.Effective.exists_forms
#print axioms PiMeasure.Effective.pi_effective_of_gap
#print axioms PiMeasure.Effective.pi_measure_of_gap
#print axioms PiMeasure.Effective.gap_of_le
#print axioms PiMeasure.Effective.pi_effective
#print axioms PiMeasure.Effective.kappa_num
#print axioms PiMeasure.Effective.logCE_num
#print axioms PiMeasure.Effective.pi_effective_6_05
#print axioms PiMeasure.Effective.pi_effective_6_1
#print axioms PiMeasure.Effective.pi_measure_6_0481
#print axioms PiMeasure.Effective.pi_effective_explicit
#print axioms PiMeasure.Effective.pi_effective_6_05_pow10
#print axioms PiMeasure.Effective.pi_effective_6_1_pow10
