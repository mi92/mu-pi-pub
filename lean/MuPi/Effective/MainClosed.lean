import MuPi.Effective.Main
import MuPi.Effective.HataEffectiveSharp

set_option linter.style.longLine false

/-!
# Closed forms with `κ₀ < 6.0446`, and a chain of uniform exponents (round A-R680, lane H)

Sharper ingredients than in `Effective/Main.lean`:
* `cPS_le_LamHi_pow`, `cPS_upper`: `c_n ≤ Λ_hiⁿ = exp (log Λ_hi · n)` for `n ≥ 3` (lane F's `band`:
  `c_{k+1} ≤ U_k c_k ≤ Λ_hi c_k`, and `c_3 ≤ Λ_hi³`), so `σ⁺` uses `log Λ_hi ≤ 10.54035512`
  instead of `10.540357`;
* `rho_le_sharp`: `ρ ≤ e^{-6.5301349}` (`-log ρ = 6.53013493…`; `rho_le` has `6.530134`);
* `log Λ_lo ≥ 10.5403551`, `log Λ_hi ≤ 10.54035512`, and sharp `log (3/2)`, `log 5`, `log (4/3)`.

With `τ = tauC K n₁ = 6.5301349 - s₊`, `σ⁺ = sigPC K n₁ = s₊ + log Λ_hi`, `σ⁻ = sigM K n₁`:
* `exists_forms_closed` — the K2H forms with these log-linear bounds;
* `pi_effective_closed_of` / `pi_effective_closed` — the closed form (lane D's corollary)
  `|π - a/b| > b^{-μ}` for every `μ > κ₀` and every `b ≥ ⌈exp (Λ₀/(μ - κ₀))⌉₊ + 1`, at
  `K = 2¹⁹`, `n₁ = 10³⁰`;
* `pi_effective_range` — the sharpened form (`HataEffectiveSharp.lean`): `|π - a/b| > b^{-μ}` for
  every `b ≥ ⌈exp T⌉₊ + 1` once `τ n₁ ≤ T` and `Λ' ≤ (μ - κ₀) T`; instances
  `pi_effective_range_r7 … _r30` (and `…_pow10` forms with thresholds `10^m`).

All statements assume lane G's `HypB1`, `HypB2` (integer form), `HypB4`, `HypB5`.
-/

open Real

namespace PiMeasure.Effective

/-! ## 1. Sharper ingredients -/

/-- `c_n ≤ Λ_hiⁿ` for every `n ≥ 3`: `c_{k+1} ≤ U_k c_k ≤ Λ_hi c_k` (`band`; `U_k ≤ Λ_hi` since
`1/k² ≤ 1/(2k)`), and `c_3 = 6099036995857 ≤ Λ_hi³`. -/
theorem cPS_le_LamHi_pow (n : ℕ) (hn : 3 ≤ n) : cPS n ≤ LamHi ^ n := by
  induction n, hn using Nat.le_induction with
  | base => rw [cPS_three]; norm_num [LamHi]
  | succ k hk ih =>
    have hb := (band k hk).1.2
    have hk' : (3 : ℚ) ≤ k := by exact_mod_cast hk
    have hf : 1 - 1 / (2 * (k : ℚ)) + 1 / (k : ℚ) ^ 2 ≤ 1 := by
      have h1 : 1 / (k : ℚ) ^ 2 ≤ 1 / (2 * (k : ℚ)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith
    have hUb : Ub k ≤ LamHi := by
      unfold Ub
      exact mul_le_of_le_one_right LamHi_pos.le hf
    have hc : 0 ≤ cPS k := (cPS_pos k).le
    calc cPS (k + 1) ≤ Ub k * cPS k := hb
      _ ≤ LamHi * cPS k := mul_le_mul_of_nonneg_right hUb hc
      _ ≤ LamHi * LamHi ^ k := mul_le_mul_of_nonneg_left ih LamHi_pos.le
      _ = LamHi ^ (k + 1) := by ring

/-- **Upper half of THEOREM C (constant `C = 0`)**: `c_n ≤ exp (log Λ_hi · n + 0)`, `n ≥ 3`. -/
theorem cPS_upper (n : ℕ) (hn : 3 ≤ n) :
    (cPS n : ℝ) ≤ Real.exp (Real.log (LamHi : ℝ) * n + 0) := by
  have h := cPS_le_LamHi_pow n hn
  have hL : (0 : ℝ) < LamHi := by exact_mod_cast LamHi_pos
  rw [add_zero, mul_comm, Real.exp_nat_mul, Real.exp_log hL]
  exact_mod_cast h

/-- `ρ ≤ e^{-6.5301349}` (`exp 6.5301349 ≤ e⁶ · T₁₄(0.5301349) ≤ 10⁹/1458809`). -/
lemma rho_le_sharp : rho ≤ Real.exp (-6.5301349) := by
  have h : Real.exp 6.5301349 ≤ 1000000000 / 1458809 := by
    have h3 : Real.exp 6.5301349 = Real.exp 1 ^ 6 * Real.exp 0.5301349 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      norm_num
    have h1 : Real.exp 1 ^ 6 ≤ (2.7182818286 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 6
    have h2 := Real.exp_bound' (x := 0.5301349) (by norm_num) (by norm_num) (n := 14) (by norm_num)
    rw [h3]
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  unfold rho
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  linarith

/-- `log Λ_lo ≥ 10.5403551`. -/
lemma log_LamLo_ge7 : (10.5403551 : ℝ) ≤ Real.log (LamLo : ℝ) := by
  have hL : (0 : ℝ) < LamLo := by exact_mod_cast LamLo_pos
  rw [Real.le_log_iff_exp_le hL]
  have h3 : Real.exp 10.5403551 = Real.exp 1 ^ 10 * Real.exp 0.5403551 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    norm_num
  have h1 : Real.exp 1 ^ 10 ≤ (2.7182818286 : ℝ) ^ 10 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 10
  have h2 := Real.exp_bound' (x := 0.5403551) (by norm_num) (by norm_num) (n := 14) (by norm_num)
  have hLam : ((LamLo : ℚ) : ℝ) = 41573624476644955 / 2 ^ 40 := by
    rw [LamLo]
    push_cast; ring
  rw [h3, hLam]
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
  refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

/-- `log Λ_hi ≤ 10.54035512` (`Λ_hi ≤ 2.7182818283¹⁰ · Σ_{i<16} 0.54035512^i/i! ≤ e^{10.54035512}`). -/
lemma log_LamHi_le : Real.log (LamHi : ℝ) ≤ 10.54035512 := by
  have hL : (0 : ℝ) < LamHi := by exact_mod_cast LamHi_pos
  rw [Real.log_le_iff_le_exp hL]
  have h3 : Real.exp 10.54035512 = Real.exp 1 ^ 10 * Real.exp 0.54035512 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    norm_num
  have h1 : (2.7182818283 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 10
  have h2 : ∑ i ∈ Finset.range 16, (0.54035512 : ℝ) ^ i / (i.factorial : ℝ) ≤
      Real.exp 0.54035512 := Real.sum_le_exp_of_nonneg (by norm_num) 16
  have hLam : ((LamHi : ℚ) : ℝ) = 41573624476644956 / 2 ^ 40 := by
    rw [LamHi]
    push_cast; ring
  rw [h3, hLam]
  refine le_trans ?_ (mul_le_mul h1 h2 (Finset.sum_nonneg fun i _ => by positivity)
    (by positivity))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

lemma log_three_halves_le' : Real.log (3 / 2) ≤ 0.4054652 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 20)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

lemma log_five_le' : Real.log 5 ≤ 1.609438 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 20)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

lemma log_four_thirds_le' : Real.log (4 / 3) ≤ 0.2876821 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 20)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

lemma log_four_le : Real.log 4 ≤ 1.3862943616 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h]
  linarith [Real.log_two_lt_d9]

lemma log_ten_le : Real.log 10 ≤ 2.302586 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 25)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

/-! ## 1b. A sharp lower bound for `ϖ_K` (second-order telescoping, loss `≈ 10⁻⁹`) -/

/-- `T_a(x) = (1/12)/(x + 5/24) - (143/20736)/(x + 5/24)³`. -/
noncomputable def Ta (x : ℝ) : ℝ := (1 / 12) / (x + 5 / 24) - (143 / 20736) / (x + 5 / 24) ^ 3

/-- `T_b(x) = (1/20)/(x - 11/40) - (133/32000)/(x - 11/40)³`. -/
noncomputable def Tb (x : ℝ) : ℝ := (1 / 20) / (x - 11 / 40) - (133 / 32000) / (x - 11 / 40) ^ 3

/-- `3/(3x+2) - 4/(4x+3) - (T_a(x) - T_a(x+1)) = γ((3h+1)u + h)/(u³(u+h)) ≥ 0`,
`u = (x+5/24)(x+29/24)`, `h = 143/576`, `γ = h/36`. -/
lemma tele_a (x : ℝ) (hx : 0 ≤ x) : Ta x - Ta (x + 1) ≤ 3 / (3 * x + 2) - 4 / (4 * x + 3) := by
  have h1 : (0 : ℝ) < x + 5 / 24 := by linarith
  have h2 : (0 : ℝ) < x + 1 + 5 / 24 := by linarith
  have h3 : (0 : ℝ) < 3 * x + 2 := by linarith
  have h4 : (0 : ℝ) < 4 * x + 3 := by linarith
  have hu : (0 : ℝ) < (x + 5 / 24) * (x + 29 / 24) := by positivity
  have hu' : (0 : ℝ) < (x + 5 / 24) * (x + 29 / 24) + 143 / 576 := by positivity
  have h1' := h1.ne'
  have h2' := h2.ne'
  have h3' := h3.ne'
  have h4' := h4.ne'
  have hu1 := hu.ne'
  have hu2 := hu'.ne'
  rw [← sub_nonneg]
  have key : 3 / (3 * x + 2) - 4 / (4 * x + 3) - (Ta x - Ta (x + 1)) =
      (143 / 20736) * ((335 / 192) * ((x + 5 / 24) * (x + 29 / 24)) + 143 / 576) /
        (((x + 5 / 24) * (x + 29 / 24)) ^ 3 * ((x + 5 / 24) * (x + 29 / 24) + 143 / 576)) := by
    unfold Ta
    field_simp
    ring
  rw [key]
  positivity

/-- The same for `5/(5x+1) - 4/(4x+1)` (`x ≥ 1`), with `x - 11/40`, `h' = 399/1600`, `γ' = h'/60`. -/
lemma tele_b (x : ℝ) (hx : 1 ≤ x) : Tb x - Tb (x + 1) ≤ 5 / (5 * x + 1) - 4 / (4 * x + 1) := by
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y + 1 := ⟨x - 1, by linarith, by ring⟩
  have h1 : (0 : ℝ) < y + 1 - 11 / 40 := by linarith
  have h2 : (0 : ℝ) < y + 1 + 1 - 11 / 40 := by linarith
  have h3 : (0 : ℝ) < 5 * (y + 1) + 1 := by linarith
  have h4 : (0 : ℝ) < 4 * (y + 1) + 1 := by linarith
  have hv : (0 : ℝ) < (y + 29 / 40) * (y + 69 / 40) := by positivity
  have hv' : (0 : ℝ) < (y + 29 / 40) * (y + 69 / 40) + 399 / 1600 := by positivity
  have h1' := h1.ne'
  have h2' := h2.ne'
  have h3' := h3.ne'
  have h4' := h4.ne'
  have hv1 := hv.ne'
  have hv2 := hv'.ne'
  have hz1 : (0 : ℝ) < y + 29 / 40 := by linarith
  have hz2 : (0 : ℝ) < y + 69 / 40 := by linarith
  have hz1' := hz1.ne'
  have hz2' := hz2.ne'
  rw [← sub_nonneg]
  have key : 5 / (5 * (y + 1) + 1) - 4 / (4 * (y + 1) + 1) - (Tb (y + 1) - Tb (y + 1 + 1)) =
      (133 / 32000) * ((2797 / 1600) * ((y + 29 / 40) * (y + 69 / 40)) + 399 / 1600) /
        (((y + 29 / 40) * (y + 69 / 40)) ^ 3 * ((y + 29 / 40) * (y + 69 / 40) + 399 / 1600)) := by
    unfold Tb
    rw [show y + 1 - 11 / 40 = y + 29 / 40 by ring, show y + 1 + 1 - 11 / 40 = y + 69 / 40 by ring]
    field_simp
    ring
  rw [key]
  positivity

lemma tail_a (N K : ℕ) (hNK : N ≤ K) :
    Ta N - Ta K ≤ ∑ k ∈ Finset.Ico N K, ((3 : ℝ) / (3 * k + 2) - 4 / (4 * k + 3)) := by
  induction K, hNK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [Finset.sum_Ico_succ_top hK]
    have h := tele_a (K : ℝ) (Nat.cast_nonneg K)
    have e : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    rw [e]
    linarith

lemma tail_b (N K : ℕ) (hN : 1 ≤ N) (hNK : N ≤ K) :
    Tb N - Tb K ≤ ∑ k ∈ Finset.Ico N K, ((5 : ℝ) / (5 * k + 1) - 4 / (4 * k + 1)) := by
  induction K, hNK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [Finset.sum_Ico_succ_top hK]
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast le_trans hN hK
    have h := tele_b (K : ℝ) hK1
    have e : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    rw [e]
    linarith

lemma head_20 : (0.287302709637 : ℝ) ≤
    ∑ k ∈ Finset.range 20, ((3 : ℝ) / (3 * k + 2) - 4 / (4 * k + 3)) +
      ∑ k ∈ Finset.Ico (1 : ℕ) 20, ((5 : ℝ) / (5 * k + 1) - 4 / (4 * k + 1)) := by
  norm_num [Finset.sum_range_succ, Finset.sum_Ico_eq_sum_range]

/-- **Sharp lower bound for `ϖ_K`**: `0.29395989801 - T_a(K) - T_b(K) ≤ ϖ_K` for `K ≥ 20`
(head of 20 terms exact, tails by `tele_a`, `tele_b`; at `K = 2¹⁹` the loss is `1.2·10⁻⁹`, against
`8.9·10⁻⁷` for `varpiK_ge`). -/
theorem varpiK_ge_sharp (K : ℕ) (hK : 20 ≤ K) :
    (0.29395989801 : ℝ) - Ta K - Tb K ≤ varpiK K := by
  have hsa : ∑ k ∈ Finset.range K, ((3 : ℝ) / (3 * k + 2) - 4 / (4 * k + 3)) =
      ∑ k ∈ Finset.range 20, ((3 : ℝ) / (3 * k + 2) - 4 / (4 * k + 3)) +
        ∑ k ∈ Finset.Ico 20 K, ((3 : ℝ) / (3 * k + 2) - 4 / (4 * k + 3)) :=
    (Finset.sum_range_add_sum_Ico _ hK).symm
  have hsb : ∑ k ∈ Finset.Ico 1 K, ((5 : ℝ) / (5 * k + 1) - 4 / (4 * k + 1)) =
      ∑ k ∈ Finset.Ico (1 : ℕ) 20, ((5 : ℝ) / (5 * k + 1) - 4 / (4 * k + 1)) +
        ∑ k ∈ Finset.Ico 20 K, ((5 : ℝ) / (5 * k + 1) - 4 / (4 * k + 1)) :=
    (Finset.sum_Ico_consecutive _ (by norm_num) hK).symm
  have ha := tail_a 20 K hK
  have hb := tail_b 20 K (by norm_num) hK
  have hh := head_20
  have hT20 : (0.29395989801 : ℝ) ≤ 0.287302709637 + Ta ((20 : ℕ) : ℝ) + Tb ((20 : ℕ) : ℝ) := by
    unfold Ta Tb
    norm_num
  unfold varpiK
  rw [hsa, hsb]
  linarith

/-! ## 2. The constants and the forms -/

/-- `τ = 6.5301349 - s₊` (`rho_le_sharp`). -/
noncomputable def tauC (K n₁ : ℕ) : ℝ := 6.5301349 - sPlus K n₁

/-- `σ⁺ = s₊ + log Λ_hi` (`cPS_upper`). -/
noncomputable def sigPC (K n₁ : ℕ) : ℝ := sPlus K n₁ + Real.log (LamHi : ℝ)

/-- The K2H forms with the sharper constants: for `n ≥ n₁`,
`|q n π - p n| ≤ exp (-τ n + log 4)`, `exp (σ⁻ n) ≤ |q n| ≤ exp (σ⁺ n)`, `τ = tauC K n₁`,
`σ⁺ = sigPC K n₁`, `σ⁻ = sigM K n₁`; and `0 ≤ σ⁺`, `σ⁻ ≤ σ⁺` (as `exists_forms`). -/
theorem exists_forms_closed (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (K n₁ : ℕ) (hK : 1 ≤ K) (h1 : 4 * K ^ 2 ≤ n₁) (h2 : 1423 * K ≤ n₁) :
    ∃ q p : ℕ → ℤ,
      (∀ n : ℕ, n₁ ≤ n →
        |(q n : ℝ) * Real.pi - p n| ≤ Real.exp (-(tauC K n₁) * n + Real.log 4)) ∧
      (∀ n : ℕ, n₁ ≤ n → Real.exp (sigM K n₁ * n - 0) ≤ |(q n : ℝ)|) ∧
      (∀ n : ℕ, n₁ ≤ n → |(q n : ℝ)| ≤ Real.exp (sigPC K n₁ * n + 0)) ∧
      0 ≤ sigPC K n₁ ∧ sigM K n₁ ≤ sigPC K n₁ := by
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
      Real.exp (-(tauC K n₁) * n + Real.log 4) := by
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
    have hJn : ‖J534 n‖ ≤ 4 * Real.exp (-6.5301349 * n) := by
      obtain ⟨c, u₀, G₀, hG₀, -⟩ := exists_rational_primPair n
      have h := J534_norm_le n (G := G₀) (c := (c : ℂ)) hG₀
      have hρ : rho ^ n ≤ Real.exp (-6.5301349 * n) := by
        calc rho ^ n ≤ (Real.exp (-6.5301349)) ^ n := pow_le_pow_left₀ rho_pos.le rho_le_sharp n
          _ = Real.exp (-6.5301349 * n) := by
              rw [← Real.exp_nat_mul]
              congr 1
              ring
      linarith [mul_le_mul_of_nonneg_left hρ (by norm_num : (0 : ℝ) ≤ 4)]
    have hexp : Real.exp (sPlus K n₁ * n) * Real.exp (-6.5301349 * n)
        = Real.exp (-(tauC K n₁) * n) := by
      rw [← Real.exp_add]
      congr 1
      unfold tauC
      ring
    calc (DmultK K n : ℝ) * ‖J534 n‖
        ≤ Real.exp (sPlus K n₁ * n) * (4 * Real.exp (-6.5301349 * n)) :=
          mul_le_mul (hDup n hn) hJn (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-(tauC K n₁) * n + Real.log 4) := by
          rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4), ← hexp]
          ring
  -- (Q⁺) upper bound of `|q n|`
  have hqp : ∀ n : ℕ, n₁ ≤ n → |(q n : ℝ)| ≤ Real.exp (sigPC K n₁ * n + 0) := by
    intro n hn
    rw [← hq n hn, abs_mul, abs_of_pos (hD0 n)]
    have hc : (0 : ℝ) < (cPS n : ℝ) := by exact_mod_cast cPS_pos n
    have hvn : |((cPS n / 2 : ℚ) : ℝ)| ≤ Real.exp (Real.log (LamHi : ℝ) * n) := by
      have e : ((cPS n / 2 : ℚ) : ℝ) = (cPS n : ℝ) / 2 := by push_cast; ring
      rw [e, abs_of_pos (by positivity)]
      have h37 := cPS_upper n (by omega)
      rw [add_zero] at h37
      linarith
    calc (DmultK K n : ℝ) * |((cPS n / 2 : ℚ) : ℝ)|
        ≤ Real.exp (sPlus K n₁ * n) * Real.exp (Real.log (LamHi : ℝ) * n) :=
          mul_le_mul (hDup n hn) hvn (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (sigPC K n₁ * n + 0) := by
          rw [← Real.exp_add]
          congr 1
          unfold sigPC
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
  have hσ : sigM K n₁ ≤ sigPC K n₁ := by
    have h := Real.exp_le_exp.1 (hq1.trans hq2)
    have h' : sigM K n₁ * n₁ ≤ sigPC K n₁ * n₁ := by linarith
    exact le_of_mul_le_mul_right h' hn₁0
  have hσp : 0 ≤ sigPC K n₁ := by
    have hne : q n₁ ≠ 0 := by
      intro h0
      have h0' : (q n₁ : ℝ) = 0 := by exact_mod_cast h0
      rw [h0', abs_zero] at hq1
      exact absurd hq1 (not_le.2 (Real.exp_pos _))
    have h1' : (1 : ℝ) ≤ |(q n₁ : ℝ)| := by
      have := Int.one_le_abs hne
      exact_mod_cast this
    have h := Real.one_le_exp_iff.1 (h1'.trans hq2)
    have h' : 0 * (n₁ : ℝ) ≤ sigPC K n₁ * n₁ := by linarith
    exact le_of_mul_le_mul_right h' hn₁0
  exact ⟨q, fun n => -p' n, he, hqm, hqp, hσp, hσ⟩

/-! ## 3. Generic assembly lemmas (each instance only supplies numerals) -/

lemma sPlus_ge_gen (K n₁ : ℕ) (hK : 1 ≤ K) : 4 - varpiK K ≤ sPlus K n₁ := by
  unfold sPlus
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hS := SBeta_nonneg K
  have h2 : 0 ≤ √(n₁ : ℝ) * SBeta K := mul_nonneg (Real.sqrt_nonneg _) hS
  have h3 := Real.sqrt_nonneg (4 * (n₁ : ℝ))
  have h1 : 0 ≤ (0.94 * √(4 * (n₁ : ℝ)) + (2 * K - 1) + 1.95 * √(n₁ : ℝ) * SBeta K) / n₁ := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    nlinarith
  have hB := Bsum_nonneg K
  have hA := Asum_nonneg K
  linarith

/-- `τ ≤ 2.82409618` for `K ≥ 20` (`s₊ ≥ 4 - ϖ_K ≥ 4 - 0.29396128`). -/
lemma tauC_le (K n₁ : ℕ) (hK : 20 ≤ K) : tauC K n₁ ≤ 2.82409618 := by
  have h1 := sPlus_ge_gen K n₁ (by omega)
  have h2 := varpiK_le_const K hK
  unfold tauC
  linarith

lemma sPlus_le_of (K n₁ : ℕ) (s4 s1 SB Bb Ab : ℝ) (hn : 1 ≤ n₁)
    (h4 : √(4 * (n₁ : ℝ)) ≤ s4) (h1 : √(n₁ : ℝ) ≤ s1) (hSB : SBeta K ≤ SB)
    (hB : Bsum K ≤ Bb) (hA : Asum K ≤ Ab) :
    sPlus K n₁ ≤ (4 - varpiK K) + ((0.94 * s4 + (2 * K - 1) + 1.95 * (s1 * SB)) / n₁ +
      1e-7 * 4 + 1.9667e-8 * Bb + 1.93378e-8 * Ab) := by
  have hn0 : (0 : ℝ) < n₁ := by exact_mod_cast hn
  have hS0 := SBeta_nonneg K
  have hs1 : 0 ≤ s1 := le_trans (Real.sqrt_nonneg _) h1
  have hprod : √(n₁ : ℝ) * SBeta K ≤ s1 * SB := mul_le_mul h1 hSB hS0 hs1
  have hfrac : (0.94 * √(4 * (n₁ : ℝ)) + (2 * K - 1) + 1.95 * √(n₁ : ℝ) * SBeta K) / n₁ ≤
      (0.94 * s4 + (2 * K - 1) + 1.95 * (s1 * SB)) / n₁ := by
    apply div_le_div_of_nonneg_right _ hn0.le
    nlinarith
  unfold sPlus
  linarith

lemma sMinus_ge_of (K n₁ : ℕ) (s4 s1 SA Bb Ab : ℝ) (hn : 1 ≤ n₁)
    (h4 : √(4 * (n₁ : ℝ)) ≤ s4) (h1 : √(n₁ : ℝ) ≤ s1) (hSA : SAlpha K ≤ SA)
    (hB : Bsum K ≤ Bb) (hA : Asum K ≤ Ab) :
    (4 - varpiK K) - ((1.95 * s4 + (2 * K - 1) + 1.95 * (s1 * SA)) / n₁ +
      1.9667e-8 * 4 + 1.93378e-8 * Bb + 1.9667e-8 * Ab) ≤ sMinus K n₁ := by
  have hn0 : (0 : ℝ) < n₁ := by exact_mod_cast hn
  have hS0 := SAlpha_nonneg K
  have hs1 : 0 ≤ s1 := le_trans (Real.sqrt_nonneg _) h1
  have hprod : √(n₁ : ℝ) * SAlpha K ≤ s1 * SA := mul_le_mul h1 hSA hS0 hs1
  have hfrac : (1.95 * √(4 * (n₁ : ℝ)) + (2 * K - 1) + 1.95 * √(n₁ : ℝ) * SAlpha K) / n₁ ≤
      (1.95 * s4 + (2 * K - 1) + 1.95 * (s1 * SA)) / n₁ := by
    apply div_le_div_of_nonneg_right _ hn0.le
    nlinarith
  unfold sMinus
  linarith

lemma logterm_le_of (n₁ : ℕ) (Ln : ℝ) (hn : 1 ≤ n₁) (hL : Real.log n₁ ≤ Ln) :
    (3 + Real.log 2 + Real.log n₁ / 2) / n₁ ≤ (3 + 0.6931471808 + Ln / 2) / n₁ := by
  have hn0 : (0 : ℝ) < n₁ := by exact_mod_cast hn
  apply div_le_div_of_nonneg_right _ hn0.le
  have := Real.log_two_lt_d9
  linarith

lemma log_nat_le_of_pow2 (K m : ℕ) (hK : 1 ≤ K) (hm : K ≤ 2 ^ m) :
    Real.log K ≤ m * 0.6931471808 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : Real.log K ≤ Real.log ((2 : ℝ) ^ m) := Real.log_le_log hK0 (by exact_mod_cast hm)
  rw [Real.log_pow] at h1
  have h2 := Real.log_two_lt_d9
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

lemma log_pow10_le (j N : ℕ) (hN : (N : ℝ) = 10 ^ j) : Real.log N ≤ j * 2.302586 := by
  rw [hN, Real.log_pow]
  have := log_ten_le
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

lemma Bsum_le_of (K : ℕ) (hK : 1 ≤ K) (lK : ℝ) (hlK : Real.log K ≤ lK) :
    Bsum K ≤ 3 / 2 + 2 * lK + 0.4054652 + 1.609438 := by
  have h := Bsum_le K hK
  have h1 := log_three_halves_le'
  have h2 := log_five_le'
  linarith

lemma Asum_le_of (K : ℕ) (hK : 1 ≤ K) (lK : ℝ) (hlK : Real.log K ≤ lK) :
    Asum K ≤ 4 / 3 + 2 * lK + 0.2876821 + 1.3862943616 := by
  have h := Asum_le K hK
  have h1 := log_four_thirds_le'
  have h2 := log_four_le
  linarith

/-- The two numeric bounds behind `κ` and `Λ`: `σ⁺ ≤ σ̄`, `t̲ ≤ τ - (σ⁺ - σ⁻)`, and `σ⁺ ≥ 14`. -/
lemma inst_bounds (K n₁ : ℕ) (hK : 20 ≤ K) (v δp δm e : ℝ) (hv : v ≤ varpiK K)
    (hsp : sPlus K n₁ ≤ (4 - varpiK K) + δp) (hsm : (4 - varpiK K) - δm ≤ sMinus K n₁)
    (he : (3 + Real.log 2 + Real.log n₁ / 2) / n₁ ≤ e) :
    sigPC K n₁ ≤ 4 - v + δp + 10.54035512 ∧
    6.5301349 - (4 - v) - 2 * δp - δm - 10.54035512 + 10.5403551 - e ≤
      tauC K n₁ - (sigPC K n₁ - sigM K n₁) ∧
    14 ≤ sigPC K n₁ := by
  have hrl := log_LamLo_ge7
  have hrh := log_LamHi_le
  have hlh : Real.log (LamLo : ℝ) ≤ Real.log (LamHi : ℝ) := by
    apply Real.log_le_log (by exact_mod_cast LamLo_pos)
    exact_mod_cast (by norm_num [LamLo, LamHi] : LamLo ≤ LamHi)
  have hge := sPlus_ge_gen K n₁ (by omega)
  have hvu := varpiK_le_const K hK
  refine ⟨?_, ?_, ?_⟩
  · unfold sigPC
    linarith
  · unfold tauC sigPC sigM
    linarith
  · unfold sigPC
    linarith

lemma kappa_le_of (K n₁ : ℕ) (σb tl κ₀ : ℝ) (hs : sigPC K n₁ ≤ σb)
    (ht : tl ≤ tauC K n₁ - (sigPC K n₁ - sigM K n₁)) (htl : 0 < tl) (hκ1 : 1 ≤ κ₀)
    (hκ : σb ≤ (κ₀ - 1) * tl) : kappaE (tauC K n₁) (sigPC K n₁) (sigM K n₁) ≤ κ₀ := by
  have htpos : 0 < tauC K n₁ - (sigPC K n₁ - sigM K n₁) := lt_of_lt_of_le htl ht
  unfold kappaE
  have hq : sigPC K n₁ / (tauC K n₁ - (sigPC K n₁ - sigM K n₁)) ≤ κ₀ - 1 := by
    rw [div_le_iff₀ htpos]
    have := mul_le_mul_of_nonneg_left ht (by linarith : (0 : ℝ) ≤ κ₀ - 1)
    linarith
  linarith

lemma logCESharp_le_of (K n₁ : ℕ) (σb tl κ₀ X Λ : ℝ) (hs : sigPC K n₁ ≤ σb)
    (hs0 : 0 ≤ sigPC K n₁) (ht : tl ≤ tauC K n₁ - (sigPC K n₁ - sigM K n₁)) (htl : 0 < tl)
    (hk : kappaE (tauC K n₁) (sigPC K n₁) (sigM K n₁) ≤ κ₀) (hκ0 : 0 ≤ κ₀) (hX0 : 0 ≤ X)
    (hX : 1.3862943616 + σb ≤ X * tl) (hΛ : κ₀ * 0.6931471808 + σb * (2 + X) ≤ Λ) :
    logCESharp (tauC K n₁) (sigPC K n₁) (sigM K n₁) (Real.log 4) 0 0 ≤ Λ := by
  have htpos : 0 < tauC K n₁ - (sigPC K n₁ - sigM K n₁) := lt_of_lt_of_le htl ht
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl4 := log_four_le
  have hl4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hY : (Real.log 4 + 0 + 0 + sigPC K n₁) / (tauC K n₁ - (sigPC K n₁ - sigM K n₁)) ≤ X := by
    rw [div_le_iff₀ htpos]
    have := mul_le_mul_of_nonneg_left ht hX0
    linarith
  have hY0 : 0 ≤ (Real.log 4 + 0 + 0 + sigPC K n₁) /
      (tauC K n₁ - (sigPC K n₁ - sigM K n₁)) := div_nonneg (by linarith) htpos.le
  unfold logCESharp
  have hp1 := mul_le_mul hk hl2.le hl2' hκ0
  have hp2 := mul_le_mul hs (by linarith : 2 + (Real.log 4 + 0 + 0 + sigPC K n₁) /
      (tauC K n₁ - (sigPC K n₁ - sigM K n₁)) ≤ 2 + X) (by linarith) (by linarith : (0 : ℝ) ≤ σb)
  linarith

lemma logCE_le_of (K n₁ : ℕ) (σb tl κ₀ X Λ : ℝ) (hs : sigPC K n₁ ≤ σb)
    (hs0 : 0 ≤ sigPC K n₁) (ht : tl ≤ tauC K n₁ - (sigPC K n₁ - sigM K n₁)) (htl : 0 < tl)
    (hk : kappaE (tauC K n₁) (sigPC K n₁) (sigM K n₁) ≤ κ₀) (hκ0 : 0 ≤ κ₀) (hX0 : 0 ≤ X)
    (hX : 1.3862943616 + σb ≤ X * tl) (hΛ : κ₀ * 0.6931471808 + σb * (n₁ + 2 + X) ≤ Λ) :
    logCE (tauC K n₁) (sigPC K n₁) (sigM K n₁) (Real.log 4) 0 0 n₁ ≤ Λ := by
  have htpos : 0 < tauC K n₁ - (sigPC K n₁ - sigM K n₁) := lt_of_lt_of_le htl ht
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl4 := log_four_le
  have hl4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hn0 : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg n₁
  have hY : (Real.log 4 + 0 + 0 + sigPC K n₁) / (tauC K n₁ - (sigPC K n₁ - sigM K n₁)) ≤ X := by
    rw [div_le_iff₀ htpos]
    have := mul_le_mul_of_nonneg_left ht hX0
    linarith
  have hY0 : 0 ≤ (Real.log 4 + 0 + 0 + sigPC K n₁) /
      (tauC K n₁ - (sigPC K n₁ - sigM K n₁)) := div_nonneg (by linarith) htpos.le
  unfold logCE
  have hp1 := mul_le_mul hk hl2.le hl2' hκ0
  have hp2 := mul_le_mul hs (by linarith : (n₁ : ℝ) + 2 + (Real.log 4 + 0 + 0 + sigPC K n₁) /
      (tauC K n₁ - (sigPC K n₁ - sigM K n₁)) ≤ n₁ + 2 + X) (by linarith)
      (by linarith : (0 : ℝ) ≤ σb)
  linarith

/-! ## 4. The closed form and the uniform range theorem (general `K`, `n₁`) -/

/-- **Closed form** (lane D's corollary with the sharper constants): for `μ > κ₀` and every
`b ≥ ⌈exp (Λ₀/(μ - κ₀))⌉₊ + 1`, `|π - a/b| > b^{-μ}`, given `κ ≤ κ₀`, `logCE ≤ Λ₀`. -/
theorem pi_effective_closed_of (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (K n₁ : ℕ) (hK : 1 ≤ K) (h1 : 4 * K ^ 2 ≤ n₁) (h2 : 1423 * K ≤ n₁) (κ₀ Λ₀ : ℝ)
    (hgap : sigPC K n₁ - sigM K n₁ < tauC K n₁)
    (hκ : kappaE (tauC K n₁) (sigPC K n₁) (sigM K n₁) ≤ κ₀)
    (hΛ : logCE (tauC K n₁) (sigPC K n₁) (sigM K n₁) (Real.log 4) 0 0 n₁ ≤ Λ₀) (hΛ0 : 0 ≤ Λ₀)
    (μ : ℝ) (hμ : κ₀ < μ) :
    ∀ b : ℕ, ⌈Real.exp (Λ₀ / (μ - κ₀))⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-μ) < |Real.pi - a / b| := by
  intro b hb a
  obtain ⟨q, p, he, hqm, hqp, hσp, hσ⟩ := exists_forms_closed hB1 hB2 hB4 hB5 K n₁ hK h1 h2
  have hκμ : 0 < μ - kappaE (tauC K n₁) (sigPC K n₁) (sigM K n₁) := by linarith
  have hb' : ⌈Real.exp (logCE (tauC K n₁) (sigPC K n₁) (sigM K n₁) (Real.log 4) 0 0 n₁ /
      (μ - kappaE (tauC K n₁) (sigPC K n₁) (sigM K n₁)))⌉₊ + 1 ≤ b := by
    refine le_trans ?_ hb
    apply Nat.add_le_add_right
    apply Nat.ceil_le_ceil
    apply Real.exp_le_exp.2
    exact div_le_div₀ hΛ0 hΛ (by linarith) (by linarith)
  have hmain := exponent_of_exp_bounds Real.pi irrational_pi q p
    (tauC K n₁) (sigPC K n₁) (sigM K n₁) (Real.log 4) 0 0 n₁ hσp hσ hgap
    (Real.log_nonneg (by norm_num)) le_rfl le_rfl he hqm hqp
    (μ - kappaE (tauC K n₁) (sigPC K n₁) (sigM K n₁)) hκμ b hb' a
  rwa [show kappaE (tauC K n₁) (sigPC K n₁) (sigM K n₁) +
      (μ - kappaE (tauC K n₁) (sigPC K n₁) (sigM K n₁)) = μ by ring] at hmain

/-- **Uniform exponent from an explicit `b` on** (sharpened Lemma E, `HataEffectiveSharp.lean`):
if `κ ≤ κ₀`, `Λ' ≤ Λ`, `τ n₁ ≤ T`, `Λ ≤ (μ - κ₀) T`, then `|π - a/b| > b^{-μ}` for every
`b ≥ ⌈exp T⌉₊ + 1` (such `b` satisfy `log (2b) ≥ τ n₁ - log 4` and `log b > T`). -/
theorem pi_effective_range (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (K n₁ : ℕ) (hK : 1 ≤ K) (h1 : 4 * K ^ 2 ≤ n₁) (h2 : 1423 * K ≤ n₁) (κ₀ Λ T μ : ℝ)
    (hgap : sigPC K n₁ - sigM K n₁ < tauC K n₁)
    (hκ : kappaE (tauC K n₁) (sigPC K n₁) (sigM K n₁) ≤ κ₀)
    (hΛ : logCESharp (tauC K n₁) (sigPC K n₁) (sigM K n₁) (Real.log 4) 0 0 ≤ Λ)
    (hT : tauC K n₁ * n₁ ≤ T) (hT0 : 0 ≤ T) (hμ : Λ ≤ (μ - κ₀) * T) (hμκ : κ₀ < μ) :
    ∀ b : ℕ, ⌈Real.exp T⌉₊ + 1 ≤ b → ∀ a : ℤ, (b : ℝ) ^ (-μ) < |Real.pi - a / b| := by
  intro b hb a
  obtain ⟨q, p, he, hqm, hqp, hσp, hσ⟩ := exists_forms_closed hB1 hB2 hB4 hB5 K n₁ hK h1 h2
  have hb1 : 1 ≤ b := by omega
  have hB : (0 : ℝ) < b := by exact_mod_cast hb1
  have hbT : Real.exp T < b := by
    have h1' : (⌈Real.exp T⌉₊ : ℝ) + 1 ≤ b := by exact_mod_cast hb
    have := Nat.le_ceil (Real.exp T)
    linarith
  have hlogb : T < Real.log b := by
    have := Real.log_lt_log (Real.exp_pos _) hbT
    rwa [Real.log_exp] at this
  have hbig : tauC K n₁ * n₁ - Real.log 4 ≤ Real.log (2 * b) := by
    have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hl2b : Real.log b ≤ Real.log (2 * b) := Real.log_le_log hB (by linarith)
    linarith
  have hmain := measure_of_exp_bounds_sharp Real.pi irrational_pi q p
    (tauC K n₁) (sigPC K n₁) (sigM K n₁) (Real.log 4) 0 0 n₁ hσp hσ hgap
    (Real.log_nonneg (by norm_num)) le_rfl le_rfl he hqm hqp b hb1 hbig a
  refine lt_of_lt_of_le ?_ hmain
  rw [Real.rpow_def_of_pos hB, Real.rpow_def_of_pos hB, ← Real.exp_add, Real.exp_lt_exp]
  have hlogb0 : 0 < Real.log b := lt_of_le_of_lt hT0 hlogb
  have h1' : Λ < (μ - κ₀) * Real.log b :=
    lt_of_le_of_lt hμ (mul_lt_mul_of_pos_left hlogb (by linarith))
  have h2' : Real.log b * kappaE (tauC K n₁) (sigPC K n₁) (sigM K n₁) ≤ Real.log b * κ₀ :=
    mul_le_mul_of_nonneg_left hκ hlogb0.le
  linarith

/-! ### Instance `K = 20`, `n₁ = 10^7` -/

lemma bounds_r7 :
    sigPC 20 10000000 ≤ 4 - 0.2873027096 + 0.01238549668 + 10.54035512 ∧
    6.5301349 - (4 - 0.2873027096) - 2 * 0.01238549668 - 0.012980790242 - 10.54035512 + 10.5403551 - 0.00000117522 ≤
      tauC 20 10000000 - (sigPC 20 10000000 - sigM 20 10000000) ∧
    14 ≤ sigPC 20 10000000 := by
  have hv : (0.2873027096 : ℝ) ≤ varpiK 20 :=
    le_trans (by unfold Ta Tb; norm_num) (varpiK_ge_sharp 20 (by norm_num))
  have hsK : √((20 : ℕ) : ℝ) ≤ 4.4722 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hSB : SBeta 20 ≤ 1.2248 + 4 * 4.4722 :=
    (SBeta_le 20 (by norm_num)).trans
      (add_le_add sqrt_three_halves_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hSA : SAlpha 20 ≤ 1.1548 + 4 * 4.4722 :=
    (SAlpha_le 20 (by norm_num)).trans
      (add_le_add sqrt_four_thirds_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hlK := log_nat_le_of_pow2 20 5 (by norm_num) (by norm_num)
  have hB : Bsum 20 ≤ 10.446376 := (Bsum_le_of 20 (by norm_num) _ hlK).trans (by norm_num)
  have hA : Asum 20 ≤ 9.938782 := (Asum_le_of 20 (by norm_num) _ hlK).trans (by norm_num)
  have h4 : √(4 * ((10000000 : ℕ) : ℝ)) ≤ 6324.556 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h1 : √((10000000 : ℕ) : ℝ) ≤ 3162.278 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsp0 := sPlus_le_of 20 10000000 _ _ _ _ _ (by norm_num) h4 h1 hSB hB hA
  have hsp : sPlus 20 10000000 ≤ (4 - varpiK 20) + 0.01238549668 := by
    refine hsp0.trans (add_le_add le_rfl ?_)
    norm_num
  have hsm0 := sMinus_ge_of 20 10000000 _ _ _ _ _ (by norm_num) h4 h1 hSA hB hA
  have hsm : (4 - varpiK 20) - 0.012980790242 ≤ sMinus 20 10000000 := by
    refine le_trans (sub_le_sub le_rfl ?_) hsm0
    norm_num
  have hlog := log_pow10_le 7 10000000 (by norm_num)
  have he : (3 + Real.log 2 + Real.log ((10000000 : ℕ) : ℝ) / 2) / ((10000000 : ℕ) : ℝ) ≤ 0.00000117522 :=
    (logterm_le_of 10000000 _ (by norm_num) hlog).trans (by norm_num)
  exact inst_bounds 20 10000000 (by norm_num) _ _ _ _ hv hsp hsm he

/-- `κ ≤ 6.1320347` at `K = 20`, `n₁ = 10^7`. -/
lemma kappa_r7 : kappaE (tauC 20 10000000) (sigPC 20 10000000) (sigM 20 10000000) ≤ 6.1320347 := by
  obtain ⟨hs, ht, -⟩ := bounds_r7
  exact kappa_le_of 20 10000000 _ _ 6.1320347 hs ht (by norm_num) (by norm_num) (by norm_num)

/-- `Λ' ≤ 113.11` at `K = 20`, `n₁ = 10^7`. -/
lemma Lambda_r7 :
    logCESharp (tauC 20 10000000) (sigPC 20 10000000) (sigM 20 10000000) (Real.log 4) 0 0 ≤ 113.11 := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r7
  exact logCESharp_le_of 20 10000000 _ _ 6.1320347 5.6308 113.11 hs (by linarith) ht (by norm_num) kappa_r7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.1320388` for every `b ≥ ⌈exp 28240962⌉₊ + 1`** (`K = 20`, `n₁ = 10^7`). -/
theorem pi_effective_range_r7 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, ⌈Real.exp 28240962⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.1320388 : ℝ)) < |Real.pi - a / b| := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r7
  have htl : (0 : ℝ) < 6.5301349 - (4 - 0.2873027096) - 2 * 0.01238549668 - 0.012980790242 - 10.54035512 + 10.5403551 - 0.00000117522 := by norm_num
  have hgap : sigPC 20 10000000 - sigM 20 10000000 < tauC 20 10000000 := by linarith
  have hT : tauC 20 10000000 * ((10000000 : ℕ) : ℝ) ≤ 28240962 :=
    (mul_le_mul_of_nonneg_right (tauC_le 20 10000000 (by norm_num)) (Nat.cast_nonneg _)).trans
      (by norm_num)
  exact pi_effective_range hB1 hB2 hB4 hB5 20 10000000 (by norm_num) (by norm_num) (by norm_num)
    6.1320347 113.11 28240962 6.1320388 hgap kappa_r7 Lambda_r7 hT (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.1320388` for every `b ≥ 10^12268013`** (`K = 20`, `n₁ = 10^7`). -/
theorem pi_effective_range_r7_pow10 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ 12268013 ≤ b → ∀ a : ℤ, (b : ℝ) ^ (-(6.1320388 : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  exact pi_effective_range_r7 hB1 hB2 hB4 hB5 b
    (le_trans (ceil_exp_add_one_le_pow _ _ (by norm_num) (by norm_num)) hb) a

/-! ### Instance `K = 25`, `n₁ = 10^8` -/

lemma bounds_r8 :
    sigPC 25 100000000 ≤ 4 - 0.2886325736 + 0.004328123644 + 10.54035512 ∧
    6.5301349 - (4 - 0.2886325736) - 2 * 0.004328123644 - 0.004516152144 - 10.54035512 + 10.5403551 - 0.000000129035 ≤
      tauC 25 100000000 - (sigPC 25 100000000 - sigM 25 100000000) ∧
    14 ≤ sigPC 25 100000000 := by
  have hv : (0.2886325736 : ℝ) ≤ varpiK 25 :=
    le_trans (by unfold Ta Tb; norm_num) (varpiK_ge_sharp 25 (by norm_num))
  have hsK : √((25 : ℕ) : ℝ) ≤ 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hSB : SBeta 25 ≤ 1.2248 + 4 * 5 :=
    (SBeta_le 25 (by norm_num)).trans
      (add_le_add sqrt_three_halves_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hSA : SAlpha 25 ≤ 1.1548 + 4 * 5 :=
    (SAlpha_le 25 (by norm_num)).trans
      (add_le_add sqrt_four_thirds_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hlK := log_nat_le_of_pow2 25 5 (by norm_num) (by norm_num)
  have hB : Bsum 25 ≤ 10.446376 := (Bsum_le_of 25 (by norm_num) _ hlK).trans (by norm_num)
  have hA : Asum 25 ≤ 9.938782 := (Asum_le_of 25 (by norm_num) _ hlK).trans (by norm_num)
  have h4 : √(4 * ((100000000 : ℕ) : ℝ)) ≤ 20000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h1 : √((100000000 : ℕ) : ℝ) ≤ 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsp0 := sPlus_le_of 25 100000000 _ _ _ _ _ (by norm_num) h4 h1 hSB hB hA
  have hsp : sPlus 25 100000000 ≤ (4 - varpiK 25) + 0.004328123644 := by
    refine hsp0.trans (add_le_add le_rfl ?_)
    norm_num
  have hsm0 := sMinus_ge_of 25 100000000 _ _ _ _ _ (by norm_num) h4 h1 hSA hB hA
  have hsm : (4 - varpiK 25) - 0.004516152144 ≤ sMinus 25 100000000 := by
    refine le_trans (sub_le_sub le_rfl ?_) hsm0
    norm_num
  have hlog := log_pow10_le 8 100000000 (by norm_num)
  have he : (3 + Real.log 2 + Real.log ((100000000 : ℕ) : ℝ) / 2) / ((100000000 : ℕ) : ℝ) ≤ 0.000000129035 :=
    (logterm_le_of 100000000 _ (by norm_num) hlog).trans (by norm_num)
  exact inst_bounds 25 100000000 (by norm_num) _ _ _ _ hv hsp hsm he

/-- `κ ≤ 6.0812933` at `K = 25`, `n₁ = 10^8`. -/
lemma kappa_r8 : kappaE (tauC 25 100000000) (sigPC 25 100000000) (sigM 25 100000000) ≤ 6.0812933 := by
  obtain ⟨hs, ht, -⟩ := bounds_r8
  exact kappa_le_of 25 100000000 _ _ 6.0812933 hs ht (by norm_num) (by norm_num) (by norm_num)

/-- `Λ' ≤ 112.22` at `K = 25`, `n₁ = 10^8`. -/
lemma Lambda_r8 :
    logCESharp (tauC 25 100000000) (sigPC 25 100000000) (sigM 25 100000000) (Real.log 4) 0 0 ≤ 112.22 := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r8
  exact logCESharp_le_of 25 100000000 _ _ 6.0812933 5.5755 112.22 hs (by linarith) ht (by norm_num) kappa_r8
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.0812937` for every `b ≥ ⌈exp 282409618⌉₊ + 1`** (`K = 25`, `n₁ = 10^8`). -/
theorem pi_effective_range_r8 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, ⌈Real.exp 282409618⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.0812937 : ℝ)) < |Real.pi - a / b| := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r8
  have htl : (0 : ℝ) < 6.5301349 - (4 - 0.2886325736) - 2 * 0.004328123644 - 0.004516152144 - 10.54035512 + 10.5403551 - 0.000000129035 := by norm_num
  have hgap : sigPC 25 100000000 - sigM 25 100000000 < tauC 25 100000000 := by linarith
  have hT : tauC 25 100000000 * ((100000000 : ℕ) : ℝ) ≤ 282409618 :=
    (mul_le_mul_of_nonneg_right (tauC_le 25 100000000 (by norm_num)) (Nat.cast_nonneg _)).trans
      (by norm_num)
  exact pi_effective_range hB1 hB2 hB4 hB5 25 100000000 (by norm_num) (by norm_num) (by norm_num)
    6.0812933 112.22 282409618 6.0812937 hgap kappa_r8 Lambda_r8 hT (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.0812937` for every `b ≥ 10^122680113`** (`K = 25`, `n₁ = 10^8`). -/
theorem pi_effective_range_r8_pow10 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ 122680113 ≤ b → ∀ a : ℤ, (b : ℝ) ^ (-(6.0812937 : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  exact pi_effective_range_r8 hB1 hB2 hB4 hB5 b
    (le_trans (ceil_exp_add_one_le_pow _ _ (by norm_num) (by norm_num)) hb) a

/-! ### Instance `K = 55`, `n₁ = 10^9` -/

lemma bounds_r9 :
    sigPC 55 1000000000 ≤ 4 - 0.2915368711 + 0.001965200655 + 10.54035512 ∧
    6.5301349 - (4 - 0.2915368711) - 2 * 0.001965200655 - 0.002024440656 - 10.54035512 + 10.5403551 - 0.000000014055 ≤
      tauC 55 1000000000 - (sigPC 55 1000000000 - sigM 55 1000000000) ∧
    14 ≤ sigPC 55 1000000000 := by
  have hv : (0.2915368711 : ℝ) ≤ varpiK 55 :=
    le_trans (by unfold Ta Tb; norm_num) (varpiK_ge_sharp 55 (by norm_num))
  have hsK : √((55 : ℕ) : ℝ) ≤ 7.4162 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hSB : SBeta 55 ≤ 1.2248 + 4 * 7.4162 :=
    (SBeta_le 55 (by norm_num)).trans
      (add_le_add sqrt_three_halves_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hSA : SAlpha 55 ≤ 1.1548 + 4 * 7.4162 :=
    (SAlpha_le 55 (by norm_num)).trans
      (add_le_add sqrt_four_thirds_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hlK := log_nat_le_of_pow2 55 6 (by norm_num) (by norm_num)
  have hB : Bsum 55 ≤ 11.83267 := (Bsum_le_of 55 (by norm_num) _ hlK).trans (by norm_num)
  have hA : Asum 55 ≤ 11.325076 := (Asum_le_of 55 (by norm_num) _ hlK).trans (by norm_num)
  have h4 : √(4 * ((1000000000 : ℕ) : ℝ)) ≤ 63245.554 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h1 : √((1000000000 : ℕ) : ℝ) ≤ 31622.777 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsp0 := sPlus_le_of 55 1000000000 _ _ _ _ _ (by norm_num) h4 h1 hSB hB hA
  have hsp : sPlus 55 1000000000 ≤ (4 - varpiK 55) + 0.001965200655 := by
    refine hsp0.trans (add_le_add le_rfl ?_)
    norm_num
  have hsm0 := sMinus_ge_of 55 1000000000 _ _ _ _ _ (by norm_num) h4 h1 hSA hB hA
  have hsm : (4 - varpiK 55) - 0.002024440656 ≤ sMinus 55 1000000000 := by
    refine le_trans (sub_le_sub le_rfl ?_) hsm0
    norm_num
  have hlog := log_pow10_le 9 1000000000 (by norm_num)
  have he : (3 + Real.log 2 + Real.log ((1000000000 : ℕ) : ℝ) / 2) / ((1000000000 : ℕ) : ℝ) ≤ 0.000000014055 :=
    (logterm_le_of 1000000000 _ (by norm_num) hlog).trans (by norm_num)
  exact inst_bounds 55 1000000000 (by norm_num) _ _ _ _ hv hsp hsm he

/-- `κ ≤ 6.0611564` at `K = 55`, `n₁ = 10^9`. -/
lemma kappa_r9 : kappaE (tauC 55 1000000000) (sigPC 55 1000000000) (sigM 55 1000000000) ≤ 6.0611564 := by
  obtain ⟨hs, ht, -⟩ := bounds_r9
  exact kappa_le_of 55 1000000000 _ _ 6.0611564 hs ht (by norm_num) (by norm_num) (by norm_num)

/-- `Λ' ≤ 111.85` at `K = 55`, `n₁ = 10^9`. -/
lemma Lambda_r9 :
    logCESharp (tauC 55 1000000000) (sigPC 55 1000000000) (sigM 55 1000000000) (Real.log 4) 0 0 ≤ 111.85 := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r9
  exact logCESharp_le_of 55 1000000000 _ _ 6.0611564 5.5535 111.85 hs (by linarith) ht (by norm_num) kappa_r9
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.0611565` for every `b ≥ ⌈exp 2824096180⌉₊ + 1`** (`K = 55`, `n₁ = 10^9`). -/
theorem pi_effective_range_r9 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, ⌈Real.exp 2824096180⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.0611565 : ℝ)) < |Real.pi - a / b| := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r9
  have htl : (0 : ℝ) < 6.5301349 - (4 - 0.2915368711) - 2 * 0.001965200655 - 0.002024440656 - 10.54035512 + 10.5403551 - 0.000000014055 := by norm_num
  have hgap : sigPC 55 1000000000 - sigM 55 1000000000 < tauC 55 1000000000 := by linarith
  have hT : tauC 55 1000000000 * ((1000000000 : ℕ) : ℝ) ≤ 2824096180 :=
    (mul_le_mul_of_nonneg_right (tauC_le 55 1000000000 (by norm_num)) (Nat.cast_nonneg _)).trans
      (by norm_num)
  exact pi_effective_range hB1 hB2 hB4 hB5 55 1000000000 (by norm_num) (by norm_num) (by norm_num)
    6.0611564 111.85 2824096180 6.0611565 hgap kappa_r9 Lambda_r9 hT (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.0611565` for every `b ≥ 10^1226801122`** (`K = 55`, `n₁ = 10^9`). -/
theorem pi_effective_range_r9_pow10 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ 1226801122 ≤ b → ∀ a : ℤ, (b : ℝ) ^ (-(6.0611565 : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  exact pi_effective_range_r9 hB1 hB2 hB4 hB5 b
    (le_trans (ceil_exp_add_one_le_pow _ _ (by norm_num) (by norm_num)) hb) a

/-! ### Instance `K = 118`, `n₁ = 10^10` -/

lemma bounds_r10 :
    sigPC 118 10000000000 ≤ 4 - 0.292830216 + 0.000890911288 + 10.54035512 ∧
    6.5301349 - (4 - 0.292830216) - 2 * 0.000890911288 - 0.000909424789 - 10.54035512 + 10.5403551 - 0.000000001521 ≤
      tauC 118 10000000000 - (sigPC 118 10000000000 - sigM 118 10000000000) ∧
    14 ≤ sigPC 118 10000000000 := by
  have hv : (0.292830216 : ℝ) ≤ varpiK 118 :=
    le_trans (by unfold Ta Tb; norm_num) (varpiK_ge_sharp 118 (by norm_num))
  have hsK : √((118 : ℕ) : ℝ) ≤ 10.8628 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hSB : SBeta 118 ≤ 1.2248 + 4 * 10.8628 :=
    (SBeta_le 118 (by norm_num)).trans
      (add_le_add sqrt_three_halves_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hSA : SAlpha 118 ≤ 1.1548 + 4 * 10.8628 :=
    (SAlpha_le 118 (by norm_num)).trans
      (add_le_add sqrt_four_thirds_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hlK := log_nat_le_of_pow2 118 7 (by norm_num) (by norm_num)
  have hB : Bsum 118 ≤ 13.218964 := (Bsum_le_of 118 (by norm_num) _ hlK).trans (by norm_num)
  have hA : Asum 118 ≤ 12.711371 := (Asum_le_of 118 (by norm_num) _ hlK).trans (by norm_num)
  have h4 : √(4 * ((10000000000 : ℕ) : ℝ)) ≤ 200000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h1 : √((10000000000 : ℕ) : ℝ) ≤ 100000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsp0 := sPlus_le_of 118 10000000000 _ _ _ _ _ (by norm_num) h4 h1 hSB hB hA
  have hsp : sPlus 118 10000000000 ≤ (4 - varpiK 118) + 0.000890911288 := by
    refine hsp0.trans (add_le_add le_rfl ?_)
    norm_num
  have hsm0 := sMinus_ge_of 118 10000000000 _ _ _ _ _ (by norm_num) h4 h1 hSA hB hA
  have hsm : (4 - varpiK 118) - 0.000909424789 ≤ sMinus 118 10000000000 := by
    refine le_trans (sub_le_sub le_rfl ?_) hsm0
    norm_num
  have hlog := log_pow10_le 10 10000000000 (by norm_num)
  have he : (3 + Real.log 2 + Real.log ((10000000000 : ℕ) : ℝ) / 2) / ((10000000000 : ℕ) : ℝ) ≤ 0.000000001521 :=
    (logterm_le_of 10000000000 _ (by norm_num) hlog).trans (by norm_num)
  exact inst_bounds 118 10000000000 (by norm_num) _ _ _ _ hv hsp hsm he

/-- `κ ≤ 6.0521392` at `K = 118`, `n₁ = 10^10`. -/
lemma kappa_r10 : kappaE (tauC 118 10000000000) (sigPC 118 10000000000) (sigM 118 10000000000) ≤ 6.0521392 := by
  obtain ⟨hs, ht, -⟩ := bounds_r10
  exact kappa_le_of 118 10000000000 _ _ 6.0521392 hs ht (by norm_num) (by norm_num) (by norm_num)

/-- `Λ' ≤ 111.69` at `K = 118`, `n₁ = 10^10`. -/
lemma Lambda_r10 :
    logCESharp (tauC 118 10000000000) (sigPC 118 10000000000) (sigM 118 10000000000) (Real.log 4) 0 0 ≤ 111.69 := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r10
  exact logCESharp_le_of 118 10000000000 _ _ 6.0521392 5.5437 111.69 hs (by linarith) ht (by norm_num) kappa_r10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.0521393` for every `b ≥ ⌈exp 28240961800⌉₊ + 1`** (`K = 118`, `n₁ = 10^10`). -/
theorem pi_effective_range_r10 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, ⌈Real.exp 28240961800⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.0521393 : ℝ)) < |Real.pi - a / b| := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r10
  have htl : (0 : ℝ) < 6.5301349 - (4 - 0.292830216) - 2 * 0.000890911288 - 0.000909424789 - 10.54035512 + 10.5403551 - 0.000000001521 := by norm_num
  have hgap : sigPC 118 10000000000 - sigM 118 10000000000 < tauC 118 10000000000 := by linarith
  have hT : tauC 118 10000000000 * ((10000000000 : ℕ) : ℝ) ≤ 28240961800 :=
    (mul_le_mul_of_nonneg_right (tauC_le 118 10000000000 (by norm_num)) (Nat.cast_nonneg _)).trans
      (by norm_num)
  exact pi_effective_range hB1 hB2 hB4 hB5 118 10000000000 (by norm_num) (by norm_num) (by norm_num)
    6.0521392 111.69 28240961800 6.0521393 hgap kappa_r10 Lambda_r10 hT (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.0521393` for every `b ≥ 10^12268011209`** (`K = 118`, `n₁ = 10^10`). -/
theorem pi_effective_range_r10_pow10 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ 12268011209 ≤ b → ∀ a : ℤ, (b : ℝ) ^ (-(6.0521393 : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  exact pi_effective_range_r10 hB1 hB2 hB4 hB5 b
    (le_trans (ceil_exp_add_one_le_pow _ _ (by norm_num) (by norm_num)) hb) a

/-! ### Instance `K = 253`, `n₁ = 10^11` -/

lemma bounds_r11 :
    sigPC 253 100000000000 ≤ 4 - 0.2934329454 + 0.000406796321 + 10.54035512 ∧
    6.5301349 - (4 - 0.2934329454) - 2 * 0.000406796321 - 0.000412430972 - 10.54035512 + 10.5403551 - 0.000000000164 ≤
      tauC 253 100000000000 - (sigPC 253 100000000000 - sigM 253 100000000000) ∧
    14 ≤ sigPC 253 100000000000 := by
  have hv : (0.2934329454 : ℝ) ≤ varpiK 253 :=
    le_trans (by unfold Ta Tb; norm_num) (varpiK_ge_sharp 253 (by norm_num))
  have hsK : √((253 : ℕ) : ℝ) ≤ 15.906 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hSB : SBeta 253 ≤ 1.2248 + 4 * 15.906 :=
    (SBeta_le 253 (by norm_num)).trans
      (add_le_add sqrt_three_halves_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hSA : SAlpha 253 ≤ 1.1548 + 4 * 15.906 :=
    (SAlpha_le 253 (by norm_num)).trans
      (add_le_add sqrt_four_thirds_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hlK := log_nat_le_of_pow2 253 8 (by norm_num) (by norm_num)
  have hB : Bsum 253 ≤ 14.605259 := (Bsum_le_of 253 (by norm_num) _ hlK).trans (by norm_num)
  have hA : Asum 253 ≤ 14.097665 := (Asum_le_of 253 (by norm_num) _ hlK).trans (by norm_num)
  have h4 : √(4 * ((100000000000 : ℕ) : ℝ)) ≤ 632455.533 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h1 : √((100000000000 : ℕ) : ℝ) ≤ 316227.767 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsp0 := sPlus_le_of 253 100000000000 _ _ _ _ _ (by norm_num) h4 h1 hSB hB hA
  have hsp : sPlus 253 100000000000 ≤ (4 - varpiK 253) + 0.000406796321 := by
    refine hsp0.trans (add_le_add le_rfl ?_)
    norm_num
  have hsm0 := sMinus_ge_of 253 100000000000 _ _ _ _ _ (by norm_num) h4 h1 hSA hB hA
  have hsm : (4 - varpiK 253) - 0.000412430972 ≤ sMinus 253 100000000000 := by
    refine le_trans (sub_le_sub le_rfl ?_) hsm0
    norm_num
  have hlog := log_pow10_le 11 100000000000 (by norm_num)
  have he : (3 + Real.log 2 + Real.log ((100000000000 : ℕ) : ℝ) / 2) / ((100000000000 : ℕ) : ℝ) ≤ 0.000000000164 :=
    (logterm_le_of 100000000000 _ (by norm_num) hlog).trans (by norm_num)
  exact inst_bounds 253 100000000000 (by norm_num) _ _ _ _ hv hsp hsm he

/-- `κ ≤ 6.0480523` at `K = 253`, `n₁ = 10^11`. -/
lemma kappa_r11 : kappaE (tauC 253 100000000000) (sigPC 253 100000000000) (sigM 253 100000000000) ≤ 6.0480523 := by
  obtain ⟨hs, ht, -⟩ := bounds_r11
  exact kappa_le_of 253 100000000000 _ _ 6.0480523 hs ht (by norm_num) (by norm_num) (by norm_num)

/-- `Λ' ≤ 111.61` at `K = 253`, `n₁ = 10^11`. -/
lemma Lambda_r11 :
    logCESharp (tauC 253 100000000000) (sigPC 253 100000000000) (sigM 253 100000000000) (Real.log 4) 0 0 ≤ 111.61 := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r11
  exact logCESharp_le_of 253 100000000000 _ _ 6.0480523 5.5393 111.61 hs (by linarith) ht (by norm_num) kappa_r11
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.0480524` for every `b ≥ ⌈exp 282409618000⌉₊ + 1`** (`K = 253`, `n₁ = 10^11`). -/
theorem pi_effective_range_r11 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, ⌈Real.exp 282409618000⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.0480524 : ℝ)) < |Real.pi - a / b| := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r11
  have htl : (0 : ℝ) < 6.5301349 - (4 - 0.2934329454) - 2 * 0.000406796321 - 0.000412430972 - 10.54035512 + 10.5403551 - 0.000000000164 := by norm_num
  have hgap : sigPC 253 100000000000 - sigM 253 100000000000 < tauC 253 100000000000 := by linarith
  have hT : tauC 253 100000000000 * ((100000000000 : ℕ) : ℝ) ≤ 282409618000 :=
    (mul_le_mul_of_nonneg_right (tauC_le 253 100000000000 (by norm_num)) (Nat.cast_nonneg _)).trans
      (by norm_num)
  exact pi_effective_range hB1 hB2 hB4 hB5 253 100000000000 (by norm_num) (by norm_num) (by norm_num)
    6.0480523 111.61 282409618000 6.0480524 hgap kappa_r11 Lambda_r11 hT (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.0480524` for every `b ≥ 10^122680112078`** (`K = 253`, `n₁ = 10^11`). -/
theorem pi_effective_range_r11_pow10 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ 122680112078 ≤ b → ∀ a : ℤ, (b : ℝ) ^ (-(6.0480524 : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  exact pi_effective_range_r11 hB1 hB2 hB4 hB5 b
    (le_trans (ceil_exp_add_one_le_pow _ _ (by norm_num) (by norm_num)) hb) a

/-! ### Instance `K = 500`, `n₁ = 10^12` -/

lemma bounds_r12 :
    sigPC 500 1000000000000 ≤ 4 - 0.2936932458 + 0.000179696751 + 10.54035512 ∧
    6.5301349 - (4 - 0.2936932458) - 2 * 0.000179696751 - 0.000181258752 - 10.54035512 + 10.5403551 - 0.000000000018 ≤
      tauC 500 1000000000000 - (sigPC 500 1000000000000 - sigM 500 1000000000000) ∧
    14 ≤ sigPC 500 1000000000000 := by
  have hv : (0.2936932458 : ℝ) ≤ varpiK 500 :=
    le_trans (by unfold Ta Tb; norm_num) (varpiK_ge_sharp 500 (by norm_num))
  have hsK : √((500 : ℕ) : ℝ) ≤ 22.3607 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hSB : SBeta 500 ≤ 1.2248 + 4 * 22.3607 :=
    (SBeta_le 500 (by norm_num)).trans
      (add_le_add sqrt_three_halves_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hSA : SAlpha 500 ≤ 1.1548 + 4 * 22.3607 :=
    (SAlpha_le 500 (by norm_num)).trans
      (add_le_add sqrt_four_thirds_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hlK := log_nat_le_of_pow2 500 9 (by norm_num) (by norm_num)
  have hB : Bsum 500 ≤ 15.991553 := (Bsum_le_of 500 (by norm_num) _ hlK).trans (by norm_num)
  have hA : Asum 500 ≤ 15.48396 := (Asum_le_of 500 (by norm_num) _ hlK).trans (by norm_num)
  have h4 : √(4 * ((1000000000000 : ℕ) : ℝ)) ≤ 2000000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h1 : √((1000000000000 : ℕ) : ℝ) ≤ 1000000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsp0 := sPlus_le_of 500 1000000000000 _ _ _ _ _ (by norm_num) h4 h1 hSB hB hA
  have hsp : sPlus 500 1000000000000 ≤ (4 - varpiK 500) + 0.000179696751 := by
    refine hsp0.trans (add_le_add le_rfl ?_)
    norm_num
  have hsm0 := sMinus_ge_of 500 1000000000000 _ _ _ _ _ (by norm_num) h4 h1 hSA hB hA
  have hsm : (4 - varpiK 500) - 0.000181258752 ≤ sMinus 500 1000000000000 := by
    refine le_trans (sub_le_sub le_rfl ?_) hsm0
    norm_num
  have hlog := log_pow10_le 12 1000000000000 (by norm_num)
  have he : (3 + Real.log 2 + Real.log ((1000000000000 : ℕ) : ℝ) / 2) / ((1000000000000 : ℕ) : ℝ) ≤ 0.000000000018 :=
    (logterm_le_of 1000000000000 _ (by norm_num) hlog).trans (by norm_num)
  exact inst_bounds 500 1000000000000 (by norm_num) _ _ _ _ hv hsp hsm he

/-- `κ ≤ 6.04618878` at `K = 500`, `n₁ = 10^12`. -/
lemma kappa_r12 : kappaE (tauC 500 1000000000000) (sigPC 500 1000000000000) (sigM 500 1000000000000) ≤ 6.04618878 := by
  obtain ⟨hs, ht, -⟩ := bounds_r12
  exact kappa_le_of 500 1000000000000 _ _ 6.04618878 hs ht (by norm_num) (by norm_num) (by norm_num)

/-- `Λ' ≤ 111.58` at `K = 500`, `n₁ = 10^12`. -/
lemma Lambda_r12 :
    logCESharp (tauC 500 1000000000000) (sigPC 500 1000000000000) (sigM 500 1000000000000) (Real.log 4) 0 0 ≤ 111.58 := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r12
  exact logCESharp_le_of 500 1000000000000 _ _ 6.04618878 5.5373 111.58 hs (by linarith) ht (by norm_num) kappa_r12
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.04618879` for every `b ≥ ⌈exp 2824096180000⌉₊ + 1`** (`K = 500`, `n₁ = 10^12`). -/
theorem pi_effective_range_r12 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, ⌈Real.exp 2824096180000⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.04618879 : ℝ)) < |Real.pi - a / b| := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r12
  have htl : (0 : ℝ) < 6.5301349 - (4 - 0.2936932458) - 2 * 0.000179696751 - 0.000181258752 - 10.54035512 + 10.5403551 - 0.000000000018 := by norm_num
  have hgap : sigPC 500 1000000000000 - sigM 500 1000000000000 < tauC 500 1000000000000 := by linarith
  have hT : tauC 500 1000000000000 * ((1000000000000 : ℕ) : ℝ) ≤ 2824096180000 :=
    (mul_le_mul_of_nonneg_right (tauC_le 500 1000000000000 (by norm_num)) (Nat.cast_nonneg _)).trans
      (by norm_num)
  exact pi_effective_range hB1 hB2 hB4 hB5 500 1000000000000 (by norm_num) (by norm_num) (by norm_num)
    6.04618878 111.58 2824096180000 6.04618879 hgap kappa_r12 Lambda_r12 hT (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.04618879` for every `b ≥ 10^1226801120766`** (`K = 500`, `n₁ = 10^12`). -/
theorem pi_effective_range_r12_pow10 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ 1226801120766 ≤ b → ∀ a : ℤ, (b : ℝ) ^ (-(6.04618879 : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  exact pi_effective_range_r12 hB1 hB2 hB4 hB5 b
    (le_trans (ceil_exp_add_one_le_pow _ _ (by norm_num) (by norm_num)) hb) a

/-! ### Instance `K = 1292`, `n₁ = 10^13` -/

lemma bounds_r13 :
    sigPC 1292 10000000000000 ≤ 4 - 0.293856701 + 0.00009113197 + 10.54035512 ∧
    6.5301349 - (4 - 0.293856701) - 2 * 0.00009113197 - 0.000091406086 - 10.54035512 + 10.5403551 - 0.000000000002 ≤
      tauC 1292 10000000000000 - (sigPC 1292 10000000000000 - sigM 1292 10000000000000) ∧
    14 ≤ sigPC 1292 10000000000000 := by
  have hv : (0.293856701 : ℝ) ≤ varpiK 1292 :=
    le_trans (by unfold Ta Tb; norm_num) (varpiK_ge_sharp 1292 (by norm_num))
  have hsK : √((1292 : ℕ) : ℝ) ≤ 35.9445 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hSB : SBeta 1292 ≤ 1.2248 + 4 * 35.9445 :=
    (SBeta_le 1292 (by norm_num)).trans
      (add_le_add sqrt_three_halves_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hSA : SAlpha 1292 ≤ 1.1548 + 4 * 35.9445 :=
    (SAlpha_le 1292 (by norm_num)).trans
      (add_le_add sqrt_four_thirds_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hlK := log_nat_le_of_pow2 1292 11 (by norm_num) (by norm_num)
  have hB : Bsum 1292 ≤ 18.764142 := (Bsum_le_of 1292 (by norm_num) _ hlK).trans (by norm_num)
  have hA : Asum 1292 ≤ 18.256548 := (Asum_le_of 1292 (by norm_num) _ hlK).trans (by norm_num)
  have h4 : √(4 * ((10000000000000 : ℕ) : ℝ)) ≤ 6324555.321 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h1 : √((10000000000000 : ℕ) : ℝ) ≤ 3162277.661 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsp0 := sPlus_le_of 1292 10000000000000 _ _ _ _ _ (by norm_num) h4 h1 hSB hB hA
  have hsp : sPlus 1292 10000000000000 ≤ (4 - varpiK 1292) + 0.00009113197 := by
    refine hsp0.trans (add_le_add le_rfl ?_)
    norm_num
  have hsm0 := sMinus_ge_of 1292 10000000000000 _ _ _ _ _ (by norm_num) h4 h1 hSA hB hA
  have hsm : (4 - varpiK 1292) - 0.000091406086 ≤ sMinus 1292 10000000000000 := by
    refine le_trans (sub_le_sub le_rfl ?_) hsm0
    norm_num
  have hlog := log_pow10_le 13 10000000000000 (by norm_num)
  have he : (3 + Real.log 2 + Real.log ((10000000000000 : ℕ) : ℝ) / 2) / ((10000000000000 : ℕ) : ℝ) ≤ 0.000000000002 :=
    (logterm_le_of 10000000000000 _ (by norm_num) hlog).trans (by norm_num)
  exact inst_bounds 1292 10000000000000 (by norm_num) _ _ _ _ hv hsp hsm he

/-- `κ ≤ 6.04533031` at `K = 1292`, `n₁ = 10^13`. -/
lemma kappa_r13 : kappaE (tauC 1292 10000000000000) (sigPC 1292 10000000000000) (sigM 1292 10000000000000) ≤ 6.04533031 := by
  obtain ⟨hs, ht, -⟩ := bounds_r13
  exact kappa_le_of 1292 10000000000000 _ _ 6.04533031 hs ht (by norm_num) (by norm_num) (by norm_num)

/-- `Λ' ≤ 111.56` at `K = 1292`, `n₁ = 10^13`. -/
lemma Lambda_r13 :
    logCESharp (tauC 1292 10000000000000) (sigPC 1292 10000000000000) (sigM 1292 10000000000000) (Real.log 4) 0 0 ≤ 111.56 := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r13
  exact logCESharp_le_of 1292 10000000000000 _ _ 6.04533031 5.5363 111.56 hs (by linarith) ht (by norm_num) kappa_r13
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.04533032` for every `b ≥ ⌈exp 28240961800000⌉₊ + 1`** (`K = 1292`, `n₁ = 10^13`). -/
theorem pi_effective_range_r13 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, ⌈Real.exp 28240961800000⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.04533032 : ℝ)) < |Real.pi - a / b| := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r13
  have htl : (0 : ℝ) < 6.5301349 - (4 - 0.293856701) - 2 * 0.00009113197 - 0.000091406086 - 10.54035512 + 10.5403551 - 0.000000000002 := by norm_num
  have hgap : sigPC 1292 10000000000000 - sigM 1292 10000000000000 < tauC 1292 10000000000000 := by linarith
  have hT : tauC 1292 10000000000000 * ((10000000000000 : ℕ) : ℝ) ≤ 28240961800000 :=
    (mul_le_mul_of_nonneg_right (tauC_le 1292 10000000000000 (by norm_num)) (Nat.cast_nonneg _)).trans
      (by norm_num)
  exact pi_effective_range hB1 hB2 hB4 hB5 1292 10000000000000 (by norm_num) (by norm_num) (by norm_num)
    6.04533031 111.56 28240961800000 6.04533032 hgap kappa_r13 Lambda_r13 hT (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.04533032` for every `b ≥ 10^12268011207647`** (`K = 1292`, `n₁ = 10^13`). -/
theorem pi_effective_range_r13_pow10 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ 12268011207647 ≤ b → ∀ a : ℤ, (b : ℝ) ^ (-(6.04533032 : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  exact pi_effective_range_r13 hB1 hB2 hB4 hB5 b
    (le_trans (ceil_exp_add_one_le_pow _ _ (by norm_num) (by norm_num)) hb) a

/-! ### Instance `K = 2784`, `n₁ = 10^14` -/

lemma bounds_r14 :
    sigPC 2784 100000000000000 ≤ 4 - 0.2939120057 + 0.000042758726 + 10.54035512 ∧
    6.5301349 - (4 - 0.2939120057) - 2 * 0.000042758726 - 0.000042625577 - 10.54035512 + 10.5403551 - 0.000000000001 ≤
      tauC 2784 100000000000000 - (sigPC 2784 100000000000000 - sigM 2784 100000000000000) ∧
    14 ≤ sigPC 2784 100000000000000 := by
  have hv : (0.2939120057 : ℝ) ≤ varpiK 2784 :=
    le_trans (by unfold Ta Tb; norm_num) (varpiK_ge_sharp 2784 (by norm_num))
  have hsK : √((2784 : ℕ) : ℝ) ≤ 52.7637 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hSB : SBeta 2784 ≤ 1.2248 + 4 * 52.7637 :=
    (SBeta_le 2784 (by norm_num)).trans
      (add_le_add sqrt_three_halves_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hSA : SAlpha 2784 ≤ 1.1548 + 4 * 52.7637 :=
    (SAlpha_le 2784 (by norm_num)).trans
      (add_le_add sqrt_four_thirds_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hlK := log_nat_le_of_pow2 2784 12 (by norm_num) (by norm_num)
  have hB : Bsum 2784 ≤ 20.150436 := (Bsum_le_of 2784 (by norm_num) _ hlK).trans (by norm_num)
  have hA : Asum 2784 ≤ 19.642843 := (Asum_le_of 2784 (by norm_num) _ hlK).trans (by norm_num)
  have h4 : √(4 * ((100000000000000 : ℕ) : ℝ)) ≤ 20000000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h1 : √((100000000000000 : ℕ) : ℝ) ≤ 10000000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsp0 := sPlus_le_of 2784 100000000000000 _ _ _ _ _ (by norm_num) h4 h1 hSB hB hA
  have hsp : sPlus 2784 100000000000000 ≤ (4 - varpiK 2784) + 0.000042758726 := by
    refine hsp0.trans (add_le_add le_rfl ?_)
    norm_num
  have hsm0 := sMinus_ge_of 2784 100000000000000 _ _ _ _ _ (by norm_num) h4 h1 hSA hB hA
  have hsm : (4 - varpiK 2784) - 0.000042625577 ≤ sMinus 2784 100000000000000 := by
    refine le_trans (sub_le_sub le_rfl ?_) hsm0
    norm_num
  have hlog := log_pow10_le 14 100000000000000 (by norm_num)
  have he : (3 + Real.log 2 + Real.log ((100000000000000 : ℕ) : ℝ) / 2) / ((100000000000000 : ℕ) : ℝ) ≤ 0.000000000001 :=
    (logterm_le_of 100000000000000 _ (by norm_num) hlog).trans (by norm_num)
  exact inst_bounds 2784 100000000000000 (by norm_num) _ _ _ _ hv hsp hsm he

/-- `κ ≤ 6.04493478` at `K = 2784`, `n₁ = 10^14`. -/
lemma kappa_r14 : kappaE (tauC 2784 100000000000000) (sigPC 2784 100000000000000) (sigM 2784 100000000000000) ≤ 6.04493478 := by
  obtain ⟨hs, ht, -⟩ := bounds_r14
  exact kappa_le_of 2784 100000000000000 _ _ 6.04493478 hs ht (by norm_num) (by norm_num) (by norm_num)

/-- `Λ' ≤ 111.56` at `K = 2784`, `n₁ = 10^14`. -/
lemma Lambda_r14 :
    logCESharp (tauC 2784 100000000000000) (sigPC 2784 100000000000000) (sigM 2784 100000000000000) (Real.log 4) 0 0 ≤ 111.56 := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r14
  exact logCESharp_le_of 2784 100000000000000 _ _ 6.04493478 5.5359 111.56 hs (by linarith) ht (by norm_num) kappa_r14
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.04493479` for every `b ≥ ⌈exp 282409618000000⌉₊ + 1`** (`K = 2784`, `n₁ = 10^14`). -/
theorem pi_effective_range_r14 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, ⌈Real.exp 282409618000000⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.04493479 : ℝ)) < |Real.pi - a / b| := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r14
  have htl : (0 : ℝ) < 6.5301349 - (4 - 0.2939120057) - 2 * 0.000042758726 - 0.000042625577 - 10.54035512 + 10.5403551 - 0.000000000001 := by norm_num
  have hgap : sigPC 2784 100000000000000 - sigM 2784 100000000000000 < tauC 2784 100000000000000 := by linarith
  have hT : tauC 2784 100000000000000 * ((100000000000000 : ℕ) : ℝ) ≤ 282409618000000 :=
    (mul_le_mul_of_nonneg_right (tauC_le 2784 100000000000000 (by norm_num)) (Nat.cast_nonneg _)).trans
      (by norm_num)
  exact pi_effective_range hB1 hB2 hB4 hB5 2784 100000000000000 (by norm_num) (by norm_num) (by norm_num)
    6.04493478 111.56 282409618000000 6.04493479 hgap kappa_r14 Lambda_r14 hT (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.04493479` for every `b ≥ 10^122680112076457`** (`K = 2784`, `n₁ = 10^14`). -/
theorem pi_effective_range_r14_pow10 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ 122680112076457 ≤ b → ∀ a : ℤ, (b : ℝ) ^ (-(6.04493479 : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  exact pi_effective_range_r14 hB1 hB2 hB4 hB5 b
    (le_trans (ceil_exp_add_one_le_pow _ _ (by norm_num) (by norm_num)) hb) a

/-! ### Instance `K = 5000`, `n₁ = 10^15` -/

lemma bounds_r15 :
    sigPC 5000 1000000000000000 ≤ 4 - 0.2939332314 + 0.000018806544 + 10.54035512 ∧
    6.5301349 - (4 - 0.2939332314) - 2 * 0.000018806544 - 0.000018544606 - 10.54035512 + 10.5403551 - 0.000000000001 ≤
      tauC 5000 1000000000000000 - (sigPC 5000 1000000000000000 - sigM 5000 1000000000000000) ∧
    14 ≤ sigPC 5000 1000000000000000 := by
  have hv : (0.2939332314 : ℝ) ≤ varpiK 5000 :=
    le_trans (by unfold Ta Tb; norm_num) (varpiK_ge_sharp 5000 (by norm_num))
  have hsK : √((5000 : ℕ) : ℝ) ≤ 70.7107 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hSB : SBeta 5000 ≤ 1.2248 + 4 * 70.7107 :=
    (SBeta_le 5000 (by norm_num)).trans
      (add_le_add sqrt_three_halves_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hSA : SAlpha 5000 ≤ 1.1548 + 4 * 70.7107 :=
    (SAlpha_le 5000 (by norm_num)).trans
      (add_le_add sqrt_four_thirds_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hlK := log_nat_le_of_pow2 5000 13 (by norm_num) (by norm_num)
  have hB : Bsum 5000 ≤ 21.53673 := (Bsum_le_of 5000 (by norm_num) _ hlK).trans (by norm_num)
  have hA : Asum 5000 ≤ 21.029137 := (Asum_le_of 5000 (by norm_num) _ hlK).trans (by norm_num)
  have h4 : √(4 * ((1000000000000000 : ℕ) : ℝ)) ≤ 63245553.204 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h1 : √((1000000000000000 : ℕ) : ℝ) ≤ 31622776.602 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsp0 := sPlus_le_of 5000 1000000000000000 _ _ _ _ _ (by norm_num) h4 h1 hSB hB hA
  have hsp : sPlus 5000 1000000000000000 ≤ (4 - varpiK 5000) + 0.000018806544 := by
    refine hsp0.trans (add_le_add le_rfl ?_)
    norm_num
  have hsm0 := sMinus_ge_of 5000 1000000000000000 _ _ _ _ _ (by norm_num) h4 h1 hSA hB hA
  have hsm : (4 - varpiK 5000) - 0.000018544606 ≤ sMinus 5000 1000000000000000 := by
    refine le_trans (sub_le_sub le_rfl ?_) hsm0
    norm_num
  have hlog := log_pow10_le 15 1000000000000000 (by norm_num)
  have he : (3 + Real.log 2 + Real.log ((1000000000000000 : ℕ) : ℝ) / 2) / ((1000000000000000 : ℕ) : ℝ) ≤ 0.000000000001 :=
    (logterm_le_of 1000000000000000 _ (by norm_num) hlog).trans (by norm_num)
  exact inst_bounds 5000 1000000000000000 (by norm_num) _ _ _ _ hv hsp hsm he

/-- `κ ≤ 6.04475227` at `K = 5000`, `n₁ = 10^15`. -/
lemma kappa_r15 : kappaE (tauC 5000 1000000000000000) (sigPC 5000 1000000000000000) (sigM 5000 1000000000000000) ≤ 6.04475227 := by
  obtain ⟨hs, ht, -⟩ := bounds_r15
  exact kappa_le_of 5000 1000000000000000 _ _ 6.04475227 hs ht (by norm_num) (by norm_num) (by norm_num)

/-- `Λ' ≤ 111.55` at `K = 5000`, `n₁ = 10^15`. -/
lemma Lambda_r15 :
    logCESharp (tauC 5000 1000000000000000) (sigPC 5000 1000000000000000) (sigM 5000 1000000000000000) (Real.log 4) 0 0 ≤ 111.55 := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r15
  exact logCESharp_le_of 5000 1000000000000000 _ _ 6.04475227 5.5357 111.55 hs (by linarith) ht (by norm_num) kappa_r15
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.04475228` for every `b ≥ ⌈exp 2824096180000000⌉₊ + 1`** (`K = 5000`, `n₁ = 10^15`). -/
theorem pi_effective_range_r15 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, ⌈Real.exp 2824096180000000⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.04475228 : ℝ)) < |Real.pi - a / b| := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r15
  have htl : (0 : ℝ) < 6.5301349 - (4 - 0.2939332314) - 2 * 0.000018806544 - 0.000018544606 - 10.54035512 + 10.5403551 - 0.000000000001 := by norm_num
  have hgap : sigPC 5000 1000000000000000 - sigM 5000 1000000000000000 < tauC 5000 1000000000000000 := by linarith
  have hT : tauC 5000 1000000000000000 * ((1000000000000000 : ℕ) : ℝ) ≤ 2824096180000000 :=
    (mul_le_mul_of_nonneg_right (tauC_le 5000 1000000000000000 (by norm_num)) (Nat.cast_nonneg _)).trans
      (by norm_num)
  exact pi_effective_range hB1 hB2 hB4 hB5 5000 1000000000000000 (by norm_num) (by norm_num) (by norm_num)
    6.04475227 111.55 2824096180000000 6.04475228 hgap kappa_r15 Lambda_r15 hT (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.04475228` for every `b ≥ 10^1226801120764554`** (`K = 5000`, `n₁ = 10^15`). -/
theorem pi_effective_range_r15_pow10 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ 1226801120764554 ≤ b → ∀ a : ℤ, (b : ℝ) ^ (-(6.04475228 : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  exact pi_effective_range_r15 hB1 hB2 hB4 hB5 b
    (le_trans (ceil_exp_add_one_le_pow _ _ (by norm_num) (by norm_num)) hb) a

/-! ### Instance `K = 10772`, `n₁ = 10^16` -/

lemma bounds_r16 :
    sigPC 10772 10000000000000000 ≤ 4 - 0.2939475202 + 0.000009422466 + 10.54035512 ∧
    6.5301349 - (4 - 0.2939475202) - 2 * 0.000009422466 - 0.000009119802 - 10.54035512 + 10.5403551 - 0.000000000001 ≤
      tauC 10772 10000000000000000 - (sigPC 10772 10000000000000000 - sigM 10772 10000000000000000) ∧
    14 ≤ sigPC 10772 10000000000000000 := by
  have hv : (0.2939475202 : ℝ) ≤ varpiK 10772 :=
    le_trans (by unfold Ta Tb; norm_num) (varpiK_ge_sharp 10772 (by norm_num))
  have hsK : √((10772 : ℕ) : ℝ) ≤ 103.7883 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hSB : SBeta 10772 ≤ 1.2248 + 4 * 103.7883 :=
    (SBeta_le 10772 (by norm_num)).trans
      (add_le_add sqrt_three_halves_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hSA : SAlpha 10772 ≤ 1.1548 + 4 * 103.7883 :=
    (SAlpha_le 10772 (by norm_num)).trans
      (add_le_add sqrt_four_thirds_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hlK := log_nat_le_of_pow2 10772 14 (by norm_num) (by norm_num)
  have hB : Bsum 10772 ≤ 22.923025 := (Bsum_le_of 10772 (by norm_num) _ hlK).trans (by norm_num)
  have hA : Asum 10772 ≤ 22.415431 := (Asum_le_of 10772 (by norm_num) _ hlK).trans (by norm_num)
  have h4 : √(4 * ((10000000000000000 : ℕ) : ℝ)) ≤ 200000000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h1 : √((10000000000000000 : ℕ) : ℝ) ≤ 100000000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsp0 := sPlus_le_of 10772 10000000000000000 _ _ _ _ _ (by norm_num) h4 h1 hSB hB hA
  have hsp : sPlus 10772 10000000000000000 ≤ (4 - varpiK 10772) + 0.000009422466 := by
    refine hsp0.trans (add_le_add le_rfl ?_)
    norm_num
  have hsm0 := sMinus_ge_of 10772 10000000000000000 _ _ _ _ _ (by norm_num) h4 h1 hSA hB hA
  have hsm : (4 - varpiK 10772) - 0.000009119802 ≤ sMinus 10772 10000000000000000 := by
    refine le_trans (sub_le_sub le_rfl ?_) hsm0
    norm_num
  have hlog := log_pow10_le 16 10000000000000000 (by norm_num)
  have he : (3 + Real.log 2 + Real.log ((10000000000000000 : ℕ) : ℝ) / 2) / ((10000000000000000 : ℕ) : ℝ) ≤ 0.000000000001 :=
    (logterm_le_of 10000000000000000 _ (by norm_num) hlog).trans (by norm_num)
  exact inst_bounds 10772 10000000000000000 (by norm_num) _ _ _ _ hv hsp hsm he

/-- `κ ≤ 6.044668` at `K = 10772`, `n₁ = 10^16`. -/
lemma kappa_r16 : kappaE (tauC 10772 10000000000000000) (sigPC 10772 10000000000000000) (sigM 10772 10000000000000000) ≤ 6.044668 := by
  obtain ⟨hs, ht, -⟩ := bounds_r16
  exact kappa_le_of 10772 10000000000000000 _ _ 6.044668 hs ht (by norm_num) (by norm_num) (by norm_num)

/-- `Λ' ≤ 111.55` at `K = 10772`, `n₁ = 10^16`. -/
lemma Lambda_r16 :
    logCESharp (tauC 10772 10000000000000000) (sigPC 10772 10000000000000000) (sigM 10772 10000000000000000) (Real.log 4) 0 0 ≤ 111.55 := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r16
  exact logCESharp_le_of 10772 10000000000000000 _ _ 6.044668 5.5356 111.55 hs (by linarith) ht (by norm_num) kappa_r16
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.04466801` for every `b ≥ ⌈exp 28240961800000000⌉₊ + 1`** (`K = 10772`, `n₁ = 10^16`). -/
theorem pi_effective_range_r16 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, ⌈Real.exp 28240961800000000⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.04466801 : ℝ)) < |Real.pi - a / b| := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r16
  have htl : (0 : ℝ) < 6.5301349 - (4 - 0.2939475202) - 2 * 0.000009422466 - 0.000009119802 - 10.54035512 + 10.5403551 - 0.000000000001 := by norm_num
  have hgap : sigPC 10772 10000000000000000 - sigM 10772 10000000000000000 < tauC 10772 10000000000000000 := by linarith
  have hT : tauC 10772 10000000000000000 * ((10000000000000000 : ℕ) : ℝ) ≤ 28240961800000000 :=
    (mul_le_mul_of_nonneg_right (tauC_le 10772 10000000000000000 (by norm_num)) (Nat.cast_nonneg _)).trans
      (by norm_num)
  exact pi_effective_range hB1 hB2 hB4 hB5 10772 10000000000000000 (by norm_num) (by norm_num) (by norm_num)
    6.044668 111.55 28240961800000000 6.04466801 hgap kappa_r16 Lambda_r16 hT (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.04466801` for every `b ≥ 10^12268011207645527`** (`K = 10772`, `n₁ = 10^16`). -/
theorem pi_effective_range_r16_pow10 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ 12268011207645527 ≤ b → ∀ a : ℤ, (b : ℝ) ^ (-(6.04466801 : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  exact pi_effective_range_r16 hB1 hB2 hB4 hB5 b
    (le_trans (ceil_exp_add_one_le_pow _ _ (by norm_num) (by norm_num)) hb) a

/-! ### Instance `K = 524288`, `n₁ = 10^30` -/

lemma bounds_r30 :
    sigPC 524288 1000000000000000000000000000000 ≤ 4 - 0.2939596436 + 0.000001554659 + 10.54035512 ∧
    6.5301349 - (4 - 0.2939596436) - 2 * 0.000001554659 - 0.00000123316 - 10.54035512 + 10.5403551 - 0.000000000001 ≤
      tauC 524288 1000000000000000000000000000000 - (sigPC 524288 1000000000000000000000000000000 - sigM 524288 1000000000000000000000000000000) ∧
    14 ≤ sigPC 524288 1000000000000000000000000000000 := by
  have hv : (0.2939596436 : ℝ) ≤ varpiK 524288 :=
    le_trans (by unfold Ta Tb; norm_num) (varpiK_ge_sharp 524288 (by norm_num))
  have hsK : √((524288 : ℕ) : ℝ) ≤ 724.0774 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hSB : SBeta 524288 ≤ 1.2248 + 4 * 724.0774 :=
    (SBeta_le 524288 (by norm_num)).trans
      (add_le_add sqrt_three_halves_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hSA : SAlpha 524288 ≤ 1.1548 + 4 * 724.0774 :=
    (SAlpha_le 524288 (by norm_num)).trans
      (add_le_add sqrt_four_thirds_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hlK := log_nat_le_of_pow2 524288 19 (by norm_num) (by norm_num)
  have hB : Bsum 524288 ≤ 29.854497 := (Bsum_le_of 524288 (by norm_num) _ hlK).trans (by norm_num)
  have hA : Asum 524288 ≤ 29.346903 := (Asum_le_of 524288 (by norm_num) _ hlK).trans (by norm_num)
  have h4 : √(4 * ((1000000000000000000000000000000 : ℕ) : ℝ)) ≤ 2000000000000000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h1 : √((1000000000000000000000000000000 : ℕ) : ℝ) ≤ 1000000000000000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsp0 := sPlus_le_of 524288 1000000000000000000000000000000 _ _ _ _ _ (by norm_num) h4 h1 hSB hB hA
  have hsp : sPlus 524288 1000000000000000000000000000000 ≤ (4 - varpiK 524288) + 0.000001554659 := by
    refine hsp0.trans (add_le_add le_rfl ?_)
    norm_num
  have hsm0 := sMinus_ge_of 524288 1000000000000000000000000000000 _ _ _ _ _ (by norm_num) h4 h1 hSA hB hA
  have hsm : (4 - varpiK 524288) - 0.00000123316 ≤ sMinus 524288 1000000000000000000000000000000 := by
    refine le_trans (sub_le_sub le_rfl ?_) hsm0
    norm_num
  have hlog := log_pow10_le 30 1000000000000000000000000000000 (by norm_num)
  have he : (3 + Real.log 2 + Real.log ((1000000000000000000000000000000 : ℕ) : ℝ) / 2) / ((1000000000000000000000000000000 : ℕ) : ℝ) ≤ 0.000000000001 :=
    (logterm_le_of 1000000000000000000000000000000 _ (by norm_num) hlog).trans (by norm_num)
  exact inst_bounds 524288 1000000000000000000000000000000 (by norm_num) _ _ _ _ hv hsp hsm he

/-- `κ ≤ 6.04459707` at `K = 524288`, `n₁ = 10^30`. -/
lemma kappa_r30 : kappaE (tauC 524288 1000000000000000000000000000000) (sigPC 524288 1000000000000000000000000000000) (sigM 524288 1000000000000000000000000000000) ≤ 6.04459707 := by
  obtain ⟨hs, ht, -⟩ := bounds_r30
  exact kappa_le_of 524288 1000000000000000000000000000000 _ _ 6.04459707 hs ht (by norm_num) (by norm_num) (by norm_num)

/-- `Λ' ≤ 111.55` at `K = 524288`, `n₁ = 10^30`. -/
lemma Lambda_r30 :
    logCESharp (tauC 524288 1000000000000000000000000000000) (sigPC 524288 1000000000000000000000000000000) (sigM 524288 1000000000000000000000000000000) (Real.log 4) 0 0 ≤ 111.55 := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r30
  exact logCESharp_le_of 524288 1000000000000000000000000000000 _ _ 6.04459707 5.5355 111.55 hs (by linarith) ht (by norm_num) kappa_r30
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.04459708` for every `b ≥ ⌈exp 2824096180000000000000000000000⌉₊ + 1`** (`K = 524288`, `n₁ = 10^30`). -/
theorem pi_effective_range_r30 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, ⌈Real.exp 2824096180000000000000000000000⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.04459708 : ℝ)) < |Real.pi - a / b| := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r30
  have htl : (0 : ℝ) < 6.5301349 - (4 - 0.2939596436) - 2 * 0.000001554659 - 0.00000123316 - 10.54035512 + 10.5403551 - 0.000000000001 := by norm_num
  have hgap : sigPC 524288 1000000000000000000000000000000 - sigM 524288 1000000000000000000000000000000 < tauC 524288 1000000000000000000000000000000 := by linarith
  have hT : tauC 524288 1000000000000000000000000000000 * ((1000000000000000000000000000000 : ℕ) : ℝ) ≤ 2824096180000000000000000000000 :=
    (mul_le_mul_of_nonneg_right (tauC_le 524288 1000000000000000000000000000000 (by norm_num)) (Nat.cast_nonneg _)).trans
      (by norm_num)
  exact pi_effective_range hB1 hB2 hB4 hB5 524288 1000000000000000000000000000000 (by norm_num) (by norm_num) (by norm_num)
    6.04459707 111.55 2824096180000000000000000000000 6.04459708 hgap kappa_r30 Lambda_r30 hT (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `6.04459708` for every `b ≥ 10^1226801120764552562988705473503`** (`K = 524288`, `n₁ = 10^30`). -/
theorem pi_effective_range_r30_pow10 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ 1226801120764552562988705473503 ≤ b → ∀ a : ℤ, (b : ℝ) ^ (-(6.04459708 : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  exact pi_effective_range_r30 hB1 hB2 hB4 hB5 b
    (le_trans (ceil_exp_add_one_le_pow _ _ (by norm_num) (by norm_num)) hb) a

/-! ## 5. The closed form at `K = 2¹⁹`, `n₁ = 10³⁰` -/

/-- `logCE ≤ 14246398000000000000000000000000` (`≈ 1.424640e31`) at `K = 2¹⁹`, `n₁ = 10³⁰`. -/
lemma logCE_r30 :
    logCE (tauC 524288 1000000000000000000000000000000) (sigPC 524288 1000000000000000000000000000000) (sigM 524288 1000000000000000000000000000000) (Real.log 4) 0 0 1000000000000000000000000000000 ≤ 14246398000000000000000000000000 := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r30
  exact logCE_le_of 524288 1000000000000000000000000000000 _ _ 6.04459707 5.5355 14246398000000000000000000000000 hs (by linarith) ht (by norm_num) kappa_r30
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Closed form, `κ₀ = 6.04459707 < 6.0446`.** Under `HypB1`, `HypB2` (integer form), `HypB4`,
`HypB5`: for every `μ > 6.04459707` and every `b ≥ ⌈exp (1.424640e31/(μ - 6.04459707))⌉₊ + 1`,
`|π - a/b| > b^{-μ}`. -/
theorem pi_effective_closed (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (μ : ℝ) (hμ : 6.04459707 < μ) :
    ∀ b : ℕ, ⌈Real.exp (14246398000000000000000000000000 / (μ - 6.04459707))⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-μ) < |Real.pi - a / b| := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r30
  have htl : (0 : ℝ) < 6.5301349 - (4 - 0.2939596436) - 2 * 0.000001554659 - 0.00000123316 - 10.54035512 + 10.5403551 - 0.000000000001 := by norm_num
  have hgap : sigPC 524288 1000000000000000000000000000000 - sigM 524288 1000000000000000000000000000000 < tauC 524288 1000000000000000000000000000000 := by linarith
  exact pi_effective_closed_of hB1 hB2 hB4 hB5 524288 1000000000000000000000000000000 (by norm_num) (by norm_num) (by norm_num)
    6.04459707 14246398000000000000000000000000 hgap kappa_r30 logCE_r30 (by norm_num) μ hμ

/-- **The paper's exponent `6.0446`, closed form**: `|π - a/b| > b^{-6.0446}` for every
`b ≥ ⌈exp (1.424640e31/(6.0446 - 6.04459707))⌉₊ + 1`. -/
theorem pi_effective_6_0446 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, ⌈Real.exp (14246398000000000000000000000000 / (6.0446 - 6.04459707))⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.0446 : ℝ)) < |Real.pi - a / b| :=
  pi_effective_closed hB1 hB2 hB4 hB5 6.0446 (by norm_num)

/-- **`6.0446` from an explicit `b` on** (sharpened form, `n₁ = 10³⁰`): `|π - a/b| > b^{-6.0446}`
for every `b ≥ 10^1226801120764552562988705473503`. -/
theorem pi_effective_6_0446_from (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ 1226801120764552562988705473503 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.0446 : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  have h := pi_effective_range_r30_pow10 hB1 hB2 hB4 hB5 b hb a
  have hb1 : (1 : ℝ) ≤ b := by
    have : 1 ≤ b := le_trans (Nat.one_le_pow _ _ (by norm_num)) hb
    exact_mod_cast this
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)) h

/-- **`6.0455` (the paper's uniform exponent, phase 4) from an explicit `b` on** (`K = 2784`, `n₁ = 10¹⁴`):
`|π - a/b| > b^{-6.0455}` for every `b ≥ 10^122680112076457`. -/
theorem pi_effective_6_0455_from (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ 122680112076457 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.0455 : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  have h := pi_effective_range_r14_pow10 hB1 hB2 hB4 hB5 b hb a
  have hb1 : (1 : ℝ) ≤ b := by
    have : 1 ≤ b := le_trans (Nat.one_le_pow _ _ (by norm_num)) hb
    exact_mod_cast this
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)) h

/-- **`6.0482` (the uniform exponent of phase 1) from an explicit `b` on** (`K = 253`, `n₁ = 10¹¹`):
`|π - a/b| > b^{-6.0482}` for every `b ≥ 10^122680112078`. -/
theorem pi_effective_6_0482_from (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ 122680112078 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.0482 : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  have h := pi_effective_range_r11_pow10 hB1 hB2 hB4 hB5 b hb a
  have hb1 : (1 : ℝ) ≤ b := by
    have : 1 ≤ b := le_trans (Nat.one_le_pow _ _ (by norm_num)) hb
    exact_mod_cast this
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)) h

end PiMeasure.Effective

#print axioms PiMeasure.Effective.cPS_le_LamHi_pow
#print axioms PiMeasure.Effective.cPS_upper
#print axioms PiMeasure.Effective.rho_le_sharp
#print axioms PiMeasure.Effective.exists_forms_closed
#print axioms PiMeasure.Effective.pi_effective_closed_of
#print axioms PiMeasure.Effective.pi_effective_range
#print axioms PiMeasure.Effective.kappa_r7
#print axioms PiMeasure.Effective.kappa_r8
#print axioms PiMeasure.Effective.kappa_r9
#print axioms PiMeasure.Effective.kappa_r10
#print axioms PiMeasure.Effective.kappa_r11
#print axioms PiMeasure.Effective.kappa_r12
#print axioms PiMeasure.Effective.kappa_r13
#print axioms PiMeasure.Effective.kappa_r14
#print axioms PiMeasure.Effective.kappa_r15
#print axioms PiMeasure.Effective.kappa_r16
#print axioms PiMeasure.Effective.kappa_r30
#print axioms PiMeasure.Effective.Lambda_r7
#print axioms PiMeasure.Effective.Lambda_r8
#print axioms PiMeasure.Effective.Lambda_r9
#print axioms PiMeasure.Effective.Lambda_r10
#print axioms PiMeasure.Effective.Lambda_r11
#print axioms PiMeasure.Effective.Lambda_r12
#print axioms PiMeasure.Effective.Lambda_r13
#print axioms PiMeasure.Effective.Lambda_r14
#print axioms PiMeasure.Effective.Lambda_r15
#print axioms PiMeasure.Effective.Lambda_r16
#print axioms PiMeasure.Effective.Lambda_r30
#print axioms PiMeasure.Effective.pi_effective_range_r7
#print axioms PiMeasure.Effective.pi_effective_range_r8
#print axioms PiMeasure.Effective.pi_effective_range_r9
#print axioms PiMeasure.Effective.pi_effective_range_r10
#print axioms PiMeasure.Effective.pi_effective_range_r11
#print axioms PiMeasure.Effective.pi_effective_range_r12
#print axioms PiMeasure.Effective.pi_effective_range_r13
#print axioms PiMeasure.Effective.pi_effective_range_r14
#print axioms PiMeasure.Effective.pi_effective_range_r15
#print axioms PiMeasure.Effective.pi_effective_range_r16
#print axioms PiMeasure.Effective.pi_effective_range_r30
#print axioms PiMeasure.Effective.pi_effective_range_r7_pow10
#print axioms PiMeasure.Effective.pi_effective_range_r8_pow10
#print axioms PiMeasure.Effective.pi_effective_range_r9_pow10
#print axioms PiMeasure.Effective.pi_effective_range_r10_pow10
#print axioms PiMeasure.Effective.pi_effective_range_r11_pow10
#print axioms PiMeasure.Effective.pi_effective_range_r12_pow10
#print axioms PiMeasure.Effective.pi_effective_range_r13_pow10
#print axioms PiMeasure.Effective.pi_effective_range_r14_pow10
#print axioms PiMeasure.Effective.pi_effective_range_r15_pow10
#print axioms PiMeasure.Effective.pi_effective_range_r16_pow10
#print axioms PiMeasure.Effective.pi_effective_range_r30_pow10
#print axioms PiMeasure.Effective.varpiK_ge_sharp
#print axioms PiMeasure.Effective.logCE_r30
#print axioms PiMeasure.Effective.pi_effective_closed
#print axioms PiMeasure.Effective.pi_effective_6_0446
#print axioms PiMeasure.Effective.pi_effective_6_0446_from
#print axioms PiMeasure.Effective.pi_effective_6_0482_from
#print axioms PiMeasure.Effective.pi_effective_6_0455_from
