import MuPi.Effective.HataEffective

/-!
# A sharpened exponent form of Lemma E (round A-R680, lane H)

Lane D's `measure_of_exp_bounds` takes `N₁ = n₁ + ⌈(c_E + log 2b)/τ⌉₊`, which puts the term
`σ⁺ n₁` into its constant `logCE`.  For the denominators with `log (2b) ≥ τ n₁ - c_E` the index
`⌈(c_E + log 2b)/τ⌉₊` is already `≥ n₁`, so the same proof works with
`N₁ = ⌈(c_E + log 2b)/τ⌉₊` and `n̂ = max N₁ ⌈1 + (log 2b + c_E + c⁺ + c⁻ + σ⁺)/(τ - (σ⁺ - σ⁻))⌉₊`,
and the constant loses its `n₁` term:

* `logCESharp τ σ⁺ σ⁻ c_E c⁺ c⁻ = κ log 2 + σ⁺ (2 + (c_E + c⁺ + c⁻ + σ⁺)/(τ - (σ⁺ - σ⁻))) + c⁺`;
* `measure_of_exp_bounds_sharp`: `|θ - a/b| ≥ exp (-Λ') b^{-κ}` whenever `log (2b) ≥ τ n₁ - c_E`;
* `exponent_of_exp_bounds_sharp`: for `s > 0` and `b ≥ ⌈exp (τ n₁ - c_E)/2⌉₊ + 1`,
  `b ≥ ⌈exp (Λ'/s)⌉₊ + 1`: `|θ - a/b| > b^{-(κ + s)}`.

The proof of `measure_of_exp_bounds_sharp` is lane D's proof of `measure_of_exp_bounds` (copied
from `HataEffective.lean`, which is not edited) with exactly these two changes.
-/

open Real

namespace PiMeasure.Effective

/-- `Λ' = κ log 2 + σ⁺ (2 + (c_E + c⁺ + c⁻ + σ⁺)/(τ - (σ⁺ - σ⁻))) + c⁺`: the constant of
`measure_of_exp_bounds_sharp` (lane D's `logCE` without the term `σ⁺ n₁`). -/
noncomputable def logCESharp (τ σp σm cE cp cm : ℝ) : ℝ :=
  kappaE τ σp σm * Real.log 2 + σp * (2 + (cE + cp + cm + σp) / (τ - (σp - σm))) + cp

/-- **Lemma E, sharpened constant.** Under the hypotheses of `measure_of_exp_bounds`, for every
`b ≥ 1` with `log (2b) ≥ τ n₁ - c_E`: `|θ - a/b| ≥ exp (-Λ') · b^{-κ}`, `Λ' = logCESharp …`. -/
theorem measure_of_exp_bounds_sharp (θ : ℝ) (hθ : Irrational θ) (q p : ℕ → ℤ)
    (τ σp σm cE cp cm : ℝ) (n₁ : ℕ)
    (hσp : 0 ≤ σp) (hσ : σm ≤ σp) (hτ : σp - σm < τ)
    (hcE : 0 ≤ cE) (hcp : 0 ≤ cp) (hcm : 0 ≤ cm)
    (he : ∀ n : ℕ, n₁ ≤ n → |(q n : ℝ) * θ - p n| ≤ Real.exp (-τ * n + cE))
    (hqm : ∀ n : ℕ, n₁ ≤ n → Real.exp (σm * n - cm) ≤ |(q n : ℝ)|)
    (hqp : ∀ n : ℕ, n₁ ≤ n → |(q n : ℝ)| ≤ Real.exp (σp * n + cp))
    (b : ℕ) (hb : 1 ≤ b) (hbig : τ * n₁ - cE ≤ Real.log (2 * b)) (a : ℤ) :
    Real.exp (-logCESharp τ σp σm cE cp cm) * (b : ℝ) ^ (-kappaE τ σp σm) ≤ |θ - a / b| := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = τ - (σp - σm) := ⟨_, rfl⟩
  have htpos : 0 < t := by rw [ht]; linarith
  have hτpos : 0 < τ := by linarith
  have htle : t ≤ τ := by rw [ht]; linarith
  have hB : (0 : ℝ) < b := by exact_mod_cast hb
  have hB1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h2B : (0 : ℝ) < 2 * b := by positivity
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.log (2 * b) := ⟨_, rfl⟩
  have hℓpos : 0 < ℓ := by rw [hℓ]; exact Real.log_pos (by linarith)
  have hℓeq : ℓ = Real.log 2 + Real.log b := by
    rw [hℓ, Real.log_mul (by norm_num) hB.ne']
  have hexpℓ : Real.exp ℓ = 2 * b := by rw [hℓ]; exact Real.exp_log h2B
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = cE + cp + cm + σp := ⟨_, rfl⟩
  have hC₀nn : 0 ≤ C₀ := by rw [hC₀]; linarith
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = ⌈(cE + ℓ) / τ⌉₊ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈1 + (ℓ + C₀) / t⌉₊ := ⟨_, rfl⟩
  have hn₁N₁ : n₁ ≤ N₁ := by
    have h1 : (n₁ : ℝ) ≤ (cE + ℓ) / τ := by
      rw [le_div_iff₀ hτpos]
      rw [← hℓ] at hbig
      linarith
    have h2 : (n₁ : ℝ) ≤ (N₁ : ℝ) := by rw [hN₁]; exact h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hN₁cast : (N₁ : ℝ) = (⌈(cE + ℓ) / τ⌉₊ : ℝ) := by rw [hN₁]
  -- (a) `2 b E n ≤ 1` for `n ≥ N₁`
  have hEb : ∀ n : ℕ, N₁ ≤ n → 2 * (b : ℝ) * Real.exp (-τ * n + cE) ≤ 1 := by
    intro n hn
    have h1 : (cE + ℓ) / τ ≤ (⌈(cE + ℓ) / τ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h4 : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _
    have h5 : cE + ℓ ≤ (n : ℝ) * τ := (div_le_iff₀ hτpos).1 (by linarith)
    rw [← hexpℓ, ← Real.exp_add, Real.exp_le_one_iff]
    linarith
  -- (b) `Qp n = exp (σ⁺ n + c⁺)` is nondecreasing
  have hQpmono : ∀ n : ℕ, N₁ ≤ n →
      Real.exp (σp * n + cp) ≤ Real.exp (σp * ((n + 1 : ℕ) : ℝ) + cp) := by
    intro n _
    apply Real.exp_le_exp.2
    push_cast
    nlinarith
  -- (c) decay at one `n ≥ N₁`
  have hΔ : 0 < |θ - a / b| := abs_pos.mpr (irrational_sub_ne_zero hθ a b)
  have hdecay : ∃ n : ℕ, N₁ ≤ n ∧
      Real.exp (-τ * n + cE) / Real.exp (σm * n - cm) < |θ - a / b| := by
    obtain ⟨n, hn, hlt⟩ := exists_exp_lt (τ + σm) (cE + cm) _ (by linarith) hΔ N₁
    refine ⟨n, hn, ?_⟩
    rw [← Real.exp_sub]
    calc Real.exp (-τ * n + cE - (σm * n - cm)) = Real.exp (-(τ + σm) * n + (cE + cm)) := by
          congr 1; ring
      _ < |θ - a / b| := hlt
  -- (d) every element of `S` is `≤ M`
  have hS : ∀ n : ℕ, N₁ < n →
      Real.exp (σm * ((n - 1 : ℕ) : ℝ) - cm) ≤
        2 * b * Real.exp (σp * n + cp) * Real.exp (-τ * ((n - 1 : ℕ) : ℝ) + cE) →
      n ≤ max N₁ M := by
    intro n hn hmem
    have hn1 : 1 ≤ n := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    rw [hcast, ← hexpℓ, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at hmem
    have h1 : ((n : ℝ) - 1) * t ≤ ℓ + C₀ := by
      rw [ht, hC₀]; linarith
    have h2 : (n : ℝ) ≤ 1 + (ℓ + C₀) / t := by
      have := (le_div_iff₀ htpos).2 h1
      linarith
    have h3 : (n : ℝ) ≤ (M : ℝ) := by
      rw [hM]; exact le_trans h2 (Nat.le_ceil _)
    have h4 : n ≤ M := by exact_mod_cast h3
    exact le_trans h4 (le_max_right _ _)
  -- Lemma E with `E n = exp (-τ n + c_E)`, `Qp n = exp (σ⁺ n + c⁺)`, `Qm n = exp (σ⁻ n - c⁻)`
  have key : 1 / (2 * (b : ℝ) * Real.exp (σp * ((max N₁ M : ℕ) : ℝ) + cp)) ≤ |θ - a / b| :=
    lemmaE_core θ q p (fun n => Real.exp (-τ * n + cE)) (fun n => Real.exp (σp * n + cp))
      (fun n => Real.exp (σm * n - cm)) a b hb N₁ (max N₁ M) (le_max_left _ _)
      (fun n hn => he n (hn₁N₁.trans hn)) hEb (fun n _ => Real.exp_pos _)
      (fun n hn => hqm n (hn₁N₁.trans hn)) (fun n hn => hqp n (hn₁N₁.trans hn))
      hQpmono hdecay hS
  -- `n̂ = max N₁ M ≤ log(2b)/t + (2 + C₀/t)` (no `n₁` term: `N₁ ≥ n₁` already)
  have hnhat : ((max N₁ M : ℕ) : ℝ) ≤ ℓ / t + (2 + C₀ / t) := by
    have hX : 0 ≤ (ℓ + C₀) / t := div_nonneg (by linarith) htpos.le
    have hsplit : (ℓ + C₀) / t = ℓ / t + C₀ / t := add_div _ _ _
    have h0 : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _
    have hA : (N₁ : ℝ) ≤ ℓ / t + (2 + C₀ / t) := by
      have h1 : (⌈(cE + ℓ) / τ⌉₊ : ℝ) < (cE + ℓ) / τ + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (by linarith) hτpos.le)
      have h2 : (cE + ℓ) / τ ≤ (cE + ℓ) / t :=
        div_le_div_of_nonneg_left (by linarith) htpos htle
      have h3 : (cE + ℓ) / t ≤ (ℓ + C₀) / t :=
        div_le_div_of_nonneg_right (by rw [hC₀]; linarith) htpos.le
      linarith
    have hB' : (M : ℝ) ≤ ℓ / t + (2 + C₀ / t) := by
      have h1 : (M : ℝ) < 1 + (ℓ + C₀) / t + 1 := by
        rw [hM]; exact Nat.ceil_lt_add_one (by linarith)
      linarith
    rw [Nat.cast_max]
    exact max_le hA hB'
  -- `exp (-logCE) · b^(-κ) ≤ 1 / (2 b Qp n̂)`
  have hfinal : Real.exp (-logCESharp τ σp σm cE cp cm) * (b : ℝ) ^ (-kappaE τ σp σm)
      ≤ 1 / (2 * (b : ℝ) * Real.exp (σp * ((max N₁ M : ℕ) : ℝ) + cp)) := by
    rw [Real.rpow_def_of_pos hB, ← Real.exp_add, ← hexpℓ, ← Real.exp_add, one_div,
      ← Real.exp_neg, Real.exp_le_exp]
    unfold logCESharp kappaE
    rw [← ht, ← hC₀]
    have hmul1 : σp * (ℓ / t) = σp / t * ℓ := by ring
    have hκℓ : σp / t * ℓ = σp / t * Real.log 2 + σp / t * Real.log b := by
      rw [hℓeq]; ring
    have hσnh := mul_le_mul_of_nonneg_left hnhat hσp
    linarith
  exact le_trans hfinal key

/-- **Exponent form, sharpened constant.** Under the hypotheses of `measure_of_exp_bounds`, for
every slack `s > 0`, every `b` with `b ≥ ⌈exp (τ n₁ - c_E)/2⌉₊ + 1` and
`b ≥ ⌈exp (Λ'/s)⌉₊ + 1`, and every `a`: `|θ - a/b| > b^{-(κ + s)}`. -/
theorem exponent_of_exp_bounds_sharp (θ : ℝ) (hθ : Irrational θ) (q p : ℕ → ℤ)
    (τ σp σm cE cp cm : ℝ) (n₁ : ℕ)
    (hσp : 0 ≤ σp) (hσ : σm ≤ σp) (hτ : σp - σm < τ)
    (hcE : 0 ≤ cE) (hcp : 0 ≤ cp) (hcm : 0 ≤ cm)
    (he : ∀ n : ℕ, n₁ ≤ n → |(q n : ℝ) * θ - p n| ≤ Real.exp (-τ * n + cE))
    (hqm : ∀ n : ℕ, n₁ ≤ n → Real.exp (σm * n - cm) ≤ |(q n : ℝ)|)
    (hqp : ∀ n : ℕ, n₁ ≤ n → |(q n : ℝ)| ≤ Real.exp (σp * n + cp))
    (s : ℝ) (hs : 0 < s) :
    ∀ b : ℕ, ⌈Real.exp (τ * n₁ - cE) / 2⌉₊ + 1 ≤ b →
      ⌈Real.exp (logCESharp τ σp σm cE cp cm / s)⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(kappaE τ σp σm + s)) < |θ - a / b| := by
  intro b hb1' hb a
  have hb1 : 1 ≤ b := by omega
  have hB : (0 : ℝ) < b := by exact_mod_cast hb1
  have hbig : τ * n₁ - cE ≤ Real.log (2 * b) := by
    have h1 : (⌈Real.exp (τ * n₁ - cE) / 2⌉₊ : ℝ) + 1 ≤ b := by exact_mod_cast hb1'
    have h2 := Nat.le_ceil (Real.exp (τ * n₁ - cE) / 2)
    have h3 : Real.exp (τ * n₁ - cE) < 2 * b := by linarith
    have h4 := Real.log_lt_log (Real.exp_pos _) h3
    rw [Real.log_exp] at h4
    linarith
  have hmain := measure_of_exp_bounds_sharp θ hθ q p τ σp σm cE cp cm n₁ hσp hσ hτ hcE hcp hcm
    he hqm hqp b hb1 hbig a
  refine lt_of_lt_of_le ?_ hmain
  have hbig' : Real.exp (logCESharp τ σp σm cE cp cm / s) < b := by
    have h1 : (⌈Real.exp (logCESharp τ σp σm cE cp cm / s)⌉₊ : ℝ) + 1 ≤ b := by
      exact_mod_cast hb
    have := Nat.le_ceil (Real.exp (logCESharp τ σp σm cE cp cm / s))
    linarith
  have hlog : logCESharp τ σp σm cE cp cm / s < Real.log b := by
    have := Real.log_lt_log (Real.exp_pos _) hbig'
    rwa [Real.log_exp] at this
  have hlog' : logCESharp τ σp σm cE cp cm < Real.log b * s := (div_lt_iff₀ hs).1 hlog
  rw [Real.rpow_def_of_pos hB, Real.rpow_def_of_pos hB, ← Real.exp_add, Real.exp_lt_exp]
  linarith

end PiMeasure.Effective

#print axioms PiMeasure.Effective.measure_of_exp_bounds_sharp
#print axioms PiMeasure.Effective.exponent_of_exp_bounds_sharp
