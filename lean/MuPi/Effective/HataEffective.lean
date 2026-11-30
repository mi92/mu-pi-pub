import MuPi.HataLemma

/-!
# The effective Hata lemma (Lemma E of round A-R680)

A per-`n`, limit-free version of Hata's measure lemma (`PiMeasure.key_bound`,
`PiMeasure.exponent_le_of_forms` in `HataLemma.lean`), following `effective/EFFECTIVE.md` §2.

**Lemma E.** Let `θ` be irrational, `q p : ℕ → ℤ`, `E Qp Qm : ℕ → ℝ` with, for `n ≥ 1`,
`|q n θ - p n| ≤ E n`, `0 < Qm n ≤ |q n| ≤ Qp n`, `E` nonincreasing, `Qp` nondecreasing and
`E n / Qm n` arbitrarily small. Fix `a : ℤ`, `b : ℕ`, `b ≥ 1`, and `N₁ ≥ 1` with `2 b E N₁ ≤ 1`.
If `n̂ ≥ N₁` bounds every `n > N₁` with `Qm (n-1) ≤ 2 b Qp n E (n-1)`, then
`1 / (2 b Qp n̂) ≤ |θ - a / b|`.

Main statements:
* `dichotomy`: at one index, `1/(2b Qp) ≤ Δ` or `Δ ≤ E/Qm` (no irrationality needed);
* `lemmaE_core`: Lemma E with every hypothesis required only for `n ≥ N₁`, and decay in the
  weakest form `∃ n ≥ N₁, E n / Qm n < |θ - a/b|` (no irrationality needed);
* `lemmaE`: Lemma E in the formulation of the brief (hypotheses for `n ≥ 1`);
* `decay_of_le_exp`: `E n / Qm n ≤ C e^{-cn}` (`c > 0`) gives the decay hypothesis of `lemmaE`;
  `decay_of_ratio`: so does `E (n+1)/Qm (n+1) ≤ r · E n/Qm n` with `0 ≤ r < 1`;
* corollary (log-linear bounds `E n = e^{-τn+c_E}`, `Qp n = e^{σ⁺n+c⁺}`, `Qm n = e^{σ⁻n-c⁻}`
  for `n ≥ n₁`): `measure_of_exp_bounds` (`|θ - a/b| ≥ e^{-logCE} b^{-κ}` for all `b ≥ 1`,
  `κ = kappaE = 1 + σ⁺/(τ - (σ⁺ - σ⁻))`, explicit `logCE`), `exponent_of_exp_bounds`
  (`|θ - a/b| > b^{-(κ+s)}` for `b ≥ ⌈exp (logCE/s)⌉₊ + 1`) and `exponentLE_of_exp_bounds`
  (`ExponentLE θ μ` for every `μ > κ`).

The hypotheses `q n ≠ 0` and `E n > 0` of the paper statement are not assumed: they follow
from `0 < Qm n ≤ |q n|` and the irrationality of `θ`.
-/

open Real

namespace PiMeasure.Effective

/-- **One index.** If `|q θ - p| ≤ E`, `2 b E ≤ 1` and `0 < Qm ≤ |q| ≤ Qp`, then either
`1 / (2 b Qp) ≤ |θ - a/b|` (when `q a - p b ≠ 0`) or `|θ - a/b| ≤ E / Qm` (when `a/b = p/q`). -/
lemma dichotomy (θ : ℝ) (q p a : ℤ) (b : ℕ) (hb : 1 ≤ b) (E Qp Qm : ℝ)
    (hE : |(q : ℝ) * θ - p| ≤ E) (hEb : 2 * (b : ℝ) * E ≤ 1)
    (hQm0 : 0 < Qm) (hQm : Qm ≤ |(q : ℝ)|) (hQp : |(q : ℝ)| ≤ Qp) :
    1 / (2 * (b : ℝ) * Qp) ≤ |θ - a / b| ∨ |θ - a / b| ≤ E / Qm := by
  have hB : (0 : ℝ) < b := by exact_mod_cast hb
  have hBne : (b : ℝ) ≠ 0 := hB.ne'
  have hQpos : 0 < |(q : ℝ)| := lt_of_lt_of_le hQm0 hQm
  have hQp0 : 0 < Qp := lt_of_lt_of_le hQpos hQp
  by_cases h0 : q * a - p * (b : ℤ) = 0
  · -- `a / b = p / q`: then `|q| Δ = |q θ - p| ≤ E`
    right
    have h0' : (q : ℝ) * a = p * b := by
      have := congrArg (fun z : ℤ => (z : ℝ)) h0
      push_cast at this
      linarith
    have hqa : (q : ℝ) * (a / b) = p := by
      rw [mul_div_assoc', h0', mul_div_assoc, div_self hBne, mul_one]
    have hid : (q : ℝ) * (θ - a / b) = q * θ - p := by
      rw [mul_sub, hqa]
    have h1 : |(q : ℝ)| * |θ - a / b| ≤ E := by
      rw [← abs_mul, hid]
      exact hE
    rw [le_div_iff₀ hQm0]
    calc |θ - a / b| * Qm ≤ |θ - a / b| * |(q : ℝ)| :=
          mul_le_mul_of_nonneg_left hQm (abs_nonneg _)
      _ = |(q : ℝ)| * |θ - a / b| := mul_comm _ _
      _ ≤ E := h1
  · -- `q a - p b` is a nonzero integer: `1 ≤ b E + |q| b Δ ≤ 1/2 + Qp b Δ`
    left
    have hone : (1 : ℝ) ≤ |(q : ℝ) * a - p * b| := by
      have := Int.one_le_abs h0
      have h' : ((1 : ℤ) : ℝ) ≤ ((|q * a - p * (b : ℤ)| : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      exact h'
    have hΔeq : |(b : ℝ) * θ - a| = b * |θ - a / b| := by
      have : (b : ℝ) * θ - a = b * (θ - a / b) := by
        rw [mul_sub, mul_div_assoc', mul_comm (b : ℝ) (a : ℝ), mul_div_assoc, div_self hBne,
          mul_one]
      rw [this, abs_mul, abs_of_pos hB]
    have hid : (q : ℝ) * a - p * b = b * (q * θ - p) - q * (b * θ - a) := by ring
    have htri : |(q : ℝ) * a - p * b| ≤ b * E + Qp * (b * |θ - a / b|) := by
      rw [hid]
      calc |(b : ℝ) * (q * θ - p) - q * (b * θ - a)|
          ≤ |(b : ℝ) * (q * θ - p)| + |(q : ℝ) * (b * θ - a)| := abs_sub _ _
        _ = b * |(q : ℝ) * θ - p| + |(q : ℝ)| * (b * |θ - a / b|) := by
          rw [abs_mul, abs_mul, abs_of_pos hB, hΔeq]
        _ ≤ b * E + Qp * (b * |θ - a / b|) := by
          have h1 : (b : ℝ) * |(q : ℝ) * θ - p| ≤ b * E := mul_le_mul_of_nonneg_left hE hB.le
          have h2 : |(q : ℝ)| * (b * |θ - a / b|) ≤ Qp * (b * |θ - a / b|) :=
            mul_le_mul_of_nonneg_right hQp (by positivity)
          linarith
    have hden : 0 < 2 * (b : ℝ) * Qp := by positivity
    rw [div_le_iff₀ hden]
    nlinarith

/-- **Lemma E, core form.** All hypotheses are required only for `n ≥ N₁`; the decay hypothesis
is the single inequality `E n / Qm n < |θ - a/b|` for one `n ≥ N₁`. Irrationality is not
needed in this form. Any `n̂ ≥ N₁` that bounds the set
`S = {n > N₁ : Qm (n-1) ≤ 2 b Qp n E (n-1)}` gives `1 / (2 b Qp n̂) ≤ |θ - a/b|`. -/
theorem lemmaE_core (θ : ℝ) (q p : ℕ → ℤ) (E Qp Qm : ℕ → ℝ) (a : ℤ) (b : ℕ) (hb : 1 ≤ b)
    (N₁ nhat : ℕ) (hN : N₁ ≤ nhat)
    (hE : ∀ n, N₁ ≤ n → |(q n : ℝ) * θ - p n| ≤ E n)
    (hEb : ∀ n, N₁ ≤ n → 2 * (b : ℝ) * E n ≤ 1)
    (hQm0 : ∀ n, N₁ ≤ n → 0 < Qm n)
    (hQm : ∀ n, N₁ ≤ n → Qm n ≤ |(q n : ℝ)|)
    (hQp : ∀ n, N₁ ≤ n → |(q n : ℝ)| ≤ Qp n)
    (hQpmono : ∀ n, N₁ ≤ n → Qp n ≤ Qp (n + 1))
    (hdecay : ∃ n, N₁ ≤ n ∧ E n / Qm n < |θ - a / b|)
    (hS : ∀ n, N₁ < n → Qm (n - 1) ≤ 2 * b * Qp n * E (n - 1) → n ≤ nhat) :
    1 / (2 * (b : ℝ) * Qp nhat) ≤ |θ - a / b| := by
  have hB : (0 : ℝ) < b := by exact_mod_cast hb
  have hQp0 : ∀ n, N₁ ≤ n → 0 < Qp n := fun n hn =>
    lt_of_lt_of_le (lt_of_lt_of_le (hQm0 n hn) (hQm n hn)) (hQp n hn)
  have hden : ∀ n, N₁ ≤ n → 0 < 2 * (b : ℝ) * Qp n := fun n hn =>
    mul_pos (mul_pos two_pos hB) (hQp0 n hn)
  -- `Qp` is nondecreasing on `[N₁, ∞)`
  have hmono : ∀ m, N₁ ≤ m → ∀ k, m ≤ k → Qp m ≤ Qp k := by
    intro m hm k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hmk ih => exact ih.trans (hQpmono k (hm.trans hmk))
  -- for `N₁ ≤ m ≤ n̂`: `1 / (2 b Qp n̂) ≤ 1 / (2 b Qp m)`
  have hsmall : ∀ m, N₁ ≤ m → m ≤ nhat →
      1 / (2 * (b : ℝ) * Qp nhat) ≤ 1 / (2 * (b : ℝ) * Qp m) := by
    intro m hm hmn
    apply one_div_le_one_div_of_le (hden m hm)
    have := hmono m hm nhat hmn
    have h2b : (0 : ℝ) ≤ 2 * b := by positivity
    exact mul_le_mul_of_nonneg_left this h2b
  by_contra hcon'
  have hcon : |θ - a / b| < 1 / (2 * (b : ℝ) * Qp nhat) := not_le.mp hcon'
  -- if `Δ < 1/(2 b Qp n̂)`, the second alternative holds for every `n ≥ N₁`
  have hall : ∀ n, N₁ ≤ n → |θ - a / b| ≤ E n / Qm n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rcases dichotomy θ (q N₁) (p N₁) a b hb (E N₁) (Qp N₁) (Qm N₁) (hE N₁ le_rfl)
          (hEb N₁ le_rfl) (hQm0 N₁ le_rfl) (hQm N₁ le_rfl) (hQp N₁ le_rfl) with h | h
      · exfalso
        have := hsmall N₁ le_rfl hN
        linarith
      · exact h
    | succ n hn ih =>
      have hn1 : N₁ ≤ n + 1 := by omega
      rcases dichotomy θ (q (n + 1)) (p (n + 1)) a b hb (E (n + 1)) (Qp (n + 1)) (Qm (n + 1))
          (hE _ hn1) (hEb _ hn1) (hQm0 _ hn1) (hQm _ hn1) (hQp _ hn1) with h | h
      · exfalso
        by_cases hle : n + 1 ≤ nhat
        · have := hsmall (n + 1) hn1 hle
          linarith
        · -- `n + 1 ∉ S`, so `E n / Qm n < 1 / (2 b Qp (n+1))`
          have hnS' : ¬ (Qm n ≤ 2 * b * Qp (n + 1) * E n) := by
            intro hmem
            have hS' := hS (n + 1) (by omega)
            simp only [Nat.add_sub_cancel] at hS'
            exact hle (hS' hmem)
          have hnS : 2 * b * Qp (n + 1) * E n < Qm n := not_le.mp hnS'
          have h2 : E n / Qm n < 1 / (2 * (b : ℝ) * Qp (n + 1)) := by
            rw [div_lt_div_iff₀ (hQm0 n hn) (hden _ hn1)]
            linarith
          linarith
      · exact h
  obtain ⟨n, hn, hlt⟩ := hdecay
  have := hall n hn
  linarith

/-- Positivity of `E n / Qm n` (from irrationality) upgrades "`E n / Qm n` is arbitrarily small
for some `n ≥ 1`" to "... for some `n ≥ N`", for every `N`. -/
lemma exists_ge_of_decay (θ : ℝ) (hθ : Irrational θ) (q p : ℕ → ℤ) (E Qm : ℕ → ℝ)
    (hE : ∀ n, 1 ≤ n → |(q n : ℝ) * θ - p n| ≤ E n)
    (hQm0 : ∀ n, 1 ≤ n → 0 < Qm n) (hQm : ∀ n, 1 ≤ n → Qm n ≤ |(q n : ℝ)|)
    (hdecay : ∀ ε : ℝ, 0 < ε → ∃ n, 1 ≤ n ∧ E n / Qm n < ε) :
    ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ n, N ≤ n ∧ 1 ≤ n ∧ E n / Qm n < ε := by
  have hpos : ∀ n, 1 ≤ n → 0 < E n / Qm n := by
    intro n hn
    have hq : q n ≠ 0 := by
      intro h
      have := lt_of_lt_of_le (hQm0 n hn) (hQm n hn)
      simp [h] at this
    have hirr : Irrational ((q n : ℝ) * θ - p n) := (hθ.intCast_mul hq).sub_intCast (p n)
    have : 0 < |(q n : ℝ) * θ - p n| := abs_pos.mpr hirr.ne_zero
    exact div_pos (lt_of_lt_of_le this (hE n hn)) (hQm0 n hn)
  intro N
  induction N with
  | zero =>
    intro ε hε
    obtain ⟨n, hn1, hn⟩ := hdecay ε hε
    exact ⟨n, Nat.zero_le _, hn1, hn⟩
  | succ N ih =>
    intro ε hε
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      obtain ⟨n, hn1, hn⟩ := hdecay ε hε
      exact ⟨n, hn1, hn1, hn⟩
    · obtain ⟨n, hNn, hn1, hn⟩ := ih (min ε (E N / Qm N)) (lt_min hε (hpos N hN))
      refine ⟨n, ?_, hn1, lt_of_lt_of_le hn (min_le_left _ _)⟩
      rcases Nat.eq_or_lt_of_le hNn with h | h
      · exfalso
        subst h
        exact lt_irrefl _ (lt_of_lt_of_le hn (min_le_right _ _))
      · exact h

/-- **Lemma E** (effective Hata lemma), in the formulation of the A-R680 brief.

Hypotheses for every `n ≥ 1`: `|q n θ - p n| ≤ E n`, `0 < Qm n ≤ |q n| ≤ Qp n`,
`E (n+1) ≤ E n`, `Qp n ≤ Qp (n+1)`; and `E n / Qm n` takes arbitrarily small values (`n ≥ 1`).
For `a : ℤ`, `b ≥ 1`, `N₁ ≥ 1` with `2 b E N₁ ≤ 1`, and any `n̂` that bounds
`S ∪ {N₁}`, `S = {n > N₁ : Qm (n-1) ≤ 2 b Qp n E (n-1)}`, we get `1/(2 b Qp n̂) ≤ |θ - a/b|`. -/
theorem lemmaE (θ : ℝ) (hθ : Irrational θ) (q p : ℕ → ℤ) (E Qp Qm : ℕ → ℝ)
    (hE : ∀ n, 1 ≤ n → |(q n : ℝ) * θ - p n| ≤ E n)
    (hQm0 : ∀ n, 1 ≤ n → 0 < Qm n)
    (hQm : ∀ n, 1 ≤ n → Qm n ≤ |(q n : ℝ)|)
    (hQp : ∀ n, 1 ≤ n → |(q n : ℝ)| ≤ Qp n)
    (hEanti : ∀ n, 1 ≤ n → E (n + 1) ≤ E n)
    (hQpmono : ∀ n, 1 ≤ n → Qp n ≤ Qp (n + 1))
    (hdecay : ∀ ε : ℝ, 0 < ε → ∃ n, 1 ≤ n ∧ E n / Qm n < ε)
    (a : ℤ) (b : ℕ) (hb : 1 ≤ b)
    (N₁ : ℕ) (hN₁ : 1 ≤ N₁) (hN₁E : 2 * (b : ℝ) * E N₁ ≤ 1)
    (nhat : ℕ) (hN : N₁ ≤ nhat)
    (hS : ∀ n, N₁ < n → Qm (n - 1) ≤ 2 * b * Qp n * E (n - 1) → n ≤ nhat) :
    1 / (2 * (b : ℝ) * Qp nhat) ≤ |θ - a / b| := by
  have hΔ : 0 < |θ - a / b| := abs_pos.mpr (irrational_sub_ne_zero hθ a b)
  obtain ⟨n, hn, -, hlt⟩ :=
    exists_ge_of_decay θ hθ q p E Qm hE hQm0 hQm hdecay N₁ _ hΔ
  have hanti : ∀ n, N₁ ≤ n → E n ≤ E N₁ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (hEanti n (hN₁.trans hn)).trans ih
  have h2b : (0 : ℝ) ≤ 2 * b := by positivity
  exact lemmaE_core θ q p E Qp Qm a b hb N₁ nhat hN
    (fun n hn => hE n (hN₁.trans hn))
    (fun n hn => le_trans (mul_le_mul_of_nonneg_left (hanti n hn) h2b) hN₁E)
    (fun n hn => hQm0 n (hN₁.trans hn))
    (fun n hn => hQm n (hN₁.trans hn))
    (fun n hn => hQp n (hN₁.trans hn))
    (fun n hn => hQpmono n (hN₁.trans hn))
    ⟨n, hn, hlt⟩ hS

/-- `exp (-c n + d)` is eventually below any `ε > 0` (explicitly: from
`n = N + ⌈(d - log ε)/c⌉₊ + 1` on). -/
lemma exists_exp_lt (c d ε : ℝ) (hc : 0 < c) (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ Real.exp (-c * n + d) < ε := by
  refine ⟨N + ⌈(d - Real.log ε) / c⌉₊ + 1, by omega, ?_⟩
  have h1 : (d - Real.log ε) / c ≤ (⌈(d - Real.log ε) / c⌉₊ : ℝ) := Nat.le_ceil _
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h2 : (d - Real.log ε) / c < ((N + ⌈(d - Real.log ε) / c⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have h3 : d - Real.log ε < c * ((N + ⌈(d - Real.log ε) / c⌉₊ + 1 : ℕ) : ℝ) := by
    have := (div_lt_iff₀ hc).1 h2
    linarith
  calc Real.exp (-c * ((N + ⌈(d - Real.log ε) / c⌉₊ + 1 : ℕ) : ℝ) + d)
      < Real.exp (Real.log ε) := Real.exp_lt_exp.2 (by linarith)
    _ = ε := Real.exp_log hε

/-- The decay hypothesis of `lemmaE` holds when `E n / Qm n ≤ C e^{-c n}` (`n ≥ 1`), `c > 0`. -/
lemma decay_of_le_exp (E Qm : ℕ → ℝ) (C c : ℝ) (hc : 0 < c)
    (h : ∀ n, 1 ≤ n → E n / Qm n ≤ C * Real.exp (-c * n)) :
    ∀ ε : ℝ, 0 < ε → ∃ n, 1 ≤ n ∧ E n / Qm n < ε := by
  intro ε hε
  rcases le_or_gt C 0 with hC | hC
  · refine ⟨1, le_rfl, lt_of_le_of_lt (h 1 le_rfl) ?_⟩
    have : C * Real.exp (-c * ((1 : ℕ) : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC (Real.exp_pos _).le
    linarith
  · obtain ⟨n, hn, hlt⟩ := exists_exp_lt c (Real.log C) ε hc hε 1
    refine ⟨n, hn, lt_of_le_of_lt (h n hn) ?_⟩
    calc C * Real.exp (-c * n) = Real.exp (-c * n + Real.log C) := by
          rw [Real.exp_add, Real.exp_log hC, mul_comm]
      _ < ε := hlt

/-- The decay hypothesis of `lemmaE` from a ratio bound `E (n+1)/Qm (n+1) ≤ r · E n/Qm n`
(`n ≥ 1`, `0 ≤ r < 1`; the brief's concrete form is `r = 1/2`). -/
lemma decay_of_ratio (E Qm : ℕ → ℝ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ n, 1 ≤ n → E (n + 1) / Qm (n + 1) ≤ r * (E n / Qm n)) :
    ∀ ε : ℝ, 0 < ε → ∃ n, 1 ≤ n ∧ E n / Qm n < ε := by
  have hbound : ∀ n, 1 ≤ n → E n / Qm n ≤ r ^ (n - 1) * (E 1 / Qm 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      calc E (n + 1) / Qm (n + 1) ≤ r * (E n / Qm n) := h n hn
        _ ≤ r * (r ^ (n - 1) * (E 1 / Qm 1)) := mul_le_mul_of_nonneg_left ih hr0
        _ = r ^ (n + 1 - 1) * (E 1 / Qm 1) := by
          rw [Nat.add_sub_cancel, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
  intro ε hε
  rcases le_or_gt (E 1 / Qm 1) 0 with hA | hA
  · exact ⟨1, le_rfl, by linarith⟩
  · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hA) hr1
    refine ⟨k + 1, by omega, ?_⟩
    have h1 := hbound (k + 1) (by omega)
    rw [Nat.add_sub_cancel] at h1
    calc E (k + 1) / Qm (k + 1) ≤ r ^ k * (E 1 / Qm 1) := h1
      _ < ε / (E 1 / Qm 1) * (E 1 / Qm 1) := mul_lt_mul_of_pos_right hk hA
      _ = ε := div_mul_cancel₀ ε hA.ne'

/-! ## Corollary: log-linear bounds give an explicit constant and an explicit `b₀` -/

/-- The exponent `κ = 1 + σ⁺ / (τ - (σ⁺ - σ⁻))` of the effective lemma under log-linear
bounds (`EFFECTIVE.md` §2, Remark (ii)). -/
noncomputable def kappaE (τ σp σm : ℝ) : ℝ := 1 + σp / (τ - (σp - σm))

/-- The logarithm of the inverse constant in `measure_of_exp_bounds`:
`|θ - a/b| ≥ exp (-logCE …) · b ^ (-kappaE …)` for all `b ≥ 1`. -/
noncomputable def logCE (τ σp σm cE cp cm : ℝ) (n₁ : ℕ) : ℝ :=
  kappaE τ σp σm * Real.log 2 + σp * (n₁ + 2 + (cE + cp + cm + σp) / (τ - (σp - σm))) + cp

/-- **Effective Hata lemma with explicit constant.** If for all `n ≥ n₁`
`|q n θ - p n| ≤ exp (-τ n + cE)` and `exp (σ⁻ n - c⁻) ≤ |q n| ≤ exp (σ⁺ n + c⁺)`, with
`0 ≤ σ⁺`, `σ⁻ ≤ σ⁺`, `σ⁺ - σ⁻ < τ` and nonnegative constants, then for every `b ≥ 1` and `a`,
`|θ - a/b| ≥ exp (-logCE) · b ^ (-κ)`, `κ = 1 + σ⁺/(τ - (σ⁺ - σ⁻))`.
(Proof: `lemmaE_core` with `N₁ = n₁ + ⌈(c_E + log 2b)/τ⌉₊` and
`n̂ = max N₁ ⌈1 + (log 2b + c_E + c⁺ + c⁻ + σ⁺)/(τ - (σ⁺ - σ⁻))⌉₊`.) -/
theorem measure_of_exp_bounds (θ : ℝ) (hθ : Irrational θ) (q p : ℕ → ℤ)
    (τ σp σm cE cp cm : ℝ) (n₁ : ℕ)
    (hσp : 0 ≤ σp) (hσ : σm ≤ σp) (hτ : σp - σm < τ)
    (hcE : 0 ≤ cE) (hcp : 0 ≤ cp) (hcm : 0 ≤ cm)
    (he : ∀ n : ℕ, n₁ ≤ n → |(q n : ℝ) * θ - p n| ≤ Real.exp (-τ * n + cE))
    (hqm : ∀ n : ℕ, n₁ ≤ n → Real.exp (σm * n - cm) ≤ |(q n : ℝ)|)
    (hqp : ∀ n : ℕ, n₁ ≤ n → |(q n : ℝ)| ≤ Real.exp (σp * n + cp))
    (b : ℕ) (hb : 1 ≤ b) (a : ℤ) :
    Real.exp (-logCE τ σp σm cE cp cm n₁) * (b : ℝ) ^ (-kappaE τ σp σm) ≤ |θ - a / b| := by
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
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = n₁ + ⌈(cE + ℓ) / τ⌉₊ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈1 + (ℓ + C₀) / t⌉₊ := ⟨_, rfl⟩
  have hn₁N₁ : n₁ ≤ N₁ := by rw [hN₁]; exact Nat.le_add_right _ _
  have hN₁cast : (N₁ : ℝ) = (n₁ : ℝ) + (⌈(cE + ℓ) / τ⌉₊ : ℝ) := by rw [hN₁, Nat.cast_add]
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
  -- `n̂ = max N₁ M ≤ log(2b)/t + (n₁ + 2 + C₀/t)`
  have hnhat : ((max N₁ M : ℕ) : ℝ) ≤ ℓ / t + (n₁ + 2 + C₀ / t) := by
    have hX : 0 ≤ (ℓ + C₀) / t := div_nonneg (by linarith) htpos.le
    have hsplit : (ℓ + C₀) / t = ℓ / t + C₀ / t := add_div _ _ _
    have h0 : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _
    have hA : (N₁ : ℝ) ≤ ℓ / t + (n₁ + 2 + C₀ / t) := by
      have h1 : (⌈(cE + ℓ) / τ⌉₊ : ℝ) < (cE + ℓ) / τ + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (by linarith) hτpos.le)
      have h2 : (cE + ℓ) / τ ≤ (cE + ℓ) / t :=
        div_le_div_of_nonneg_left (by linarith) htpos htle
      have h3 : (cE + ℓ) / t ≤ (ℓ + C₀) / t :=
        div_le_div_of_nonneg_right (by rw [hC₀]; linarith) htpos.le
      linarith
    have hB' : (M : ℝ) ≤ ℓ / t + (n₁ + 2 + C₀ / t) := by
      have h1 : (M : ℝ) < 1 + (ℓ + C₀) / t + 1 := by
        rw [hM]; exact Nat.ceil_lt_add_one (by linarith)
      linarith
    rw [Nat.cast_max]
    exact max_le hA hB'
  -- `exp (-logCE) · b^(-κ) ≤ 1 / (2 b Qp n̂)`
  have hfinal : Real.exp (-logCE τ σp σm cE cp cm n₁) * (b : ℝ) ^ (-kappaE τ σp σm)
      ≤ 1 / (2 * (b : ℝ) * Real.exp (σp * ((max N₁ M : ℕ) : ℝ) + cp)) := by
    rw [Real.rpow_def_of_pos hB, ← Real.exp_add, ← hexpℓ, ← Real.exp_add, one_div,
      ← Real.exp_neg, Real.exp_le_exp]
    unfold logCE kappaE
    rw [← ht, ← hC₀]
    have hmul1 : σp * (ℓ / t) = σp / t * ℓ := by ring
    have hκℓ : σp / t * ℓ = σp / t * Real.log 2 + σp / t * Real.log b := by
      rw [hℓeq]; ring
    have hσnh := mul_le_mul_of_nonneg_left hnhat hσp
    linarith
  exact le_trans hfinal key

/-- **Exponent form with explicit `b₀`.** Under the hypotheses of `measure_of_exp_bounds`, for
every slack `s > 0` and every `b ≥ b₀ := ⌈exp (logCE / s)⌉₊ + 1`,
`|θ - a/b| > b ^ (-(κ + s))`, `κ = 1 + σ⁺/(τ - (σ⁺ - σ⁻))`. -/
theorem exponent_of_exp_bounds (θ : ℝ) (hθ : Irrational θ) (q p : ℕ → ℤ)
    (τ σp σm cE cp cm : ℝ) (n₁ : ℕ)
    (hσp : 0 ≤ σp) (hσ : σm ≤ σp) (hτ : σp - σm < τ)
    (hcE : 0 ≤ cE) (hcp : 0 ≤ cp) (hcm : 0 ≤ cm)
    (he : ∀ n : ℕ, n₁ ≤ n → |(q n : ℝ) * θ - p n| ≤ Real.exp (-τ * n + cE))
    (hqm : ∀ n : ℕ, n₁ ≤ n → Real.exp (σm * n - cm) ≤ |(q n : ℝ)|)
    (hqp : ∀ n : ℕ, n₁ ≤ n → |(q n : ℝ)| ≤ Real.exp (σp * n + cp))
    (s : ℝ) (hs : 0 < s) :
    ∀ b : ℕ, ⌈Real.exp (logCE τ σp σm cE cp cm n₁ / s)⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(kappaE τ σp σm + s)) < |θ - a / b| := by
  intro b hb a
  have hb1 : 1 ≤ b := by omega
  have hB : (0 : ℝ) < b := by exact_mod_cast hb1
  have hmain := measure_of_exp_bounds θ hθ q p τ σp σm cE cp cm n₁ hσp hσ hτ hcE hcp hcm
    he hqm hqp b hb1 a
  refine lt_of_lt_of_le ?_ hmain
  have hbig : Real.exp (logCE τ σp σm cE cp cm n₁ / s) < b := by
    have h1 : (⌈Real.exp (logCE τ σp σm cE cp cm n₁ / s)⌉₊ : ℝ) + 1 ≤ b := by
      exact_mod_cast hb
    have := Nat.le_ceil (Real.exp (logCE τ σp σm cE cp cm n₁ / s))
    linarith
  have hlog : logCE τ σp σm cE cp cm n₁ / s < Real.log b := by
    have := Real.log_lt_log (Real.exp_pos _) hbig
    rwa [Real.log_exp] at this
  have hlog' : logCE τ σp σm cE cp cm n₁ < Real.log b * s := (div_lt_iff₀ hs).1 hlog
  rw [Real.rpow_def_of_pos hB, Real.rpow_def_of_pos hB, ← Real.exp_add, Real.exp_lt_exp]
  linarith

/-- In the notation of `HataLemma.lean`: the irrationality exponent of `θ` is at most any
`μ > 1 + σ⁺/(τ - (σ⁺ - σ⁻))`, with the explicit threshold of `exponent_of_exp_bounds`. -/
theorem exponentLE_of_exp_bounds (θ : ℝ) (hθ : Irrational θ) (q p : ℕ → ℤ)
    (τ σp σm cE cp cm : ℝ) (n₁ : ℕ)
    (hσp : 0 ≤ σp) (hσ : σm ≤ σp) (hτ : σp - σm < τ)
    (hcE : 0 ≤ cE) (hcp : 0 ≤ cp) (hcm : 0 ≤ cm)
    (he : ∀ n : ℕ, n₁ ≤ n → |(q n : ℝ) * θ - p n| ≤ Real.exp (-τ * n + cE))
    (hqm : ∀ n : ℕ, n₁ ≤ n → Real.exp (σm * n - cm) ≤ |(q n : ℝ)|)
    (hqp : ∀ n : ℕ, n₁ ≤ n → |(q n : ℝ)| ≤ Real.exp (σp * n + cp))
    (μ : ℝ) (hμ : kappaE τ σp σm < μ) : ExponentLE θ μ := by
  have h := exponent_of_exp_bounds θ hθ q p τ σp σm cE cp cm n₁ hσp hσ hτ hcE hcp hcm
    he hqm hqp (μ - kappaE τ σp σm) (by linarith)
  refine ⟨⌈Real.exp (logCE τ σp σm cE cp cm n₁ / (μ - kappaE τ σp σm))⌉₊ + 1,
    fun b hb a => ?_⟩
  have := h b hb a
  have e : kappaE τ σp σm + (μ - kappaE τ σp σm) = μ := by ring
  rwa [e] at this

end PiMeasure.Effective

#print axioms PiMeasure.Effective.dichotomy
#print axioms PiMeasure.Effective.lemmaE_core
#print axioms PiMeasure.Effective.lemmaE
#print axioms PiMeasure.Effective.decay_of_le_exp
#print axioms PiMeasure.Effective.decay_of_ratio
#print axioms PiMeasure.Effective.measure_of_exp_bounds
#print axioms PiMeasure.Effective.exponent_of_exp_bounds
#print axioms PiMeasure.Effective.exponentLE_of_exp_bounds
