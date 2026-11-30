import MuPi.K2H.MultRate

/-!
# Two-sided bounds for `varpiK K`, for every `K ≥ 20` (round A-R680, lane G; optional extra)

`K2H/MultRate.lean` proves `varpiK_lower : 0.293957 ≤ varpiK 100000` only.  For the effective
bounds `Ubound`/`Vbound` of `Effective/MultBounds.lean` both a lower bound (for `U`) and an upper
bound (for `V`) of `varpiK K` are needed, for whatever `K` is chosen.  Here, for every `K ≥ 20`:

* `varpiK_ge` : `0.29395901 - (1/12)/(K + 43/200) - (1/20)/(K - 67/250) ≤ varpiK K`;
* `varpiK_le` : `varpiK K ≤ 0.29396128 - (1/12)/(K + 5/24) - (1/20)/(K - 11/40)`;
* `varpiK_le_const` : `varpiK K ≤ 0.29396128`.

Method (as for `varpiK_lower`): the first 20 terms exactly (`norm_num`), the tails by telescoping.
The lower telescoping shifts `43/200`, `67/250` are those of `MultRate.lean` (whose lemmas are
private, so they are re-proved here); the upper shifts `5/24`, `-11/40` satisfy
`(1/12)(1/(x+5/24) - 1/(x+29/24)) - (3/(3x+2) - 4/(4x+3)) = 143/((3x+2)(4x+3)(24x+5)(24x+29))` and
`(1/20)(1/(x-11/40) - 1/(x+29/40)) - (5/(5x+1) - 4/(4x+1)) = 399/((4x+1)(5x+1)(40x-11)(40x+29))`.
At `K = 10⁵` the two bounds are `0.29395768 ≤ varpiK 100000 ≤ 0.29395995` (true value `0.29395857`).
-/

namespace PiMeasure.Effective

private lemma tele1_lo {x : ℝ} (hx : 20 ≤ x) :
    (1/12 : ℝ) * (1 / (x + 43/200) - 1 / (x + 1 + 43/200)) ≤ 3 / (3 * x + 2) - 4 / (4 * x + 3) := by
  have h1 : 0 < 3 * x + 2 := by linarith
  have h2 : 0 < 4 * x + 3 := by linarith
  have h3 : 0 < x + 43/200 := by linarith
  have h4 : 0 < x + 1 + 43/200 := by linarith
  rw [div_sub_div _ _ h3.ne' h4.ne', div_sub_div _ _ h1.ne' h2.ne', mul_div_assoc',
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma tele2_lo {x : ℝ} (hx : 20 ≤ x) :
    (1/20 : ℝ) * (1 / (x - 67/250) - 1 / (x + 1 - 67/250)) ≤ 5 / (5 * x + 1) - 4 / (4 * x + 1) := by
  have h1 : 0 < 5 * x + 1 := by linarith
  have h2 : 0 < 4 * x + 1 := by linarith
  have h3 : 0 < x - 67/250 := by linarith
  have h4 : 0 < x + 1 - 67/250 := by linarith
  rw [div_sub_div _ _ h3.ne' h4.ne', div_sub_div _ _ h1.ne' h2.ne', mul_div_assoc',
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma tele1_up {x : ℝ} (hx : 0 ≤ x) :
    3 / (3 * x + 2) - 4 / (4 * x + 3) ≤ (1/12 : ℝ) * (1 / (x + 5/24) - 1 / (x + 1 + 5/24)) := by
  have h1 : 0 < 3 * x + 2 := by linarith
  have h2 : 0 < 4 * x + 3 := by linarith
  have h3 : 0 < x + 5/24 := by linarith
  have h4 : 0 < x + 1 + 5/24 := by linarith
  rw [div_sub_div _ _ h3.ne' h4.ne', div_sub_div _ _ h1.ne' h2.ne', mul_div_assoc',
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma tele2_up {x : ℝ} (hx : 1 ≤ x) :
    5 / (5 * x + 1) - 4 / (4 * x + 1) ≤ (1/20 : ℝ) * (1 / (x - 11/40) - 1 / (x + 1 - 11/40)) := by
  have h1 : 0 < 5 * x + 1 := by linarith
  have h2 : 0 < 4 * x + 1 := by linarith
  have h3 : 0 < x - 11/40 := by linarith
  have h4 : 0 < x + 1 - 11/40 := by linarith
  rw [div_sub_div _ _ h1.ne' h2.ne', div_sub_div _ _ h3.ne' h4.ne', mul_div_assoc',
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma tail1_lo (K : ℕ) (hK : 20 ≤ K) :
    (1/12 : ℝ) * (1 / (20 + 43/200) - 1 / (K + 43/200)) ≤
      ∑ k ∈ Finset.Ico 20 K, ((3 : ℝ) / (3 * k + 2) - 4 / (4 * k + 3)) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm]
    have := tele1_lo (x := (m : ℝ)) (by exact_mod_cast hm)
    push_cast
    linarith

private lemma tail2_lo (K : ℕ) (hK : 20 ≤ K) :
    (1/20 : ℝ) * (1 / (20 - 67/250) - 1 / (K - 67/250)) ≤
      ∑ k ∈ Finset.Ico 20 K, ((5 : ℝ) / (5 * k + 1) - 4 / (4 * k + 1)) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm]
    have := tele2_lo (x := (m : ℝ)) (by exact_mod_cast hm)
    push_cast
    linarith

private lemma tail1_up (K : ℕ) (hK : 20 ≤ K) :
    ∑ k ∈ Finset.Ico 20 K, ((3 : ℝ) / (3 * k + 2) - 4 / (4 * k + 3)) ≤
      (1/12 : ℝ) * (1 / (20 + 5/24) - 1 / (K + 5/24)) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm]
    have := tele1_up (x := (m : ℝ)) (by positivity)
    push_cast
    linarith

private lemma tail2_up (K : ℕ) (hK : 20 ≤ K) :
    ∑ k ∈ Finset.Ico 20 K, ((5 : ℝ) / (5 * k + 1) - 4 / (4 * k + 1)) ≤
      (1/20 : ℝ) * (1 / (20 - 11/40) - 1 / (K - 11/40)) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm]
    have hm1 : (1 : ℝ) ≤ m := by
      have : 1 ≤ m := by omega
      exact_mod_cast this
    have := tele2_up (x := (m : ℝ)) hm1
    push_cast
    linarith

/-- The first 20 terms, two-sided. -/
private lemma head_bounds :
    (0.29395901 : ℝ) - (1/12 : ℝ) * (1 / (20 + 43/200)) - (1/20 : ℝ) * (1 / (20 - 67/250)) ≤
      ∑ k ∈ Finset.range 20, ((3 : ℝ) / (3 * (k : ℝ) + 2) - 4 / (4 * (k : ℝ) + 3)) +
        ∑ k ∈ Finset.Ico (1 : ℕ) 20, ((5 : ℝ) / (5 * (k : ℝ) + 1) - 4 / (4 * (k : ℝ) + 1)) ∧
    ∑ k ∈ Finset.range 20, ((3 : ℝ) / (3 * (k : ℝ) + 2) - 4 / (4 * (k : ℝ) + 3)) +
        ∑ k ∈ Finset.Ico (1 : ℕ) 20, ((5 : ℝ) / (5 * (k : ℝ) + 1) - 4 / (4 * (k : ℝ) + 1)) ≤
      (0.29396128 : ℝ) - (1/12 : ℝ) * (1 / (20 + 5/24)) - (1/20 : ℝ) * (1 / (20 - 11/40)) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- `varpiK K` split into the first 20 terms and the two tails. -/
private lemma varpiK_split (K : ℕ) (hK : 20 ≤ K) :
    varpiK K =
      (∑ k ∈ Finset.range 20, ((3 : ℝ) / (3 * (k : ℝ) + 2) - 4 / (4 * (k : ℝ) + 3)) +
        ∑ k ∈ Finset.Ico (1 : ℕ) 20, ((5 : ℝ) / (5 * (k : ℝ) + 1) - 4 / (4 * (k : ℝ) + 1))) +
      ∑ k ∈ Finset.Ico 20 K, ((3 : ℝ) / (3 * k + 2) - 4 / (4 * k + 3)) +
      ∑ k ∈ Finset.Ico 20 K, ((5 : ℝ) / (5 * k + 1) - 4 / (4 * k + 1)) := by
  unfold varpiK
  rw [← Finset.sum_range_add_sum_Ico _ hK,
    ← Finset.sum_Ico_consecutive _ (show 1 ≤ 20 by norm_num) hK]
  ring

theorem varpiK_ge (K : ℕ) (hK : 20 ≤ K) :
    (0.29395901 : ℝ) - (1/12 : ℝ) / (K + 43/200) - (1/20 : ℝ) / (K - 67/250) ≤ varpiK K := by
  have t1 := tail1_lo K hK
  have t2 := tail2_lo K hK
  have hh := (head_bounds).1
  rw [varpiK_split K hK]
  have e1 : (1/12 : ℝ) / (K + 43/200) = (1/12 : ℝ) * (1 / (K + 43/200)) := by ring
  have e2 : (1/20 : ℝ) / (K - 67/250) = (1/20 : ℝ) * (1 / (K - 67/250)) := by ring
  rw [e1, e2]
  linarith

theorem varpiK_le (K : ℕ) (hK : 20 ≤ K) :
    varpiK K ≤ (0.29396128 : ℝ) - (1/12 : ℝ) / (K + 5/24) - (1/20 : ℝ) / (K - 11/40) := by
  have t1 := tail1_up K hK
  have t2 := tail2_up K hK
  have hh := (head_bounds).2
  rw [varpiK_split K hK]
  have e1 : (1/12 : ℝ) / (K + 5/24) = (1/12 : ℝ) * (1 / (K + 5/24)) := by ring
  have e2 : (1/20 : ℝ) / (K - 11/40) = (1/20 : ℝ) * (1 / (K - 11/40)) := by ring
  rw [e1, e2]
  linarith

theorem varpiK_le_const (K : ℕ) (hK : 20 ≤ K) : varpiK K ≤ (0.29396128 : ℝ) := by
  have h := varpiK_le K hK
  have hK' : (20 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : 0 ≤ (1/12 : ℝ) / (K + 5/24) := by positivity
  have h2 : 0 ≤ (1/20 : ℝ) / (K - 11/40) := div_nonneg (by norm_num) (by linarith)
  linarith

end PiMeasure.Effective

#print axioms PiMeasure.Effective.varpiK_ge
#print axioms PiMeasure.Effective.varpiK_le
#print axioms PiMeasure.Effective.varpiK_le_const
