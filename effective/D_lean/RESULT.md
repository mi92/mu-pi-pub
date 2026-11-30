# RESULT — A-R680 lane D: Lemma E (effective Hata lemma) in Lean 4 / Mathlib

**Status: Lemma E PROVED, corollary PROVED. No `sorry`, no new axioms.** Lean v4.30.0, Mathlib v4.30.0 (the
`RecMath` pins). One new file, no existing file touched:

`formal/RecMath/RecMath/PiMeasure/Effective/HataEffective.lean` (482 lines, sha256 `e25eb78b…d542`), namespace
`PiMeasure.Effective`, `import RecMath.PiMeasure.HataLemma` (it reuses `PiMeasure.irrational_sub_ne_zero` and the
definition `PiMeasure.ExponentLE`). The file is not added to `RecMath.lean`, because that would edit an existing file. To
build it: `cd formal/RecMath && lake build RecMath.PiMeasure.Effective.HataEffective`. The last build succeeded in 13 s
with no warnings from this file (log in `LOG.md`).

The corollary is in the same file, so there is no `HataEffectiveCorollary.lean`.

## Axioms (`#print axioms` at the end of the file, output of the last build)

```
'PiMeasure.Effective.dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.lemmaE_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.lemmaE' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.decay_of_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.decay_of_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.measure_of_exp_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.exponent_of_exp_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.exponentLE_of_exp_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three standard Mathlib axioms, the same as for `HataLemma.lean`.

## Task 1: Lemma E, statement as in the brief (`lemmaE`, line 206)

```lean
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
    1 / (2 * (b : ℝ) * Qp nhat) ≤ |θ - a / b|
```

How the hypotheses differ from the brief:
* **Two hypotheses of the brief are dropped because they follow from the others.** `q n ≠ 0` follows from
  `0 < Qm n ≤ |q n|`. `E n > 0` follows from `E n ≥ |q n θ − p n| > 0`, which uses the irrationality of θ.
* **Decay hypothesis.** It is the weakest form the brief offered: E n/Qm n takes arbitrarily small values. The index
  must satisfy `1 ≤ n`, and this cannot be dropped. Nothing constrains the values at n = 0, so for example `Qm 0 = 0`
  makes `E 0 / Qm 0 = 0` in Lean, and an unrestricted `∃ n` would hold trivially. The lemma is false without some
  decay hypothesis. Counterexample: q n = b, p n = a, E n = bΔ, Qm = Qp = b with Δ < 1/(2b²). Then S is empty and
  n̂ = N₁, but Δ < 1/(2b²) = 1/(2b·Qp n̂).
* Inside the proof, the decay hypothesis is upgraded to "∃ n ≥ N₁" (`exists_ge_of_decay`, by induction on N). This step
  uses the positivity of E n/Qm n for 1 ≤ n < N₁.

### Core form (`lemmaE_core`, line 97): every hypothesis only from N₁ on, no irrationality

```lean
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
    1 / (2 * (b : ℝ) * Qp nhat) ≤ |θ - a / b|
```

Differences from `lemmaE`:
* E need not be antitone. It suffices that `2bE n ≤ 1` holds at every n ≥ N₁.
* Decay is needed at a single index n ≥ N₁ only.
* `Irrational θ` is not needed, because this decay hypothesis already forces Δ > 0.

Use this form when the bounds hold only from some n₁ on, as the corollary does.

**Proof** (no least element and no `max S`):
1. **One index (`dichotomy`).** For a single n:
   - If the integer q a − p b is not 0, then 1 ≤ bE + |q|bΔ ≤ ½ + Qp·bΔ.
   - If it is 0, then |q|Δ = |qθ − p| ≤ E.

   So `1/(2b·Qp) ≤ Δ ∨ Δ ≤ E/Qm`. This step needs no irrationality.
2. **Contradiction by induction.** Suppose Δ < 1/(2b·Qp n̂). Then `Nat.le_induction` gives Δ ≤ E n/Qm n for every
   n ≥ N₁:
   - For N₁ ≤ n ≤ n̂, Qp n ≤ Qp n̂, so the first alternative fails.
   - For n > n̂, n is not in S, so E(n−1)/Qm(n−1) < 1/(2b·Qp n). The induction hypothesis at n−1 then rules out the
     first alternative at n.

   This contradicts the decay hypothesis. It is the contrapositive of the argument in EFFECTIVE.md §2.

### Helpers for the decay hypothesis

```lean
lemma decay_of_le_exp (E Qm : ℕ → ℝ) (C c : ℝ) (hc : 0 < c)
    (h : ∀ n, 1 ≤ n → E n / Qm n ≤ C * Real.exp (-c * n)) :
    ∀ ε : ℝ, 0 < ε → ∃ n, 1 ≤ n ∧ E n / Qm n < ε

lemma decay_of_ratio (E Qm : ℕ → ℝ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ n, 1 ≤ n → E (n + 1) / Qm (n + 1) ≤ r * (E n / Qm n)) :
    ∀ ε : ℝ, 0 < ε → ∃ n, 1 ≤ n ∧ E n / Qm n < ε
```

The first covers the brief's case E n/Qm n ≤ C·e^{−cn}. The second covers the brief's concrete hypothesis, with r = ½.
Also in the file:
- `exists_exp_lt`: an explicit n ≥ N with e^{−cn+d} < ε.
- `exists_ge_of_decay`: the decay upgrade described above.

## Task 2: corollary, exponent form with explicit constants (PROVED)

```lean
noncomputable def kappaE (τ σp σm : ℝ) : ℝ := 1 + σp / (τ - (σp - σm))

noncomputable def logCE (τ σp σm cE cp cm : ℝ) (n₁ : ℕ) : ℝ :=
  kappaE τ σp σm * Real.log 2 + σp * (n₁ + 2 + (cE + cp + cm + σp) / (τ - (σp - σm))) + cp

theorem measure_of_exp_bounds (θ : ℝ) (hθ : Irrational θ) (q p : ℕ → ℤ)
    (τ σp σm cE cp cm : ℝ) (n₁ : ℕ)
    (hσp : 0 ≤ σp) (hσ : σm ≤ σp) (hτ : σp - σm < τ)
    (hcE : 0 ≤ cE) (hcp : 0 ≤ cp) (hcm : 0 ≤ cm)
    (he : ∀ n : ℕ, n₁ ≤ n → |(q n : ℝ) * θ - p n| ≤ Real.exp (-τ * n + cE))
    (hqm : ∀ n : ℕ, n₁ ≤ n → Real.exp (σm * n - cm) ≤ |(q n : ℝ)|)
    (hqp : ∀ n : ℕ, n₁ ≤ n → |(q n : ℝ)| ≤ Real.exp (σp * n + cp))
    (b : ℕ) (hb : 1 ≤ b) (a : ℤ) :
    Real.exp (-logCE τ σp σm cE cp cm n₁) * (b : ℝ) ^ (-kappaE τ σp σm) ≤ |θ - a / b|

theorem exponent_of_exp_bounds (θ : ℝ) (hθ : Irrational θ) (q p : ℕ → ℤ)
    (τ σp σm cE cp cm : ℝ) (n₁ : ℕ)
    (hσp : 0 ≤ σp) (hσ : σm ≤ σp) (hτ : σp - σm < τ)
    (hcE : 0 ≤ cE) (hcp : 0 ≤ cp) (hcm : 0 ≤ cm)
    (he : ∀ n : ℕ, n₁ ≤ n → |(q n : ℝ) * θ - p n| ≤ Real.exp (-τ * n + cE))
    (hqm : ∀ n : ℕ, n₁ ≤ n → Real.exp (σm * n - cm) ≤ |(q n : ℝ)|)
    (hqp : ∀ n : ℕ, n₁ ≤ n → |(q n : ℝ)| ≤ Real.exp (σp * n + cp))
    (s : ℝ) (hs : 0 < s) :
    ∀ b : ℕ, ⌈Real.exp (logCE τ σp σm cE cp cm n₁ / s)⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(kappaE τ σp σm + s)) < |θ - a / b|

theorem exponentLE_of_exp_bounds (θ : ℝ) (hθ : Irrational θ) (q p : ℕ → ℤ)
    (τ σp σm cE cp cm : ℝ) (n₁ : ℕ)
    (hσp : 0 ≤ σp) (hσ : σm ≤ σp) (hτ : σp - σm < τ)
    (hcE : 0 ≤ cE) (hcp : 0 ≤ cp) (hcm : 0 ≤ cm)
    (he : ∀ n : ℕ, n₁ ≤ n → |(q n : ℝ) * θ - p n| ≤ Real.exp (-τ * n + cE))
    (hqm : ∀ n : ℕ, n₁ ≤ n → Real.exp (σm * n - cm) ≤ |(q n : ℝ)|)
    (hqp : ∀ n : ℕ, n₁ ≤ n → |(q n : ℝ)| ≤ Real.exp (σp * n + cp))
    (μ : ℝ) (hμ : kappaE τ σp σm < μ) : ExponentLE θ μ
```

In words, with t := τ − (σ⁺ − σ⁻) > 0 and κ = 1 + σ⁺/t:
- **Bound for every b.** For every b ≥ 1 and every a, |θ − a/b| ≥ e^{−L}·b^{−κ}, where
  L = κ·log 2 + σ⁺·(n₁ + 2 + (c_E + c⁺ + c⁻ + σ⁺)/t) + c⁺.
- **Exponent form.** For every slack s > 0 and every b ≥ b₀ := ⌈e^{L/s}⌉₊ + 1, |θ − a/b| > b^{−(κ+s)}.

How the hypotheses compare with the brief:
- **Weaker than the brief.** σ⁻ > 0 is not needed. The conditions used are 0 ≤ σ⁺, σ⁻ ≤ σ⁺ and σ⁺ − σ⁻ < τ.
- **Added.** c_E, c⁺, c⁻ ≥ 0. This is harmless, since upper-bound constants can always be enlarged.

The proof applies `lemmaE_core` to E n = e^{−τn+c_E}, Qp n = e^{σ⁺n+c⁺} and Qm n = e^{σ⁻n−c⁻}, with:
- N₁ = n₁ + ⌈(c_E + log 2b)/τ⌉₊
- n̂ = max N₁ ⌈1 + (log 2b + c_E + c⁺ + c⁻ + σ⁺)/t⌉₊ ≤ log(2b)/t + n₁ + 2 + (c_E + c⁺ + c⁻ + σ⁺)/t

## Not done / remarks for the orchestrator
* **The corollary's constant is poor when n₁ is large.** L contains σ⁺·n₁. With n₁ ≈ 10⁷ and σ⁺ ≈ 14.25, b₀ is about
  exp(1.4·10⁸/s). For the numbers of the round, use the per-n Lemma E (`lemmaE` / `lemmaE_core`) with the exact
  n̂(b) step structure of EFFECTIVE.md §2. The closed-form corollary is only a sanity check and a fallback.
* **Not done.** EFFECTIVE.md §5 (b)–(d) were outside this brief: the explicit D_n bounds that replace `DmultK_rate`,
  the checked tables, and the recurrence certificate. Lemma E has not yet been connected to the K2H forms
  (`K2H/Forms.lean`, `K2H/Reduction.lean`).
* **Not in the root import.** `HataEffective.lean` is not imported by `RecMath.lean`. Adding it would be a one-line edit
  to an existing file, which this brief forbids.
