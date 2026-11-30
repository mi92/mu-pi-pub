# RESULT — A-R680 lane H: the effective irrationality measure of π, assembled in Lean 4 / Mathlib

**Status: general theorem PROVED, numeric corollary PROVED (μ = 6.05 and μ = 6.1, both with explicit b₀).**
There is no `sorry`, no `native_decide` and no new axiom. All 13 printed theorems depend on
`[propext, Classical.choice, Quot.sound]` only. Lean and Mathlib are v4.30.0 (the `RecMath` pins).

Every statement takes lane G's four published prime estimates as hypotheses (`HypB1`, `HypB2` in integer form, `HypB4`,
`HypB5`). These are theorems in the literature, not in Mathlib. Nothing else is assumed.

## 1. Files

* **New:** `formal/RecMath/RecMath/PiMeasure/Effective/Main.lean`, namespace `PiMeasure.Effective`.
  - 873 lines, sha256 `56ec3c2ce4f7a338567475cdb38a177bafd5ea61d9b3bdc55e5f08252faf971a`.
  - Imports `Effective.HataEffective`, `Effective.GrowthLower`, `Effective.MultBounds`, `Effective.VarpiBounds`,
    `K2H.Forms` and `K2H.Decay`.
* **Edited (the one permitted edit):** `formal/RecMath/RecMath.lean`. Six lines were appended at the end:
  ```
  import RecMath.PiMeasure.Effective.HataEffective
  import RecMath.PiMeasure.Effective.Recurrence
  import RecMath.PiMeasure.Effective.GrowthLower
  import RecMath.PiMeasure.Effective.MultBounds
  import RecMath.PiMeasure.Effective.VarpiBounds
  import RecMath.PiMeasure.Effective.Main
  ```
  - sha256 before `782552d17572437038532f84478b25fd993b899ee6141b76911189832eb39905`.
  - sha256 after `d9302513d908bee4196abeddf6e31f303a8232e6d478d33336bb5fd6cffa3737`.
  - `VarpiBounds` was added as well, because it is one of the round's new Effective modules and `Main` imports it.
* **Supporting scripts** (Python, exact `fractions`/mpmath; they only choose and double-check the constants, and Lean
  re-proves every claim): `checks/scan.py` (choice of K) and `checks/exact.py` (enclosures), with outputs `*.out`, all in
  this directory.
* **Not touched:** `K2H/Main.lean` and every other existing file. I did not import `K2H/Main.lean`, because its olean
  predated lane G's de-privatisation of `MultRate.lean`. The two lemmas I needed from it are re-proved under new names:
  `Dmult_dvd_DmultK_eff` and `DmultK_pos_eff`.

## 2. Build commands and times (run from `formal/RecMath`, Mathlib cached)

| command | result |
|---|---|
| `lake env lean RecMath/PiMeasure/Effective/Main.lean` (check while developing) | 13–16 s each, clean |
| `lake build RecMath.PiMeasure.Effective.Main` | built Main only, in 15 s (19 s wall); everything else replayed |
| `lake build --no-build RecMath` (before the edit) | only `K2H.Main` was out of date (lane G's `MultRate` edit), plus the root |
| `lake build RecMath` (first run) | rebuilt `K2H.Main` (10 s) and `RecMath` (8.5 s); 23 s wall; success |
| `lake build RecMath` (after a final docstring fix) | rebuilt `RecMath` (8.7 s); 12 s wall; success |

* **Warnings in my file:** one, Mathlib's style linter `linter.style.header` ("Copyright too short!"). The pre-existing
  `K2H.lean` and `K2H/Main.lean` get the same warning. There are no other warnings.
* **Processes:** none left running.

## 3. Hypotheses (lane G, `Effective/MultBounds.lean`, unchanged)

```lean
def HypB1 : Prop := ∀ x : ℝ, 11 < x → x ≤ 10 ^ 19 → |x - Chebyshev.psi x| ≤ 0.94 * √x          -- Büthe 2018 (1.5)
def HypB2 : Prop :=                                                                              -- Büthe 2018 (1.6), integers
  ∀ m : ℕ, 1423 ≤ m → (m : ℝ) ≤ 10 ^ 19 → (m : ℝ) - Chebyshev.theta m ≤ 1.95 * √(m : ℝ)
def HypB4 : Prop := ∀ x : ℝ, 0 ≤ x → Chebyshev.theta x ≤ (1 + 1.93378e-8) * x                -- BKLNW 2021 Cor. 2.1
def HypB5 : Prop := ∀ x : ℝ, 10 ^ 19 < x → (1 - 1.9667e-8) * x < Chebyshev.theta x          -- BKLNW Table 14
```

## 4. The constants (explicit real expressions of K, n₁)

```lean
noncomputable def sPlus (K n₁ : ℕ) : ℝ :=
  (4 - varpiK K) + (0.94 * √(4 * n₁) + (2 * K - 1) + 1.95 * √n₁ * SBeta K) / n₁ +
    1e-7 * 4 + 1.9667e-8 * Bsum K + 1.93378e-8 * Asum K
noncomputable def sMinus (K n₁ : ℕ) : ℝ :=
  (4 - varpiK K) - (1.95 * √(4 * n₁) + (2 * K - 1) + 1.95 * √n₁ * SAlpha K) / n₁ -
    1.9667e-8 * 4 - 1.93378e-8 * Bsum K - 1.9667e-8 * Asum K
noncomputable def tauE (K n₁ : ℕ) : ℝ := 6.530134 - sPlus K n₁
noncomputable def sigP (K n₁ : ℕ) : ℝ := sPlus K n₁ + 10.540357
noncomputable def sigM (K n₁ : ℕ) : ℝ :=
  sMinus K n₁ + Real.log (LamLo : ℝ) - (3 + Real.log 2 + Real.log n₁ / 2) / n₁
```

The constants of Lemma E are c_E = log 4 and c⁺ = c⁻ = 0. `kappaE` and `logCE` are lane D's definitions.

## 5. Exact theorem statements (copied from `Main.lean`)

### General

```lean
theorem exists_forms (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (K n₁ : ℕ) (hK : 1 ≤ K) (h1 : 4 * K ^ 2 ≤ n₁) (h2 : 1423 * K ≤ n₁) :
    ∃ q p : ℕ → ℤ,
      (∀ n : ℕ, n₁ ≤ n →
        |(q n : ℝ) * Real.pi - p n| ≤ Real.exp (-(tauE K n₁) * n + Real.log 4)) ∧
      (∀ n : ℕ, n₁ ≤ n → Real.exp (sigM K n₁ * n - 0) ≤ |(q n : ℝ)|) ∧
      (∀ n : ℕ, n₁ ≤ n → |(q n : ℝ)| ≤ Real.exp (sigP K n₁ * n + 0)) ∧
      0 ≤ sigP K n₁ ∧ sigM K n₁ ≤ sigP K n₁

theorem pi_effective_of_gap (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (K n₁ : ℕ) (hK : 1 ≤ K) (h1 : 4 * K ^ 2 ≤ n₁) (h2 : 1423 * K ≤ n₁)
    (hgap : sigP K n₁ - sigM K n₁ < tauE K n₁) :
    ∀ μ : ℝ, kappaE (tauE K n₁) (sigP K n₁) (sigM K n₁) < μ →
      ∀ b : ℕ, ⌈Real.exp (logCE (tauE K n₁) (sigP K n₁) (sigM K n₁) (Real.log 4) 0 0 n₁ /
          (μ - kappaE (tauE K n₁) (sigP K n₁) (sigM K n₁)))⌉₊ + 1 ≤ b →
        ∀ a : ℤ, (b : ℝ) ^ (-μ) < |Real.pi - a / b|

theorem pi_measure_of_gap (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (K n₁ : ℕ) (hK : 1 ≤ K) (h1 : 4 * K ^ 2 ≤ n₁) (h2 : 1423 * K ≤ n₁)
    (hgap : sigP K n₁ - sigM K n₁ < tauE K n₁) (b : ℕ) (hb : 1 ≤ b) (a : ℤ) :
    Real.exp (-logCE (tauE K n₁) (sigP K n₁) (sigM K n₁) (Real.log 4) 0 0 n₁) *
      (b : ℝ) ^ (-kappaE (tauE K n₁) (sigP K n₁) (sigM K n₁)) ≤ |Real.pi - a / b|

lemma gap_of_le (K n₁ : ℕ) (hK : 1 ≤ K) (hK9 : K ≤ 10 ^ 9) (h2 : 1423 * K ≤ n₁) :
    sigP K n₁ - sigM K n₁ < tauE K n₁

theorem pi_effective (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (K n₁ : ℕ) (hK : 1 ≤ K) (hK9 : K ≤ 10 ^ 9) (h1 : 4 * K ^ 2 ≤ n₁) (h2 : 1423 * K ≤ n₁)
    (τ σp σm cE cp cm : ℝ) (hτ : τ = 6.530134 - sPlus K n₁)
    (hσp : σp = sPlus K n₁ + 10.540357)
    (hσm : σm = sMinus K n₁ + Real.log (LamLo : ℝ) - (3 + Real.log 2 + Real.log n₁ / 2) / n₁)
    (hcE : cE = Real.log 4) (hcp : cp = 0) (hcm : cm = 0) :
    ∀ μ : ℝ, kappaE τ σp σm < μ →
      ∀ b : ℕ, ⌈Real.exp (logCE τ σp σm cE cp cm n₁ / (μ - kappaE τ σp σm))⌉₊ + 1 ≤ b →
        ∀ a : ℤ, (b : ℝ) ^ (-μ) < |Real.pi - a / b|
```

### Numeric (K = 256, n₁ = 10¹¹)

```lean
lemma kappa_num :
    kappaE (tauE 256 100000000000) (sigP 256 100000000000) (sigM 256 100000000000) ≤ 6.0481
lemma logCE_num :
    logCE (tauE 256 100000000000) (sigP 256 100000000000) (sigM 256 100000000000)
      (Real.log 4) 0 0 100000000000 ≤ 1.424733e12

theorem pi_effective_6_05 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, ⌈Real.exp 7.5e14⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.05 : ℝ)) < |Real.pi - a / b|
theorem pi_effective_6_05_pow10 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ 326000000000000 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.05 : ℝ)) < |Real.pi - a / b|
theorem pi_effective_6_1 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, ⌈Real.exp 2.75e13⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.1 : ℝ)) < |Real.pi - a / b|
theorem pi_effective_6_1_pow10 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ 11950000000000 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.1 : ℝ)) < |Real.pi - a / b|
theorem pi_effective_explicit (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (μ : ℝ) (hμ : 6.0481 < μ) :
    ∀ b : ℕ, ⌈Real.exp (1.424733e12 / (μ - 6.0481))⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-μ) < |Real.pi - a / b|
theorem pi_measure_6_0481 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (b : ℕ) (hb : 1 ≤ b) (a : ℤ) :
    Real.exp (-1.424733e12) * (b : ℝ) ^ (-(6.0481 : ℝ)) ≤ |Real.pi - a / b|
```

In words, with the published estimates as hypotheses:

| statement | holds for |
|---|---|
| \|π − a/b\| > b^(−6.05) | every b ≥ ⌈e^(7.5·10¹⁴)⌉₊ + 1, in particular every b ≥ 10^(3.26·10¹⁴) |
| \|π − a/b\| > b^(−6.1) | every b ≥ 10^(1.195·10¹³) |
| \|π − a/b\| > b^(−μ) | every μ > 6.0481 and every b ≥ ⌈exp(1.424733·10¹²/(μ − 6.0481))⌉₊ + 1 |
| \|π − a/b\| ≥ e^(−1.424733·10¹²)·b^(−6.0481) | every b ≥ 1 |

## 6. `#print axioms` (output of the last `lake build RecMath.PiMeasure.Effective.Main`)

```
'PiMeasure.Effective.exists_forms' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.pi_effective_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.pi_measure_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.gap_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.pi_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.kappa_num' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.logCE_num' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.pi_effective_6_05' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.pi_effective_6_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.pi_measure_6_0481' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.pi_effective_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.pi_effective_6_05_pow10' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.pi_effective_6_1_pow10' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 7. How it is proved

**`exists_forms`.**
* *The sequences.* For n ≥ n₁, set q n := D_n·c_n/2 and p n := −D_n·u_n, with D_n = `DmultK K n`. These are integers
  by `linear_forms` and `Dmult_dvd_DmultK_eff`, which needs n ≥ 4K². Then q n·π − p n = D_n·J_n.
* *The three bounds.*
  - |J_n| ≤ 4ρⁿ ≤ 4e^(−6.530134 n), by `J534_norm_le` and `rho_le`.
  - D_n ≤ e^(U(n,K)) and D_n ≥ e^(V(n,K)), by lane G's `DmultK_le_exp` and `exp_le_DmultK`, which need n ≥ 1423K.
  - c_n ≤ 37811ⁿ ≤ e^(10.540357 n), by `Growth.cPS_le` and `Growth.exp_bound`.
  - c_n ≥ exp(r_lo·n − (log n)/2 − 3), by lane F's `cPS_lower`, which needs n ≥ 3.
* *Linearisation, done once as lemmas.* Each sublinear term t(n) is bounded by t(n₁)·n/n₁ for n ≥ n₁:
  - `sqrt_le_lin`: √x ≤ √x₁·x/x₁;
  - `sqrt_mul_le_lin`: √(cx) ≤ √(cx₁)·x/x₁;
  - `const_le_lin`: c ≤ c·x/x₁ for c ≥ 0;
  - `log_le_lin`: log x ≤ log x₁·x/x₁ for 3 ≤ x₁ ≤ x, via Mathlib's `Real.log_div_self_antitoneOn`.

  These give U(n,K) ≤ s₊·n (`Ubound_le_lin`), s₋·n ≤ V(n,K) (`lin_le_Vbound`), and
  (log n)/2 + 3 + log 2 ≤ ((log n₁)/2 + 3 + log 2)·n/n₁.
* *The side conditions* 0 ≤ σ⁺ and σ⁻ ≤ σ⁺ are derived from the bounds at n = n₁: q n₁ ≠ 0, so |q n₁| ≥ 1. They are not
  assumed.

**`pi_effective_of_gap` and `pi_measure_of_gap`** apply lane D's `exponent_of_exp_bounds` and `measure_of_exp_bounds`
with θ = π (`irrational_pi`).

**`gap_of_le`** (1 ≤ K ≤ 10⁹, n₁ ≥ 1423K) uses crude bounds:
* ϖ_K ≥ 0 (`varpiK_nonneg`, each window term is 1/((3k+2)(4k+3)) or 1/((5k+1)(4k+1)));
* √n₁ ≤ n₁/37, √(4n₁) ≤ 2n₁/37 and √n₁√K ≤ n₁/37;
* Sβ ≤ √(3/2) + 4√K and Sα ≤ √(4/3) + 4√K (lane G);
* log K ≤ 21, so B(K) ≤ 48 and A(K) ≤ 48;
* log n₁ ≤ n₁ − 1;
* log Λ_lo ≥ 10.540355.

Together these give σ⁺ − σ⁻ − τ ≤ −0.98.

**Numerics (K = 256, n₁ = 10¹¹).** Exact rational enclosures were precomputed with Python `fractions` (`checks/exact.py`, output
`checks/exact.out`). Every inequality is re-proved in Lean by `norm_num` or `linarith`:

| quantity | bound | source |
|---|---|---|
| ϖ_256 | ≥ 0.2934382 | lane G `varpiK_ge` |
| √256 | = 16 | exact |
| Sβ(256) | ≤ 65.2248 | √(3/2) ≤ 1.2248 |
| Sα(256) | ≤ 65.1548 | √(4/3) ≤ 1.1548 |
| B(256) | ≤ 17.0904 | log 256 = 8 log 2, log 2 < 0.6931471808 |
| A(256) | ≤ 15.758 | as for B |
| √(4·10¹¹) | ≤ 632456 | |
| √(10¹¹) | ≤ 316228 | |
| log 10¹¹ | ≤ 26 | 2.7182818283²⁶ ≥ 10¹¹ |
| r_lo = log Λ_lo | ≥ 10.540355 | e¹⁰ (`exp_one_lt_d9`) times a 12-term Taylor bound of e^0.540355 (`Real.exp_bound'`); margin 0.0042 against Λ_lo |
| s₊ | ≤ 4 − ϖ + 4.093·10⁻⁴ | |
| s₋ | ≥ 4 − ϖ − 4.149·10⁻⁴ | |
| t = τ − (σ⁺ − σ⁻) | ≥ 2.82233 | |
| σ⁺ | ∈ [14, 14.247329] | |
| κ | ≤ 6.0481 | exact value of the bound: 6.0480606 |
| logCE | ≤ 1.424733·10¹² | |
| 1.424733·10¹²/(6.05 − 6.0481) | = 7.4986·10¹⁴ ≤ 7.5·10¹⁴ | |
| 1.424733·10¹²/(6.1 − 6.0481) | = 2.7452·10¹³ ≤ 2.75·10¹³ | |

**Powers of ten.** These use `log 10 ≥ 2.302` (Taylor bound) and `ceil_exp_add_one_le_pow`, which states
⌈e^c⌉₊ + 1 ≤ 10^m whenever c + 2 ≤ 2.302·m. No tactic ever evaluates the power.

## 8. Deviations from the brief (all deliberate)

* **K = 256, not 464.** 256 is a perfect square, so √K = 16 and log K = 8 log 2. It is also better for the linearised
  bound. With the same Lean-provable estimates, K = 464 gives κ ≤ 6.04834 and K = 256 gives κ ≤ 6.04806 (scan over
  K = 100…529 in `checks/scan.py`, output `checks/scan.out`). The κ target of ≤ 6.0483 is met with κ ≤ 6.0481, so 6.05 − κ ≥ 0.0019.
* **σ⁺ = s₊ + 10.540357 rather than s₊ + log 37811.** `exp_bound` gives 37811 ≤ e^10.540357; the loss is less than
  10⁻⁶ in σ⁺.
* **`pi_effective` has the extra hypothesis K ≤ 10⁹.** Without some bound on K the brief's statement is false:
  - s₊ and s₋ contain ±(1.9667·10⁻⁸·B(K) + 1.93378·10⁻⁸·A(K)) ≈ ±8·10⁻⁸·log K.
  - So the gap σ⁺ − σ⁻ < τ fails once log K ≳ 1.2·10⁷.
  - kappaE then has a nonpositive denominator, and the claimed bound would contradict Dirichlet.

  `pi_effective_of_gap` keeps every K ≥ 1 and takes the gap as a hypothesis.
* **The brief's h3 : n₀ ≤ n₁ is dropped.** It follows from 1423K ≤ n₁, since then n₁ ≥ 1423 ≥ 3.
* **Additions beyond the brief:**
  - `pi_measure_of_gap` and `pi_measure_6_0481`: the bound for every b ≥ 1, with constant e^(−logCE);
  - `pi_effective_explicit`: every μ > 6.0481;
  - the two power-of-ten forms.

## 9. Pitfall worth knowing (Lean)

`linarith` failed on goals whose atoms are square roots of numeral arithmetic, for example `√(4 * 100000000000)` in
a hypothesis without decimals combined with a goal containing decimals. Apparently its preprocessing normalises the
numeral inside the square root in some hypotheses but not in others. Minimal reproduction, which fails under plain
`import Mathlib`:
`example (S : ℝ) (h1 : 0 ≤ √(4 * (100000000000:ℝ))) (h2 : 0 ≤ 1.95 * √(100000000000:ℝ) * S) :
0 ≤ 0.94 * √(4 * (100000000000:ℝ)) + (2 * 256 - 1) + 1.95 * √(100000000000:ℝ) * S := by linarith`.
The same goal with variables in place of the square roots succeeds. The fix is to `set` such terms to opaque names
before calling `linarith`.

## 10. What is NOT proved

* **The four published estimates** (Büthe 2018 (1.5) and (1.6) in integer form, and Broadbent et al. 2021 Cor. 2.1 and
  Table 14) are hypotheses. The B2 misprint caveat is in lane G §0.
* **EFFECTIVE.md Theorem 1** (|π − a/b| > b^(−6.0482) for every b ≥ 2) and the b₀ table of Theorem 2 are NOT
  formalised. They also need:
  - the exact prime table to 4·10¹¹ (lane A) for 10⁷ < n ≤ 10¹¹;
  - the continued-fraction certificate of lane C for small b;
  - the per-node bookkeeping of `assemble.py`;
  - the RH-type and Broadbent estimates for the tail.

  The Lean thresholds come from the closed-form corollary, with logCE ≈ σ⁺·n₁. They are therefore far larger than the
  round's computed b₀(μ): for example b₀(6.05) ≤ 10^(3.26·10¹⁴) here, against 2 in EFFECTIVE.md, and
  b₀(6.048) ≤ 10^(1.43·10¹¹) in the round's table. For the numbers of the paper, the per-n Lemma E (lane D's
  `lemmaE_core`) would have to be fed the node data. That was outside this brief.
* **The upper bound of c_n** is the crude 37811ⁿ, i.e. rate 10.540357 instead of r = 10.5403551. This costs about
  4·10⁻⁶ in κ (∂κ/∂σ⁺ ≈ 2.14), and lane F's upper half of THEOREM C is not summed in Lean.

---

# 11. Continuation (two orchestrator requests): closed form with κ₀ < 6.0446, sharpened Lemma E, chain of exponents

**Status: closed form PROVED with κ₀ = 6.04459707 < 6.0446. Sharpened Lemma E PROVED. Chain: 6 instances PROVED.**
There is no `sorry` and no new axiom. All 38 printed theorems depend on `[propext, Classical.choice, Quot.sound]` only
(the full list is in `checks/axioms_closed.txt`). Every statement assumes lane G's `HypB1`, `HypB2` (integer form),
`HypB4`, `HypB5`, exactly as in §3.

## 11.1 Files, builds

* **`formal/RecMath/RecMath/PiMeasure/Effective/HataEffectiveSharp.lean`** (new)
  - 192 lines, sha256 `616e1a7d1d3399fb1934385e31b669dfd774cee8fe0761eb461cae744c5a4461`. Imports `Effective.HataEffective`.
  - It contains lane D's proof of `measure_of_exp_bounds`, copied verbatim with two changes:
    - N₁ := ⌈(c_E + log 2b)/τ⌉₊, under the new hypothesis log(2b) ≥ τn₁ − c_E;
    - n̂ ≤ log(2b)/t + 2 + C₀/t, with no n₁ term.
  - Lane D's file is unchanged (sha256 `e25eb78b…d542`).
* **`formal/RecMath/RecMath/PiMeasure/Effective/MainClosed.lean`** (new)
  - 1192 lines, sha256 `aa7063642de801faf96c34a2e277ec26e81b9ea7ca53020a1771a97e312bfb50`. Imports `Effective.Main` and
    `Effective.HataEffectiveSharp`.
  - It is generated by `checks/gen_mainclosed.py` from three inputs: the hand-written parts
    `checks/gen_mainclosed_fixed.lean.txt` and `checks/gen_mainclosed_generic.lean.txt`, and per-instance numerals
    computed in exact `Fraction` arithmetic. Every numeral is re-checked by `norm_num` inside Lean.
  - The scripts that chose the numerals are `checks/closed_budget.py`, `closed_exact.py`, `chain_exact.py`,
    `chain_scan.py` and `tele_check.py` (a sympy check of the two telescoping identities).
* **Nothing else was edited.** `Effective/Main.lean` is unchanged (sha256 `56ec3c2c…f971a`), as are `RecMath.lean` and
  all lane files.
  - The two new modules are therefore NOT in the root import.
  - To add them, append `import RecMath.PiMeasure.Effective.HataEffectiveSharp` and
    `import RecMath.PiMeasure.Effective.MainClosed` to `RecMath.lean`.
* **Builds** (run from `formal/RecMath`):
  - `lake build RecMath.PiMeasure.Effective.HataEffectiveSharp` takes 11 s.
  - `lake build RecMath.PiMeasure.Effective.MainClosed` takes 14 s (18 s wall).
  - No other module was rebuilt and there are 0 warnings. The long-line linter is switched off in `MainClosed.lean`
    because of the generated numerals. No process is left running.

## 11.2 Sharper ingredients (all proved in `MainClosed.lean`)

| lemma | statement | what it replaces |
|---|---|---|
| `cPS_le_LamHi_pow`, `cPS_upper` | c_n ≤ Λ_hiⁿ = exp(log Λ_hi·n + 0) for n ≥ 3 | `Growth.cPS_le` (37811ⁿ) |
| `rho_le_sharp` | ρ ≤ e^(−6.5301349); exp 6.5301349 ≤ e⁶·T₁₄(0.5301349) ≤ 10⁹/1458809 | `rho_le` (6.530134; true −log ρ = 6.5301349296) |
| `log_LamLo_ge7` | log Λ_lo ≥ 10.5403551 | |
| `log_LamHi_le` | log Λ_hi ≤ 10.54035512 | |
| `log_three_halves_le'`, `log_five_le'`, `log_four_thirds_le'`, `log_four_le`, `log_ten_le` | log(3/2) ≤ 0.4054652, log 5 ≤ 1.609438, log(4/3) ≤ 0.2876821, log 4 ≤ 1.3862943616, log 10 ≤ 2.302586 | crude bounds |
| `varpiK_ge_sharp` | 0.29395989801 − T_a(K) − T_b(K) ≤ ϖ_K for K ≥ 20 | lane G's `varpiK_ge` |

Notes:
* **`cPS_le_LamHi_pow`.** Lane F's `band` gives c_{k+1} ≤ U_k·c_k ≤ Λ_hi·c_k, since 1/k² ≤ 1/(2k). Also
  c₃ = 6099036995857 ≤ Λ_hi³. This is the upper half the orchestrator asked for, with C = 0.
* **`varpiK_ge_sharp`** uses T_a(x) = (1/12)/(x+5/24) − (143/20736)/(x+5/24)³ and
  T_b(x) = (1/20)/(x−11/40) − (133/32000)/(x−11/40)³. Its proof:
  - **Exact telescoping identities.** For a_x = 3/(3x+2) − 4/(4x+3) and b_x = 5/(5x+1) − 4/(4x+1):

    a_x − (T_a(x) − T_a(x+1)) = (h/36)·((3h+1)u + h)/(u³(u+h)) ≥ 0, with u = (x+5/24)(x+29/24) and h = 143/576;

    b_x − (T_b(x) − T_b(x+1)) is of the same form, with h′ = 399/1600 and the shift −11/40.
  - **In Lean.** The identities are `tele_a` and `tele_b`, each proved by `field_simp; ring` followed by `positivity`.
    The tails are then summed, and the head of 20 terms is evaluated exactly by `norm_num`.
  - **Loss** at K = 2¹⁹: 1.2·10⁻⁹, against 8.9·10⁻⁷ for `varpiK_ge`.

New constants:
* `tauC K n₁ := 6.5301349 − sPlus K n₁`;
* `sigPC K n₁ := sPlus K n₁ + log Λ_hi`;
* `sigM` as before.

`exists_forms_closed` is `exists_forms` with these constants.

## 11.3 Request 1: the closed form (K = 2¹⁹ = 524288, n₁ = 10³⁰)

```lean
theorem pi_effective_closed (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (μ : ℝ) (hμ : 6.04459707 < μ) :
    ∀ b : ℕ, ⌈Real.exp (14246398000000000000000000000000 / (μ - 6.04459707))⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-μ) < |Real.pi - a / b|
theorem pi_effective_6_0446 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, ⌈Real.exp (14246398000000000000000000000000 / (6.0446 - 6.04459707))⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.0446 : ℝ)) < |Real.pi - a / b|
lemma kappa_r30 : kappaE (tauC 524288 (10^30)) (sigPC 524288 (10^30)) (sigM 524288 (10^30)) ≤ 6.04459707
lemma logCE_r30 : logCE (tauC 524288 (10^30)) … (Real.log 4) 0 0 (10^30) ≤ 14246398000000000000000000000000
```

`10^30` is shorthand here; the Lean source writes the literal `1000000000000000000000000000000`.

* **κ₀ = 6.04459707** (the exact certified bound is 6.0445970622).
* **Λ₀ = 1.4246398·10³¹** (the exact bound is 1.42463970311·10³¹).
* In words: |π − a/b| > b^(−μ) for every μ > 6.04459707 and every b ≥ ⌈exp(1.4246398·10³¹/(μ − 6.04459707))⌉₊ + 1.
* For μ = 6.0446 the threshold is exp(4.862·10³⁶). The sharpened form in §11.4 does far better at this μ.

**What the remaining κ₀ − floor = 8.9·10⁻⁶ consists of.** The floor is 1 + (r + C∞)/(−log ρ − C∞) = 6.0445881 with
the true ρ. The excess comes from:
* the lane-G constants entering s₊ = (4 − ϖ) + δ₊ with δ₊ = 1.555·10⁻⁶ (weight ≈ 3.9), split into:
  - c_ψ·4 = 4·10⁻⁷, from `psi_le_up`;
  - the Broadbent terms 1.9667·10⁻⁸·B + 1.93378·10⁻⁸·A with B, A ≤ 29.9 and 29.4;
* s₋ = (4 − ϖ) − δ₋ with δ₋ = 1.233·10⁻⁶ (weight ≈ 1.8);
* ϖ_∞ − ϖ_{2¹⁹} = 2.5·10⁻⁷ (weight 2.14);
* rounding, below 10⁻⁷.

So the floor can only be approached further with sharper published constants than lane G's B4/B5 and c_ψ. For example,
Broadbent et al.'s row log X = 50, valid for x > e⁵⁰ (m₀ = 1.13·10⁻⁹, as in EFFECTIVE.md §3.4), would need new
hypothesis versions and a re-proof of lane G's U and V bounds; that was not done. A sharper upper bound for B(K) and
A(K) than `Bsum_le`/`Asum_le` (which overestimate by about 1.8 each) would gain about 4·10⁻⁷.

## 11.4 Request 2: the sharpened Lemma E (`HataEffectiveSharp.lean`)

```lean
noncomputable def logCESharp (τ σp σm cE cp cm : ℝ) : ℝ :=
  kappaE τ σp σm * Real.log 2 + σp * (2 + (cE + cp + cm + σp) / (τ - (σp - σm))) + cp
theorem measure_of_exp_bounds_sharp (θ : ℝ) (hθ : Irrational θ) (q p : ℕ → ℤ)
    (τ σp σm cE cp cm : ℝ) (n₁ : ℕ)
    (hσp : 0 ≤ σp) (hσ : σm ≤ σp) (hτ : σp - σm < τ)
    (hcE : 0 ≤ cE) (hcp : 0 ≤ cp) (hcm : 0 ≤ cm)
    (he : ∀ n : ℕ, n₁ ≤ n → |(q n : ℝ) * θ - p n| ≤ Real.exp (-τ * n + cE))
    (hqm : ∀ n : ℕ, n₁ ≤ n → Real.exp (σm * n - cm) ≤ |(q n : ℝ)|)
    (hqp : ∀ n : ℕ, n₁ ≤ n → |(q n : ℝ)| ≤ Real.exp (σp * n + cp))
    (b : ℕ) (hb : 1 ≤ b) (hbig : τ * n₁ - cE ≤ Real.log (2 * b)) (a : ℤ) :
    Real.exp (-logCESharp τ σp σm cE cp cm) * (b : ℝ) ^ (-kappaE τ σp σm) ≤ |θ - a / b|
theorem exponent_of_exp_bounds_sharp (θ : ℝ) (hθ : Irrational θ) (q p : ℕ → ℤ)
    (τ σp σm cE cp cm : ℝ) (n₁ : ℕ) (hσp …) (hσ …) (hτ …) (hcE …) (hcp …) (hcm …) (he …) (hqm …) (hqp …)
    (s : ℝ) (hs : 0 < s) :
    ∀ b : ℕ, ⌈Real.exp (τ * n₁ - cE) / 2⌉₊ + 1 ≤ b →
      ⌈Real.exp (logCESharp τ σp σm cE cp cm / s)⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(kappaE τ σp σm + s)) < |θ - a / b|
```

The hypotheses elided as `…` in `exponent_of_exp_bounds_sharp` are exactly those of `measure_of_exp_bounds_sharp`.

**Instantiation for the K2H forms (`MainClosed.lean`).**

```lean
theorem pi_effective_range (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (K n₁ : ℕ) (hK : 1 ≤ K) (h1 : 4 * K ^ 2 ≤ n₁) (h2 : 1423 * K ≤ n₁) (κ₀ Λ T μ : ℝ)
    (hgap : sigPC K n₁ - sigM K n₁ < tauC K n₁)
    (hκ : kappaE (tauC K n₁) (sigPC K n₁) (sigM K n₁) ≤ κ₀)
    (hΛ : logCESharp (tauC K n₁) (sigPC K n₁) (sigM K n₁) (Real.log 4) 0 0 ≤ Λ)
    (hT : tauC K n₁ * n₁ ≤ T) (hT0 : 0 ≤ T) (hμ : Λ ≤ (μ - κ₀) * T) (hμκ : κ₀ < μ) :
    ∀ b : ℕ, ⌈Real.exp T⌉₊ + 1 ≤ b → ∀ a : ℤ, (b : ℝ) ^ (-μ) < |Real.pi - a / b|
```

* **Why the threshold suffices.** Any b ≥ ⌈e^T⌉₊ + 1 satisfies log b > T ≥ τn₁, so log(2b) ≥ τn₁ − log 4.
* **The instances.** Each has the form below (the r11 instance is shown); the others differ only in the numerals of the
  table. Each also has a `_pow10` twin with the threshold b ≥ 10^m:
  ```lean
  theorem pi_effective_range_r11 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
      ∀ b : ℕ, ⌈Real.exp 282409618000⌉₊ + 1 ≤ b → ∀ a : ℤ,
        (b : ℝ) ^ (-(6.0480524 : ℝ)) < |Real.pi - a / b|
  theorem pi_effective_range_r11_pow10 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
      ∀ b : ℕ, 10 ^ 122680112078 ≤ b → ∀ a : ℤ, (b : ℝ) ^ (-(6.0480524 : ℝ)) < |Real.pi - a / b|
  ```
* **The per-instance proof.** It needs only:
  - atomic numerics, each checked by `norm_num`: ϖ_K (by `varpiK_ge_sharp`), √K, √n₁, √(4n₁), log K ≤ m log 2,
    log n₁ ≤ j·2.302586;
  - the generic assembly lemmas `sPlus_le_of`, `sMinus_ge_of`, `inst_bounds`, `kappa_le_of`, `logCESharp_le_of` and
    `tauC_le` (τ ≤ 2.82409618).

**Certified chain.** All six are proved. The theorem names are `pi_effective_range_rX` and `pi_effective_range_rX_pow10`.

| tag | n₁ | K | κ_i ≤ | Λ′_i ≤ | threshold: b ≥ ⌈e^(T_i)⌉₊ + 1, T_i = | or b ≥ 10^(m_i), m_i = | μ_i (exponent from there on) |
|---|---|---|---|---|---|---|---|
| r7 | 10⁷ | 20 | 6.1320347 | 113.11 | 28240962 | 12268013 | **6.1320388** |
| r8 | 10⁸ | 25 | 6.0812933 | 112.22 | 282409618 | 122680113 | **6.0812937** |
| r9 | 10⁹ | 55 | 6.0611564 | 111.85 | 2824096180 | 1226801122 | **6.0611565** |
| r10 | 10¹⁰ | 118 | 6.0521392 | 111.69 | 28240961800 | 12268011209 | **6.0521393** |
| r11 | 10¹¹ | 253 | 6.0480523 | 111.61 | 282409618000 | 122680112078 | **6.0480524** |
| r30 | 10³⁰ | 2¹⁹ | 6.04459707 | 111.55 | 2824096180000000000000000000000 | 1226801120764552562988705473503 | **6.04459708** |

Notes on the table:
* μ_i := κ_i + Λ′_i/T_i, rounded up. The thresholds use τ ≤ 2.82409618, so T_i = 2.82409618·n₁ (rounded up) ≥ τn₁.
* The K per n₁ minimises the certified κ (fine scan over K in `checks/chain_scan.py`). The orchestrator's K values give
  slightly worse κ; for example (464, 10¹¹) gives 6.04833 with the same constants.
* The 10¹¹ instance already certifies an exponent below 6.0482, so no 2·10¹¹ or K = 600 instance was needed.

**Corollaries:**

```lean
theorem pi_effective_6_0482_from (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ 122680112078 ≤ b → ∀ a : ℤ, (b : ℝ) ^ (-(6.0482 : ℝ)) < |Real.pi - a / b|
theorem pi_effective_6_0446_from (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ 1226801120764552562988705473503 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.0446 : ℝ)) < |Real.pi - a / b|
```

Under the four published estimates, these give:
* the paper's uniform exponent 6.0482 for every b ≥ 10^(1.2268·10¹¹);
* the paper's exponent 6.0446 for every b ≥ 10^(1.2268·10³⁰).

**Coverage.** The machine-checked bounds start at b ≈ 10^(1.2268·10⁷), the r7 threshold. That is below
10^(13 245 318), the top of lane C's continued-fraction range (EFFECTIVE.md §3.3), but the continued fraction itself is
not formalised. Between consecutive thresholds the larger exponent of the lower instance applies.

## 11.5 What blocks smaller numbers (not done)

* **κ₀ at 10³⁰** is limited by lane G's hypothesis constants (c_ψ = 10⁻⁷ and Broadbent's row 19 log 10); see §11.3.
* **The small-n₁ instances (10⁷, 10⁸)** sit at K = 20, the smallest K that `varpiK_ge_sharp` allows; the optimum lies
  below 20. They also use lane G's closed form Sβ(K) ≤ √(3/2) + 4√K, which overestimates Sβ and dominates the
  sublinear term at small n₁. Hence 6.132 and 6.081, against the orchestrator's estimates of 6.12 and 6.08. A
  formalised exact Sβ(K), Sα(K) and ϖ_K for K < 20 would be needed for those.
* **`RecMath.lean`** does not import the two new modules, because nothing else may be edited (§11.1).
