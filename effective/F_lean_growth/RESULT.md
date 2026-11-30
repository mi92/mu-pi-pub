# RESULT — A-R680 lane F: the recurrence of c_n and an explicit lower bound for every n, in Lean 4 / Mathlib

**Status: Task 1 PROVED, Task 2 PROVED.** There is no `sorry` and no `native_decide`, and no new axioms. Every delivered
theorem depends only on `propext`, `Classical.choice` and `Quot.sound`, or on a subset of them. Lean v4.30.0 and
Mathlib v4.30.0 are the `RecMath` pins.

## Files

Two new files were added. No existing file was touched: `HataEffective.lean` is unchanged (sha256 `e25eb78b…d542`), as
is `RecMath.lean`, so the new modules are not imported there. Both files are in namespace `PiMeasure.Effective`.

| file | lines | sha256 | imports |
|---|---|---|---|
| `formal/RecMath/RecMath/PiMeasure/Effective/Recurrence.lean` | 867 | `3cee56ab…a6562` | `RecMath.PiMeasure.K2H.Growth` |
| `formal/RecMath/RecMath/PiMeasure/Effective/GrowthLower.lean` | 516 | `2aceaa8e…a3bc` | `…Effective.Recurrence` |

Build commands, run from `formal/RecMath`. The last runs were clean, with no warnings:
* `lake build RecMath.PiMeasure.Effective.Recurrence` builds the module in 19 s (24 s wall clock).
* `lake build RecMath.PiMeasure.Effective.GrowthLower` builds the module in 17–18 s (23 s wall clock).

Nothing else was rebuilt: Mathlib and K2H were cached. No process is left running.

The Python generators and checks are in `gen/`. They only produce Lean source text and run sanity checks; Lean proves
every claim.
* `check_identity.py` checks the identity (**) with flint.
* `gen_rec_data.py` writes the `P_i` and `T` lists.
* `gen_init.py` writes the truncation certificates for c₁ and c₂.
* `check_band.py` checks the band positivity and its width.
* `check_lower.py` uses sympy to check the cleared forms Φ_I and Φ_II and the summation step.
* `check_faithful.py` re-parses the Lean file. It confirms that `P0l…P3l` equal `tools/recurrence_c_n.txt` and
  that `T2` equals `B_recurrence/certificate.txt` (transposed). Result: `ALL OK`.

## Task 1 — `Effective/Recurrence.lean`

```lean
def P0 (n : ℕ) : ℚ := ev P0l (n : ℚ)   -- likewise P1, P2, P3. ev = Horner evaluation;
                                       -- P0l … P3l = the 16 integer coefficients, lowest degree first
theorem cPS_rec (n : ℕ) :
    P0 n * cPS n + P1 n * cPS (n + 1) + P2 n * cPS (n + 2) + P3 n * cPS (n + 3) = 0
theorem cPS_zero : cPS 0 = 1
theorem cPS_one : cPS 1 = 7345
theorem cPS_two : cPS 2 = 197269821
theorem cPS_three : cPS 3 = 6099036995857
theorem cPS_four : cPS 4 = 199857486158198941
theorem cPS_five : cPS 5 = 6761900847144208490970
```

`cPS` here is the `PiMeasure.cPS` of `K2H/Defs.lean`, unchanged.

### Proof

**(a) A reduced polynomial identity.** Write D = z²−2, radN = (z−1)(z−2)(z²−2z+2), M = N′·radN/N = 16z³−59z²+80z−42,
and g = radN·T, where T is lane B's certificate. The proof uses

  (**) Σ_{i≤3} P_i(n) z^{12−4i} N^i D^{12−4i} = D·(−(4n+12) g + z g′ + n z M T) − 2(4n+11) z² g.

This is the brief's cleared identity divided by N, using N′·radN = N·M. It has degree 48 in z and 15 in n. The brief
allowed the form to be fixed; the reduced form avoids N^{n−1}, so the case n = 0 needs no separate treatment.

Lean checks (**) as an identity of computable integer coefficient lists, by kernel evaluation
(`key_list`, `decide +kernel`; it depends on **no axioms**). `N′·radN = N·M` is checked the same way (`NM_list`).
Homomorphism lemmas for `ev`/`ev2` (sum, product, power, derivative, Taylor shift, ring maps) carry these list
identities into any commutative ring.

**(b) The power-series step.** Let G m = N^m D^{−4m} in ℚ⟦X⟧, so that `cPS m = coeff (4m) (G m)`
(`cPS_eq_coeff_G`). Let W_n = g N^n D^{−4n−11}. Then `ps_identity` states

  Σ_i C(P_i n) X^{12−4i} G(n+i) = X·W_n′ − (4n+12)·W_n,

using Mathlib's `PowerSeries.derivative`, `derivative_pow` and `derivative_inv'`, and one `linear_combination`. The
coefficient of X^{4n+12} on the right is (4n+12)w − (4n+12)w = 0. On the left it is Σ P_i(n) c_{n+i}.

**(c) Initial values.** c₁ and c₂ come from truncated-division certificates 2^e N^m = S·D^{4m} + X^{4m+1}Q, with
e = 5 and 12 (kernel checks, `coeff_of_trunc`). c₃, c₄ and c₅ then follow from `cPS_rec 0, 1, 2`.

## Task 2 — `Effective/GrowthLower.lean` (THEOREM C, lower half)

```lean
def LamLo : ℚ := 41573624476644955 / 2 ^ 40     -- = ⌊λ₃·2^40⌋/2^40 = 37810.991195005913141…
def LamHi : ℚ := 41573624476644956 / 2 ^ 40     -- = LamLo + 2^-40
def cub (x : ℚ) : ℚ := 2 ^ 20 * x ^ 3 - 39647694848 * x ^ 2 - 115523712 * x - 84375
theorem cPS_lower (n : ℕ) (hn : 3 ≤ n) :
    Real.exp (Real.log (LamLo : ℝ) * n - Real.log n / 2 - 3) ≤ (cPS n : ℝ)
theorem cPS_lower_all (n : ℕ) :                 -- same bound, every n (n = 0, 1, 2 by numerics)
    Real.exp (Real.log (LamLo : ℝ) * n - Real.log n / 2 - 3) ≤ (cPS n : ℝ)
-- the band (both halves), every k ≥ 3:
def Lb (k : ℕ) : ℚ := LamLo * (1 - 1 / (2 * (k : ℚ)) - 1 / (k : ℚ) ^ 2)
def Ub (k : ℕ) : ℚ := LamHi * (1 - 1 / (2 * (k : ℚ)) + 1 / (k : ℚ) ^ 2)
theorem band (k : ℕ) (hk : 3 ≤ k) :
    (Lb k * cPS k ≤ cPS (k + 1) ∧ cPS (k + 1) ≤ Ub k * cPS k) ∧
      (Lb (k + 1) * cPS (k + 1) ≤ cPS (k + 2) ∧ cPS (k + 2) ≤ Ub (k + 1) * cPS (k + 1))
-- the bracket:
theorem lead_coeffs : P0l.length = 16 ∧ … ∧ P0l.getLast? = some (-9856486767 * 84375) ∧
    P1l.getLast? = some (-9856486767 * 115523712) ∧ P2l.getLast? = some (-9856486767 * 39647694848) ∧
    P3l.getLast? = some (9856486767 * 2 ^ 20)      -- so cub is the characteristic polynomial
theorem cub_LamLo : cub LamLo < 0
theorem cub_LamHi : 0 < cub LamHi
theorem LamHi_sub_LamLo : LamHi - LamLo = 1 / 2 ^ 40
theorem exists_root : ∃ lam : ℝ, (LamLo : ℝ) < lam ∧ lam < LamHi ∧
    2 ^ 20 * lam ^ 3 - 39647694848 * lam ^ 2 - 115523712 * lam - 84375 = 0
theorem log_LamHi_sub_log_LamLo : Real.log (LamHi : ℝ) - Real.log (LamLo : ℝ) < 1 / 10 ^ 16
```

The slope is r_lo = log Λ_lo = 10.540355111696244736…. The true rate is r = log λ₃ = 10.540355111696244751…, so
r − r_lo = 1.56·10⁻¹⁷. In Lean this gap is bounded by `log Λ_hi − log Λ_lo < 10⁻¹⁶`, and the root lies in the
bracket. The constant is **C₀ = 3**. The true value at n = 3 is F(3) − 1 = −2.63; lane B's constant 1.6386 was not
attempted.

### Proof

The route is lane B's Part C with a dyadic bracket.

**Signs.** All coefficients of P₀, P₁ and P₂ are ≤ 0, and all coefficients of P₃ are ≥ 0 with constant term ≥ 1, checked by the kernel. Hence on
[0, ∞) we have Q_i = −P_i ≥ 0 and P₃ > 0.

**Band.** The proof is a two-step induction (`band_step`) from the exact c₃, c₄ and c₅. Each step uses the recurrence
and the two inequalities (I) and (II) (`ineqI`, `ineqII`). Multiplied by 2^{123}k²(k+1)²(k+2)², they become
Φ_I(k) ≥ 0 and Φ_II(k) ≥ 0, with Φ ∈ ℤ[k] of degree 21. Every coefficient of Φ(3+t) is ≥ 0, checked by the kernel
(`PhiI_shift`, `PhiII_shift`). The identity "Φ = S·(cleared inequality)" is proved by `field_simp; ring`.

**Width of the bracket.** Python shows that the Descartes certificate at k₀ = 3 holds for brackets of width 2^-20
through 2^-48. The width 2^-40 was chosen because it puts r_lo within 10⁻¹⁶ of r.

**Summation.** Let F n = log c_n − n log Λ_lo + ½ log n. Then F(n+1) − F(n) ≥ 2/n − 2/(n−1); the proof uses
log x ≥ 1 − 1/x twice, and the remainder is (n³+5n²−6n−8)/(2n(n−1)(n+1)(2n²−n−2)) ≥ 0. Hence
F n ≥ F 3 − 1 + 2/(n−1). Finally F 3 ≥ −2 follows from:
* log c₃ ≥ 29 + 1/3, using (3/2)·2.7182818286^29 ≤ c₃;
* log Λ_lo ≤ 10.540357, using Λ_lo ≤ 37811 and `Growth.exp_bound`;
* log 3 ≥ 1.

## `#print axioms` (output of the last builds)

```
'PiMeasure.Effective.key_list' does not depend on any axioms
'PiMeasure.Effective.cPS_rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.cPS_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.cPS_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.lead_coeffs' depends on axioms: [propext]
'PiMeasure.Effective.ineqI' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.ineqII' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.band' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.exists_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.log_LamHi_sub_log_LamLo' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.cPS_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'PiMeasure.Effective.cPS_lower_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The kernel checks use `decide +kernel`, which is kernel reduction and adds no axiom. Unlike `native_decide`, it does
not use `Lean.ofReduceBool`.

## What is NOT proved in Lean

* **The upper half of THEOREM C is not summed.** The upper inequality log c_n ≤ r n − ½ log n − K_hi was not
  formalised. The ratio bound it would sum is proved: `band` gives c_{k+1} ≤ U_k c_k for every k ≥ 3. The existing
  upper bound is `Growth.cPS_le`, c_n ≤ 37811ⁿ.
* **The root in the bracket is not shown to be the dominant root λ₃ inside Lean.** Lean proves that a real root of
  `cub` lies in (Λ_lo, Λ_hi) (`exists_root`) and that `cub` is the characteristic polynomial (`lead_coeffs`). It does
  not prove that this root is `cub`'s only real root, which is what makes it λ₃. Numerically (mpmath) the other two
  roots are complex (−0.00146 ± 0.000075i).
* **Lane B's sharp constant 1.6385800231 is not reproduced.** Lean proves C₀ = 3.
* **The modules are not wired into `RecMath.lean`.** Doing so would mean editing an existing file.
