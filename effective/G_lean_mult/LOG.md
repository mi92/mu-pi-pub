# LOG — lane G (A-R680): explicit bounds for log D_n^{(K)} in Lean 4 / Mathlib

Started 2026-10-21 14:16 CEST. Time cap 3 h (until ~17:15). Brief: `BRIEF.md` (this directory).

## Plan
1. Read `formal/RecMath/RecMath/PiMeasure/K2H/MultRate.lean` (DmultK, PhiK, WindowPrime, log_PhiK_eq, log_DmultK_eq, varpiK).
2. De-privatise `log_PhiK_eq`, `log_DmultK_eq` (+ needed helpers) in MultRate.lean — record exact diff here; rebuild that module.
3. Write `formal/RecMath/RecMath/PiMeasure/Effective/MultBounds.lean`: hypotheses B1–B5 as named Props, packaged lemmas
   E-up / E-dn / Ψ-up / Ψ-dn, per-window bounds, `log_DmultK_le`, `log_DmultK_ge`, bounds on Sβ, Sα.
4. Build only own modules; `#print axioms`; write RESULT.md.

## Log
- 14:16 LOG.md created (write-first).
- 14:20 Read `K2H/MultRate.lean` (512 lines). `log_DmultK_eq` (l. 317) and `log_PhiK_eq` (l. 277) are `private`; their proofs use
  private helpers (`PhiK_pos_aux`, `window_indicator`, `theta_sub_theta`, ...), but private lemmas used only inside proofs need
  no change, so ONLY the two statements are de-privatised. Name-clash check: `Main.lean` defines `PhiK_pos`, `DmultK_pos`
  (public) but not `log_PhiK_eq`/`log_DmultK_eq` -> no clash.
- 14:20 THE PERMITTED EDIT of `formal/RecMath/RecMath/PiMeasure/K2H/MultRate.lean` (exact diff; nothing else changed):
  sha256 before ee4378c8d0a26e5559aef3b48b0bfa9c2b56833111f6607d6c6c3d2a6733de31, after a571b2bd563a629d89836c9938949c4d1152523c5470586695da5dec4bab4e9d
```
@@ -274,7 +274,7 @@
   nlinarith [Nat.mul_le_mul_right n hk]
 
 /-- `log (PhiK K n)` as a combination of values of `θ` -/
-private theorem log_PhiK_eq (K n : ℕ) :
+theorem log_PhiK_eq (K n : ℕ) :
     Real.log (PhiK K n) =
       ∑ k ∈ Finset.range K, (Chebyshev.theta ((3 * n / (3 * k + 2) : ℕ) : ℝ) -
         Chebyshev.theta ((4 * n / (4 * k + 3) : ℕ) : ℝ)) +
@@ -314,7 +314,7 @@
 private theorem DmultK_pos_aux (K n : ℕ) : 0 < DmultK K n :=
   Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos _) (PhiK_dvd_lcmUpto K n)) (PhiK_pos_aux K n)
 
-private theorem log_DmultK_eq (K n : ℕ) :
+theorem log_DmultK_eq (K n : ℕ) :
     Real.log (DmultK K n) = Chebyshev.psi ((4 * n : ℕ) : ℝ) - Real.log (PhiK K n) := by
   have hΦ : (PhiK K n : ℝ) ≠ 0 := by exact_mod_cast (PhiK_pos_aux K n).ne'
   have hL : (Nat.lcmUpto (4 * n) : ℝ) ≠ 0 := by exact_mod_cast Nat.lcmUpto_ne_zero _
```
- 14:21 `lake build RecMath.PiMeasure.K2H.MultRate`: OK, 21 s (wall 26 s); axioms of DmultK_rate / varpiK_lower unchanged
  [propext, Classical.choice, Quot.sound]. (First attempt used `timeout`, absent on macOS -> exit 127, nothing ran.)
  Note: downstream `K2H/Main.lean` is not rebuilt by me (it will recompile on its next build; no name clash).
- 14:22 Literature check of B1-B5 against `lit/1511.02032.txt:75-81` (Büthe Thm 2, (1.5)-(1.7)) and
  `lit/broadbent2020.txt:199-207` (Cor. 2.1), `:1716-1725` (Table 14 row 19 log 10: M0 = 1.9338e-8, m0 = 1.9667e-8): as in the brief.
- 14:22 Scratch test (`lake env lean` on a scratchpad file, nothing written in the project): `linarith`/`nlinarith`/`ring`/`norm_num`
  handle scientific literals (`1.9667e-8 : ℝ`) -> statements use the literals of the brief verbatim.
- 14:26 `Effective/MultBounds.lean` v1 written: HypB1..HypB5 (named Props), E-up `theta_le_up`, E-dn `theta_ge_dn`,
  `log_le_sqrt_of_ge` (log x ≤ 4e-8 √x for x ≥ 10^19, via log y ≤ y − 1 at y = √x/10^8, log 10 < 4 log 2, log 2 < 0.6931471808),
  Ψ-up `psi_le_up` (c_ψ = 1e-7), Ψ-dn `psi_ge_dn`, per-window `window_lower`/`window_upper`, `endpoint_bounds`
  (⌊a n/(ak+c)⌋ ∈ (βn − 1, βn]), `sum_form_sub/add`, defs Bsum/Asum/SBeta/SAlpha/Ubound/Vbound, `varpiK_eq_Bsum_sub_Asum`,
  `log_DmultK_le`, `log_DmultK_ge`. `lake env lean` check: 0 errors, 0 warnings, 14 s; `#print axioms` of the six main
  statements: [propext, Classical.choice, Quot.sound]. Hypothesis 4K² ≤ n is NOT needed (dropped: the bound holds for every
  n ≥ 1423K; 4K² ≤ n is only for removability of the window primes, used elsewhere).
- 14:29 Added `SBeta_le : Sβ(K) ≤ √(3/2) + 4√K`, `SAlpha_le : Sα(K) ≤ √(4/3) + 4√K` (K ≥ 1; telescoping
  1/√x ≤ 2(√x − √(x−1)), x ≥ 1, after √(a/(ak+b)) = 1/√(k + b/a)), `Ubound'`/`Vbound'` (sums in closed form),
  `log_DmultK_le'`, `log_DmultK_ge'`. One fix (binder type ℕ in `Finset.sum_congr`). `lake build
  RecMath.PiMeasure.Effective.MultBounds`: OK, 13 s (wall 18 s). Elaborated statements checked with `#print` in a scratchpad
  file: `(2 * ↑K - 1)` is real subtraction; literals 19667e-12, 193378e-13 as intended.
- 14:32 Extra (brief: optional) — the brief assumes lane H evaluates A(K), B(K) by norm_num for concrete K; that is infeasible
  for K = 10^5 (Main.lean) or 10^7 (EFFECTIVE.md §3.4), so closed forms were added: `Bsum_le : B(K) ≤ 3/2 + 2 log K + log(3/2)
  + log 5`, `Asum_le : A(K) ≤ 4/3 + 2 log K + log(4/3) + log 4` (K ≥ 1; telescoping 1/x ≤ log x − log(x−1)); numerically the
  overshoot is ≈ 1.9 (B) and ≈ 1.7 (A) at K = 10^5, i.e. ≈ 7·10⁻⁸·n in U, V. Also `Bsum_nonneg`, `Asum_nonneg`. Check OK (15 s).
- 14:34 Extra: `Effective/VarpiBounds.lean` (new file, imports MultRate only): for every K ≥ 20,
  `varpiK_ge : 0.29395901 − (1/12)/(K + 43/200) − (1/20)/(K − 67/250) ≤ varpiK K`,
  `varpiK_le : varpiK K ≤ 0.29396128 − (1/12)/(K + 5/24) − (1/20)/(K − 11/40)`, `varpiK_le_const : varpiK K ≤ 0.29396128`
  (head of 20 terms by norm_num, tails telescoped; upper shifts 5/24, −11/40 checked symbolically: differences
  143/((3x+2)(4x+3)(24x+5)(24x+29)), 399/((4x+1)(5x+1)(40x−11)(40x+29)); constants checked in exact rationals: margins
  4.8e-9, 6.0e-9). `lake build RecMath.PiMeasure.Effective.VarpiBounds`: OK, 12 s; axioms standard.
- 14:36 !!! CONSISTENCY CHECK OF THE HYPOTHESES (`scratchpad/check_hyps.py`, `check_b2.py`, exact prime sieve to 10^7):
  B1 holds on (11, 10^7] for real x (sup (x−ψ)/√x = 0.8518, sup (ψ−x)/√x = 0.7102); B3 holds (max θ(p) − p < 0);
  BUT B2 AS PRINTED (and as in the brief) IS FALSE for real x: 1423 and 1427 are consecutive primes, θ(x) = θ(1423) =
  1352.8227495 on [1423, 1427), and x − θ(x) → 74.17725 > 1.95·√1427 = 73.66252 as x → 1427⁻; the bound fails for
  x ∈ (≈1426.47, 1427) (sup ratio 1.963626). A Lean hypothesis `∀ x : ℝ, 1423 ≤ x → …` would therefore be FALSE and make
  every theorem using it vacuous. Also the brief's packaged (E-dn) "∀ x ≥ 1423 real" is false (x = 1426.9: θ = 1352.82 <
  x − 1.95√x − 1.97e-8 x = 1353.24). True versions (direct computation to 10^7; Büthe's analytic proof covers x ≥ 10^7):
  integer form m − θ(m) ≤ 1.95√m for integers 1423 ≤ m (max ratio 1.937833 at m = 1426), and the real form for x ≥ 1427
  (sup ratio 1.937221 at x → 19373⁻). DECISION: HypB2 := integer form (θ is only ever evaluated at natural numbers in
  log_PhiK_eq and ψ(4n)), so U, V and the thresholds 1423·K ≤ n are unchanged; real-x E-dn/Ψ-dn get an extra −1.
- 14:39 MultBounds.lean v2: `HypB2` := integer form (docstring records the counterexample); `theta_ge_dn_nat`,
  `psi_ge_dn_nat` (integers, as used) + real forms `theta_ge_dn`, `psi_ge_dn` with an extra −1 (via ⌊x⌋); window lemmas
  now take (E-dn) at the endpoint as a hypothesis (no HypB2/HypB5 inside); `log_DmultK_ge` uses `psi_ge_dn_nat` at m = 4n.
  Statements of U, V, `log_DmultK_le`, `log_DmultK_ge` unchanged. Check OK (16 s).
- 14:40 Numerical consistency of the conclusion (`checks/check_UV.py`, exact sieve to 4·10^6): V(n,K) ≤ log D_n^{(K)} ≤ U(n,K)
  at 15 sample points (K = 1 … 700, n = 1423 … 10^6, incl. n = 1423K) — ALL OK (no sign of an inconsistent hypothesis).
- 14:40 Added `DmultK_le_exp : D ≤ exp U`, `exp_le_DmultK : exp V ≤ D` (exp form as in `DmultK_rate`).
- 14:41 Fixed two style-linter long lines; 14:43 generic helpers made `private` (23 lemmas) to avoid name clashes in the shared
  namespace `PiMeasure.Effective` (HataEffective, lane F's Recurrence.lean); duplicate-name scan of all four Effective files: none.
  `lake build RecMath.PiMeasure.Effective.MultBounds RecMath.PiMeasure.Effective.VarpiBounds`: OK, 0 warnings,
  MultBounds 14 s, VarpiBounds 13 s (wall 19.5 s). Public API re-checked from an importing scratchpad file (#check of 27
  statements + a K = 100000 usage example): OK.
- 14:43 Check scripts + outputs copied to `checks/` (check_b2.py/.out, check_hyps.py/.out, check_UV.py/.out).
- 14:44 Further check of the B2 misprint: for INTEGER arguments 1423 is exactly the threshold (integer failures below 1423:
  m = 1420, 1421, 1422 only; 1422 − θ(1422) = 76.44 > 1.95√1422 = 73.53) — consistent with Büthe's small-range
  computation having been done at integers, i.e. the integer form `HypB2` is exactly what he verified.
- 14:45 RESULT.md written (statements, hypotheses, packaged lemmas, build times, extras, what is not proved, the B2 alert).
  None of my processes left running (the `lake env lean …/Effective/GrowthLower.lean` process seen at 14:45 is lane F's;
  not touched); dense search engine never started.

## Summary
Proved (no sorry, standard axioms): `log_DmultK_le` (log D ≤ U), `log_DmultK_ge` (V ≤ log D) for K ≥ 1, n ≥ 1423K, with the
published estimates as named hypotheses (B2 in its TRUE integer form — the printed real form is false near 1427⁻);
`SBeta_le`, `SAlpha_le` (+ closed-form corollaries); extras `Bsum_le`, `Asum_le`, `varpiK_ge`, `varpiK_le`, exp forms.
Files: `formal/RecMath/RecMath/PiMeasure/Effective/MultBounds.lean`, `.../Effective/VarpiBounds.lean`; MultRate.lean: two
`private` removed. Total wall time ≈ 30 min (14:16–14:46).

DONE upper=proved lower=proved sums=proved
