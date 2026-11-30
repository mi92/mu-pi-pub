# LOG — lane F (A-R680): Lean recurrence of c_n and explicit lower bound

Start: 2026-10-21 14:16 CEST. Time cap 3 h (until ~17:16).

## Plan
1. Effective/Recurrence.lean : cPS_rec (P-recurrence) via polynomial identity + power-series coefficient extraction.
2. Effective/GrowthLower.lean : THEOREM C (band induction + summation).
3. RESULT.md.

## Entries
- 14:16 brief read; LOG created.
- 14:25 derived the reduced identity (**) = brief's identity divided by N (using N'·radN = N·M, M = 16z³−59z²+80z−42):
  Σ_i P_i(n) z^{12−4i} N^i D^{12−4i} = D(−(4n+12)g + z g' + n z M T) − 2(4n+11) z² g, g = radN·T; deg_z 48, deg_n 15.
  Checked with flint (gen/check_identity.py: True). Avoids N^{n−1} (n = 0 case) entirely.
- 14:28 band positivity at k0 = 3 holds for dyadic brackets of width 2^-20 … 2^-48 (gen/check_band.py); choose e = 40.
- 14:31 Recurrence.lean draft: integer list-polynomial library (ev, padd, pmul, pderiv, bivariate ev2 …) + kernel check
  `key_list` of (**) by `decide +kernel`: whole file compiles in 20 s (lake env lean). Next: power-series step.
- 14:37 **Task 1 DONE.** `Effective/Recurrence.lean` (853 lines): `cPS_rec` proved; `cPS_zero..cPS_five` exact
  (c_1, c_2 by truncated division certificates S·D^{4m} + X^{4m+1}Q = 2^e N^m, kernel-checked; c_3..c_5 from cPS_rec).
  `#print axioms cPS_rec`: [propext, Classical.choice, Quot.sound]; `key_list`: no axioms.
  `lake build RecMath.PiMeasure.Effective.Recurrence`: 24 s (only long-line style warnings in data lists; to clean).
- 14:45 **Task 2 DONE.** `Effective/GrowthLower.lean`: `cPS_lower (n) (hn : 3 ≤ n) :
  exp (log Λ_lo · n − log n / 2 − 3) ≤ c_n`, Λ_lo = 41573624476644955/2^40; band induction `band` (k ≥ 3) from
  exact c_3..c_5 with kernel-checked Φ_I(3+t), Φ_II(3+t) coefficient positivity; summation via log x ≥ 1 − 1/x.
  Also `cub_LamLo`, `cub_LamHi`, `exists_root` (IVT), `log_LamHi_sub_log_LamLo < 1e-16`. All axioms standard.
  Compile 22 s. Next: corollary for all n ≥ 0, style cleanup, lake build both, RESULT.md.
- 14:47 added `cPS_lower_all` (every n ≥ 0; n = 0, 1, 2 by numerics), `lead_coeffs` (cub = characteristic polynomial,
  kernel check), refactored numerics; wrapped long lines. gen/check_faithful.py: P0l..P3l == tools/recurrence_c_n.txt,
  T2 == certificate.txt (ALL OK).
- 14:50 final builds, no warnings: `lake build RecMath.PiMeasure.Effective.Recurrence` (19 s),
  `lake build RecMath.PiMeasure.Effective.GrowthLower` (17–18 s). `#print axioms`: all ⊆ [propext, Classical.choice,
  Quot.sound]; no sorry, no native_decide. HataEffective.lean untouched (sha256 e25eb78b…d542). No process left running.
- 14:52 RESULT.md written (statements, axioms, build times, NOT proved: upper half of THEOREM C not summed; root-in-
  bracket = λ₃ uniqueness not formalised; C₀ = 3 not lane B's 1.6386; modules not wired into RecMath.lean).
  Removed stale intermediate assembly pieces gen/*.lean.txt (kept generators, checks, rec_data/init_data outputs).

DONE rec=proved lower=proved
