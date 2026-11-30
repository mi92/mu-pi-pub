# LOG — A-R680 lane D (Lean 4 formalisation of Lemma E, effective Hata lemma)

Start: 2026-10-21 12:36 CEST. Time cap 2.5 h (hard stop ~15:06).
Write scope: `formal/RecMath/RecMath/PiMeasure/Effective/` (Lean) and this directory (LOG.md, RESULT.md).
Build policy: `cd formal/RecMath && lake build RecMath.PiMeasure.Effective.<File>` only; no cache get, no full rebuild;
stop if a single module build exceeds 10 min. Nothing left running.

## Timeline

- 12:36 LOG.md created (write-first). Next: read `PiMeasure/HataLemma.lean` for conventions.
- 12:40 Read `HataLemma.lean` (conventions: `ExponentLE`, `irrational_sub_ne_zero`, `|θ - a / b|` with `a : ℤ`,
  `b : ℕ`) and round `EFFECTIVE.md` §2. `lake build --no-build RecMath.PiMeasure.HataLemma` → "All targets up-to-date
  (8475 jobs)", 6.9 s: importing HataLemma is free, only the new module will be compiled.
- 12:45 Plan (file `Effective/HataEffective.lean`, namespace `PiMeasure.Effective`):
  1. `dichotomy` — one index, pure algebra, no irrationality: `1/(2bQp) ≤ Δ ∨ Δ ≤ E/Qm`.
  2. `lemmaE_core` — all hypotheses only for n ≥ N₁ (pointwise `2bE n ≤ 1`, Qp monotone from N₁, decay in the
     weakest form `∃ n ≥ N₁, E n/Qm n < Δ`); proof by contradiction + `Nat.le_induction` (if Δ < 1/(2bQp n̂) then
     Δ ≤ E n/Qm n for every n ≥ N₁: for n ≤ n̂ by monotonicity of Qp, for n > n̂ because n ∉ S), contradicting decay.
     No least-element argument, no "max S".
  3. `lemmaE` — the brief's formulation (hypotheses for n ≥ 1, E antitone, Qp monotone, decay
     `∀ ε > 0, ∃ n ≥ 1, E n/Qm n < ε`, N₁ ≥ 1, 2bE N₁ ≤ 1, any upper bound n̂ of S ∪ {N₁}); `q n ≠ 0` and `E n > 0` are
     dropped as hypotheses (implied: 0 < Qm n ≤ |q n|, and irrationality). Decay is upgraded to n ≥ N₁ by induction.
  4. Helper `decay_of_le_exp` (E n/Qm n ≤ C e^{-cn} ⇒ decay hypothesis).
  5. Corollary (explicit constant and explicit b₀) if time permits.
- 12:43 Wrote `formal/RecMath/RecMath/PiMeasure/Effective/HataEffective.lean` (items 1–4).
  Build 1: `cd formal/RecMath && lake build RecMath.PiMeasure.Effective.HataEffective` → exit 0, module 31 s
  (wall 35 s); only warnings: `push_neg` deprecated (2×). Replaced by `not_le.mp`.
- 12:49 Added the corollary (`kappaE`, `logCE`, `measure_of_exp_bounds`, `exponent_of_exp_bounds`,
  `exponentLE_of_exp_bounds`). Build 2 → exit 1: one error, in `exponentLE_of_exp_bounds` (`refine ⟨_, …⟩`, the
  witness b₀ could not be inferred); `measure_of_exp_bounds` and `exponent_of_exp_bounds` compiled first time.
  Fix: give b₀ = ⌈exp (logCE/(μ - κ))⌉₊ + 1 explicitly. Build 3 → exit 0, module 12 s.
- 12:51 Added `decay_of_ratio` (the brief's "E(n+1)/Qm(n+1) ≤ ½ E n/Qm n" form, any ratio r ∈ [0,1)) and the module
  docstring. Build 4 → exit 0, module 13 s (wall 17 s), "Build completed successfully (8476 jobs)"; no warning from
  the new file (the only warnings are the replayed ones of the existing `HataLemma.lean`). `grep sorry` → 0.
  `#print axioms` (all 8 declarations): `[propext, Classical.choice, Quot.sound]`.
- 12:52 `ps`: no lean/lake process left running. RESULT.md written (exact statements, axioms, what is not done).
  Total time ≈ 20 min of the 2.5 h cap; 4 single-module builds, no cache download, no full rebuild.

## Build commands (all from `formal/RecMath`)

| # | command | outcome |
|---|---|---|
| 0 | `lake build --no-build RecMath.PiMeasure.HataLemma` | All targets up-to-date (8475 jobs), 6.9 s |
| 1 | `lake build RecMath.PiMeasure.Effective.HataEffective` | success, 31 s, 2 deprecation warnings (fixed) |
| 2 | same | failure: 1 error (`exponentLE_of_exp_bounds`, uninferable witness) |
| 3 | same | success, 12 s |
| 4 | same | success, 13 s, no warnings from the new file, axioms standard |

DONE lemmaE=proved corollary=proved
