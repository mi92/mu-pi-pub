# The irrationality exponent of π is at most 6.0446

This result was largely driven by AI agents under human supervision. It was first released (preprint and lean) on October 3, 2026. 
At that point the last peer-reviewed record of mu(pi) was 7.103.. from 2020, and the last preprinted record was 7.101.. from 2026.
If this result passes human expert review, it will represent a significant advance as the presented approach unlocks a ~800 larger bound reduction than the last preprint before achieved, and a larger absolute reduction than the joint bound reduction of 30+ years worth of prior research. 
(Note: On October 7, 2026, approximately 00:00 CEST, OpenAI released a preprint that claims mu(pi) = 2. All dates are using CEST.) 

This repository contains

* `K2H_paper_v5.pdf`: the paper, by Michael Moor and Bastian Rieck, with the full proof (version 5, the first arXiv version,
  [arXiv:2611.37544](https://arxiv.org/abs/2611.37544); changes since version 4 are listed [below](#changes-since-version-4)). Earlier versions remain available:
  [`K2H_paper_v4.pdf` at commit `f4097f4`](https://github.com/mi92/mu-pi-pub/blob/f4097f4/K2H_paper_v4.pdf) (6 October 2026) and
  [`K2H_paper_v3.pdf` at commit `a33b36a`](https://github.com/mi92/mu-pi-pub/blob/a33b36a/K2H_paper_v3.pdf) (3 October 2026, the
  first public version);
* `lean/`: a Lean 4 / Mathlib formalisation (Lake project `MuPi`, 28 files, 11,512 lines): the proof of the main theorem
  (20 files, 6,238 lines) and the effective version of Section 10 of the paper (`lean/MuPi/Effective/`, 8 files, 5,274 lines);
* `scripts/`, `verify_k2h.sh`, `requirements.txt`: the Python programs that recompute the numbers of Sections 1–9 and 12 and
  of Appendix A of the paper (exact rational arithmetic wherever possible), a one-command driver, and a recorded run
  `verify_k2h.log`; see `scripts/README.md`;
* `effective/`: the programs, recorded runs and write-ups of the effective version (Section 10 and Appendix B of the paper);
  see `effective/README.md`;
* `CHANGELOG.md`: the corrections made to `effective/` and `lean/` since their first version.

**Status.** The Lean proof of the main theorem is complete modulo the prime number theorem (a classical, proved result), which
enters as an explicit hypothesis. The effective version is machine-checked for large denominators under four published explicit
estimates for Chebyshev's functions, which enter as hypotheses; its finite computations are not in Lean
([below](#the-effective-version-leanmupieffective)). The paper has not yet been refereed.

## Main statement (`lean/MuPi/K2H/Main.lean`)

```lean
theorem PiMeasure.pi_irrationality_exponent
    (hPNT : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1)) :
    ∀ μ : ℝ, 6.0446 < μ → ExponentLE Real.pi μ
```

where `ExponentLE θ μ := ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ a : ℤ, (b : ℝ) ^ (-μ) < |θ - a / b|` (`lean/MuPi/HataLemma.lean`).

**The only hypothesis is the prime number theorem** in the form `θ(x) ~ x` (Mathlib's
`Chebyshev.theta`). The prime number theorem is not in Mathlib; it is a published, accepted result
(and formalised elsewhere, e.g. in the PrimeNumberTheoremAnd project). Everything else is proved here:
no `sorry`, no extra axioms (`#print axioms` shows `propext`, `Classical.choice`, `Quot.sound`).

## The effective version (`lean/MuPi/Effective/`)

Section 10 of the paper gives the threshold `b₀` explicitly (Theorems E1 and E2). In `lean/MuPi/Effective/MainClosed.lean`:

```lean
theorem PiMeasure.Effective.pi_effective_closed (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (μ : ℝ) (hμ : 6.04459707 < μ) :
    ∀ b : ℕ, ⌈Real.exp (14246398000000000000000000000000 / (μ - 6.04459707))⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-μ) < |Real.pi - a / b|

theorem PiMeasure.Effective.pi_effective_6_0455_from (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ 122680112076457 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.0455 : ℝ)) < |Real.pi - a / b|
```

The first is Theorem E2 of the paper as stated. The second is Theorem E1 (`|π − a/b| > b^(−6.0455)` for all integers `a` and
all `b ≥ 2`) for the denominators `b ≥ 10^122680112076457`. For the smaller denominators Theorem E1 rests on computations outside
Lean (Appendix B of the paper); the one with the prime tables checks every logarithm that enters a sum
(`effective/tools/blocks2/certificate/README.md`).

**The hypotheses are four published explicit estimates** for Chebyshev's functions, which are not in Mathlib
(`lean/MuPi/Effective/MultBounds.lean`); every theorem that depends on them takes them as explicit arguments:

* `HypB1`: `|x − ψ(x)| ≤ 0.94 √x` for `11 < x ≤ 10¹⁹` (Büthe, Math. Comp. 87 (2018), Theorem 2, (1.5));
* `HypB2`: `m − θ(m) ≤ 1.95 √m` for integers `1423 ≤ m ≤ 10¹⁹` (the same theorem, (1.6), at integer arguments);
* `HypB4`: `θ(x) ≤ (1 + 1.93378·10⁻⁸) x` for `x ≥ 0` (Broadbent, Kadiri, Lumley, Ng, Wilk, Math. Comp. 90 (2021), Corollary 2.1);
* `HypB5`: `θ(x) > (1 − 1.9667·10⁻⁸) x` for `x > 10¹⁹` (the same paper, Table 14, row `log X₀ = 19 log 10`).

These are (H1)–(H4) of Section 11.3 of the paper. Lemma E, the recurrence of `c_n` and the bounds for `c_n` are proved without
hypotheses. No `sorry`; `#print axioms` shows `propext`, `Classical.choice`, `Quot.sound` for every theorem.

**Not in Lean:** Theorem E1 for the denominators `b < 10^122680112076457`, and the admissible values of `b₀` in Table 5 of the
paper. They rest on finite computations (a table of the primes up to 4·10¹¹, 75,928,240 certified partial quotients of `π`, and
an assembly in ball arithmetic), whose programs and recorded runs are in `effective/`. Table 7 of the paper says for each
statement what it rests on.

## Objects

`f(z) = ((z-1)(z-2))^5 (z²-2z+2)^3 / (z^4 (z²-2)^4)`, `J_n = -i ∫_{1-i}^{1+i} f(z)^n dz/z`
(`MuPi/K2H/Defs.lean`: `f534`, `J534`), `c_n` = coefficient of `z^{4n}` in `N(z)^n (z²-2)^{-4n}` (`cPS`),
`D_n = lcm(1..4n)/Φ_n` (`Dmult`, `Phi`, `RemovablePrime`).

## Modules and the corresponding sections of the paper

Paths are relative to `lean/MuPi/`. Section numbers are those of `K2H_paper_v5.pdf`.

| Lean file | content | paper |
|---|---|---|
| `HataLemma.lean` | `exponent_le_of_forms`: Hata's measure lemma (limsup form) | Lemma 1.3 (§1.2) |
| `K2H/Defs.lean` | definitions | §1.2 |
| `K2H/PInt.lean` | `p`-integers of `ℂ` (`PInt`), the `√2`-adic filtration `V2`, `exists_int_of_forall_PInt` | §5.1, §5.4, App. A.1 |
| `K2H/LinearForm.lean` | primitive pairs: `primPair_unique`, `segment_integral_of_primPair`, `J534_eq_of_primPair` | §4.1 |
| `K2H/QForm.lean` | the `W,Y` recursion: `exists_primitive_WY`, `exists_rational_primPair` (rationality) | §4.2 |
| `K2H/PF.lean` | partial fractions on `ℂ ∖ {0, ±√2}`: `Rep.ext_of_eval` (uniqueness), `Rep.hasDerivAt_eval`, `Rep.hasDerivAt_primFun`, `exists_rep` (over a subring), `InA` | §5.1, App. A.1 |
| `K2H/OddPrimes.lean` | `oddPrime_trivial`, `removable_decomp`, `oddPrime_removable` | §5.2, §5.3 |
| `K2H/TwoAdic.lean` | `twoAdic_primitive`: the coordinate `w`, the atoms, their valuations | §5.4, App. A.2 |
| `K2H/Integrality.lean` | `theoremA`: `J_n = u_n + (c_n/2)π`, `D_n u_n ∈ ℤ`, `D_n c_n/2 ∈ ℤ` | §5.5 |
| `K2H/ResidueLink.lean` | `residue_eq_cPS`: the residue constant is the power-series coefficient | §6 |
| `K2H/Forms.lean` | `linear_forms` | §4–§6 |
| `K2H/Growth.lean` | `cPS_pos`, `cPS_supermul`, `cPS_growth` (`r ≤ 10.540357`, Fekete) | §6, App. A.3 |
| `K2H/ContourDefs.lean`, `ContourCert.lean`, `ContourBound.lean` | `f534_le_seg1/2`, `rho_le` (`ρ ≤ e^{-6.530134}`); Bernstein certificates | §7, App. A.4 |
| `K2H/Decay.lean` | `J534_norm_le : ‖J_n‖ ≤ 4ρ^n` | §7 |
| `K2H/MultRate.lean` | `windowPrime_removable`, `DmultK_rate` (from the PNT hypothesis), `varpiK_lower` | §8, App. A.5 |
| `K2H/Reduction.lean` | `exponent_of_linear_forms` | §9 |
| `K2H/Main.lean` | `pi_irrationality_exponent`, `pi_not_liouvilleWith` | §9, §11.1 |
| `K2H.lean` | the symmetry identity for general exponents (`K2H_symmetry`); older conditional reductions (`pi_exponent_of_newSteps`), superseded by `K2H/Main.lean` | Lemma 3.1, §12 |
| `Effective/HataEffective.lean` | `lemmaE`, `lemmaE_core` (Lemma E: Hata's lemma with all constants kept, for one denominator at a time); `measure_of_exp_bounds`, `exponent_of_exp_bounds`, `exponentLE_of_exp_bounds` (the exponent form, with the constants `kappaE`, `logCE`); no hypotheses | §10.2, App. B.5 |
| `Effective/HataEffectiveSharp.lean` | `measure_of_exp_bounds_sharp`, `exponent_of_exp_bounds_sharp`: the exponent form with a smaller constant (`logCESharp`); no hypotheses | App. B.6 |
| `Effective/Recurrence.lean` | `cPS_rec`: the recurrence of order 3 for `c_n`, from a creative-telescoping certificate (integer coefficient lists checked by kernel evaluation); `cPS_zero`, …, `cPS_five` | Theorem E3(i), App. B.2 |
| `Effective/GrowthLower.lean` | `cPS_lower`: `n log Λ_lo − (log n)/2 − 3 ≤ log c_n` for `n ≥ 3`, with a dyadic bracket `Λ_lo < λ₃ < Λ_lo + 2⁻⁴⁰` | §11.3, App. B.2 |
| `Effective/MultBounds.lean`, `VarpiBounds.lean` | the hypotheses `HypB1`, …, `HypB5` (`HypB3` is defined and not used); `log_DmultK_le`, `log_DmultK_ge`: two-sided closed bounds for `log D_n^{(K)}` (`K ≥ 1`, `n ≥ 1423K`); `varpiK_ge`, `varpiK_le` | Theorem E3(ii), App. B.3 |
| `Effective/Main.lean` | the assembly with the constants of the main proof: `exists_forms`, `pi_effective` (general `K`, `n₁`), `pi_effective_explicit` (`μ > 6.0481`), `pi_measure_6_0481` (`e^(−1.424733·10¹²) b^(−6.0481) ≤ \|π − a/b\|` for every `b ≥ 1`) | §11.3, App. B.6, B.7 |
| `Effective/MainClosed.lean` | `cPS_upper`, `rho_le_sharp`, `varpiK_ge_sharp`; `pi_effective_closed` (Theorem E2); the ladder `pi_effective_range_r7`, …, `_r16`, `_r30` with their twins `_pow10` (Table 6); `pi_effective_6_0455_from` (Theorem E1 for large `b`). Generated by `effective/tools/lean_ladder/gen_mainclosed2.py` | Theorems E1, E2, App. B.6, B.7 |

Docstrings in the Lean files cite statement numbers (Lemma 3.1, Lemma 4.1, Proposition 5.7,
Lemmas 6.1–6.3, Theorem A, Theorem C) of `K2H_PROOF.md`, an earlier proof draft that is not part of
this repository, and some of them name files or module prefixes of the development repository
(`RecMath/PiMeasure`, `R653/…`; the module prefix here is `MuPi`). Use the table above to find the corresponding
section of the paper.

## How the formal proof is organised

* **Primitive pairs.** `(G, c)` with `G' = f^n/z − c/z` on `ℂ ∖ {0, ±√2}`; all such pairs have the
  same `c` and the same `G(1+i) − G(1−i)` (`primPair_unique`), and
  `J_n = −i(G(1+i) − G(1−i)) + cπ/2`. Every arithmetic statement is proved for a convenient pair
  and transported by uniqueness; the transcendence of `π` is never used.
* **Rationality** comes from the recursion
  `W^j Y^{-2m}/z = [ (W^{j+1} Y^{1-2m})' − (j+2−2m) W^j Y^{-2(m-1)}/z ] / (8(1−2m))`.
* **Growth.** Only the existence of `lim (1/n) log c_n` (supermultiplicativity + Fekete) and the upper
  bound `r ≤ 10.540357` are needed; the saddle-point value `r = log λ₃` is not formalised.
* **Multiplier.** Only the removable primes of the first `K = 10^5` windows are removed
  (`DmultK`); this costs `< 1.4·10^{-6}` in the rate and avoids a tail argument.
* **Numerics.** `r ≤ 10.540357`, `s ≥ 6.530134`, `ϖ_K ≥ 0.293957`, hence
  `σ ≤ 14.2464`, `τ ≥ 2.824091`, `1 + σ/τ < 6.0446`.
* **Effective version.** The three steps of the proof that give no constants (the prime number theorem, Fekete's lemma,
  the limit in Hata's lemma) are replaced by Lemma E, a recurrence for `c_n` with two-sided bounds, and closed two-sided
  bounds for `log D_n^{(K)}` under the four hypotheses above.

## Checking

Requires [elan](https://github.com/leanprover/elan); the toolchain (`leanprover/lean4:v4.30.0`) and
Mathlib (`v4.30.0`) are pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`.

```
cd lean
lake exe cache get        # downloads the compiled Mathlib (once; needs network)
lake build                # compiles the 28 files of this project, several minutes
lake env lean Check.lean  # prints the main statement, ExponentLE, and the axioms used
```

The expected axioms are `[propext, Classical.choice, Quot.sound]`; the files of `Effective/` print the axioms of their
theorems during the build. A recorded run is in `lean/BUILD_LOG.txt`.

`MuPi/K2H/ContourCert.lean` (the Bernstein certificates for the contour bound) was produced by
`scripts/lean_contour_gen.py` using exact rational arithmetic. Lean checks every certificate in that
file, so the generator is not needed to trust the result. The same holds for `MuPi/Effective/MainClosed.lean` and
its generator.

## Recomputing the numbers

```
python3 -m venv .venv && .venv/bin/pip install -r requirements.txt     # Python >= 3.12
PYTHON=.venv/bin/python zsh verify_k2h.sh        # about a minute; a recorded run is in verify_k2h.log
```

`scripts/paper_v3_numbers.py` and `scripts/paper_v4_new_numbers.py` recompute the printed numbers independently of the
programs that produced them and exit non-zero on a mismatch; `scripts/README.md` lists what each script checks. They were
written for versions 3 and 4 of the paper and cover the numbers of Sections 1–9 and 12 and of Appendix A of version 5; the
lines of their output cite the section numbers of version 4.

The numbers of Section 10 and Appendix B (the effective version) come from the programs and recorded runs in `effective/`;
`effective/README.md` gives the commands.

## Changes since version 4

Version 5 proves the main theorem by the same proof, with the same constants. It is the first version on arXiv.

* **New: an effective version** (Section 10, Appendix B). `|π − a/b| > b^(−6.0455)` for all integers `a` and all `b ≥ 2`
  (Theorem E1), an explicit `b₀(μ)` for every `μ > 6.04459707` (Theorem E2), and the explicit bounds behind them
  (Theorem E3, Lemma E). Its formal verification is described in Section 11.3, its programs and recorded runs are in
  `effective/`.
* **Lean.** Eight new files, `lean/MuPi/Effective/` (5,274 lines), imported by `lean/MuPi.lean`. The 20 files of version 4
  are unchanged, except that two lemmas of `K2H/MultRate.lean` are no longer `private`.
* **Text.** Second author. The introduction is reorganised, with the main theorem stated at its beginning (Section 1.1).
  The early bounds of Table 1 (Mahler, Mignotte, Chudnovsky) are now taken from the original papers, and Table 4 lists the
  bounds that come with an explicit range of `b`. The formal verification is Section 11 (was Section 10) and includes the
  numerical checks (Section 11.4, was Section 11).
* **Appendices.** Appendix A now contains the proofs of the lemmas and the details of the estimates only. The appendices
  of version 4 on other members of the family and on the integrals of Zeilberger and Zudilin are condensed into
  Section 12; its appendix on forms in 1, π and log 2 and two of its three figures are not in this version.

The changes from version 3 to version 4 are listed in the
[README at commit `f4097f4`](https://github.com/mi92/mu-pi-pub/blob/f4097f4/README.md#changes-since-version-3).

## Citation

If you refer to this work, please cite the paper as follows (preprint, not yet peer-reviewed,
[arXiv:2611.37544](https://arxiv.org/abs/2611.37544)):

```bibtex
@misc{moor2026mupi,
  author        = {Michael Moor and Bastian Rieck},
  title         = {A family of integrals for $\pi$ with the symmetry $z \mapsto 2/z$, and the bound $\mu(\pi) \le 6.0446$},
  year          = {2026},
  eprint        = {2611.37544},
  archivePrefix = {arXiv},
  primaryClass  = {math.NT},
  url           = {https://arxiv.org/abs/2611.37544},
  note          = {Preprint, not peer-reviewed. Version 5 of the paper, first released 3 October 2026. Code and Lean 4 formalisation: \url{https://github.com/mi92/mu-pi-pub}}
}
```
