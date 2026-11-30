# effective/ — an effective irrationality measure for π

This directory holds the programs, the recorded runs and the write-ups behind the effective version of the bound: Section 10
and Appendix B of the paper `../K2H_paper_v5.pdf` (Theorems E1–E3 and Lemma E there). It was written while the work was
done, on 21 and 22 October 2026 ("the round" below), in two steps: a first version with the exponent 6.0482 (phases 1 to 3)
and the present one with 6.0455 (phase 4). Where the two differ, the numbers of the paper are those of phase 4.

Lean (final status, 2026-10-21 evening): the whole analytic argument is
formalised — Lemma E, the recurrence of c_n with its bounds (no hypotheses), the multiplier bounds from the four published prime
estimates (stated as hypotheses `HypB1`, `HypB2`, `HypB4`, `HypB5`) and the assembly. Under those hypotheses, Theorem 2 is
machine-checked in the closed form `pi_effective_closed` (μ > 6.04459707, b₀(μ) = ⌈exp(1.4246398·10³¹/(μ − 6.04459707))⌉ + 1) and
Theorem 1 for b ≥ 10^(122 680 112 078) (`pi_effective_6_0482_from`); phase 4 (22 Oct): the ladder instances r12–r16 and `pi_effective_6_0455_from` (6.0455 for b ≥ 10^(122 680 112 076 457)). Not in Lean: the prime table, the continued fraction and the
range-by-range assembly (hence Theorem 1 for smaller b and the admissible b₀ values of the table). Lean files: `../lean/MuPi/Effective/`
(8 modules); reports and scripts: `D_lean/`, `F_lean_growth/`, `G_lean_mult/`, `H_lean_main/`; the table of modules is in
`../README.md`.

## What this is

Sections 1–9 of the paper prove μ(π) ≤ 6.0446: for every μ > 6.0446 there is a b₀(μ) with
|π − a/b| > b^(−μ) for all b ≥ b₀(μ), but that proof gives no value for b₀. The effective version does:

* **Theorem 1** (Theorem E1 of the paper). For all integers a and all integers b ≥ 2: |π − a/b| > b^(−6.0455) — phase 4 (22 Oct; `EFFECTIVE.md` §9); the first version had 6.0482 (in particular > b^(−6.05)).
* **Theorem 2** (Theorem E2 of the paper, and its Table 5). For every μ > 6.04459 an explicit b₀(μ). In the first version,
  e.g., b₀(6.048) ≤ 10^(1.4298·10¹¹), b₀(6.045) ≤ 10^(8.3954·10¹³) (values rounded up in the last digit; the full table is
  Table 1 of the note = `EFFECTIVE.md` §0, from `tools/assemble_final2.log`); in the present one
  b₀(6.045) ≤ 10^(1.3636·10¹¹) (Table 5 of the paper, from `tools/verify/verify4_table.log`). Closed form, machine-checked (`pi_effective_closed`): b₀(μ) = ⌈exp(1.4246398·10³¹/(μ − 6.04459707))⌉ + 1
  for every μ > 6.04459707; the computation gives the same with 6.0445887 and 1.4247·10³¹ (not machine-checked).

The method keeps the integrals and the four explicit ingredients of the paper (|J_n| ≤ 4ρⁿ, integrality, windows,
c_n ≤ 37811ⁿ) and replaces the three ineffective steps of its proof (the prime number theorem for the multiplier, Fekete's
lemma for the lower bound of c_n, the η → 0 limit in Hata's lemma) by: a per-n Hata lemma with all constants kept
(Lemma E); a proved P-recurrence of c_n and two-sided bounds of log c_n for every n (Theorem C); an exact prime table up to
4·10¹¹ and published explicit prime-number-theorem estimates beyond it; and, for 2 ≤ b < 10^(13 245 318), 25 697 843
certified partial quotients of π (in phase 4: 75 928 240 partial quotients, for 2 ≤ b < 10^(39 133 898); `tools/cf_ext/`).

**The tail.** The computed node grid of `tools/assemble.py` runs to n = 10³⁸ (log b < 2.8241·10³⁸). For every
n ≥ N_T = 10³⁰, with K_T = 10⁷ windows, uniform bounds L_n ≤ s₊n, L_n ≥ s₋n hold (s₊ − (4 − ϖ) = +9.38·10⁻⁸,
s₋ − (4 − ϖ) = −6.72·10⁻⁸); with Theorem C they are the hypotheses of the Lean theorem `exponent_of_exp_bounds` (the exponent
corollary of Lemma E), which gives |π − a/b| > b^(−μ) for every μ > κ_T = 6.044588604 and every
b ≥ ⌈exp(logCE/(μ − κ_T))⌉ + 1, logCE = 1.4246·10³¹. This threshold lies inside the grid for every μ ≥ 6.0445887, in
particular for every row of the table ("tail OK" in `tools/assemble_final2.log`), so grid and tail together cover every b
(`EFFECTIVE.md` §3.4, note §4.1). The floor of the method is 1 + (r + C)/(−log ρ − C) = 6.044588.

Read first: Section 10 and Appendix B of the paper. `effective_mu_pi.pdf` (13 pages) is the note on the first version
(exponent 6.0482), with an addendum on the present one. The round's own write-up is `EFFECTIVE.md` (the version of
2026-10-21, with §8 and §9 added for phases 3 and 4; §9 has the present result).

**Caveats** (note, §6): the junction of grid and tail (that no index beyond the grid enters the grid's step n̂(b)) is not
written out separately; `assemble.py` runs in double precision, and its window-count routine relies on a saturating
float-to-int64 cast for the nodes with n > 9.2·10³⁷ (true on the arm64 machine of the run; platform-dependent). The writer
lane's audit of an earlier draft of `EFFECTIVE.md` (floor misprint, display roundings, the then missing tail) is in
`agents/E_writer/LOG.md` of the round's archive, which is not public (items D1–D15); the version copied
here incorporates it.

## Relation to the paper

The note and `EFFECTIVE.md` were written as companions to version 4 of the paper
([`K2H_paper_v4.pdf` at commit `f4097f4`](https://github.com/mi92/mu-pi-pub/blob/f4097f4/K2H_paper_v4.pdf)). They use its
notation (J_n = u_n + v_nπ, c_n = 2v_n, D_n^{(K)}, windows, ρ = 1458809/10⁹, r = log λ₃, ϖ) and its numbering: their
"Lemma 1.2 of the paper" is Hata's lemma (Lemma 1.3 of version 5), and its proof in Appendix A.9 of version 4 is the one
made effective. In version 5 the results are part of the paper: Theorem 1 here is its Theorem E1, Theorem 2 its
Theorem E2, Theorem C its Theorem E3(i), and Lemma E has the same name there.

## Files

| path | what |
|---|---|
| `effective_mu_pi.tex`, `effective_mu_pi.pdf` | the note on the first version (exponent 6.0482), with an addendum on the present one (pdflatex, amsart; its Appendix A lists the source of every number of the first version) |
| `EFFECTIVE.md` | the round's write-up: theorems, Lemma E, the sequences, the tail (§3.4), tables, trust base, reproduction; §8: the assembly repeated in ball arithmetic; §9: the present result (6.0455) |
| `tools/assemble.py`, `tools/assemble_final2.log` | the assembly (Lemma E on the explicit sequences, grid to 10³⁸, tail section) and its final recorded run (sup table, b₀ table with the tail thresholds) |
| `tools/blocks2/theta_blocks2.c`, `tools/blocks2/report_R{1,2,3}.txt`, `tools/blocks2/check_hybrid_bruteforce.{py,out}`, `tools/blocks2/hyb_test.txt.gz`, `hyb_report.txt` | phase 4: lane A's block program generalised (block start, width and window count as parameters; per-block K_j = min(Kmax, ⌊√n_lo/2⌋); HYBRID mode beyond X/4: a window is exact iff its largest query ≤ X, ψ exact iff 4n_hi ≤ X, the excluded small-k windows are counted per block and bounded analytically by the consumer). The three recorded runs: [10⁷, 10⁸) w = 10⁻⁶ (2 302 587 blocks), [10⁸, 10¹¹] w = 2·10⁻⁶ Kmax = 10⁴ (3 453 882), [10¹¹+1, 10¹⁴] w = 3·10⁻⁶ hybrid (2 302 589); the tables themselves (650 MB) are not in the repository — regenerate with `clang -O3 -o theta_blocks2 theta_blocks2.c -lm` and `./theta_blocks2 400000010 10000000 99999999 10000 1000001 1000000 R1.txt report_R1.txt`, `./theta_blocks2 400000000010 100000000 100000000000 10000 500001 500000 R2.txt report_R2.txt`, `./theta_blocks2 400000000010 100000000001 100000000000000 10000 1000003 1000000 R3.txt report_R3.txt` (1 h CPU in all; the reports must match). Checks: 69 315 blocks bit-identical with lane A's file for the old parameters, EVAL/BLOCKCHECK identical, brute-force sieve check of the hybrid mode (15 blocks, 0 mismatches) |
| `tools/blocks2/certificate/` | 26/27 Nov: **the certificate for the logarithms in the three tables.** `checked_prime_log.h` and `prime-log-check.patch` make `theta_blocks2.c` prove \|x − log p\| ≤ 2⁻⁴⁸ for every library value x of a prime logarithm before it is added (an integer estimate of 2⁵³ log p from MPFR-certified anchors; MPFR itself where that does not decide); `reproduce.py` runs the three commands above with this check and then the assembly for Theorem 1. 31 183 452 972 values were checked in the three runs, none needed the fallback, and the tables are identical to those of 21/22 Oct, row for row (8 059 058 rows). `README.md`: the statement, the proof of the checker and the reproduction; `results/`: the records of the run of 26 Nov; `checks/`: tests of the checker against Arb, a repetition of the three runs, and `all_prime_logs.c`, an independent pass over all 15 581 005 661 primes below the sieve end (largest error 0.500121 units in the last place). Before this, the accuracy of the library logarithm was a premise tested on 2.8·10⁵ values (`A_sieve/CHECKS.md`, row 8) |
| `tools/blocks2/check_production_bruteforce.{py,out}`, `check_verifier_hybrid_bounds.{py,out}`, `hyb2_test.txt.gz`, `hyb2_nodes.txt`, `hyb2_report.txt` | phase 4 checks (22 Oct 01:xx): (a) thirteen sample blocks of the PRODUCTION tables R1/R2 (K_j = 1581 … 6046; n = n_lo, mid, n_hi) checked for containment Lminus ≤ L_n ≤ Lplus against an independent numpy sieve to 6·10⁸ — 39/39 OK; (b) end-to-end check of `verify_assembly.py`'s hybrid node bounds (option `--dump-nodes`) on a small hybrid configuration (X = 4·10⁷, blocks [10⁷, 10⁸], K = 30, up to two analytic windows per family and analytic ψ): the affine bounds enclose the true log D_n from an independent sieve at three n in each of thirteen blocks — 39/39 OK |
| `tools/blocks2/reg_blocks.txt.gz`, `reg_report.txt`, `check_regression.{py,out}` | phase 4 check (run of 21 Oct, 22:37; the files were added to this directory on 27 Nov): `theta_blocks2.c` run with the parameters of lane A's first table (K = 1000, relative width 10⁻⁵) on 10⁷ ≤ n ≤ 2·10⁷. Its 69 315 complete blocks agree with the rows of `A_sieve/blocks_1e7_1e11.txt.gz` in every printed digit (the last one is cut at 2·10⁷); `check_regression.py` repeats the comparison in a few seconds. This is the sentence of the paper "the program that computed the finer tables reproduces it bit for bit on a common range" (Appendix B.3) |
| `tools/cf_ext/run_P260000000.{out,time}` | phase 4: lane C's `cf_check.py --prec 260000000 --mpfr --mu 6.045`: 75 928 239 certified partial quotients, log q_K = 90 109 131.406349 ± 1.2·10⁻¹³ (10^{39 133 898.54}), certificate and MPFR cross-check pass, 0 failures of the μ₁ = 6.045 test; 885 s, 8.2 GB |
| `tools/lean_ladder/gen_mainclosed2.py`, `scan_K.out` | phase 4: the generator of `lean/MuPi/Effective/MainClosed.lean` with the ladder instances r12–r16 (self-contained: templates in `H_lean_main/checks/`, reproduces the bundle file byte for byte) and the K scan that chose the instances |
| `tools/verify_assembly.py` (v2), `tools/verify/verify4_e1.log`, `tools/verify/verify4_table.log` | phase 4: the assembly of record for Theorem 1 = 6.0455 (certified sup 6.045435237 ± 10⁻¹⁰ at n = 42 140 967 over q_K ≤ b < 10^{122 680 112 076 457}; n* = 31 907 390) and the b₀ table (b₀(6.045) ≤ 10^{1.3636·10¹¹}); reads the theta_blocks2 format with the hybrid analytic parts; `--logqk`, `--lean-log10`; `verify_assembly_v1.py` is the phase-3 version |
| `tools/verify_assembly_v1.py`, `tools/verify/verify_e1.log`, `tools/verify/verify_table.log` | phase 3 (21 Oct evening): independent repetition of the assembly in ball arithmetic (python-flint/Arb, 256 bits), written from Lemma E without reusing `assemble.py`; confirms 6.048178983 ± 6·10⁻¹¹ for q_K ≤ b < 10^{122680112078} (certified ≤ 6.0482), κ_T, Λ_T and the b₀ table (rows 6.0446 → 10^{4.0137·10¹⁸}, 6.04459 → 10^{1.6254·10²⁶}); `verify_table_Y2bug.log` is the run before a threshold typo in the verifier was fixed (EFFECTIVE.md §8). The script has had the correction of 2026-11-22 (factor 4 in the tail rates, see the last section); these logs are from before it and were not regenerated |
| `tools/assemble_final.log` | the earlier run with the grid to 10³² (same sup and diagnostics values; no tail section) |
| `tools/test_lemmaE.py`, `tools/test_lemmaE.log` | direct test of Lemma E and of the step formulas on the exact forms, n ≤ 40, 7 998 denominators |
| `tools/explore_D.py`, `tools/explore_D_1e7.log` | exact multiplier log D_n for n ≤ 10⁷ (all admissible windows) and its log (fluctuations d_n) |
| `tools/recurrence_c_n.txt` | the four polynomials P_0..P_3 of the recurrence of c_n (expanded) |
| `A_sieve/theta_blocks.c` | lane A: exact θ-table to 4·10¹¹ (segmented sieve, exact 128-bit sums) and the block bounds of log D_n^{(1000)} |
| `A_sieve/blocks_1e7_1e11.txt.gz` | lane A: the 921 039 block bounds, 10⁷ ≤ n ≤ 10¹¹ (`gzip -9` of the 60.7 MB text file; sha256 of the unpacked file `38a5d1b0e3947d20af1a48ce47f850d40277d08136566341d6b311b60273fab9`, identical to the archive copy) |
| `A_sieve/CHECKS.md` | lane A: the 28 checks (all PASS) |
| `B_recurrence/RESULT.md` | lane B: the recurrence (factored), the certificate, the proof, the enclosures, Theorems B and C |
| `B_recurrence/certificate.txt` | the creative-telescoping certificate (T(n,z), 43 lines of integer coefficients) |
| `B_recurrence/find_certificate.py`, `prove_recurrence.py`, `prove_recurrence.out` | search and verification (sympy + flint; PASS) |
| `B_recurrence/enclosures.py`, `alln_bounds.py`, `alln_bounds.out`, `common.py` | ball enclosures of log c_n for n ≤ 10⁷; the all-n bounds (Theorem C: Part C of `alln_bounds.py`) |
| `C_cf/cf_check.py`, `C_cf/run_P88000000.out`, `C_cf/CF.md` | lane C: certified continued fraction of π (K = 25 697 843), the small-b statement, the sharp exponent 3.42929 |
| `D_lean/RESULT.md`, `LOG.md` | lane D: Lemma E and its exponent corollary in Lean (`HataEffective.lean`) |
| `F_lean_growth/RESULT.md`, `LOG.md`, `gen/` | lane F: the recurrence `cPS_rec` and the lower bound `cPS_lower` (`Recurrence.lean`, `GrowthLower.lean`); generators and checks of the certificate data |
| `G_lean_mult/RESULT.md`, `LOG.md`, `checks/` | lane G: the multiplier bounds from the published estimates (`MultBounds.lean`, `VarpiBounds.lean`); numerical checks of the hypotheses, incl. the integer-argument caveat for Büthe's (1.6) |
| `H_lean_main/RESULT.md`, `LOG.md`, `checks/` | lane H: the assembly (`Main.lean`), the sharpened lemma (`HataEffectiveSharp.lean`), the closed form and the chain of instances (`MainClosed.lean`, generated by `checks/gen_mainclosed.py`); axioms listing; exact-arithmetic checks of the constants |
| `../lean/MuPi/Effective/*.lean` | the eight Lean files themselves (table of modules: `../README.md`; their main theorems: Appendix B.6 of the paper) |

All program files are verbatim copies of those of the round, with these exceptions. `tools/verify_assembly.py` was corrected on
2026-11-20 (two labels), on 2026-11-22 (a factor 4 in the tail rates; the same two lines in `tools/verify_assembly_v1.py`) and on
2026-11-27 (the direction of one rounding in the table of b₀ and an added assertion; the same lines in `tools/verify_assembly_v1.py`):
section "The phase-4 assembly" at the end of this file. On 2026-11-24 the absolute paths of the machine of the round were
replaced by paths relative to the file in `tools/test_lemmaE.py`, `F_lean_growth/gen/check_faithful.py` and
`H_lean_main/checks/gen_mainclosed.py` (which now writes its output next to itself and not into the Lean project), and the path
in the first line of the log `tools/assemble_final2.log`, a Python warning, was shortened to `tools/assemble.py`. The record
is in `../CHANGELOG.md`.

The sha256 values that the reports in `D_lean/`, `F_lean_growth/` and `H_lean_main/` quote for Lean files are those of the
files in the development repository at the time of the round. The files in `../lean/MuPi/Effective/` differ from them in the
import lines (the module prefix is `MuPi` here) and in two comments, so their sha256 values are different. The state of
this repository is identified by its git commit.

## Not included, and how to regenerate

* `logD_10000000.npy` (80 MB): `python3 tools/explore_D.py 10000000` (156 s; written to the current directory). The archive
  also keeps a compressed copy, `tools/data/logD_10000000.npz` (55 MB), which `assemble.py` reads directly.
* `logc_lo_1e7.npy`, `logc_hi_1e7.npy` (80 MB each) and `checkpoints_1e7.txt`: `python3 enclosures.py` in `B_recurrence/`
  (about 28 s; written next to the script). `alln_bounds.py` needs them (Parts A/B), Theorem C itself does not.
* `blocks_1e7_1e10.txt` (the shorter lane-A table, only used in the checks): `./theta_blocks 40000000010 10000000000 1000 …`.
* The lane-A check scripts (`check_full.py`, `check_1e11.py`, `pycheck_*.py`, `check_logs.py`) and the lane logs stay in the
  archive (`agents/*/`).
* The text copies of the cited papers that the round kept in a directory `lit/`. The logs and reports quote them by file
  and line: `lit/1511.02032.txt` is Büthe 2018, `lit/buthe2016.txt` Büthe 2016, `lit/johnston2021.txt` Johnston,
  `lit/broadbent2020.txt` Broadbent et al. (all four in the references of the paper), `lit/dusart2010.txt` Dusart 2010.
* Unpack the block table with `gunzip -k A_sieve/blocks_1e7_1e11.txt.gz` before running the assembly.

## Reproduce

Everything is run inside this directory (`effective/` of the repository), in the layout in which it is stored: nothing has
to be moved or copied. In the round's archive the lanes were one level deeper, in `agents/<lane>/`, and `EFFECTIVE.md` §7
gives the commands with those paths; the commands below are the same ones for this directory. The label
`../../tools/recurrence_c_n.txt`, which `B_recurrence/prove_recurrence.py` prints and which stands in the header of
`certificate.txt`, is the file `tools/recurrence_c_n.txt` here. `tools/test_lemmaE.py` imports `k2h` from the directory
`scripts/` of the repository. Total about 15 min CPU:

```
python3 tools/explore_D.py 10000000          # 3 min; writes logD_10000000.npy into the current directory
# lane A (7 min); or leave it out and unpack the stored table instead: gunzip -k A_sieve/blocks_1e7_1e11.txt.gz
(cd A_sieve && clang -O3 -mcpu=apple-m1 -Wall -Wextra -o theta_blocks theta_blocks.c -lm \
   && ./theta_blocks 400000000010 100000000000 1000 blocks_1e7_1e11.txt report_1e11.txt)
# lane B (2 min)
(cd B_recurrence && python3 find_certificate.py && python3 prove_recurrence.py && python3 enclosures.py && python3 alln_bounds.py)
# lane C (4 min, 2.9 GB)
(cd C_cf && python3 cf_check.py --prec 88000000 --mpfr)
# assembly (2 min; the recorded output is tools/assemble_final2.log)
python3 tools/assemble.py --logD logD_10000000.npy \
   --logc-lo B_recurrence/logc_lo_1e7.npy --logc-hi B_recurrence/logc_hi_1e7.npy \
   --blocks A_sieve/blocks_1e7_1e11.txt --Bcf 3.0498e7 --nmax-analytic 1e38
python3 tools/test_lemmaE.py
# Lean (the eight Effective modules are built with the rest of the development; first `lake exe cache get`, see the README of the repository)
(cd ../lean && lake build)
```

Python packages: numpy, mpmath, sympy, python-flint, gmpy2. `-mcpu=apple-m1` is the flag of the recorded run; leave it out on
another processor. The note: `pdflatex effective_mu_pi.tex` (two or three runs).

These commands were run as they stand on 2026-11-24, in a copy of the repository on an Apple M1 Max, the processor of the
recorded runs (all but the Lean build). Each ends without error, and the outputs agree with the recorded files (`tools/explore_D_1e7.log`,
`B_recurrence/prove_recurrence.out`, `B_recurrence/alln_bounds.out`, `C_cf/run_P88000000.out`, `tools/assemble_final2.log`,
`tools/test_lemmaE.log`) apart from the run times and the following:

* `find_certificate.py` writes `certificate.txt` again; the new file is identical to the stored one.
* Lane A writes the 921 039 rows of the stored table exactly. Two lines of the header differ (the name of the file with
  the date, and the run time), so the sha256 of the new file is not the one quoted in the table of files.
* The recorded `C_cf/run_P88000000.out` has one more line, a comparison with an earlier list of partial quotients
  (option `--npy`, with a file that is not included).
* The first line of the assembly's output, a numpy warning, begins with the path of the script on the machine of the run.
* `tools/test_lemmaE.py` prints two lines, for n = 1 and n = 2, before the 13 lines of the recorded log.

## The phase-4 assembly: exact commands, and the corrections to the script

The assembly of record (`tools/verify/verify4_e1.log`, `tools/verify/verify4_table.log`; first run on 22 Oct 2026, the logs are
those of the repetition of 2026-11-27 with the script as corrected below) was run on the three
block tables of `theta_blocks2` (the outputs `R1.txt`, `R2.txt`, `R3.txt` of the three commands in the table above, under the
names that the logs print) with

```
python3 tools/verify_assembly.py --blocks blocks_R1_1e7_1e8_w1e-6.txt blocks_R2_1e8_1e11_w2e-6.txt \
    blocks_R3_1e11_1e14_w3e-6_hybrid.txt --logqk 90109131.406 --lean-log10 122680112076457 --mu1 6.0455 \
    --mode e1 --NA 1.2e14                      # Theorem 1; about 15 min
python3 tools/verify_assembly.py --blocks blocks_R1_1e7_1e8_w1e-6.txt blocks_R2_1e8_1e11_w2e-6.txt \
    blocks_R3_1e11_1e14_w3e-6_hybrid.txt --logqk 90109131.406 --lean-log10 122680112076457 --mu1 6.0455 \
    --mode table                               # the table of b0; about 16 min
```

All four options are needed: the defaults of the script are the phase-3 values (`--logqk 30498472.898`,
`--lean-log10 122680112078`, `--mu1 6.0482`, N_A = 1.2e11 in mode `e1`).

**The script was corrected three times after the first run. No number of the theorems or of the table of b₀ changed.** The record,
with every changed line of the logs, is in `../CHANGELOG.md`.

**2026-11-20: two labels were wrong in the logs of the first run.**

* The line `block region: max M_node (n >= n*) = 6.0458422 at node 26837 [10272003, 10272012], K = 1602` now begins
  `block region, all blocks (blocks wholly below n* included, not restricted to n >= n*): max M_node = …`. This maximum runs
  over all 8 059 058 blocks, and for a block that lies wholly below n* = 31 907 390 the node bound is not restricted to
  n ≥ n*. Node 26837 is such a block. Blocks below n* play no part in Theorem 1: for b ≥ q_K one has N_1(b) ≥ n*, and
  b < q_K is covered by the continued fraction. The certified maximum over n ≥ n* is the line before it,
  `max over n >= n* in these nodes of M_n <= [6.045435237 +/- 9.63e-11]`. The heading of the per-decade list was reworded in
  the same sense (its entry for n = 10^7, `M_node <= 6.0454910`, also belongs to a block below n*).
* In the tail section of mode `table`, `s_plus - (4 - varpi)` and `s_minus - (4 - varpi)` now read `(4 - varpi_K)`: the two
  rates are printed relative to 4 − ϖ_K with K = K_T = 10^7, as in the corresponding line of mode `e1`
  (ϖ − ϖ_K = 1.33·10⁻⁸ for this K).

**2026-11-22: a factor 4 was missing in the uniform rates of the tail** (function `uniform_rates`, the two lines that define
`s_plus` and `s_minus`). The bound for ψ(4n) entered them as sup ψ̄(x)/x where 4·sup ψ̄(x)/x is needed, because
ψ(4n) ≤ 4n + ψ̄(4n) and ψ̄(4n)/n = 4·ψ̄(4n)/(4n). The two rates move outward by 1.3·10⁻⁷ in mode `e1` (tail beyond
N_A = 1.2·10¹⁴) and by 3.7·10⁻¹¹ in mode `table` (tail beyond 10³⁰ and beyond the grid).

* Mode `e1`, three lines: the offsets `[0.0002332 +/- 1.93e-8]`, `[-0.0002295 +/- 1.34e-8]` become `[0.0002333 +/- 9.48e-9]`,
  `[-0.0002296 +/- 4.21e-8]`; the radius in `log 2b >= Tsuf_(N_A+1) >= [3.38805e+14 +/- 3.70e+8]` becomes `4.16e+8`; the bound
  of the last node of the grid (node 8077285, n_lo = 119 993 703 998 660, which lies beyond every b below the formal threshold)
  goes from 6.0450434 to 6.0450437.
* Mode `table`, thirteen lines: radii (for example `kappa_T = [6.04458858 +/- 3.08e-9]` becomes `+/- 2.87e-9`) and one
  diagnostic of the node at 10³⁷.
* Unchanged: the certified maximum `[6.045435237 +/- 9.63e-11]`, `certified kappa_T <= 6.0445887: True`, Λ_T, every
  `log10 b0 <= …`, and every certificate line (all end in `True` as before).

`tools/verify_assembly_v1.py` (phase 3) had the same two lines and has the same correction; its logs were not regenerated.

**2026-11-27: the cap in the table of b₀ took a bound of the wrong direction, and one assertion was missing.** For the b on the
steps of a node the program uses log 2b ≤ Tsuf = min(−ê at the end of the node, infimum of g beyond the node). The number it
put there was the one rounded downward (`Tsuf_next_dn`), a lower bound of Tsuf, where a cap needs an upper bound. The program
now keeps two enclosures of the suffix infimum of g: the upper one (`Tsuf_next_up`) enters the cap, the lower one the coverage
of the tail, as before. It also asserts that g increases on the tail where the envelope of ℓ⁺ is affine (slope
`mB_T - lB_T - eB_T`); until now only the slope `mB_T - eB_T` of the other branch was asserted and this one was stated in a
comment.

* Size: the two enclosures differ by at most 2.2·10⁻¹⁶ (relative) in mode `table` and 3.5·10⁻¹³ in mode `e1`, and every entry of
  the table has always been printed with a relative padding of 10⁻¹². The slope that is now asserted is about 2.82.
* Both modes were run again on the same block tables and the logs replaced. Each has one more line,
  `# Tsuf at the node ends: upper and lower bound differ by at most … (relative)` (113 and 158 lines), and is otherwise identical
  to the log of 2026-11-22, line for line, apart from the run times.
* Theorem 1 does not use the cap; its maximum `[6.045435237 +/- 9.63e-11]` and its tail coverage are as before. The five
  thresholds of Table 5 of the paper are as printed.

`tools/verify_assembly_v1.py` has the same lines and the same correction; its logs were not regenerated (run once in both modes,
the corrected program prints the lines of its last run and the new line).

The logs of the first run (22 Oct) are not included.
`tools/verify/verify4_e1_rerun_2026-11-20.log` and `tools/verify/verify4_table_rerun_2026-11-20.log` are the repetition of
2026-11-20, after the first correction: apart from the run times and the relabelled lines they are identical to the first run,
line for line (112 and 157 lines). The present logs differ from that repetition in the 3 + 13 lines named above, in the line added on
2026-11-27 and in the run times.
