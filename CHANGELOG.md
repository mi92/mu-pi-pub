# Changelog

Corrections to the material of `effective/` and `lean/MuPi/Effective/` since its first version (22 October 2026), newest first.
Each entry says what was wrong, what was changed, what it affects and how it was checked. The paper's own history is in its
versions (`README.md`, "Changes since version 4").

## 2026-11-30

### documents and scripts — corrections found by checking the published repository against the paper (arXiv:2611.37544v1)

- **The note `effective/effective_mu_pi.tex`, `effective_mu_pi.pdf`, and the docstring of `P3` in
  `lean/MuPi/Effective/Recurrence.lean`.** The two slips corrected in `effective/B_recurrence/RESULT.md` on 27 November were
  still in the note, and the first of them in the docstring. P_3 carries A(n−1), not A(n+1) (in the note: the display of
  the recurrence and the sentence after it). And log(1−x) ≥ −x − x² is stated for 0 ≤ x ≤ ½, not ¾ (it fails above
  x ≈ 0.684; the proof uses it for x ≤ 0.002 only). Checked: P_3 of `effective/tools/recurrence_c_n.txt` divided by
  128 (n+3)(2n+5)(4n+1)…(4n+11) is A(n−1) (sympy), and `effective/F_lean_growth/gen/check_faithful.py` finds the Lean
  list `P3l`, from which `P3` is defined, equal to that P_3. Nothing computed changes and no Lean declaration changed
  (`lake build`: "Build completed successfully (8504 jobs)"). The note has 13 pages as before, and its text differs from
  the previous PDF in these three places only.
- **`effective/G_lean_mult/checks/check_b2.py`, `check_b2.out`.** The paper cites this program (Appendix B.3, the footnote
  on (H2)) for two facts about x − θ(x) ≤ 1.95 √x at integers: that the largest ratio from 1423 on is 1.937833, at
  m = 1426, and that the inequality fails at m = 1422, so that 1423 is the threshold for integers. The program began at
  1423 and did not show the second. It now also prints the value at m = 1422: (1422 − θ(1422))/√1422 = 2.027020905,
  above 1.95. The seven lines of the earlier output are unchanged.
- **`scripts/paper_v3_numbers.py`, `verify_k2h.log`.** Two statements of the paper were not tested as they are printed.
  Appendix B.2: the resultant in W of 4W³ + W² − 88W + 152 and λ(W² − 8)² − (W − 3)⁵(W − 2)³ is 64 times the
  characteristic polynomial 2²⁰λ³ − 39647694848λ² − 115523712λ − 3³5⁵. The program took the second polynomial with the
  opposite sign and tested only that the quotient is a nonzero constant (it printed −64). Remark 9.1: the product of the
  three critical values is 3³5⁵/2²⁰. That line passed without a computation. Now the first is tested as printed (the
  resultant minus 64 times the polynomial is zero, exactly), and the product is computed in two ways: from the
  coefficients of the resultant, and numerically as the product of f over the three roots of the cubic in W (agreement
  to 40 digits). 132 checks as before, 0 failed. `verify_k2h.log` is a new recorded run; it differs from the previous
  one in these two lines and in the run times.

## 2026-11-27

### documents and scripts — corrections found by the checks before submission

- **`effective/B_recurrence/RESULT.md`.** It said twice that P_3 carries A(n+1); it is A(n−1), as
  `effective/tools/recurrence_c_n.txt` and the paper have it (P_3 = 128 (n+3)(2n+5)(4n+1)…(4n+11) · A(n−1), checked by
  division). It also stated log(1−x) ≥ −x − x² for 0 ≤ x ≤ ¾, which fails above x ≈ 0.684; now 0 ≤ x ≤ ½, as in the paper.
  The same range in the docstring of `alln_bounds.py`. The proof uses the inequality for x ≤ 0.002 only; no output changes.
- **`effective/EFFECTIVE.md`, §9.** "6.0446 for ALL b is out of reach (n* ≈ 10¹⁰ would be needed)" was a first estimate. With
  the bounds of the table it would suffice to certify the continued fraction up to denominators of size 10^(4.0137·10¹⁸),
  that is n* ≈ 3·10¹⁸ (the paper has had this since 20 November). Marked in the text.
- **`lean/BUILD_LOG.txt`.** The note of 22 October gave 1589 lines for `MainClosed.lean`; the file has 1585 (the total
  5274 of the same note was right).
- **`effective/README.md`.** It pointed to a commit that is not in this repository for the logs of the first run of the
  phase-4 assembly; it now says that these logs are not included. New row for `tools/blocks2/reg_blocks.txt.gz`,
  `reg_report.txt` and `check_regression.py`: the run in which `theta_blocks2.c` reproduces the first table on
  10⁷ ≤ n ≤ 2·10⁷ (69 315 blocks, every printed digit). The paper cites this comparison (Appendix B.3) and the two files
  were missing here.
- **`effective/tools/blocks2/certificate/checks/`.** The two summaries of the independent pass over all primes said
  "<= 16.001969 ticks" and "<= 0.500121 ulp". These are the upper bounds as the pass printed them, rounded to the nearest
  millionth, and the second lies below the value at p = 2 121 809 (0.50012116). `summarize_brute.py` now prints them as
  what they are, with the bound one millionth higher (16.001970 and 0.500122), and both summaries were made again from
  the stored outputs; no other line changed. The exact test of the pass, no prime outside 2⁻⁴⁸, is not affected. The
  paper (Appendix B.3) now says that the pass "bounds the largest error by 0.50013 units in the last place".
- **`verify_k2h.sh`.** `set -o pipefail` added: in two steps the output of a program is piped through `grep` or `tail`,
  which would have hidden a failure of the program. The run is unchanged (same output, exit status 0).
- **`scripts/README.md`.** The row of `paper_v4_new_numbers.py` names the passages of version 5 that its checks belong
  to (§1.2, §4.2, §12).

### effective/ — a certificate for the prime logarithms of the three block tables (`tools/blocks2/certificate/`)

- **What was missing.** The three tables behind Theorem E3(ii) of the paper, and with it Theorem E1 for
  q_K ≤ b < 10^122680112076457 and Table 5, sum the library values of log p exactly and add a margin of 132 N or 140 N units of
  2⁻⁵³ for N terms. That each value lies within 2⁻⁴⁸ (32 units) of log p was a premise, tested on 279 988 values
  (`effective/A_sieve/CHECKS.md`, row 8). An independent audit of the material before submission, made by a second AI agent at the authors' request, pointed out that Theorem E1
  is stated without this premise. No number was wrong: the premise holds at every prime (below).
- **The change.** New directory `effective/tools/blocks2/certificate/`: a checker (`checked_prime_log.h`,
  `prime-log-check.patch`) with which `theta_blocks2.c` proves |x − log p| ≤ 2⁻⁴⁸ for every library value x before it is added
  (an integer estimate of 2⁵³ log p from MPFR-certified anchors, whose error lies in (−1, 5); MPFR decides where the value is
  more than 27 units from the estimate; the run stops if a value fails), the proof (`README.md`), the driver `reproduce.py`
  and the records of the run of 26 November (`results/`), all from that audit; and in `checks/` the authors' tests of the
  checker, the records of a repetition of the three runs, and `all_prime_logs.c`, an independent pass over all primes.
  `theta_blocks2.c` is unchanged, so its header and the headers of the tables still say "assumed". `effective/README.md` has a
  row for the directory, `effective/EFFECTIVE.md` §9 a dated paragraph.
- **What it affects.** No number. The checked runs give the tables of 21/22 October row for row: 2 302 587 + 3 453 882 +
  2 302 589 data rows (sha256 of the rows `3b545163…`, `a729ef2c…`, `8b6e9632…`); 21 338 596 + 15 581 057 188 + 15 581 057 188
  values checked, the MPFR fallback never needed. The tables that the recorded assemblies read are certified as they stand.
- **How it was checked.** The proof read against the header. The anchors and the estimate of the header against Arb, a
  library it does not use (47 064 179 arguments). The decisions of the unmodified header on 48 571 407 supplied values: no
  wrong accept, no wrong reject. The number of checked values of each run equals (odd primes below the sieve end) + π(R) + 2
  from an independent count. And a program that shares nothing with the checker (own sieve, an Arb ball for every prime, MPFR
  on a subset): none of the 15 581 005 661 primes below 400 000 000 128 outside 2⁻⁴⁸, largest error 0.500121 units in the last
  place; its running prime counts and sums agree with the 13 checkpoints of `effective/tools/blocks2/report_R2.txt`.
- **Paper.** Appendix B.3 now says that every value is checked, where it said that the accuracy was a premise tested on
  samples.

### effective/ — `tools/verify_assembly.py`: the cap in the table of b₀ took a lower bound of Tsuf; an assertion added

- **What was wrong.** For the b on the steps of a node, log 2b ≤ Tsuf = min(−ê at the end of the node, infimum of g beyond
  the node), and the table of b₀ uses this as a cap next to (log 2 + ℓ̂(n_hi))/(μ − 1). The program put there `Tsuf_next_dn`,
  built from downward-rounded minima: a lower bound of Tsuf where an upper bound is needed (found by the same audit).
  Second, the program stated in a comment that g increases on both branches of the tail but asserted the slope of one branch
  only (`mB_T - eB_T`), not `mB_T - lB_T - eB_T`.
- **The change.** Two enclosures of the suffix infimum of g; the cap uses the upper one (`Tsuf_next_up`), the coverage of the
  tail the lower one as before; `assert certified_le(A(0), mB_T - lB_T - eB_T)`; one new line in the output, the largest
  relative difference of the two bounds. The same edits in `tools/verify_assembly_v1.py`, the program of the first version.
- **Size.** The two bounds differ by at most 2.2·10⁻¹⁶ (relative) in mode `table` and 3.5·10⁻¹³ in mode `e1`; the table has
  always been printed with a relative padding of 10⁻¹², so no printed line could change. The slope now asserted is 2.82.
- **Runs repeated, logs replaced.** Both modes on the same block tables (commands in `effective/README.md`, last section);
  `effective/tools/verify/verify4_e1.log` (113 lines) and `verify4_table.log` (158 lines) are now these runs. Against the
  logs of 22 November each has one more line, `# Tsuf at the node ends: upper and lower bound differ by at most 3.427e-13
  (relative)` in mode `e1` and `… 2.220e-16 (relative)` in mode `table`, and differs in nothing else but the run times.
- **Unchanged.** `max over n >= n* … M_n <= [6.045435237 +/- 9.63e-11]` (Theorem E1 does not use the cap), every certificate
  line, `kappa_T`, `Lambda_T`, every `log10 b0 <= …`, and Table 5 of the paper: its entries exceed the corrected bounds by
  3·10⁻⁶ to 4·10⁻⁵ (relative; for μ = 6.045 the bound is 136 358 122 807.3 and the paper prints 1.3636·10¹¹).
- **How it was checked.** A copy of the program with an upper bound in the cap was run before the change (every line of the
  recorded log reproduced). After it, independent programs that read the new logs, among them a recomputation of the whole
  run for Theorem E1.
- **The program of the first version.** The logs of `verify_assembly_v1.py` were not replaced. Run once in both modes, the
  corrected program prints the lines of its last run and the new line (3.501e-14 in mode `e1`, 2.220e-16 in mode `table`).

## 2026-11-24

### effective/ — documents brought up to date for version 5 of the paper

- `effective/README.md`: the paper is version 5, in which the effective version is Section 10 and Appendix B; pointers go
  to files of this repository; the directory of text copies of cited papers, which is not included, is no longer listed.
- `effective/EFFECTIVE.md` and the note `effective_mu_pi.tex`, `effective_mu_pi.pdf`: a status remark of 21 October 2026 was
  removed (in the note: the footnote of the title, the paragraph "Status" and reference [1]). The note has 13 pages as
  before, with every section heading on the same page; no other word changed.

### effective/ — the reproduction runs from the layout of this repository

- **What was wrong.** `effective/README.md`, section "Reproduce", gave the commands for the directory layout in which the
  work was done (the parts `A_sieve/`, `B_recurrence/`, `C_cf/` one level deeper, in a directory `agents/`), and told the
  reader to copy the files into such a layout. `effective/B_recurrence/prove_recurrence.py` read
  `../../tools/recurrence_c_n.txt`, a place that exists in that layout only.
- **The change.** `prove_recurrence.py` reads `../tools/recurrence_c_n.txt` (one line; the label that it prints, and the
  header of `certificate.txt`, still say `../../tools/`, so that the recorded output and the certificate are unchanged).
  With this, every path in the programs of `effective/` leads to a file of the repository. "Reproduce" is rewritten: all
  commands are run inside `effective/` as it is stored.
- **How it was checked.** The six commands of the section other than the Lean build were taken from the README by program
  and run as they stand in a fresh copy of the repository (Apple M1 Max). All end without error. Against the recorded
  files: `explore_D.py` identical apart from run times; the sieve of `A_sieve/` writes the 921 039 rows of the stored table
  exactly (two header lines, with the date and the run time, differ, so the sha256 of the file differs);
  `find_certificate.py` writes a `certificate.txt` identical to the stored one, and all 20 lines of `prove_recurrence.out`
  and all 39 of `alln_bounds.out` are reproduced; `cf_check.py` gives the recorded numbers (K = 25 697 843,
  log₁₀ q_K = 13 245 318.486112), the recorded log having one more line from an option that needs a file not in the
  repository; the assembly reproduces `tools/assemble_final2.log` line for line apart from run times and the path in the
  first line (a warning); `test_lemmaE.py` prints 0 failures on 7 998 denominators, and its last 13 lines are the 13 lines
  of the recorded `tools/test_lemmaE.log` (the script prints two more lines at the top, for n = 1 and n = 2, which the
  recorded log does not contain). The README lists these differences.

### effective/, lean/ — paths and directory names of the development environment removed

- **What was there.** Four files named directories of the machine on which the work was done: `tools/test_lemmaE.py` (the
  directory from which it imports `k2h`), `F_lean_growth/gen/check_faithful.py` (the Lean file it reads),
  `H_lean_main/checks/gen_mainclosed.py` (its own directory, the Lean file it reads and the Lean file it writes), and the
  first line of the log `tools/assemble_final2.log` (a Python warning that prints the path of `assemble.py`). The path of
  the development archive was printed in `effective/README.md` and in one line of the note `effective_mu_pi.tex` (hence
  in its PDF), and the name of its directory stood in front of file names in seven comments or documents, among them the
  module comments of `lean/MuPi/Effective/HataEffective.lean` and `Recurrence.lean`.
- **The change.** The paths in the programs are now relative to the file that contains them, as they already were in
  `tools/lean_ladder/gen_mainclosed2.py`: `test_lemmaE.py` imports from `../../scripts`; `check_faithful.py` reads
  `../../../lean/MuPi/Effective/Recurrence.lean` and `../../tools/recurrence_c_n.txt`; `gen_mainclosed.py`, the generator
  of the first version of `MainClosed.lean`, reads `../../../lean/MuPi/Effective/Main.lean` and writes
  `MainClosed_phase2.lean.txt` next to itself (it used to write `MainClosed.lean` itself, which is now the file written by
  `gen_mainclosed2.py`). In the log, the directory in front of `tools/assemble.py:121` was cut; no other character of the
  log was changed. `effective/README.md` and the note name the archive without its path; `effective_mu_pi.pdf` was built
  again. The two Lean comments give the paths in this repository (`effective/EFFECTIVE.md`,
  `effective/tools/recurrence_c_n.txt`).
- **What it affects.** No computation, no number and no Lean declaration (the difference in `lean/` is two comment lines).
- **How it was checked.** `check_faithful.py` prints `ALL OK` (the four coefficient lists and the certificate in
  `Recurrence.lean`); `gen_mainclosed.py` runs and leaves `MainClosed.lean` unchanged; `test_lemmaE.py` as above. The note:
  13 pages as before, every label on the same page, and its words differ in the one place. Lean: `lake build` completes
  (8504 jobs), `lake env lean Check.lean` prints `[propext, Classical.choice, Quot.sound]` for the three theorems, no
  `sorry`; `lean/BUILD_LOG.txt` has the record.

## 2026-11-22

### effective/ — `tools/verify_assembly.py`: a factor 4 was missing in the tail rates

- **What was wrong.** Function `uniform_rates` returns two rates s₊, s₋ with s₋·n ≤ log D_n^(K) ≤ s₊·n for every n beyond
  the tables. The bound for ψ(4n) entered them as `psi_up` = sup ψ̄(x)/x, the error of ψ per unit of its own argument. Per
  unit of n it is four times as much: ψ(4n) ≤ 4n + ψ̄(4n) and ψ̄(4n)/n = 4·ψ̄(4n)/(4n). (The window terms of the same two
  lines carry their coefficients; for the nodes inside the grid the program evaluates ψ̄ at 4n directly, which is right.)
- **The change.** `psi_up` → `4 * psi_up` and `psi_dn` → `4 * psi_dn` in these two lines; the same in
  `tools/verify_assembly_v1.py`, the program of the first version.
- **Size.** The rates move outward by 3·sup ψ̄(x)/x: 1.3·10⁻⁷ in mode `e1` (tail beyond N_A = 1.2·10¹⁴, where
  sup ψ̄(x)/x = 0.94/√(4.8·10¹⁴) = 4.3·10⁻⁸) and 3.7·10⁻¹¹ in mode `table` (beyond 10³⁰). Before the correction the tail bound
  of the program was tighter than what it had proved by this amount.
- **Runs repeated, logs replaced.** Both modes were run again with the corrected script on the same block tables (commands
  in `effective/README.md`, last section); `effective/tools/verify/verify4_e1.log` and `verify4_table.log` are now these
  runs. The logs `verify4_*_rerun_2026-11-20.log` are from before the correction and have the numbers of the first run of
  22 October. Against them the new logs differ in run times and in:
  - mode `e1`, 3 of 112 lines:
    - `# tail n > N_A: K_T = 4932, s_plus - (4 - varpi_K) = [0.0002332 +/- 1.93e-8], s_minus - (4 - varpi_K) = [-0.0002295 +/- 1.34e-8]`
      → `[0.0002333 +/- 9.48e-9]`, `[-0.0002296 +/- 4.21e-8]`;
    - `log 2b >= Tsuf_(N_A+1) >= [3.38805e+14 +/- 3.70e+8]` → `[3.38805e+14 +/- 4.16e+8]` (the bound itself goes from
      3.3880463·10¹⁴ to 3.3880458·10¹⁴; needed: ≥ log(2·10^122680112076457) = 2.82481·10¹⁴);
    - last node of the grid, `node 8077285, n_lo = 119993703998660, K = 4932, M_node <= 6.0450434` → `6.0450437`. Node values
      change only from n = 1.19991·10¹⁴ on; the last node that can host a b below the formal threshold is node 8059090
      (n ≤ 100 033 005 280 567).
  - mode `table`, 13 of 157 lines:
    - `# tail n > N_A: … s_plus - (4 - varpi_K) = [+/- 1.50e-9], s_minus - (4 - varpi_K) = [+/- 1.50e-9]` → `[+/- 1.53e-9]` twice;
    - node at n = 10³⁷, diagnostic `C - e(n_hi) = -3.716e+26` → `-5.147e+24` (C is the supremum of e beyond the node and comes
      from the tail rate; it moves by 3.7·10⁻¹¹·n and stays below the node's own value; `M_node <= 6.0445882` as before);
    - `s_plus - (4 - varpi_K) = [7.6e-8 +/- 6.77e-10], s_minus - (4 - varpi_K) = [-7.6e-8 +/- 6.81e-10]` → radii `6.66e-10`, `6.62e-10`;
    - `kappa_T = [6.04458858 +/- 3.08e-9]` → `[6.04458858 +/- 2.87e-9]`;
    - the nine lines `mu = …: log10 b0 <= …;  tail: log b_T = [… +/- …] <= Tsuf - log2: True`: only the radius of `log b_T`
      (in the line for μ = 6.044595 the midpoint is printed with one more digit, `2.22e+36` → `2.219e+36`).
- **Unchanged.** `max over n >= n* … M_n <= [6.045435237 +/- 9.63e-11]` (block [42 140 967, 42 141 008], K = 3245),
  `certified max M_n <= 6.0455: True`, `certified Tsuf >= log 2B_L: True`, `certified kappa_T <= 6.0445887: True`,
  `Lambda_T = [1.4246395e+31 +/- 3.03e+23]`, every `log10 b0 <= …` and every node value that the paper quotes.
- **Paper.** No number changes. Its own tail constants (Appendix B.5: s₊ = (4−ϖ) + 9.38·10⁻⁸, s₋ = (4−ϖ) − 6.72·10⁻⁸,
  κ = 6.044588604…) already have the factor 4; "log 2b ≥ 3.388·10¹⁴" and "κ_T = 6.04458858 ± 4·10⁻⁹" hold as printed.
- **Lean.** Not affected: no Lean file uses the program or its output, and the formal bound has the factor
  (`Ubound` in `lean/MuPi/Effective/MultBounds.lean`: `… + 0.94 * √(4 * n) + 1e-7 * (4 * n) + …`).
- **How it was found and checked.** Found by recomputing the whole run for Theorem E1 with independent code (tail offsets
  +0.00023331 and −0.00022964). Checked by a patched copy of the program run in both modes before the change (same logs as
  the final runs, line for line) and by independent programs that read the new logs.
- **The program of the first version.** The logs of `verify_assembly_v1.py` in `effective/tools/verify/` (`verify_e1.log`,
  `verify_table.log`, 21 October, the superseded bound 6.0482) were not replaced. The corrected script was run once in both
  modes to see the effect. Mode `e1`, 16 of 60 lines: the tail offsets `[0.001752 +/- 8.25e-8]`, `[-0.001715 +/- 3.92e-7]`
  become `[0.001756 +/- 1.53e-7]`, `[-0.001719 +/- 4.62e-7]` (4.1·10⁻⁶ outward, tail beyond 1.2·10¹¹),
  `Tsuf_(N_A+1) >= [3.38233e+11 …]` becomes `[3.38231e+11 …]`, and the fourteen lines of the b₀ list, which in this mode are
  read off the last nodes of the grid, change slightly (`log10 b0 <= 1.46893e+11` becomes `1.46892e+11`; the values of those
  nodes rise by 7·10⁻⁶, for example node 939266 from 6.0500122 to 6.0500195). Mode `table`, 15 of 146 lines: radii and the
  same diagnostic as above. Unchanged in both: `max … M_n <= [6.048178983 +/- 5.68e-11]`,
  `certified max M_n <= 6.0482: True`, `certified Tsuf >= log 2B_L: True`, `certified kappa_T <= 6.0445887: True` and every
  `log10 b0` of mode `table`.

### effective/ — `EFFECTIVE.md` §9, "What would move it further": two estimates corrected

- "doubling the continued fraction … → ≈ 6.0451; 10⁹ bits (33 GB) → ≈ 6.0450" now reads ≈ 6.0453 and ≈ 6.0452 (marked in the
  text). With the block tables as they are, the maximum of M_n over n ≥ n\* is 6.045274 for n\* = 63 817 167 (block
  [94 628 809, 94 628 903]) and 6.045188 for n\* = 1.23·10⁸ (node at n = 147 836 923). The old 6.0451 agrees with the
  figure for exact values of log D_n (6.045148), not with the block bounds that the certificate uses.
- Checked in several ways, among them `verify_assembly.py` with `--logqk` doubled (certified [6.045274215 ± 3.02·10⁻¹⁰]).
- Still as written on the same line, and not right: "6.0446 for ALL b is out of reach (n\* ≈ 10¹⁰ would be needed)". By
  Appendix B.5 of the paper it would need the continued fraction up to denominators of size 10^(4·10¹⁸).

## 2026-11-20

### effective/ — `tools/verify_assembly.py`: two labels of the logs were wrong

- The line `block region: max M_node (n >= n*) = 6.0458422 …` runs over all blocks, including those wholly below n\*, where
  the node bound is not restricted to n ≥ n\*; it now begins `block region, all blocks (blocks wholly below n* included, not
  restricted to n >= n*): max M_node = …`. The heading of the per-decade list was reworded in the same sense. In mode
  `table` the tail rates are printed relative to 4 − ϖ_K and are now labelled `(4 - varpi_K)` (was `(4 - varpi)`).
- No number changed: both modes were run again (`effective/tools/verify/verify4_*_rerun_2026-11-20.log`), identical to the
  first run apart from run times and these labels. Details: `effective/README.md`, last section.
