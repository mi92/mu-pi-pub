# Scripts that recompute the numbers of the paper

All scripts are run from the repository root with Python >= 3.12 and the packages of `../requirements.txt`
(exact rational arithmetic throughout, the library FLINT for polynomial arithmetic, mpmath for the constants).
`zsh verify_k2h.sh` runs the main checks in one go (about a minute); a recorded run is in `../verify_k2h.log`.

The scripts were written for versions 3 and 4 of the paper. The numbers of Sections 1–9 and 12 and of Appendix A of
version 5 (`../K2H_paper_v5.pdf`) are among those they check. The numbers of Section 10 and Appendix B (the effective
version) come from the programs and recorded runs in `../effective/`.

| file | what it computes | paper (version 5) |
|---|---|---|
| `paper_v3_numbers.py` | recomputes every number printed in version 3 of the paper, independently of the programs that produced them; prints PASS/FAIL per number and exits non-zero on a mismatch; also compares the Bernstein certificates with `lean/MuPi/K2H/ContourCert.lean` | §1–§9, §11.4, §12, App. A |
| `paper_v4_new_numbers.py` | the numbers added in version 4 (its Figure 2, Section 1.3, Remark 1.7, Appendix A.1). Version 5 keeps those of Section 1.3 (now §1.2), of Remark 1.7 (now §12) and the second example of Appendix A.1 (now in §4.2) | §1.2, §4.2, §12 |
| `k2h_identities.py` | symbolic check (sympy) of the change-of-variable identities (`z -> 2/z`, the coordinates `W`, `Y`, `w`, the critical cubic) | §3, §5.4 |
| `k2h_constants.py` | the constants `r`, `s`, `C` and the bound `1+(r+C)/(s-C)` for any triple `(e1,e2,d)`, 40 digits | §9, §12 |
| `k2h_small.py` | the exact forms `J_n = u_n + v_n pi` for small `n` by the recursion in `W`, `Y` | §4, Example 1.6 |
| `k2h_quad.py` | numerical quadrature of the integral against the exact forms | §11.4 |
| `k2h_wframe.py` | independent exact evaluation in the coordinate `w` over `Q(sqrt 2)` | §5.4, §11.4 |
| `k2h_rulecheck.py` | integrality of `D_n u_n`, `D_n v_n` with `D_n = lcm(1..4n)/Phi_n`, and the removable-prime rule, over a range of `n` | §5, Theorem 1.5(b) |
| `k2h_certify.py` | `twoadic`: the inequalities of the 2-adic lemma term by term; `contour`: interval-arithmetic bound of `log|f|` on the polygon | §5.4, §7 |
| `k2h_contour_cert.py`, `k2h_contour_cert423.py` | rigorous interval-arithmetic certificate `log|f| <= -s + tol` on the polygon, for `(5,3,4)` and `(4,2,3)` | §7 |
| `k2h_lean_blueprint_check.py` | the explicit `w`-decomposition that the Lean proof of the 2-adic part formalises, with the 2-adic levels, for `n <= N` | §5.4, §11.4 |
| `k2h_delta.py` | sizes of the exact integer forms: `log|v_n|/n`, `-log|J_n|/n`, `log D_n/n` (Table 7 of version 4, which version 5 does not have) | §6–§8 |
| `lean_contour_gen.py` | the generator of `lean/MuPi/K2H/ContourCert.lean` (Bernstein certificates in exact rational arithmetic) | §7, App. A.4 |
| `k2h.py`, `gen2.py`, `k2h_rule.py`, `k2h_scan.py` | library code used by the scripts above (partial fractions over `Q(i)`, the removable-prime rule) | |

Section, statement and table numbers in the PASS lines of the scripts are those of version 4 of the paper
([`K2H_paper_v4.pdf` at commit `f4097f4`](https://github.com/mi92/mu-pi-pub/blob/f4097f4/K2H_paper_v4.pdf)), and some of these
lines concern passages that version 5 no longer has (Figure 2, Table 7, Appendices B–D of version 4, and the comparison of
the last two improvements of the bound in the introduction, whose ratio 787.5 is tested as "about 800").
