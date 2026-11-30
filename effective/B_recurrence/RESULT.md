# RESULT — A-R680 lane B: P-recurrence of c_n (PROVED) and rigorous enclosures of log c_n, n ≤ 10⁷

**Status: PROVED** (creative-telescoping certificate, verified symbolically; `prove_recurrence.py` ends with `PASS`).
Enclosures: n ≤ **10⁷** in arb at 128 bits, max relative radius of the c_n balls **< 2⁻¹⁰¹ = 3.944·10⁻³¹**.
Extra (§7): **for every n ≥ 1, r n − ½ log n − 1.6385800231 ≤ log c_n ≤ r n − ½ log n − 1.6297708725** (rigorous;
r = log λ₃). This is an explicit lower bound for all n with no loss in the rate.

Notation: c_n = [z^{4n}] N(z)^n (z²−2)^{−4n} = constant term of f(z)^n at z = 0, f = N/(z⁴(z²−2)⁴),
N = ((z−1)(z−2))⁵(z²−2z+2)³; c_0 = 1, c_1 = 7345, c_2 = 197269821, c_3 = 6099036995857 (all c_n, n ≤ 310, are integers).

## 1. The recurrence (factored)

P_0(n) c_n + P_1(n) c_{n+1} + P_2(n) c_{n+2} + P_3(n) c_{n+3} = 0 for **every integer n ≥ 0**, with P_i exactly the polynomials
of `../../tools/recurrence_c_n.txt` (re-read and compared by `prove_recurrence.py`):

```
P_0 = -15 (n+1)(n+2)(3n+1)(3n+2)(5n+1)(5n+2)(5n+3)(5n+4) · A(n)
P_1 = -12 (n+2)(4n+1)(4n+3) · B_12(n)
P_2 = -16 (4n+1)(4n+3)(4n+5)(4n+7) · B_11(n)
P_3 = 128 (n+3)(2n+5)(4n+1)(4n+3)(4n+5)(4n+7)(4n+9)(4n+11) · A(n−1)
A(n)   = 9856486767n^7 + 144419781611n^6 + 897166680905n^5 + 3062628540919n^4 + 6204060236692n^3
         + 7458042028998n^2 + 4926913622604n + 1380146100480            (apparent singularity: P_3 carries A(n−1))
B_12(n) = 5930510096889162n^12 + 107652146057508213n^11 + 872731657553086962n^10 + 4172724142570401377n^9
         + 13085934935869004186n^8 + 28314001179985894619n^7 + 43269586712957587166n^6 + 46975673182804619411n^5
         + 35893832748270424412n^4 + 18792880874596898268n^3 + 6390480013601961072n^2 + 1266034426528895712n
         + 110468970597363840
B_11(n) = 95406977444181171n^11 + 1684148527871540056n^10 + 13161672564393638333n^9 + 59980434220206167202n^8
         + 176674194182704001337n^7 + 352209020386989389676n^6 + 483452598814697074875n^5 + 455452103509601797298n^4
         + 287692817757832739452n^3 + 115741210222125661608n^2 + 26650883189995870752n + 2659016943400299840
```

* **Signs.** Every coefficient of P_0, P_1, P_2 is negative and every coefficient of P_3 is positive (checked in
  `prove_recurrence.py` [2]; all real roots of all four P_i are < −0.2). Hence for n ≥ 0: P_0, P_1, P_2 < 0 < P_3, and
  c_{n+3} = (|P_0(n)| c_n + |P_1(n)| c_{n+1} + |P_2(n)| c_{n+2}) / P_3(n) is a recursion with **positive** coefficients
  (so c_n > 0 and c_n increasing follow again, and ball radii propagate like the solution itself).
* **Characteristic polynomial.** The leading coefficients are 9856486767 × (−84375, −115523712, −39647694848, 2²⁰), i.e.
  9856486767·(2²⁰λ³ − 39647694848λ² − 115523712λ − 3³5⁵): the dominant root is λ₃, r = log λ₃.

## 2. The certificate (`certificate.txt`)

Identity in ℚ(n)(z), with n a symbol:

  Σ_{i=0}^{3} P_i(n) f(z)^i / z  =  ∂_z R(n,z) + n R(n,z) f′(z)/f(z),
  **R(n,z) = (z−1)(z−2)(z²−2z+2) · T(n,z) / (z¹² (z²−2)¹¹)**,  T ∈ ℤ[n,z], deg_z T = 42, deg_n T = 14, coefficients ≤ 116 bits,
  and **DELTA(n) = 1** (no denominator in n at all).

File format: lines `a 12`, `b 11`, `PREFACTOR (z-1)*(z-2)*(z**2-2*z+2)`, `dS 42`, `DELTA 1`, then `T j : c_0 … c_14` =
integer coefficients (low degree first) of T_j(n), T = Σ_j T_j(n) z^j.

**Ansatz correction.** The brief's ansatz R = N(z)·S/(z^a(z²−2)^b) cannot work: a 5-fold zero of R at z = 1 forces
R′ + nRf′/f to vanish at z = 1, while the left side equals P_0(n) ≠ 0 there (f(1) = 0). Local analysis at a root α of N
(multiplicity m_α): R must be regular with a simple zero, (1 + n m_α)R′(α) = P_0(n)/α — hence the radical rad N =
(z−1)(z−2)(z²−2z+2) as prefactor (the factors 5n+1, 3n+1 of P_0 absorb the would-be denominators, so DELTA = 1).
Pole orders are forced: a = 12 (left side has a pole of order 13 at 0), b = 11 (order 12 at ±√2), deg R = 12 at ∞
(left side ~ z¹¹) ⇒ deg S = 42. Found by `find_certificate.py` (0.2 s): 49 equations × 43 unknowns over ℚ at integer n₀
(consistent, unique: rank M = rank [M|rhs] = 43 at n₀ = 1, 7, 31), Cramer on a fixed 43-row subset, interpolation in n
(64 points, 6 check points), gcd removal.

**Proof of the recurrence from the identity.** Fix an integer n ≥ 0 (DELTA = 1, so no n is excluded) and multiply the
identity by f^n: Σ_i P_i(n) f^{n+i}/z = d/dz(R(n,z) f(z)^n), because d/dz(R f^n) = (R′ + nRf′/f) f^n. Both sides are
rational in z; compare the coefficients of z^{−1} of the Laurent expansions at z = 0. The right side has none (derivative
of a Laurent series); the left side gives Σ_i P_i(n)[z⁰]f^{n+i} = Σ_i P_i(n) c_{n+i}. ∎

## 3. Verification status — `prove_recurrence.py` → **PASS** (full output: `prove_recurrence.out`, 27 s)

* [1a] sympy, literal definitions (f, R from the file, sympy's own ∂_z): `cancel(Σ P_i f^i/z − (R′ + nRf′/f)) == 0` (24 s).
* [1b] independent python-flint check: the identity cleared of denominators (degree ≤ 15 in n, coefficients in ℤ[z])
  holds exactly in ℤ[z] at n = 0..40 (41 > 15 points ⇒ identically in n).
* DELTA = 1 (nonzero constant); signs of the P_i (above); P_i equal to `../../tools/recurrence_c_n.txt`.
* [3] Task 1: the recurrence holds for the exact c_n (power series, `common.exact_c`) at n = 0..300 (also checked 0..307).
* Negative control: replacing T by T + 1 makes [1a] and [1b] both FAIL.

## 4. Rigorous enclosures — `enclosures.py` (full output: `enclosures_1e7.out`)

* Forward recursion from the exact c_1, c_2, c_3; Q_i(n) = −P_i(n), P_3(n) evaluated exactly as integers; arb, 128 bits.
  Every ball provably contains c_n. log of the ball → endpoints (arb lower/upper) → float64 → one ulp outward (np.nextafter).
* **Files: `logc_lo_1e7.npy`, `logc_hi_1e7.npy` — float64, length 10⁷ + 1, INDEX = n:** lo[n] ≤ log c_n ≤ hi[n] for
  1 ≤ n ≤ 10⁷; entry 0 is log c_0 = 0 (lo[0] = hi[0] = 0.0). Check: lo[1] = hi[1] ≈ 8.9017750 = log 7345.
* Max relative radius of the c_n balls < 2⁻¹⁰¹ = 3.944·10⁻³¹ (min `rel_accuracy_bits` = 101); max radius of the
  log c_n balls 5.242·10⁻³¹. The float64 arrays are limited by double rounding only: max(hi − lo) = 2.98·10⁻⁸ absolute
  (2 ulp at 10⁸), max relative width 4.4·10⁻¹⁶. For more digits at the decades use `checkpoints_1e7.txt` (exact
  mid/rad mantissa–exponent pairs of the balls of c_m, m = 10, …, 10⁷, and of c_{10⁷−2}, c_{10⁷−1}, c_{10⁷} to restart).
* Checks: for n ≤ 300 every ball contains the exact c_n and lo[n] < log c_n < hi[n] (arb comparisons at 256 bits);
  lo[n+1] − hi[n] ≥ 10.198 for all n; on 10⁶ random pairs lo[a+b] > hi[a] + hi[b] (consistent with c_{m+n} ≥ c_m c_n).
* Run time: 10⁵ test 2.4 s; 10⁷ run 28 s (recursion 25.8 s). No background process.
* r = log λ₃ rigorously (exact-rational bisection of the cubic, 160 steps): r ∈ [10.5403551116962447518012441881 ± 1.1·10⁻²⁹].

## 5. Table: r·m − log c_m (rigorous, outward-rounded decimals)

| m    | r·m − log c_m ∈                                   | (r·m − log c_m) − ½ log m ∈        |
|------|---------------------------------------------------|------------------------------------|
| 10   | [2.7819087743585665731390, 2.7819087743585665731391] | [1.630616227861, 1.630616227862] |
| 10²  | [3.9324404491392805439623, 3.9324404491392805439624] | [1.629855356145, 1.629855356146] |
| 10³  | [5.0836570484291541251194, 5.0836570484291541251195] | [1.629779408938, 1.629779408939] |
| 10⁴  | [6.2349420013727452288291, 6.2349420013727452288292] | [1.629771815384, 1.629771815385] |
| 10⁵  | [7.3862337885258652823044, 7.3862337885258652823045] | [1.629771056040, 1.629771056041] |
| 10⁶  | [8.5375262590886120168781, 8.5375262590886120168782] | [1.629770980106, 1.629770980107] |
| 10⁷  | [9.6888187979922083896253, 9.6888187979922083896254] | [1.629770972513, 1.629770972514] |

As expected, r·m − log c_m = ½ log m + 1.6297709717… + 0.00844…/m + … (the 1/m tail is visible: the last column drops by
7.6·10⁻⁴, 7.6·10⁻⁵, … per decade).

## 6. Rigorous enclosures of log c_m, m = 10⁶ and 10⁷

* log c_{10⁶}  ∈ [10540346.5741699856631892273099, 10540346.5741699856631892273100]  (≈ 10540346.574169985663189227310, 20 digits: 10540346.574169985663)
* log c_{10⁷}  ∈ [105403541.4281436495258040522557, 105403541.4281436495258040522558] (≈ 105403541.42814364952580405226, 20 digits: 105403541.42814364953)

## 7. Extra (beyond the brief): explicit two-sided bounds of c_n for EVERY n ≥ 1 — `alln_bounds.py`

(Output `alln_bounds.out`, constants `alln_bounds.txt`; 28 s.) This answers the context's "the proof needs an explicit
LOWER bound for c_n for every n" directly. It loses nothing in the rate, unlike supermultiplicativity from c_m, which loses
(½ log m + 1.63)/m.

**Theorem B.** For every integer n ≥ 1, with r = log λ₃ exactly:

  **r n − ½ log n − 1.6385800231 ≤ log c_n ≤ r n − ½ log n − 1.6297708725**,

i.e. 0.19425568·λ₃ⁿ/√n ≤ c_n ≤ 0.19597448·λ₃ⁿ/√n. The lower constant is attained at n = 1 (r − log 7345). For n ≥ 10⁷
the lower constant improves to 1.6297711476. The constants are rounded outward to 10 decimals.

*Proof.*
1. **Ratio recursion.** The ratios ρ_k = c_{k+1}/c_k satisfy ρ_{k+2} = F(k; ρ_k, ρ_{k+1}), where
   F(k;x,y) = q_2 + q_1/y + q_0/(xy) and q_i = −P_i/P_3 > 0. F is decreasing in x and in y.
2. **Band.** Let L_k = λ₃(1 − 1/(2k) − 1/k²) and U_k = λ₃(1 − 1/(2k) + 1/k²).
3. **Step inequalities.** The two inequalities are
   (I) F(k;U_k,U_{k+1}) ≥ L_{k+2} and
   (II) F(k;L_k,L_{k+1}) ≤ U_{k+2}.
   Multiply each by the positive factor P_3·x·y·k²(k+1)²(k+2)². This gives polynomial inequalities Φ(k) ≥ 0 of degree 21.
   Their coefficients lie in ℚ(λ₃). The cubic is irreducible, so a zero coefficient is detected exactly. The sign of a
   nonzero coefficient is certified in arb at 2000 bits.
4. **Positivity.** After the shift k = k₀ + t, every coefficient of Φ is 0 or > 0, for both k₀ = 3 and k₀ = 10⁷ − 2. The
   top two coefficients vanish identically, as they must: they correspond to the characteristic equation at λ₃ and to the
   exponent −½.
5. **Base case.** ρ_3 and ρ_4 lie in the band; they come from the exact c_3, c_4, c_5. So do ρ_{10⁷−2} and ρ_{10⁷−1}, from
   the checkpoint balls. Measured k²(ρ_k/λ₃ − 1 + 1/(2k)) rises from 0.2998 (k = 3) to 0.38344 (k = 10⁷), well inside ±1.
   Hence ρ_k ∈ [L_k, U_k] for **all k ≥ 3**.
6. **Summation.** Use log(1−x) ≥ −x − x² for 0 ≤ x ≤ ½, log(1−y) ≤ −y, log(n/N) ≤ Σ_{k=N}^{n−1} 1/k ≤ log((n−1)/(N−1))
   and Σ_{k≥N} 1/k² ≤ 1/(N−1). For n ≥ N this gives rn − ½log n − K_lo(N) ≤ log c_n ≤ rn − ½log n − K_hi(N), where
   - K_lo(N) = rN − ½log N − log c_N + (3/2 + (½+1/N)²)/(N−1),
   - K_hi(N) = rN − ½log N − log c_N − 1/(N−1).
7. **Constants.** Take N = 10⁷ (the ball of c_{10⁷}). For every n < N, take n r − ½ log n − lo[n] or hi[n] from the
   arrays, checked in arb. ∎

Variants and checks:
* **Part C, elementary and Lean-friendly.** The band is started at k = 3 and the summation at N = 300 (exact c_300), with
  exact c_n for n < 300. This gives the same lower constant 1.6385800231 and an upper constant of 1.6264546152, with no
  10⁷ computation. All it needs is the certificate, two polynomial-positivity facts with coefficients in ℚ(λ₃), and
  exact c_n for n ≤ 300.
* **Part A.** The same argument with dyadic Λ_lo < λ₃ < Λ_hi (gap 1.3·10⁻⁴⁹) and rational coefficients gives identical
  constants.
* **Sanity check.** The recursion was restarted from the checkpoint balls for 10⁶ more steps. The bounds hold at every
  n ∈ (10⁷, 1.1·10⁷].

## 8. Files (all in this directory)

`common.py` (definitions, exact c_n), `find_certificate.py` (search), `certificate.txt`, `prove_recurrence.py` + `.out`
(PASS), `enclosures.py` + `enclosures_1e7.out`, `logc_lo_1e7.npy`, `logc_hi_1e7.npy`, `checkpoints_1e7.txt`,
`alln_bounds.py` + `.out` + `.txt` (extra), `LOG.md`.
Reproduce: `python3 find_certificate.py && python3 prove_recurrence.py && python3 enclosures.py && python3 alln_bounds.py`
(about 1.5 min in total).

*Corrected on 27 November 2026 (found by the checks before submission; nothing computed changes):* P_3 carries A(n−1), not
A(n+1), as `../tools/recurrence_c_n.txt` and the paper have it; and the inequality log(1−x) ≥ −x − x² is stated for
0 ≤ x ≤ ½ (it fails above x ≈ 0.684; the proof uses it for x ≤ 0.002 only). The same range in the docstring of `alln_bounds.py`.
