import MuPi.Effective.Recurrence

/-!
# An explicit lower bound for `c_n`, every `n` (round A-R680, lane F; lane B's THEOREM C)

Main statements: `PiMeasure.Effective.cPS_lower`: for every `n ≥ 3`,
`exp (r_lo · n - (log n)/2 - 3) ≤ c_n`, with `r_lo = log Λ_lo`, `Λ_lo = 41573624476644955 / 2^40`;
`cPS_lower_all`: the same for every `n : ℕ` (`n = 0, 1, 2` numerically; `log 0 = 0` in Mathlib).
`Λ_lo` is the lower end of the dyadic bracket `[Λ_lo, Λ_hi]`, `Λ_hi = Λ_lo + 2^{-40}`, of the
dominant root `λ₃ = 37810.99119…` of the characteristic polynomial `cub` (`cub_LamLo`, `cub_LamHi`,
`exists_root`), and `log Λ_hi - log Λ_lo < 10^{-16}` (`log_LamHi_sub_log_LamLo`): `r_lo` is within
`10^{-16}` of `r = log λ₃`.

## Route (lane B, `alln_bounds.py` Part C, with a dyadic bracket in place of `λ₃`)

1. *Signs*: `P₀, P₁, P₂ ≤ 0 < P₃` on `[0, ∞)` (every coefficient; kernel check).
2. *Band*: `L_k c_k ≤ c_{k+1} ≤ U_k c_k` for every `k ≥ 3` (`band`), where
   `L_k = Λ_lo (1 - 1/(2k) - 1/k²)`, `U_k = Λ_hi (1 - 1/(2k) + 1/k²)`; two-step induction from the
   exact `c_3, c_4, c_5`. The step is the recurrence `cPS_rec` plus
   (I)  `P₃ L_{k+2} U_k U_{k+1} ≤ Q₀ + Q₁ U_k + Q₂ U_k U_{k+1}`,
   (II) `Q₀ + Q₁ L_k + Q₂ L_k L_{k+1} ≤ P₃ U_{k+2} L_k L_{k+1}`   (`Q_i = -P_i`),
   which multiplied by `2^{123} k²(k+1)²(k+2)²` read `Φ_I(k) ≥ 0`, `Φ_II(k) ≥ 0`, `Φ ∈ ℤ[k]` of
   degree 21; every coefficient of `Φ(3 + t)` is `≥ 0` (`PhiI_shift`, `PhiII_shift`, kernel checks).
3. *Summation*: `F n = log c_n - n log Λ_lo + (log n)/2` satisfies `F (n+1) - F n ≥ 2/n - 2/(n-1)`
   (from `log x ≥ 1 - 1/x` twice), hence `F n ≥ F 3 - 1 + 2/(n-1) > F 3 - 1 ≥ -3`.
-/

namespace PiMeasure.Effective

/-! ## The dyadic bracket of `λ₃` -/

/-- `Λ_lo = ⌊λ₃ · 2^40⌋ / 2^40`. -/
def LamLo : ℚ := 41573624476644955 / 2 ^ 40

/-- `Λ_hi = Λ_lo + 2^{-40}`. -/
def LamHi : ℚ := 41573624476644956 / 2 ^ 40

/-- The characteristic polynomial of the recurrence: the leading coefficients of `P₀, …, P₃` are
`9856486767 · (-3³5⁵, -115523712, -39647694848, 2^20)`. -/
def cub (x : ℚ) : ℚ := 2 ^ 20 * x ^ 3 - 39647694848 * x ^ 2 - 115523712 * x - 84375

/-- `cub` is the characteristic polynomial: `P₀, …, P₃` have degree 15 with leading coefficients
`9856486767 · (-3³5⁵, -115523712, -39647694848, 2^20)` (kernel check on the coefficient lists). -/
theorem lead_coeffs : P0l.length = 16 ∧ P1l.length = 16 ∧ P2l.length = 16 ∧ P3l.length = 16 ∧
    P0l.getLast? = some (-9856486767 * 84375) ∧ P1l.getLast? = some (-9856486767 * 115523712) ∧
    P2l.getLast? = some (-9856486767 * 39647694848) ∧
    P3l.getLast? = some (9856486767 * 2 ^ 20) := by
  decide +kernel

theorem cub_LamLo : cub LamLo < 0 := by norm_num [cub, LamLo]

theorem cub_LamHi : 0 < cub LamHi := by norm_num [cub, LamHi]

theorem LamHi_sub_LamLo : LamHi - LamLo = 1 / 2 ^ 40 := by norm_num [LamHi, LamLo]

theorem LamLo_pos : 0 < LamLo := by norm_num [LamLo]

theorem LamHi_pos : 0 < LamHi := by norm_num [LamHi]

/-- The bracket contains a root of the characteristic polynomial. -/
theorem exists_root : ∃ lam : ℝ, (LamLo : ℝ) < lam ∧ lam < LamHi ∧
    2 ^ 20 * lam ^ 3 - 39647694848 * lam ^ 2 - 115523712 * lam - 84375 = 0 := by
  set f : ℝ → ℝ := fun x => 2 ^ 20 * x ^ 3 - 39647694848 * x ^ 2 - 115523712 * x - 84375 with hf
  have hc : ContinuousOn f (Set.Icc (LamLo : ℝ) LamHi) := by
    rw [hf]
    fun_prop
  have hle : (LamLo : ℝ) ≤ LamHi := by exact_mod_cast (by norm_num [LamLo, LamHi] : LamLo ≤ LamHi)
  have h1 : f LamLo < 0 := by
    have := cub_LamLo
    rw [hf]
    simp only
    have e : ((cub LamLo : ℚ) : ℝ) = 2 ^ 20 * (LamLo : ℝ) ^ 3 - 39647694848 * (LamLo : ℝ) ^ 2
        - 115523712 * (LamLo : ℝ) - 84375 := by
      rw [cub]
      push_cast
      ring
    rw [← e]
    exact_mod_cast this
  have h2 : 0 < f LamHi := by
    have := cub_LamHi
    rw [hf]
    simp only
    have e : ((cub LamHi : ℚ) : ℝ) = 2 ^ 20 * (LamHi : ℝ) ^ 3 - 39647694848 * (LamHi : ℝ) ^ 2
        - 115523712 * (LamHi : ℝ) - 84375 := by
      rw [cub]
      push_cast
      ring
    rw [← e]
    exact_mod_cast this
  obtain ⟨c, hc', hfc⟩ := intermediate_value_Ioo hle hc ⟨h1, h2⟩
  exact ⟨c, hc'.1, hc'.2, hfc⟩

/-- `log Λ_hi - log Λ_lo < 10^{-16}`. -/
theorem log_LamHi_sub_log_LamLo : Real.log (LamHi : ℝ) - Real.log (LamLo : ℝ) < 1 / 10 ^ 16 := by
  have hlo : (0 : ℝ) < LamLo := by exact_mod_cast LamLo_pos
  have hhi : (0 : ℝ) < LamHi := by exact_mod_cast LamHi_pos
  rw [← Real.log_div hhi.ne' hlo.ne']
  have h := Real.log_le_sub_one_of_pos (div_pos hhi hlo)
  have h2 : (LamHi : ℝ) / LamLo - 1 < 1 / 10 ^ 16 := by
    have : ((LamHi / LamLo - 1 : ℚ) : ℝ) < ((1 / 10 ^ 16 : ℚ) : ℝ) := by
      exact_mod_cast (by norm_num [LamHi, LamLo] : LamHi / LamLo - 1 < 1 / 10 ^ 16)
    push_cast at this
    exact this
  linarith

/-! ## Signs of the coefficients -/

theorem negP0_nonneg {x : ℚ} (hx : 0 ≤ x) : 0 ≤ -ev P0l x := by
  have h := ev_nonneg_of_allNonneg (p := psmul (-1) P0l) (by decide +kernel) hx
  rw [ev_psmul] at h
  push_cast at h
  linarith

theorem negP1_nonneg {x : ℚ} (hx : 0 ≤ x) : 0 ≤ -ev P1l x := by
  have h := ev_nonneg_of_allNonneg (p := psmul (-1) P1l) (by decide +kernel) hx
  rw [ev_psmul] at h
  push_cast at h
  linarith

theorem negP2_nonneg {x : ℚ} (hx : 0 ≤ x) : 0 ≤ -ev P2l x := by
  have h := ev_nonneg_of_allNonneg (p := psmul (-1) P2l) (by decide +kernel) hx
  rw [ev_psmul] at h
  push_cast at h
  linarith

theorem P3_pos {x : ℚ} (hx : 0 ≤ x) : 0 < ev P3l x := by
  have h := ev_nonneg_of_allNonneg (p := padd P3l [-1]) (by decide +kernel) hx
  rw [ev_padd] at h
  simp only [ev_cons, ev_nil, mul_zero, add_zero] at h
  push_cast at h
  linarith

/-! ## The band -/

/-- Lower band `L_k = Λ_lo (1 - 1/(2k) - 1/k²)`. -/
def Lb (k : ℕ) : ℚ := LamLo * (1 - 1 / (2 * (k : ℚ)) - 1 / (k : ℚ) ^ 2)

/-- Upper band `U_k = Λ_hi (1 - 1/(2k) + 1/k²)`. -/
def Ub (k : ℕ) : ℚ := LamHi * (1 - 1 / (2 * (k : ℚ)) + 1 / (k : ℚ) ^ 2)

theorem band_factor_pos {x : ℚ} (hx : 3 ≤ x) : 0 < 1 - 1 / (2 * x) - 1 / x ^ 2 := by
  have h1 : 1 / (2 * x) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h2 : 1 / x ^ 2 ≤ 1 / 9 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

theorem Lb_pos {k : ℕ} (hk : 3 ≤ k) : 0 < Lb k :=
  mul_pos LamLo_pos (band_factor_pos (by exact_mod_cast hk))

theorem Ub_pos {k : ℕ} (hk : 3 ≤ k) : 0 < Ub k := by
  have h := band_factor_pos (x := (k : ℚ)) (by exact_mod_cast hk)
  have h3 : (0 : ℚ) ≤ 1 / (k : ℚ) ^ 2 := by positivity
  exact mul_pos LamHi_pos (by linarith)

/-! ### The cleared step inequalities `Φ_I`, `Φ_II` -/

/-- `k²`. -/
def sq0 : List ℤ := [0, 0, 1]
/-- `(k+1)²`. -/
def sq1 : List ℤ := [1, 2, 1]
/-- `(k+2)²`. -/
def sq2 : List ℤ := [4, 4, 1]
/-- `2k² U_k / Λ_hi = 2k² - k + 2`. -/
def uu0 : List ℤ := [2, -1, 2]
/-- `2(k+1)² - (k+1) + 2`. -/
def uu1 : List ℤ := [3, 3, 2]
/-- `2(k+2)² - (k+2) + 2`. -/
def uu2 : List ℤ := [8, 7, 2]
/-- `2k² L_k / Λ_lo = 2k² - k - 2`. -/
def ll0 : List ℤ := [-2, -1, 2]
/-- `2(k+1)² - (k+1) - 2`. -/
def ll1 : List ℤ := [-1, 3, 2]
/-- `2(k+2)² - (k+2) - 2`. -/
def ll2 : List ℤ := [4, 7, 2]

/-- `Φ_I = 2^{123} k²(k+1)²(k+2)² · [Q₀ + Q₁ U_k + Q₂ U_k U_{k+1} - P₃ L_{k+2} U_k U_{k+1}]`,
with `Λ_lo = a/2^40`, `Λ_hi = (a+1)/2^40`, `a = 41573624476644955`. -/
def PhiIl : List ℤ :=
  padd (psmul 10633823966279326983230456482242756608
      (pmul sq0 (pmul sq1 (pmul sq2 (psmul (-1) P0l)))))
    (padd (psmul 201037712179115249224574925743862289793024
        (pmul uu0 (pmul sq1 (pmul sq2 (psmul (-1) P1l)))))
      (padd (psmul 3800717582534329949286903505835562438515228672
          (pmul uu0 (pmul uu1 (pmul sq2 (psmul (-1) P2l)))))
        (psmul (-71854449523954854839019971727292560115387973832880)
          (pmul uu0 (pmul uu1 (pmul ll2 P3l))))))

/-- `Φ_II = 2^{123} k²(k+1)²(k+2)² · [P₃ U_{k+2} L_k L_{k+1} - Q₀ - Q₁ L_k - Q₂ L_k L_{k+1}]`. -/
def PhiIIl : List ℤ :=
  padd (psmul 71854449523954853110653719602200010017510370235900
      (pmul ll0 (pmul ll1 (pmul uu2 P3l))))
    (padd (psmul 3800717582534329766444169422379357970418892800
        (pmul ll0 (pmul ll1 (pmul sq2 P2l))))
      (padd (psmul 201037712179115244388871647285345590968320
          (pmul ll0 (pmul sq1 (pmul sq2 P1l))))
        (psmul 10633823966279326983230456482242756608
          (pmul sq0 (pmul sq1 (pmul sq2 P0l))))))

/-- Every coefficient of `Φ_I(3 + t)` is `≥ 0` (kernel check). -/
theorem PhiI_shift : allNonneg (ptaylor 3 PhiIl) = true := by decide +kernel

/-- Every coefficient of `Φ_II(3 + t)` is `≥ 0` (kernel check). -/
theorem PhiII_shift : allNonneg (ptaylor 3 PhiIIl) = true := by decide +kernel

theorem ev_nonneg_of_shift {p : List ℤ} (h : allNonneg (ptaylor 3 p) = true) {x : ℚ} (hx : 3 ≤ x) :
    0 ≤ ev p x := by
  have h' := ev_nonneg_of_allNonneg h (show (0 : ℚ) ≤ x - 3 by linarith)
  rw [ev_ptaylor] at h'
  have e : ((3 : ℤ) : ℚ) + (x - 3) = x := by push_cast; ring
  rwa [e] at h'

/-- Step inequality (I). -/
theorem ineqI {k : ℕ} (hk : 3 ≤ k) :
    P3 k * Lb (k + 2) * (Ub k * Ub (k + 1))
      ≤ -P0 k + -P1 k * Ub k + -P2 k * (Ub k * Ub (k + 1)) := by
  have hx : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have h := ev_nonneg_of_shift PhiI_shift hx
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℚ) + 2 ≠ 0 := by positivity
  have hS : (0 : ℚ) < 10633823966279326983230456482242756608 * (k : ℚ) ^ 2 * ((k : ℚ) + 1) ^ 2
      * ((k : ℚ) + 2) ^ 2 := by positivity
  have e : ev PhiIl (k : ℚ) = (-P0 k + -P1 k * Ub k + -P2 k * (Ub k * Ub (k + 1))
      - P3 k * Lb (k + 2) * (Ub k * Ub (k + 1))) * (10633823966279326983230456482242756608
        * (k : ℚ) ^ 2 * ((k : ℚ) + 1) ^ 2 * ((k : ℚ) + 2) ^ 2) := by
    simp only [PhiIl, ev_padd, ev_psmul, ev_pmul, sq0, sq1, sq2, uu0, uu1, ll2, ev_cons, ev_nil,
      P0, P1, P2, P3, Lb, Ub, LamLo, LamHi]
    push_cast
    field_simp
    ring
  rw [e] at h
  have := (mul_nonneg_iff_of_pos_right hS).mp h
  linarith

/-- Step inequality (II). -/
theorem ineqII {k : ℕ} (hk : 3 ≤ k) :
    -P0 k + -P1 k * Lb k + -P2 k * (Lb k * Lb (k + 1))
      ≤ P3 k * Ub (k + 2) * (Lb k * Lb (k + 1)) := by
  have hx : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have h := ev_nonneg_of_shift PhiII_shift hx
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℚ) + 2 ≠ 0 := by positivity
  have hS : (0 : ℚ) < 10633823966279326983230456482242756608 * (k : ℚ) ^ 2 * ((k : ℚ) + 1) ^ 2
      * ((k : ℚ) + 2) ^ 2 := by positivity
  have e : ev PhiIIl (k : ℚ) = (P3 k * Ub (k + 2) * (Lb k * Lb (k + 1))
      - (-P0 k + -P1 k * Lb k + -P2 k * (Lb k * Lb (k + 1))))
      * (10633823966279326983230456482242756608
        * (k : ℚ) ^ 2 * ((k : ℚ) + 1) ^ 2 * ((k : ℚ) + 2) ^ 2) := by
    simp only [PhiIIl, ev_padd, ev_psmul, ev_pmul, sq0, sq1, sq2, uu2, ll0, ll1, ev_cons, ev_nil,
      P0, P1, P2, P3, Lb, Ub, LamLo, LamHi]
    push_cast
    field_simp
    ring
  rw [e] at h
  have := (mul_nonneg_iff_of_pos_right hS).mp h
  linarith

/-! ### The band induction -/

/-- The induction step of the band: from the bands at `k`, `k+1` to the band at `k+2`. -/
theorem band_step {k : ℕ} (hk : 3 ≤ k)
    (h0 : Lb k * cPS k ≤ cPS (k + 1) ∧ cPS (k + 1) ≤ Ub k * cPS k)
    (h1 : Lb (k + 1) * cPS (k + 1) ≤ cPS (k + 2) ∧ cPS (k + 2) ≤ Ub (k + 1) * cPS (k + 1)) :
    Lb (k + 2) * cPS (k + 2) ≤ cPS (k + 3) ∧ cPS (k + 3) ≤ Ub (k + 2) * cPS (k + 2) := by
  have hx : (0 : ℚ) ≤ k := by positivity
  have hQ0 : 0 ≤ -P0 k := negP0_nonneg hx
  have hQ1 : 0 ≤ -P1 k := negP1_nonneg hx
  have hQ2 : 0 ≤ -P2 k := negP2_nonneg hx
  have hP3 : 0 < P3 k := P3_pos hx
  have hrec := cPS_rec k
  have ha := cPS_pos k
  have hb := cPS_pos (k + 1)
  have hc := cPS_pos (k + 2)
  have hU0 := Ub_pos hk
  have hU1 := Ub_pos (k := k + 1) (by omega)
  have hL0 := Lb_pos hk
  have hL1 := Lb_pos (k := k + 1) (by omega)
  have hI := ineqI hk
  have hII := ineqII hk
  set a := cPS k
  set b := cPS (k + 1)
  set c := cPS (k + 2)
  set d := cPS (k + 3)
  set U0 := Ub k
  set U1 := Ub (k + 1)
  set L0 := Lb k
  set L1 := Lb (k + 1)
  have hd : P3 k * d = -P0 k * a + -P1 k * b + -P2 k * c := by linarith
  constructor
  · -- lower bound, from the upper bands at `k`, `k+1`
    have hca : c ≤ U0 * U1 * a := by
      have := mul_le_mul_of_nonneg_left h0.2 hU1.le
      nlinarith [h1.2]
    have t1 : -P0 k * c ≤ -P0 k * (U0 * U1 * a) := mul_le_mul_of_nonneg_left hca hQ0
    have t2 : -P1 k * U0 * c ≤ -P1 k * U0 * (U1 * b) :=
      mul_le_mul_of_nonneg_left h1.2 (mul_nonneg hQ1 hU0.le)
    have t3 : c * (P3 k * Lb (k + 2) * (U0 * U1)) ≤ c * (-P0 k + -P1 k * U0 + -P2 k * (U0 * U1)) :=
      mul_le_mul_of_nonneg_left hI hc.le
    have t4 : U0 * U1 * (P3 k * d) = U0 * U1 * (-P0 k * a + -P1 k * b + -P2 k * c) := by rw [hd]
    have key : U0 * U1 * (P3 k * (Lb (k + 2) * c)) ≤ U0 * U1 * (P3 k * d) := by
      nlinarith [t1, t2, t3, t4]
    have k2 := le_of_mul_le_mul_left key (mul_pos hU0 hU1)
    exact le_of_mul_le_mul_left k2 hP3
  · -- upper bound, from the lower bands at `k`, `k+1`
    have hac : L0 * L1 * a ≤ c := by
      have := mul_le_mul_of_nonneg_left h0.1 hL1.le
      nlinarith [h1.1]
    have s1 : -P0 k * (L0 * L1 * a) ≤ -P0 k * c := mul_le_mul_of_nonneg_left hac hQ0
    have s2 : -P1 k * L0 * (L1 * b) ≤ -P1 k * L0 * c :=
      mul_le_mul_of_nonneg_left h1.1 (mul_nonneg hQ1 hL0.le)
    have s3 : c * (-P0 k + -P1 k * L0 + -P2 k * (L0 * L1)) ≤ c * (P3 k * Ub (k + 2) * (L0 * L1)) :=
      mul_le_mul_of_nonneg_left hII hc.le
    have t4 : L0 * L1 * (P3 k * d) = L0 * L1 * (-P0 k * a + -P1 k * b + -P2 k * c) := by rw [hd]
    have key : L0 * L1 * (P3 k * d) ≤ L0 * L1 * (P3 k * (Ub (k + 2) * c)) := by
      nlinarith [s1, s2, s3, t4]
    have k2 := le_of_mul_le_mul_left key (mul_pos hL0 hL1)
    exact le_of_mul_le_mul_left k2 hP3

/-- **The band.** For every `k ≥ 3`: `L_k c_k ≤ c_{k+1} ≤ U_k c_k` (and the same at `k+1`). -/
theorem band (k : ℕ) (hk : 3 ≤ k) :
    (Lb k * cPS k ≤ cPS (k + 1) ∧ cPS (k + 1) ≤ Ub k * cPS k) ∧
      (Lb (k + 1) * cPS (k + 1) ≤ cPS (k + 2) ∧ cPS (k + 2) ≤ Ub (k + 1) * cPS (k + 1)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) + 2 = 5 from rfl, cPS_three, cPS_four, cPS_five]
    norm_num [Lb, Ub, LamLo, LamHi]
  | succ k hk ih => exact ⟨ih.2, band_step hk ih.1 ih.2⟩

/-! ## Summation -/

/-- `2/x ≤ 2/(x-1) + (1 - y⁻¹) + (1/(x+1))/2` for `x ≥ 3`, `y = 1 - 1/(2x) - 1/x²`. -/
theorem step_ineq {x : ℝ} (hx : 3 ≤ x) :
    2 / x ≤ 2 / (x - 1) + (1 - (1 - 1 / (2 * x) - 1 / x ^ 2)⁻¹) + 1 / (x + 1) / 2 := by
  have h0 : x ≠ 0 := by positivity
  have h1 : x - 1 ≠ 0 := by
    have : (0 : ℝ) < x - 1 := by linarith
    exact this.ne'
  have h2 : x + 1 ≠ 0 := by positivity
  have hq : 0 < 2 * x ^ 2 - x - 2 := by nlinarith
  have hq' : 2 * x ^ 2 - x - 2 ≠ 0 := hq.ne'
  have hy : 1 - 1 / (2 * x) - 1 / x ^ 2 = (2 * x ^ 2 - x - 2) / (2 * x ^ 2) := by
    field_simp
  rw [hy, inv_div, ← sub_nonneg]
  have e : 2 / (x - 1) + (1 - 2 * x ^ 2 / (2 * x ^ 2 - x - 2)) + 1 / (x + 1) / 2 - 2 / x
      = (x ^ 3 + 5 * x ^ 2 - 6 * x - 8) / (2 * x * (x - 1) * (x + 1) * (2 * x ^ 2 - x - 2)) := by
    generalize hq2 : 2 * x ^ 2 - x - 2 = q at hq' ⊢
    field_simp
    rw [← hq2]
    ring
  rw [e]
  apply div_nonneg
  · nlinarith
  · have : 0 < x - 1 := by linarith
    positivity

/-- One summation step in logarithms: `log c_k + log Λ_lo + log y_k ≤ log c_{k+1}`. -/
theorem log_step {k : ℕ} (hk : 3 ≤ k) :
    Real.log (cPS k : ℝ) + Real.log (LamLo : ℝ) + Real.log (1 - 1 / (2 * (k : ℝ)) - 1 / (k : ℝ) ^ 2)
      ≤ Real.log (cPS (k + 1) : ℝ) := by
  have hb := (band k hk).1.1
  have hy : (0 : ℝ) < 1 - 1 / (2 * (k : ℝ)) - 1 / (k : ℝ) ^ 2 := by
    have h := band_factor_pos (x := (k : ℚ)) (by exact_mod_cast hk)
    have : ((1 - 1 / (2 * (k : ℚ)) - 1 / (k : ℚ) ^ 2 : ℚ) : ℝ)
        = 1 - 1 / (2 * (k : ℝ)) - 1 / (k : ℝ) ^ 2 := by push_cast; ring
    rw [← this]
    exact_mod_cast h
  have hc : (0 : ℝ) < cPS k := by exact_mod_cast cPS_pos k
  have hL : (0 : ℝ) < LamLo := by exact_mod_cast LamLo_pos
  have hb' : (LamLo : ℝ) * (1 - 1 / (2 * (k : ℝ)) - 1 / (k : ℝ) ^ 2) * (cPS k : ℝ)
      ≤ (cPS (k + 1) : ℝ) := by
    have : ((Lb k * cPS k : ℚ) : ℝ) ≤ ((cPS (k + 1) : ℚ) : ℝ) := by exact_mod_cast hb
    push_cast [Lb] at this
    exact this
  have := Real.log_le_log (by positivity) hb'
  rw [Real.log_mul (by positivity) hc.ne', Real.log_mul hL.ne' hy.ne'] at this
  linarith

/-- `F n = log c_n - n log Λ_lo + (log n)/2`. -/
noncomputable def Fl (n : ℕ) : ℝ :=
  Real.log (cPS n : ℝ) - n * Real.log (LamLo : ℝ) + Real.log n / 2

theorem Fl_ge (n : ℕ) (hn : 3 ≤ n) : Fl 3 - 1 + 2 / ((n : ℝ) - 1) ≤ Fl n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hx : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hstep := log_step hn
    have hy : (0 : ℝ) < 1 - 1 / (2 * (n : ℝ)) - 1 / (n : ℝ) ^ 2 := by
      have h := band_factor_pos (x := (n : ℚ)) (by exact_mod_cast hn)
      have : ((1 - 1 / (2 * (n : ℚ)) - 1 / (n : ℚ) ^ 2 : ℚ) : ℝ)
          = 1 - 1 / (2 * (n : ℝ)) - 1 / (n : ℝ) ^ 2 := by push_cast; ring
      rw [← this]
      exact_mod_cast h
    have hlogy := Real.one_sub_inv_le_log_of_pos hy
    have hn0 : (0 : ℝ) < n := by linarith
    have hlogn : 1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log n := by
      rw [← Real.log_div (by positivity) hn0.ne']
      have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
      have e : 1 - (((n : ℝ) + 1) / n)⁻¹ = 1 / ((n : ℝ) + 1) := by
        field_simp
        ring
      linarith
    have hs := step_ineq hx
    unfold Fl at ih ⊢
    push_cast
    have e1 : (n : ℝ) + 1 - 1 = n := by ring
    rw [e1]
    nlinarith [ih, hstep, hlogy, hlogn, hs]

theorem exp_nat_le (k : ℕ) : Real.exp k ≤ 2.7182818286 ^ k := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le k

/-- `r_lo = log Λ_lo ≤ 10.540357` (from `Λ_lo ≤ 37811 ≤ exp 10.540357`, `Growth.exp_bound`). -/
theorem log_LamLo_le : Real.log (LamLo : ℝ) ≤ 10.540357 := by
  have hL : (0 : ℝ) < LamLo := by exact_mod_cast LamLo_pos
  rw [Real.log_le_iff_le_exp hL]
  refine le_trans ?_ Growth.exp_bound
  have : ((LamLo : ℚ) : ℝ) ≤ ((37811 : ℚ) : ℝ) := by
    exact_mod_cast (by norm_num [LamLo] : LamLo ≤ 37811)
  push_cast at this
  exact this

/-- `log c ≥ k` whenever `2.7182818286^k ≤ c`. -/
theorem le_log_of_pow_le {c : ℝ} (k : ℕ) (h : (2.7182818286 : ℝ) ^ k ≤ c) :
    (k : ℝ) ≤ Real.log c := by
  have hc : 0 < c := lt_of_lt_of_le (by positivity) h
  rw [Real.le_log_iff_exp_le hc]
  exact (exp_nat_le k).trans h

/-- Numerical lower bound for `F 3 = log c_3 - 3 log Λ_lo + (log 3)/2`. -/
theorem Fl_three_ge : -2 ≤ Fl 3 := by
  unfold Fl
  -- `log c_3 ≥ 29 + 1/3`: `(3/2) e^29 ≤ c_3`
  have he := exp_nat_le 29
  have hc3 : (3 / 2 : ℝ) * Real.exp 29 ≤ (cPS 3 : ℝ) := by
    rw [cPS_three]
    have : (3 / 2 : ℝ) * 2.7182818286 ^ 29 ≤ 6099036995857 := by norm_num
    push_cast at he ⊢
    nlinarith [Real.exp_pos 29]
  have hlog3 : (29 : ℝ) + 1 / 3 ≤ Real.log (cPS 3 : ℝ) := by
    have h := Real.log_le_log (by positivity) hc3
    rw [Real.log_mul (by norm_num) (Real.exp_pos 29).ne', Real.log_exp] at h
    have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    norm_num at h2
    linarith
  have hlam := log_LamLo_le
  -- `log 3 ≥ 1`
  have hl3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  push_cast
  linarith

/-- **THEOREM C (lower half), explicit.** For every `n ≥ 3`,
`exp (r_lo · n - (log n)/2 - 3) ≤ c_n` with `r_lo = log Λ_lo`, `Λ_lo = 41573624476644955/2^40`
(`r - r_lo < 10^{-16}`, `r = log λ₃`). -/
theorem cPS_lower (n : ℕ) (hn : 3 ≤ n) :
    Real.exp (Real.log (LamLo : ℝ) * n - Real.log n / 2 - 3) ≤ (cPS n : ℝ) := by
  have h1 := Fl_ge n hn
  have h3 := Fl_three_ge
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2 : 0 < 2 / ((n : ℝ) - 1) := by positivity
  have hc : (0 : ℝ) < cPS n := by exact_mod_cast cPS_pos n
  rw [← Real.exp_log hc]
  apply Real.exp_le_exp.mpr
  unfold Fl at h1 h3
  push_cast at h1 h3
  linarith

/-- **The lower bound for every `n`** (`n = 0, 1, 2` by direct numerics). -/
theorem cPS_lower_all (n : ℕ) :
    Real.exp (Real.log (LamLo : ℝ) * n - Real.log n / 2 - 3) ≤ (cPS n : ℝ) := by
  have hlam := log_LamLo_le
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with h | h | h | h
  · subst h
    rw [cPS_zero]
    simp only [Nat.cast_zero, mul_zero, Real.log_zero, zero_div, sub_zero, zero_sub, Rat.cast_one]
    exact Real.exp_le_one_iff.mpr (by norm_num)
  · subst h
    rw [cPS_one]
    have h8 : ((8 : ℕ) : ℝ) ≤ Real.log 7345 := le_log_of_pow_le 8 (by norm_num)
    have hc : (0 : ℝ) < 7345 := by norm_num
    push_cast at h8 ⊢
    rw [← Real.exp_log hc]
    apply Real.exp_le_exp.mpr
    simp only [Real.log_one]
    linarith
  · subst h
    rw [cPS_two]
    have h19 : ((19 : ℕ) : ℝ) ≤ Real.log 197269821 := le_log_of_pow_le 19 (by norm_num)
    have hc : (0 : ℝ) < 197269821 := by norm_num
    have hl2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    push_cast at h19 ⊢
    rw [← Real.exp_log hc]
    apply Real.exp_le_exp.mpr
    linarith
  · exact cPS_lower n h

end PiMeasure.Effective

#print axioms PiMeasure.Effective.lead_coeffs
#print axioms PiMeasure.Effective.ineqI
#print axioms PiMeasure.Effective.ineqII
#print axioms PiMeasure.Effective.band
#print axioms PiMeasure.Effective.exists_root
#print axioms PiMeasure.Effective.log_LamHi_sub_log_LamLo
#print axioms PiMeasure.Effective.cPS_lower
#print axioms PiMeasure.Effective.cPS_lower_all
