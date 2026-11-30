# gen_mainclosed2.py -- A-R680 phase 4: lane H's generator with five more ladder instances (r12..r16). Generates MainClosed.lean.
import re, math, sys
from fractions import Fraction as F
# Bundle version (self-contained): templates from ../../H_lean_main/checks/, Main.lean from and MainClosed.lean into ../../../lean/MuPi/Effective/,
# with the module prefix `MuPi.` (the archive version writes the formal repository with the prefix `RecMath.PiMeasure.`).
import os
_D = os.path.dirname(os.path.abspath(__file__))
HERE = os.path.join(_D, '..', '..', 'H_lean_main', 'checks') + os.sep
OUT = os.path.join(_D, '..', '..', '..', 'lean', 'MuPi', 'Effective', 'MainClosed.lean')
MAIN = os.path.join(_D, '..', '..', '..', 'lean', 'MuPi', 'Effective', 'Main.lean')
head = open(HERE + 'gen_mainclosed_fixed.lean.txt').read()
generic = open(HERE + 'gen_mainclosed_generic.lean.txt').read()
main = open(MAIN).read()
ef = main[main.index('theorem exists_forms'):main.index('  exact ⟨q, fun n => -p\' n, he, hqm, hqp, hσp, hσ⟩')] + '  exact ⟨q, fun n => -p\' n, he, hqm, hqp, hσp, hσ⟩\n'
old_hvn = ef[ef.index('    have hvn :'):ef.index('    calc (DmultK K n : ℝ) * |((cPS n / 2 : ℚ) : ℝ)|')]
new_hvn = '''    have hvn : |((cPS n / 2 : ℚ) : ℝ)| ≤ Real.exp (Real.log (LamHi : ℝ) * n) := by
      have e : ((cPS n / 2 : ℚ) : ℝ) = (cPS n : ℝ) / 2 := by push_cast; ring
      rw [e, abs_of_pos (by positivity)]
      have h37 := cPS_upper n (by omega)
      rw [add_zero] at h37
      linarith
'''
ef = ef.replace(old_hvn, new_hvn)
ef = ef.replace('Real.exp (sPlus K n₁ * n) * Real.exp (10.540357 * n)', 'Real.exp (sPlus K n₁ * n) * Real.exp (Real.log (LamHi : ℝ) * n)')
ef = ef.replace('theorem exists_forms', 'theorem exists_forms_closed')
ef = re.sub(r'\btauE\b', 'tauC', ef)
ef = re.sub(r'\bsigP\b', 'sigPC', ef)
ef = ef.replace('6.530134', '6.5301349')
ef = re.sub(r'\brho_le\b', 'rho_le_sharp', ef)
assert '10.540357' not in ef and 'Growth.cPS_le' not in ef and 'tauE' not in ef
ef = ('/-- The K2H forms with the sharper constants: for `n ≥ n₁`,\n`|q n π - p n| ≤ exp (-τ n + log 4)`, `exp (σ⁻ n) ≤ |q n| ≤ exp (σ⁺ n)`, `τ = tauC K n₁`,\n'
      '`σ⁺ = sigPC K n₁`, `σ⁻ = sigM K n₁`; and `0 ≤ σ⁺`, `σ⁻ ≤ σ⁺` (as `exists_forms`). -/\n' + ef)
# ---------------- instance numerics (exact) ----------------
l2 = F(6931471808,10**10)
RHI, RLO, MLR = F(1054035512,10**8), F(105403551,10**7), F(65301349,10**7)
def up(x, d): return F(math.ceil(x*10**d), 10**d)
def dn(x, d): return F(math.floor(x*10**d), 10**d)
def sqrt_up(N, d):
    s = F(math.isqrt(int(N*10**(2*d))), 10**d)
    if s*s < N: s += F(1, 10**d)
    assert s*s >= N
    return s
def dec(x):
    # exact decimal string of a Fraction whose denominator is 2^a 5^b
    x = F(x); s = '-' if x < 0 else ''; x = abs(x)
    d = 0
    while (x*10**d).denominator != 1: d += 1
    n = int(x*10**d)
    if d == 0: return s + str(n)
    st = str(n).rjust(d+1, '0')
    return s + st[:-d] + '.' + st[-d:]
def inst(tag, K, j, kd=7, md=7):
    N = 10**j
    Ta = lambda t: F(1,12)/(t+F(5,24)) - F(143,20736)/(t+F(5,24))**3
    Tb = lambda t: F(1,20)/(t-F(11,40)) - F(133,32000)/(t-F(11,40))**3
    v = dn(F(29395989801,10**11) - Ta(K) - Tb(K), 10)
    m2 = math.ceil(math.log2(K)); assert K <= 2**m2
    lK = m2*l2
    Bb = up(F(3,2) + 2*lK + F(4054652,10**7) + F(1609438,10**6), 6)
    Ab = up(F(4,3) + 2*lK + F(2876821,10**7) + F(13862943616,10**10), 6)
    sK = sqrt_up(K, 4); SB = F(12248,10**4) + 4*sK; SA = F(11548,10**4) + 4*sK
    s4 = sqrt_up(4*N, 3); s1 = sqrt_up(N, 3)
    Ln = j*F(2302586,10**6)
    e = up((3 + l2 + Ln/2)/N, 12)
    dp = up((F(94,100)*s4 + (2*K-1) + F(195,100)*(s1*SB))/N + F(4,10**7) + F(19667,10**12)*Bb + F(193378,10**13)*Ab, 12)
    dm = up((F(195,100)*s4 + (2*K-1) + F(195,100)*(s1*SA))/N + F(19667,10**12)*4 + F(193378,10**13)*Bb + F(19667,10**12)*Ab, 12)
    sb = 4 - v + dp + RHI
    tl = MLR - (4 - v) - 2*dp - dm - RHI + RLO - e
    assert tl > 0
    k0 = up(1 + sb/tl, kd)
    X = up((F(13862943616,10**10) + sb)/tl, 4)
    Lam = up(k0*l2 + sb*(2 + X), 2)
    LamCE = up(k0*l2 + sb*(N + 2 + X), 0)
    T = up(F(282409618,10**8)*N, 0)
    mu = up(k0 + Lam/T, md)
    mpow = math.ceil((T + 2)/F(2302,1000))
    # checks of every numeric side goal
    assert sb <= (k0-1)*tl and F(13862943616,10**10) + sb <= X*tl and k0*l2 + sb*(2+X) <= Lam
    assert Lam <= (mu - k0)*T and T + 2 <= F(2302,1000)*mpow
    return dict(tag=tag, K=K, j=j, N=N, v=v, m2=m2, Bb=Bb, Ab=Ab, sK=sK, s4=s4, s1=s1, e=e, dp=dp, dm=dm,
                sb=sb, tl=tl, k0=k0, X=X, Lam=Lam, LamCE=LamCE, T=T, mu=mu, mpow=mpow)
INST = [inst('r7', 20, 7), inst('r8', 25, 8), inst('r9', 55, 9), inst('r10', 118, 10), inst('r11', 253, 11),
        inst('r12', 500, 12, kd=8, md=8), inst('r13', 1292, 13, kd=8, md=8), inst('r14', 2784, 14, kd=8, md=8),
        inst('r15', 5000, 15, kd=8, md=8), inst('r16', 10772, 16, kd=8, md=8),
        inst('r30', 524288, 30, kd=8, md=8)]
def block(d):
    g = {k: (dec(v) if isinstance(v, F) else v) for k, v in d.items()}
    tl = '6.5301349 - (4 - {v}) - 2 * {dp} - {dm} - 10.54035512 + 10.5403551 - {e}'.format(**g)
    g['TL'] = tl
    s = '''
/-! ### Instance `K = {K}`, `n₁ = 10^{j}` -/

lemma bounds_{tag} :
    sigPC {K} {N} ≤ 4 - {v} + {dp} + 10.54035512 ∧
    {TL} ≤
      tauC {K} {N} - (sigPC {K} {N} - sigM {K} {N}) ∧
    14 ≤ sigPC {K} {N} := by
  have hv : ({v} : ℝ) ≤ varpiK {K} :=
    le_trans (by unfold Ta Tb; norm_num) (varpiK_ge_sharp {K} (by norm_num))
  have hsK : √(({K} : ℕ) : ℝ) ≤ {sK} := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hSB : SBeta {K} ≤ 1.2248 + 4 * {sK} :=
    (SBeta_le {K} (by norm_num)).trans
      (add_le_add sqrt_three_halves_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hSA : SAlpha {K} ≤ 1.1548 + 4 * {sK} :=
    (SAlpha_le {K} (by norm_num)).trans
      (add_le_add sqrt_four_thirds_le (mul_le_mul_of_nonneg_left hsK (by norm_num)))
  have hlK := log_nat_le_of_pow2 {K} {m2} (by norm_num) (by norm_num)
  have hB : Bsum {K} ≤ {Bb} := (Bsum_le_of {K} (by norm_num) _ hlK).trans (by norm_num)
  have hA : Asum {K} ≤ {Ab} := (Asum_le_of {K} (by norm_num) _ hlK).trans (by norm_num)
  have h4 : √(4 * (({N} : ℕ) : ℝ)) ≤ {s4} := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h1 : √(({N} : ℕ) : ℝ) ≤ {s1} := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsp0 := sPlus_le_of {K} {N} _ _ _ _ _ (by norm_num) h4 h1 hSB hB hA
  have hsp : sPlus {K} {N} ≤ (4 - varpiK {K}) + {dp} := by
    refine hsp0.trans (add_le_add le_rfl ?_)
    norm_num
  have hsm0 := sMinus_ge_of {K} {N} _ _ _ _ _ (by norm_num) h4 h1 hSA hB hA
  have hsm : (4 - varpiK {K}) - {dm} ≤ sMinus {K} {N} := by
    refine le_trans (sub_le_sub le_rfl ?_) hsm0
    norm_num
  have hlog := log_pow10_le {j} {N} (by norm_num)
  have he : (3 + Real.log 2 + Real.log (({N} : ℕ) : ℝ) / 2) / (({N} : ℕ) : ℝ) ≤ {e} :=
    (logterm_le_of {N} _ (by norm_num) hlog).trans (by norm_num)
  exact inst_bounds {K} {N} (by norm_num) _ _ _ _ hv hsp hsm he

/-- `κ ≤ {k0}` at `K = {K}`, `n₁ = 10^{j}`. -/
lemma kappa_{tag} : kappaE (tauC {K} {N}) (sigPC {K} {N}) (sigM {K} {N}) ≤ {k0} := by
  obtain ⟨hs, ht, -⟩ := bounds_{tag}
  exact kappa_le_of {K} {N} _ _ {k0} hs ht (by norm_num) (by norm_num) (by norm_num)

/-- `Λ' ≤ {Lam}` at `K = {K}`, `n₁ = 10^{j}`. -/
lemma Lambda_{tag} :
    logCESharp (tauC {K} {N}) (sigPC {K} {N}) (sigM {K} {N}) (Real.log 4) 0 0 ≤ {Lam} := by
  obtain ⟨hs, ht, hs0⟩ := bounds_{tag}
  exact logCESharp_le_of {K} {N} _ _ {k0} {X} {Lam} hs (by linarith) ht (by norm_num) kappa_{tag}
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `{mu}` for every `b ≥ ⌈exp {T}⌉₊ + 1`** (`K = {K}`, `n₁ = 10^{j}`). -/
theorem pi_effective_range_{tag} (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, ⌈Real.exp {T}⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-({mu} : ℝ)) < |Real.pi - a / b| := by
  obtain ⟨hs, ht, hs0⟩ := bounds_{tag}
  have htl : (0 : ℝ) < {TL} := by norm_num
  have hgap : sigPC {K} {N} - sigM {K} {N} < tauC {K} {N} := by linarith
  have hT : tauC {K} {N} * (({N} : ℕ) : ℝ) ≤ {T} :=
    (mul_le_mul_of_nonneg_right (tauC_le {K} {N} (by norm_num)) (Nat.cast_nonneg _)).trans
      (by norm_num)
  exact pi_effective_range hB1 hB2 hB4 hB5 {K} {N} (by norm_num) (by norm_num) (by norm_num)
    {k0} {Lam} {T} {mu} hgap kappa_{tag} Lambda_{tag} hT (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform exponent `{mu}` for every `b ≥ 10^{mpow}`** (`K = {K}`, `n₁ = 10^{j}`). -/
theorem pi_effective_range_{tag}_pow10 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ {mpow} ≤ b → ∀ a : ℤ, (b : ℝ) ^ (-({mu} : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  exact pi_effective_range_{tag} hB1 hB2 hB4 hB5 b
    (le_trans (ceil_exp_add_one_le_pow _ _ (by norm_num) (by norm_num)) hb) a
'''.format(**g)
    return s
blocks = ''.join(block(d) for d in INST)
r30 = INST[-1]
g = {k: (dec(v) if isinstance(v, F) else v) for k, v in r30.items()}
Lam0 = F(math.ceil(r30['LamCE'] / 10**24), 1) * 10**24          # 7 significant digits, rounded up
g['Lam0'] = dec(Lam0); g['mpow11'] = INST[4]['mpow']; g['mpow14'] = [d for d in INST if d['tag'] == 'r14'][0]['mpow']; g['Lam0sci'] = '%.6fe31' % (Lam0/10**31)
g['TL'] = '6.5301349 - (4 - {v}) - 2 * {dp} - {dm} - 10.54035512 + 10.5403551 - {e}'.format(**g)
closed = '''
/-! ## 5. The closed form at `K = 2¹⁹`, `n₁ = 10³⁰` -/

/-- `logCE ≤ {Lam0}` (`≈ {Lam0sci}`) at `K = 2¹⁹`, `n₁ = 10³⁰`. -/
lemma logCE_r30 :
    logCE (tauC {K} {N}) (sigPC {K} {N}) (sigM {K} {N}) (Real.log 4) 0 0 {N} ≤ {Lam0} := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r30
  exact logCE_le_of {K} {N} _ _ {k0} {X} {Lam0} hs (by linarith) ht (by norm_num) kappa_r30
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Closed form, `κ₀ = {k0} < 6.0446`.** Under `HypB1`, `HypB2` (integer form), `HypB4`,
`HypB5`: for every `μ > {k0}` and every `b ≥ ⌈exp ({Lam0sci}/(μ - {k0}))⌉₊ + 1`,
`|π - a/b| > b^{{-μ}}`. -/
theorem pi_effective_closed (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5)
    (μ : ℝ) (hμ : {k0} < μ) :
    ∀ b : ℕ, ⌈Real.exp ({Lam0} / (μ - {k0}))⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-μ) < |Real.pi - a / b| := by
  obtain ⟨hs, ht, hs0⟩ := bounds_r30
  have htl : (0 : ℝ) < {TL} := by norm_num
  have hgap : sigPC {K} {N} - sigM {K} {N} < tauC {K} {N} := by linarith
  exact pi_effective_closed_of hB1 hB2 hB4 hB5 {K} {N} (by norm_num) (by norm_num) (by norm_num)
    {k0} {Lam0} hgap kappa_r30 logCE_r30 (by norm_num) μ hμ

/-- **The paper's exponent `6.0446`, closed form**: `|π - a/b| > b^{{-6.0446}}` for every
`b ≥ ⌈exp ({Lam0sci}/(6.0446 - {k0}))⌉₊ + 1`. -/
theorem pi_effective_6_0446 (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, ⌈Real.exp ({Lam0} / (6.0446 - {k0}))⌉₊ + 1 ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.0446 : ℝ)) < |Real.pi - a / b| :=
  pi_effective_closed hB1 hB2 hB4 hB5 6.0446 (by norm_num)

/-- **`6.0446` from an explicit `b` on** (sharpened form, `n₁ = 10³⁰`): `|π - a/b| > b^{{-6.0446}}`
for every `b ≥ 10^{mpow}`. -/
theorem pi_effective_6_0446_from (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ {mpow} ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.0446 : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  have h := pi_effective_range_r30_pow10 hB1 hB2 hB4 hB5 b hb a
  have hb1 : (1 : ℝ) ≤ b := by
    have : 1 ≤ b := le_trans (Nat.one_le_pow _ _ (by norm_num)) hb
    exact_mod_cast this
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)) h

/-- **`6.0455` (the paper's uniform exponent, phase 4) from an explicit `b` on** (`K = 2784`, `n₁ = 10¹⁴`):
`|π - a/b| > b^{{-6.0455}}` for every `b ≥ 10^{mpow14}`. -/
theorem pi_effective_6_0455_from (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ {mpow14} ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.0455 : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  have h := pi_effective_range_r14_pow10 hB1 hB2 hB4 hB5 b hb a
  have hb1 : (1 : ℝ) ≤ b := by
    have : 1 ≤ b := le_trans (Nat.one_le_pow _ _ (by norm_num)) hb
    exact_mod_cast this
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)) h

/-- **`6.0482` (the uniform exponent of phase 1) from an explicit `b` on** (`K = 253`, `n₁ = 10¹¹`):
`|π - a/b| > b^{{-6.0482}}` for every `b ≥ 10^{mpow11}`. -/
theorem pi_effective_6_0482_from (hB1 : HypB1) (hB2 : HypB2) (hB4 : HypB4) (hB5 : HypB5) :
    ∀ b : ℕ, 10 ^ {mpow11} ≤ b → ∀ a : ℤ,
      (b : ℝ) ^ (-(6.0482 : ℝ)) < |Real.pi - a / b| := by
  intro b hb a
  have h := pi_effective_range_r11_pow10 hB1 hB2 hB4 hB5 b hb a
  have hb1 : (1 : ℝ) ≤ b := by
    have : 1 ≤ b := le_trans (Nat.one_le_pow _ _ (by norm_num)) hb
    exact_mod_cast this
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)) h
'''.format(**g)
names = ['cPS_le_LamHi_pow', 'cPS_upper', 'rho_le_sharp', 'exists_forms_closed', 'pi_effective_closed_of',
         'pi_effective_range'] + ['kappa_%s' % d['tag'] for d in INST] + ['Lambda_%s' % d['tag'] for d in INST] + \
        ['pi_effective_range_%s' % d['tag'] for d in INST] + ['pi_effective_range_%s_pow10' % d['tag'] for d in INST] + \
        ['varpiK_ge_sharp', 'logCE_r30', 'pi_effective_closed', 'pi_effective_6_0446', 'pi_effective_6_0446_from', 'pi_effective_6_0482_from', 'pi_effective_6_0455_from']
footer = '\nend PiMeasure.Effective\n\n' + ''.join('#print axioms PiMeasure.Effective.%s\n' % n for n in names)
open(OUT, 'w').write((head + ef + generic + blocks + closed + footer).replace('import RecMath.PiMeasure.', 'import MuPi.'))
print('written', OUT, len((head + ef + generic + blocks + closed + footer).splitlines()), 'lines')
for d in INST:
    print('%-4s K=%-7d n1=1e%-2d kappa0=%s Lambda1=%s T=%s mu=%s 10^m m=%d' % (d['tag'], d['K'], d['j'], dec(d['k0']), dec(d['Lam']), dec(d['T']), dec(d['mu']), d['mpow']))
print('closed: kappa0=%s Lambda0=%s' % (dec(r30['k0']), dec(Lam0)))
