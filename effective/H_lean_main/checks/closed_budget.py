# Budget for kappa0 with lane-G constants at n1 = 1e30 (exact where it matters, mpmath 50 digits)
from mpmath import mp, mpf, log, sqrt, digamma, nsum, inf
mp.dps = 50
rho = mpf(1458809)/10**9
mlogrho = -log(rho)
print('-log rho =', mlogrho, ' (Lean uses 6.530134)')
varpi_inf = (digamma(mpf(3)/4) - digamma(mpf(2)/3)) + (digamma(mpf(5)/4) - digamma(mpf(6)/5))
print('varpi_inf =', varpi_inf)
LamLo = mpf(41573624476644955)/2**40
r = log(LamLo)
print('r_lo =', r)
def varpiK_exact(K):
    # varpi_K = varpi_inf - tail; tail = sum_{k>=K} [1/((3k+2)(4k+3)) + 1/((5k+1)(4k+1))]
    t = nsum(lambda k: 1/((3*k+2)*(4*k+3)) + 1/((5*k+1)*(4*k+1)), [K, inf])
    return varpi_inf - t
def varpi_ge(K):
    return mpf('0.29395901') - (mpf(1)/12)/(K+mpf(43)/200) - (mpf(1)/20)/(K-mpf(67)/250)
def kappa(K, n1, varpi, mlr=mpf('6.530134'), rlo=mpf('10.5403551'), rhi=mpf('10.5403552'), logK=None):
    if logK is None: logK = log(K)
    B = mpf(3)/2 + 2*logK + log(mpf(3)/2) + log(5)
    A = mpf(4)/3 + 2*logK + log(mpf(4)/3) + log(4)
    Sb = sqrt(mpf(3)/2) + 4*sqrt(K); Sa = sqrt(mpf(4)/3) + 4*sqrt(K)
    C = 4 - varpi
    sp = C + (mpf('0.94')*sqrt(4*n1) + (2*K-1) + mpf('1.95')*sqrt(n1)*Sb)/n1 + mpf('4e-7') + mpf('1.9667e-8')*B + mpf('1.93378e-8')*A
    sm = C - (mpf('1.95')*sqrt(4*n1) + (2*K-1) + mpf('1.95')*sqrt(n1)*Sa)/n1 - mpf('1.9667e-8')*4 - mpf('1.93378e-8')*B - mpf('1.9667e-8')*A
    tau = mlr - sp; sigp = sp + rhi; sigm = sm + rlo - (3 + log(2) + log(n1)/2)/n1
    t = tau - (sigp - sigm)
    return 1 + sigp/t, sp - C, C - sm, t, sigp
Cinf = 4 - varpi_inf
floor = 1 + (r + Cinf)/(mlogrho - Cinf)
floor_lean = 1 + (r + Cinf)/(mpf('6.530134') - Cinf)
print('floor (true rho) =', floor, '  floor with 6.530134 =', floor_lean)
n1 = mpf(10)**30
for K in [2**18, 2**19, 655360, 2**20, 10**6, 2**21, 2**22, 10**7]:
    ve = varpiK_exact(K); vg = varpi_ge(K)
    k_exact, dp, dm, t, sigp = kappa(K, n1, ve)
    k_ge, dp2, dm2, t2, sigp2 = kappa(K, n1, vg)
    print('K=%8d  varpi_K=%.10f varpi_ge=%.10f (loss %.2e)  kappa[exact varpi]=%.9f kappa[varpiK_ge]=%.9f  s+extra=%.3e s-deficit=%.3e'
          % (K, ve, vg, ve-vg, k_exact, k_ge, dp, dm))
# sensitivities at K=2^20
K=2**20; ve=varpiK_exact(K)
base=kappa(K,n1,ve)[0]
print('d kappa / d varpi ~', (kappa(K,n1,ve+mpf('1e-7'))[0]-base)/mpf('1e-7'))
