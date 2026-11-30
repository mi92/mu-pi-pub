# Exact rational enclosures for the closed form (K = 2^20, n1 = 10^30 and 10^24); Fractions only.
from fractions import Fraction as F
from mpmath import mp, mpf, log, exp, digamma
import math
mp.dps = 40
K = 2**20
def varpi_ge(K):  # lane G varpiK_ge
    return F(29395901,10**8) - F(1,12)/(K+F(43,200)) - F(1,20)/(K-F(67,250))
vlo = varpi_ge(K)
print('varpiK_ge(2^20) =', float(vlo))
l2 = F(6931471808,10**10)
logK = 20*l2
L32, L5, L43, L4 = F(4054652,10**7), F(1609438,10**6), F(2876821,10**7), 2*l2
B = F(3,2) + 2*logK + L32 + L5
A = F(4,3) + 2*logK + L43 + L4
print('B<=',float(B),' A<=',float(A))
Sb = F(12248,10**4) + 4*1024; Sa = F(11548,10**4) + 4*1024
def enclose(n1, sq4, sq, logn1, vl, rlo=F(105403551,10**7), rhi=F(1054035512,10**8), mlr=F(65301349,10**7)):
    dplus = (F(94,100)*sq4 + (2*K-1) + F(195,100)*sq*Sb)/n1 + F(4,10**7) + F(19667,10**12)*B + F(193378,10**13)*A
    dminus = (F(195,100)*sq4 + (2*K-1) + F(195,100)*sq*Sa)/n1 + F(19667,10**12)*4 + F(193378,10**13)*B + F(19667,10**12)*A
    ebar = (3 + l2 + logn1/2)/n1
    sigp = 4 - vl + dplus + rhi
    t = mlr - (4 - vl) - 2*dplus - dminus - rhi + rlo - ebar
    return dplus, dminus, sigp, t, 1 + sigp/t
for n1, sq4, sq, logn1 in [(10**30, 2*10**15, 10**15, F(70)), (10**24, 2*10**12, 10**12, F(56))]:
    dp, dm, sp, t, kap = enclose(n1, sq4, sq, logn1, vlo)
    print('n1=1e%d: d+=%.6e d-=%.6e sigp<=%.10f t>=%.10f kappa<=%.10f' % (round(math.log10(n1)), dp, dm, sp, t, kap))
    # logCE upper bound with kappa<=kb, sigp<=sp, X=(log4+cp+cm+sigp)/t <= 6
    kb = F(kap.numerator*10**9//kap.denominator + 1, 10**9)
    L = kb*l2 + sp*(n1 + 2 + 6)
    print('   kappa0 candidate =', float(kb), ' logCE <=', float(L))
# true values for comparison
rho = mpf(1458809)/10**9
print('-log rho =', -log(rho), ' exp(6.5301349)*rho =', exp(mpf('6.5301349'))*rho)
LamHi = mpf(41573624476644956)/2**40; LamLo = mpf(41573624476644955)/2**40
print('log LamHi =', log(LamHi), ' log LamLo =', log(LamLo))
# Taylor-certificate checks (upper bound of exp for rho, lower bound of exp for LamHi)
x = F(5301349,10**7); n=14
up = F(27182818286,10**10)**6 * (sum(x**m / math.factorial(m) for m in range(n)) + x**n*(n+1)/(math.factorial(n)*n))
print('exp(6.5301349) <= ', float(up), ' 1/rho =', float(F(10**9,1458809)), ' ok:', up <= F(10**9,1458809))
y = F(54035512,10**8); m=16
lo = F(27182818283,10**10)**10 * sum(y**i / math.factorial(i) for i in range(m))
LamHiQ = F(41573624476644956, 2**40)
print('exp(10.54035512) >= ', float(lo), ' LamHi =', float(LamHiQ), ' ok:', LamHiQ <= lo, ' margin', float(lo - LamHiQ))
z = F(5403551,10**7); n=14
up2 = F(27182818286,10**10)**10 * (sum(z**m / math.factorial(m) for m in range(n)) + z**n*(n+1)/(math.factorial(n)*n))
LamLoQ = F(41573624476644955, 2**40)
print('exp(10.5403551) <= ', float(up2), ' LamLo =', float(LamLoQ), ' ok:', up2 <= LamLoQ, ' margin', float(LamLoQ-up2))
for name, val, c in [('log(3/2)', F(3,2), F(4054652,10**7)), ('log 5', F(5), F(1609438,10**6)), ('log(4/3)', F(4,3), F(2876821,10**7))]:
    m=20
    lo = sum(c**i / math.factorial(i) for i in range(m))
    print(name, '<=', float(c), ' Taylor lower bound of exp(c) =', float(lo), ' >= x ?', lo >= val)
