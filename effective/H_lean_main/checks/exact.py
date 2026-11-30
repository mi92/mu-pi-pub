from fractions import Fraction as F
from mpmath import mp, mpf, exp, log, sqrt
mp.dps=50
K=256; n1=10**11
vlo = F(29395901,10**8) - F(1,12)/(K+F(43,200)) - F(1,20)/(K-F(67,250))
print('varpi_lo exact =', float(vlo), vlo > F(2934382,10**7), vlo > F(29343824,10**8))
l2 = F(6931471808,10**10)
SB = F(12248,10**4) + 64; SA = F(11548,10**4)+64
B = F(3,2) + 16*l2 + F(1,2) + 4
A = F(4,3) + 16*l2 + F(1,3) + 3
print('B<=',float(B),'A<=',float(A))
dplus = (F(94,100)*632456 + 511 + F(195,100)*316228*SB)/n1 + F(4,10**7) + F(19667,10**12)*B + F(193378,10**13)*A
dminus = (F(195,100)*632456 + 511 + F(195,100)*316228*SA)/n1 + F(19667,10**12)*4 + F(193378,10**13)*B + F(19667,10**12)*A
print('dplus=',float(dplus),'dminus=',float(dminus))
vl = F(2934382,10**7)
sigp = 4 - vl + dplus + F(10540357,10**6)
ebar = (3 + l2 + 13)/n1
t = F(6530134,10**6) - 4 + vl - 2*dplus - dminus - F(10540357,10**6) + F(10540355,10**6) - ebar
print('sigp<=',float(sigp),'t>=',float(t), 'kappa<=', float(1+sigp/t))
kb = F(60481,10**4)
print('sigp <= (kb-1)*t ?', sigp <= (kb-1)*t, float((kb-1)*t - sigp))
X = (2*l2 + sigp)/t
print('(log4+sigp)/t =', float(X))
L = kb*l2 + sigp*(n1 + 2 + 6)
print('logCE <=', float(L))
for mu,c in [(F(605,100),F(75,10**-13) if False else F(75*10**13)), (F(61,10),F(275*10**11))]:
    s = mu - kb
    print('mu',float(mu),'s>=',float(s),'L/s=',float(L/s),'c=',float(c), L <= c*s)
# check exp(10.540355) <= LamLo with Taylor
LamLo = F(41573624476644955, 2**40)
x = F(540355,10**6)
import math
n=12
S = sum(x**m / math.factorial(m) for m in range(n)) + x**n*(n+1)/(math.factorial(n)*n)
up = F(27182818286,10**10)**10 * S
print('exp(10.540355) upper =', float(up), 'LamLo=', float(LamLo), up <= LamLo, float(LamLo-up))
print('2.7182818283^26 >= 1e11 ?', F(27182818283,10**10)**26 >= 10**11)
print('632456^2>=4e11', 632456**2 >= 4*10**11, '316228^2>=1e11', 316228**2>=10**11)
print('1.2248^2>=1.5', F(12248,10**4)**2 >= F(3,2), '1.1548^2>=4/3', F(11548,10**4)**2>=F(4,3))
