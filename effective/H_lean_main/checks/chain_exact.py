# Instances (K, n1) for the closed form and the chain: generic Lean-provable bounds, exact Fractions.
from fractions import Fraction as F
import math
l2 = F(6931471808,10**10); L32, L5, L43, L4 = F(4054652,10**7), F(1609438,10**6), F(2876821,10**7), 2*l2
L10 = F(2302586,10**6)           # log 10 <= 2.302586
RHI, RLO, MLR = F(1054035512,10**8), F(105403551,10**7), F(65301349,10**7)
def up(x, d):   # round a Fraction up to d decimals
    return F(math.ceil(x*10**d), 10**d)
def dn(x, d):
    return F(math.floor(x*10**d), 10**d)
def sqrt_up(N, d):  # decimal upper bound of sqrt(N)
    s = F(math.isqrt(int(N*10**(2*d))) + 1, 10**d)
    assert s*s >= N
    return s
def inst(K, j, mult=1, verbose=False):
    n1 = mult*10**j
    vl = dn(F(29395901,10**8) - F(1,12)/(K+F(43,200)) - F(1,20)/(K-F(67,250)), 10)
    m = math.ceil(math.log2(K))           # K <= 2^m
    logK = m*l2
    B = up(F(3,2) + 2*logK + L32 + L5, 6); A = up(F(4,3) + 2*logK + L43 + L4, 6)
    sK = sqrt_up(K, 4)
    SB = F(12248,10**4) + 4*sK; SA = F(11548,10**4) + 4*sK
    s4 = sqrt_up(4*n1, 3); s1 = sqrt_up(n1, 3)
    Ln = up(j*L10 + (F(7,10) if mult==2 else 0), 4)        # log n1 <= Ln  (log 2 <= 0.7)
    dp = up((F(94,100)*s4 + (2*K-1) + F(195,100)*s1*SB)/n1 + F(4,10**7) + F(19667,10**12)*B + F(193378,10**13)*A, 12)
    dm = up((F(195,100)*s4 + (2*K-1) + F(195,100)*s1*SA)/n1 + F(19667,10**12)*4 + F(193378,10**13)*B + F(19667,10**12)*A, 12)
    e = up((3 + l2 + Ln/2)/n1, 12)
    sigp = 4 - vl + dp + RHI
    t = MLR - (4 - vl) - 2*dp - dm - RHI + RLO - e
    kap = 1 + sigp/t
    k0 = up(kap, 7)
    X = up((L4 + sigp)/t, 4)
    sp_up = up(sigp, 7)
    Lam1 = up(k0*l2 + sp_up*(2 + X), 2)                       # Lambda' (no n1 term)
    LamCE = up(k0*l2 + sp_up*(n1 + 2 + X), 0)                 # lane D logCE (with n1)
    T = up(F(282409618,10**8)*n1, 0)                          # tau <= 2.82409618 (varpiK <= 0.29396128)
    mu = up(k0 + Lam1/T, 7)
    mpow = math.ceil((T + 2)/F(2302,1000))
    return dict(K=K, n1=n1, vl=vl, B=B, A=A, sK=sK, s4=s4, s1=s1, Ln=Ln, dp=dp, dm=dm, e=e, sigp=sigp, t=t, kap=kap, k0=k0,
                X=X, sp_up=sp_up, Lam1=Lam1, LamCE=LamCE, T=T, mu=mu, mpow=mpow)
# choose K per n1 (scan)
for j, mult in [(7,1),(8,1),(9,1),(10,1),(11,1),(11,2),(30,1)]:
    best=None
    Ks = sorted(set([int(round(x)) for x in [10**(j/3)*c for c in [0.1,0.15,0.2,0.25,0.3,0.4,0.5,0.6,0.8,1.0]]] + ([2**20, 10**6, 655360, 2**19] if j==30 else [])))
    Ks = [K for K in Ks if K>=20 and 4*K*K <= mult*10**j and 1423*K <= mult*10**j]
    for K in Ks:
        r = inst(K, j, mult)
        if best is None or r['kap'] < best['kap']: best = r
    r = best
    print('n1=%s*1e%d K=%d kappa<=%.10f k0=%s Lambda1<=%s logCE<=%.6e T=%s mu=%s 10^m: m=%d' % (mult, j, r['K'], float(r['kap']), float(r['k0']), float(r['Lam1']), float(r['LamCE']), r['T'], float(r['mu']), r['mpow']))
