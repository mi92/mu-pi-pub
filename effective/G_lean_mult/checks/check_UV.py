# Numerical check that V(n,K) <= log D_n^(K) <= U(n,K) (the Lean statements) for sample (n,K), n <= 10^6.
import numpy as np, math
M = 4*10**6
sieve = np.ones(M+1, dtype=bool); sieve[:2] = False
for i in range(2, int(M**0.5)+1):
    if sieve[i]: sieve[i*i::i] = False
primes = np.nonzero(sieve)[0]
lp = np.log(primes.astype(np.float64))
th_cum = np.concatenate([[0.0], np.cumsum(lp)])
def theta(m):  # theta at integer m
    return th_cum[np.searchsorted(primes, m, side='right')]
def psi(m):
    s = 0.0
    for p, l in zip(primes, lp):
        if p > m: break
        q = int(p); k = 0
        while q <= m: k += 1; q *= int(p)
        s += k*l
    return s
def logD(K, n):
    v = psi(4*n)
    for k in range(K):
        v -= theta(3*n//(3*k+2)) - theta(4*n//(4*k+3))
    for k in range(1, K):
        v -= theta(5*n//(5*k+1)) - theta(4*n//(4*k+1))
    return v
def sums(K):
    b1=[3/(3*k+2) for k in range(K)]; a1=[4/(4*k+3) for k in range(K)]
    b2=[5/(5*k+1) for k in range(1,K)]; a2=[4/(4*k+1) for k in range(1,K)]
    B=sum(b1)+sum(b2); A=sum(a1)+sum(a2); Sb=sum(map(math.sqrt,b1))+sum(map(math.sqrt,b2)); Sa=sum(map(math.sqrt,a1))+sum(map(math.sqrt,a2))
    return B, A, Sb, Sa, B-A
def UV(n, K):
    B,A,Sb,Sa,w = sums(K)
    U = (4-w)*n + 0.94*math.sqrt(4*n) + 1e-7*4*n + (2*K-1) + 1.95*math.sqrt(n)*Sb + 1.9667e-8*n*B + 1.93378e-8*n*A
    V = (4-w)*n - 1.95*math.sqrt(4*n) - 1.9667e-8*4*n - (2*K-1) - 1.93378e-8*n*B - 1.95*math.sqrt(n)*Sa - 1.9667e-8*n*A
    return U, V
ok = True
for (K, n) in [(1,1423),(1,1424),(1,5000),(2,2846),(2,10**5),(3,4269),(5,10**4),(10,14230),(10,10**5),(20,28460),(20,10**6),(100,142300),(100,10**6),(500,711500),(700,10**6)]:
    L = logD(K, n); U, V = UV(n, K)
    good = V <= L <= U
    ok &= good
    print(f"K={K:4d} n={n:8d}  V={V:14.3f}  logD={L:14.3f}  U={U:14.3f}  {'OK' if good else 'FAIL'}  (U-L={U-L:.1f}, L-V={L-V:.1f})")
print("ALL OK" if ok else "SOME FAIL")
