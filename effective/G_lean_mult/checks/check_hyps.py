# Sanity check (consistency, small x) of the hypotheses B1-B3 as stated in Lean, N = 10^7.
import numpy as np, math
N = 10**7
sieve = np.ones(N+1, dtype=bool); sieve[:2] = False
for i in range(2, int(N**0.5)+1):
    if sieve[i]: sieve[i*i::i] = False
primes = np.nonzero(sieve)[0]
logp = np.log(primes.astype(np.float64))
theta = np.cumsum(logp)            # theta at each prime (right-continuous value)
# B3: theta(p) <= p at primes (theta(x) <= x for 1<=x is equivalent to theta(p) <= p for primes p)
print("B3 max theta(p)-p:", float(np.max(theta - primes)))
# B2: for x in [1423, N]: x - theta(x) <= 1.95 sqrt(x). On [p_i, p_{i+1}) theta = theta_i; sup at x -> p_{i+1}^-.
i0 = np.searchsorted(primes, 1423, side='right') - 1   # largest prime <= 1423
p_i = primes[i0:-1]; p_next = primes[i0+1:]; th = theta[i0:-1]
r = (p_next - th) / np.sqrt(p_next)
j = int(np.argmax(r)); print("B2 sup (x - theta x)/sqrt x on [1423,N]:", float(r[j]), "near x ->", int(p_next[j]))
# also left end x = 1423 itself
k = np.searchsorted(primes, 1423, side='right') - 1
print("  at x=1423: (1423 - theta(1423))/sqrt(1423) =", (1423 - theta[k]) / math.sqrt(1423), " 1423 prime:", bool(sieve[1423]))
# B1: |x - psi(x)| <= 0.94 sqrt(x) for 11 < x <= N; psi jumps at prime powers.
pp = []; lw = []
for p, lp in zip(primes, logp):
    q = int(p)
    while q <= N:
        pp.append(q); lw.append(lp); q *= int(p)
pp = np.array(pp); lw = np.array(lw); o = np.argsort(pp); pp = pp[o]; lw = lw[o]
psi = np.cumsum(lw)
i1 = np.searchsorted(pp, 11, side='right') - 1    # largest prime power <= 11
a = pp[i1:-1]; b = pp[i1+1:]; ps = psi[i1:-1]
up = (b - ps) / np.sqrt(b)          # x -> b^- : x - psi(x)
dn = (ps - a) / np.sqrt(a)          # x = a (a > 11 only): psi(x) - x
dn[0] = (ps[0] - 11.0) / math.sqrt(11.0)  # x slightly above 11 on the first interval
print("B1 sup (x - psi)/sqrt x:", float(up.max()), " sup (psi - x)/sqrt x:", float(dn.max()))
