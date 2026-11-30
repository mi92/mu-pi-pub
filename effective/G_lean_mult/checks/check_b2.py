# Büthe (1.6) "x - theta(x) <= 1.95 sqrt(x) for 1423 <= x <= 1e19": check for real x and integer x, 1423 <= x <= 1e7.
import numpy as np, math
from fractions import Fraction
N = 10**7
sieve = np.ones(N+2, dtype=bool); sieve[:2] = False
for i in range(2, int((N+1)**0.5)+1):
    if sieve[i]: sieve[i*i::i] = False
primes = np.nonzero(sieve)[0]
theta = np.cumsum(np.log(primes.astype(np.float64)))
def report(lo, label):
    i0 = np.searchsorted(primes, lo, side='right') - 1     # largest prime <= lo
    p_next = primes[i0+1:]; th = theta[i0:-1]
    r_real = (p_next - th) / np.sqrt(p_next)              # real x -> p_next^-
    r_int = (p_next - 1 - th) / np.sqrt(p_next - 1)       # integer m = p_next - 1
    jr = int(np.argmax(r_real)); ji = int(np.argmax(r_int))
    print(f"{label}: sup real ratio {r_real[jr]:.6f} (x -> {p_next[jr]}^-),  max integer ratio {r_int[ji]:.6f} (m = {p_next[ji]-1})")
    # second largest real
    rr = r_real.copy(); rr[jr] = -1; j2 = int(np.argmax(rr)); print(f"   2nd largest real ratio {rr[j2]:.6f} (x -> {p_next[j2]}^-)")
report(1423, "from 1423")
report(1427, "from 1427")
# min of (x - theta x)/sqrt x at primes (Büthe 1.7: > 0.05), x <= 1e7
r17 = (primes - theta) / np.sqrt(primes); j = int(np.argmin(r17)); print("min (p - theta p)/sqrt p:", r17[j], "at p =", primes[j])
# exact margin at m = 1426 with a high-precision sum
import mpmath
mpmath.mp.dps = 40
t = mpmath.fsum(mpmath.log(int(p)) for p in primes[primes <= 1426])
print("m=1426: 1426 - theta =", mpmath.nstr(1426 - t, 15), " 1.95 sqrt(1426) =", mpmath.nstr(1.95*mpmath.sqrt(1426), 15))
print("x->1427-: 1427 - theta(1426) =", mpmath.nstr(1427 - t, 15), " 1.95 sqrt(1427) =", mpmath.nstr(mpmath.mpf('1.95')*mpmath.sqrt(1427), 15))
# the integer below the threshold (added 2026-11-30): 1423 is prime, and at m = 1422 the inequality fails,
# so 1423 is exactly the threshold for integers
t22 = mpmath.fsum(mpmath.log(int(p)) for p in primes[primes <= 1422])
b22 = mpmath.mpf('1.95')*mpmath.sqrt(1422)
print("m=1422: 1422 - theta =", mpmath.nstr(1422 - t22, 15), " 1.95 sqrt(1422) =", mpmath.nstr(b22, 15),
      " ratio", mpmath.nstr((1422 - t22)/mpmath.sqrt(1422), 10), " inequality fails at m = 1422:", bool(1422 - t22 > b22))
