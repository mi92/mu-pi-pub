#!/usr/bin/env python3
"""Lane F (A-R680): truncation certificates for cPS 1, cPS 2:
   c * N^m = S * D^{4m} + X^K * Q  (integer polys, K = 4m+1, c = 2^e)  =>  [X^k] N^m D^{-4m} = S_k / c  for k < K."""
from flint import fmpz_poly
N = (fmpz_poly([-1, 1]) * fmpz_poly([-2, 1]))**5 * fmpz_poly([2, -2, 1])**3
D = fmpz_poly([-2, 0, 1])
out = []
for m, e in ((1, 5), (2, 12)):
    A = N**m; B = D**(4*m); K = 4*m + 1; c = 2**e
    # S = c*A/B mod X^K, via inverse of B mod X^K over Q
    from flint import fmpq_poly, fmpq
    Bi = fmpq_poly(B).inv_series_trunc(K) if hasattr(fmpq_poly, 'inv_series_trunc') else None
    # manual series division
    a = [int(x) for x in (c*A).coeffs()] + [0]*K
    b = [int(x) for x in B.coeffs()]
    s = []
    rem = [fmpq(x) for x in a]
    for k in range(K):
        sk = rem[k] / b[0]
        s.append(sk)
        for j in range(len(b)):
            if k + j < len(rem): rem[k + j] -= sk * b[j]
    assert all(x.q == 1 for x in s), s
    S = fmpz_poly([int(x.p) for x in s])
    R = c*A - S*B
    co = [int(x) for x in R.coeffs()]
    assert all(x == 0 for x in co[:K])
    Q = fmpz_poly(co[K:])
    print(f"m={m}: S={S.coeffs()}, S_{4*m}/c = {int(S.coeffs()[4*m])}/{c} = {fmpq(int(S.coeffs()[4*m]), c)}")
    out.append((m, e, K, [int(x) for x in S.coeffs()], [int(x) for x in Q.coeffs()]))
with open('init_data.lean.txt', 'w') as fh:
    for m, e, K, S, Q in out:
        fh.write(f"/-- Truncation certificate for `cPS {m}`: `2^{e} N^{m} = S D^{4*m} + X^{K} Q`. -/\n")
        fh.write(f"def S{m}l : List ℤ := {S}\n")
        fh.write(f"/-- Quotient of the truncation certificate for `cPS {m}`. -/\n")
        fh.write(f"def Q{m}l : List ℤ := {Q}\n\n")
print(open('init_data.lean.txt').read())
