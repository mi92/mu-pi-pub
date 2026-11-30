#!/usr/bin/env python3
"""Sum up the outputs of all_prime_logs (contiguous chunks from 0 to the sieve end), compare the running prime counts and
the running exact sums of the library values with the checkpoint lines (CP) of a sieve report, and compare the number of
logarithm calls of checked sieve runs with the same sieve end against the independent prime count.
usage: summarize_brute.py CHUNK_DIR_OR_FILE SIEVE_REPORT [RUNLOG ...]"""
import sys, glob, re, math, os
chunk_dir, report = sys.argv[1], sys.argv[2]
rows = []
lines = [l for l in open(chunk_dir) if not l.startswith("#")] if os.path.isfile(chunk_dir) else [open(fn).read() for fn in glob.glob(chunk_dir + "/chunk_*.txt")]
for line in lines:
    t = line.split()
    assert len(t) == 28, line
    rows.append(dict(lo=int(t[0]), hi=int(t[1]), n=int(t[2]), sumT=int(t[3]), fail=int(t[4]), maxticks=float(t[5]), argticks=int(t[6]),
                     maxulp=float(t[7]), argulp=int(t[8]), nmp=int(t[9]), mpfail=int(t[10]), hist=list(map(int, t[11:]))))
rows.sort(key=lambda r: r["lo"])
assert rows[0]["lo"] == 0 and all(rows[i + 1]["lo"] == rows[i]["hi"] for i in range(len(rows) - 1)), "chunks not contiguous"
XS = rows[-1]["hi"]
print(f"chunks: {len(rows)}, contiguous, covering every integer below {XS}")
cp = {}
for line in open(report):
    if line.startswith("CP "):
        t = line.split(); cp[int(t[1])] = (int(t[2]), t[3])
def fmt9(M):   # M/2^53 rounded to nearest at 9 decimals, as fmt_fixed(.., 9, 0, ..) of theta_blocks2.c
    q, rem = divmod(M * 10**9, 2**53)
    if rem >= 2**52: q += 1
    s = str(q); return s[:-9] + "." + s[-9:]
n = 0; sT = 0; ok = 0; bad = 0
for r in rows:
    n += r["n"]; sT += r["sumT"]
    if r["hi"] in cp:
        same = (cp[r["hi"]][0] == n and cp[r["hi"]][1] == fmt9(sT))
        ok += same; bad += (not same)
        print(f"  y = {r['hi']:>13d}: pi(y) = {n:>12d}, sum of library values = {fmt9(sT)}   production report: {cp[r['hi']][0]} {cp[r['hi']][1]}   {'SAME' if same else 'DIFFERENT'}")
print(f"checkpoints of the production report matched: {ok}, different: {bad}")
hist = [sum(r["hist"][b] for r in rows) for b in range(17)]
mt = max(rows, key=lambda r: r["maxticks"]); mu = max(rows, key=lambda r: r["maxulp"])
print(f"primes below {XS}: {n}")
print(f"primes with |library value - log p| > 2^-48 (Arb, every prime): {sum(r['fail'] for r in rows)}")
# The pass computes each maximum as an upper bound (Arb, then rounded up to a double) and prints it with %.6f, that is
# rounded to the nearest millionth; the printed number plus one millionth is therefore an upper bound.  (Until 27 Nov
# 2026 these two lines read "<= 16.001969 ticks" and "<= 0.500121 ulp"; the value at p = 2121809 is 0.50012116.)
print(f"largest |library value - log p|: {mt['maxticks']:.6f} ticks of 2^-53 at p = {mt['argticks']} (upper bound as printed by the pass, "
      f"rounded to six decimals; so <= {mt['maxticks'] + 1e-6:.6f}; bound needed: 32)")
print(f"largest error in units in the last place: {mu['maxulp']:.6f} ulp at p = {mu['argulp']} (upper bound as printed by the pass, "
      f"rounded to six decimals; so <= {mu['maxulp'] + 1e-6:.6f})")
print("histogram of the error in ulp, bins of 1/16:", hist)
print(f"primes with error above 1/2 ulp: {sum(hist[8:])} ({sum(hist[8:]) / n:.3e} of all); above 9/16 ulp: {sum(hist[9:])}")
print(f"second library (MPFR, directed rounding) on the primes = 1 mod 1024: {sum(r['nmp'] for r in rows)} checked, {sum(r['mpfail'] for r in rows)} outside 2^-48")
R = math.isqrt(XS - 1)
sv = bytearray([1]) * (R + 1); sv[0:2] = b"\x00\x00"
for i in range(2, math.isqrt(R) + 1):
    if sv[i]: sv[i * i::i] = bytearray(len(sv[i * i::i]))
piR = sum(sv)
print(f"sieve end Xs = {XS}; R = isqrt(Xs - 1) = {R}; pi(R) = {piR}")
print(f"expected number of logarithm calls of a sieve run with this end: (odd primes below Xs) + pi(R) for the list of prime powers + 2 for log 2 = {n - 1 + piR + 2}")
for fn in sys.argv[3:]:
    m = re.search(r"checked (\d+) prime-log calls; direct MPFR fallbacks (\d+)", open(fn).read())
    print(f"  {fn}: checked calls {m[1]}, fallbacks {m[2]}   {'SAME' if int(m[1]) == n - 1 + piR + 2 else 'DIFFERENT'}")
