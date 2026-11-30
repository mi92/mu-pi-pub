# Checks of the certificate (26 and 27 November 2026)

The certificate of the parent directory (`../README.md`) makes the generator of the three block tables prove
|x − log p| ≤ 2⁻⁴⁸ for every library value x of a prime logarithm before it is added. This directory records how that
certificate was checked by the authors, and an independent confirmation of the fact it certifies. One tick is 2⁻⁵³.

| check | files | result |
|---|---|---|
| the proof in `../README.md`, steps 1–5, read against `../checked_prime_log.h` | | correct: −1 < 2⁵³ log p − I < 4.34 for the integer estimate I of the header |
| the anchors of the header against Arb (FLINT), a library the header does not use | `test_checker_estimate.c` → `out/test_checker_estimate.out` | 40 + 131 072 anchors, no difference |
| the estimate I against Arb | same | 47 064 179 arguments (every p < 2²⁴; every anchor with every shift and the extreme remainders; 10⁶ pseudo-random p in each binade up to 2⁴⁰): 2⁵³ log p − I in [−0.968, 4.224], none outside (−1, 5) |
| decisions of the unmodified header on supplied values (the library logarithm replaced by a macro, `exit` by a `longjmp`) | `test_checker_decisions.c` → `out/test_checker_decisions.out` | 48 571 407 cases: no wrong accept, no wrong reject; largest accepted error 31.999998 ticks, smallest rejected 32.000002 |
| the three runs repeated (bundle source + `../prime-log-check.patch` + header; the six arguments of `../reproduce.py`) | `rerun/R{1,2,3}-run.log`, `rerun/R{1,2,3}-report.txt`, `rerun/row_comparison.txt` | 21 338 596 + 15 581 057 188 + 15 581 057 188 values checked, no fallback; all 8 059 058 data rows identical to the tables of the first production run (21/22 October), which the recorded assemblies read; the reports equal `../../report_R{1,2,3}.txt` apart from the timing lines |
| the driver on the repeated runs: `../reproduce.py --verify-existing` with the tables of the first production run as reference, after the E1 assembly of `../verify_assembly_e1.py` on the regenerated tables | `rerun/assembly-e1.log`, `rerun/verification.txt` | eight lines `PASS`, the last one "all certified data rows match the archived assembly inputs"; the assembly log equals `../results/assembly-e1.log` line for line apart from the run times ([6.045435237 +/- 9.63e-11], tail handoff certified) |
| an independent pass over all primes | `all_prime_logs.c`, `run_all_primes.sh`, `summarize_brute.py` → `out/all_primes_*.txt` | below |

## The independent pass

`all_prime_logs.c` shares no code and no method with the checker: its own segmented sieve, and for **every** prime p
below the sieve end the library value x, T = 2⁵³x (an exact integer) and an Arb ball of 96 bits for 2⁵³ log p; a prime
passes if |T − 2⁵³ log p| ≤ 32. Every prime ≡ 1 mod 1024 is checked a second time with MPFR in directed rounding.

- 15 581 005 661 primes below 400 000 000 128 (the sieve end of R2 and R3; R1 ends at 400 000 128): **none outside
  2⁻⁴⁸**. Largest error 16.002 ticks (at p = 139 030 831 573; the bound needed is 32). In units in the last place the
  largest error is 0.500121 (0.50012116 at p = 2 121 809, where a unit is 16 ticks; at the former prime it is 32 ticks
  and the error 0.500062 units); 502 265 values are off by more than half a unit, none by more than 9/16. The pass
  computes these maxima as upper bounds and prints them rounded to six decimals, so the bounds are 16.001970 ticks
  and 0.500122 units; the paper says 0.50013. MPFR on 30 434 225
  of the primes: none outside.
- The running prime counts and the running exact sums of the library values agree with the 13 checkpoints
  y = 10¹⁰, …, 4·10¹¹ of `../../report_R2.txt` (the sums to all nine printed decimals).
- The number of values checked in each sieve run is (odd primes below the sieve end) + π(R) for the list of prime
  powers + 2 for log 2, with R = 632 455, π(R) = 51 526 for R2 and R3 and R = 20 000, π(R) = 2262 for R1: exactly the
  counts in the run logs, here and in `../results/`.

Since the library function returns the same value for the same argument, this pass covers the values of the runs of
21/22 October as long as the library is the same; the row-for-row identity of the tables makes the certificate
independent of that.

## Running them

With the headers and libraries of GMP, MPFR and FLINT under `$E` (here: MPFR 4.2.2, FLINT 3.3.1; Apple M1 Max,
macOS 26.2, Apple clang 17.0.0):

```sh
for p in test_checker_estimate test_checker_decisions all_prime_logs; do
  cc -O3 -I$E/include $p.c -o $p -L$E/lib -lflint -lmpfr -lgmp -Wl,-rpath,$E/lib -lm; done
./test_checker_estimate 1000000                       # 20 s
./test_checker_decisions 200000 2> /dev/null          # 4 min; the rejected cases print the header's message to stderr
sh run_all_primes.sh                                  # 15 min on five cores
python3 summarize_brute.py out ../../report_R2.txt rerun/R2-run.log rerun/R3-run.log
```

`checked_prime_log_probe.h` is `../checked_prime_log.h` with one inserted line that exports the estimate
(`diff ../checked_prime_log.h checked_prime_log_probe.h`). The summaries in `out/` were made from the chunk outputs
collected in `out/all_primes_below_400000000128_chunks.txt` and `out/all_primes_below_400000128.txt`. The three
regenerated tables (650 MB) are not kept; `rerun/row_comparison.txt` has their digests.

## Correction of 27 November 2026 in this directory

`out/all_primes_summary.txt` and `out/all_primes_summary_R1.txt` said "<= 16.001969 ticks" and "<= 0.500121 ulp". These
numbers are the upper bounds as the pass printed them, rounded to the nearest millionth, and the second is below the
value at p = 2 121 809 (0.50012116). `summarize_brute.py` now prints them as what they are, with the bound one
millionth higher, and both summaries were made again from the stored outputs of the pass; no other line changed. The
comment at the head of `all_prime_logs.c` says the same. The test that matters, no prime outside 2⁻⁴⁸, is an exact
comparison inside the pass and is not affected. (Found while following up a remark of the second audit on the corresponding sentence of the paper.)

## Changes to the delivered files

`../README.md`: the paragraph "Provenance" was added (27 November; it says since the same day that the audit was made by an
AI agent) and the paragraph on `verify_assembly_e1.py` adapted (27 November).
All other files of the parent directory and of `../results/` are as delivered.
