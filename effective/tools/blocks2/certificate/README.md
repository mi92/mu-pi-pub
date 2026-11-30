# Certificate for the finite prime tables in Theorem E1

*Provenance.* The checker, this description with its proof, the driver and the records in `results/` come from an independent audit of the submission bundle, made by a second AI agent at the authors' request (26 November 2026), and are kept as delivered; "I" below is the auditor. Two passages were adapted on 27 November: this paragraph, and the one on `verify_assembly_e1.py`. How the authors checked the certificate (tests of the checker against a second library, a repetition of the three runs, and a pass over all primes with a program that shares nothing with the checker) is in [checks/README.md](checks/README.md).

Theorem E1 asserts that $|\pi-a/b|>b^{-6.0455}$ for every integer $a$ and every integer $b\ge2$. The finite computation uses system-library values of $\log p$. The 26 November submission bundle provided a test at 279,988 arguments. The calculation needs an absolute error of at most $2^{-48}$ for each term, including terms reused in prime-power sums. A sample leaves open whether the accumulated error at some block exceeds its outward margin.

The checker in this directory tests the **actual value returned to the accumulator** every time the sieve takes a contributing logarithm. It uses a rigorously enclosed approximation followed, if necessary, by a directed MPFR logarithm. An inconclusive check stops the run. The sieve then uses its original exact sums, margins and directed conversion to decimal. This is a finite computer-assisted certificate outside Lean.

## Recorded result, 26 November 2026

All three regenerations completed. I compared every numerical row, byte for byte, with the files consumed by a fresh run of the bundle’s unmodified E1 verifier. The comparison skips timestamped comment headers. The original ZIP distributed the generator and reports. The two sides of this comparison are actual table files from the checked regeneration and the audit assembly. The verifier checked the middle range with 256-bit Arb arithmetic and confirmed its handoff to the Lean threshold. [Data digests and all-row comparison](results/row-comparison.txt) · [Verification record](results/verification.txt) · [Full E1 assembly](results/assembly-e1.log)

| Table | Integer $n$ covered | Identical data rows | Prime-log calls checked | Direct MPFR fallbacks |
|---|---|---:|---:|---:|
| R1 | $10^7$ through $10^8-1$ | 2,302,587 | 21,338,596 | 0 |
| R2 | $10^8$ through $10^{11}$ | 3,453,882 | 15,581,057,188 | 0 |
| R3 | $10^{11}+1$ through $10^{14}$ | 2,302,589 | 15,581,057,188 | 0 |

The total is 8,059,058 rows and 31,183,452,972 checked calls. A prime can appear in several runs and in the prime-power correction list. The largest computed majorant on the relevant nodes has reported enclosure $6.045435237\pm9.63\times10^{-11}$, with the maximizing block $42{,}140{,}967\le n\le42{,}141{,}008$. Its upper endpoint $6.0454352370963$ is strictly below $6.045436$ and $6.0455$. The E1 tail cutoff passed. Only the E1 maximum and its tail-coverage check are used here. The additional threshold lines at the end of this E1-mode log are diagnostics. Table 5 uses a separate run.

For $2\le b<q_K$, the paper’s continued-fraction certificate covers every exponent $\mu>3.4293$. The directed check gives $\log q_K>90109131.406$, the lower bound passed to the middle-range assembly. The latter covers $q_K\le b<10^{122680112076457}$. The Lean theorem `pi_effective_6_0455_from` covers the endpoint and all larger $b$ under the four published prime estimates stated in the paper. Together these give E1 with its strict inequality for every integer $b\ge2$. [Continued-fraction check](results/continued-fraction.log)

## Why each accepted value meets the bound

Use integer ticks of size $1/Q$, where $Q=2^{53}$. At startup, two 128-bit directed MPFR logarithms certify each of the following integer floors. Both endpoints of the scaled interval must have the same floor.

- $A_e=\lfloor Q\log(2^e)\rfloor$ for $0\le e<40$.
- $C_h=\lfloor Q\log(h/H)\rfloor$ for $H\le h<2H$, with $H=2^{17}$.

The arguments are exactly representable dyadics. The only other stored quantity for each $h$ is the exact integer quotient $v_h=\lfloor 2^{63}/h\rfloor$. [GNU MPFR 4.2.2, rounding of logarithms](https://www.mpfr.org/mpfr-4.2.2/mpfr.html#Transcendental-Functions)

1. For an input $2\le p<2^{40}$, take $e=\lfloor\log_2 p\rfloor$ by its highest set bit. If $e\ge17$, let $s=e-17$ and write $p=2^s h+d$ with $0\le d<2^s$. If $e<17$, use $h=p2^{17-e}$, $s=d=0$. In both cases $p=2^e(h/H)(1+r)$ with $r=d/(2^s h)<2^{-17}$.
2. Put $u=Qr$ and $t=\lfloor d v_h/2^{10+s}\rfloor$. The reciprocal truncation reduces $u$ by less than $2^{-10}$ before the final floor, so $0\le u-t<1+2^{-10}$.
3. Set $F(x)=x-x^2/(2Q)$. Integration of $1/(1+x)=1-x+x^2/(1+x)$ gives $0\le Q\log(1+r)-F(u)\le Qr^3/3<4/3$. Also $0\le F(u)-F(t)\le u-t$ since $0\le F'\le1$ in this range.
4. Compute the integer $I=A_e+C_h+t-\lfloor t^2/(2Q)\rfloor$. The two anchor floors lose less than two ticks in total. Rounding the square down can raise $I$ by less than one tick. Thus $-1<Q\log p-I<2+(1+2^{-10})+4/3<5$. All products used here fit in the unsigned 128-bit temporaries. In particular $s\le22$, $d<2^{22}$, $v_h\le2^{46}$ and $t<2^{36}$. The anchor sum plus $t$ is below $Q(40\log2+2^{-17})<2^{58}$, and the subtracted square term is at most $t$.
5. For the returned binary64 value $x$, check $1/2\le x<32$. Then $T=Qx$ is an exact integer. If $|T-I|\le27$, the triangle inequality gives $|T-Q\log p|<32$. Otherwise, evaluate $Q\log p$ with MPFR directly in both rounding directions and require the entire interval to lie in $[T-32,T+32]$. Each accepted $x$ therefore satisfies $|x-\log p|\le32/Q=2^{-48}$.

For a block endpoint formed from $N$ signed terms, counted with multiplicities, the triangle inequality gives a total error of at most $32N$ ticks. Each endpoint has at most $4K-2$ terms of the form $\theta(y)$ and one $\psi(y)$, with $K\le10^4$ and all sieve arguments below $2^{39}$. Both the number of primes and the number of prime powers up to $y$ are at most $y$. Thus $N<2^{55}$ and even the sum of the absolute tick values is below $2^{113}$, within the signed 128-bit accumulator. The original fixed-point sieve adds $132N$ or $140N$ ticks outward to the exact sum of its binary64 inputs and prints each endpoint with outward rounding. The certificate covers the prime logarithms entering both $\theta$ and the prime powers in $\psi-\theta$. The remaining library logarithm in the generator estimates an allocation size.

## Reproduction

Use the companion repository of the 26 November bundle. The driver needs a C11 compiler with 128-bit integer support on an LP64 machine, `patch`, GMP/MPFR development files, and the dependencies in the companion repository’s `requirements.txt`. The recorded run used Apple clang 17.0.0 on arm64 (`-std=gnu11 -O3 -mcpu=apple-m1`), MPFR 4.2.2, Python 3.12.12, python-flint 0.9.0 with FLINT 3.6.0, and NumPy 2.5.2. The portable reproduction uses `-std=c11 -O3`. From the companion repository root, using the Python environment with those dependencies, run

```sh
python effective/tools/blocks2/certificate/reproduce.py --bundle . --output /tmp/e1-reproduction
```

The reviewed `theta_blocks2.c` has SHA-256 `8902e3f958d467e1ffb0e0d94ac1f59926ba87bdb4e245f07bb3eb8c2528a767`. Applying the supplied patch gives `a397c5619e0bedb82fb754db614e4bf687b46c99c39f13799581aa08e1e68348`. The separate checker header has SHA-256 `acc03ce01dd4aa515e643aaab2d0a2cc4141e88f3dfd4a3d6c7d834d24eae929`.

The included `verify_assembly_e1.py` is a byte-for-byte copy of `effective/tools/verify_assembly.py` as it was in the bundle of 26 November (SHA-256 `536871fd7db2bec95e0bd9a4ffc520a4ef86c2ac8ec70b991d67bc700f25bf69`). The driver uses that copy in E1 mode so the archived calculation remains reproducible. The program itself was corrected on 27 November: the cap in its table of $b_0$, which Theorem E1 does not use, now takes an upper bound, and an assertion on the tail was added, which holds in the E1 run (`effective/README.md`, last section).

For an unpacked submission staging directory, pass its path to `--bundle`. The output directory must be new or empty. The tables occupy about 650 MB. `--help` describes nonstandard MPFR installations and the read-only `--verify-existing` check. The historical sieve source is preserved so the patch can be reviewed against the exact program that produced the earlier tables. Its inherited comment about an assumed one-ulp bound also appears in its output headers. The checker establishes the absolute bound above, and the per-run logs record completion.

A differing system logarithm can change the last digits of a regenerated row within its certified interval. Use `--allow-different-data` to run and validate a complete new assembly on those new intervals. The recorded run above uses precisely the three digests in `results/row-comparison.txt`.
