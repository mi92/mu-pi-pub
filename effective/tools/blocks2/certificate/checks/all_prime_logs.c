/* all_prime_logs.c -- independent brute-force check of the library logarithm at every prime of a range.
 * It shares no code and no method with the checker ../checked_prime_log.h: own segmented sieve, and for
 * EVERY prime p in [LO, HI) a ball for log p from Arb (FLINT) at 96 bits, no table, no approximation of my own.
 *
 * For each prime p:  x = log((double)p)  (the libm value the sieve theta_blocks2.c uses),  T = x * 2^53 (exact integer,
 * since 0.5 <= x < 32),  D = 2^53 log p - T  as an Arb ball.  PASS for p iff  sup|D| <= 32, i.e. |x - log p| <= 2^-48.
 * Every 512th residue class (p = 1 mod 1024) is checked a second time with MPFR (directed rounding, 64 bits).
 * Output (one line): LO HI  #primes  sum of T (decimal, exact)  #fail  max|D| in ticks (an upper bound)  its p
 *                    max |D|/ulp(x) (an upper bound)  its p  #MPFR-checked  #MPFR-fail  histogram of |D|/ulp in 16 bins of 1/16
 *                    The two maxima are computed rounded up and PRINTED with %.6f, i.e. rounded to the nearest millionth.
 * usage: all_prime_logs LO HI      (LO, HI even, 0 <= LO < HI <= 2^40; the prime 2 is counted when LO = 0)
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <mpfr.h>
#include <flint/flint.h>
#include <flint/arb.h>

typedef unsigned __int128 u128;
#define SEG (1u << 22)            /* integers per segment */

static uint64_t nprimes, nfail, nmp, nmpfail, hist[17];
static u128 sumT;
static double maxticks, maxulp; static uint64_t argticks, argulp;
static arb_t L, Dd; static arf_t ub; static mpfr_t ma, mlo, mhi;

static void check_prime(uint64_t p) {
    double x = log((double)p);
    if (!(x >= 0.5 && x < 32.0)) { fprintf(stderr, "value out of range at %llu\n", (unsigned long long)p); exit(3); }
    uint64_t T = (uint64_t)(x * 0x1p53);                 /* exact */
    int ex; frexp(x, &ex);                                /* x in [2^(ex-1), 2^ex): ulp = 2^(ex-53) = 2^ex ticks */
    double ulp_ticks = ldexp(1.0, ex);
    arb_log_ui(L, p, 96);
    arb_mul_2exp_si(L, L, 53);
    arb_sub_ui(Dd, L, T, 96);
    arb_get_abs_ubound_arf(ub, Dd, 64);
    if (arf_cmp_ui(ub, 32) > 0) { nfail++; fprintf(stderr, "FAIL p=%llu\n", (unsigned long long)p); }
    double d = arf_get_d(ub, ARF_RND_UP);
    if (d > maxticks) { maxticks = d; argticks = p; }
    double r = d / ulp_ticks;
    if (r > maxulp) { maxulp = r; argulp = p; }
    int b = (int)(r * 16.0); if (b > 16) b = 16; hist[b]++;
    nprimes++; sumT += T;
    if ((p & 1023) == 1) {                               /* second library on a subset */
        mpfr_set_ui(ma, p, MPFR_RNDN);
        mpfr_log(mlo, ma, MPFR_RNDD); mpfr_log(mhi, ma, MPFR_RNDU);
        mpfr_mul_2ui(mlo, mlo, 53, MPFR_RNDD); mpfr_mul_2ui(mhi, mhi, 53, MPFR_RNDU);
        mpfr_sub_ui(mlo, mlo, T, MPFR_RNDD); mpfr_sub_ui(mhi, mhi, T, MPFR_RNDU);   /* T < 2^58, results exact enough: directed */
        nmp++;
        if (mpfr_cmp_si(mlo, -32) < 0 || mpfr_cmp_si(mhi, 32) > 0) { nmpfail++; fprintf(stderr, "MPFR FAIL p=%llu\n", (unsigned long long)p); }
    }
}

static void print_u128(u128 v) {
    char buf[64]; int n = 0;
    if (!v) { printf("0"); return; }
    while (v) { buf[n++] = (char)('0' + (int)(v % 10)); v /= 10; }
    while (n) putchar(buf[--n]);
}

int main(int argc, char **argv) {
    if (argc != 3) { fprintf(stderr, "usage: %s LO HI\n", argv[0]); return 1; }
    uint64_t LO = strtoull(argv[1], 0, 10), HI = strtoull(argv[2], 0, 10);
    if ((LO & 1) || (HI & 1) || LO >= HI || HI > (1ull << 40)) { fprintf(stderr, "need LO < HI even, HI <= 2^40\n"); return 1; }
    arb_init(L); arb_init(Dd); arf_init(ub); mpfr_inits2(64, ma, mlo, mhi, (mpfr_ptr)0);
    /* base primes up to sqrt(HI) */
    uint64_t R = (uint64_t)sqrt((double)HI) + 2;
    while (R * R > HI + 2 * R) R--;                       /* any R with R^2 >= HI works; keep it small */
    while (R * R < HI) R++;
    char *sm = calloc(R + 1, 1); uint64_t *bp = malloc(sizeof(uint64_t) * (R / 2 + 16)); uint64_t nb = 0;
    for (uint64_t i = 3; i <= R; i += 2) {
        if (sm[i]) continue;
        bp[nb++] = i;
        for (uint64_t j = i * i; j <= R; j += 2 * i) sm[j] = 1;
    }
    free(sm);
    unsigned char *seg = malloc(SEG / 2);
    if (LO == 0) check_prime(2);
    for (uint64_t s = LO; s < HI; s += SEG) {
        uint64_t e = s + SEG < HI ? s + SEG : HI;        /* odd numbers s+1, s+3, ..., < e ; index i <-> s + 2i + 1 */
        uint64_t len = (e - s) / 2;
        memset(seg, 1, len);
        if (s == 0) seg[0] = 0;                           /* 1 is not a prime */
        for (uint64_t k = 0; k < nb; k++) {
            uint64_t q = bp[k];
            if (q * q >= e) break;
            uint64_t m = q * q;
            if (m < s + 1) { m = ((s + 1 + q - 1) / q) * q; if (!(m & 1)) m += q; }
            for (uint64_t i = (m - s - 1) / 2; i < len; i += q) seg[i] = 0;
        }
        for (uint64_t i = 0; i < len; i++) if (seg[i]) check_prime(s + 2 * i + 1);
    }
    printf("%llu %llu %llu ", (unsigned long long)LO, (unsigned long long)HI, (unsigned long long)nprimes);
    print_u128(sumT);
    printf(" %llu %.6f %llu %.6f %llu %llu %llu", (unsigned long long)nfail, maxticks, (unsigned long long)argticks, maxulp,
           (unsigned long long)argulp, (unsigned long long)nmp, (unsigned long long)nmpfail);
    for (int b = 0; b <= 16; b++) printf(" %llu", (unsigned long long)hist[b]);
    printf("\n");
    return nfail || nmpfail ? 4 : 0;
}
