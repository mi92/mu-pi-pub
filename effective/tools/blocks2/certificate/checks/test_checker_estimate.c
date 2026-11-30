/* test_checker_estimate.c -- white-box test of ../checked_prime_log.h.
 * Statements of ../README.md that are tested here against Arb (FLINT), a library the header does not use:
 *  (A) the anchors: e1_exponent[e] = floor(2^53 log 2^e) (0 <= e < 40), e1_mantissa[j].log_ticks = floor(2^53 log(h/2^17)),
 *      .reciprocal = floor(2^63/h), h = 2^17 + j;
 *  (B) the integer estimate I(p) computed by the header satisfies  -1 < 2^53 log p - I(p) < 5  for every 2 <= p < 2^40.
 * The header is used through the copy checked_prime_log_probe.h, which has one inserted line that exports the estimate
 * (diff ../checked_prime_log.h checked_prime_log_probe.h).
 * (B) is tested on: every p < 2^24; for every one of the 2^17 mantissa anchors h and every shift s = 1..22 the arguments
 * p = h 2^s + d with d = 0, 1, 2^(s-1), 2^s - 2, 2^s - 1 (smallest and largest remainders); 2^k and 2^k +- 1; and
 * NR pseudo-random p in each binade [2^k, 2^(k+1)), k = 24..39.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <mpfr.h>
#include <flint/flint.h>
#include <flint/arb.h>
static uint64_t e1_last_estimate;
#include "checked_prime_log_probe.h"

static arb_t L, Dd; static arf_t lo, hi;
static double dmin = 1e9, dmax = -1e9; static uint64_t argmin, argmax, ntested, nbad;

static void test(uint64_t p) {
    (void)e1_checked_log(p);                             /* libm value; aborts the program if the checker rejects it */
    uint64_t I = e1_last_estimate;
    arb_log_ui(L, p, 128); arb_mul_2exp_si(L, L, 53); arb_sub_ui(Dd, L, I, 128);     /* 2^53 log p - I */
    arb_get_interval_arf(lo, hi, Dd, 64);
    double a = arf_get_d(lo, ARF_RND_DOWN), b = arf_get_d(hi, ARF_RND_UP);
    if (a < dmin) { dmin = a; argmin = p; }
    if (b > dmax) { dmax = b; argmax = p; }
    if (!(a > -1.0 && b < 5.0)) { nbad++; if (nbad < 10) printf("OUTSIDE (-1,5): p=%llu  [%g, %g]\n", (unsigned long long)p, a, b); }
    ntested++;
}
static uint64_t rng = 0x9E3779B97F4A7C15ull;
static uint64_t rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

int main(int argc, char **argv) {
    uint64_t NR = argc > 1 ? strtoull(argv[1], 0, 10) : 1000000;
    arb_init(L); arb_init(Dd); arf_init(lo); arf_init(hi);
    e1_log_init();
    /* (A) anchors */
    uint64_t abad = 0; arb_t x; arb_init(x); fmpz_t f; fmpz_init(f);
    for (unsigned e = 0; e < 40; e++) {
        arb_set_ui(x, 1); arb_mul_2exp_si(x, x, e); arb_log(x, x, 160); arb_mul_2exp_si(x, x, 53); arb_floor(x, x, 160);
        if (!arb_get_unique_fmpz(f, x)) { printf("anchor e=%u: floor not unique\n", e); abad++; continue; }
        if (fmpz_get_ui(f) != e1_exponent[e]) { printf("anchor e=%u differs\n", e); abad++; }
    }
    for (unsigned j = 0; j < E1_ANCHORS; j++) {
        uint64_t h = (uint64_t)E1_ANCHORS + j;
        arb_set_ui(x, h); arb_mul_2exp_si(x, x, -E1_MANTISSA_BITS); arb_log(x, x, 160); arb_mul_2exp_si(x, x, 53); arb_floor(x, x, 160);
        if (!arb_get_unique_fmpz(f, x)) { printf("anchor h=%llu: floor not unique\n", (unsigned long long)h); abad++; continue; }
        if (fmpz_get_ui(f) != e1_mantissa[j].log_ticks) { printf("anchor h=%llu log differs\n", (unsigned long long)h); abad++; }
        unsigned __int128 two63 = ((unsigned __int128)1) << 63;
        if ((uint64_t)(two63 / h) != e1_mantissa[j].reciprocal) { printf("anchor h=%llu reciprocal differs\n", (unsigned long long)h); abad++; }
    }
    printf("(A) anchors: 40 exponent anchors and %d mantissa anchors compared with Arb at 160 bits: %llu differences\n", E1_ANCHORS, (unsigned long long)abad);
    /* (B) estimate */
    for (uint64_t p = 2; p < (1ull << 24); p++) test(p);
    printf("(B) all p in [2, 2^24): tested %llu, min %.6f (p=%llu), max %.6f (p=%llu), outside (-1,5): %llu\n", (unsigned long long)ntested, dmin, (unsigned long long)argmin, dmax, (unsigned long long)argmax, (unsigned long long)nbad);
    for (unsigned s = 1; s <= 22; s++)
        for (uint64_t h = E1_ANCHORS; h < 2ull * E1_ANCHORS; h++) {
            uint64_t base = h << s, w = 1ull << s;
            test(base); test(base + 1); test(base + w / 2); test(base + w - 1); if (w >= 4) test(base + w - 2);
        }
    printf("(B) + structured (every anchor h, every shift s = 1..22, remainders 0, 1, 2^(s-1), 2^s-2, 2^s-1): tested %llu, min %.6f (p=%llu), max %.6f (p=%llu), outside: %llu\n", (unsigned long long)ntested, dmin, (unsigned long long)argmin, dmax, (unsigned long long)argmax, (unsigned long long)nbad);
    for (unsigned k = 1; k < 40; k++) { uint64_t q = 1ull << k; test(q); test(q + 1); if (q > 2) test(q - 1); }
    test((1ull << 40) - 1);
    for (unsigned k = 24; k < 40; k++)
        for (uint64_t i = 0; i < NR; i++) test((1ull << k) + (rnd() & ((1ull << k) - 1)));
    printf("(B) + powers of two and %llu pseudo-random p in each binade 2^24..2^40: tested %llu, min %.6f (p=%llu), max %.6f (p=%llu), outside: %llu\n", (unsigned long long)NR, (unsigned long long)ntested, dmin, (unsigned long long)argmin, dmax, (unsigned long long)argmax, (unsigned long long)nbad);
    e1_log_report();
    printf("RESULT: %s\n", (abad == 0 && nbad == 0) ? "PASS" : "FAIL");
    return (abad || nbad) ? 1 : 0;
}
