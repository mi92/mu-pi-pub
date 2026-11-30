#ifndef E1_CHECKED_PRIME_LOG_H
#define E1_CHECKED_PRIME_LOG_H

#include <float.h>
#include <limits.h>
#include <math.h>
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

_Static_assert(FLT_RADIX == 2 && DBL_MANT_DIG == 53 && sizeof(unsigned long) == 8,
               "The block accumulator uses binary64 and LP64");
enum { E1_MANTISSA_BITS = 17, E1_ANCHORS = 1 << E1_MANTISSA_BITS };
typedef struct { uint64_t log_ticks, reciprocal; } E1Anchor;
static E1Anchor e1_mantissa[E1_ANCHORS];
static uint64_t e1_exponent[40];
static mpfr_t e1_input, e1_lower, e1_upper;
static uint64_t e1_calls, e1_fallbacks;

static void e1_abort(const char *reason, uint64_t p) {
    fprintf(stderr, "Log certificate failure at %llu: %s\n", (unsigned long long)p, reason);
    exit(EXIT_FAILURE);
}

/* e1_input is an exact dyadic. Both endpoints must give the same integer floor. */
static uint64_t e1_anchor_floor(void) {
    mpfr_log(e1_lower, e1_input, MPFR_RNDD);
    mpfr_log(e1_upper, e1_input, MPFR_RNDU);
    mpfr_mul_2ui(e1_lower, e1_lower, 53, MPFR_RNDD);
    mpfr_mul_2ui(e1_upper, e1_upper, 53, MPFR_RNDU);
    unsigned long lower = mpfr_get_ui(e1_lower, MPFR_RNDD);
    unsigned long upper = mpfr_get_ui(e1_upper, MPFR_RNDD);
    if (lower != upper) e1_abort("ambiguous anchor floor", 0);
    return lower;
}

static void e1_log_init(void) {
    mpfr_inits2(128, e1_input, e1_lower, e1_upper, (mpfr_ptr)0);
    for (unsigned e = 0; e < 40; ++e) {
        mpfr_set_ui_2exp(e1_input, 1, e, MPFR_RNDN);
        e1_exponent[e] = e1_anchor_floor();
    }
    for (unsigned j = 0; j < E1_ANCHORS; ++j) {
        unsigned h = E1_ANCHORS + j;
        mpfr_set_ui_2exp(e1_input, h, -E1_MANTISSA_BITS, MPFR_RNDN);
        e1_mantissa[j].log_ticks = e1_anchor_floor();
        e1_mantissa[j].reciprocal = (UINT64_C(1) << 63) / h;
    }
}

/* One tick is 2^-53. The absolute analytic error of 'estimate' is < 5 ticks. */
static double e1_checked_log(uint64_t p) {
    if (p < 2 || p >= (UINT64_C(1) << 40)) e1_abort("outside certified domain", p);
    unsigned e = 63u - (unsigned)__builtin_clzll(p);
    unsigned shift = e > E1_MANTISSA_BITS ? e - E1_MANTISSA_BITS : 0;
    uint64_t h = e >= E1_MANTISSA_BITS ? p >> shift : p << (E1_MANTISSA_BITS - e);
    uint64_t remainder = e > E1_MANTISSA_BITS ? p - (h << shift) : 0;
    const E1Anchor *anchor = &e1_mantissa[h - E1_ANCHORS];
    uint64_t t = (uint64_t)(((__uint128_t)remainder * anchor->reciprocal) >> (10 + shift));
    uint64_t square = (uint64_t)(((__uint128_t)t * t) >> 54);
    uint64_t estimate = e1_exponent[e] + anchor->log_ticks + t - square;
    e1_last_estimate = estimate;                       /* PROBE (inserted for test_checker_estimate.c) */
    double value = log((double)p);
    if (!(value >= 0.5 && value < 32.0)) e1_abort("unexpected log value", p);
    uint64_t ticks = (uint64_t)(value * 0x1p53);
    uint64_t distance = ticks > estimate ? ticks - estimate : estimate - ticks;
    ++e1_calls;
    if (distance > 27) {
        /* The cheap test was inconclusive. Check the original budget directly. */
        ++e1_fallbacks;
        mpfr_set_ui(e1_input, p, MPFR_RNDN);
        mpfr_log(e1_lower, e1_input, MPFR_RNDD);
        mpfr_log(e1_upper, e1_input, MPFR_RNDU);
        mpfr_mul_2ui(e1_lower, e1_lower, 53, MPFR_RNDD);
        mpfr_mul_2ui(e1_upper, e1_upper, 53, MPFR_RNDU);
        if (mpfr_cmp_ui(e1_lower, ticks - 32) < 0 || mpfr_cmp_ui(e1_upper, ticks + 32) > 0)
            e1_abort("system log exceeds the proved 32-tick budget", p);
    }
    return value;
}

static void e1_log_report(void) {
    fprintf(stderr, "MPFR %s; checked %llu prime-log calls; direct MPFR fallbacks %llu\n",
            mpfr_get_version(), (unsigned long long)e1_calls, (unsigned long long)e1_fallbacks);
}
#endif
