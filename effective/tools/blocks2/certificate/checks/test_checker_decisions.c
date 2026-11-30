/* test_checker_decisions.c -- black-box test of the UNMODIFIED ../checked_prime_log.h with injected values.
 * The header's call of the library logarithm is redirected (macro) to a value supplied by this program, and its
 * exit() to a longjmp, so that its decision (accept / "Log certificate failure") can be recorded for many (p, value).
 * For each p the supplied values are T/2^53 with T = T_c + j*u, where T_c/2^53 is the double nearest to log p,
 * u = one unit in the last place in ticks of 2^-53, and j runs over all offsets with |j*u| <= 64 ticks (at least -3..3).
 * Expected decision, from an Arb ball for 2^53 log p (a library the header does not use):
 *     accept  <=>  |T - 2^53 log p| <= 32   (i.e. |value - log p| <= 2^-48).
 * Counted: wrong accepts (the dangerous kind), wrong rejects, and how often the header needed its MPFR fallback.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <float.h>
#include <limits.h>
#include <setjmp.h>
#include <mpfr.h>
#include <flint/flint.h>
#include <flint/arb.h>
static double supplied;
static double injected_log(double p) { (void)p; return supplied; }
static jmp_buf jb;
#define log injected_log
#define exit(code) longjmp(jb, 1)
#include "../checked_prime_log.h"
#undef log
#undef exit

static arb_t L, Dd, A; static arf_t lo, hi; static fmpz_t f;
static uint64_t ncases, nacc, nrej, wrong_accept, wrong_reject, undecided, acc_cheap, acc_fallback, skipped;
static double max_acc = 0, min_rej = 1e9;      /* largest accepted |error| and smallest rejected |error| in ticks */

static void test(uint64_t p) {
    arb_log_ui(L, p, 128); arb_mul_2exp_si(L, L, 53);                 /* 2^53 log p */
    double x = arf_get_d(arb_midref(L), ARF_RND_NEAR) * 0x1p-53;      /* double nearest to log p (up to ties, irrelevant here) */
    int ex; frexp(x, &ex); int64_t u = (int64_t)1 << ex;              /* ulp of x in ticks: x in [2^(ex-1), 2^ex) */
    int64_t Tc = (int64_t)(x * 0x1p53);
    int64_t jmax = 64 / u; if (jmax < 3) jmax = 3;
    for (int64_t j = -jmax; j <= jmax; j++) {
        int64_t T = Tc + j * u;
        double v = ldexp((double)T, -53);
        if ((int64_t)(v * 0x1p53) != T || !(v >= 0.5 && v < 32.0)) { skipped++; continue; }   /* not a double of this form */
        arb_sub_ui(Dd, L, (uint64_t)T, 128); arb_abs(A, Dd);
        arb_get_interval_arf(lo, hi, A, 64);
        int expect = arf_cmp_ui(hi, 32) <= 0 ? 1 : (arf_cmp_ui(lo, 32) > 0 ? 0 : -1);
        if (expect < 0) { undecided++; continue; }
        supplied = v;
        uint64_t fb0 = e1_fallbacks;
        int got;
        if (setjmp(jb) == 0) { (void)e1_checked_log(p); got = 1; } else got = 0;
        ncases++;
        double err = arf_get_d(hi, ARF_RND_UP);
        if (got) { nacc++; if (e1_fallbacks > fb0) acc_fallback++; else acc_cheap++; if (err > max_acc) max_acc = err; }
        else { nrej++; double el = arf_get_d(lo, ARF_RND_DOWN); if (el < min_rej) min_rej = el; }
        if (got && !expect) { wrong_accept++; if (wrong_accept < 10) printf("WRONG ACCEPT p=%llu T-Tc=%lld\n", (unsigned long long)p, (long long)(j * u)); }
        if (!got && expect) { wrong_reject++; if (wrong_reject < 10) printf("WRONG REJECT p=%llu T-Tc=%lld\n", (unsigned long long)p, (long long)(j * u)); }
    }
}
static uint64_t rng = 0xD1B54A32D192ED03ull;
static uint64_t rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

int main(int argc, char **argv) {
    uint64_t NR = argc > 1 ? strtoull(argv[1], 0, 10) : 200000;
    arb_init(L); arb_init(Dd); arb_init(A); arf_init(lo); arf_init(hi); fmpz_init(f);
    e1_log_init();
    for (uint64_t p = 2; p < (1ull << 21); p++) test(p);
    printf("all p in [2, 2^21): cases %llu (accepted %llu, rejected %llu), wrong accepts %llu, wrong rejects %llu\n",
           (unsigned long long)ncases, (unsigned long long)nacc, (unsigned long long)nrej, (unsigned long long)wrong_accept, (unsigned long long)wrong_reject);
    for (unsigned k = 21; k < 40; k++)
        for (uint64_t i = 0; i < NR; i++) test((1ull << k) + (rnd() & ((1ull << k) - 1)));
    for (unsigned s = 1; s <= 22; s += 3)
        for (uint64_t h = E1_ANCHORS; h < 2ull * E1_ANCHORS; h += 7) { test((h << s) + (1ull << s) - 1); test(h << s); }
    for (unsigned k = 1; k < 40; k++) { test(1ull << k); test((1ull << k) + 1); if (k > 1) test((1ull << k) - 1); }
    test((1ull << 40) - 1);
    printf("total: cases %llu (accepted %llu: %llu by the integer test, %llu by the MPFR fallback; rejected %llu)\n",
           (unsigned long long)ncases, (unsigned long long)nacc, (unsigned long long)acc_cheap, (unsigned long long)acc_fallback, (unsigned long long)nrej);
    printf("largest accepted |error| <= %.6f ticks; smallest rejected |error| >= %.6f ticks; skipped (not representable) %llu; undecided by the reference %llu\n",
           max_acc, min_rej, (unsigned long long)skipped, (unsigned long long)undecided);
    printf("wrong accepts %llu, wrong rejects %llu\n", (unsigned long long)wrong_accept, (unsigned long long)wrong_reject);
    /* the domain limits of the header */
    int dom = 0;
    supplied = 1.0; if (setjmp(jb) == 0) { (void)e1_checked_log(1); } else dom++;
    supplied = 27.7; if (setjmp(jb) == 0) { (void)e1_checked_log(1ull << 40); } else dom++;
    supplied = NAN; if (setjmp(jb) == 0) { (void)e1_checked_log(97); } else dom++;
    supplied = 32.0; if (setjmp(jb) == 0) { (void)e1_checked_log(97); } else dom++;
    printf("domain: p = 1, p = 2^40, value NaN, value 32.0 rejected: %d of 4\n", dom);
    printf("RESULT: %s\n", (wrong_accept == 0 && wrong_reject == 0 && undecided == 0 && dom == 4) ? "PASS" : "FAIL");
    return (wrong_accept || wrong_reject || undecided || dom != 4) ? 1 : 0;
}
