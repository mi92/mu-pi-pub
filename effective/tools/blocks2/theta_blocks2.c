/* theta_blocks2.c -- A-R680 phase 4 (orchestrator, 2026-10-21/22): generalisation of lane A's theta_blocks.c.
 * CHANGES: (1) block start NLO, width w = WNUM/WDEN - 1 and the window count are command-line parameters; (2) the number of
 * windows is per block, K_j = min(Kmax, floor(sqrt(n_lo)/2)) (admissible for every n in the block); (3) HYBRID mode when
 * 4*NHI > X: a window k of a block j is taken exactly iff its largest query floor(b_k n_hi) <= X, i.e. iff k >= k0(j)
 * (per family; k0 = number of excluded small-k windows), and psi(4n) exactly iff 4 n_hi <= X; the file reports per block
 * K_j, psi_exact, k0_beta, k0_betaprime and the EXACT PARTIAL SUMS over the included terms (with the margin), so that an
 * analytic bound for the excluded terms can be added by the consumer (verify_assembly.py).  Original header follows.
 *
 *
 * Exact Chebyshev theta up to X (segmented sieve of Eratosthenes, odd numbers only, bit-packed segments of 2^26
 * integers) and rigorous two-sided bounds for the K2H multiplier (Lean: K2H/MultRate.lean, log_PhiK_eq/log_DmultK_eq)
 *   L_n^{(K)} = log D_n^{(K)} = psi(4n) - sum_{k<K}    [theta(3n/(3k+2)) - theta(4n/(4k+3))]
 *                                      - sum_{1<=k<K} [theta(5n/(5k+1)) - theta(4n/(4k+1))]      (integer division)
 * on the geometric blocks n_j = floor(1e7 (1+w)^j), w = 1e-5, block j = [n_j, n_{j+1}-1] (last block clamped to NHI):
 *   L+_j = psi(4 n_hi) - sum_k [theta(b_k(n_lo)) - theta(a_k(n_hi))]   >=  L_n  for all n in the block,
 *   L-_j = psi(4 n_lo) - sum_k [theta(b_k(n_hi)) - theta(a_k(n_lo))]   <=  L_n,
 * (theta, psi and all endpoints b_k(n) = floor(c n), a_k(n) nondecreasing in n).
 *
 * ARITHMETIC.  Each term log p is the libm double fl(log p).  For p >= 2, fl(log p) >= 0.69 has exponent >= -1, hence is
 * an integer multiple of 2^-53, and it is < 2^5; so t_p = fl(log p)*2^53 is an EXACT int64 and all sums (theta, psi,
 * block combinations) are done EXACTLY in __int128 fixed point (scale 2^53).  The only rounding is libm log, assumed
 * <= 1 ulp, i.e. |fl(log p) - log p| <= 2^-48 (log p < 32).  Error of a bound built from N log-terms: <= N 2^-48.
 * Margin actually applied (the brief's formula, larger): N (4 eps B + 2^-48) = (4B+32) N 2^-53, eps = 2^-53, B >= log(4 n_hi)
 * >= max|term|: B = 25 if 4 n_hi <= 7.2e10 (< e^25), else B = 27 (X < 5.32e11 < e^27).
 * Decimal output from the exact int128 values with directed rounding (upper bounds up, lower bounds down).
 * A Neumaier-compensated double running theta is kept as a cross-check (compared at segment ends and checkpoints).
 *
 * QUERIES.  Each of the 4K-1 constants c = a/b (4; 3/(3k+2), 4/(4k+3), k<K; 5/(5k+1), 4/(4k+1), 1<=k<K) gives two
 * monotone streams j -> floor(a m_j / b), m_j in {n_lo(j), n_hi(j)}.  Per segment [S,E) a rank structure (per-word
 * prefix counts + popcount) and the per-prime cumulative sum P[] answer theta(y), S <= y < E, in O(1); every stream
 * consumes its run of points that fall in the segment.  Nothing but per-block accumulators is stored.
 *
 * usage: theta_blocks X NHI K blocks_out.txt [report_out.txt]
 * compile: clang -O3 -mcpu=apple-m1 -o theta_blocks theta_blocks.c -lm      (single thread)
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <sys/time.h>
#include <sys/resource.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

#define LSEG (1ull << 26)          /* integers per segment (bits per segment = LSEG/2) */
#define SC 9007199254740992.0      /* 2^53 */
/* margin multiplier (4B+32): B = 25 if 4*nhi <= 7.2e10 (< e^25), else 27 (requires X < 5.32e11 < e^27) */
#define MARGC(nhi) ((4ull * (uint64_t)(nhi) <= 72000000000ull) ? 132 : 140)
static uint64_t NLO, WNUM, WDEN;   /* first block start; 1 + w = WNUM/WDEN (command line) */
#define TILE 4096                  /* j-tile for segment 0 */

static double wall_now(void) { struct timeval tv; gettimeofday(&tv, NULL); return tv.tv_sec + 1e-6 * tv.tv_usec; }
static double cpu_now(void) {
    struct rusage ru; getrusage(RUSAGE_SELF, &ru);
    return ru.ru_utime.tv_sec + 1e-6 * ru.ru_utime.tv_usec + ru.ru_stime.tv_sec + 1e-6 * ru.ru_stime.tv_usec;
}
static uint64_t isqrt64(uint64_t n) {
    uint64_t r = (uint64_t)sqrt((double)n);
    while (r * r > n) r--;
    while ((r + 1) * (r + 1) <= n) r++;
    return r;
}
static void *xmalloc(size_t n) { void *p = malloc(n); if (!p) { fprintf(stderr, "out of memory (%zu)\n", n); exit(2); } return p; }
static void *xcalloc(size_t n, size_t s) { void *p = calloc(n, s); if (!p) { fprintf(stderr, "out of memory\n"); exit(2); } return p; }

/* ---------- exact decimal output of i128 fixed point (value = M / 2^53) ---------- */
static int u128_to_str(u128 v, char *buf) {
    const uint64_t B18 = 1000000000000000000ull;
    uint64_t parts[3]; int np = 0, len;
    do { parts[np++] = (uint64_t)(v % B18); v /= B18; } while (v && np < 3);
    len = sprintf(buf, "%llu", (unsigned long long)parts[np - 1]);
    for (int i = np - 2; i >= 0; i--) len += sprintf(buf + len, "%018llu", (unsigned long long)parts[i]);
    return len;
}
/* M/2^53 with `fd` decimals, rounded in direction dir (+1 up, -1 down, 0 nearest) */
static void fmt_fixed(i128 M, int fd, int dir, char *out) {
    if (M < 0) { out[0] = '-'; fmt_fixed(-M, fd, -dir, out + 1); return; }
    u128 U = (u128)M, p10 = 1;
    for (int i = 0; i < fd; i++) p10 *= 10;
    u128 Z = U * p10;                                      /* callers guarantee no overflow (U < 2^90, fd <= 16) */
    u128 q = Z >> 53, rem = Z & ((((u128)1) << 53) - 1);
    if (dir > 0 && rem) q += 1;
    if (dir == 0 && rem >= (((u128)1) << 52)) q += 1;
    char zb[64]; int zl = u128_to_str(q, zb);
    if (fd == 0) { strcpy(out, zb); return; }
    if (zl <= fd) {                                         /* 0.000ddd */
        int k = 0; out[k++] = '0'; out[k++] = '.';
        for (int i = 0; i < fd - zl; i++) out[k++] = '0';
        memcpy(out + k, zb, zl); out[k + zl] = 0; return;
    }
    memcpy(out, zb, zl - fd); out[zl - fd] = '.'; memcpy(out + zl - fd + 1, zb + zl - fd, fd); out[zl + 1] = 0;
}
/* `sig` significant digits, directed rounding */
static void fmt_sig(i128 M, int sig, int dir, char *out) {
    i128 A = M < 0 ? -M : M;
    u128 I = ((u128)A) >> 53;
    int nd = 0; while (I) { nd++; I /= 10; }
    int fd = sig - nd; if (fd < 1) fd = 1; if (fd > 16) fd = 16;
    fmt_fixed(M, fd, dir, out);
}
static double i128_to_double(i128 M) { return (double)M / SC; }

/* ---------- data ---------- */
typedef struct { uint64_t a, b, js, jstart, jend; int mtype, target, sign, psi; } Stream;   /* y = floor(a*m/b); active for j in [jstart, jend) */
typedef struct { uint64_t y; int id; int sign; int psi; } Extra;               /* id>=0: eval, id<0: checkpoint */
typedef struct { uint64_t n, nb, na, npsi; int K; const char *label; int64_t bj; int bt; } Eval;  /* bj>=0: block check */
typedef struct { uint64_t pe; int64_t t; } Corr;

static int cmp_extra(const void *x, const void *y) {
    const Extra *a = x, *b = y; return a->y < b->y ? -1 : a->y > b->y ? 1 : 0;
}
static int cmp_corr(const void *x, const void *y) {
    const Corr *a = x, *b = y; return a->pe < b->pe ? -1 : a->pe > b->pe ? 1 : 0;
}
static int cmp_u64(const void *x, const void *y) {
    uint64_t a = *(const uint64_t *)x, b = *(const uint64_t *)y; return a < b ? -1 : a > b ? 1 : 0;
}

/* psi - theta correction: prime powers p^e <= X, e >= 2 */
static Corr *corr; static i128 *cpre; static uint64_t ncorr;
static inline uint64_t corr_ub(uint64_t y) {     /* number of prime powers p^e (e>=2) <= y */
    uint64_t lo = 0, hi = ncorr;
    while (lo < hi) { uint64_t mid = (lo + hi) >> 1; if (corr[mid].pe <= y) lo = mid + 1; else hi = mid; }
    return lo;
}

/* segment rank: number of primes p in the segment (odd, S < p <= y), y in [S, E) */
static inline uint64_t seg_rank(const uint64_t *W2, uint64_t S, uint64_t y) {
    uint64_t q = y - S;
    if (q == 0) return 0;
    uint64_t im = (q - 1) >> 1, wd = im >> 6;
    uint64_t msk = (2ull << (im & 63)) - 1;
    return W2[2 * wd + 1] + (uint64_t)__builtin_popcountll(W2[2 * wd] & msk);
}

int main(int argc, char **argv) {
    if (argc < 8) { fprintf(stderr, "usage: %s X NLO NHI Kmax WNUM WDEN blocks_out.txt [report.txt]\n", argv[0]); return 1; }
    const uint64_t X = strtoull(argv[1], 0, 10); NLO = strtoull(argv[2], 0, 10); const uint64_t NHI = strtoull(argv[3], 0, 10);
    const int K = atoi(argv[4]);                                  /* Kmax */
    WNUM = strtoull(argv[5], 0, 10); WDEN = strtoull(argv[6], 0, 10);
    const char *outfn = argv[7];
    FILE *rep = argc > 8 ? fopen(argv[8], "w") : stdout;
    if (!rep) { perror("report"); return 1; }
    double tw0 = wall_now(), tc0 = cpu_now();
    const int HYB = (4 * NHI > X);                                /* hybrid mode: some queries exceed the sieve */
    if (NHI < NLO || K < 1 || NLO < 4 || WNUM <= WDEN || WDEN < 1000) { fprintf(stderr, "need NHI >= NLO >= 4, Kmax >= 1, WNUM > WDEN >= 1000\n"); return 1; }
    if (4 * NLO > X) { fprintf(stderr, "need 4*NLO <= X (psi(4n) exact at the first block)\n"); return 1; }
    if (X >= 532000000000ull) { fprintf(stderr, "margin rule needs X < 5.32e11 < e^27\n"); return 1; }
    const uint64_t Xs = ((X + 1 + 127) / 128) * 128;      /* sieve all odd numbers < Xs (Xs multiple of 128, > X) */
    const uint64_t R = isqrt64(Xs - 1);
    const double wrel = (double)(WNUM - WDEN) / (double)WDEN;
    fprintf(rep, "# theta_blocks2  X=%llu  Xs(sieve end, excl.)=%llu  NLO=%llu  NHI=%llu  Kmax=%d  w=%llu/%llu-1=%.3e  hybrid=%d  segment=2^26 integers\n",
            (unsigned long long)X, (unsigned long long)Xs, (unsigned long long)NLO, (unsigned long long)NHI, K, (unsigned long long)WNUM, (unsigned long long)WDEN, wrel, HYB);

    /* ---- small primes up to R ---- */
    char *sm = xcalloc(R + 1, 1);
    uint64_t *pr = xmalloc(sizeof(uint64_t) * (R / 2 + 10)); uint64_t npr = 0;
    for (uint64_t i = 2; i <= R; i++) {
        if (sm[i]) continue;
        pr[npr++] = i;
        for (uint64_t j = i * i; j <= R; j += i) sm[j] = 1;
    }
    free(sm);
    const int64_t t2 = (int64_t)(log(2.0) * SC);

    /* ---- psi correction list ---- */
    ncorr = 0;
    uint64_t capc = 64;
    corr = xmalloc(sizeof(Corr) * capc);
    for (uint64_t i = 0; i < npr; i++) {
        uint64_t p = pr[i]; int64_t tp = (int64_t)(log((double)p) * SC);
        uint64_t pe = p;
        while (pe <= X / p) {
            pe *= p;
            if (ncorr == capc) { capc *= 2; corr = realloc(corr, sizeof(Corr) * capc); if (!corr) return 2; }
            corr[ncorr].pe = pe; corr[ncorr].t = tp; ncorr++;
        }
    }
    qsort(corr, ncorr, sizeof(Corr), cmp_corr);
    cpre = xmalloc(sizeof(i128) * (ncorr + 1)); cpre[0] = 0;
    for (uint64_t i = 0; i < ncorr; i++) cpre[i + 1] = cpre[i] + corr[i].t;

    /* ---- block boundaries (exact fixed point, 64 fractional bits) ---- */
    uint64_t Jcap = (uint64_t)(log((double)NHI / NLO) / log1p(wrel)) + 16;
    uint64_t *nj = xmalloc(sizeof(uint64_t) * (Jcap + 2));
    uint64_t J = 0, nties = 0;
    {
        /* 56 fractional bits (not 64): x*WNUM must fit in 128 bits for n up to 1e14 and WNUM up to 2^20 (phase-4 fix:
           the 64-bit version overflowed for NLO = 1e11, w = 3e-6, NHI = 1e14 -> "Jcap" abort). Per-step truncation 2^-56,
           accumulated < 2.3e6 * 2^-56 < 4e-11, below the near-tie threshold 2^-28. */
        u128 x = ((u128)NLO) << 56;
        for (;;) {
            uint64_t n = (uint64_t)(x >> 56);
            uint64_t fr = (uint64_t)(x & ((((u128)1) << 56) - 1));
            if (fr > (1ull << 56) - (1ull << 28)) { nties++; fprintf(rep, "NEAR-TIE j=%llu n=%llu\n", (unsigned long long)J, (unsigned long long)n); }
            if (J >= Jcap + 1) { fprintf(stderr, "Jcap\n"); return 2; }
            nj[J] = n;
            if (n > NHI) break;
            J++;
            x = x * WNUM / WDEN;
        }
    }
    /* blocks j = 0..J-1 : [nj[j], min(nj[j+1]-1, NHI)] */
    uint64_t *nlo = xmalloc(sizeof(uint64_t) * J), *nhi = xmalloc(sizeof(uint64_t) * J);
    for (uint64_t j = 0; j < J; j++) { nlo[j] = nj[j]; nhi[j] = nj[j + 1] - 1; if (nhi[j] > NHI) nhi[j] = NHI; }
    fprintf(rep, "blocks: J=%llu  first [%llu,%llu]  last [%llu,%llu]  near-ties flagged=%llu\n", (unsigned long long)J,
            (unsigned long long)nlo[0], (unsigned long long)nhi[0], (unsigned long long)nlo[J - 1],
            (unsigned long long)nhi[J - 1], (unsigned long long)nties);
    /* ---- per block: K_j (admissible windows), psi exact?, number of excluded (analytic) windows per family ---- */
    int *Kb = xmalloc(sizeof(int) * J); uint8_t *psiex = xmalloc(J); uint32_t *k0b = xmalloc(sizeof(uint32_t) * J), *k0bp = xmalloc(sizeof(uint32_t) * J);
    uint64_t nhyb = 0;
    for (uint64_t j = 0; j < J; j++) {
        uint64_t kk = isqrt64(nlo[j]) / 2; if (kk > (uint64_t)K) kk = K; if (kk < 1) kk = 1;
        Kb[j] = (int)kk;
        psiex[j] = (4 * nhi[j] <= X);
        uint32_t c = 0;   /* windows k >= 0 of the (3/(3k+2), 4/(4k+3)) family with floor(3 n_hi/(3k+2)) > X, i.e. 3 n_hi >= (3k+2)(X+1) */
        while (c < (uint32_t)Kb[j] && 3 * nhi[j] >= (3ull * c + 2) * (X + 1)) c++;
        k0b[j] = c;
        c = 0;            /* windows k >= 1 of the (5/(5k+1), 4/(4k+1)) family: count of k in [1, K_j) with 5 n_hi >= (5k+1)(X+1) */
        while (1 + c < (uint32_t)Kb[j] && 5 * nhi[j] >= (5ull * (c + 1) + 1) * (X + 1)) c++;
        k0bp[j] = c;
        if (!psiex[j] || k0b[j] || k0bp[j]) nhyb++;
    }
    fprintf(rep, "per-block windows: K_0=%d K_last=%d; hybrid blocks (some analytic part): %llu; first hybrid block: %lld\n", Kb[0], Kb[J - 1],
            (unsigned long long)nhyb, nhyb ? (long long)(J - nhyb) : -1LL);
    if (!HYB && nhyb) { fprintf(stderr, "internal: hybrid blocks without hybrid mode\n"); return 2; }

    /* ---- streams ---- */
    int NS = 0;
    Stream *ST = xmalloc(sizeof(Stream) * (8 * (size_t)K + 8));
    /* psi(4m): hi -> L+ (+), lo -> L- (+) */
    /* active range of a window: blocks j with K_j > k (admissible) and k >= k0(j) (exact); K_j and k0(j) are nondecreasing in j */
    uint64_t *jK = xmalloc(sizeof(uint64_t) * (K + 1));            /* jK[k] = first j with K_j > k (J if none) */
    { uint64_t j = 0; for (int k = 0; k <= K; k++) { while (j < J && Kb[j] <= k) j++; jK[k] = j; } }
    uint64_t *jE = xmalloc(sizeof(uint64_t) * (K + 1)), *jEp = xmalloc(sizeof(uint64_t) * (K + 1));   /* first j with k0(j) > k (J if none) */
    { uint64_t j = 0; for (int k = 0; k <= K; k++) { while (j < J && k0b[j] <= (uint32_t)k) j++; jE[k] = j; } }
    { uint64_t j = 0; for (int k = 0; k <= K; k++) { while (j < J && k0bp[j] <= (uint32_t)k) j++; jEp[k] = j; } }   /* family 2: k0bp counts k >= 1 */
    uint64_t jpsi = 0; while (jpsi < J && psiex[jpsi]) jpsi++;      /* psi exact for j < jpsi */
    ST[NS++] = (Stream){4, 1, 0, 0, jpsi, 1, 0, +1, 1};
    ST[NS++] = (Stream){4, 1, 0, 0, jpsi, 0, 1, +1, 1};
    for (int k = 0; k < K; k++) {
        /* upper endpoint b (subtracted): lo -> L+, hi -> L- ; lower endpoint a (added): hi -> L+, lo -> L- */
        uint64_t js1 = jK[k], je1 = jE[k]; if (je1 < js1) je1 = js1;
        ST[NS++] = (Stream){3, 3ull * k + 2, js1, js1, je1, 0, 0, -1, 0};
        ST[NS++] = (Stream){3, 3ull * k + 2, js1, js1, je1, 1, 1, -1, 0};
        ST[NS++] = (Stream){4, 4ull * k + 3, js1, js1, je1, 1, 0, +1, 0};
        ST[NS++] = (Stream){4, 4ull * k + 3, js1, js1, je1, 0, 1, +1, 0};
        if (k >= 1) {
            uint64_t je2 = jEp[k - 1]; if (je2 < js1) je2 = js1;    /* window k of family 2 is the (k-1)-th counted by k0bp */
            ST[NS++] = (Stream){5, 5ull * k + 1, js1, js1, je2, 0, 0, -1, 0};
            ST[NS++] = (Stream){5, 5ull * k + 1, js1, js1, je2, 1, 1, -1, 0};
            ST[NS++] = (Stream){4, 4ull * k + 1, js1, js1, je2, 1, 0, +1, 0};
            ST[NS++] = (Stream){4, 4ull * k + 1, js1, js1, je2, 0, 1, +1, 0};
        }
    }
    for (int s = 0; s < NS; s++) if (ST[s].js > ST[s].jend) ST[s].js = ST[s].jend;
    i128 *accP = xcalloc(J, sizeof(i128)), *accM = xcalloc(J, sizeof(i128));
    uint64_t *NP = xcalloc(J, sizeof(uint64_t)), *NM = xcalloc(J, sizeof(uint64_t));

    /* ---- extras: single-n evaluations and checkpoints ---- */
    Eval EV[64]; int NE = 0;
    {
        uint64_t alln[4] = {1000000ull, 1107624ull, 4264665ull, 10000000ull};
        for (int i = 0; i < 4; i++) EV[NE++] = (Eval){alln[i], alln[i], alln[i], alln[i], (int)(isqrt64(alln[i]) / 2), "all windows", -1, 0};
        uint64_t kn[5] = {10000000ull, 100000000ull, 1000000000ull, 10000000000ull, 100000000000ull};
        for (int i = 0; i < 5; i++) if (4 * kn[i] <= X && 4ull * (uint64_t)K * (uint64_t)K <= kn[i]) EV[NE++] = (Eval){kn[i], kn[i], kn[i], kn[i], K, "K windows", -1, 0};
        /* internal cross-check of the stream path: L+_j and L-_j of 8 blocks recomputed through the extras path */
        uint64_t jsel[12]; int nsel = 0;
        jsel[nsel++] = 0; if (J > 1) jsel[nsel++] = 1;
        for (uint64_t j = 0; j < J; j++) if (nlo[j] <= 100000000ull && 100000000ull <= nhi[j]) jsel[nsel++] = j;
        jsel[nsel++] = J / 2;
        for (uint64_t j = 0; j < J; j++) if (nlo[j] <= 1000000000ull && 1000000000ull <= nhi[j]) jsel[nsel++] = j;
        for (uint64_t j = 0; j < J; j++) if (nlo[j] <= 10000000000ull && 10000000000ull <= nhi[j]) jsel[nsel++] = j;
        jsel[nsel++] = (5 * J) / 6; if (J > 1) jsel[nsel++] = J - 2;
        if (nsel < 12) jsel[nsel++] = J - 1;
        for (int i = 0; i < nsel; i++) {
            uint64_t j = jsel[i];
            if (!psiex[j] || k0b[j] || k0bp[j]) continue;          /* block checks only for fully exact blocks */
            EV[NE++] = (Eval){nlo[j], nlo[j], nhi[j], nhi[j], Kb[j], "block L+", (int64_t)j, 0};
            EV[NE++] = (Eval){nlo[j], nhi[j], nlo[j], nlo[j], Kb[j], "block L-", (int64_t)j, 1};
        }
    }
    uint64_t cpy[128]; int NC = 0;
    {
        uint64_t p10 = 10;
        for (int e = 1; e <= 11; e++, p10 *= 10) if (p10 <= X) cpy[NC++] = p10;
        p10 = 1000000ull;
        for (int e = 6; e <= 11; e++, p10 *= 10)
            for (uint64_t d = 2; d <= 9; d++) if (d * p10 <= X) cpy[NC++] = d * p10;
        qsort(cpy, NC, sizeof(uint64_t), cmp_u64);
    }
    size_t cap_ex = 16 + NC;
    for (int e = 0; e < NE; e++) cap_ex += 4 * (size_t)EV[e].K + 4;
    Extra *EX = xmalloc(sizeof(Extra) * cap_ex); size_t NX = 0;
    for (int e = 0; e < NE; e++) {
        const uint64_t nb = EV[e].nb, na = EV[e].na, npsi = EV[e].npsi; const int Ke = EV[e].K;
        EX[NX++] = (Extra){4 * npsi, e, +1, 1};
        for (int k = 0; k < Ke; k++) {
            EX[NX++] = (Extra){3 * nb / (3ull * k + 2), e, -1, 0};
            EX[NX++] = (Extra){4 * na / (4ull * k + 3), e, +1, 0};
            if (k >= 1) {
                EX[NX++] = (Extra){5 * nb / (5ull * k + 1), e, -1, 0};
                EX[NX++] = (Extra){4 * na / (4ull * k + 1), e, +1, 0};
            }
        }
    }
    for (int c = 0; c < NC; c++) EX[NX++] = (Extra){cpy[c], -1 - c, +1, 0};
    qsort(EX, NX, sizeof(Extra), cmp_extra);
    for (size_t i = 0; i < NX; i++) if (EX[i].y < 2 || EX[i].y > X) { fprintf(stderr, "bad extra y\n"); return 2; }
    i128 accE[64] = {0}; uint64_t NEc[64] = {0};
    i128 cp_theta[128]; uint64_t cp_pi[128]; i128 cp_corr[128]; uint64_t cp_ncorr[128]; double cp_ns[128], cp_nc[128];

    /* ---- presieve pattern for 3,5,7,11,13 (period 15015 in odd-index space) ---- */
    enum { PER = 15015 };
    static uint64_t pat[(PER + 256) / 64 + 4];
    memset(pat, 0, sizeof(pat));
    for (uint64_t t = 0; t < PER + 192; t++) {
        uint64_t v = 2 * (t % PER) + 1;
        if (v % 3 && v % 5 && v % 7 && v % 11 && v % 13) pat[t >> 6] |= 1ull << (t & 63);
    }
    /* sieving primes p >= 17 */
    uint64_t i17 = 0; while (i17 < npr && pr[i17] < 17) i17++;
    uint64_t nsp = npr - i17;
    uint64_t *sp = pr + i17;
    int64_t *nxt = xmalloc(sizeof(int64_t) * (nsp + 1));
    for (uint64_t i = 0; i < nsp; i++) nxt[i] = (int64_t)((sp[i] * sp[i] - 1) / 2);

    const uint64_t nwmax = LSEG / 128;
    uint64_t *B = xmalloc(sizeof(uint64_t) * nwmax);
    uint64_t *W2 = xmalloc(sizeof(uint64_t) * (2 * nwmax + 2));
    uint64_t Pcap = 4200000;
    i128 *P = xmalloc(sizeof(i128) * Pcap);

    i128 base = t2; uint64_t pibase = 1;           /* theta(S), pi(S) for the current segment start S (all y >= 2) */
    double ns = log(2.0), nc = 0.0;               /* Neumaier running theta */
    double maxneu = 0.0;                          /* max |Neumaier - exact| at segment ends */
    int cpi = 0;                                  /* next checkpoint for the Neumaier record */
    size_t xp = 0;                                /* next extra */
    double t_sieve = 0, t_ext = 0, t_q = 0, t_q0 = 0;
    uint64_t nseg = 0, qcount = 0;

    for (uint64_t S = 0; S < Xs; S += LSEG, nseg++) {
        const uint64_t E = (S + LSEG < Xs) ? S + LSEG : Xs;
        const uint64_t nbits = (E - S) / 2, nwords = nbits / 64;
        double ta = cpu_now();
        /* --- sieve --- */
        {
            uint64_t t = (S / 2) % PER;
            for (uint64_t w = 0; w < nwords; w++) {
                uint64_t k = t >> 6, sh = t & 63;
                B[w] = sh ? (pat[k] >> sh) | (pat[k + 1] << (64 - sh)) : pat[k];
                t += 64; if (t >= PER) t -= PER;
            }
            if (S == 0) { B[0] &= ~1ull; B[0] |= (1ull << 1) | (1ull << 2) | (1ull << 3) | (1ull << 5) | (1ull << 6); }
            for (uint64_t i = 0; i < nsp; i++) {
                int64_t ii = nxt[i];
                const int64_t p = (int64_t)sp[i];
                if ((uint64_t)ii < nbits) {
                    const int64_t nb = (int64_t)nbits;
                    for (; ii < nb; ii += p) B[ii >> 6] &= ~(1ull << (ii & 63));
                }
                nxt[i] = ii - (int64_t)nbits;
            }
        }
        double tb = cpu_now(); t_sieve += tb - ta;
        /* --- extraction: logs, exact cumulative sums, rank structure --- */
        i128 run = 0; uint64_t count = 0; P[0] = 0;
        uint64_t cpn = cpi < NC ? cpy[cpi] : UINT64_MAX;
        for (uint64_t w = 0; w < nwords; w++) {
            uint64_t bits = B[w];
            W2[2 * w] = bits; W2[2 * w + 1] = count;
            if (count + 65 >= Pcap) { Pcap *= 2; P = realloc(P, sizeof(i128) * Pcap); if (!P) { fprintf(stderr, "oom P\n"); return 2; } }
            const uint64_t b0 = S + 128 * w + 1;
            while (bits) {
                int tz = __builtin_ctzll(bits); bits &= bits - 1;
                uint64_t p = b0 + 2 * (uint64_t)tz;
                while (p > cpn) { cp_ns[cpi] = ns; cp_nc[cpi] = nc; cpi++; cpn = cpi < NC ? cpy[cpi] : UINT64_MAX; }
                double x = log((double)p);
                run += (int64_t)(x * SC);
                P[++count] = run;
                double tt = ns + x;
                if (fabs(ns) >= x) nc += (ns - tt) + x; else nc += (x - tt) + ns;
                ns = tt;
            }
        }
        while (cpn < E) { cp_ns[cpi] = ns; cp_nc[cpi] = nc; cpi++; cpn = cpi < NC ? cpy[cpi] : UINT64_MAX; }
        double tcq = cpu_now(); t_ext += tcq - tb;
        /* --- stream queries --- */
        const uint64_t T = (S == 0) ? TILE : J;
        for (uint64_t t0 = 0; t0 < J; t0 += T) {
            const uint64_t t1 = (t0 + T < J) ? t0 + T : J;
            for (int s = 0; s < NS; s++) {
                Stream *st = &ST[s];
                uint64_t js = st->js;
                const uint64_t tE = st->jend < t1 ? st->jend : t1;
                if (js >= tE) continue;
                const uint64_t *m = st->mtype ? nhi : nlo;
                const uint64_t a = st->a, b = st->b;
                i128 *acc = st->target ? accM : accP;
                uint64_t *NN = st->target ? NM : NP;
                uint64_t js0 = js;
                if (st->psi) {
                    for (; js < tE; js++) {
                        uint64_t y = a * m[js] / b; if (y >= E) break;
                        uint64_t r = seg_rank(W2, S, y), u = corr_ub(y);
                        acc[js] += base + P[r] + cpre[u];
                        NN[js] += pibase + r + u;
                    }
                } else if (st->sign > 0) {
                    for (; js < tE; js++) {
                        uint64_t y = a * m[js] / b; if (y >= E) break;
                        uint64_t r = seg_rank(W2, S, y);
                        acc[js] += base + P[r];
                        NN[js] += pibase + r;
                    }
                } else {
                    for (; js < tE; js++) {
                        uint64_t y = a * m[js] / b; if (y >= E) break;
                        uint64_t r = seg_rank(W2, S, y);
                        acc[js] -= base + P[r];
                        NN[js] += pibase + r;
                    }
                }
                qcount += js - js0;
                st->js = js;
            }
        }
        /* --- extras --- */
        while (xp < NX && EX[xp].y < E) {
            Extra *ex = &EX[xp++];
            uint64_t y = ex->y, r = seg_rank(W2, S, y);
            i128 th = base + P[r]; uint64_t pi = pibase + r;
            if (ex->id >= 0) {
                int e = ex->id;
                if (ex->psi) { uint64_t u = corr_ub(y); th += cpre[u]; pi += u; }
                if (ex->sign > 0) accE[e] += th; else accE[e] -= th;
                NEc[e] += pi;
            } else {
                int c = -1 - ex->id; uint64_t u = corr_ub(y);
                cp_theta[c] = th; cp_pi[c] = pi; cp_corr[c] = cpre[u]; cp_ncorr[c] = u;
            }
        }
        double td = cpu_now(); t_q += td - tcq; if (S == 0) t_q0 = td - tcq;
        /* --- advance --- */
        base += run; pibase += count;
        {
            i128 ex = base;                                   /* exact theta(E-1) * 2^53 */
            i128 sI = (i128)(ns * SC);                        /* ns*2^53 is an integer (ns >= 1) */
            double diff = ((double)(sI - ex) + nc * SC) / SC;
            if (fabs(diff) > maxneu) maxneu = fabs(diff);
        }
        if (nseg % 250 == 0 || E == Xs) {
            fprintf(rep, "seg %llu  E=%llu  pi=%llu  theta=%.6f  cpu %.1fs (sieve %.1f ext %.1f q %.1f)  queries %llu\n",
                    (unsigned long long)nseg, (unsigned long long)E, (unsigned long long)pibase, i128_to_double(base),
                    cpu_now() - tc0, t_sieve, t_ext, t_q, (unsigned long long)qcount);
            fflush(rep);
        }
    }
    for (int s = 0; s < NS; s++) { uint64_t je = ST[s].jend < J ? ST[s].jend : J; if (ST[s].js != je) { fprintf(stderr, "stream %d incomplete (js=%llu jend=%llu)\n", s, (unsigned long long)ST[s].js, (unsigned long long)je); return 3; } }
    if (xp != NX) { fprintf(stderr, "extras incomplete\n"); return 3; }
    double tcomp_w = wall_now() - tw0, tcomp_c = cpu_now() - tc0;

    /* ---- report: checkpoints, single-n evaluations ---- */
    char b1[96], b2[96], b3[96];
    fprintf(rep, "\n## checkpoints: y pi(y) theta(y)[exact sum of fl(log p), 2^-53 grid, printed to 1e-9] (psi-theta)(y) theta_neumaier-theta_exact  errbound(N*2^-48)\n");
    for (int c = 0; c < NC; c++) {
        fmt_fixed(cp_theta[c], 9, 0, b1); fmt_fixed(cp_corr[c], 9, 0, b2);
        /* accurate difference (Neumaier s + c) - exact: s*2^53 is an integer (s >= 1) */
        double dd = ((double)((i128)(cp_ns[c] * SC) - cp_theta[c]) + cp_nc[c] * SC) / SC;
        fprintf(rep, "CP %llu %llu %s %s %+.3e %.3e\n", (unsigned long long)cpy[c], (unsigned long long)cp_pi[c], b1, b2, dd,
                (double)(cp_pi[c] + cp_ncorr[c]) * ldexp(1.0, -48));
    }
    fprintf(rep, "\n## single-n evaluations: n K L_n[exact sum, printed to 1e-9]  N_terms  errbound(N*2^-48)  margin((4B+32)*N*2^-53)\n");
    int nbc = 0, nbc_ok = 0;
    for (int e = 0; e < NE; e++) {
        fmt_fixed(accE[e], 9, 0, b1);
        if (EV[e].bj < 0) {
            fprintf(rep, "EVAL n=%llu K=%d (%s)  L=%s  N=%llu  err<=%.3e  margin=%.3e\n", (unsigned long long)EV[e].n, EV[e].K,
                    EV[e].label, b1, (unsigned long long)NEc[e], (double)NEc[e] * ldexp(1.0, -48), (double)NEc[e] * (double)MARGC(EV[e].npsi) / SC);
        } else {
            uint64_t j = (uint64_t)EV[e].bj;
            i128 sv = EV[e].bt ? accM[j] : accP[j]; uint64_t sn = EV[e].bt ? NM[j] : NP[j];
            int same = (sv == accE[e]) && (sn == NEc[e]);
            nbc++; nbc_ok += same;
            fprintf(rep, "BLOCKCHECK j=%llu [%llu,%llu] %s: extras-path %s (N=%llu) vs stream-path: %s\n", (unsigned long long)j,
                    (unsigned long long)nlo[j], (unsigned long long)nhi[j], EV[e].label, b1, (unsigned long long)NEc[e],
                    same ? "IDENTICAL (int128 and N)" : "DIFFERENT");
        }
    }
    fprintf(rep, "BLOCKCHECK summary: %d/%d identical\n", nbc_ok, nbc);
    fprintf(rep, "\nNeumaier running theta vs exact, max |diff| over %llu segment ends: %.3e\n", (unsigned long long)nseg, maxneu);
    fprintf(rep, "psi corrections: %llu prime powers; sieving primes <= %llu: %llu; queries answered (streams): %llu\n",
            (unsigned long long)ncorr, (unsigned long long)R, (unsigned long long)npr, (unsigned long long)qcount);
    fprintf(rep, "CPU: sieve %.2f s, extraction(log+sum) %.2f s, queries %.2f s (segment 0: %.2f s); total %.2f s; wall %.2f s\n",
            t_sieve, t_ext, t_q, t_q0, tcomp_c, tcomp_w);

    /* ---- blocks file ---- */
    {
        uint64_t maxN = 0; double minwidth = 1e300, maxrel = 0;
        double maxmarg = 0; int nB27 = 0;
        for (uint64_t j = 0; j < J; j++) {
            if (NP[j] > maxN) maxN = NP[j]; if (NM[j] > maxN) maxN = NM[j];
            double mg = (double)(NP[j] > NM[j] ? NP[j] : NM[j]) * (double)MARGC(nhi[j]) / SC; if (mg > maxmarg) maxmarg = mg;
            nB27 += (MARGC(nhi[j]) == 140);
        }
        FILE *fo = fopen(outfn, "w");
        if (!fo) { perror("out"); return 1; }
        static char obuf[1 << 22]; setvbuf(fo, obuf, _IOFBF, sizeof(obuf));
        time_t now = time(NULL);
        { const char *bn = strrchr(outfn, '/'); bn = bn ? bn + 1 : outfn; fprintf(fo, "# %s -- A-R680 phase 4 (theta_blocks2.c, from lane A's theta_blocks.c), generated %s", bn, ctime(&now)); }
        fprintf(fo, "# X=%llu (sieve of all odd numbers < %llu)  w=%llu/%llu-1=%.3e  Kmax=%d  NLO=%llu  NHI=%llu  blocks=%llu  hybrid=%d (blocks with an analytic part: %llu)\n",
                (unsigned long long)X, (unsigned long long)Xs, (unsigned long long)WNUM, (unsigned long long)WDEN, wrel, K, (unsigned long long)NLO, (unsigned long long)NHI, (unsigned long long)J, HYB, (unsigned long long)nhyb);
        fprintf(fo, "# block j = [n_lo, n_hi], n_lo = n_j = floor(NLO*(WNUM/WDEN)^j) (exact fixed-point recurrence with 56 fractional bits, near-ties flagged: %llu), n_hi = min(n_{j+1}-1, NHI); K_j = min(Kmax, floor(sqrt(n_lo)/2))\n",
                (unsigned long long)nties);
        fprintf(fo, "# Included terms: psi(4 n) iff psi_exact = 1 (iff 4 n_hi <= X); window k of family 1 (3/(3k+2), 4/(4k+3)) iff k0_beta <= k < K_j; window k of family 2 (5/(5k+1), 4/(4k+1)) iff 1 + k0_betap <= k < K_j\n");
        fprintf(fo, "#   (k0 = number of excluded windows = those with floor(b_k n_hi) > X; the consumer adds analytic bounds for psi and the excluded windows).\n");
        fprintf(fo, "# Lplus  >= [psi(4n_hi)] - sum_{included k}[theta(3n_lo/(3k+2)) - theta(4n_hi/(4k+3))] - sum_{included k}[theta(5n_lo/(5k+1)) - theta(4n_hi/(4k+1))]  (upper bound of the included part for all n in block)\n");
        fprintf(fo, "# Lminus <= [psi(4n_lo)] - sum_{included k}[theta(3n_hi/(3k+2)) - theta(4n_lo/(4k+3))] - sum_{included k}[theta(5n_hi/(5k+1)) - theta(4n_lo/(4k+1))]  (lower bound of the included part)\n");
        fprintf(fo, "# ERROR BUDGET: each log p is the libm double fl(log p), assumed |fl(log p)-log p| <= 1 ulp <= 2^-48 (log p < 32).\n");
        fprintf(fo, "#   All sums are EXACT (fl(log p)*2^53 is an int64 for p>=2; __int128 fixed point), so a bound built from N log-terms has\n");
        fprintf(fo, "#   error <= N*2^-48.  Margin APPLIED (brief's formula, larger): margin = N*(4*eps*B + 2^-48) = (4B+32)*N*2^-53, eps = 2^-53,\n");
        fprintf(fo, "#   B >= max|term| = log(largest prime used) <= log(4 n_hi):  B = 25 if 4 n_hi <= 7.2e10 (< e^25), else B = 27 (4 n_hi <= X < 5.32e11 < e^27);\n");
        fprintf(fo, "#   i.e. margin = 132*N*2^-53 resp. 140*N*2^-53 (%d blocks use B = 27); N = number of log-terms in that bound (sum of pi(y) over its query points + psi prime powers).\n", nB27);
        fprintf(fo, "#   Lplus = exact + margin rounded UP, Lminus = exact - margin rounded DOWN, 17 significant digits.  max N = %llu -> max margin = %.4e\n",
                (unsigned long long)maxN, maxmarg);
        fprintf(fo, "# Neumaier double running theta vs exact int128 sum: max |diff| at the %llu segment ends = %.3e\n", (unsigned long long)nseg, maxneu);
        fprintf(fo, "# compute: CPU %.1f s, wall %.1f s (single thread, Apple M1 Max)\n", tcomp_c, tcomp_w);
        fprintf(fo, "# columns: j n_lo n_hi K_j psi_exact k0_beta k0_betap Lplus Lminus\n");
        for (uint64_t j = 0; j < J; j++) {
            const i128 mc = (i128)MARGC(nhi[j]);
            i128 up = accP[j] + mc * (i128)NP[j];
            i128 dn = accM[j] - mc * (i128)NM[j];
            fmt_sig(up, 17, +1, b1); fmt_sig(dn, 17, -1, b2);
            fprintf(fo, "%llu %llu %llu %d %d %u %u %s %s\n", (unsigned long long)j, (unsigned long long)nlo[j], (unsigned long long)nhi[j], Kb[j], (int)psiex[j], k0b[j], k0bp[j], b1, b2);
            double wd = i128_to_double(up - dn) / (double)nlo[j];
            if (wd < minwidth) minwidth = wd;
            if (wd > maxrel) maxrel = wd;
            if (up < dn) { fprintf(stderr, "Lplus < Lminus at j=%llu\n", (unsigned long long)j); }
        }
        fclose(fo);
        (void)b3;
        fprintf(rep, "blocks written: %llu  (Lplus-Lminus)/n_lo in [%.6f, %.6f]  max N=%llu max margin=%.3e  blocks with B=27: %d\n", (unsigned long long)J,
                minwidth, maxrel, (unsigned long long)maxN, maxmarg, nB27);
    }
    fprintf(rep, "TOTAL CPU %.2f s, wall %.2f s\n", cpu_now() - tc0, wall_now() - tw0);
    if (rep != stdout) fclose(rep);
    return 0;
}
