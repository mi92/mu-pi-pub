from mpmath import mp, mpf, sqrt, log, exp, ceil
mp.dps = 40
def true_sums(K):
    Sb = sum(sqrt(mpf(3)/(3*k+2)) for k in range(K)) + sum(sqrt(mpf(5)/(5*k+1)) for k in range(1,K))
    Sa = sum(sqrt(mpf(4)/(4*k+3)) for k in range(K)) + sum(sqrt(mpf(4)/(4*k+1)) for k in range(1,K))
    B = sum(mpf(3)/(3*k+2) for k in range(K)) + sum(mpf(5)/(5*k+1) for k in range(1,K))
    A = sum(mpf(4)/(4*k+3) for k in range(K)) + sum(mpf(4)/(4*k+1) for k in range(1,K))
    return Sb, Sa, B, A, B-A
def kappa(K, n1, sqrtK_up, sq4n1_up, sqn1_up, logn1_up, rlo, mode):
    varpi_lo = mpf('0.29395901') - (mpf(1)/12)/(K+mpf(43)/200) - (mpf(1)/20)/(K-mpf(67)/250)
    l2 = mpf('0.6931471808')
    if mode=='lean':
        Sb = mpf('1.2248') + 4*sqrtK_up
        Sa = mpf('1.1548') + 4*sqrtK_up
        logK = log(K)  # will be replaced by a provable upper bound
        B = mpf(3)/2 + 2*logK + mpf(1)/2 + 4    # log(3/2)<=1/2, log 5<=4
        A = mpf(4)/3 + 2*logK + mpf(1)/3 + 2*l2
    else:
        Sb, Sa, B, A, _ = true_sums(K)
    C = 4 - varpi_lo
    sp = C + (mpf('0.94')*sq4n1_up + (2*K-1) + mpf('1.95')*sqn1_up*Sb)/n1 + mpf('4e-7') + mpf('1.9667e-8')*B + mpf('1.93378e-8')*A
    sm = C - (mpf('1.95')*sq4n1_up + (2*K-1) + mpf('1.95')*sqn1_up*Sa)/n1 - mpf('1.9667e-8')*4 - mpf('1.93378e-8')*B - mpf('1.9667e-8')*A
    tau = mpf('6.530134') - sp
    sigp = sp + mpf('10.540357')
    sigm = sm + rlo - (3 + l2 + logn1_up/2)/n1
    t = tau - (sigp - sigm)
    kap = 1 + sigp/t
    logCE = kap*l2 + sigp*(n1 + 2 + (2*l2 + sigp)/t)
    return kap, sp, sm, tau, sigp, sigm, t, logCE
n1 = 10**11
for K in [100, 144, 196, 225, 256, 289, 324, 400, 441, 464, 484, 529]:
    sK = sqrt(K)
    for mode in ['lean','true']:
        k = kappa(K, n1, sK, sqrt(4*n1), sqrt(n1), log(n1), mpf('10.540355'), mode)
        print(K, mode, 'kappa=%.7f'%k[0], 'sp=%.9f sm=%.9f t=%.9f'%(k[1],k[2],k[6]), 'logCE=%.6e'%k[7], 'c(6.05)=%.6e'%(k[7]/(mpf('6.05')-k[0])))
