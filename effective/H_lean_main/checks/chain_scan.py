import math
from fractions import Fraction as F
exec(open('chain_exact.py').read().split('# choose K per n1 (scan)')[0])
for j, mult in [(7,1),(8,1),(9,1),(10,1),(11,1),(11,2),(30,1)]:
    n1 = mult*10**j
    Kmax = min(int(math.isqrt(n1)//2), n1//1423)
    Ks = sorted(set(int(round(20*(Kmax/20)**(i/80))) for i in range(81)))
    res = [inst(K, j, mult) for K in Ks]
    best = min(res, key=lambda r: r['kap'])
    # refine around best
    Kb = best['K']; Ks2 = sorted(set(max(20, int(round(Kb*(1+0.02*i)))) for i in range(-25, 26)))
    Ks2 = [K for K in Ks2 if 4*K*K <= n1 and 1423*K <= n1]
    best = min([inst(K, j, mult) for K in Ks2], key=lambda r: r['kap'])
    r = best
    print('n1=%d*1e%d K=%d kappa<=%.10f k0=%s Lambda1<=%s T=%s mu=%s m=%d' % (mult, j, r['K'], float(r['kap']), float(r['k0']), float(r['Lam1']), r['T'], float(r['mu']), r['mpow']))
