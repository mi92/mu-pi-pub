#!/usr/bin/env python3
"""Shared definitions for A-R680 lane B.

c_n = [z^{4n}] N(z)^n (z^2-2)^{-4n} = constant term of f(z)^n,  f = N/(z^4 (z^2-2)^4),
N(z) = ((z-1)(z-2))^5 (z^2-2z+2)^3.
P_i(n) (i=0..3): the guessed order-3 recurrence (copied verbatim from ../../tools/recurrence_c_n.txt; the file is
re-read and compared in prove_recurrence.py).
"""
from fractions import Fraction
from math import comb

P_STR = [
 "-831641070965625*n**15 - 17175265499221875*n**14 - 160971393690714375*n**13 - 906671405822555625*n**12 - 3425927390029388205*n**11 - 9180444188967026835*n**10 - 17984143431358161525*n**9 - 26164678820166053235*n**8 - 28432989394465787190*n**7 - 23017993320289294110*n**6 - 13730258623453268040*n**5 - 5908743115353601440*n**4 - 1770084952880899680*n**3 - 347234709898637280*n**2 - 39721409431896960*n - 1987410384691200",
 "-1138657938602719104*n**15 - 24085185858849734208*n**14 - 232062928620010875432*n**13 - 1349497368195224623620*n**12 - 5290286864495837112240*n**11 - 14789167568841229017588*n**10 - 30413154139889782693680*n**9 - 46776679008738701175900*n**8 - 54161438145364553290128*n**7 - 47128273771037255357340*n**6 - 30509329769814900778824*n**5 - 14401361022934445384400*n**4 - 4787534900719138112928*n**3 - 1055479147185558968064*n**2 - 137551446360973304064*n - 7953765883010196480",
 "-390786979611366076416*n**15 - 8461420288607292375040*n**14 - 83603780319814747550208*n**13 - 499473580044540913890304*n**12 - 2015274849553955026011312*n**11 - 5808889834078744004614528*n**10 - 12338204714856428252337744*n**9 - 19631478240559208471550752*n**8 - 23548304512807760755730448*n**7 - 21252189861380441508488384*n**6 - 14281723941522821248715568*n**5 - 7001429320955737537155104*n**4 - 2417344103686802057686464*n**3 - 553181698451185600929408*n**2 - 74724650609654040261120*n - 4467148464912503731200",
 "10335275468193792*n**15 + 228949682933989376*n**14 + 2311274101900509184*n**13 + 14088526506727997440*n**12 + 57916816316379090944*n**11 + 169850798431986321408*n**10 + 366538270470655395072*n**9 + 591709996639843127680*n**8 + 719135555013273627776*n**7 + 656707066836262562816*n**6 + 445970553363483852544*n**5 + 220665019016315479680*n**4 + 76806284544801353088*n**3 + 17699299013322777600*n**2 + 2405063173424601600*n + 144487340718336000",
]


def P_coeffs():
    """Integer coefficient lists (low degree first) of P_0..P_3, parsed without sympy."""
    out = []
    for s in P_STR:
        co = [0] * 16
        for term in s.replace(' - ', ' + -').split(' + '):
            term = term.strip()
            if '*n**' in term:
                c, e = term.split('*n**'); co[int(e)] += int(c)
            elif term.endswith('*n'):
                co[1] += int(term[:-2])
            else:
                co[0] += int(term)
        out.append(co)
    return out


def peval(co, n):
    v = 0
    for c in reversed(co):
        v = v * n + c
    return v


def N_coeffs():
    """Integer coefficients (low first) of N(z) = ((z-1)(z-2))^5 (z^2-2z+2)^3."""
    from flint import fmpz_poly
    Np = (fmpz_poly([-1, 1]) * fmpz_poly([-2, 1])) ** 5 * fmpz_poly([2, -2, 1]) ** 3
    return [int(c) for c in Np.coeffs()]


def exact_c(M):
    """Exact c_n (Python Fraction; they turn out to be integers) for n = 0..M via
    c_n = sum_k binom(4n-1+k, k) 2^{-4n-k} [z^{4n-2k}] N^n   (expansion of (2-z^2)^{-4n}; (z^2-2)^{4n} = (2-z^2)^{4n})."""
    from flint import fmpz_poly
    Np = fmpz_poly(N_coeffs())
    L = 4 * M + 1
    out = [Fraction(1)]
    Pn = fmpz_poly([1])
    for m in range(1, M + 1):
        Pn = Pn * Np
        co = Pn.coeffs()[:L]
        Pn = fmpz_poly(co)
        s = 0  # numerator over 2^{6m}
        for k in range(0, 2 * m + 1):
            j = 4 * m - 2 * k
            if j < len(co):
                s += comb(4 * m - 1 + k, k) * int(co[j]) * 2 ** (2 * m - k)
        out.append(Fraction(s, 2 ** (6 * m)))
    return out
