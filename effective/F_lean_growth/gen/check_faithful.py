#!/usr/bin/env python3
"""Lane F (A-R680): independent check that the coefficient lists P0l..P3l in Recurrence.lean equal the polynomials
of tools/recurrence_c_n.txt (parsed with sympy), and that T2 equals certificate.txt (transposed)."""
import os, re, sys
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, '..', '..', '..', 'lean', 'MuPi', 'Effective', 'Recurrence.lean')
TOOLS = os.path.join(HERE, '..', '..', 'tools', 'recurrence_c_n.txt')
CERT = os.path.join(HERE, '..', '..', 'B_recurrence', 'certificate.txt')
src = open(LEAN).read()
def lean_list(name):
    m = re.search(r'def ' + name + r' : List ℤ :=\s*\[([^\]]*)\]', src)
    return [int(x) for x in m.group(1).replace('\n', ' ').split(',')]
n = sp.symbols('n')
ok = True
for i, line in enumerate(open(TOOLS).read().strip().splitlines()):
    P = sp.Poly(sp.sympify(line.split('=', 1)[1]), n)
    co = [int(c) for c in reversed(P.all_coeffs())]
    same = co == lean_list(f'P{i}l')
    print(f"P{i}l == tools/recurrence_c_n.txt P_{i}: {same}")
    ok &= same
m = re.search(r'def T2 : List \(List ℤ\) := \[(.*?)\]\]', src, re.S)
rows = [[int(x) for x in r.replace('\n', ' ').replace('[', '').split(',')] for r in m.group(1).split('],')]
Tco = {}
for line in open(CERT):
    if line.startswith('T '):
        h, d = line.split(':'); Tco[int(h.split()[1])] = [int(x) for x in d.split()]
sameT = all(rows[k][j] == (Tco[j][k] if k < len(Tco[j]) else 0) for k in range(len(rows)) for j in range(len(rows[k]))) \
        and len(rows) == 15 and all(len(r) == 43 for r in rows)
print("T2 == certificate.txt (transposed):", sameT)
ok &= sameT
print("ALL OK" if ok else "MISMATCH")
