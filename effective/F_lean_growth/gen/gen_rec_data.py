#!/usr/bin/env python3
"""Lane F (A-R680): emit the Lean data block (coefficient lists of P_0..P_3 and of the certificate T) for
Recurrence.lean.  Data copied verbatim from lane B (common.py: P_coeffs(); certificate.txt)."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
B = os.path.join(HERE, '..', '..', 'B_recurrence')
sys.path.insert(0, B)
from common import P_coeffs
Pc = P_coeffs()
Tco = {}
for line in open(os.path.join(B, 'certificate.txt')):
    if line.startswith('T '):
        head, data = line.split(':'); Tco[int(head.split()[1])] = [int(x) for x in data.split()]
dS = max(Tco); degn = max(len(v) for v in Tco.values()) - 1
T2 = [[Tco[j][k] if k < len(Tco[j]) else 0 for j in range(dS + 1)] for k in range(degn + 1)]
def lst(xs, ind='    '):
    s = ', '.join(str(x) for x in xs)
    # wrap at ~100 chars
    out, line = [], ''
    for tok in s.split(', '):
        if len(line) + len(tok) + 2 > 96:
            out.append(line.rstrip()); line = ''
        line += tok + ', '
    out.append(line.rstrip(', '))
    return '[' + ('\n' + ind + ' ').join(out) + ']'
o = []
for i in range(4):
    o.append(f"/-- Coefficients (lowest degree first) of `P_{i}(n)` (lane B, `recurrence_c_n.txt`). -/")
    o.append(f"def P{i}l : List ℤ :=\n  {lst(Pc[i], '  ')}\n")
o.append("/-- The certificate `T(n, z) = ∑_k n^k T_k(z)`: entry `k` is the coefficient list (in `z`, lowest degree\n"
         "first) of `T_k` (lane B, `certificate.txt`, transposed). -/")
o.append("def T2 : List (List ℤ) := [")
for k in range(degn + 1):
    o.append("  " + lst(T2[k], '   ') + ("," if k < degn else "]"))
open(os.path.join(HERE, 'rec_data.lean.txt'), 'w').write('\n'.join(o) + '\n')
print("wrote rec_data.lean.txt", sum(len(r) for r in T2), "T entries")
