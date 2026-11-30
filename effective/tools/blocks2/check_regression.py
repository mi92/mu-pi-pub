#!/usr/bin/env python3
"""The regression run of theta_blocks2.c against the first table.

reg_blocks.txt.gz is the output of theta_blocks2.c (the program of the three finer tables) run with the parameters of
lane A's first table: K = 1000 windows, blocks of relative width 1e-5, 1e7 <= n <= 2e7 (report: reg_report.txt).
This script compares it, row by row and digit by digit as printed (17 significant digits), with the rows of
../../A_sieve/blocks_1e7_1e11.txt.gz for the same blocks.  The last block of the regression run is cut at n = 2e7
and is therefore a different block; it is reported separately.

    python3 check_regression.py        (in this directory; a few seconds)
"""
import gzip
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def rows(path, limit=None):
    out = []
    with gzip.open(path, "rt") as fh:
        for line in fh:
            if line.startswith("#") or not line.strip():
                continue
            out.append(line.split())
            if limit and len(out) == limit:
                break
    return out


reg = rows(HERE / "reg_blocks.txt.gz")                      # j n_lo n_hi K_j psi_exact k0_beta k0_betap Lplus Lminus
first = rows(HERE / ".." / ".." / "A_sieve" / "blocks_1e7_1e11.txt.gz", len(reg))   # j n_lo n_hi Lplus Lminus
same = [(a[0], a[1], a[2], a[7], a[8]) == tuple(b) for a, b in zip(reg, first)]
differ = [i for i, s in enumerate(same) if not s]
print(f"blocks of the regression run: {len(reg)}, n from {reg[0][1]} to {reg[-1][2]}")
print(f"all with K_j = 1000, psi(4n) from the table, no excluded window: {all(a[3:7] == ['1000', '1', '0', '0'] for a in reg)}")
print(f"rows identical to the first table in j, n_lo, n_hi, Lplus, Lminus: {sum(same)}")
for i in differ:
    print(f"row {i}: regression [{reg[i][1]}, {reg[i][2]}], first table [{first[i][1]}, {first[i][2]}]"
          + ("   (the last block, cut at the end of the regression range)" if i == len(reg) - 1 and reg[i][1] == first[i][1] else ""))
ok = (len(reg) == 69316 and differ == [len(reg) - 1] and reg[-1][1] == first[-1][1] and int(reg[-1][2]) < int(first[-1][2])
      and all(a[3:7] == ['1000', '1', '0', '0'] for a in reg))
print("RESULT: " + ("every complete common block agrees in every printed digit" if ok else "DIFFERENCES FOUND"))
sys.exit(0 if ok else 1)
