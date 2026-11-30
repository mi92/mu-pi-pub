#!/bin/sh
# Every prime below 400000000128 (the sieve end of the runs R2 and R3; the sieve end 400000128 of R1 lies inside),
# in 41 chunks, five at a time.  Run in this directory after compiling all_prime_logs.c (see README.md).
# Output: out/chunk_<LO>.txt, one line per chunk; then  python3 summarize_brute.py out ../../report_R2.txt
mkdir -p out
( i=0; while [ $i -lt 40 ]; do echo "${i}0000000000 $((i+1))0000000000"; i=$((i+1)); done; echo "400000000000 400000000128" ) \
  | sed 's/^00000000000 /0 /' > chunks.txt
xargs -P 5 -L 1 sh -c './all_prime_logs $0 $1 > out/chunk_$0.txt 2> out/chunk_$0.err; echo "exit $?" >> out/chunk_$0.err' < chunks.txt
