#!/usr/bin/env bash
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
cd "$ROOT"

mkdir -p results

echo "=== 1. Zero-libm C99 3-way parity + objdump FMA=0 + sha256sum + sabotage ==="
FLAGS="-std=c99 -Wall -Wextra -Werror -pedantic -ffp-contract=off -mno-fma -fno-builtin"
gcc $FLAGS -O0 code/certify_mixed_dr.c -o results/_sh_O0
gcc $FLAGS -O2 code/certify_mixed_dr.c -o results/_sh_O2
objdump -d results/_sh_O2 > results/_sh_dis.txt
set +e
grep -qiE '\bv?fn?m(add|sub)' results/_sh_dis.txt
GREP_RC=$?
set -e
if [ "$GREP_RC" -eq 0 ]; then
  echo "Unexpected FMA instruction in _sh_O2"
  exit 1
elif [ "$GREP_RC" -ne 1 ]; then
  echo "grep failed with status $GREP_RC"
  exit "$GREP_RC"
fi
H0=$(results/_sh_O0 | sha256sum | awk '{print $1}')
H2=$(results/_sh_O2 | sha256sum | awk '{print $1}')
test "$H0" = "$H2"
rm -f results/_sh_O0 results/_sh_O2 results/_sh_dis.txt

python3 -B code/run_c99.py | tee results/c99_parity.txt code/c99_check.txt

echo "=== 2. Pure Python (NumPy + mpmath) verification ==="
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -B code/verify.py | tee results/verify.txt

echo "REPLAY PASS"
