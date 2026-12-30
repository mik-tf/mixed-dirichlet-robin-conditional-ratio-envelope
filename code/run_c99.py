#!/usr/bin/env python3
"""Deterministic runner for the zero-libm C99 rational interval certifier."""
import hashlib
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
RESULTS = os.path.join(ROOT, "results")
SRC = os.path.join(HERE, "certify_mixed_dr.c")
FLAGS = ["-std=c99", "-Wall", "-Wextra", "-Werror", "-pedantic", "-ffp-contract=off", "-mno-fma", "-fno-builtin"]
FMA_RE = re.compile(r"\bv?fn?m(?:add|sub)\w*", re.I)


def main() -> int:
    os.makedirs(RESULTS, exist_ok=True)
    b0 = os.path.join(RESULTS, "_cert_O0")
    b2 = os.path.join(RESULTS, "_cert_O2")
    bu = os.path.join(RESULTS, "_cert_ubsan")
    try:
        subprocess.check_call(["gcc", *FLAGS, "-O0", SRC, "-o", b0])
        subprocess.check_call(["gcc", *FLAGS, "-O2", SRC, "-o", b2])
        subprocess.check_call(["gcc", *FLAGS, "-O1", "-fsanitize=undefined", "-fno-sanitize-recover=all", SRC, "-o", bu])
        out0 = subprocess.check_output([b0])
        out2 = subprocess.check_output([b2])
        outu = subprocess.check_output([bu])
        h0 = hashlib.sha256(out0).hexdigest()
        h2 = hashlib.sha256(out2).hexdigest()
        hu = hashlib.sha256(outu).hexdigest()
        if not (h0 == h2 == hu):
            sys.stderr.write(f"SHA-256 mismatch: O0={h0}, O2={h2}, UBSan={hu}\n")
            return 1
        dis2 = subprocess.check_output(["objdump", "-d", b2], text=True)
        fma_hits = [ln for ln in dis2.splitlines() if FMA_RE.search(ln)]
        if fma_hits:
            sys.stderr.write(f"Unexpected FMA instructions: {fma_hits[:5]}\n")
            return 1
        self0 = subprocess.run([b0, "--selftest"], check=True, capture_output=True, text=True).stdout
        selfu = subprocess.run([bu, "--selftest"], check=True, capture_output=True, text=True).stdout
        if "1 clean control passed" not in self0 or "4/4 sabotaged mutants rejected" not in self0:
            sys.stderr.write(f"Unexpected --selftest output: {self0}\n")
            return 1
        sys.stdout.write("=== C99 zero-libm 3-way parity (-O0 == -O2 == UBSan) ===\n")
        sys.stdout.write("FMA=0 (objdump -d checked)\n")
        sys.stdout.write(f"-O0 == -O2 (sha256={h0})\n")
        sys.stdout.write(out0.decode("utf-8"))
        sys.stdout.write(self0)
        sys.stdout.write(selfu)
        return 0
    finally:
        for p in (b0, b2, bu):
            if os.path.exists(p):
                os.unlink(p)


if __name__ == "__main__":
    raise SystemExit(main())
