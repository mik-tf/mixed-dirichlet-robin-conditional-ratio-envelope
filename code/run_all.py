#!/usr/bin/env python3
"""Unified verification entry point (MT-80)."""
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def main() -> int:
    env = dict(os.environ)
    env["OMP_NUM_THREADS"] = "1"
    env["OPENBLAS_NUM_THREADS"] = "1"
    rc = subprocess.call([sys.executable, "-B", os.path.join(HERE, "verify.py")], env=env)
    if rc != 0:
        return rc
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
