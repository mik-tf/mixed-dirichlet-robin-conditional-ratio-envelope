PYTHON ?= python3
MDTEXPDF ?= mdtexpdf
CC ?= gcc
CFLAGS := -std=c99 -Wall -Wextra -Werror -pedantic -ffp-contract=off -mno-fma -fno-builtin
PAPER_PDF := mixed-dirichlet-robin-conditional-ratio-envelope.pdf

.PHONY: all check c99 figures pdf lean sums verify-sums clean

all: check c99 figures pdf

check:
	@mkdir -p results
	OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 $(PYTHON) -B code/verify.py > results/verify.txt
	@tail -n 1 results/verify.txt

c99: code/certify_mixed_dr.c
	@mkdir -p results
	$(CC) $(CFLAGS) -O0 $< -o results/cert_O0
	$(CC) $(CFLAGS) -O2 $< -o results/cert_O2
	$(CC) $(CFLAGS) -O1 -fsanitize=undefined,address -fno-sanitize-recover=all $< -o results/cert_ubsan
	objdump -d results/cert_O2 > results/c99_dis_O2.txt
	test "$$(grep -ciE '\bv?fn?m(add|sub)' results/c99_dis_O2.txt || true)" -eq 0
	results/cert_O0 > results/c99_O0.txt
	results/cert_O2 > results/c99_O2.txt
	results/cert_ubsan > results/c99_ubsan.txt
	test "$$(sha256sum results/c99_O0.txt | cut -d' ' -f1)" = "$$(sha256sum results/c99_O2.txt | cut -d' ' -f1)"
	diff -u results/c99_O0.txt results/c99_O2.txt
	diff -u results/c99_O0.txt results/c99_ubsan.txt
	results/cert_O0 --selftest
	@rm -f results/cert_O0 results/cert_O2 results/cert_ubsan results/c99_dis_O2.txt results/c99_O0.txt results/c99_O2.txt results/c99_ubsan.txt

figures:
	OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 $(PYTHON) -B code/generate_figures.py

pdf: $(PAPER_PDF) intro/intro.pdf

$(PAPER_PDF): paper.md $(wildcard figures/*.png)
	$(MDTEXPDF) convert --read-metadata $< $@

intro/intro.pdf: intro/intro.md $(wildcard figures/*.png)
	cd intro && $(MDTEXPDF) convert --read-metadata intro.md intro.pdf

lean:
	cd lean && lake exe cache get && lake build MixedDR && lake env lean AxiomsCheck.lean && lake env leanchecker MixedDR

sums:
	find README.md paper.md $(PAPER_PDF) intro code figures lean/MixedDR.lean lean/Challenge.lean lean/AxiomsCheck.lean lean/lakefile.lean lean/lean-toolchain lean/lake-manifest.json results PROVENANCE.md CITATION.cff LICENSE LICENSE-paper.md Makefile -maxdepth 2 -type f ! -name SHA256SUMS ! -name '*.pyc' | LC_ALL=C sort | xargs sha256sum > results/SHA256SUMS

verify-sums:
	sha256sum -c --quiet results/SHA256SUMS

clean:
	rm -f $(PAPER_PDF) intro/intro.pdf
