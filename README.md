# Sharp All-Index Conditional Fixed-Ground Ratio Envelope and Boundary Phase Transition for 1D Mixed Dirichlet-Robin Schrödinger Operators

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-31. Research paper.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25822392.svg)](https://doi.org/10.5281/zenodo.25822392)

Archived at [doi:10.5281/zenodo.25822392](https://doi.org/10.5281/zenodo.25822392).

For the one-dimensional Schrödinger operator `-u'' + V(x) u = lambda u` on `[0, 1]` with nonnegative `L^1` potential `V >= 0`, Dirichlet condition `u(0) = 0`, and Robin condition `u'(1) + alpha u(1) = 0` (`alpha > -1`), this research paper establishes the sharp all-index fixed-ground ratio envelope for negative coupling `alpha = -b in (-1, 0)` and the boundary phase transition across `alpha >= 0`.

## Main results

- **All-index conditional fixed-ground envelope (Theorem 1).** Fix `alpha = -b in (-1, 0)`, `j >= 2`, and `F(k) := arctan(k / b)`. Among all `V >= 0` in `L^1([0, 1])` (and even within nonnegative convex potentials) with ground frequency `k = sqrt(lambda_1(V)) >= k_free(-b)`, the sharp supremum of `sqrt(lambda_j(V)) / k` is the unique root `r_j(k; b) > 2j - 1` of `r F(k) = (j - 1) pi + F(r k)`. Equality holds if and only if `k = k_free(-b)` and `V = 0` a.e.; for `k > k_free(-b)` the bound is strict yet saturated by tuned convex left walls `A(a - x)_+`.
- **Unrestricted negative-Robin bound (Corollary 1).** Because `r_j(k; b)` decreases strictly in `k` toward `2j - 1`, `lambda_j(V; alpha) / lambda_1(V; alpha) <= lambda_j(0; alpha) / lambda_1(0; alpha)` holds for every `alpha in (-1, 0]` and every `j >= 2`, with equality if and only if `V = 0` a.e.
- **Boundary phase transition at `alpha = 0` (Theorem 2).** At `alpha = 0`, the supremum is `(2j - 1)^2`, attained solely at `V = 0` a.e. For every finite `alpha > 0`, `lambda_j(V; alpha) / lambda_1(V; alpha) < (2j - 1)^2` strictly for every `V >= 0`, yet the supremum over nonnegative `L^1` potentials (and even convex nonnegative potentials) remains `(2j - 1)^2`, realized by boundary-pinching walls `A(a - x)_+` as `A -> +infty` and `a -> 1^-`, before jumping discontinuously to `j^2` at `alpha = +infty`.

## Contents

| Path | What it is |
|:--|:--|
| `paper.md`, `mixed-dirichlet-robin-conditional-ratio-envelope.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | an introduction for non-specialists |
| `lean/` | Lean 4 formalization on Mathlib v4.36.0 (`MixedDR.lean`, `Challenge.lean`, `AxiomsCheck.lean`) |
| `code/` | zero-libm C99 rational certifier (`certify_mixed_dr.c`), numerical verification (`verify.py`, `run_all.py`), and figure script |
| `figures/` | the three figures, as PDF and PNG |
| `results/` | archived check outputs, Lean build log, boundary scan, and file checksums |
| `PROVENANCE.md` | how the paper was made and what has not been done |

## Verification

```
pip install -r code/requirements.txt
make check      # pure NumPy/mpmath verification across (-1, +inf)
make c99        # zero-libm C99 3-way parity (-O0 == -O2 == UBSan+ASan) and --selftest
make figures    # redraws all three figures
make pdf        # builds paper and intro PDFs via mdtexpdf
make lean       # needs elan; builds MixedDR and runs leanchecker
```

## Cite as

Michaël Perreault, *Sharp All-Index Conditional Fixed-Ground Ratio Envelope and Boundary Phase Transition for 1D Mixed Dirichlet-Robin Schrödinger Operators*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The text and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The accompanying code and Lean project are licensed under the MIT License (`LICENSE`).
