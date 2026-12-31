---
title: "Walls, springs, and vibration ratios: an introduction to the Dirichlet-Robin eigenvalue envelope"
description: "A plain-language introduction to the paper: pinning one end of a vibrating string and attaching an elastic spring at the other creates a sharp energy-dependent ceiling on overtone ratios and an abrupt phase transition when the spring turns from destabilizing to restoring."
author: "Michaël Perreault"
date: "2026-12-31"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
header_title: "Dirichlet-Robin vibration ratios"
---

**Abstract.** A stretched string on the interval from zero to one, pinned at the left end and attached to an elastic spring at the right end, has a discrete sequence of pure vibration frequencies determined by the stiffness of the spring and by any nonnegative potential barrier placed along the string. In 1987, Mark Ashbaugh and Rafael Benguria proved that when both ends are pinned, no nonnegative barrier can make the ratio of the second frequency to the first exceed two, or the $j$-th to the first exceed $j$. When the right end instead carries an elastic spring, the behaviour changes dramatically depending on whether the spring pushes outward or pulls inward. This text explains two new results: first, when the spring pushes outward, fixing the fundamental frequency yields an exact transcendental ceiling on every higher frequency ratio, achieved in the limit by a tall triangular ramp wall that crowds the vibration onto a free right subinterval; second, as soon as the spring pulls inward with any positive stiffness, the optimal ratio never exceeds the free-end value, yet pushing a convex wall right up to the spring lets the ratio climb arbitrarily close to that free-end ceiling before dropping discontinuously at the fully pinned limit. It accompanies a research paper that contains the complete proofs.

**Keywords.** eigenvalue ratios; Schrödinger operator; mixed Dirichlet-Robin boundary conditions; phase transition; Prüfer phase.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822392](https://doi.org/10.5281/zenodo.25822392). This text is licensed under CC BY 4.0.*

# From pinned strings to elastic ends {#sec.intro}

Take a uniform vibrating string of length one. If both ends are clamped still (Dirichlet boundary conditions), the pure vibration frequencies are $1\pi, 2\pi, 3\pi, \dots$, so the ratio of the $j$-th frequency to the fundamental is $j$. If the left end is clamped and the right end is free to slide vertically without friction (Neumann boundary condition, $\alpha = 0$), only odd quarter-wavelengths fit, so the frequencies are $\frac{\pi}{2}, \frac{3\pi}{2}, \frac{5\pi}{2}, \dots$ and the frequency ratios are the odd integers $2j - 1$.

Now attach a spring at the right end, enforcing $u'(1) + \alpha u(1) = 0$. When $\alpha > 0$, the spring pulls the right end back toward equilibrium; when $\alpha = -b \in (-1, 0)$, the end experiences a mild outward pull that lowers the fundamental frequency without destabilizing the string. Adding a nonnegative potential energy barrier $V(x) \ge 0$ raises every eigenvalue, but raises the fundamental and higher modes by different amounts. Mark Ashbaugh and Rafael Benguria [AB87; AB89; AB93] showed that for pinned ends, adding $V \ge 0$ can never increase $\lambda_j/\lambda_1$ above $j^2$. Yu-Ling Huang and Chun-Kong Law [HL96, p. 1435] extended Prüfer-angle comparisons to general separated boundary conditions, obtaining an implicit fixed-ground upper inequality for continuous potentials as well as the strict bound $\lambda_j/\lambda_1 < (2j - 1)^2$ when the right spring is restoring ($\alpha > 0$). What remained open was a direct $L^1$ stopped-phase proof with full equality characterization, whether nonnegative convex ramp potentials actually saturate the fixed-ground curve across all upper modes, and whether convex potentials likewise saturate the $(2j - 1)^2$ ceiling across all finite $\alpha > 0$ right up to the pinned endpoint $\alpha = +\infty$.

# Fixing the ground frequency under outward coupling {#sec.envelope}

Suppose $\alpha = -b \in (-1, 0)$ and we observe a potential $V \ge 0$ whose fundamental frequency is $k = \sqrt{\lambda_1(V)}$. Think of $k$ as setting the residual space available to the wave. By rewriting $(u', ku)$ in polar coordinates via Heinz Prüfer's phase angle $\theta(x)$ [Pru26], the ground phase starts at $0$ and must finish at $F(k) = \arctan(k/b)$ at $x = 1$, whereas the $j$-th mode must reach $(j - 1)\pi + F(K_j)$.

Notice that for a free interval of length $\ell = F(k)/k < 1$ (which holds strictly whenever $k > k_{\mathrm{free}}(-b)$), a wave with frequency $k$ fits the exact ground condition on $[1-\ell, 1]$ if it is pinned to zero at $x = 1-\ell$. If we place a steep convex ramp wall $V_A(x) = A(a - x)_+$ on the left with $a \approx 1 - \ell$, the barrier squeezes the eigenfunctions out of $[0, a]$ and traps them on the residual interval $[1-\ell, 1]$, where the $j$-th frequency ratio $r = K_j/k$ solves
$$r \, F(k) = (j - 1)\pi + F(rk).$$
The main theorem gives a direct $L^1$ stopped-phase proof and complete equality characterization for this upper bound $r_j(k; b)$, and proves that it is asymptotically sharp even within the cone of convex nonnegative potentials for every $k > k_{\mathrm{free}}(-b)$. Because $r_j(k; b)$ is strictly decreasing in $k$, the largest ratio overall occurs at $V \equiv 0$.

![Left: sharp conditional envelope $r_2(k; b)$ for $b = \pi/(2\sqrt{3})$ (solid curve) with free attainment at $k_{\mathrm{free}} = \pi/6$ and witness point $(\pi/2, 4.3747)$. Right: decay of $r_j(k; b) - (2j - 1)$ toward the Neumann asymptote as $k$ increases.](../figures/fig1_conditional_envelope.png){width=94%}

<!-- audio-description
Figure 1 has two panels. Left panel: ground frequency k on the horizontal axis and frequency ratio sqrt(lambda_2)/k on the vertical axis, showing the decreasing blue envelope curve above all green sample points and passing through the orange free point and purple witness diamond. Right panel: semi-log curves showing r_j(k; b) - (2j - 1) decaying toward zero for j = 2, 3, and 4.
-->

Figure 1 shows the conditional envelope for $b = \pi/(2\sqrt{3})$: every sampled nonnegative potential sits strictly below the curve once $k$ exceeds the free ground frequency, and the curve approaches $2j - 1$ from above as $k$ grows.

# The phase transition across $\alpha = 0$ {#sec.phase}

When $\alpha$ crosses zero into the restoring regime $\alpha > 0$, a striking asymmetry appears. For the zero potential $V \equiv 0$, the free ratio $\lambda_j(0;\alpha)/\lambda_1(0;\alpha)$ drops smoothly from $(2j - 1)^2$ at $\alpha = 0$ down toward $j^2$ as $\alpha \to +\infty$. One might expect the supremum over $V \ge 0$ to drop alongside it.

Instead, the supremum stays locked at $(2j - 1)^2$ for every finite $\alpha > 0$, never attained by any $L^1$ potential! The mechanism is boundary pinching: if we push a tall convex ramp $A(a - x)_+$ toward $a \to 1^-$ so that the remaining free interval has tiny length $\ell = 1 - a \to 0^+$, rescaling $[a, 1]$ back to unit length multiplies the spring stiffness by $\ell$, giving an effective Robin parameter $\alpha_{\mathrm{eff}} = \alpha\ell \to 0^+$. To a mode compressed into a microscopic sliver near the right boundary, any finite spring behaves like a completely free Neumann end, driving the eigenvalue ratio arbitrarily close to $(2j - 1)^2$. Only at $\alpha = +\infty$, where the endpoint is rigidly pinned, does this boundary-pinching escape vanish and the supremum drop abruptly from $(2j - 1)^2$ to $j^2$.

# How the results are checked {#sec.check}

All analytical proofs are presented in full in the accompanying research paper. Nine supporting algebraic, trigonometric, and envelope-root lemmas (the stopped non-integer sine domination bound, Prüfer drift algebra, envelope existence, uniqueness, strict monotonicity, high-frequency limit, residual length bound, and strict positive-coupling angle gap) are formally verified in Lean 4 (`lean/`) with zero `sorry` placeholders and standard axioms only, checked by `leanchecker`. An independent zero-libm ISO C99 rational interval certifier (`code/certify_mixed_dr.c`) brackets the $j = 2$ witness root inside $(4.37469, 4.37470)$ with identical output across optimization levels and sanitizers, and Python scripts (`code/verify.py`) verify finite-grid tolerances across hundreds of potentials and convex-wall limits.

# Acknowledgements {-}

We are grateful to Mark S. Ashbaugh and Rafael D. Benguria, whose Prüfer-phase ratio comparison in *Eigenvalue ratios for Sturm-Liouville operators*, J. Differential Equations 103 [AB93], and to Yu-Ling Huang and Chun-Kong Law, whose separated-boundary extension in *Eigenvalue ratios for the regular Sturm-Liouville system*, Proc. Amer. Math. Soc. 124 [HL96], led us to the fixed-ground envelope and boundary phase transition on which the paper is built.

# Use of AI {-}

ChatGPT (OpenAI), Gemini (Google), Grok (xAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {-}

*Sharp All-Index Conditional Fixed-Ground Ratio Envelope and Boundary Phase Transition for 1D Mixed Dirichlet-Robin Schrödinger Operators*, Michaël Perreault. Research paper, version 1.0, 2026-12-30 (in the same archive as this text). It contains the full statements, proofs, Lean 4 formalization, verification scripts, and figures.

# References {-}

- **[AB87]** M. S. Ashbaugh, R. D. Benguria, *Best constant for the ratio of the first two eigenvalues of one-dimensional Schrödinger operators with positive potentials*, Proc. Amer. Math. Soc. **99** (1987), no. 3, 598-599, doi:10.1090/S0002-9939-1987-0875408-4.
- **[AB89]** M. S. Ashbaugh, R. D. Benguria, *Optimal bounds for ratios of eigenvalues of one-dimensional Schrödinger operators with Dirichlet boundary conditions and positive potentials*, Comm. Math. Phys. **124** (1989), no. 3, 403-415, doi:10.1007/BF01219657.
- **[AB93]** M. S. Ashbaugh, R. D. Benguria, *Eigenvalue ratios for Sturm-Liouville operators*, J. Differential Equations **103** (1993), no. 1, 205-219, doi:10.1006/jdeq.1993.1047.
- **[HL96]** Y.-L. Huang, C.-K. Law, *Eigenvalue ratios for the regular Sturm-Liouville system*, Proc. Amer. Math. Soc. **124** (1996), no. 5, 1427-1436, doi:10.1090/S0002-9939-96-03396-5.
- **[Pru26]** H. Prüfer, *Neue Herleitung der Sturm-Liouvilleschen Reihenentwicklung stetiger Funktionen*, Math. Ann. **95** (1926), no. 1, 499-518, doi:10.1007/BF01206624.
