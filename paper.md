---
title: "Sharp All-Index Conditional Fixed-Ground Ratio Envelope and Boundary Phase Transition for 1D Mixed Dirichlet-Robin Schrödinger Operators"
description: "For one-dimensional Schrödinger operators with nonnegative L1 potentials, Dirichlet left endpoint, and Robin right endpoint u'(1)+alpha u(1)=0, we prove the sharp all-index fixed-ground ratio envelope for alpha in (-1,0) via non-integer stopped Prüfer phases and convex-wall compactness, and establish the phase transition at alpha=0."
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
header_title: "Mixed Dirichlet-Robin ratio envelope"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Consider the one-dimensional Schrödinger operator $H_V u = -u'' + V(x)u$ on $[0,1]$ with nonnegative potential $V \in L^1([0,1])$, Dirichlet condition $u(0)=0$, and Robin condition $u'(1)+\alpha u(1)=0$ for $\alpha > -1$. Let $k = \sqrt{\lambda_1(V)} \ge k_{\mathrm{free}}(\alpha) > 0$ be the ground frequency. While an implicit continuous-potential upper inequality follows from Huang and Law (1996), here we give a direct $L^1$ stopped-Prüfer proof with full rigidity, establish sharpness within convex potentials, and resolve the $\alpha \ge 0$ phase transition. For $\alpha = -b \in (-1,0)$ and $j \ge 2$, the sharp supremum of $\sqrt{\lambda_j(V)}/k$ at prescribed $k$ is the unique root $r_j(k;b) > 2j-1$ of $r\arctan(k/b) = (j-1)\pi + \arctan(rk/b)$; equality holds if and only if $k = k_{\mathrm{free}}(-b)$ and $V = 0$ a.e., whereas for $k > k_{\mathrm{free}}(-b)$ the strict ceiling is saturated by convex walls $A(a-x)_+$. Because $r_j(k;b)$ decreases strictly toward $2j-1$, $\lambda_j(V;\alpha)/\lambda_1(V;\alpha) \le \lambda_j(0;\alpha)/\lambda_1(0;\alpha)$ holds on $(-1,0]$ with equality only at $V=0$. Across $\alpha \ge 0$, the supremum equals $(2j-1)^2$ at $\alpha=0$ (attained solely at $V=0$), remains $(2j-1)^2$ unattained even among convex nonnegative potentials for every finite $\alpha > 0$ via boundary pinching $a \to 1^-$, and drops discontinuously to $j^2$ at $\alpha=+\infty$. Core lemmas are formalized in Lean 4, and the witness root is certified in zero-libm rational interval arithmetic.

**Keywords.** eigenvalue ratios, Schrödinger operator, Dirichlet-Robin boundary conditions, Prüfer phase, convex potentials, boundary phase transition.

**MSC 2020.** 34L15 (primary); 34B24, 34C10, 47E05 (secondary).

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822392](https://doi.org/10.5281/zenodo.25822392). Research paper. The text is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

# Introduction {#sec.intro}

## Setting and main results {#sec.results}

On the unit interval $[0,1]$, consider the self-adjoint Sturm-Liouville operator
$$H_V u = -u'' + V(x) u, \qquad u(0) = 0, \qquad u'(1) + \alpha u(1) = 0, \tag{1}$$
with real-valued potential $V \in L^1([0,1])$ satisfying $V(x) \ge 0$ almost everywhere and Robin parameter $\alpha \in (-1, +\infty]$. Throughout this paper, $\alpha = +\infty$ denotes the Dirichlet-Dirichlet condition $u(0) = u(1) = 0$, acting on $H_0^1((0,1))$ rather than $H_0^1((0,1])$. For every $\alpha \in (-1, +\infty]$ and $V \ge 0$ in $L^1([0,1])$, the quadratic form associated with (1) is strictly coercive (Lemma \ref{lem:positivity}), so the spectrum consists of simple positive eigenvalues
$$0 < \lambda_1(V; \alpha) < \lambda_2(V; \alpha) < \dots < \lambda_j(V; \alpha) < \dots$$
accumulating only at $+\infty$. We write $k := \lambda_1(V; \alpha)^{1/2} > 0$ for the ground frequency and $k_{\mathrm{free}}(\alpha) := \lambda_1(0; \alpha)^{1/2} > 0$ for the free ground frequency at $V \equiv 0$.

Classical results of Ashbaugh and Benguria establish the sharp unrestricted upper bound $\lambda_2(V)/\lambda_1(V) \le 4$ [AB87] and $\lambda_j(V)/\lambda_1(V) \le j^2$ for all $j \ge 2$ [AB89; AB93] in the Dirichlet-Dirichlet case ($\alpha = +\infty$). Huang and Law [HL96, Theorem 8 and p. 1435] extend modified Prüfer comparisons to separated endpoints for continuous potentials $V \ge 0$, obtaining in the last paragraph of [HL96, p. 1435] the implicit upper inequality $s D(k) \le (j - 1)\pi + D(sk)$, where $s = \lambda_j(V)^{1/2}/k$ and $D(t) = \mathrm{arccot}(-\alpha/t)$ (written in [HL96] via $\cot\delta = -\alpha$). Passing to $L^1$ limits already recovers the weak upper inequalities for fixed ground energy and $\alpha \in (-1, +\infty)$. What remained unproved in [HL96] are: (a) a direct $L^1([0,1])$ stopped-Prüfer proof with full equality and strictness characterization across all $k \ge k_{\mathrm{free}}(-b)$ and all finite $\alpha > 0$, (b) sharpness and asymptotic saturation of the conditional envelope within the cone of nonnegative convex potentials for every $k > k_{\mathrm{free}}(-b)$, and (c) the exact boundary phase transition showing that $(2j - 1)^2$ remains the sharp supremum (even over convex nonnegative potentials) across all finite $\alpha > 0$ via boundary pinching before dropping discontinuously to $j^2$ at $\alpha = +\infty$.

Our first main theorem gives the complete, sharp all-index answer on the negative-coupling regime $\alpha = -b \in (-1, 0)$. Define the free boundary-angle map
$$F(k) := \arctan\!\left(\frac{k}{b}\right) \in \left(0, \frac{\pi}{2}\right), \qquad k > 0.$$

```{=latex}
\begin{theorem}[All-index conditional fixed-ground envelope]\label{thm:envelope}
```

Fix $\alpha = -b \in (-1, 0)$ and an index $j \ge 2$.
1. For every $k > 0$, the transcendental envelope equation
   $$r \, F(k) = (j - 1)\pi + F(r k) \tag{2}$$
   has a unique solution $r = r_j(k; b) \in (2j - 1, +\infty)$. The map $k \mapsto r_j(k; b)$ is strictly decreasing on $(0, +\infty)$, satisfies $\lim_{k \to +\infty} r_j(k; b) = 2j - 1$, and at the free ground frequency obeys $r_j(k_{\mathrm{free}}(-b); b) = \sqrt{\lambda_j(0; -b)} / k_{\mathrm{free}}(-b)$.
2. For every $V \in L^1([0,1])$ with $V \ge 0$ a.e. and prescribed ground frequency $k = \sqrt{\lambda_1(V; -b)} \ge k_{\mathrm{free}}(-b)$,
   $$\frac{\sqrt{\lambda_j(V; -b)}}{k} \le r_j(k; b). \tag{3}$$
   Equality holds in (3) if and only if $k = k_{\mathrm{free}}(-b)$ and $V = 0$ a.e.; for every $k > k_{\mathrm{free}}(-b)$, inequality (3) is strict.
3. For every $k > k_{\mathrm{free}}(-b)$, the bound $r_j(k; b)$ is sharp even when $V$ is restricted to the cone of nonnegative convex potentials on $[0,1]$: letting $\ell := F(k)/k \in (0, 1)$, for every sufficiently large $A > 0$ there exists a unique wall position $a(A) \in (0, 1)$ such that the convex left-wall potential $V_{A, a(A)}(x) := A(a(A) - x)_+$ has $\sqrt{\lambda_1(V_{A, a(A)}; -b)} = k$, with $\lim_{A \to +\infty} a(A) = 1 - \ell$ and
   $$\lim_{A \to +\infty} \frac{\sqrt{\lambda_j(V_{A, a(A)}; -b)}}{k} = r_j(k; b).$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.envelope
label: PROVED
-->

Because $k \mapsto r_j(k; b)$ is strictly decreasing for every $b \in (0, 1)$ and $k = \sqrt{\lambda_1(V; -b)} \ge k_{\mathrm{free}}(-b)$ with equality if and only if $V = 0$ a.e., Theorem \ref{thm:envelope} immediately implies the sharp unrestricted ratio bound across the entire interval $\alpha \in (-1, 0]$.

```{=latex}
\begin{corollary}[Unrestricted negative-Robin ratio bound]\label{cor:unrestricted}
```

For every $\alpha \in (-1, 0]$, every index $j \ge 2$, and every $V \in L^1([0,1])$ with $V \ge 0$ a.e.,
$$\frac{\lambda_j(V; \alpha)}{\lambda_1(V; \alpha)} \le \frac{\lambda_j(0; \alpha)}{\lambda_1(0; \alpha)}, \tag{4}$$
with equality if and only if $V = 0$ a.e.

```{=latex}
\end{corollary}
```

<!-- statement
id: cor.unrestricted
label: PROVED
-->

By contrast, once $\alpha$ crosses zero into the positive-coupling regime $\alpha > 0$, the free potential $V \equiv 0$ ceases to maximize $\lambda_j/\lambda_1$, yet the supremum freezes at the Neumann value $(2j - 1)^2$ rather than rising with $\alpha$ or falling smoothly toward $j^2$.

```{=latex}
\begin{theorem}[Boundary phase transition at $\alpha = 0$ and Dirichlet jump]\label{thm:phase}
```

Fix an index $j \ge 2$.
1. At the Dirichlet-Neumann endpoint $\alpha = 0$,
   $$\sup_{V \in L^1([0,1]),\, V \ge 0} \frac{\lambda_j(V; 0)}{\lambda_1(V; 0)} = (2j - 1)^2,$$
   attained if and only if $V = 0$ a.e.
2. For every finite $\alpha > 0$ and every $V \in L^1([0,1])$ with $V \ge 0$ a.e., the strict inequality
   $$\frac{\lambda_j(V; \alpha)}{\lambda_1(V; \alpha)} < (2j - 1)^2 \tag{5}$$
   holds, yet the supremum remains unchanged, even over convex nonnegative potentials:
   $$\sup_{\substack{V \in L^1([0,1]) \\ V \ge 0\text{ convex}}} \frac{\lambda_j(V; \alpha)}{\lambda_1(V; \alpha)} = \sup_{\substack{V \in L^1([0,1]) \\ V \ge 0}} \frac{\lambda_j(V; \alpha)}{\lambda_1(V; \alpha)} = (2j - 1)^2, \tag{6}$$
   realized asymptotically by the boundary-pinching convex walls $V_{A, a}(x) = A(a - x)_+$ in the iterated limit $A \to +\infty$ followed by $a \to 1^-$.
3. At $\alpha = +\infty$ (Dirichlet-Dirichlet), the supremum drops discontinuously from $(2j - 1)^2$ to $j^2$, attained if and only if $V = 0$ a.e.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.phase
label: PROVED
-->

In particular, for $j = 2$, the sharp unrestricted supremum $\sup_{V \ge 0} \lambda_2(V; \alpha)/\lambda_1(V; \alpha)$ equals $\lambda_2(0; \alpha)/\lambda_1(0; \alpha) > 9$ on $(-1, 0)$, freezes at $9$ across the entire half-line $[0, +\infty)$ (attained at $\alpha = 0$ and unattained for every finite $\alpha > 0$), and jumps down from $9$ to $4$ at $\alpha = +\infty$.

## Relation to earlier work {#sec.prior}

Prüfer coordinates [Pru26] were adapted to eigenvalue ratio bounds by Ashbaugh and Benguria [AB87; AB89; AB93] using the scaled phase $\tan\theta = k u / u'$ and integer multiple-angle comparisons $|\sin(m\theta)| \le m\sin\theta$ on $[0, \pi]$ (with [AB87] establishing the first ratio $j=2$ and [AB89] covering all $j \ge 2$). Yu-Ling Huang and Chun-Kong Law [HL96] extended that method to general separated boundary conditions $u(0)\cos\gamma_0 - u'(0)\sin\gamma_0 = 0$ and $u(1)\cos\gamma_1 + u'(1)\sin\gamma_1 = 0$ for continuous potentials (with lower estimates studied later by Law and Huang [LH98] and midpoint single-well gap refinements by Horváth [Hor03, Theorem 1.1]). In particular, the last paragraph of [HL96, p. 1435] derives the implicit inequality $s D(k) \le (j - 1)\pi + D(sk)$ for $D(t) = \mathrm{arccot}(-\alpha/t)$ by real-multiplier Prüfer comparison (Theorem 3, Corollary 4, and Theorem 8 of [HL96]) under continuous $V \ge 0$, which already yields the weak upper inequalities in (3), (4), and (5) upon $L^1$ approximation.

The present paper complements [HL96] in three respects. First, while [HL96, p. 1435] already yields the weak upper inequalities in (3) and (4) as well as the strict inequality in (5) for continuous $V \ge 0$ (since $\theta_1(1) = \frac{\pi}{2} + \arctan(\alpha/k) > \frac{\pi}{2}$ strictly for finite $\alpha > 0$), we give a direct Carathéodory $L^1([0,1])$ proof via a stopping-time Grönwall comparison at the first hit of $j\pi/r$ (handling interior non-monotonicity of $\theta_1(x)$ without continuous-$V$ approximation), paired with the non-integer stopped domination bound $|\sin(r\theta)| \le r\sin\theta$ on $[0, j\pi/r]$ and full rigidity: equality holds in (3) iff $k = k_{\mathrm{free}}(-b)$ and $V = 0$ a.e. (and in (4) iff $V = 0$ a.e.). Second, we prove that the conditional ceiling $r_j(k; b)$ is asymptotically saturated for every $k > k_{\mathrm{free}}(-b)$ even within the cone of nonnegative convex potentials via tuned left-wall ramps $V_{A, a(A)}$. Third, we establish the exact convex-wall saturation of $(2j - 1)^2$ across all finite $\alpha > 0$ via boundary pinching ($A \to +\infty$ followed by $a \to 1^-$) and contrast it with the discontinuous drop to $j^2$ at $\alpha = +\infty$.

# Variational foundation and scaled Prüfer coordinates {#sec.prufer}

## Form domain and positivity {#sec.form}

We record the quadratic-form properties needed for $L^1$ potentials with negative Robin coupling $\alpha > -1$. Let $H_0^1((0,1]) := \{u \in H^1(0,1) : u(0) = 0\}$ equipped with the norm $\|u'\|_{L^2(0,1)}$.

```{=latex}
\begin{lemma}[Form coercivity and ground positivity]\label{lem:positivity}
```

Let $\alpha \in (-1, +\infty)$ be finite and $V \in L^1([0,1])$ with $V \ge 0$ a.e.
1. For every $u \in H_0^1((0,1])$, $|u(1)|^2 \le \|u'\|_{L^2(0,1)}^2$ and $\|u\|_{L^\infty([0,1])}^2 \le \|u'\|_{L^2(0,1)}^2$. Consequently the form
   $$\mathcal{Q}_{V,\alpha}[u] := \int_0^1 \big(|u'(x)|^2 + V(x)|u(x)|^2\big)\,dx + \alpha |u(1)|^2$$
   is closed, symmetric, and strictly coercive on $H_0^1((0,1])$, with $\mathcal{Q}_{V,\alpha}[u] \ge \min\{1, 1+\alpha\}\|u'\|_{L^2(0,1)}^2$.
2. The spectrum of $H_V$ is discrete and simple: $0 < \lambda_1(0;\alpha) \le \lambda_1(V;\alpha) < \lambda_2(V;\alpha) < \dots$.
3. The first eigenfunction $u_1$ normalized by $u_1'(0) > 0$ satisfies $u_1(x) > 0$ for all $x \in (0, 1]$, and $\lambda_1(V;\alpha) = \lambda_1(0;\alpha)$ if and only if $V = 0$ a.e.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.positivity
label: PROVED
-->

*Proof.* For $u \in H_0^1((0,1])$ and $x \in [0,1]$, Cauchy-Schwarz gives $|u(x)|^2 = |\int_0^x u'(t)\,dt|^2 \le x \int_0^x |u'(t)|^2\,dt \le \|u'\|_{L^2}^2$. Taking $x = 1$ yields $|u(1)|^2 \le \|u'\|_{L^2}^2$, and taking the supremum over $x \in [0,1]$ yields $\int_0^1 V |u|^2\,dx \le \|V\|_{L^1}\|u'\|_{L^2}^2$. Since $1 + \alpha > 0$, for $\alpha \in (-1,0)$ we have $\mathcal{Q}_{V,\alpha}[u] \ge (1+\alpha)\|u'\|_{L^2}^2 + \int_0^1 V|u|^2\,dx \ge (1+\alpha)\|u'\|_{L^2}^2$, while for $\alpha \ge 0$ we have $\mathcal{Q}_{V,\alpha}[u] \ge \|u'\|_{L^2}^2$. Thus $\mathcal{Q}_{V,\alpha}$ is a closed coercive form on $H_0^1((0,1])$, and compact embedding $H_0^1((0,1]) \hookrightarrow L^2(0,1)$ yields a discrete spectrum.

Simplicity holds because any two eigenfunctions at the same eigenvalue satisfy $u(0) = v(0) = 0$ and are therefore linearly dependent. Because $\mathcal{Q}_{V,\alpha}[|u_1|] = \mathcal{Q}_{V,\alpha}[u_1]$, $|u_1|$ is also a ground-state eigenfunction. Since $-u'' + V u = \lambda_1 u$ has Carathéodory uniqueness in $W^{2,1}([0,1]) \subset C^1([0,1])$, a nontrivial solution cannot have $u(x_0) = u'(x_0) = 0$ at any $x_0 \in [0,1]$. If $|u_1|$ vanished at some $x_0 \in (0,1)$, it would attain an interior minimum there with $|u_1|'(x_0) = 0$, contradiction; similarly $u_1(1) = 0$ together with $u_1'(1) + \alpha u_1(1) = 0$ would force $u_1'(1) = 0$. Hence $u_1 > 0$ on $(0,1]$ when $u_1'(0) > 0$.

Finally, $\mathcal{Q}_{V,\alpha} \ge \mathcal{Q}_{0,\alpha}$ gives $\lambda_1(V;\alpha) \ge \lambda_1(0;\alpha) > 0$. If $\lambda_1(V;\alpha) = \lambda_1(0;\alpha)$, testing $\mathcal{Q}_{0,\alpha}$ with the $L^2$-normalized ground eigenfunction $u_1$ of $H_V$ gives $\lambda_1(0;\alpha) \le \mathcal{Q}_{0,\alpha}[u_1] = \lambda_1(V;\alpha) - \int_0^1 V u_1^2\,dx$, forcing $\int_0^1 V u_1^2\,dx = 0$; since $u_1 > 0$ on $(0,1]$ and $V \ge 0$, we conclude $V = 0$ a.e. For the Dirichlet endpoint $\alpha = +\infty$, the standard quadratic form $\mathcal{Q}_{V,+\infty}[u] = \int_0^1 (|u'|^2 + V|u|^2)\,dx$ on $H_0^1((0,1))$ likewise has discrete simple positive spectrum $\lambda_1(V;+\infty) \ge \pi^2$, with ground mode $u_1 > 0$ on $(0,1)$ and $\lambda_1(V;+\infty) = \pi^2$ iff $V = 0$ a.e. $\square$

The free eigenvalues $k_j(\alpha) = \sqrt{\lambda_j(0;\alpha)}$ satisfy $u(x) = \sin(k x)$ with $k \cos k + \alpha \sin k = 0$. For $\alpha = -b \in (-1,0)$, $k_{\mathrm{free}}(-b)$ is the unique root of $\tan k = k/b$ in $(0, \pi/2)$ (because $\tan k / k$ increases from $1$ to $+\infty$ on $(0, \pi/2)$ while $1/b > 1$), and $k_j(-b) \in ((j-1)\pi, (j-\frac{1}{2})\pi)$ satisfies $k_j = (j-1)\pi + \arctan(k_j/b)$. For $\alpha = 0$, $k_j(0) = (j - \frac{1}{2})\pi$. For $\alpha \in (0, +\infty)$, $k_j(\alpha) \in ((j-\frac{1}{2})\pi, j\pi)$ satisfies $k_j = (j-1)\pi + \frac{\pi}{2} + \arctan(\alpha/k_j)$.

## Scaled and unscaled Prüfer phases {#sec.phases}

For any frequency $K > 0$ and potential $V \in L^1([0,1])$, let $u(\cdot; K) \in W^{2,1}([0,1])$ be the unique Carathéodory solution of
$$-u'' + V(x)u = K^2 u, \qquad u(0) = 0, \qquad u'(0) = 1.$$
Since $(u'(x;K))^2 + K^2 u(x;K)^2 > 0$ everywhere on $[0,1]$, the scaled Prüfer angle $\theta(\cdot; K) \in W^{1,1}([0,1])$ is uniquely defined as the continuous lift with $\theta(0; K) = 0$ satisfying
$$u'(x; K) = \rho(x)\cos\theta(x; K), \qquad K u(x; K) = \rho(x)\sin\theta(x; K), \qquad \rho(x) > 0.$$
Differentiating $\tan\theta = K u / u'$ away from $\cos\theta = 0$ (and $\cot\theta = u'/(Ku)$ away from $\sin\theta = 0$) gives the Carathéodory differential equation
$$\theta'(x; K) = K - \frac{V(x)}{K}\sin^2\theta(x; K) \qquad \text{a.e. on } [0,1], \qquad \theta(0; K) = 0. \tag{7}$$

To link the endpoint angle $\theta(1; K)$ cleanly to the eigenvalue ordering even when the target angle itself varies with $K$, introduce the unscaled Prüfer angle $\phi(\cdot; \lambda) \in W^{1,1}([0,1])$ at energy $\lambda = K^2 > 0$, defined continuously from $\phi(0; \lambda) = 0$ by $(u', u) = R(\cos\phi, \sin\phi)$ with $R > 0$.

```{=latex}
\begin{lemma}[Frequency-order correspondence]\label{lem:order}
```

Fix $\alpha \in (-1, +\infty]$, $V \in L^1([0,1])$ with $V \ge 0$ a.e., and $j \ge 1$. For $K > 0$, define the scaled target angle
$$\theta_j^{\mathrm{target}}(K; \alpha) := \begin{cases}
(j - 1)\pi + \arctan(K/b) & \text{if } \alpha = -b \in (-1, 0), \\
(j - \frac{1}{2})\pi & \text{if } \alpha = 0, \\
(j - 1)\pi + \frac{\pi}{2} + \arctan(\alpha/K) & \text{if } \alpha \in (0, +\infty), \\
j\pi & \text{if } \alpha = +\infty.
\end{cases}$$
Then:
1. For the $j$-th eigenfrequency $K_j = \sqrt{\lambda_j(V; \alpha)}$, $\theta(1; K_j) = \theta_j^{\mathrm{target}}(K_j; \alpha)$. For the ground eigenfunction ($j = 1$), $\theta(x; K_1) \in (0, \pi)$ for all $x \in (0, 1]$ when $\alpha < +\infty$, while for $\alpha = +\infty$ we have $\theta(x; K_1) \in (0, \pi)$ on $(0, 1)$ and $\theta(1; K_1) = \pi$.
2. For every $K > 0$, $\theta(1; K) \ge \theta_j^{\mathrm{target}}(K; \alpha)$ if and only if $K \ge K_j$, and $\theta(1; K) > \theta_j^{\mathrm{target}}(K; \alpha)$ if and only if $K > K_j$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.order
label: PROVED
-->

*Proof.* By Sturm oscillation theory, the $j$-th eigenfunction $u_j$ has $j - 1$ simple zeros in $(0, 1)$. At each zero of $u$, $\sin\theta = 0$ so $\theta'(x; K) = K > 0$, meaning $\theta(\cdot; K)$ crosses every integer multiple of $\pi$ strictly upward and can never recross downward. Hence $\theta(x; K_j) \in ((j-1)\pi, j\pi)$ on $(x_{j-1}, 1)$ (where $x_{j-1}$ is the last interior zero, or $x_0 = 0$ for $j = 1$), and at $x = 1$ we have $\theta(1; K_j) \in ((j-1)\pi, j\pi)$ for finite $\alpha$ and $\theta(1; K_j) = j\pi$ for $\alpha = +\infty$. In particular, for $j = 1$, Lemma \ref{lem:positivity} gives $u_1 > 0$ on $(0, 1]$ for finite $\alpha$ (and on $(0, 1)$ with $u_1(1) = 0$ for $\alpha = +\infty$), yielding the stated angle ranges. At $x = 1$ for finite $\alpha$, $u_j'(1) + \alpha u_j(1) = 0$ fixes $\cot\theta(1; K_j) = -\alpha/K_j$, which in $((j-1)\pi, j\pi)$ gives $\theta(1; K_j) = \theta_j^{\mathrm{target}}(K_j; \alpha)$.

For part 2, note that $\tan\theta(x; K) = K \tan\phi(x; K^2)$ and both angles share the exact same quadrant at every $x \in [0,1]$, coinciding at every half-integer multiple of $\pi$. Specifically, there is a strictly increasing homeomorphism $\Phi_K : \mathbb R \to \mathbb R$ fixing $\frac{1}{2}\pi\mathbb Z$ pointwise such that $\theta(x; K) = \Phi_K(\phi(x; K^2))$. Under $\Phi_K^{-1}$, the target $\theta_j^{\mathrm{target}}(K; \alpha)$ maps to the frequency-independent unscaled target $\phi_j^{\mathrm{target}}(\alpha)$ (equal to $(j-1)\pi + \arctan(1/b)$ for $\alpha = -b$, $(j-\frac{1}{2})\pi$ for $\alpha = 0$, $(j-1)\pi + \frac{\pi}{2} + \arctan\alpha$ for $\alpha > 0$, and $j\pi$ for $\alpha = +\infty$). Differentiating the Wronskian of $u(\cdot; \lambda)$ with respect to $\lambda$ gives
$$\frac{\partial \phi}{\partial \lambda}(1; \lambda) = \frac{\int_0^1 u(x; \lambda)^2\,dx}{u'(1; \lambda)^2 + u(1; \lambda)^2} > 0,$$
so $\lambda \mapsto \phi(1; \lambda)$ is strictly increasing on $\mathbb R$ with $\phi(1; K_j^2) = \phi_j^{\mathrm{target}}(\alpha)$. Applying $\Phi_K$ establishes both equivalences. $\square$

# Conditional fixed-ground envelope {#sec.proof1}

Throughout this section we fix $\alpha = -b \in (-1, 0)$ and $j \ge 2$, and recall $F(k) = \arctan(k/b)$.

## Envelope root analysis {#sec.env}

Define the envelope residual function
$$G(r, k) := r F(k) - (j - 1)\pi - F(r k), \qquad r \ge 1, \; k > 0.$$

```{=latex}
\begin{lemma}[Existence, uniqueness, monotonicity, and asymptotics of $r_j$]\label{lem:envelope}
```

Let $b > 0$ and $j \ge 2$.
1. For every $k > 0$, $G(2j - 1, k) < 0$ and $\partial_r G(r, k) > 0$ for all $r \ge 1$. Hence $G(r, k) = 0$ admits a unique root $r_j(k; b) > 2j - 1$.
2. For every $r > 1$ and $k > 0$, $\partial_k G(r, k) > 0$. Consequently $k \mapsto r_j(k; b)$ is strictly decreasing on $(0, +\infty)$.
3. $\lim_{k \to +\infty} r_j(k; b) = 2j - 1$. Moreover, when $0 < b < 1$, at $k = k_{\mathrm{free}}(-b) > 0$ we have $r_j(k_{\mathrm{free}}(-b); b) = \sqrt{\lambda_j(0; -b)} / k_{\mathrm{free}}(-b)$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.envelope
label: PROVED
-->

*Proof.* Put $m := 2j - 1 \ge 3$ and $h(x) := m\arctan x - \arctan(mx)$ for $x \ge 0$. Then
$$h'(x) = \frac{m}{1+x^2} - \frac{m}{1+m^2 x^2} = m\,\frac{(m^2 - 1)x^2}{(1+x^2)(1+m^2 x^2)} > 0 \qquad (x > 0),$$
and $\lim_{x \to +\infty} h(x) = m\frac{\pi}{2} - \frac{\pi}{2} = (j - 1)\pi$. Hence $h(x) < (j-1)\pi$ for all $x > 0$; setting $x = k/b$ gives $G(2j - 1, k) = h(k/b) - (j - 1)\pi < 0$.

Next, for $x > 0$, $\frac{d}{dx}(\arctan x - \frac{x}{1+x^2}) = \frac{2x^2}{(1+x^2)^2} > 0$, so $\arctan x > \frac{x}{1+x^2}$. For $r \ge 1$ and $k > 0$,
$$\frac{\partial G}{\partial r}(r, k) = \arctan\!\left(\frac{k}{b}\right) - \frac{k/b}{1 + (rk/b)^2} \ge \arctan\!\left(\frac{k}{b}\right) - \frac{k/b}{1 + (k/b)^2} > 0.$$
Since $G(r, k) \ge r F(k) - (j - \frac{1}{2})\pi \to +\infty$ as $r \to +\infty$, continuity and strict monotonicity in $r$ give a unique root $r_j(k; b) \in (2j - 1, +\infty)$.

For $r > 1$ and $k > 0$,
$$\frac{\partial G}{\partial k}(r, k) = \frac{r}{b}\left(\frac{1}{1 + (k/b)^2} - \frac{1}{1 + (rk/b)^2}\right) > 0.$$
If $0 < k_1 < k_2$, then $G(r_j(k_2; b), k_1) < G(r_j(k_2; b), k_2) = 0 = G(r_j(k_1; b), k_1)$, so $\partial_r G > 0$ implies $r_j(k_2; b) < r_j(k_1; b)$.

For the limit as $k \to +\infty$, fix any $\varepsilon > 0$ and put $r_0 := 2j - 1 + \varepsilon$. Since $\lim_{k \to +\infty} F(k) = \lim_{k \to +\infty} F(r_0 k) = \pi/2$, we have $\lim_{k \to +\infty} G(r_0, k) = r_0\frac{\pi}{2} - (j-1)\pi - \frac{\pi}{2} = \varepsilon\frac{\pi}{2} > 0$. Thus $G(r_0, k) > 0$ for all sufficiently large $k$, forcing $2j - 1 < r_j(k; b) < 2j - 1 + \varepsilon$. Finally, at $k_{\mathrm{free}} = k_{\mathrm{free}}(-b)$ we have $F(k_{\mathrm{free}}) = k_{\mathrm{free}}$, so $r = \sqrt{\lambda_j(0;-b)}/k_{\mathrm{free}} > 2j - 1$ satisfies $r F(k_{\mathrm{free}}) = r k_{\mathrm{free}} = k_j(-b) = (j-1)\pi + F(k_j(-b)) = (j-1)\pi + F(r k_{\mathrm{free}})$, matching $r_j(k_{\mathrm{free}}; b)$ by uniqueness. $\square$

The structural theorems of Lemma \ref{lem:envelope} (`envelope_G_at_2j_sub_1_neg`, `envelope_exists_unique`, `envelope_strict_antitone`, `envelope_limit_at_infty`) are formally verified in Lean 4 (`lean/MixedDR.lean`).

## Stopped sine domination and upper bound {#sec.upper}

To compare $r \theta_1(x)$ against $\theta(x; r k)$ without assuming monotonicity of $\theta_1(x)$ in $x$, we need the following non-integer trigonometric bound up to the stopping threshold $j\pi/r$.

```{=latex}
\begin{lemma}[Non-integer stopped sine domination]\label{lem:stopped_sine}
```

Let $j \ge 2$ be an integer and let $r \ge 2j - 1$. Then for all $\theta \in [0, j\pi/r]$,
$$|\sin(r\theta)| \le r \sin\theta, \tag{8}$$
with strict inequality $|\sin(r\theta)| < r \sin\theta$ for every $\theta \in (0, j\pi/r]$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.stopped_sine
label: PROVED
-->

*Proof of Lemma \ref{lem:stopped_sine}.* At $\theta = 0$ both sides of (8) equal $0$. Assume $\theta \in (0, j\pi/r]$. Since $j \ge 2$, we have $r \ge 2j - 1 \ge \max\{3, j+1\}$.

*Case 1: $\theta \in (0, \pi/r]$.* Here $0 < \theta < r\theta \le \pi$, so $\sin(r\theta) \ge 0$. Set $g(t) := r\sin t - \sin(rt)$ on $[0, \pi/r]$. Then $g(0) = 0$ and for $t \in (0, \pi/r)$ we have $0 < t < rt < \pi$, whence $\cos t > \cos(rt)$ and $g'(t) = r(\cos t - \cos(rt)) > 0$. Thus $g(\theta) > 0$, giving $|\sin(r\theta)| = \sin(r\theta) < r\sin\theta$.

*Case 2: $\theta \in (\pi/r, j\pi/r]$.* Because $r \ge j + 1$, we have $j\pi/r \le (r - 1)\pi/r = \pi - \pi/r$. Thus $\theta \in (\pi/r, \pi - \pi/r]$, so $\sin\theta \ge \sin(\pi/r)$. Moreover $\pi/r \in (0, \pi/2)$ since $r \ge 3 > 2$, and strict concavity of $\sin$ on $[0, \pi/2]$ gives $\sin(\pi/r) > \frac{2}{\pi}\cdot\frac{\pi}{r} = \frac{2}{r}$. Therefore $r\sin\theta \ge r\sin(\pi/r) > 2 > 1 \ge |\sin(r\theta)|$. $\square$

Lemma \ref{lem:stopped_sine} (`stopped_sine_domination`, `stopped_sine_domination_strict`) and the pointwise drift inequality below (`prufer_subsolution_algebra`) are formally verified in Lean 4.

*Proof of Theorem \ref{thm:envelope} (upper bound and rigidity).* Let $V \in L^1([0,1])$, $V \ge 0$ a.e., have ground eigenfrequency $k = \sqrt{\lambda_1(V; -b)} \ge k_{\mathrm{free}}(-b)$, and write $r := r_j(k; b) > 2j - 1$. Let $\theta_1(x) := \theta(x; k)$ and $\theta(x) := \theta(x; rk)$, and set $\psi(x) := r\theta_1(x)$. By Lemma \ref{lem:order}(1), $\theta_1(0) = 0$, $\theta_1(1) = F(k) < (j - \frac{1}{2})\pi/r < j\pi/r$, and $\theta_1(x) \in (0, \pi)$ on $(0, 1]$.

If $\theta_1(x)$ attains $j\pi/r$ on $[0,1]$, let $x_* := \inf\{x \in [0,1] : \theta_1(x) = j\pi/r\} \in (0,1)$; otherwise set $x_* := 1$. On $[0, x_*]$, $\theta_1(x) \in [0, j\pi/r]$, so Lemma \ref{lem:stopped_sine} gives $\sin^2\psi(x) \le r^2 \sin^2\theta_1(x)$ for all $x \in [0, x_*]$, with strict inequality everywhere on $(0, x_*]$. Since $V \ge 0$, $k > 0$, and $r \ge 1$, multiplying (7) at frequency $k$ by $r$ gives a.e. on $[0, x_*]$:
$$\psi'(x) = r k - \frac{r V(x)}{k}\sin^2\theta_1(x) \le r k - \frac{V(x)}{r k}\sin^2\psi(x). \tag{9}$$
Let $w(x) := \psi(x) - \theta(x) \in W^{1,1}([0, x_*])$. Since $\theta$ satisfies (7) at frequency $rk$, we have $w(0) = 0$ and a.e. on $[0, x_*]$,
$$w'(x) \le -\frac{V(x)}{r k}\big(\sin^2\psi(x) - \sin^2\theta(x)\big) = a(x) w(x),$$
where $a(x) := -\frac{V(x)}{r k}\frac{\sin^2\psi(x) - \sin^2\theta(x)}{\psi(x) - \theta(x)}$ when $\psi(x) \ne \theta(x)$ and $a(x) := 0$ otherwise. Because $|\frac{d}{dt}\sin^2 t| = |\sin(2t)| \le 1$, we have $|a(x)| \le V(x)/(rk) \in L^1([0,1])$. Putting $A(x) := \int_0^x a(t)\,dt \in W^{1,1}([0, x_*])$, we obtain $(e^{-A(x)} w(x))' \le 0$ a.e. on $[0, x_*]$, hence $w(x_*) \le 0$, i.e. $\psi(x_*) \le \theta(x_*)$.

We now separate the two stopping cases:
- *No interior hit ($x_* = 1$):* Here $\theta(1; rk) \ge \psi(1) = r\theta_1(1) = r F(k) = (j-1)\pi + F(rk) = \theta_j^{\mathrm{target}}(rk; -b)$. Moreover, if $V$ is not zero a.e., then on the positive-measure set $\{x \in (0,1) : V(x) > 0\}$ strict inequality in Lemma \ref{lem:stopped_sine} makes (9) strict, so $(e^{-A} w)' < 0$ on a set of positive measure and hence $\theta(1; rk) > \theta_j^{\mathrm{target}}(rk; -b)$ strictly.
- *Interior hit ($x_* < 1$):* Here $\theta(x_*; rk) \ge \psi(x_*) = j\pi$. Note that $x_* < 1$ cannot occur when $V = 0$ a.e. (since $\theta_1(x) = kx$ is increasing with $\theta_1(1) < j\pi/r$). On $[x_*, 1]$, $\theta(\cdot; rk)$ cannot recross $j\pi$ downward: if $\theta(x_1; rk) < j\pi$ for some $x_1 \in (x_*, 1]$, set $x_0 := \sup\{x \in [x_*, x_1] : \theta(x; rk) \ge j\pi\} < x_1$, so $\theta(x_0; rk) = j\pi$ and $z(x) := j\pi - \theta(x; rk) \ge 0$ on $[x_0, x_1]$ with $z(x_0) = 0$. Since $|\sin(j\pi - z)| \le |z|$, we have $z'(x) = -rk + \frac{V(x)}{rk}\sin^2 z(x) \le \frac{V(x)}{rk} z(x)$ a.e. on $[x_0, x_1]$, forcing $z(x) \le 0$ by the same Grönwall factor, a contradiction. Hence $\theta(1; rk) \ge j\pi > (j-1)\pi + F(rk) = \theta_j^{\mathrm{target}}(rk; -b)$ strictly.

In both cases, Lemma \ref{lem:order}(2) yields $\sqrt{\lambda_j(V; -b)} \le r k$, with strict inequality whenever $V$ is not zero a.e. Since $k > k_{\mathrm{free}}(-b)$ implies $V \ne 0$ by Lemma \ref{lem:positivity}(3), inequality (3) is strict for all $k > k_{\mathrm{free}}(-b)$, and equality holds iff $k = k_{\mathrm{free}}(-b)$ and $V = 0$ a.e. $\square$

*Proof of Corollary \ref{cor:unrestricted}.* For $\alpha = 0$, Corollary \ref{cor:unrestricted} is part 1 of Theorem \ref{thm:phase}, proved in Section \ref{sec.alpha_pos}. For $\alpha = -b \in (-1, 0)$, Lemma \ref{lem:positivity}(2) gives $k = \sqrt{\lambda_1(V;-b)} \ge k_{\mathrm{free}}(-b)$ with equality iff $V = 0$ a.e. Combining Theorem \ref{thm:envelope}(2) and Lemma \ref{lem:envelope}(2)-(3) gives
$$\frac{\sqrt{\lambda_j(V; -b)}}{\sqrt{\lambda_1(V; -b)}} \le r_j(k; b) \le r_j(k_{\mathrm{free}}(-b); b) = \frac{\sqrt{\lambda_j(0; -b)}}{\sqrt{\lambda_1(0; -b)}},$$
with equality throughout iff $V = 0$ a.e. Squaring yields (4). $\square$

## Sharpness via convex left walls {#sec.sharp}

We now prove part 3 of Theorem \ref{thm:envelope}. For $a \in (0, 1)$ and $A > 0$, define the nonnegative convex potential $V_{A,a}(x) := A(a - x)_+$ on $[0, 1]$. Also define the residual free problem on $[a, 1]$:
$$-w'' = \mu w \quad \text{on } (a, 1), \qquad w(a) = 0, \qquad w'(1) + \alpha w(1) = 0, \tag{10}$$
whose eigenvalues are denoted $0 < \mu_1^{\mathrm{res}}(a; \alpha) < \mu_2^{\mathrm{res}}(a; \alpha) < \dots$ (positivity follows by rescaling $[a, 1]$ of length $\ell = 1 - a$ to $[0, 1]$, which gives $\mu_m^{\mathrm{res}}(a; \alpha) = \ell^{-2}\lambda_m(0; \alpha\ell)$ and $\alpha\ell > -1$ since $\alpha > -1$ and $\ell \in (0, 1)$).

```{=latex}
\begin{lemma}[Convex wall Dirichlet limit on the residual interval]\label{lem:wall_limit}
```

Fix finite $\alpha > -1$, $a \in (0, 1)$, and $m \ge 1$. Then $\lambda_m(V_{A, a}; \alpha)$ increases monotonically in $A > 0$ and satisfies
$$\lim_{A \to +\infty} \lambda_m(V_{A, a}; \alpha) = \mu_m^{\mathrm{res}}(a; \alpha). \tag{11}$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.wall_limit
label: PROVED
-->

*Proof.* Extending any $w \in H_0^1((a, 1])$ by zero onto $[0, a]$ produces a function in $H_0^1((0,1])$ supported where $V_{A,a} \equiv 0$. By the Rayleigh-Ritz min-max principle, $\lambda_m(V_{A,a}; \alpha) \le \mu_m^{\mathrm{res}}(a; \alpha)$ for all $A > 0$ and $m \ge 1$. Monotonicity in $A$ also follows directly from min-max, so $\Lambda_m := \lim_{A \to +\infty} \lambda_m(V_{A,a}; \alpha) \le \mu_m^{\mathrm{res}}(a; \alpha)$ exists for every $m \ge 1$.

Fix $M \ge 1$ and let $\{u_{m,n}\}_{m=1}^M$ be an $L^2(0,1)$-orthonormal system of eigenfunctions for $V_{A_n, a}$ along a sequence $A_n \to +\infty$. By Lemma \ref{lem:positivity}(1),
$$\min\{1, 1+\alpha\}\|u_{m,n}'\|_{L^2(0,1)}^2 + A_n \int_0^a (a - x) |u_{m,n}(x)|^2\,dx \le \mathcal{Q}_{V_{A_n,a},\alpha}[u_{m,n}] = \lambda_m(V_{A_n,a}; \alpha) \le \mu_M^{\mathrm{res}}(a; \alpha).$$
Hence $\{u_{m,n}\}_{n \ge 1}$ is uniformly bounded in $H_0^1((0,1])$. Passing to a subsequence, $u_{m,n} \rightharpoonup u_m^*$ weakly in $H_0^1((0,1])$ and strongly in $L^2(0,1)$ and $C([0,1])$. Strong $L^2$ convergence preserves orthonormality: $\langle u_m^*, u_{m'}^*\rangle_{L^2(0,1)} = \delta_{mm'}$. Moreover, $\int_0^a (a-x)|u_{m,n}(x)|^2\,dx = O(A_n^{-1}) \to 0$, so Fatou's lemma forces $u_m^* \equiv 0$ on $[0, a]$. Consequently $u_m^*|_{[a, 1]} \in H_0^1((a, 1])$.

For every test function $\varphi \in H_0^1((a,1])$ extended by zero onto $[0,a]$, we have $V_{A_n, a}\varphi \equiv 0$, so the weak eigenvalue equation for $u_{m,n}$ reads
$$\int_a^1 u_{m,n}' \varphi'\,dx + \alpha u_{m,n}(1)\varphi(1) = \lambda_m(V_{A_n, a}; \alpha)\int_a^1 u_{m,n}\varphi\,dx.$$
Passing to $n \to \infty$ using weak $H^1$ convergence and $u_{m,n}(1) \to u_m^*(1)$ gives
$$\int_a^1 (u_m^*)' \varphi'\,dx + \alpha u_m^*(1)\varphi(1) = \Lambda_m \int_a^1 u_m^*\varphi\,dx.$$
Thus $u_1^*, \dots, u_M^*$ are $L^2(a,1)$-orthonormal eigenfunctions of the residual problem (10) with eigenvalues $\Lambda_1 \le \dots \le \Lambda_M$. Since the eigenvalues of (10) are simple, we must have $\Lambda_m \ge \mu_m^{\mathrm{res}}(a; \alpha)$ for all $1 \le m \le M$. Combined with $\Lambda_m \le \mu_m^{\mathrm{res}}(a; \alpha)$, this proves (11). $\square$

*Proof of Theorem \ref{thm:envelope}(3).* Let $k > k_{\mathrm{free}}(-b)$ and $\ell := F(k)/k$. Because $x \mapsto \arctan(x/b)/x$ is strictly decreasing on $(0, +\infty)$ (verified in Lean 4 as `residual_length_sub_one`) and equals $1$ at $x = k_{\mathrm{free}}(-b)$, we have $0 < \ell < 1$, so $a_* := 1 - \ell \in (0, 1)$.

On $[a_*, 1]$ of length $\ell = F(k)/k$, the residual free equation $\tan(\kappa \ell) = \kappa/b$ is satisfied at $\kappa = k$, so $\sqrt{\mu_1^{\mathrm{res}}(a_*; -b)} = k$. Moreover, for $a \in (0,1)$, $\sqrt{\mu_1^{\mathrm{res}}(a; -b)}$ solves $F(\kappa)/\kappa = 1 - a$, which is continuous and strictly increasing in $a \in (0, 1)$. Fix any small $\varepsilon \in (0, \min\{a_*, 1 - a_*\})$. Then
$$\mu_1^{\mathrm{res}}(a_* - \varepsilon; -b) < k^2 < \mu_1^{\mathrm{res}}(a_* + \varepsilon; -b).$$
By Lemma \ref{lem:wall_limit}, for all sufficiently large $A$,
$$\lambda_1(V_{A, a_* - \varepsilon}; -b) < k^2 < \lambda_1(V_{A, a_* + \varepsilon}; -b).$$
Since $a \mapsto \lambda_1(V_{A, a}; -b)$ is continuous and strictly increasing on $(0,1)$ (as $V_{A, a_2} - V_{A, a_1} > 0$ on $(0, a_2)$ for $a_2 > a_1$), there exists a unique $a(A) \in (a_* - \varepsilon, a_* + \varepsilon)$ with $\lambda_1(V_{A, a(A)}; -b) = k^2$. Because $\varepsilon > 0$ was arbitrary, $\lim_{A \to +\infty} a(A) = a_* = 1 - \ell$.

For every $j \ge 2$ and fixed $\varepsilon$, once $A$ is large enough that $a(A) \in (a_* - \varepsilon, a_* + \varepsilon)$, monotonicity of $\lambda_j(V_{A, a}; -b)$ in $a$ gives
$$\lambda_j(V_{A, a_* - \varepsilon}; -b) \le \lambda_j(V_{A, a(A)}; -b) \le \lambda_j(V_{A, a_* + \varepsilon}; -b).$$
Applying Lemma \ref{lem:wall_limit} as $A \to +\infty$ yields
$$\mu_j^{\mathrm{res}}(a_* - \varepsilon; -b) \le \liminf_{A \to \infty} \lambda_j(V_{A, a(A)}; -b) \le \limsup_{A \to \infty} \lambda_j(V_{A, a(A)}; -b) \le \mu_j^{\mathrm{res}}(a_* + \varepsilon; -b).$$
By continuity of $a \mapsto \mu_j^{\mathrm{res}}(a; -b)$, letting $\varepsilon \to 0^+$ yields $\lim_{A \to +\infty} \lambda_j(V_{A, a(A)}; -b) = \mu_j^{\mathrm{res}}(a_*; -b)$. On $[a_*, 1]$, the $j$-th eigenfrequency $K_j = \sqrt{\mu_j^{\mathrm{res}}(a_*; -b)}$ obeys $K_j \ell = (j-1)\pi + F(K_j)$. Dividing and substituting $\ell = F(k)/k$ shows that $K_j / k$ solves $(K_j/k)F(k) = (j-1)\pi + F((K_j/k)k)$, hence $K_j / k = r_j(k; b)$ by Lemma \ref{lem:envelope}(1). $\square$

## Concrete conditional witness {#sec.witness}

To give an explicit benchmark for both high-precision shooting and exact rational certification, take
$$b = \frac{\pi}{2\sqrt{3}} \approx 0.90689968 < 1, \qquad k = \frac{\pi}{2} \approx 1.57079633.$$
For this coupling, the free ground state has $k_{\mathrm{free}}(-b) = \pi/6 \approx 0.52359878$ (since $\tan(\pi/6) = 1/\sqrt{3} = (\pi/6)/b$), while at $k = \pi/2$ we have $F(k) = \arctan(\sqrt{3}) = \pi/3$ and residual free length $\ell = F(k)/k = 2/3$, so $a_* = 1 - \ell = 1/3$. Table \ref{tab:witness} compares the exact envelope roots $r_j(\pi/2; b)$ against the unrestricted free ratios $\sqrt{\lambda_j(0;-b)}/k_{\mathrm{free}}(-b)$ and the tuned convex-wall ratios $\sqrt{\lambda_j(V_{A, a(A)})}/k$ computed by `code/verify.py`.

| Index $j$ | Free ratio $k_j(-b)/k_{\mathrm{free}}$ | Envelope $r_j(\pi/2; b)$ | Wall $A=10^3$ | Wall $A=10^5$ | Wall $A=10^6$ |
|:---:|:---:|:---:|:---:|:---:|:---:|
| $2$ | $8.621345$ | $4.374697$ | $4.328963$ | $4.374313$ | $4.374696$ |
| $3$ | $14.777160$ | $7.425905$ | $7.161309$ | $7.423974$ | $7.425897$ |
| $4$ | $20.841644$ | $10.447281$ | $9.543764$ | $10.441803$ | $10.447256$ |

: Exact conditional envelope roots $r_j(\pi/2; b)$ at $b = \pi/(2\sqrt{3})$ ($k = \pi/2 > k_{\mathrm{free}} = \pi/6$, $a_* = 1/3$) compared with the unrestricted free ratio and tuned convex walls $V_{A,a(A)}(x) = A(a(A)-x)_+$ ($M = 450$ P1 finite elements).\label{tab:witness}

Figure \ref{fig:envelope} plots the conditional envelope $r_2(k; b)$ against $k$ alongside sampled nonnegative potentials, confirming strict interiority below $r_2(k; b)$ and monotonic decay of $r_j(k; b) - (2j - 1)$ for $j = 2, 3, 4$.

![Left: sharp conditional envelope $r_2(k; b)$ for $b = \pi/(2\sqrt{3})$ (solid curve) with free attainment at $(k_{\mathrm{free}}, r_2(k_{\mathrm{free}}))$, witness point $(\pi/2, 4.3747)$, high-energy asymptote $2j - 1 = 3$, and sampled nonnegative potentials. Right: logarithmic decay of $r_j(k; b) - (2j - 1)$ for $j = 2, 3, 4$.\label{fig:envelope}](figures/fig1_conditional_envelope.png){width=90%}

<!-- audio-description
Figure 1 has two panels. Left panel: ground frequency k from 0.3 to 6.0 on the horizontal axis against frequency ratio sqrt(lambda_2)/k from 2.4 to 9.2 on the vertical axis. A solid blue curve decreases monotonically from the orange circle at (pi/6, 8.6213), passes through the purple diamond witness at (pi/2, 4.3747), and approaches the dashed horizontal asymptote at 3.0. All green sample points lie strictly below the blue curve. Right panel: semi-log plot of excess r_j(k; b) - (2j - 1) versus k for j = 2 (solid blue), j = 3 (dash-dot orange), and j = 4 (dashed green), all decreasing smoothly toward zero.
-->

Figure \ref{fig:wall} shows the localization of the ground eigenfunction onto the residual free interval $[1/3, 1]$ and the power-law convergence of $a(A) \to 1/3$ and $k_2/k_1 \to r_2(\pi/2; b)$ as $A$ grows.

![Left: normalized ground eigenfunction $u_1(x)$ of the tuned convex wall $V_{A, a(A)}$ for $A = 100$ and $A = 2000$ converging to the residual free mode supported on $[1/3, 1]$ (translucent wall region $[0, 1/3]$ shaded). Right: log-log convergence of $|r_2(\pi/2;b) - k_2/k_1|$ and $|a(A) - 1/3|$ with $O(A^{-1/3})$ reference slope.\label{fig:wall}](figures/fig2_convex_wall_sharpness.png){width=90%}

<!-- audio-description
Figure 2 has two panels. Left panel: position x in [0, 1] on the horizontal axis and normalized ground mode u_1(x) on the vertical axis. A translucent orange region marks [0, 1/3]. Solid blue (A=100) and dash-dot green (A=2000) eigenfunction curves progressively flatten near zero on [0, 1/3] and approach the dotted purple limiting mode on [1/3, 1]. Right panel: log-log plot against wall slope A from 10^2 to 3e5 showing monotonic power-law decay of both |r_2 - k_2/k_1| (solid blue circles) and |a(A) - 1/3| (dashed orange squares) compared with a dotted O(A^-1/3) reference line.
-->

These numerical observations match the compactness and squeezing limits proved in Section \ref{sec.sharp}.

# Boundary phase transition at $\alpha = 0$ {#sec.proof2}

## Upper bound for nonnegative coupling {#sec.alpha_pos}

We first prove the sharp upper bounds in Theorem \ref{thm:phase} across $\alpha \in [0, +\infty]$. Recall the classical integer multiple-angle inequality: for every integer $m \ge 1$ and $\theta \in [0, \pi]$, $|\sin(m\theta)| \le m\sin\theta$, with strict inequality $|\sin(m\theta)| < m\sin\theta$ whenever $m \ge 2$ and $\theta \in (0, \pi)$ (proved by induction via $|\sin((m+1)\theta)| \le |\sin(m\theta)||\cos\theta| + |\cos(m\theta)|\sin\theta < (m+1)\sin\theta$ whenever $|\sin(m\theta)| < m\sin\theta$ or $|\cos\theta| < 1$).

*Proof of Theorem \ref{thm:phase} (parts 1, 3, and strict upper bound in part 2).* Let $V \in L^1([0,1])$ with $V \ge 0$ a.e., $k = \sqrt{\lambda_1(V; \alpha)} > 0$, and $j \ge 2$. By Lemma \ref{lem:order}(1), $\theta_1(x) := \theta(x; k)$ lies in $(0, \pi)$ for all $x \in (0, 1]$ when $\alpha < +\infty$ (and on $(0, 1)$ with $\theta_1(1) = \pi$ when $\alpha = +\infty$). For finite $\alpha \ge 0$, put $m := 2j - 1 \ge 3$ and $\psi(x) := m\theta_1(x)$. Since $\theta_1(x) \in [0, \pi]$ everywhere on $[0, 1]$, the integer sine bound gives $\sin^2\psi(x) \le m^2 \sin^2\theta_1(x)$ on $[0,1]$, with strict inequality everywhere on $(0, 1]$. Comparing $\psi$ against $\theta(\cdot; mk)$ via the same Grönwall argument as in Section \ref{sec.upper} (with no stopping time needed because $\theta_1(x) \in (0, \pi)$ globally on $(0,1]$) yields
$$\theta(1; m k) \ge m \theta_1(1) = (2j - 1)\theta_1(1), \tag{12}$$
with strict inequality whenever $V$ is not zero a.e.

- *At $\alpha = 0$:* Lemma \ref{lem:order}(1) gives $\theta_1(1) = \pi/2$, so $m\theta_1(1) = (j - \frac{1}{2})\pi = \theta_j^{\mathrm{target}}(mk; 0)$. By (12) and Lemma \ref{lem:order}(2), $\sqrt{\lambda_j(V; 0)} \le (2j - 1)k$, with strict inequality whenever $V$ is not zero a.e. At $V \equiv 0$, $\lambda_j(0;0)/\lambda_1(0;0) = (2j - 1)^2$, proving part 1.
- *For finite $\alpha > 0$:* Lemma \ref{lem:order}(1) gives $\theta_1(1) = \frac{\pi}{2} + \arctan(\alpha/k)$. Since $m = 2j - 1 \ge 3$ and $\alpha/k > 0$, we have $(2j - 1)\frac{\pi}{2} = (j - 1)\pi + \frac{\pi}{2}$ and $\arctan(\alpha/(mk)) < \arctan(\alpha/k) < m\arctan(\alpha/k)$. Thus
  $$\begin{aligned}
\theta(1; mk) &\ge m\theta_1(1) = (j - 1)\pi + \frac{\pi}{2} + m\arctan\!\left(\frac{\alpha}{k}\right) \\
&> (j - 1)\pi + \frac{\pi}{2} + \arctan\!\left(\frac{\alpha}{mk}\right) = \theta_j^{\mathrm{target}}(mk; \alpha).
\end{aligned}$$
  Verified in Lean 4 as `phase_transition_alpha_pos_strict`, this inequality at $x = 1$ is strict even when $V \equiv 0$. By Lemma \ref{lem:order}(2), $\sqrt{\lambda_j(V; \alpha)} < (2j - 1)k$, establishing (5).
- *At $\alpha = +\infty$:* Taking instead the integer multiplier $m = j \ge 2$ on $\theta_1(x) \in (0, \pi)$ for $x \in (0, 1)$, the strict sine inequality on $(0, 1)$ gives $\theta(1; jk) \ge j\theta_1(1) = j\pi = \theta_j^{\mathrm{target}}(jk; +\infty)$, with strict inequality whenever $V$ is nonzero on a set of positive measure in $(0, 1)$, recovering Ashbaugh-Benguria's bound $\lambda_j(V; +\infty)/\lambda_1(V; +\infty) \le j^2$ [AB87; AB89] with equality iff $V = 0$ a.e. $\square$

With the strict upper bound (5) established across all finite $\alpha > 0$, it remains to construct maximizing sequences attaining $(2j-1)^2$ in the limit.

## Boundary-pinching saturation {#sec.pinch}

It remains to show that the strict upper bound $(2j-1)^2$ is nevertheless the exact supremum for every finite $\alpha > 0$, even when $V$ is restricted to convex nonnegative potentials.

*Proof of Theorem \ref{thm:phase} (saturation in part 2).* Fix any finite $\alpha > 0$ and $j \ge 2$. For $a \in (0, 1)$ and $A > 0$, the potential $V_{A, a}(x) = A(a - x)_+$ is nonnegative and convex on $[0, 1]$. By Lemma \ref{lem:wall_limit}, for each fixed $a \in (0, 1)$,
$$\lim_{A \to +\infty} \frac{\lambda_j(V_{A, a}; \alpha)}{\lambda_1(V_{A, a}; \alpha)} = \frac{\mu_j^{\mathrm{res}}(a; \alpha)}{\mu_1^{\mathrm{res}}(a; \alpha)}.$$
Rescaling $x \in [a, 1]$ to $y = (x - a)/\ell \in [0, 1]$ where $\ell := 1 - a \in (0, 1)$, the residual problem (10) becomes $-w_{yy} = \ell^2 \mu w$ with $w(0) = 0$ and $w_y(1) + (\alpha\ell) w(1) = 0$. Therefore $\mu_m^{\mathrm{res}}(a; \alpha) = \ell^{-2} \lambda_m(0; \alpha\ell)$ for all $m \ge 1$, and consequently
$$\lim_{A \to +\infty} \frac{\lambda_j(V_{A, a}; \alpha)}{\lambda_1(V_{A, a}; \alpha)} = \frac{\lambda_j(0; \alpha\ell)}{\lambda_1(0; \alpha\ell)}.$$
As $a \to 1^-$, we have $\ell \to 0^+$ and $\beta := \alpha\ell \to 0^+$. Because the free eigenfrequencies $k_m(\beta) = (m-1)\pi + \frac{\pi}{2} + \arctan(\beta/k_m(\beta))$ depend continuously on $\beta \ge 0$ and satisfy $\lim_{\beta \to 0^+} k_m(\beta) = (m - \frac{1}{2})\pi$, we obtain
$$\lim_{a \to 1^-} \lim_{A \to +\infty} \frac{\lambda_j(V_{A, a}; \alpha)}{\lambda_1(V_{A, a}; \alpha)} = \frac{\lambda_j(0; 0)}{\lambda_1(0; 0)} = (2j - 1)^2.$$
Combining this lower limit with (5) proves (6). $\square$

Figure \ref{fig:phase} illustrates the resulting phase diagram for $j = 2$ across $\alpha \in (-1, 8]$: on $(-1, 0)$ the supremum equals the free ratio and lies strictly above $9$, reaching $9$ at the Neumann threshold $\alpha = 0$; for every finite $\alpha > 0$ the supremum remains at the unattained ceiling $9$ while the free ratio drops below $9$, and the fixed convex wall $V_{A, a}$ ($a = 0.96, A = 5\times 10^6$) stays close to $9$ (already $8.9363$ at $\alpha = 0$ on the $M = 400$ FEM mesh of Figure \ref{fig:phase}) and exceeds the free curve at every sampled $\alpha \in [0.5, 8]$; finally, at $\alpha = +\infty$ the supremum drops discontinuously to $4$.

![Phase transition of $\sup_{V\ge 0}\lambda_2(V;\alpha)/\lambda_1(V;\alpha)$ across $\alpha \in (-1, +\infty)$. On $(-1, 0]$ the supremum equals the free ratio (solid blue, $9$ at $\alpha = 0$). For all finite $\alpha > 0$ the supremum remains $9$ (dashed blue, unattained), exceeded above the free curve (dash-dot orange) by the convex wall $V_{A,a}$ with $a = 0.96, A = 5\times 10^6$ (green circles), before jumping down to $4$ at $\alpha = +\infty$ (dotted purple).\label{fig:phase}](figures/fig3_phase_transition.png){width=76%}

<!-- audio-description
Figure 3 plots eigenvalue ratio lambda_2/lambda_1 against Robin parameter alpha from -1.02 to 8.2. For alpha in (-1, 0], the solid blue curve falls steeply to 9.0 at alpha = 0 (marked by a blue dot and arrow). For alpha > 0, the dashed blue supremum remains flat at 9.0 while the dash-dot orange free ratio drops toward the dotted purple Dirichlet asymptote at 4.0. Green circles for the convex wall V_{A,a} (a=0.96, A=5e6) stay close to 9.0 and well above the free curve.
-->

The boundary-pinching scaling $\alpha_{\mathrm{eff}} = \alpha\ell \to 0^+$ explains physically why no finite $\alpha > 0$ can reduce the global supremum below $(2j - 1)^2$.

# Formal verification and exact certification {#sec.checks}

## Lean 4 formalization {#sec.lean}

The directory `lean/` contains a Lean 4 formalization built on Mathlib `v4.36.0` (`lean/MixedDR.lean`), accompanied by a compact auditable statement interface (`lean/Challenge.lean`) and axiom audit (`lean/AxiomsCheck.lean`). All nine public declarations compile cleanly with zero `sorry`, zero `native_decide`, zero custom axioms, and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) verified independently by `leanchecker`:

- `stopped_sine_domination` and `stopped_sine_domination_strict`: non-integer stopped sine domination $|\sin(r\theta)| \le r\sin\theta$ on $[0, j\pi/r]$ and strictness on $(0, j\pi/r]$ for all $r \ge 2j - 1$, $j \ge 2$;
- `prufer_subsolution_algebra`: pointwise Prüfer drift comparison for $V \ge 0$, $k > 0$, $r \ge 1$;
- `envelope_G_at_2j_sub_1_neg` and `envelope_exists_unique`: sign at $2j - 1$, existence, and uniqueness of the root $r_j(k; b) > 2j - 1$ of (2);
- `envelope_strict_antitone` and `envelope_limit_at_infty`: strict decrease in $k$ and high-frequency limit $\lim_{k \to \infty} r_j(k; b) = 2j - 1$;
- `residual_length_sub_one`: proof that $\ell = F(k)/k \in (0, 1)$ whenever $k > k_{\mathrm{free}}(-b)$;
- `phase_transition_alpha_pos_strict`: strict endpoint excess $(2j - 1)\theta_1(1) > \theta_j^{\mathrm{target}}((2j-1)k; \alpha)$ for all $\alpha > 0, k > 0, j \ge 2$.

All nine declarations in `lean/MixedDR.lean` match the compact interface `lean/Challenge.lean` under `lean-challenge-check`. Note that Lean verifies these algebraic, trigonometric, and envelope-root lemmas; the spectral theory, Carathéodory ODE integration, and weak $H^1$ wall compactness arguments are proved analytically in Sections \ref{sec.prufer}-\ref{sec.proof2}.

## Zero-libm C99 rational interval certificate {#sec.c99}

To certify the concrete witness $k = \pi/2$, $b = \pi/(2\sqrt{3})$ without floating-point or `libm` trust boundaries, `code/certify_mixed_dr.c` implements exact 1024-bit checked integer and reduced rational interval arithmetic in strict ISO C99 (compiled with `-std=c99`, `-ffp-contract=off`, `-mno-fma`, and `-fno-builtin`). Using Machin's formula $\pi/4 = 4\arctan(1/5) - \arctan(1/239)$ with alternating Taylor truncations and Pell bounds $32592/18817 < \sqrt{3} < 18817/10864$, it certifies $b < 1$ via $22^2 = 484 < 12 \cdot 7^2 = 588$, strictly rejects $r = 3$, and brackets the $j = 2$ envelope root inside $(4.37469, 4.37470)$ (width $10^{-5} < 10^{-4}$) by rewriting (2) as $G(r) = (r/3 - 3/2)\pi + \arctan(1/(r\sqrt{3}))$ and certifying $G(4.37469) < 0 < G(4.37470)$. Compiled binaries on both GCC 13.3 and GCC 15.2 produce byte-identical output across `-O0`, `-O2`, and `UBSan+ASan`, link zero `libm` symbols, contain zero FMA instructions, and pass `--selftest` rejecting all four injected sabotage mutants.

## Numerical verification survey {#sec.num}

Independent numerical verification in `code/verify.py` (using pure NumPy and 50-digit `mpmath`) tests Theorem \ref{thm:envelope}, Corollary \ref{cor:unrestricted}, and Theorem \ref{thm:phase} across finite grids. Table \ref{tab:numchecks} summarizes the suites archived under `results/` (`verify.txt`, `c99_parity.txt`, `c99_cert_gcc15.txt`, `lean_build.txt`).

| Suite | Scope tested | Outcome |
|:------------------|:----------------------------------------------------------------|:---------------------------------------------|
| 50-digit witness roots | $k=\pi/2$, $b=\pi/(2\sqrt{3})$, $j\le 4$ | $r_j \approx 4.375, 7.426, 10.447$ |
| $\alpha \in (-1, 0]$ survey | 350 potentials (63 zero controls), 7 $\alpha$ ($1050$ checks) | Within FEM tol. ($\max$ rel. $\le 2.05\times 10^{-4}$) |
| Convex wall tuning | $V_{A,a(A)}$ ($A \le 10^6$, $M = 450$) | $A=10^6$: $a=0.347048$, $k_2/k_1=4.374696$ (limit $1/3$, $4.374697$) |
| $\alpha \ge 0$ pinching | $\alpha=0$: $a=0.85, A\le 10^6$; $\alpha>0$: $a\le 0.96, A\le 2.5\cdot 10^7$ | Monotone toward $(2j-1)^2$ ($< +5\cdot 10^{-3}$ FEM tol.) |
| Extreme boundaries | $\alpha \in \{-0.99, -0.999\}$ ($j\le 8$); $\pm 10^{-60}, \pm 10^{-14}, \pm 10^{-10}, 10^{10}$ | Free matches ($<10^{-8}$); pole-free roots pass |
| C99 zero-libm certifier | GCC 13/15, parity across `-O0`, `-O2`, UBSan | `CERTIFIED PASS`, 4/4 mutants caught |
| Lean 4 formalization | `lake build MixedDR` + `leanchecker` | 0 `sorry`, standard axioms only |

: Summary of formal, exact-arithmetic, and numerical verification suites.\label{tab:numchecks}

All checks are finite-range confirmations and exact arithmetic certificates supporting the analytical proofs in Sections \ref{sec.prufer}-\ref{sec.proof2}.

# Concluding remarks {#sec.concluding}

For one-dimensional Schrödinger operators $-u'' + V u$ with nonnegative $L^1$ potentials, Dirichlet condition at $x = 0$, and Robin condition $u'(1) + \alpha u(1) = 0$ with $\alpha > -1$, the ratio spectrum splits cleanly into two regimes separated at $\alpha = 0$. On $\alpha = -b \in (-1, 0)$, prescribing the ground frequency $k \ge k_{\mathrm{free}}(-b)$ determines the exact all-index supremum $r_j(k; b)$ via (2), saturated even within convex nonnegative potentials by left-wall ramps $A(a - x)_+$ and decreasing strictly to $2j - 1$, yielding the unrestricted bound (4) with $V = 0$ rigidity. On $\alpha \in [0, +\infty)$, the supremum freezes at $(2j - 1)^2$ (attained only at $V = 0$ when $\alpha = 0$, and unattained for every finite $\alpha > 0$), before jumping discontinuously to $j^2$ at the Dirichlet endpoint $\alpha = +\infty$. Extensions to concave nonnegative potentials for $\alpha > 0$ and to two-sided negative Robin boundary conditions lie outside the scope of this work.

# Code and data {#sec.code}

This archive holds the Lean 4 project (`lean/`), verification and figure scripts plus the zero-libm C99 certifier (`code/`), archived outputs (`results/`), figure assets in `figures/`, and companion introduction (`intro/`). Scripts use Python 3 (NumPy, mpmath, Matplotlib) and GCC (`-std=c99`): `make check` runs numerical verification, `make c99` builds and runs the three-way C99 parity and sabotage checks, `make figures` redraws all three figures, `make pdf` builds both PDFs, and `make lean` builds and checks Lean 4 (`elan`). The code and data are archived at https://github.com/mik-tf/mixed-dirichlet-robin-conditional-ratio-envelope (DOI: 10.5281/zenodo.25822392).

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Mark S. Ashbaugh and Rafael D. Benguria, whose Prüfer-phase ratio comparison in *Eigenvalue ratios for Sturm-Liouville operators*, J. Differential Equations 103 [AB93], and to Yu-Ling Huang and Chun-Kong Law, whose separated-boundary extension in *Eigenvalue ratios for the regular Sturm-Liouville system*, Proc. Amer. Math. Soc. 124 [HL96], led us to the fixed-ground envelope and boundary phase transition proved here.

# Use of AI {#sec.ai .unnumbered}

ChatGPT (OpenAI), Gemini (Google), Grok (xAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.refs .unnumbered}

- **[AB87]** M. S. Ashbaugh, R. D. Benguria, *Best constant for the ratio of the first two eigenvalues of one-dimensional Schrödinger operators with positive potentials*, Proc. Amer. Math. Soc. **99** (1987), no. 3, 598-599, doi:10.1090/S0002-9939-1987-0875408-4.
- **[AB89]** M. S. Ashbaugh, R. D. Benguria, *Optimal bounds for ratios of eigenvalues of one-dimensional Schrödinger operators with Dirichlet boundary conditions and positive potentials*, Comm. Math. Phys. **124** (1989), no. 3, 403-415, doi:10.1007/BF01219657.
- **[AB93]** M. S. Ashbaugh, R. D. Benguria, *Eigenvalue ratios for Sturm-Liouville operators*, J. Differential Equations **103** (1993), no. 1, 205-219, doi:10.1006/jdeq.1993.1047.
- **[HL96]** Y.-L. Huang, C.-K. Law, *Eigenvalue ratios for the regular Sturm-Liouville system*, Proc. Amer. Math. Soc. **124** (1996), no. 5, 1427-1436, doi:10.1090/S0002-9939-96-03396-5.
- **[Hor03]** M. Horváth, *On the first two eigenvalues of Sturm-Liouville operators*, Proc. Amer. Math. Soc. **131** (2003), no. 4, 1215-1224, doi:10.1090/S0002-9939-02-06637-6.
- **[LH98]** C.-K. Law, Y.-L. Huang, *Eigenvalue ratios and eigenvalue gaps of Sturm-Liouville operators*, Proc. Roy. Soc. Edinburgh Sect. A **128** (1998), no. 2, 337-347, doi:10.1017/S0308210500012828.
- **[Pru26]** H. Prüfer, *Neue Herleitung der Sturm-Liouvilleschen Reihenentwicklung stetiger Funktionen*, Math. Ann. **95** (1926), no. 1, 499-518, doi:10.1007/BF01206624.
