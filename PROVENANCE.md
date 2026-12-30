# Provenance

Author model family: Gemini (Google)
Referee model family: ChatGPT (OpenAI)
Priority auditor model family: ChatGPT (OpenAI)

## Commit log

| Date (UTC) | Commit | Milestone |
|---|---|---|
| 2026-12-30 | 8a8b1c99e | Initial manuscript, Lean 4 formalization, zero-libm C99 interval certificate, and numerical verification suite. |
| 2026-12-30 | cdcef357f | Scoped priority against [HL96, p. 1435], tightened Lemmas 1/3/5 and Table 1, added C99 `rL > 3` guard and replay parity fix. |

## Authorship

- Idea and mathematical direction: Michaël Perreault.
- AI assistance: disclosed in the paper's `Use of AI` section using canonical product-family names (`ChatGPT (OpenAI)`, `Gemini (Google)`, `Grok (xAI)`, `Qwen (Alibaba)`).

## Unformalized-Prose Lemma Inventory

| Lemma / Result | Status (new or cited) | Why not in Lean/C99 | Checked by independent referee family |
|---|---|---|---|
| Lemma 1 (Form coercivity, simplicity, ground positivity, and free-attainment rigidity on $H_0^1((0,1])$ for finite $\alpha > -1$, plus free identification $k_{\mathrm{free}}(-b)$) | cited / standard | Infinite-dimensional Sobolev compact embedding and Carathéodory ODE uniqueness outside Mathlib `v4.36.0` | ChatGPT (OpenAI) |
| Lemma 2 (Frequency-order correspondence via unscaled Prüfer lift $\phi(\cdot; \lambda)$ and Wronskian monotonicity) | new / standard | ODE lift and Wronskian differentiation on $W^{1,1}([0,1])$ | ChatGPT (OpenAI) |
| Theorem 1(2), Corollary 1, and Theorem 2(1),(3) Grönwall stopping-time comparison and rigidity | new (building on [HL96, p. 1435] for the continuous weak inequality) | Carathéodory ODE integration on $W^{1,1}([0, x_*])$ | ChatGPT (OpenAI) |
| Lemma 5, Theorem 1(3), and Theorem 2(2) ($H^1$ compactness, squeezing for tuned $V_{A, a(A)}$, and $\alpha > 0$ boundary pinching) | new | Weak $H^1$ compactness and min-max squeezing on $[a, 1]$ | ChatGPT (OpenAI) |

## Cross-Family Adversarial Priority Audit

- Auditor model family: ChatGPT (OpenAI)
- Adjacent works audited (proof bodies and intermediate estimates checked): Ashbaugh-Benguria [AB87; AB89; AB93] (`doi:10.1090/S0002-9939-1987-0875408-4`, `doi:10.1007/BF01219657`, `doi:10.1006/jdeq.1993.1047`), Huang-Law [HL96] (`doi:10.1090/S0002-9939-96-03396-5`, full proof body and p. 1435 inspected), Law-Huang [LH98] (`doi:10.1017/S0308210500012828`), and Horváth [Hor03] (`doi:10.1090/S0002-9939-02-06637-6`).
- Scope note: Inspected full proof bodies and intermediate estimates of Huang and Law [HL96], identifying that [HL96, p. 1435] already yields the weak implicit inequality $s D(k) \le (j-1)\pi + D(sk)$ for continuous potentials (hence the weak upper bounds in Theorem 1(2) and Corollary 1) as well as strictness of (5) for continuous potentials when $\alpha > 0$ finite ($\theta_1(1) > \pi/2$). The novel contributions established here are: (1) a direct $L^1([0,1])$ stopped-Prüfer proof without continuous-potential approximation or interior phase monotonicity, together with complete equality/rigidity analysis for (3) and (4); (2) proof of sharpness and asymptotic saturation within nonnegative convex potentials for every $k > k_{\mathrm{free}}(-b)$ via tuned walls $V_{A, a(A)}$; and (3) proof of the exact $\alpha = 0$ phase transition showing $(2j-1)^2$ persists as the unattained supremum (even over convex nonnegative potentials) across all finite $\alpha > 0$ via boundary pinching $A \to +\infty, a \to 1^-$ before collapsing discontinuously to $j^2$ at $\alpha = +\infty$.
- Verdict: CLEAR (scoped to the $L^1$ stopped-Prüfer rigidity proof, convex-wall conditional saturation, and $\alpha > 0$ boundary-pinching phase transition; [HL96, p. 1435] explicitly credited for the continuous implicit upper inequality).

## Not done

- No human referee has examined the proof.
- The question of whether concave nonnegative potentials restore the free ratio bound globally for $\alpha > 0$, and the two-sided negative Robin problem, lie outside the scope of this paper.
