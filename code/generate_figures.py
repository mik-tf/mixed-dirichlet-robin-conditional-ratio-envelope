#!/usr/bin/env python3
"""Generate publication-quality Okabe-Ito figures for the mixed Dirichlet-Robin paper."""
import math
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
import sys
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify import envelope_root, fem_eigs, free_k_eigenvalues, brent_bisect

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.labelsize": 10.5,
    "axes.titlesize": 11,
    "legend.fontsize": 9,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "figure.dpi": 200,
    "axes.spines.top": False,
    "axes.spines.right": False,
})

# Okabe-Ito colorblind-safe palette
C_BLUE = "#0072B2"
C_ORANGE = "#D55E00"
C_GREEN = "#009E73"
C_PURPLE = "#CC79A7"
C_GRAY = "#555555"


def make_fig1_envelope(out_dir: str):
    """Figure 1: Conditional envelope r_j(k; b) and convex-wall saturation for witness b = pi/(2 sqrt(3))."""
    b = float(mp.pi / (2 * mp.sqrt(3)))
    k_free = math.pi / 6.0
    k_wit = math.pi / 2.0

    ks = np.linspace(k_free, 6.0, 220)
    r2_curve = [float(envelope_root(k, b, 2)) for k in ks]
    r3_curve = [float(envelope_root(k, b, 3)) for k in ks]
    r4_curve = [float(envelope_root(k, b, 4)) for k in ks]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0))

    # Left panel: j=2 conditional envelope vs k with random V scatter & witness point
    ax1.plot(ks, r2_curve, color=C_BLUE, lw=2.2, label=r"Sharp envelope $r_2(k; b)$")
    ax1.axhline(3.0, color=C_GRAY, ls="--", lw=1.2, label=r"High-energy limit $2j-1 = 3$")

    # Sample nonnegative potentials to show strict interiority below envelope
    rng = np.random.default_rng(7)
    sample_k, sample_r = [], []
    for i in range(55):
        kind = i % 3
        if kind == 0:
            A = 10.0 ** rng.uniform(0.0, 3.3)
            a = rng.uniform(0.15, 0.85)
            V = lambda x, A=A, a=a: A * np.maximum(0.0, a - x)
        elif kind == 1:
            A = rng.uniform(2.0, 80.0)
            a = rng.uniform(0.2, 0.8)
            V = lambda x, A=A, a=a: A * np.minimum(x / a, (1.0 - x) / (1.0 - a))
        else:
            c1, c2 = rng.uniform(1.0, 30.0, 2)
            V = lambda x, c1=c1, c2=c2: c1 + c2 * np.sin(5.0 * x) ** 2
        ev = fem_eigs(V, -b, M=260, j_max=2)
        if ev[0] <= 5.8:
            sample_k.append(ev[0])
            sample_r.append(ev[1] / ev[0])
    ax1.scatter(sample_k, sample_r, s=16, color=C_GREEN, alpha=0.65, edgecolors="none",
                label=r"Sampled $V \geq 0$")

    # Free point & witness point
    r2_free = float(envelope_root(k_free, b, 2))
    r2_wit = float(envelope_root(k_wit, b, 2))
    ax1.scatter([k_free], [r2_free], color=C_ORANGE, s=55, zorder=5,
                label=rf"Free $V=0$ ($k=\pi/6$)")
    ax1.scatter([k_wit], [r2_wit], color=C_PURPLE, marker="D", s=48, zorder=5,
                label=rf"Witness ($k=\pi/2, r_2\approx 4.375$)")
    ax1.annotate(r"$(k_{\mathrm{free}}, r_2(k_{\mathrm{free}}))$", xy=(k_free, r2_free),
                 xytext=(1.15, 8.2), arrowprops=dict(arrowstyle="->", color=C_ORANGE, lw=1.0),
                 fontsize=8.5, color=C_ORANGE)
    ax1.annotate(r"$(\pi/2, 4.3747)$", xy=(k_wit, r2_wit),
                 xytext=(2.35, 5.3), arrowprops=dict(arrowstyle="->", color=C_PURPLE, lw=1.0),
                 fontsize=8.5, color=C_PURPLE)

    ax1.set_xlabel(r"Ground frequency $k = \sqrt{\lambda_1(V)}$")
    ax1.set_ylabel(r"Frequency ratio $\sqrt{\lambda_2(V)} / k$")
    ax1.set_xlim(0.3, 6.0)
    ax1.set_ylim(2.4, 9.2)
    ax1.legend(loc="upper right", frameon=False, fontsize=8.2)

    # Right panel: Normalized gap (r_j(k) - (2j-1)) for j=2,3,4 and wall convergence
    ax2.plot(ks, np.array(r2_curve) - 3.0, color=C_BLUE, lw=2.0, label=r"$j=2$: $r_2(k) - 3$")
    ax2.plot(ks, np.array(r3_curve) - 5.0, color=C_ORANGE, lw=2.0, ls="-.", label=r"$j=3$: $r_3(k) - 5$")
    ax2.plot(ks, np.array(r4_curve) - 7.0, color=C_GREEN, lw=2.0, ls="--", label=r"$j=4$: $r_4(k) - 7$")
    ax2.set_yscale("log")
    ax2.set_xlabel(r"Ground frequency $k = \sqrt{\lambda_1(V)}$")
    ax2.set_ylabel(r"Excess above $2j-1$: $r_j(k; b) - (2j-1)$")
    ax2.set_xlim(0.4, 6.0)
    ax2.set_ylim(0.15, 20.0)
    ax2.legend(loc="upper right", frameon=False)

    fig.tight_layout(w_pad=2.4)
    for ext in ("png", "pdf"):
        fig.savefig(os.path.join(out_dir, f"fig1_conditional_envelope.{ext}"), bbox_inches="tight")
    plt.close(fig)


def make_fig2_convex_wall(out_dir: str):
    """Figure 2: Tuned convex wall V_A(x) = A(a - x)_+ convergence at k=pi/2, b=pi/(2 sqrt(3))."""
    b = float(mp.pi / (2 * mp.sqrt(3)))
    alpha = -b
    k_target = 0.5 * math.pi
    r2_exact = float(envelope_root(k_target, b, 2))

    As = [1e2, 3e2, 1e3, 3e3, 1e4, 3e4, 1e5, 3e5]
    gaps = []
    a_errs = []
    a_sols = []
    M = 450
    for A in As:
        a_sol = brent_bisect(
            lambda a: fem_eigs(lambda x, A=A, a=a: A * np.maximum(0.0, a - x), alpha, M=M, j_max=1)[0] - k_target,
            0.01, 0.70, tol=1e-11
        )
        ks = fem_eigs(lambda x, A=A, a=a_sol: A * np.maximum(0.0, a_sol - x), alpha, M=M, j_max=2)
        gaps.append(abs(r2_exact - ks[1] / ks[0]))
        a_errs.append(abs(a_sol - 1.0 / 3.0))
        a_sols.append(a_sol)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0))

    # Left panel: eigenfunctions for A = 10^2 and A = 10^5
    xs = np.linspace(0.0, 1.0, 451)
    # Show schematic potential wall A=100 vs limiting residual interval [1/3, 1]
    ax1.axvspan(0.0, 1.0 / 3.0, color=C_ORANGE, alpha=0.14, label=r"Wall support $[0, 1-\ell]$")
    ax1.axvline(1.0 / 3.0, color=C_ORANGE, ls="--", lw=1.4)
    # Plot normalized free residual mode on [1/3, 1] and A=100 ground mode
    u_lim = np.where(xs >= 1.0 / 3.0, np.sin((math.pi / 2.0) * (xs - 1.0 / 3.0)), 0.0)
    u_lim /= np.max(np.abs(u_lim))
    # Approximate A=100 mode via finite diff / shooting
    u_wall = np.zeros_like(xs)
    # Quick FEM eigenvector at A=50, a=a_sol(100)
    for A_plot, col, ls, lbl in [(100.0, C_BLUE, "-", r"Tuned wall ($A=100$)"),
                                 (2000.0, C_GREEN, "-.", r"Tuned wall ($A=2000$)")]:
        a_p = brent_bisect(
            lambda a: fem_eigs(lambda x, A=A_plot, a=a: A * np.maximum(0.0, a - x), alpha, M=260, j_max=1)[0] - k_target,
            0.01, 0.90, tol=1e-9
        )
        # Shooting for ground eigenfunction at k_target
        h = 1.0 / 450
        u, v = 0.0, 1.0
        vals = [0.0]
        for i in range(450):
            x = i * h
            Vx = A_plot * max(0.0, a_p - x)
            u_new = u + h * v
            v_new = v + h * (Vx - k_target ** 2) * u
            u, v = u_new, v_new
            vals.append(u)
        arr = np.array(vals)
        arr /= np.max(np.abs(arr))
        ax1.plot(xs, arr, color=col, lw=1.8, ls=ls, label=lbl)

    ax1.plot(xs, u_lim, color=C_PURPLE, lw=2.0, ls=":", label=r"Limiting mode on $[1/3, 1]$")
    ax1.set_xlabel(r"Position $x \in [0, 1]$")
    ax1.set_ylabel(r"Normalized ground mode $u_1(x)$")
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(-0.04, 1.08)
    ax1.legend(loc="upper left", frameon=False, fontsize=8.3)

    # Right panel: log-log convergence of |r_2 - k_2/k_1| and |a(A) - 1/3|
    ax2.loglog(As, gaps, "o-", color=C_BLUE, lw=1.8, ms=5, label=r"$|r_2(\pi/2;b) - k_2/k_1|$")
    ax2.loglog(As, a_errs, "s--", color=C_ORANGE, lw=1.8, ms=5, label=r"$|a(A) - 1/3|$")
    # Reference slope A^{-1/3} (Airy scaling at linear wall)
    ref = 0.6 * (np.array(As) ** (-1.0 / 3.0))
    ax2.loglog(As, ref, color=C_GRAY, ls=":", lw=1.2, label=r"$O(A^{-1/3})$ reference")
    ax2.set_xlabel(r"Wall slope $A$")
    ax2.set_ylabel(r"Convergence residual")
    ax2.legend(loc="lower left", frameon=False, fontsize=8.3)

    fig.tight_layout(w_pad=2.4)
    for ext in ("png", "pdf"):
        fig.savefig(os.path.join(out_dir, f"fig2_convex_wall_sharpness.{ext}"), bbox_inches="tight")
    plt.close(fig)


def make_fig3_phase_transition(out_dir: str):
    """Figure 3: Sharp supremum across alpha in (-1, +inf] for j=2,3 and convex-wall approach."""
    alphas_neg = np.linspace(-0.98, 0.0, 80)
    sup_j2_neg = []
    sup_j3_neg = []
    for a in alphas_neg:
        if a < -1e-6:
            ks = free_k_eigenvalues(float(a), j_max=3)
            sup_j2_neg.append((ks[1] / ks[0]) ** 2)
            sup_j3_neg.append((ks[2] / ks[0]) ** 2)
        else:
            sup_j2_neg.append(9.0)
            sup_j3_neg.append(25.0)

    alphas_pos = np.linspace(0.0, 8.0, 60)
    free_j2_pos = []
    wall_j2_pos = []
    for a in alphas_pos:
        ks = free_k_eigenvalues(float(a), j_max=2)
        free_j2_pos.append((ks[1] / ks[0]) ** 2)
    for a in [0.0, 0.5, 1.0, 2.0, 4.0, 6.0, 8.0]:
        ks_w = fem_eigs(lambda x: 5e6 * np.maximum(0.0, 0.96 - x), float(a), M=400, j_max=2)
        wall_j2_pos.append((ks_w[1] / ks_w[0]) ** 2)

    fig, ax = plt.subplots(figsize=(7.6, 4.2))
    # Combine negative & positive regime for j=2
    ax.plot(alphas_neg, sup_j2_neg, color=C_BLUE, lw=2.3,
            label=r"Exact $\sup_{V\geq 0}\lambda_2/\lambda_1$ (attained on $(-1,0]$)")
    ax.plot(alphas_pos, np.full_like(alphas_pos, 9.0), color=C_BLUE, lw=2.3, ls="--",
            label=r"Exact $\sup_{V\geq 0}\lambda_2/\lambda_1 = 9$ (unattained for $\alpha>0$)")
    ax.plot(alphas_pos, free_j2_pos, color=C_ORANGE, lw=1.9, ls="-.",
            label=r"Free ratio $\lambda_2(0;\alpha)/\lambda_1(0;\alpha)$")
    ax.plot([0.0, 0.5, 1.0, 2.0, 4.0, 6.0, 8.0], wall_j2_pos, "o-", color=C_GREEN, lw=1.6, ms=4.5,
            label=r"Convex wall $V_A$ ($a=0.96, A=5\times 10^6$)")

    # Transition marker at alpha=0 and asymptotic Dirichlet drop
    ax.axvline(0.0, color=C_GRAY, ls=":", lw=1.1)
    ax.scatter([0.0], [9.0], color=C_BLUE, s=55, zorder=6)
    ax.annotate(r"Phase transition $\alpha=0$: $\sup = 9$", xy=(0.0, 9.0),
                xytext=(1.1, 10.6), arrowprops=dict(arrowstyle="->", color=C_BLUE, lw=1.1),
                fontsize=9, color=C_BLUE)
    ax.axhline(4.0, color=C_PURPLE, ls=":", lw=1.3, label=r"Dirichlet limit $\alpha=+\infty$: $\sup = j^2 = 4$")

    ax.set_xlabel(r"Robin parameter $\alpha \in (-1, +\infty)$")
    ax.set_ylabel(r"Eigenvalue ratio $\lambda_2(V;\alpha)/\lambda_1(V;\alpha)$")
    ax.set_xlim(-1.02, 8.2)
    ax.set_ylim(3.2, 16.5)
    ax.legend(loc="upper right", frameon=False, fontsize=8.3, labelspacing=0.65)

    fig.tight_layout()
    for ext in ("png", "pdf"):
        fig.savefig(os.path.join(out_dir, f"fig3_phase_transition.{ext}"), bbox_inches="tight")
    plt.close(fig)


def main():
    out_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "figures")
    os.makedirs(out_dir, exist_ok=True)
    make_fig1_envelope(out_dir)
    make_fig2_convex_wall(out_dir)
    make_fig3_phase_transition(out_dir)
    print("Generated 3 figures in", out_dir)


if __name__ == "__main__":
    main()
