#!/usr/bin/env python3
"""Independent verification suite for mixed Dirichlet-Robin Schrodinger ratio bounds.

Uses only Python stdlib + NumPy + SymPy + mpmath (no SciPy) so it executes inside
the standard `math` verification environment.
"""
import math
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
import sys
import numpy as np
import mpmath as mp

mp.mp.dps = 50


def _bisect_mp(fn, lo: mp.mpf, hi: mp.mpf, steps: int = 160) -> mp.mpf:
    flo = fn(lo)
    fhi = fn(hi)
    assert flo * fhi <= 0, f"Bisection bracket failed: f({lo})={flo}, f({hi})={fhi}"
    for _ in range(steps):
        mid = mp.mpf("0.5") * (lo + hi)
        fmid = fn(mid)
        if flo * fmid <= 0:
            hi = mid
        else:
            lo, flo = mid, fmid
    return mp.mpf("0.5") * (lo + hi)


def free_k_eigenvalues(alpha: float, j_max: int = 4) -> np.ndarray:
    """High-precision free eigenvalues k_j = sqrt(lambda_j(0; alpha)) for alpha > -1.

    Substitutes k = (j - 0.5)*pi + delta and solves ((j - 0.5)*pi + delta)*sin(delta) - alpha*cos(delta) = 0,
    which is pole-free and avoids pi/2 rounding cancellation down to |alpha| ~ 1e-100.
    """
    ks = []
    if alpha < 0:
        a = mp.mpf(alpha)
        assert a > -1, f"alpha must exceed -1, got {alpha}"
        # j=1: k = pi/2 + delta in [0.5*sqrt(1+alpha), pi/2], f(delta) = (pi/2 + delta)*sin(delta) - a*cos(delta)
        # f(0) = -a > 0; at k0 = 0.5*sqrt(1+a), delta0 = k0 - pi/2, f(delta0) = -(k0*cos(k0) + a*sin(k0)) < 0
        delta0 = mp.mpf("0.5") * mp.sqrt(1 + a) - mp.pi / 2
        d1 = _bisect_mp(lambda d: (mp.pi / 2 + d) * mp.sin(d) - a * mp.cos(d), delta0, mp.mpf(0))
        ks.append(float(mp.pi / 2 + d1))
        for j in range(2, j_max + 1):
            base = (j - mp.mpf("0.5")) * mp.pi
            dj = _bisect_mp(lambda d, b=base, a=a: (b + d) * mp.sin(d) - a * mp.cos(d), -mp.pi / 2, mp.mpf(0))
            ks.append(float(base + dj))
    elif alpha == 0.0:
        for j in range(1, j_max + 1):
            ks.append(float((j - mp.mpf("0.5")) * mp.pi))
    else:
        a = mp.mpf(alpha)
        for j in range(1, j_max + 1):
            base = (j - mp.mpf("0.5")) * mp.pi
            dj = _bisect_mp(lambda d, b=base, a=a: (b + d) * mp.sin(d) - a * mp.cos(d), mp.mpf(0), mp.pi / 2)
            ks.append(float(base + dj))
    return np.array(ks, dtype=float)


def envelope_root(k: float, b: float, j: int) -> mp.mpf:
    """Unique root r_j(k; b) > 2j - 1 of r * atan(k/b) = (j - 1)*pi + atan(r*k/b)."""
    km = mp.mpf(k)
    bm = mp.mpf(b)
    Fk = mp.atan(km / bm)
    target = (j - 1) * mp.pi
    lo = mp.mpf(2 * j - 1)
    hi = (target + mp.pi / 2) / Fk + 1
    for _ in range(160):
        mid = mp.mpf("0.5") * (lo + hi)
        val = mid * Fk - target - mp.atan(mid * km / bm)
        if val < 0:
            lo = mid
        else:
            hi = mid
    return mp.mpf("0.5") * (lo + hi)


def fem_eigs(V_func, alpha: float, M: int = 350, j_max: int = 4) -> np.ndarray:
    """P1 finite element eigenvalues of -u'' + V u = lam u on [0, 1], u(0)=0, u'(1)+alpha u(1)=0.

    Uses pure NumPy Cholesky + eigvalsh (zero SciPy dependency).
    Nodes x_1, ..., x_M at i/M (i=1..M); x_0 = 0 is Dirichlet.
    """
    h = 1.0 / M
    # Stiffness K and Mass Mmat on M degrees of freedom
    diag_K = np.full(M, 2.0 / h)
    diag_K[-1] = 1.0 / h + alpha
    off_K = np.full(M - 1, -1.0 / h)
    K = np.diag(diag_K) + np.diag(off_K, 1) + np.diag(off_K, -1)

    diag_M = np.full(M, 2.0 * h / 3.0)
    diag_M[-1] = h / 3.0
    off_M = np.full(M - 1, h / 6.0)
    Mmat = np.diag(diag_M) + np.diag(off_M, 1) + np.diag(off_M, -1)

    # 2-point Gauss quadrature on each element [x_{e}, x_{e+1}]
    gp = np.array([-1.0 / math.sqrt(3.0), 1.0 / math.sqrt(3.0)])
    e_idx = np.arange(M)
    x_left = e_idx * h
    Vm = np.zeros((M, M), dtype=float)
    for xi in gp:
        t = 0.5 * (1.0 + xi)  # local coord in [0, 1]
        xq = x_left + t * h
        Vq = V_func(xq) * (0.5 * h)
        # Element e=0 has phi_0 = 0 (Dirichlet), phi_1 = t
        Vm[0, 0] += Vq[0] * (t * t)
        # Elements e=1..M-1 connect dof e-1 (weight 1-t) and dof e (weight t)
        w0 = 1.0 - t
        w1 = t
        idx = np.arange(M - 1)
        np.add.at(Vm, (idx, idx), Vq[1:] * (w0 * w0))
        np.add.at(Vm, (idx + 1, idx + 1), Vq[1:] * (w1 * w1))
        np.add.at(Vm, (idx, idx + 1), Vq[1:] * (w0 * w1))
        np.add.at(Vm, (idx + 1, idx), Vq[1:] * (w0 * w1))

    L = np.linalg.cholesky(Mmat)
    Linv = np.linalg.inv(L)
    H_std = Linv @ (K + Vm) @ Linv.T
    H_std = 0.5 * (H_std + H_std.T)
    evals = np.linalg.eigvalsh(H_std)[:j_max]
    return np.sqrt(np.maximum(evals, 0.0))


def brent_bisect(fn, a: float, b: float, tol: float = 1e-11) -> float:
    fa, fb = fn(a), fn(b)
    if fa * fb > 0:
        raise ValueError(f"Bracket failed: f({a})={fa}, f({b})={fb}")
    for _ in range(100):
        m = 0.5 * (a + b)
        fm = fn(m)
        if abs(fm) < tol or (b - a) < tol:
            return m
        if fa * fm <= 0:
            b, fb = m, fm
        else:
            a, fa = m, fm
    return 0.5 * (a + b)


def prufer_rk4_theta(V_func, K: float, nsteps: int = 2000) -> float:
    """Bounded scaled Prufer phase RK4 shooting: theta' = K - (V/K)*sin^2(theta), theta(0)=0."""
    h = 1.0 / nsteps
    theta = 0.0
    for i in range(nsteps):
        x = i * h
        V0 = float(V_func(np.array([x]))[0])
        Vm = float(V_func(np.array([x + 0.5 * h]))[0])
        V1 = float(V_func(np.array([x + h]))[0])
        k1 = K - (V0 / K) * (math.sin(theta) ** 2)
        th2 = theta + 0.5 * h * k1
        k2 = K - (Vm / K) * (math.sin(th2) ** 2)
        th3 = theta + 0.5 * h * k2
        k3 = K - (Vm / K) * (math.sin(th3) ** 2)
        th4 = theta + h * k3
        k4 = K - (V1 / K) * (math.sin(th4) ** 2)
        theta += (h / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
    return theta


def check_witness_and_envelope():
    print("=== 1. Witness & Root Properties (50-digit mpmath) ===")
    k = mp.pi / 2
    b = mp.pi / (2 * mp.sqrt(3))
    assert b < 1, "b must be < 1"
    k_free = mp.pi / 6
    res = abs(mp.tan(k_free) - k_free / b)
    assert res < mp.mpf("1e-45"), f"Free identity failed: {res}"
    k_small = free_k_eigenvalues(1e-10, j_max=2)
    assert mp.pi / 2 <= k_small[0] <= mp.pi / 2 + 1e-9, f"Small-alpha check failed: {k_small[0]}"
    print(f"  b = pi/(2*sqrt(3)) = {mp.nstr(b, 16)} (< 1), k_free = pi/6 = {mp.nstr(k_free, 16)}")
    print(f"  k = pi/2 = {mp.nstr(k, 16)}, F(k) = pi/3, ell = F(k)/k = 2/3")

    roots = {}
    for j in (2, 3, 4):
        r_bis = envelope_root(k, b, j)
        Fk = mp.atan(k / b)
        r_exact = mp.findroot(lambda r_: r_ * Fk - (j - 1) * mp.pi - mp.atan(r_ * k / b), 2 * j - 1 + 0.5)
        assert abs(r_bis - r_exact) < mp.mpf("1e-40"), f"Root mismatch at j={j}"
        roots[j] = r_exact
        assert r_exact > 2 * j - 1
        print(f"  j={j}: r_j(pi/2; b) = {mp.nstr(r_exact, 18)}, r^2 = {mp.nstr(r_exact**2, 16)}")

    # Check strict monotonicity in k and limit -> 2j - 1
    ks_scan = [float(k_free), 1.0, float(k), 3.0, 10.0, 50.0, 1000.0]
    for j in (2, 3, 4):
        vals = [float(envelope_root(kv, float(b), j)) for kv in ks_scan]
        for idx in range(len(vals) - 1):
            assert vals[idx] > vals[idx + 1], f"Not decreasing for j={j}"
        assert abs(vals[-1] - (2 * j - 1)) < 0.005
    print("  Strict decrease in k and asymptotic limit -> 2j - 1: PASS")


def check_adversarial_survey():
    print("\n=== 2. Conditional & Unrestricted Survey for alpha in (-1, 0] ===")
    rng = np.random.default_rng(20261230)
    b_wit = float(mp.pi / (2 * mp.sqrt(3)))
    alphas = [-0.95, -b_wit, -0.75, -0.5, -0.25, -0.05, 0.0]
    total_cases = 0
    max_cond_gap = -1.0
    max_unrest_gap = -1.0

    for alpha in alphas:
        k_free = free_k_eigenvalues(alpha, j_max=4)
        for idx in range(50):
            kind = idx % 6
            if kind == 0:
                # Zero potential (equality check)
                V_fn = lambda x: np.zeros_like(x)
            elif kind == 1:
                # Convex left wall A*(a - x)_+
                A = float(10.0 ** rng.uniform(0.5, 3.5))
                a = float(rng.uniform(0.15, 0.85))
                V_fn = lambda x, A=A, a=a: A * np.maximum(0.0, a - x)
            elif kind == 2:
                # Concave tent
                A = float(rng.uniform(1.0, 40.0))
                a = float(rng.uniform(0.15, 0.85))
                V_fn = lambda x, A=A, a=a: A * np.minimum(x / a, (1.0 - x) / (1.0 - a))
            elif kind == 3:
                # Oscillatory nonnegative
                c1, c2 = rng.uniform(1.0, 25.0, size=2)
                w1, w2 = rng.uniform(1.0, 12.0, size=2)
                V_fn = lambda x, c1=c1, c2=c2, w1=w1, w2=w2: c1 * (1.0 + np.cos(w1 * x)) + c2 * np.sin(w2 * x) ** 2
            elif kind == 4:
                # Step wall near right or middle
                A = float(rng.uniform(5.0, 80.0))
                x0 = float(rng.uniform(0.1, 0.9))
                V_fn = lambda x, A=A, x0=x0: A * (x >= x0).astype(float)
            else:
                # Random piecewise polynomial
                coeffs = rng.uniform(0.0, 20.0, size=4)
                V_fn = lambda x, c=coeffs: c[0] + c[1] * x + c[2] * x ** 2 + c[3] * (1.0 - x) ** 3

            ks = fem_eigs(V_fn, alpha, M=220, j_max=4)
            k1 = ks[0]
            assert k1 >= k_free[0] - 5e-5, f"Ground state below free: {k1} < {k_free[0]}"
            for j in (2, 3, 4):
                ratio_k = ks[j - 1] / k1
                if alpha < 0:
                    r_env = float(envelope_root(max(k1, k_free[0]), -alpha, j))
                    cond_rel = (ratio_k - r_env) / r_env
                else:
                    cond_rel = (ratio_k - (2 * j - 1)) / (2 * j - 1)
                free_sq = (k_free[j - 1] / k_free[0]) ** 2
                unrest_rel = (ratio_k ** 2 - free_sq) / free_sq
                max_cond_gap = max(max_cond_gap, cond_rel)
                max_unrest_gap = max(max_unrest_gap, unrest_rel)
                assert cond_rel <= 5e-4, f"Conditional bound exceeded: alpha={alpha}, j={j}, rel={cond_rel}"
                assert unrest_rel <= 5e-4, f"Unrestricted bound exceeded: alpha={alpha}, j={j}, rel={unrest_rel}"
            total_cases += 1

    print(f"  Tested {total_cases} potentials across 7 alphas ({total_cases * 3} ratio checks): PASS")
    print(f"  max rel(sqrt(lam_j/lam_1) - r_j) = {max_cond_gap:+.4e}, max rel(lam_j/lam_1 - free) = {max_unrest_gap:+.4e}")


def check_convex_wall_sharpness():
    print("\n=== 3. Convex Wall Sharpness at k=pi/2, b=pi/(2*sqrt(3)) ===")
    b = float(mp.pi / (2 * mp.sqrt(3)))
    alpha = -b
    k_target = 0.5 * math.pi
    r_exact = [float(envelope_root(k_target, b, j)) for j in (2, 3, 4)]

    prev_r2 = 0.0
    for A in [1e2, 1e3, 1e4, 1e5, 1e6]:
        M = 450
        def k1_of_a(a):
            return fem_eigs(lambda x, A=A, a=a: A * np.maximum(0.0, a - x), alpha, M=M, j_max=1)[0] - k_target

        a_sol = brent_bisect(k1_of_a, 0.01, 0.70, tol=1e-11)
        ks = fem_eigs(lambda x, A=A, a=a_sol: A * np.maximum(0.0, a_sol - x), alpha, M=M, j_max=4)
        rs = [ks[j - 1] / ks[0] for j in (2, 3, 4)]
        assert rs[0] > prev_r2
        prev_r2 = rs[0]
        # Verify strictly matching Prufer phase endpoint at A=1e4
        if A == 1e4:
            V_fn = lambda x, A=A, a=a_sol: A * np.maximum(0.0, a - x)
            th1 = prufer_rk4_theta(V_fn, ks[0], nsteps=4000)
            target_th1 = math.atan(ks[0] / b)
            assert abs(th1 - target_th1) < 2e-3, f"Prufer phase mismatch: {th1} vs {target_th1}"
        print(
            f"  A={A:7.0f}: a={a_sol:.6f} (-> 1/3), k2/k1={rs[0]:.6f} (exact {r_exact[0]:.6f}), "
            f"k3/k1={rs[1]:.6f} ({r_exact[1]:.6f}), k4/k1={rs[2]:.6f} ({r_exact[2]:.6f})"
        )
    assert abs(prev_r2 - r_exact[0]) < 2e-4, f"Did not converge close enough: {prev_r2} vs {r_exact[0]}"


def check_phase_transition():
    print("\n=== 4. Phase Transition at alpha=0 and Finite alpha > 0 ===")
    for alpha in [0.0, 0.5, 1.0, 2.0, 5.0, 10.0]:
        ks_free = free_k_eigenvalues(alpha, j_max=4)
        r_free = [(ks_free[j - 1] / ks_free[0]) ** 2 for j in (2, 3, 4)]
        pinch_seq = []
        pairs = (
            [(0.85, 1e4), (0.85, 1e5), (0.85, 1e6)]
            if alpha == 0.0
            else [(0.85, 5e5), (0.92, 4e6), (0.96, 2.5e7)]
        )
        for a, A in pairs:
            ks_wall = fem_eigs(lambda x, a=a, A=A: A * np.maximum(0.0, a - x), alpha, M=450, j_max=4)
            r_wall = [(ks_wall[j - 1] / ks_wall[0]) ** 2 for j in (2, 3, 4)]
            for idx, j in enumerate((2, 3, 4)):
                assert r_wall[idx] < (2 * j - 1) ** 2 + 5e-3, f"Exceeded (2j-1)^2 tol at alpha={alpha}"
            pinch_seq.append(r_wall[0])
        assert pinch_seq[0] < pinch_seq[1] < pinch_seq[2], f"Pinching not increasing at alpha={alpha}: {pinch_seq}"
        if alpha > 0:
            assert pinch_seq[-1] > r_free[0], f"Final pinching wall did not exceed free ratio at alpha={alpha}"
        print(
            f"  alpha={alpha:4.1f}: free j=2={r_free[0]:.4f}, pinching j=2: "
            f"{pinch_seq[0]:.4f} -> {pinch_seq[1]:.4f} -> {pinch_seq[2]:.4f} (<9)"
        )

    for alpha in [-0.99, -0.999]:
        k_free = free_k_eigenvalues(alpha, j_max=8)
        for j in range(2, 9):
            r_j = float(envelope_root(k_free[0], -alpha, j))
            assert abs(r_j - k_free[j - 1] / k_free[0]) < 1e-8
    for alpha in [-1e-60, -1e-14, -1e-10, 1e-60, 1e-14, 1e-10, 1e10]:
        ks_ext = free_k_eigenvalues(alpha, j_max=4)
        assert ks_ext[0] > 0.0 and np.all(np.diff(ks_ext) > 0.0)
        if alpha > 0:
            assert (ks_ext[1] / ks_ext[0]) ** 2 < 9.0 + 1e-12
    print("  Extreme boundaries alpha in {-0.99,-0.999,+-1e-60,+-1e-14,+-1e-10,1e10}: PASS")


def main():
    check_witness_and_envelope()
    check_adversarial_survey()
    check_convex_wall_sharpness()
    check_phase_transition()
    print("\nALL PASS")


if __name__ == "__main__":
    main()
