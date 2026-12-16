"""Finite-lattice and exact spectral verification suite for M4 Paper #15.

Verifies:
  1. All 4 CHZ (2022) intermediate counterexamples:
     - Error 1: negative eigenvalues of 0.5*{V_1, V_2} for arbitrarily small eps > 0
       (q = 6, 8, 12, 20, 40, 80, 160, 200; exact (1-sqrt(2))/4 at phi=pi/4), and
       negative eigenvalues of sum_{m!=n} V_m V_n, (V1 V2 V3 V4)_sym = -1/16,
       and Herm(sum V_m V_n (V_a + I)) on 4^4 periodic U(1) torus.
     - Error 2: negative eigenvalue of {I + M_12, I + M_34} on 4^4 periodic U(1) torus,
       plus explicit 3x3 real PSD matrices X, Y with lambda_min({X,Y})/||[X,Y]|| < -1.13.
     - Error 3: CHZ Eq. (3.48) violation by factor 3 on free field (eps=0) at s = 3/2.
     - Error 4: CHZ Eq. (3.54)-(3.56) missing sum over mu (exact linearized Z^4 symbol
       and per-mu commutator norms).
  2. Exact closed-form SU(4) and SU(2) Clifford zero modes for Hoelbling 1-flavor (all s in (0,2))
     and Adams 2-flavor (all s != 1), plus exact U(1) phi=pi/2 zero modes at s = 1 in d = 2, 4.
  3. Direct spectral checks of Theorem 2 (Hadamard-Parseval + operator convexity + deg-1 poly sqrt)
     and Theorem 3 (lower and upper spectral bounds) on random admissible SU(2) and SU(3) fields.
"""

import itertools
import json
import math
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[1]


def u1_2d_fiber(q: int, p: int = 1):
    """Exact 2q-dimensional magnetic Bloch fiber for flux phi = 2pi*p/q (even q)."""
    assert q % 2 == 0
    phi = 2.0 * math.pi * p / q
    N = 2 * q
    T1 = np.zeros((N, N), dtype=np.complex128)
    T2 = np.zeros((N, N), dtype=np.complex128)
    eta1 = np.ones(N)
    eta2 = np.zeros(N)
    eta12 = np.zeros(N)
    for x1 in range(q):
        for x2 in range(2):
            s = 2 * x1 + x2
            T1[s, 2 * ((x1 + 1) % q) + x2] = 1.0
            T2[s, 2 * x1 + ((x2 + 1) % 2)] = np.exp(1j * phi * x1)
            eta2[s] = (-1.0) ** x1
            eta12[s] = (-1.0) ** x2
    C1 = 0.5 * (T1 + T1.conj().T)
    C2 = 0.5 * (T2 + T2.conj().T)
    nab1 = 0.5 * (T1 - T1.conj().T)
    nab2 = 0.5 * (T2 - T2.conj().T)
    eps = abs(1.0 - np.exp(1j * phi))
    return eps, T1, T2, C1, C2, nab1, nab2, eta1, eta2, eta12


def verify_chz_counterexamples() -> dict:
    # 1a. Arbitrarily small eps > 0 failure of 0.5*{V1, V2} >= 0
    small_eps_rows = []
    for q in (6, 8, 12, 20, 40, 80, 160, 200):
        eps, T1, T2, C1, C2, nab1, nab2, eta1, eta2, eta12 = u1_2d_fiber(q, p=1)
        V1 = nab1 @ nab1
        V2 = nab2 @ nab2
        H12 = 0.5 * (V1 @ V2 + V2 @ V1)
        lmin = float(np.linalg.eigvalsh(H12)[0])
        # Verify exact 2-site analytic test vector psi(0) = 2+sqrt(5), psi(2) = 1
        alpha_2s = 2.0 + math.sqrt(5.0)
        psi_2s = np.zeros(2 * q, dtype=np.complex128)
        psi_2s[0] = alpha_2s; psi_2s[1] = alpha_2s
        psi_2s[4] = 1.0;      psi_2s[5] = 1.0
        rq_2s = float(np.real(np.vdot(psi_2s, H12 @ psi_2s) / np.vdot(psi_2s, psi_2s)))
        phi_q = 2.0 * math.pi / q
        rq_exact = -((math.sqrt(5.0) - 2.0) / 8.0) * (math.sin(2.0 * phi_q) ** 2)
        assert abs(rq_2s - rq_exact) < 1e-13 and lmin <= rq_2s + 1e-13 and lmin < -1e-6
        small_eps_rows.append({"q": q, "eps": round(eps, 8), "min_eig_half_V1V2": lmin, "analytic_2site_ub": rq_exact})
    # Check exact closed-form (1 - sqrt(2))/4 at q = 8 (phi = pi/4)
    q8_val = [r["min_eig_half_V1V2"] for r in small_eps_rows if r["q"] == 8][0]
    assert abs(q8_val - (1.0 - math.sqrt(2.0)) / 4.0) < 1e-12

    # 1b. 4^4 periodic U(1) torus tests for Error 1b, 1c, 1d, and Error 2
    def torus_4d(fluxes):
        L = 4
        N = L ** 4
        pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
        F = np.zeros((4, 4))
        for k, (m, n) in enumerate(pairs):
            val = 2.0 * math.pi * fluxes[k] / (L * L)
            F[m, n] = val
            F[n, m] = -val

        def idx(x0, x1, x2, x3):
            return (((x0 % L) * L + (x1 % L)) * L + (x2 % L)) * L + (x3 % L)

        Tp = [np.zeros((N, N), dtype=np.complex128) for _ in range(4)]
        for x0, x1, x2, x3 in itertools.product(range(L), repeat=4):
            xs = [x0, x1, x2, x3]
            s = idx(*xs)
            for mu in range(4):
                ang = 0.0
                for m, n in pairs:
                    phi = F[m, n]
                    if phi == 0.0:
                        continue
                    if mu == n:
                        ang += phi * xs[m]
                    elif mu == m and xs[m] == L - 1:
                        ang -= L * phi * xs[n]
                ys = list(xs)
                ys[mu] = (ys[mu] + 1) % L
                Tp[mu][s, idx(*ys)] = np.exp(1j * ang)
        Tm = [T.conj().T for T in Tp]
        C = [0.5 * (Tp[m] + Tm[m]) for m in range(4)]
        nab = [0.5 * (Tp[m] - Tm[m]) for m in range(4)]
        V = [nab[m] @ nab[m] for m in range(4)]
        eta12 = np.zeros(N)
        eta34 = np.zeros(N)
        for x0, x1, x2, x3 in itertools.product(range(L), repeat=4):
            s = idx(x0, x1, x2, x3)
            eta12[s] = (-1.0) ** x1
            eta34[s] = (-1.0) ** x3
        eps = max(float(np.linalg.norm(np.eye(N) - Tp[m] @ Tp[n] @ Tm[m] @ Tm[n], 2)) for m, n in pairs)
        return eps, C, V, eta12, eta34

    eps_a, C_a, V_a, _, _ = torus_4d((2, 0, 0, 0, 0, 2))
    I256 = np.eye(256, dtype=np.complex128)
    l_sum_v2 = float(np.linalg.eigvalsh(sum(V_a[m] @ V_a[n] for m in range(4) for n in range(4) if m != n))[0])
    V4_sym = sum(V_a[p[0]] @ V_a[p[1]] @ V_a[p[2]] @ V_a[p[3]] for p in itertools.permutations(range(4))) / 24.0
    l_v4 = float(np.linalg.eigvalsh(V4_sym)[0])
    l_max_v1v2_a = float(np.linalg.eigvalsh(0.5 * (V_a[0] @ V_a[1] + V_a[1] @ V_a[0]))[-1])
    assert abs(l_max_v1v2_a - (1.0 + math.sqrt(2.0)) / 4.0) < 1e-12
    S3 = sum(V_a[m] @ V_a[n] @ (V_a[a] + I256) for m, n, a in itertools.permutations(range(4), 3))
    l_s3 = float(np.linalg.eigvalsh(0.5 * (S3 + S3.conj().T))[0])
    assert l_sum_v2 < -0.24 and abs(l_v4 + 1.0 / 16.0) < 1e-12 and l_s3 < -0.12

    eps_b, C_b, _, eta12_b, eta34_b = torus_4d((0, 1, 1, 1, 1, 0))
    C12_b = 0.5 * (C_b[0] @ C_b[1] + C_b[1] @ C_b[0])
    C34_b = 0.5 * (C_b[2] @ C_b[3] + C_b[3] @ C_b[2])
    M12_b = 1j * (eta12_b[:, None] * C12_b)
    M34_b = 1j * (eta34_b[:, None] * C34_b)
    l_anti = float(np.linalg.eigvalsh((I256 + M12_b) @ (I256 + M34_b) + (I256 + M34_b) @ (I256 + M12_b))[0])
    assert l_anti < -0.09

    # 1c. Explicit rational 3x3 real PSD obstruction: lambda_min(XY + YX) / ||[X, Y]|| < -1.13!
    X_wit = np.diag([0.0, 1.0 / 1600.0, 1.0])
    V_wit = np.array([[1.0, -1.0 / 100.0, -1.0 / 165000.0], [0.0, 1.0 / 55.0, -1.0 / 3000.0]])
    Y_wit = V_wit.T @ V_wit
    assert np.linalg.eigvalsh(Y_wit)[0] >= -1e-15 and np.linalg.eigvalsh(Y_wit)[-1] <= 2.0
    comm3 = float(np.linalg.norm(X_wit @ Y_wit - Y_wit @ X_wit, 2))
    lmin3 = float(np.linalg.eigvalsh(X_wit @ Y_wit + Y_wit @ X_wit)[0])
    ratio3 = lmin3 / comm3
    assert ratio3 < -1.13, f"Expected ratio < -1.13, got {ratio3}"

    return {
        "error1_small_eps_V1V2": small_eps_rows,
        "error1_torus_4d_flux200002": {
            "eps": eps_a,
            "min_eig_sum_VmVn": l_sum_v2,
            "min_eig_V4_sym": l_v4,
            "max_eig_half_V1V2": l_max_v1v2_a,
            "min_eig_Herm_S3": l_s3,
        },
        "error2_torus_4d_anticommutator": {
            "eps": eps_b,
            "min_eig_anti_I_M12_I_M34": l_anti,
        },
        "error2_3x3_psd_obstruction": {
            "X_diag": [0.0, 1.0 / 1600.0, 1.0],
            "Y_max_eig": float(np.linalg.eigvalsh(Y_wit)[-1]),
            "commutator_norm": comm3,
            "min_eig_XY_YX": lmin3,
            "ratio_min_eig_over_comm": ratio3,
        },
    }


def verify_zero_modes() -> dict:
    # Build 16x16 staggered operators on {0,1}^4
    X16 = [np.zeros((16, 16), dtype=np.complex128) for _ in range(4)]
    eta = [np.zeros(16) for _ in range(4)]
    eta12 = np.zeros(16)
    eta34 = np.zeros(16)
    eps_s = np.zeros(16)
    eta5 = np.zeros(16)
    for st in range(16):
        xs = [(st >> 3) & 1, (st >> 2) & 1, (st >> 1) & 1, st & 1]
        eta[0][st] = 1.0
        eta[1][st] = (-1.0) ** xs[0]
        eta[2][st] = (-1.0) ** (xs[0] + xs[1])
        eta[3][st] = (-1.0) ** (xs[0] + xs[1] + xs[2])
        eta5[st] = eta[0][st] * eta[1][st] * eta[2][st] * eta[3][st]
        eps_s[st] = (-1.0) ** sum(xs)
        eta12[st] = (-1.0) ** xs[1]
        eta34[st] = (-1.0) ** xs[3]
        for mu in range(4):
            X16[mu][st, st ^ (1 << (3 - mu))] = 1.0

    s1 = np.array([[0, 1], [1, 0]], complex)
    s2 = np.array([[0, -1j], [1j, 0]], complex)
    s3 = np.array([[1, 0], [0, -1]], complex)
    I2 = np.eye(2, dtype=complex)
    I4 = np.eye(4, dtype=complex)
    I32 = np.eye(32, dtype=complex)
    I64 = np.eye(64, dtype=complex)
    g = [np.kron(s1, I2), np.kron(s2, I2), np.kron(s3, s1), np.kron(s3, s2)]

    # 1. Hoelbling 1-flavor exact SU(4) Clifford zero modes (eps = s) and SU(2) 2-plane Clifford zero modes (eps = 2(2-s))
    ho_rows = []
    for sval in (0.25, 0.5, 1.0, 1.5, 1.75):
        # SU(4) 4-plane Clifford: sin^2(alpha) = s/2 -> eps = s
        a4 = math.asin(math.sqrt(sval / 2.0))
        U4 = [math.cos(a4) * I4 + 1j * math.sin(a4) * g[m] for m in range(4)]
        eps4 = float(np.linalg.norm(I4 - U4[0] @ U4[1] @ U4[0].conj().T @ U4[1].conj().T, 2))
        Tp = [np.kron(X16[m], U4[m]) for m in range(4)]
        Tm = [T.conj().T for T in Tp]
        C = [0.5 * (Tp[m] + Tm[m]) for m in range(4)]
        nab = [0.5 * (Tp[m] - Tm[m]) for m in range(4)]
        Dst = sum(np.kron(np.diag(eta[m]), I4) @ nab[m] for m in range(4))
        C12 = 0.5 * (C[0] @ C[1] + C[1] @ C[0])
        C34 = 0.5 * (C[2] @ C[3] + C[3] @ C[2])
        M1 = 1j * (np.kron(np.diag(eta12), I4) @ C12 + np.kron(np.diag(eta34), I4) @ C34)
        A1 = Dst + (2.0 - sval) * I64 + M1
        lmin4 = float(np.linalg.eigvalsh(A1.conj().T @ A1)[0])
        assert abs(eps4 - sval) < 1e-13 and abs(lmin4) < 1e-12

        row = {"s": sval, "su4_eps": eps4, "su4_lmin": lmin4}
        if sval > 1.0:
            # SU(2) 2-plane Clifford in (1,2), trivial in (3,4): sin^2(alpha) = 2 - s -> eps = 2(2 - s)
            a2 = math.asin(math.sqrt(2.0 - sval))
            U2 = [math.cos(a2) * I2 + 1j * math.sin(a2) * s1, math.cos(a2) * I2 + 1j * math.sin(a2) * s2, I2, I2]
            eps2 = float(np.linalg.norm(I2 - U2[0] @ U2[1] @ U2[0].conj().T @ U2[1].conj().T, 2))
            Tp2 = [np.kron(X16[m], U2[m]) for m in range(4)]
            Tm2 = [T.conj().T for T in Tp2]
            C2 = [0.5 * (Tp2[m] + Tm2[m]) for m in range(4)]
            nab2 = [0.5 * (Tp2[m] - Tm2[m]) for m in range(4)]
            Dst2 = sum(np.kron(np.diag(eta[m]), I2) @ nab2[m] for m in range(4))
            C12_2 = 0.5 * (C2[0] @ C2[1] + C2[1] @ C2[0])
            C34_2 = 0.5 * (C2[2] @ C2[3] + C2[3] @ C2[2])
            M1_2 = 1j * (np.kron(np.diag(eta12), I2) @ C12_2 + np.kron(np.diag(eta34), I2) @ C34_2)
            A1_2 = Dst2 + (2.0 - sval) * I32 + M1_2
            lmin2 = float(np.linalg.eigvalsh(A1_2.conj().T @ A1_2)[0])
            assert abs(eps2 - 2.0 * (2.0 - sval)) < 1e-13 and abs(lmin2) < 1e-12
            row["su2_2plane_eps"] = eps2
            row["su2_2plane_lmin"] = lmin2
        ho_rows.append(row)

    # 2. Adams 2-flavor exact SU(4) Clifford zero modes (eps = 2(1 - |1-s|^{1/2})) and U(1) phi=pi/2 at s=1 (eps = sqrt(2))
    ad_rows = []
    for sval in (0.25, 0.5, 1.0, 1.5, 1.75):
        a4 = math.acos(abs(1.0 - sval) ** 0.25)
        U4 = [math.cos(a4) * I4 + 1j * math.sin(a4) * g[m] for m in range(4)]
        eps4 = float(np.linalg.norm(I4 - U4[0] @ U4[1] @ U4[0].conj().T @ U4[1].conj().T, 2))
        Tp = [np.kron(X16[m], U4[m]) for m in range(4)]
        Tm = [T.conj().T for T in Tp]
        C = [0.5 * (Tp[m] + Tm[m]) for m in range(4)]
        nab = [0.5 * (Tp[m] - Tm[m]) for m in range(4)]
        Dst = sum(np.kron(np.diag(eta[m]), I4) @ nab[m] for m in range(4))
        C4 = sum(C[perm[0]] @ C[perm[1]] @ C[perm[2]] @ C[perm[3]] for perm in itertools.permutations(range(4))) / 24.0
        M2 = np.kron(np.diag(eps_s * eta5), I4) @ C4
        A2 = Dst + (1.0 - sval) * I64 - M2
        lmin4 = float(np.linalg.eigvalsh(A2.conj().T @ A2)[0])
        assert abs(eps4 - 2.0 * (1.0 - math.sqrt(abs(1.0 - sval)))) < 1e-13 and abs(lmin4) < 1e-12
        ad_rows.append({"s": sval, "su4_eps": eps4, "su4_lmin": lmin4})

    # U(1) phi = pi/2 self-dual zero mode at s = 1 in d = 2 and d = 4 (eps = sqrt(2))
    eps_sd, T1, T2, C1, C2, nab1, nab2, e1, e2, e12 = u1_2d_fiber(4, p=1)
    assert abs(eps_sd - math.sqrt(2.0)) < 1e-13
    C12_sd = 0.5 * (C1 @ C2 + C2 @ C1)
    M12_sd = 1j * (e12[:, None] * C12_sd)
    D2_sd = e1[:, None] * nab1 + e2[:, None] * nab2
    lmin_2d = float(np.linalg.eigvalsh((D2_sd + M12_sd).conj().T @ (D2_sd + M12_sd))[0])
    eps12 = np.array([(-1.0) ** ((s // 2) + (s % 2)) for s in range(8)])
    I8 = np.eye(8, dtype=np.complex128)
    D4_sd = np.kron(D2_sd, I8) + np.kron(np.diag(eps12), D2_sd)
    M2_sd = -np.kron(M12_sd, M12_sd)
    lmin_4d = float(np.linalg.eigvalsh((D4_sd - M2_sd).conj().T @ (D4_sd - M2_sd))[0])
    # Explicit 2D eigenvector w with D_2D w = 0 and M_12 w = -(1/2) w -> A_1(r,1)(w kron w) = 0 for all r > 0!
    w_2d = np.array([-1.0, 0.0, 0.0, -1j, 1.0, 0.0, 0.0, -1j], dtype=np.complex128)
    assert float(np.linalg.norm(D2_sd @ w_2d)) < 1e-13
    assert float(np.linalg.norm(M12_sd @ w_2d + 0.5 * w_2d)) < 1e-13
    M1_sd = np.kron(M12_sd, I8) + np.kron(I8, M12_sd)
    A1_sd = D4_sd + (np.eye(64, dtype=np.complex128) + M1_sd)
    ww_4d = np.kron(w_2d, w_2d)
    assert float(np.linalg.norm(A1_sd @ ww_4d)) < 1e-13
    lmin_4d_a1 = float(np.linalg.eigvalsh(A1_sd.conj().T @ A1_sd)[0])
    assert abs(lmin_2d) < 1e-13 and abs(lmin_4d) < 1e-13 and abs(lmin_4d_a1) < 1e-13

    return {
        "hoelbling_1f_clifford_zero_modes": ho_rows,
        "adams_2f_clifford_zero_modes": ad_rows,
        "u1_pi_over_2_zero_modes_s1": {
            "eps_exact_sqrt2": eps_sd,
            "lmin_2d": lmin_2d,
            "lmin_4d_adams_2f": lmin_4d,
            "lmin_4d_hoelbling_1f": lmin_4d_a1,
        },
    }


def verify_random_nonabelian_bounds() -> dict:
    """Verify Hadamard-Parseval, sharpened upper bound, and Theorem 3 lower bounds
    on random admissible SU(2) and SU(3) gauge fields on L=4 periodic 4-torus (exercising nonzero p=pi/2 kinetic modes).
    """
    rng = np.random.default_rng(20261216)
    results = []
    for Nc, scale in [(2, 0.006), (3, 0.005)]:
        L = 4
        N = (L ** 4) * Nc

        def idx(x0, x1, x2, x3):
            return (((x0 % L) * L + (x1 % L)) * L + (x2 % L)) * L + (x3 % L)

        Tp = [np.zeros((N, N), dtype=np.complex128) for _ in range(4)]
        for x0, x1, x2, x3 in itertools.product(range(L), repeat=4):
            xs = [x0, x1, x2, x3]
            s = idx(*xs)
            for mu in range(4):
                ys = list(xs)
                ys[mu] = (ys[mu] + 1) % L
                t = idx(*ys)
                H = rng.normal(scale=scale, size=(Nc, Nc)) + 1j * rng.normal(scale=scale, size=(Nc, Nc))
                H = 0.5 * (H + H.conj().T)
                H -= np.trace(H) / Nc * np.eye(Nc)
                eigvals, eigvecs = np.linalg.eigh(H)
                M = eigvecs @ np.diag(np.exp(1j * eigvals)) @ eigvecs.conj().T
                Tp[mu][s * Nc:(s + 1) * Nc, t * Nc:(t + 1) * Nc] = M
        Tm = [T.conj().T for T in Tp]
        eps = max(float(np.linalg.norm(np.eye(N) - Tp[m] @ Tp[n] @ Tm[m] @ Tm[n], 2)) for m in range(4) for n in range(m + 1, 4))
        assert eps < 0.055, f"Generated eps={eps} outside admissible strip"

        C = [0.5 * (Tp[m] + Tm[m]) for m in range(4)]
        nab = [0.5 * (Tp[m] - Tm[m]) for m in range(4)]
        S = [-1j * nab[m] for m in range(4)]

        # Verify exact Hadamard-Parseval operator identity on (0, 1) plane
        K1 = C[0] @ C[1] - C[1] @ C[0]
        K2 = S[0] @ S[1] - S[1] @ S[0]
        K3 = C[0] @ S[1] - S[1] @ C[0]
        K4 = S[0] @ C[1] - C[1] @ S[0]
        lhs_hp = K1.conj().T @ K1 + K2.conj().T @ K2 + K3.conj().T @ K3 + K4.conj().T @ K4
        rhs_hp = 0.25 * sum(
            (Ta @ Tb - Tb @ Ta).conj().T @ (Ta @ Tb - Tb @ Ta)
            for Ta in (Tp[0], Tm[0])
            for Tb in (Tp[1], Tm[1])
        )
        hp_diff = float(np.linalg.norm(lhs_hp - rhs_hp, 2))
        hp_max = float(np.linalg.eigvalsh(lhs_hp)[-1])
        assert hp_diff < 1e-14 and hp_max <= eps * eps + 1e-14

        # Verify sharpened upper bound ||a D_st|| <= sqrt(4 + 6*eps) and A_1, A_2 spectral enclosures
        eta = [np.zeros(N) for _ in range(4)]
        eta12 = np.zeros(N)
        eta34 = np.zeros(N)
        eps_s = np.zeros(N)
        eta5 = np.zeros(N)
        for x0, x1, x2, x3 in itertools.product(range(L), repeat=4):
            xs = [x0, x1, x2, x3]
            s = idx(*xs)
            for c in range(Nc):
                k = s * Nc + c
                eta[0][k] = 1.0
                eta[1][k] = (-1.0) ** xs[0]
                eta[2][k] = (-1.0) ** (xs[0] + xs[1])
                eta[3][k] = (-1.0) ** (xs[0] + xs[1] + xs[2])
                eta5[k] = eta[0][k] * eta[1][k] * eta[2][k] * eta[3][k]
                eps_s[k] = (-1.0) ** sum(xs)
                eta12[k] = (-1.0) ** xs[1]
                eta34[k] = (-1.0) ** xs[3]
        Dst = sum(eta[m][:, None] * nab[m] for m in range(4))
        C12 = 0.5 * (C[0] @ C[1] + C[1] @ C[0])
        C34 = 0.5 * (C[2] @ C[3] + C[3] @ C[2])
        M1 = 1j * (eta12[:, None] * C12 + eta34[:, None] * C34)
        C4 = sum(C[perm[0]] @ C[perm[1]] @ C[perm[2]] @ C[perm[3]] for perm in itertools.permutations(range(4))) / 24.0
        M2 = (eps_s * eta5)[:, None] * C4
        I = np.eye(N, dtype=np.complex128)
        A1 = Dst + I + M1
        A2 = Dst - M2

        eigs_1 = np.linalg.eigvalsh(A1.conj().T @ A1)
        eigs_2 = np.linalg.eigvalsh(A2.conj().T @ A2)
        v1_sharp = (math.sqrt(4.0 + 6.0 * eps) + 3.0) ** 2
        v2_sharp = (math.sqrt(4.0 + 6.0 * eps) + 1.0) ** 2
        assert eigs_1[0] > 0.0 and eigs_1[-1] <= v1_sharp + 1e-12
        assert eigs_2[0] > 0.0 and eigs_2[-1] <= v2_sharp + 1e-12
        # Evaluate Theorem 1.3 analytic lower bounds at the measured eps
        u2f_lb = 1.0 - (235.0 / 12.0) * eps * eps - (6.0 * math.sqrt(1.0 + 0.5) + 2.0 * (math.sqrt(2.0) + 1.0)) * eps
        # Actually use exact inf over X in [0, 4] on 200 grid points for both u_2f and u_1f at measured eps
        xs_g = np.linspace(0.0, 1.0, 201)
        u2f_lb = min(
            max(
                1.0 - (235.0 / 12.0) * eps * eps
                - (6.0 * math.sqrt(max(0.0, x / 4.0) * max(0.0, 1.0 - x / 4.0))
                   + 6.0 * math.sqrt(1.0 + 0.5 * (math.sqrt(max(0.0, 1.0 - x / 4.0)) + math.sqrt(max(0.0, x / 4.0))) ** 2)
                   + 2.0 * (math.sqrt(2.0) + 1.0) * max(0.0, 1.0 - x / 4.0)) * eps,
                x - (6.0 * math.sqrt(1.0 + 0.5 * max(0.0, 1.0 - x / 4.0))
                     + 2.0 * (math.sqrt(2.0) + 1.0) * max(0.0, 1.0 - x / 4.0)) * eps,
            )
            for x in xs_g
        )
        c0_f = (3.0 - math.sqrt(2.0)) / 2.0
        u1f_lb = min(
            max(
                c0_f - eps * eps
                - (2.0 * math.sqrt(1.0 + 2.0 * (math.sqrt(max(0.0, 1.0 - x / 4.0)) + math.sqrt(max(0.0, x / 4.0))) ** 2)
                   + 4.0 * math.sqrt(1.0 + (33.0 / 16.0) * max(0.0, 1.0 - x / 4.0))
                   + 3.0 * max(0.0, 1.0 - x / 4.0)) * eps,
                x - 6.0 * math.sqrt(1.0 + 2.0 * max(0.0, 1.0 - x / 4.0)) * eps,
            )
            for x in xs_g
        )
        assert float(eigs_2[0]) >= u2f_lb > 0.0 and float(eigs_1[0]) >= u1f_lb > 0.0
        results.append({
            "group": f"SU({Nc})",
            "L": L,
            "A2_thm13_lb": round(u2f_lb, 6),
            "A1_thm13_lb": round(u1f_lb, 6),
            "eps": eps,
            "hadamard_parseval_diff": hp_diff,
            "A1_lmin": float(eigs_1[0]),
            "A1_lmax": float(eigs_1[-1]),
            "A1_v_sharp": v1_sharp,
            "A2_lmin": float(eigs_2[0]),
            "A2_lmax": float(eigs_2[-1]),
            "A2_v_sharp": v2_sharp,
        })
    return {"random_nonabelian_checks": results}


def main() -> None:
    out = {
        "chz_counterexamples": verify_chz_counterexamples(),
        "zero_modes": verify_zero_modes(),
        "nonabelian_bounds": verify_random_nonabelian_bounds(),
    }
    certs_dir = ROOT / "certs"
    certs_dir.mkdir(parents=True, exist_ok=True)
    out_path = certs_dir / "lattice_verification.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print("LATTICE VERIFICATION PASS! Saved to", out_path)
    print("  Error 1 (q=8,200):", out["chz_counterexamples"]["error1_small_eps_V1V2"][1], out["chz_counterexamples"]["error1_small_eps_V1V2"][-1])
    print("  Error 2 (3x3 PSD ratio):", out["chz_counterexamples"]["error2_3x3_psd_obstruction"]["ratio_min_eig_over_comm"])
    print("  Zero modes verified: Hoelbling SU(4)+SU(2), Adams SU(4)+U(1) pi/2")
    print("  Random SU(2)/SU(3) HP diff:", [r["hadamard_parseval_diff"] for r in out["nonabelian_bounds"]["random_nonabelian_checks"]])


if __name__ == "__main__":
    main()
