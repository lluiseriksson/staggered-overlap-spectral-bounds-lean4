"""Exact zero-float rational certificates for M4 Paper #15 (AST=(0,0,0)).

Strictly forbidden in this module: floating-point literals, float() calls,
and floating-point library imports (numpy, scipy, mpmath, cmath, decimal).
All identities and inequalities are verified in exact arbitrary-precision
integers and rationals (fractions.Fraction).
"""

from fractions import Fraction
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def exact_sd_inversion_second_moment(d: int) -> Fraction:
    """Exact half mean-squared inversion number sigma_d^2 = (1/2) E_{S_d}[inv^2].

    Closed form: sigma_d^2 = d(d-1)(9 d^2 - 5 d + 10) / 288.
    Cross-checked by exact Mahonian polynomial recursion up to d = 8.
    """
    closed = Fraction(d * (d - 1) * (9 * d * d - 5 * d + 10), 288)
    # Exact Mahonian distribution via DP: poly[k] = #{pi in S_m : inv(pi) = k}
    poly = [1]
    for m in range(1, d + 1):
        nxt = [0] * (len(poly) + m - 1)
        for i, cnt in enumerate(poly):
            for j in range(m):
                nxt[i + j] += cnt
        poly = nxt
    total = sum(poly)
    assert total == math.factorial(d)
    sum_inv_sq = sum(k * k * cnt for k, cnt in enumerate(poly))
    exact_dp = Fraction(sum_inv_sq, 2 * total)
    assert exact_dp == closed
    return closed


def exact_telescoping_quadratic_coeff(d: int) -> Fraction:
    """Exact total quadratic-in-eps coefficient Q_d in X + C^2 lower bound.

    Q_d = sigma_d^2 + sum_{m=0}^{d-1} m^2 = sigma_d^2 + (d-1)d(2d-1)/6.
    """
    sig2 = exact_sd_inversion_second_moment(d)
    telesc = Fraction((d - 1) * d * (2 * d - 1), 6)
    return sig2 + telesc


def verify_sqrt_upper(val: Fraction, bound: Fraction) -> bool:
    """Exact rational verification that sqrt(val) <= bound (for val >= 0, bound >= 0)."""
    assert val >= 0 and bound >= 0
    return val <= bound * bound


def verify_sqrt_lower(val: Fraction, bound: Fraction) -> bool:
    """Exact rational verification that sqrt(val) >= bound (for val >= 0, bound >= 0)."""
    assert val >= 0 and bound >= 0
    return val >= bound * bound


def cert_adams_4d_r1_s1(eps: Fraction) -> dict:
    """Exact rational certificate that 4D Adams 2-flavor A_2(1,1)^H A_2(1,1) > 0 at eps.

    For every X in [0, 4], we partition [0, 4] into subintervals [X_lo, X_hi]
    and prove strictly positive lower bound using only exact rational arithmetic:
      - On each interval [X_lo, X_hi]:
        u_hi >= sqrt(X_hi)/2,  u_lo <= sqrt(X_lo)/2
        c_hi >= sqrt(1 - X_lo/4),  c_lo <= sqrt(1 - X_hi/4)
      - Bound 1 (coupled telescoping SOS + Hadamard-Parseval):
        V_1 >= 1 - 3*c_hi*eps*sqrt_X_hi - (235/12)*eps^2
               - 6*eps*(sqrt_term_1 + ((sqrt2_hi + 1)/3)*c_hi^2)
      - Bound 2 (trivial kinetic bound):
        V_2 >= X_lo - 6*eps*(sqrt_term_2 + ((sqrt2_hi + 1)/3)*c_hi^2)
    """
    # Exact rational upper bound on sqrt(2): 14142136/10000000
    sqrt2_hi = Fraction(14142136, 10000000)
    assert verify_sqrt_upper(Fraction(2), sqrt2_hi)
    q4 = exact_telescoping_quadratic_coeff(4)
    assert q4 == Fraction(235, 12)

    # Check on a finite rational partition of [0, 4] using 200 intervals on [0, 1] + [1, 4]
    # Note: on [1, 4], V_2 >= 1 - 6*eps*(sqrt(1 + 3/8) + ((sqrt2_hi+1)/3)*(3/4)) > 0 directly!
    def rat_sqrt_hi(x: Fraction) -> Fraction:
        if x == 0:
            return Fraction(0)
        # Compute integer upper bound at scale 10^10
        scale = 10 ** 10
        scaled = (x.numerator * scale * scale + x.denominator - 1) // x.denominator
        r = math.isqrt(scaled)
        if r * r < scaled:
            r += 1
        res = Fraction(r, scale)
        assert verify_sqrt_upper(x, res)
        return res

    min_margin = Fraction(10)
    steps = 1000
    # Partition [0, 1] into 1000 intervals of width 1/1000, plus [1, 4] as 1 interval
    intervals = [(Fraction(k, steps), Fraction(k + 1, steps)) for k in range(steps)]
    intervals.append((Fraction(1), Fraction(4)))

    for x_lo, x_hi in intervals:
        u_hi = rat_sqrt_hi(x_hi) / 2
        c_hi = rat_sqrt_hi(max(Fraction(0), Fraction(1) - x_lo / 4))
        sx_hi = rat_sqrt_hi(x_hi)
        # On [x_lo, x_hi], (c + u)^2 = 1 + 2*sqrt((X/4)*(1 - X/4)).
        # Upper bound on (c + u) / 2: (c_hi + u_hi) / 2, and ALWAYS <= 1/sqrt(2) so 2*((c+u)/2)^2 <= 1!
        cu_half_hi = min(Fraction(1), (c_hi + u_hi) / 2)
        t1_sq = min(Fraction(2), Fraction(1) + 2 * cu_half_hi * cu_half_hi)
        t1_hi = rat_sqrt_hi(t1_sq)
        t2_hi = rat_sqrt_hi(Fraction(1) + Fraction(1, 2) * c_hi * c_hi)
        j23_hi = ((sqrt2_hi + 1) / 3) * c_hi * c_hi

        v1 = Fraction(1) - 3 * c_hi * eps * sx_hi - q4 * eps * eps - 6 * eps * (t1_hi + j23_hi)
        v2 = x_lo - 6 * eps * (t2_hi + j23_hi)
        m = max(v1, v2)
        assert m > 0, f"Adams 4D cert failed on [{x_lo}, {x_hi}]: v1={v1}, v2={v2}"
        if m < min_margin:
            min_margin = m

    return {
        "eps_certified": str(eps),
        "chz_broken_threshold": "1/27",
        "improvement_ratio_over_chz": str(eps * 27),
        "plaquette_action_ratio_over_chz": str((eps * 27) ** 2),
        "intervals_checked": len(intervals),
        "min_margin_exact_rational_gt_0": str(min_margin),
        "min_margin_positive": min_margin > 0,
    }


def cert_adams_2d_r1_s1(eps: Fraction) -> dict:
    """Exact rational certificate for 2D Adams/Hoelbling A_{2D}(1,1)^H A_{2D}(1,1) > 0 at eps.

    In d = 2, there is 1 plane (1,2):
      - Q_2 = 1/2 (from -(1/4)|[C1,C2]|^2 - (1/2)|[S1,C2]|^2 - (1/2)|[C1,S2]|^2 >= -(1/2) eps^2)
      - Coupled Hadamard-Parseval on the single plane (1,2):
        V_1 >= 1 - (1/2)*eps^2 - eps*sqrt(1 + (c_1 + u_1)^2 + (c_2 + u_2)^2)
            >= 1 - (1/2)*eps^2 - eps*sqrt(1 + 2*(c + u)^2)
      - Trivial bound: V_2 >= X - eps*sqrt(1 + 2*c^2)
    where u = sqrt(X/2), c = sqrt(1 - X/2).
    """
    def rat_sqrt_hi(x: Fraction) -> Fraction:
        if x == 0:
            return Fraction(0)
        scale = 10 ** 10
        scaled = (x.numerator * scale * scale + x.denominator - 1) // x.denominator
        r = math.isqrt(scaled)
        if r * r < scaled:
            r += 1
        res = Fraction(r, scale)
        assert verify_sqrt_upper(x, res)
        return res

    min_margin = Fraction(10)
    steps = 200
    intervals = [(Fraction(k, steps), Fraction(k + 1, steps)) for k in range(steps)]
    intervals.append((Fraction(1), Fraction(2)))

    for x_lo, x_hi in intervals:
        u_hi = rat_sqrt_hi(x_hi / 2)
        c_hi = rat_sqrt_hi(max(Fraction(0), Fraction(1) - x_lo / 2))
        t1_sq = min(Fraction(5), Fraction(1) + 2 * (c_hi + u_hi) * (c_hi + u_hi))
        t1_hi = rat_sqrt_hi(t1_sq)
        t2_hi = rat_sqrt_hi(Fraction(1) + 2 * c_hi * c_hi)
        v1 = Fraction(1) - Fraction(1, 2) * eps * eps - eps * t1_hi
        v2 = x_lo - eps * t2_hi
        m = max(v1, v2)
        assert m > 0, f"Adams 2D cert failed on [{x_lo}, {x_hi}]"
        if m < min_margin:
            min_margin = m

    return {
        "eps_certified": str(eps),
        "intervals_checked": len(intervals),
        "min_margin_positive": min_margin > 0,
    }


def cert_hoelbling_4d_r1_s1(eps: Fraction) -> dict:
    """Exact rational certificate that 4D Hoelbling 1-flavor A_1(1,1)^H A_1(1,1) > 0 at eps.

    Uses the symmetric degree-1 polynomial square-root identity:
      (I - A^2) + (I - B^2) + (I + A + B)^2
        = I + (1/2)(X Y X + Y X Y) + (1/4)[A - B, [A, B]] + (1/4)({Delta_A, Y} + {Delta_B, X})
    with exact AM-GM floor c_0 = (3 - sqrt(2))/2 > 7928932/10000000,
    coupled diagonal Hadamard-Parseval on (1,2),(3,4), and c-tight cross HP on the 4 cross planes.
    """
    sqrt2_hi = Fraction(14142136, 10000000)
    assert verify_sqrt_upper(Fraction(2), sqrt2_hi)
    c0_lo = (Fraction(3) - sqrt2_hi) / 2
    assert c0_lo > Fraction(792893, 1000000)

    def rat_sqrt_hi(x: Fraction) -> Fraction:
        if x == 0:
            return Fraction(0)
        scale = 10 ** 10
        scaled = (x.numerator * scale * scale + x.denominator - 1) // x.denominator
        r = math.isqrt(scaled)
        if r * r < scaled:
            r += 1
        res = Fraction(r, scale)
        assert verify_sqrt_upper(x, res)
        return res

    min_margin = Fraction(10)
    steps = 1000
    intervals = [(Fraction(k, steps), Fraction(k + 1, steps)) for k in range(steps)]
    intervals.append((Fraction(1), Fraction(4)))

    for x_lo, x_hi in intervals:
        u_hi = rat_sqrt_hi(x_hi) / 2
        c_hi = rat_sqrt_hi(max(Fraction(0), Fraction(1) - x_lo / 4))
        diag_sq = min(Fraction(5), Fraction(1) + 2 * (c_hi + u_hi) * (c_hi + u_hi))
        diag_hi = rat_sqrt_hi(diag_sq)
        cross_sq = Fraction(1) + Fraction(33, 16) * c_hi * c_hi
        cross_hi = rat_sqrt_hi(cross_sq)
        triv_hi = rat_sqrt_hi(Fraction(1) + 2 * c_hi * c_hi)

        v1 = c0_lo - eps * eps - eps * (2 * diag_hi + 4 * cross_hi + 3 * c_hi * c_hi)
        v2 = x_lo - 6 * eps * triv_hi
        m = max(v1, v2)
        assert m > 0, f"Hoelbling 4D cert failed on [{x_lo}, {x_hi}]: v1={v1}, v2={v2}"
        if m < min_margin:
            min_margin = m

    return {
        "eps_certified": str(eps),
        "chz_patched_naive_threshold": "1/24",
        "improvement_ratio_over_patched_chz": str(eps * 24),
        "plaquette_action_ratio_over_patched_chz": str((eps * 24) ** 2),
        "c0_exact_lower_bound": str(c0_lo),
        "intervals_checked": len(intervals),
        "min_margin_positive": min_margin > 0,
    }


def cert_chz_counterexamples_exact() -> dict:
    """Exact rational counterexamples to CHZ (2022) Eqs. (3.48) and (3.54)-(3.56),
    plus exact rational Clifford plaquette norm identity.
    """
    # 1. CHZ Eq. (3.48): claims 2 r^2 (1 - s) (1 + M^(1)) >= -2 r^2 |1 - s|.
    # At r = 1, s = 3/2, on the free-field M^(1) = +2 taste (so 1 + M^(1) = 3):
    r = Fraction(1)
    s = Fraction(3, 2)
    m1_val = Fraction(2)
    lhs = 2 * r * r * (1 - s) * (1 + m1_val)
    rhs_claimed = -2 * r * r * abs(1 - s)
    assert lhs == Fraction(-3) and rhs_claimed == Fraction(-1) and lhs < rhs_claimed

    # 2. CHZ Eq. (3.54)-(3.56) missing sum over mu in {1,2,3,4}:
    # For M12 = i eta12 C12: mu=1 -> 1, mu=2 -> 1, mu=3 -> 2, mu=4 -> 2 (sum = 6, CHZ claimed 2)
    # For M34 = i eta34 C34: mu=1 -> 2, mu=2 -> 2, mu=3 -> 1, mu=4 -> 1 (sum = 6, CHZ claimed 2)
    m12_per_mu = [1, 1, 2, 2]
    m34_per_mu = [2, 2, 1, 1]
    assert sum(m12_per_mu) == 6 and sum(m34_per_mu) == 6
    assert sum(m12_per_mu) + sum(m34_per_mu) == 12

    # 3. Exact rational Clifford plaquette identity for t = sin^2(alpha) in [0, 1]:
    # Re(lambda) = 1 - 2 t^2, Im(lambda)^2 = 4 t^2 (1 - t)(1 + t) = 4 t^2 (1 - t^2)
    # |lambda|^2 = (1 - 2 t^2)^2 + 4 t^2 (1 - t^2) = 1
    # |1 - lambda|^2 = (2 t^2)^2 + 4 t^2 (1 - t^2) = 4 t^2  =>  ||I - P|| = 2 t = 2 sin^2(alpha).
    clifford_samples = []
    for num in range(0, 11):
        t = Fraction(num, 10)
        re_lam = 1 - 2 * t * t
        im_sq = 4 * t * t * (1 - t) * (1 + t)
        assert re_lam * re_lam + im_sq == 1
        dist_sq = (1 - re_lam) ** 2 + im_sq
        assert dist_sq == 4 * t * t
        clifford_samples.append({"sin2_alpha": str(t), "plaquette_norm_exact": str(2 * t)})

    return {
        "chz_eq348_free_field_violation": {
            "r": str(r),
            "s": str(s),
            "M1_eigenvalue": str(m1_val),
            "actual_lhs": str(lhs),
            "chz_claimed_rhs": str(rhs_claimed),
            "violation_factor": str(lhs / rhs_claimed),
        },
        "chz_eq354_missing_mu_sum": {
            "M12_per_mu": m12_per_mu,
            "M34_per_mu": m34_per_mu,
            "true_triangle_total": 12,
            "chz_claimed_total": 4,
            "missing_factor": 3,
        },
        "clifford_plaquette_norm_identity": clifford_samples,
    }


def main() -> None:
    sd_moments = {
        str(d): {
            "sigma_d_sq": str(exact_sd_inversion_second_moment(d)),
            "telescoping_sum_m_sq": str(Fraction((d - 1) * d * (2 * d - 1), 6)),
            "Q_d_total": str(exact_telescoping_quadratic_coeff(d)),
        }
        for d in (2, 4, 6, 8)
    }
    sd_moments["2"]["Q_2_sharpened_d2_used_in_thm"] = "1/2"

    adams_4d = cert_adams_4d_r1_s1(Fraction(635, 10000))
    # Also certify d=4, r=1, s in {1/2, 3/2} at eps = 484/10000: u_{2f}(4,1,1; 484/10000) > 1/4 => (sqrt(u) - 1/2)^2 > 0
    adams_4d_s05 = cert_adams_4d_r1_s1(Fraction(484, 10000))
    assert Fraction(adams_4d_s05["min_margin_exact_rational_gt_0"]) > Fraction(1, 4)
    adams_4d_s05["s_half_margin_above_quarter"] = str(Fraction(adams_4d_s05["min_margin_exact_rational_gt_0"]) - Fraction(1, 4))
    adams_4d_s05["chz_broken_s_half"] = "1/108"
    adams_4d_s05["improvement_ratio_over_chz_s_half"] = str(Fraction(484, 10000) * 108)
    adams_2d = cert_adams_2d_r1_s1(Fraction(41, 100))
    hoelbling_4d = cert_hoelbling_4d_r1_s1(Fraction(577, 10000))
    chz_ex = cert_chz_counterexamples_exact()

    out = {
        "ast_policy": "AST=(0,0,0) zero-float exact rational",
        "sd_inversion_and_telescoping_moments": sd_moments,
        "adams_4d_r1_s1_cert": adams_4d,
        "adams_4d_r1_s05_cert": adams_4d_s05,
        "adams_2d_r1_s1_cert": adams_2d,
        "hoelbling_4d_r1_s1_cert": hoelbling_4d,
        "chz_exact_counterexamples": chz_ex,
    }

    certs_dir = ROOT / "certs"
    certs_dir.mkdir(parents=True, exist_ok=True)
    out_path = certs_dir / "exact_certificates.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")

    print("EXACT CERTIFICATES PASS! Saved to", out_path)
    print("  S_d moments (d=2,4,6):", {k: sd_moments[k]["Q_d_total"] for k in ("2", "4", "6")})
    print("  Adams 4D r=1,s=1 cert:", adams_4d["eps_certified"], "ratio over CHZ 1/27:", adams_4d["improvement_ratio_over_chz"])
    print("  Adams 2D r=1,s=1 cert:", adams_2d["eps_certified"])
    print("  Hoelbling 4D r=1,s=1 cert:", hoelbling_4d["eps_certified"], "ratio over patched CHZ 1/24:", hoelbling_4d["improvement_ratio_over_patched_chz"])


if __name__ == "__main__":
    main()
