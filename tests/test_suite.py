"""Strict pytest -W error regression suite for M4 Paper #15."""

import ast
from fractions import Fraction
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

import exact_certificates as ec


def test_ast_zero_float_exact_certificates():
    """Verify AST=(0,0,0): zero float literals, zero float() calls, zero float-module imports."""
    src_path = ROOT / "src" / "exact_certificates.py"
    tree = ast.parse(src_path.read_text(encoding="utf-8"), filename=str(src_path))
    float_literals = 0
    float_calls = 0
    float_imports = 0
    forbidden_modules = {"numpy", "scipy", "mpmath", "cmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_modules:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_modules:
                float_imports += 1
    assert (float_literals, float_calls, float_imports) == (0, 0, 0)


def test_exact_certificates_schema_and_values():
    ec.main()
    data = json.loads((ROOT / "certs" / "exact_certificates.json").read_text(encoding="utf-8"))
    # S_d inversion moments
    assert data["sd_inversion_and_telescoping_moments"]["2"]["sigma_d_sq"] == "1/4"
    assert data["sd_inversion_and_telescoping_moments"]["4"]["sigma_d_sq"] == "67/12"
    assert data["sd_inversion_and_telescoping_moments"]["4"]["Q_d_total"] == "235/12"
    assert data["sd_inversion_and_telescoping_moments"]["6"]["sigma_d_sq"] == "95/3"
    # Adams 4D threshold beats CHZ 1/27 by > 1.71x
    assert data["adams_4d_r1_s1_cert"]["min_margin_positive"] is True
    assert Fraction(data["adams_4d_r1_s1_cert"]["improvement_ratio_over_chz"]) > Fraction(171, 100)
    # Adams 2D and Hoelbling 4D
    assert data["adams_2d_r1_s1_cert"]["min_margin_positive"] is True
    assert data["hoelbling_4d_r1_s1_cert"]["min_margin_positive"] is True
    assert Fraction(data["hoelbling_4d_r1_s1_cert"]["improvement_ratio_over_patched_chz"]) > Fraction(138, 100)
    # CHZ Eq. (3.48) violation by factor 3
    v348 = data["chz_exact_counterexamples"]["chz_eq348_free_field_violation"]
    assert v348["actual_lhs"] == "-3" and v348["chz_claimed_rhs"] == "-1"


def test_interval_audit_artifact():
    p = ROOT / "certs" / "interval_audit.json"
    assert p.is_file()
    data = json.loads(p.read_text(encoding="utf-8"))
    assert data["precision_dps"] == 85
    assert float(data["adams_2f_by_dimension_r1_s1"]["4"]["eps_threshold_lower"]) > 0.0635
    assert float(data["adams_2f_by_dimension_r1_s1"]["2"]["eps_threshold_lower"]) > 0.41
    assert float(data["hoelbling_1f_4d_r1_s1_poly1"]["eps_threshold_lower"]) > 0.0577
    # Exact cross-block consistency at (r=1, s=1) (uniform steps=600)
    ad_11 = [r for r in data["adams_2f_4d_rs_table"] if r["r"] == 1.0 and r["s"] == 1.0][0]
    assert ad_11["eps_certified_gap_free"] == data["adams_2f_by_dimension_r1_s1"]["4"]["eps_threshold_lower"]
    ho_11 = [r for r in data["hoelbling_1f_4d_rs_table"] if r["r"] == 1.0 and r["s"] == 1.0][0]
    assert ho_11["eps_poly1"] == data["hoelbling_1f_4d_r1_s1_poly1"]["eps_threshold_lower"]
    # Universal r > 1 with |1-s| >= 1/r strictly positive thresholds (Young s-shift)
    for rf, sf in [(1.5, 0.25), (2.0, 0.5)]:
        ad_row = [r for r in data["adams_2f_4d_rs_table"] if r["r"] == rf and r["s"] == sf][0]
        ho_row = [r for r in data["hoelbling_1f_4d_rs_table"] if r["r"] == rf and r["s"] == sf][0]
        assert float(ad_row["eps_certified_gap_free"]) > 0.0
        assert float(ho_row["eps_best_gap_free"]) > 0.0
    for blk in data["combes_thomas_vs_legendre_locality"]:
        for row in blk["rows"]:
            assert float(row["ratio_CT_over_CHZ_Leg"]) > 1.40
            assert float(row["ratio_CT_over_sharp_Leg"]) > 1.02


def test_lattice_verification_artifact():
    p = ROOT / "certs" / "lattice_verification.json"
    assert p.is_file()
    data = json.loads(p.read_text(encoding="utf-8"))
    # Error 1: negative eigenvalues across all q = 6..200
    for row in data["chz_counterexamples"]["error1_small_eps_V1V2"]:
        assert row["min_eig_half_V1V2"] < -1e-6
    assert data["chz_counterexamples"]["error1_torus_4d_flux200002"]["min_eig_V4_sym"] < -0.06
    # Error 2: negative anticommutator and 3x3 obstruction < -1.05
    assert data["chz_counterexamples"]["error2_torus_4d_anticommutator"]["min_eig_anti_I_M12_I_M34"] < -0.09
    assert data["chz_counterexamples"]["error2_3x3_psd_obstruction"]["ratio_min_eig_over_comm"] < -1.05
    # Zero modes
    for row in data["zero_modes"]["hoelbling_1f_clifford_zero_modes"]:
        assert abs(row["su4_lmin"]) < 1e-12
    for row in data["zero_modes"]["adams_2f_clifford_zero_modes"]:
        assert abs(row["su4_lmin"]) < 1e-12
    assert abs(data["zero_modes"]["u1_pi_over_2_zero_modes_s1"]["lmin_4d_adams_2f"]) < 1e-12
    assert abs(data["zero_modes"]["u1_pi_over_2_zero_modes_s1"]["lmin_4d_hoelbling_1f"]) < 1e-12
    # Non-Abelian SU(2) and SU(3) checks
    for row in data["nonabelian_bounds"]["random_nonabelian_checks"]:
        assert row["hadamard_parseval_diff"] < 1e-13
        assert row["A1_lmin"] > 0 and row["A1_lmax"] <= row["A1_v_sharp"]
        assert row["A2_lmin"] > 0 and row["A2_lmax"] > 4.0 and row["A2_lmax"] <= row["A2_v_sharp"]
