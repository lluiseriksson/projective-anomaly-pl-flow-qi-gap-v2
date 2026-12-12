"""Exact zero-float pytest suite for ARR-2026-1FKXRMCZSH9NHSY7 (v2)."""
from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_audit() -> None:
    paths = [
        ROOT / "src" / "verify_zero_float.py",
        Path(__file__).resolve(),
    ]
    res = vzf.ast_zero_float_audit(paths)
    assert res["passed"] is True
    assert res["float_literals"] == 0
    assert res["float_calls"] == 0
    assert res["forbidden_imports"] == 0


def test_suite1_projective_anomaly_and_pf_tension() -> None:
    res = vzf.verify_suite1_projective_anomaly_algebra()
    assert res["passed"] is True
    assert len(res["wielandt_wintner_dims"]) == 5
    assert len(res["zd_clock_shift"]) == 5
    assert res["z2_pythagorean_link"]["comm_HX_frob_sq"] == "128"
    assert res["z2_pythagorean_link"]["comm_HZ_frob_sq"] == "72"
    assert res["toric_code_16state_degeneracy"] == 4


def test_suite2_gradient_flow_pl_and_hodge_obstructions() -> None:
    res = vzf.verify_suite2_gradient_flow_pl_geometry()
    assert res["passed"] is True
    assert res["c4_hodge_condition_number"] == "2"
    assert res["torus_2x2_betti1_harmonic_modes"] == 2
    assert len(res["quartic_pl_violations"]) == 4


def test_suite3_quantum_info_pinsker_and_mi_gap_decoupling() -> None:
    res = vzf.verify_suite3_quantum_info_gap_decoupling()
    assert res["passed"] is True
    assert res["pinsker_scalar_f3_exact"] == "4*(x - 1)/x**2"
    assert res["rational_dp_example"]["tv_before"] == "1/6"
    assert res["rational_dp_example"]["tv_after"] == "1/12"
    assert res["counterexample_C_tripartite_cmi"] == "0"


def test_end_to_end_summary_generation() -> None:
    vzf.main()
    summary_path = ROOT / "data" / "verification_summary.json"
    assert summary_path.is_file()
    txt = summary_path.read_text(encoding="utf-8")
    assert "ARR-2026-1FKXRMCZSH9NHSY7" in txt
    assert '"all_suites_passed": true' in txt
