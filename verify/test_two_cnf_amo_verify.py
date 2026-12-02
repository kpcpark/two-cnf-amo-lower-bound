"""Pytest verification suite for TwoCnfAmo standalone pure-stdlib verifier."""

from __future__ import annotations

import ast
import json
from math import isqrt
from pathlib import Path
import sys

import pytest

VERIFY_DIR = Path(__file__).resolve().parent
if str(VERIFY_DIR) not in sys.path:
    sys.path.insert(0, str(VERIFY_DIR))

import two_cnf_amo_verify as tv

ALLOWED_CORE_STDLIB = frozenset(
    {
        "__future__",
        "collections",
        "json",
        "math",
        "pathlib",
        "re",
        "time",
        "typing",
    }
)


def _collect_import_roots(py_path: Path) -> set[str]:
    tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
    roots: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                roots.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            if node.level == 0 and node.module:
                roots.add(node.module.split(".")[0])
    return roots


def test_pure_stdlib_verifier_and_runner() -> None:
    core_roots = _collect_import_roots(VERIFY_DIR / "two_cnf_amo_verify.py")
    assert core_roots.issubset(ALLOWED_CORE_STDLIB), core_roots - ALLOWED_CORE_STDLIB
    runner_roots = _collect_import_roots(VERIFY_DIR / "run_verify.py")
    assert runner_roots.issubset(ALLOWED_CORE_STDLIB | {"sys", "two_cnf_amo_verify"})


def test_primary_source_scope_and_schaefer_attribution() -> None:
    scope = tv.PRIMARY_SOURCE_SCOPE
    assert "2603.28954v2" in scope["primary_paper"]
    assert "SAT 2026" in scope["primary_paper"]
    assert "Input-PC" in scope["propagation_completeness_convention"]
    assert "Full-PC" in scope["propagation_completeness_convention"]
    assert len(scope["companion_literature"]) == 3
    assert any("Schaefer (STOC 1978)" in item for item in scope["companion_literature"])
    assert any(
        all(tok in item for tok in ("Def. 2.4", "Thm 2.8(1)", "Prop. 6.9", "Thm 6.10(1)", "Question 7.1"))
        for item in scope["companion_literature"]
    )
    assert len(scope["resolved_claims"]) == 4
    assert len(scope["open_boundaries"]) == 3
    assert "T. J. Schaefer, STOC 1978" in scope["resolved_claims"][3]
    assert "NOT a novel theorem" in scope["resolved_claims"][3]
    assert "KPS Theorem 2" in scope["open_boundaries"][1]


@pytest.mark.parametrize(
    ("n", "expected_h"),
    [
        (1, 3),
        (2, 5),
        (3, 6),
        (4, 7),
        (5, 8),
        (6, 9),
        (7, 10),
        (8, 10),
        (9, 11),
        (16, 15),
        (100, 39),
    ],
)
def test_pot_h_exact_values_and_quadratic_bound(n: int, expected_h: int) -> None:
    h = tv.pot_h(n)
    assert h == expected_h
    assert 16 * n < (h + 3) ** 2
    assert (h - 1) ** 2 <= 16 * n


def test_ceil_root6_and_closed_form_bounds() -> None:
    assert tv.ceil_root6(0) == 0
    assert tv.ceil_root6(1) == 1
    assert tv.ceil_root6(64) == 2
    assert tv.ceil_root6(65) == 3
    assert tv.ceil_root6(13**6) == 13
    assert tv.ceil_root6(tv.LEAN_TAIL_N0) == 14
    assert tv.LEAN_TAIL_N0 == 4_826_810
    assert tv.SHARP_N0_LEAN_AMOI == 417_962
    assert tv.SHARP_N0_CEIL_AMOI == 446_892
    for n in (417_962, 446_892, tv.LEAN_TAIL_N0, 10**9):
        p2_lb = 2 * n + tv.pot_h(n) - 9
        assert tv.meA_lean_clause_ub(n) < p2_lb
        assert p2_lb <= tv.cpe2_clause_ub(n)
        assert tv.check_meA_asymptotic_ub_exact(n)
    assert tv.meA_lean_clause_ub(417_961) >= 2 * 417_961 + tv.pot_h(417_961) - 9
    assert tv.meA_ceil_amoi_clause_ub(446_891) >= 2 * 446_891 + tv.pot_h(446_891) - 9
    assert tv.meA_ceil_amoi_clause_ub(446_892) < 2 * 446_892 + tv.pot_h(446_892) - 9


def test_section1_potential_and_dp() -> None:
    res = tv.verify_potential_and_dp()
    assert res["passed"] is True
    assert res["max_abs_error"] == "0"
    assert res["pot_h_checked_up_to"] == 100_000
    assert res["all_d_checked_up_to"] == 5_000
    assert res["dp_checked_up_to"] == 2_000
    assert res["dp_minus_pot_h_minus_9_range"] == [0, 1]


def test_section2_small_n_and_seven_2cnf_families() -> None:
    res = tv.verify_small_n_and_encoding_families()
    assert res["passed"] is True
    assert res["max_abs_error"] == "0"
    assert res["exact_P2_1_to_4"] == {1: 0, 2: 1, 3: 3, 4: 6}
    assert res["families_tested"] == 7
    assert res["truth_table_exhaustive_n_le_8_verified"] == 56
    assert res["concrete_encodings_verified_n_1_to_64"] == 448
    assert res["cpe2_all_false_sat_verified"] == 64


def test_section3_meA_input_pc_non_full_pc_and_ksv_thresholds() -> None:
    res = tv.verify_meA_separation_and_input_pc()
    assert res["passed"] is True
    assert res["max_abs_error"] == "0"
    assert res["amoi1_checked_q"] == 200
    assert res["concrete_meA_instances_verified"] == 23
    assert res["dpll_exhaustive_truth_tables_verified"] == 8
    assert res["verbatim_input_pc_partial_states_verified"] == sum(3**n for n in range(1, 6))
    assert res["non_full_pc_aux_witness_verified"] is True
    assert res["sharp_N0_lean_amoi"] == 417_962
    assert res["sharp_N0_ceil_amoi"] == 446_892
    assert res["lean_zero_lookup_tail_N0"] == 4_826_810
    assert res["spot_checks"]["417962"]["strict_gap"] == 1
    assert res["spot_checks"]["4826810"]["strict_gap"] == 933


def test_section4_schaefer_majority_barrier() -> None:
    res = tv.verify_schaefer_majority_barrier()
    assert res["passed"] is True
    assert res["max_abs_error"] == "0"
    assert res["boolean_clause_tuples_checked"] == 64
    assert res["atMostK_witness_pairs_checked"] == 55


def test_section5_adversarial_reductions_steps1_to_5() -> None:
    res = tv.verify_adversarial_reductions_steps1_to_5()
    assert res["passed"] is True
    assert res["max_abs_error"] == "0"
    assert res["steps1_to_3_cases_verified"] == 24
    assert set(res["steps1_to_3_breakdown"].keys()) == {"1a", "1c", "2a", "2c", "3a", "3b"}
    assert res["steps4_to_5_regular_instances_verified"] == 34
    assert res["step3a_dag_checks"] == 34
    assert res["step3b_dp_aux_checks"] > 0
    assert res["source_deletions_verified"] == 291
    assert res["step5_Iv_checks"] == 34
    assert res["max_psi_dag_depth"] >= 1


def test_section6_lean_static_audit_and_full_json_roundtrip() -> None:
    lean = tv.audit_standalone_lean_sources()
    assert lean["passed"] is True, lean["violations"]
    assert lean["total_lines"] == 3_683
    assert lean["total_bare_src_thms"] == 124
    assert lean["total_attr_src_thms"] == 132
    assert lean["audited_axioms_count"] == 43

    summary = tv.run_all_two_cnf_amo_verifications()
    assert summary["passed"] is True
    assert summary["max_abs_error"] == "0"
    assert len(summary["sections"]) == 6
    decoded = json.loads(json.dumps(summary))
    assert decoded["passed"] is True
    assert decoded["max_abs_error"] == "0"
    assert isqrt(tv.LEAN_TAIL_N0 - 1) ** 2 == tv.LEAN_TAIL_N0 - 1
