"""Standalone pure-stdlib verification runner for TwoCnfAmo.

Executes all 6 deterministic verification sections in `two_cnf_amo_verify.py`
using only the Python 3.10+ standard library (zero external packages required),
exiting non-zero if any check fails.
"""

from __future__ import annotations

import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

import two_cnf_amo_verify as tv


def main() -> int:
    summary = tv.run_all_two_cnf_amo_verifications()
    s1 = summary["sections"]["section1_potential_and_dp"]
    s2 = summary["sections"]["section2_small_n_and_families"]
    s3 = summary["sections"]["section3_meA_separation_and_input_pc"]
    s4 = summary["sections"]["section4_schaefer_majority_barrier"]
    s5 = summary["sections"]["section5_adversarial_reductions_steps1_to_5"]
    s6 = summary["sections"]["section6_lean_static_audit"]
    print(
        json.dumps(
            {
                "passed": summary["passed"],
                "max_abs_error": summary["max_abs_error"],
                "runtime_sec": summary["runtime_sec"],
                "section_passed": {k: v["passed"] for k, v in summary["sections"].items()},
                "counts": {
                    "pot_h_checked_up_to": s1["pot_h_checked_up_to"],
                    "dp_checked_up_to": s1["dp_checked_up_to"],
                    "dp_minus_pot_h_minus_9_range": s1["dp_minus_pot_h_minus_9_range"],
                    "exact_P2_1_to_4": s2["exact_P2_1_to_4"],
                    "concrete_2cnf_encodings_n_1_to_64": s2["concrete_encodings_verified_n_1_to_64"],
                    "cpe2_all_false_sat_verified": s2["cpe2_all_false_sat_verified"],
                    "meA_instances_verified": s3["concrete_meA_instances_verified"],
                    "verbatim_input_pc_partial_states": s3["verbatim_input_pc_partial_states_verified"],
                    "non_full_pc_aux_witness_verified": s3["non_full_pc_aux_witness_verified"],
                    "sharp_N0_lean_amoi": s3["sharp_N0_lean_amoi"],
                    "sharp_N0_ceil_amoi": s3["sharp_N0_ceil_amoi"],
                    "lean_zero_lookup_tail_N0": s3["lean_zero_lookup_tail_N0"],
                    "schaefer_clause_tuples_and_pairs": [
                        s4["boolean_clause_tuples_checked"],
                        s4["atMostK_witness_pairs_checked"],
                    ],
                    "adversarial_steps1_to_3_cases": s5["steps1_to_3_cases_verified"],
                    "regular_instances_verified": s5["steps4_to_5_regular_instances_verified"],
                    "step3a_dag_checks": s5["step3a_dag_checks"],
                    "step3b_dp_aux_checks": s5["step3b_dp_aux_checks"],
                    "source_deletions_verified": s5["source_deletions_verified"],
                    "step5_Iv_checks": s5["step5_Iv_checks"],
                    "standalone_lean_lines": s6["total_lines"],
                    "standalone_lean_attr_src_thms": s6["total_attr_src_thms"],
                    "audited_axioms_count": s6["audited_axioms_count"],
                },
            },
            indent=2,
        )
    )
    if not (summary["passed"] and summary["max_abs_error"] == "0"):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
