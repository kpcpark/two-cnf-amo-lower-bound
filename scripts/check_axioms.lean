import TwoCnfAmo

/-!
Axiom audit script for `TwoCnfAmo`.
Verifies that all 43 principal theorems across the 4 implementation modules and
the barrel summary depend exclusively on the standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero custom axioms.
-/

-- TwoCnfAmo.Model (11)
#print axioms TwoCnfAmo.isAmoEnc_to_isGenPEnc
#print axioms TwoCnfAmo.cnf2_to_formula2
#print axioms TwoCnfAmo.P2_le_cnf
#print axioms TwoCnfAmo.two_sat_complete
#print axioms TwoCnfAmo.minimal_no_taut
#print axioms TwoCnfAmo.minimal_no_forced
#print axioms TwoCnfAmo.minimal_no_unit
#print axioms TwoCnfAmo.minimal_reach_inputs
#print axioms TwoCnfAmo.minimal_no_pos_input
#print axioms TwoCnfAmo.no_two_cnf_atMostK_formula2
#print axioms TwoCnfAmo.no_two_cnf_atMostK

-- TwoCnfAmo.Reduction (8)
#print axioms TwoCnfAmo.single_clause_collapse
#print axioms TwoCnfAmo.delete_input_var
#print axioms TwoCnfAmo.direct_input_clause_reduction
#print axioms TwoCnfAmo.psi_acyclic
#print axioms TwoCnfAmo.davis_putnam_degree
#print axioms TwoCnfAmo.exists_source_reach
#print axioms TwoCnfAmo.regular_step_reduction
#print axioms TwoCnfAmo.P2_step_recurrence

-- TwoCnfAmo.Potential (13)
#print axioms TwoCnfAmo.P2_one_ge
#print axioms TwoCnfAmo.P2_two_ge
#print axioms TwoCnfAmo.P2_three_ge
#print axioms TwoCnfAmo.potH_step1
#print axioms TwoCnfAmo.potH_step_sqrt
#print axioms TwoCnfAmo.potH_step_d
#print axioms TwoCnfAmo.potH_sq_gt
#print axioms TwoCnfAmo.P2_potH_lower_bound
#print axioms TwoCnfAmo.P2_sq_lower_bound
#print axioms TwoCnfAmo.P2_real_lower_bound
#print axioms TwoCnfAmo.two_cnf_amo_lower_bound
#print axioms TwoCnfAmo.P2_chen_upper_bound
#print axioms TwoCnfAmo.P2_asymptotic_limit

-- TwoCnfAmo.Separation & Barrel (11)
#print axioms TwoCnfAmo.isPropComplete_of_amo_unit
#print axioms TwoCnfAmo.sinzAmoiCNF_up
#print axioms TwoCnfAmo.sinzAmoCNF_up
#print axioms TwoCnfAmo.sinzAtMost2CNF_up
#print axioms TwoCnfAmo.amoi1Part_card_le
#print axioms TwoCnfAmo.meA_card_le
#print axioms TwoCnfAmo.meA_isAmoEnc
#print axioms TwoCnfAmo.meA_isPropComplete
#print axioms TwoCnfAmo.ksv2019_strict_separation
#print axioms TwoCnfAmo.meA_asymptotic_ub
#print axioms TwoCnfAmo.main_two_cnf_amo_summary
