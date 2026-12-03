import ATLstarReduction
import ATLstarMultiAgentRealization

/-! Audit the single-agent, uniform, and fixed-agent theorems. -/
#check ATLstarNonfinite.no_finite_ATLstar_one
#check ATLstarNonfinite.no_uniform_finite_ATLstar
#check ATLstarMultiAgent.coalition_can_force
#check ATLstarMultiAgent.opponent_can_force
#check ATLstarMultiAgent.member_round
#check ATLstarMultiAgent.nonmember_round

#print axioms ATLstarNonfinite.project_valid
#print axioms ATLstarNonfinite.projected_admissible
#print axioms ATLstarNonfinite.project_derivable
#print axioms ATLstarNonfinite.CTLAdmissible.nonfinite_admissible
#print axioms ATLstarNonfinite.no_finite_ATLstar_one
#print axioms ATLstarNonfinite.no_uniform_finite_ATLstar
#print axioms ATLstarMultiAgent.exists_choice_table
#print axioms ATLstarMultiAgent.forall_choice_tables
#print axioms ATLstarMultiAgent.decoded_follow
#print axioms ATLstarMultiAgent.coalition_can_force
#print axioms ATLstarMultiAgent.opponent_can_force
#print axioms ATLstarMultiAgent.member_round
#print axioms ATLstarMultiAgent.nonmember_round

#check ATLstarMultiAgent.nonfinite_ATLstar_fixed_state
#check ATLstarMultiAgent.nonfinite_ATLstar_fixed
#check ATLstarMultiAgent.no_finite_ATLstar_fixed

#print axioms ATLstarNonfinite.ATL.CGS.forces_split
#print axioms ATLstarMultiAgent.Interpretation.template_transfer
#print axioms ATLstarMultiAgent.Game.wins_resolve
#print axioms ATLstarMultiAgent.faithful_realization
#print axioms ATLstarMultiAgent.nonfinite_ATLstar_fixed_state
#print axioms ATLstarMultiAgent.nonfinite_ATLstar_fixed
#print axioms ATLstarMultiAgent.no_finite_ATLstar_fixed
