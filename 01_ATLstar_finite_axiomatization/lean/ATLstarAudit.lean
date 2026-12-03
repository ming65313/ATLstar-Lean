import ATLstarConsistency
import ATLstarProofData
import ATLstarSoundness
import ATLstarFairWalk
import ATLstarCertificateLanguages
import ATLstarStrategicGoal
import ATLstarCompleteness

/-! Boundary checks for the statement and syntactic checker.
These examples supplement the theorem-level audits below. -/
namespace ATLstar.Audit

open Formula

abbrev F := Formula 1

def truthLine : Instruction 1 := .base .p4 .bot .bot .bot 0 0

#guard (atom 0 : F).isState
#guard !(nextTime (atom 0) : F).isState
#guard (can 1 (untilF (atom 0) (atom 1)) : F).isState
#guard !(nextTime (atom 0) : F).ltlOver [1]
#guard !(can 0 (atom 0) : F).ltlOver [0]
#guard !(0 : Coalition 1).getLsbD 0
#guard (~~~(0 : Coalition 1)).getLsbD 0

#guard check [truthLine] (top : F)
#guard !check [] (top : F)
#guard !check [truthLine] (bot : F)
#guard !check [.mp top top] (top : F)
#guard check [truthLine, .necG top] (always top : F)
#guard !check [.necG top, truthLine] (top : F)
#guard !check [truthLine, .necG top] (top : F)

#guard (expand (.us [(0, atom 1)] (atom 0) : Instruction 1)).isSome
#guard (expand (.us [(0, nextTime (atom 1))] (atom 0) : Instruction 1)).isNone
#guard (expand (.us [(0, atom 1), (0, atom 2)] (atom 0) : Instruction 1)).isNone
#guard (axiomInstance .c3 (atom 0 : F) (atom 1) bot 0 1).isSome
#guard (axiomInstance .c3 (atom 0 : F) (atom 1) bot 1 1).isNone
#guard (axiomInstance .a5 (nextTime (atom 0) : F) bot bot 0 0).isNone

#guard (memoryClause [(0, neg (atom 0))] (atom 1 : F)).isSome
#guard (memoryClause [(0, neg (atom 0))] (atom 0 : F)).isNone
#guard (memoryClause [(0, nextTime (atom 1))] (atom 1 : F)).isNone
#guard !check [.memory [(0, neg (atom 0))] (atom 1)] (atom 1 : F)

def memoryCondition : F :=
  conj (neg (atom 1))
    (ag (conj (imp (atom 1) (ax (atom 1)))
      (imp (neg (atom 1)) (ax (neg (atom 1))))))

def memoryProof : List (Instruction 1) :=
  [truthLine, .base .p1 top memoryCondition bot 0 0,
    .mp top (imp memoryCondition top), .memory [(1, atom 1)] top]

#guard check memoryProof (top : F)

def singletonWitness : WitnessData 1 where
  inputs := 0
  extraStates := 0
  coalition := 0
  test := fun j => Fin.elim0 j
  x := fun j => Fin.elim0 j
  z := fun _ => 0
  v := fun _ => 1
  p := fun _ => 2
  e := fun _ => 3
  rho := fun _ => top
  follow := fun _ => always (nextTime (atom 1))
  accept := fun _ => true
  delta := fun i _ => i

#guard (witnessClause singletonWitness (atom 2)).isSome
#guard (witnessClause singletonWitness (atom 0)).isNone
#guard (witnessClause { singletonWitness with z := fun _ => 1 } top).isNone
#guard (witnessClause { singletonWitness with rho := fun _ => atom 99 } top).isNone
#guard !check [.witness singletonWitness (atom 2)] (can 0 top : F)

#guard checkRecords (memoryProof.map Instruction.encode) (top : F)
#guard singletonWitness.encode.decode.isSome
#guard ({ singletonWitness.encode with delta := [[1]] } : WitnessRecord 1).decode.isNone
#guard ({ singletonWitness.encode with delta := [[]] } : WitnessRecord 1).decode.isNone
#guard ({ singletonWitness.encode with test := [top] } : WitnessRecord 1).decode.isNone

private def fx := EventuallyCertificate.data (1 : Coalition 1) (atom 9)
#guard (witnessClause fx (atom 6)).isSome
#guard (witnessClause (EventuallyCertificate.data (1 : Coalition 1) (atom 3)) (atom 6)).isNone
#guard fx.encode.delta == [[0,0], [1,0]]
#guard fx.encode.decode.isSome

/-- A single agent can choose either of two distinct successor states. -/
def branching : CGS 1 where
  State := Bool
  inhabitedState := ⟨false⟩
  Action := fun _ _ => Bool
  inhabitedAction := fun _ _ => ⟨false⟩
  outcome := fun _ move => move 0
  value := fun p s => p = 0 ∧ s = true

def constantPath (s : Bool) : branching.Path :=
  ⟨fun _ => s, fun _ => ⟨fun _ => s, rfl⟩⟩

example : branching.Successor false true := ⟨fun _ => true, rfl⟩
example : branching.Successor false false := ⟨fun _ => false, rfl⟩
example : branching.Holds (atom 0) (constantPath true) 0 := ⟨rfl, rfl⟩
example : ¬ branching.Holds (atom 0) (constantPath false) 0 := by
  intro h
  cases h.2

/-- The full coalition can force p. The empty coalition can have a p-successor
but also admits the joint move returning false. -/
example : branching.Holds (step 1 (atom 0)) (constantPath false) 0 := by
  apply (branching.holds_step (a := atom 0) rfl 1 _ _).mpr
  exact ⟨fun _ _ => true, fun j hj => ⟨rfl, hj 0 (by decide)⟩⟩

example : ¬ branching.Holds (step 0 (atom 0)) (constantPath false) 0 := by
  intro h
  obtain ⟨x, hx⟩ := (branching.holds_step (a := atom 0) rfl 0 _ _).mp h
  have bad := hx (fun _ => false) (fun i hi => by simp at hi)
  cases bad.2

example : branching.Holds (dualStep 0 (atom 0)) (constantPath false) 0 := by
  apply (branching.holds_dualStep (a := atom 0) rfl 0 _ _).mpr
  exact fun _ => ⟨fun _ => true, fun i hi => by simp at hi, rfl, rfl⟩

/-- Until permits a witness at the current position, as in the manuscript. -/
example : branching.Holds (untilF bot (atom 0)) (constantPath true) 0 := by
  refine ⟨0, Nat.le_refl 0, ⟨rfl, rfl⟩, ?_⟩
  intro j _ hj
  exact (Nat.not_lt_zero j hj).elim

/-- From false, the full coalition can make letter 9 true next. An empty
coalition permits the path staying false forever. Test both regions at
the waiting index of the paper's two-state eventuality automaton. -/
private def fork : CGS 1 := {branching with value := fun p s => p = 9 ∧ s = true}
private def eventualData (c : Coalition 1) := EventuallyCertificate.data c (atom 9 : F)
private theorem formedEventual (c : Coalition 1) : (eventualData c).Formed := by
  constructor <;> decide +revert

example (policy : (eventualData 1).Policies fork) : policy.positive 1 false := by
  apply ((eventualData 1).positive_iff_strategic (formedEventual 1)
    (EventuallyCertificate.certificate_valid 1 (atom 9)) fork policy 1 false).mpr
  change ∃ σ : fork.Strategy 1, ∀ w, fork.Outcome false 1 σ w → fork.Holds (eventually (atom 9)) w 0
  refine ⟨fun _ _ _ _ => true,fun w outcome => (fork.holds_eventually _ w 0).mpr ?_⟩
  obtain ⟨act,agree,eq⟩ := outcome.2 0
  exact ⟨1,by decide,rfl,eq ▸ agree 0 (by decide)⟩

example (policy : (eventualData 0).Policies fork) : ¬ policy.positive 1 false := by
  intro win
  have strategic := ((eventualData 0).positive_iff_strategic (formedEventual 0)
    (EventuallyCertificate.certificate_valid 0 (atom 9)) fork policy 1 false).mp win
  obtain ⟨σ,all⟩ := strategic
  let w : fork.Path := ⟨fun _ => false,fun _ => ⟨fun _ => false,rfl⟩⟩
  have compatible : fork.Outcome false 0 σ w := ⟨rfl,fun _ => ⟨fun _ => false,fun _ h => by simp at h,rfl⟩⟩
  obtain ⟨j,_,_,impossible⟩ := (fork.holds_eventually (atom 9) w 0).mp (all w compatible)
  cases impossible

/-- A type carrying p and p U q can have a self-step locally. A path with
p forever and no q defeats the purported theorem p → p U q. -/
example : ¬ Linear.Hilbert (Linear.Connective.imp (.atom 0) (.untilF (.atom 0) (.atom 1))) := by
  intro theoremP
  let word : LTL.Word := fun _ p => p=0
  have value := (LTL.Canonical.hilbert_iff_word_valid _).mp theoremP word 0
  apply value
  refine ⟨rfl,?_⟩
  rintro ⟨t,_,q,_⟩
  exact Nat.noConfusion q

#guard (Automata.compileMatrix 1 2 (.conj (.lt 0 1) (.pred 0 1))).isSome
#guard (Automata.compileMatrix 1 1 (.lt 0 1)).isNone
#guard (Automata.compileMatrix 1 2 (.ex (.lt 0 1))).isNone

-- On the empty alphabet this nested formula says every position has a successor.
example (w : LTL.Word) (env : Nat → Nat) :
    (Automata.compileFO (.neg (.ex (.neg (.ex (.lt 1 0))))) 0 0 (by simp [Automata.Scoped])).Accepts
      (Automata.encode 0 0 w env) := by
  apply (Automata.compileFO_correct _ _ (Automata.encode_legal 0 0 w env)).mpr
  exact fun ⟨j,no⟩ => no ⟨j+1,Nat.lt_succ_self j⟩

example (w : LTL.Word) (env : Nat → Nat) :
    ¬ (Automata.compileFO (.ex (.lt 0 0)) 0 0 (by simp [Automata.Scoped])).Accepts
      (Automata.encode 0 0 w env) := by
  intro yes
  obtain ⟨j,h⟩ := (Automata.compileFO_correct _ _ (Automata.encode_legal 0 0 w env)).mp yes
  exact Nat.lt_irrefl j h

/-- With the same marker used twice, equality holds and strict order fails. -/
example (w : LTL.Word) (env : Nat → Nat) :
    (Automata.compareTable 0 1 0 0 true).Accepts (Automata.encode 0 1 w env) ∧
    ¬ (Automata.compareTable 0 1 0 0 false).Accepts (Automata.encode 0 1 w env) := by
  have legal := Automata.encode_legal 0 1 w env
  exact ⟨(Automata.compare_correct legal (x:=0) (y:=0) (by decide) (by decide) true).mpr rfl,
    fun h => Nat.lt_irrefl _ ((Automata.compare_correct legal (x:=0) (y:=0) (by decide) (by decide) false).mp h)⟩

-- A strategy inside an until operand survives abstraction and instantiation.
example : ∃ d : WitnessData 1, ∃ i : d.Index, d.Formed ∧
    d.objective i = untilF (atom 0) (can 1 (nextTime (atom 1))) ∧
    ∃ records, checkRecords records d.certificate=true := by
  obtain ⟨d,i,_,ok,_,goal,_,records⟩ := StrategicGoal.certificate_for_path_objective
    (0 : Coalition 1) (untilF (atom 0) (can 1 (nextTime (atom 1)))) [0,1]
  exact ⟨d,i,ok,goal,records⟩

#check MainClaim
#check mainClaim
#guard ProofEnumeration.checkCode (ProofEnumeration.encode [truthLine.encode]) (Formula.top : F)
#guard !(ProofEnumeration.checkCode 0 (Formula.top : F))
#check mainClaim_of_parts

/- Theorem-level audits in addition to the executable boundary checks. -/
private def innerStep : F := can 1 (nextTime (atom 0))
private def nestedGoal : F := conj innerStep (can 0 (untilF innerStep (atom 1)))

#guard StrategicGoal.mark innerStep 7 nestedGoal =
  conj (atom 7) (can 0 (untilF (atom 7) (atom 1)))
#guard (StrategicGoal.strategicParts nestedGoal).length = 3
#guard (StrategicGoal.strategicParts (StrategicGoal.mark innerStep 7 nestedGoal)).length = 1

example (h : Consistent nestedGoal) : ∃ b gs, StrategicGoal.IsBoolean b ∧
    Consistent (StrategicGoal.normalForm b (StrategicGoal.localRules gs) (StrategicGoal.pathRules gs)) ∧
    ∀ (M : CGS.{0} 1) (s : M.State),
      M.StateHolds (StrategicGoal.normalForm b (StrategicGoal.localRules gs) (StrategicGoal.pathRules gs)) s →
      M.StateHolds nestedGoal s := by
  obtain ⟨b,gs,r,plain,_,_,ok⟩ := StrategicGoal.normalized_state [0,1,7] nestedGoal rfl h
  exact ⟨b,gs,plain,ok,fun M s => r.restore_normal M s⟩
-- With P = {7}, the target containing just the positive valuation says p₇.
example (v : F → Prop) : BooleanReasoning.eval v (FineTypes.tau [7] (fun a => a.getLsbD 0=true)) ↔
    v (atom 7) := (FineTypes.tau_correct ..).trans (FineTypes.read_bit [7] v ⟨0,by decide⟩)

-- For an empty input alphabet there is one letter and the empty target is impossible.
example (v : F → Prop) : ¬ BooleanReasoning.eval v (FineTypes.tau [] Effectivity.empty) :=
  fun h => (FineTypes.tau_correct ..).mp h

example : Provable (top : F) := check_sound (proof := [truthLine]) (by decide)

example (a : F) : Provable a ↔ ∃ proof : List (Instruction 1), check proof a = true :=
  checker_correct a

example (a : F) (ha : Provable a) (prior : List F) :
    ∃ proof : List (Instruction 1), ∃ tail : List F,
      replay prior proof = some (a :: tail) := provable_replay ha prior

example (w v : branching.Path) (k l : Nat) (hstate : w.val k = v.val l) :
    branching.Holds (atom 0) w k ↔ branching.Holds (atom 0) v l :=
  branching.holds_state_congr (atom 0) rfl w v k l hstate

example (a : F) (w : branching.Path) (offset k : Nat) :
    branching.Holds a (branching.suffix w offset) k ↔ branching.Holds a w (offset + k) :=
  branching.holds_suffix a w offset k

example (a b : F) : Valid.{0} (iffF (untilF a b)
    (disj b (conj a (nextTime (untilF a b))))) := valid_t7 a b

example (a b d : F) :
    Valid.{0} (imp (imp a (imp b d)) (imp (imp a b) (imp a d))) :=
  elementary_axiom_valid .p2 a b d 0 0 rfl rfl

#print axioms valid_to_finiteValid
#print axioms mainClaim_of_parts
#print axioms replay_sound
#print axioms provable_replay
#print axioms checker_correct
#print axioms provable_iff_checked_records
#print axioms CGS.holds_state_congr
#print axioms CGS.holds_suffix
#print axioms elementary_axiom_valid
#print axioms valid_mp
#print axioms valid_necG
#print axioms mainClaim_of_sound_complete
#print axioms CGS.holds_step
#print axioms CGS.holds_dualStep
#print axioms CGS.CopyData.holds_project
#print axioms valid_lc
#print axioms axiom_valid
#print axioms valid_memory
#print axioms Propositional.Skeleton.provable_of_tautology
#print axioms checked_valid_without_witness
#print axioms mainClaim_of_witness_and_finite_realization
#print axioms LTL.FairTypes.truth
#print axioms LTL.sentence_correct
#print axioms EventuallyCertificate.certificate_valid
#print axioms CGS.candidate_iff_can
#print axioms WitnessData.candidate_of_witnessCondition
#print axioms WitnessData.candidate_iff_objective
#print axioms WitnessData.read_certificate
#print axioms Game.positional_reach
#print axioms Game.attr_positional
#print axioms Game.union_dominions
#print axioms Game.positional_determinacy
#print axioms WitnessData.parity_alternating
#print axioms WitnessData.policies_exist
#print axioms WitnessData.template_meaning
#print axioms WitnessData.witness_in_copy
#print axioms WitnessData.positive_iff_strategic
#print axioms valid_witness
#print axioms provable_valid
#print axioms checked_valid
#print axioms mainClaim_of_finite_realization
#print axioms LTL.fair_walk
#print axioms LTL.TypeGraph.realize
#print axioms Linear.Scheme.expands
#print axioms Linear.Hilbert.toProvable
#print axioms BooleanReasoning.consequence
#print axioms TemporalDerivations.refute_closed_until
#print axioms CanonicalTypes.next_region
#print axioms CanonicalTypes.serial
#print axioms LTL.Canonical.consistent_word
#print axioms LTL.Canonical.hilbert_iff_word_valid
#print axioms LTL.Canonical.provable_iff_finiteValid
#print axioms LTL.Canonical.finite_model_of_consistent_pure
#print axioms WitnessData.certificate_iff_languages
#print axioms WitnessData.linear_certificate_of_languages
#print axioms EventuallyCertificate.certificate_provable
#print axioms EventuallyCertificate.certificate_has_checked_records
#print axioms Automata.inf_pair
#print axioms Automata.Table.product_accepts
#print axioms Automata.Table.preimage_accepts
#print axioms Automata.Recency.recurring_samples
#print axioms Automata.Recency.monitor_stable
#print axioms Automata.Recency.maximal_sample
#print axioms Automata.numbered_of_muller
#print axioms StrategicGoal.certificate_for_path_objective
#print axioms StrategicGoal.consistent_replacement
#print axioms StrategicGoal.normalize_state
#print axioms StrategicGoal.Reduction.restore_truth
#print axioms StrategicGoal.collect_witnesses
#print axioms StrategicGoal.normalized_state
#print axioms StrategicGoal.Reduction.restore_normal
#print axioms StrategicGoal.finite_state_iff_normal_form
#print axioms StrategicGoal.mainClaim_of_normal_form_realization
#print axioms FineTypes.Register.admissible
#print axioms FineTypes.Register.initial_number
#print axioms FineTypes.Register.next_number
#print axioms FineTypes.Register.run_next
#print axioms Automata.Numbered.checked_run
#print axioms Automata.Numbered.prepare
#print axioms Automata.Numbered.realize_selected
#print axioms CGS.Raise.state_truth
#print axioms normal_realization_of_no_spoiler
#print axioms mainClaim_of_no_numbered_spoiler
#print axioms CounterMemory.Rows.path_rule
#print axioms no_numbered_spoiler
#print axioms finiteStateRealization
#print axioms mainClaim
#print axioms unprovable_iff_finite_countermodel
#print axioms ProofEnumeration.axiomTags_count
#print axioms ProofEnumeration.decode_encode
#print axioms ProofEnumeration.provable_iff_code
#print axioms valid_iff_proof_number
#print axioms FineTypes.TypeContext.local_truth
#print axioms FineTypes.TypeContext.invariant_local
#print axioms WitnessData.goal_certificate
#print axioms WitnessData.pure_goal_certificate
#print axioms WitnessData.certificate_for_state_tests
#print axioms Automata.MonoidTable.prefix_formulas
#print axioms Automata.MonoidTable.cut_at_marks
#print axioms Automata.Table.transitionMonoid
#print axioms Automata.table_to_ltl
#print axioms WitnessData.templates_of_aperiodic
#print axioms Automata.MonoidTable.divisor_smaller
#print axioms Automata.MonoidTable.combine_gap
#print axioms LTL.Sampling.translate_correct
#print axioms Automata.Table.acceptanceTest_correct
#print axioms Automata.matrix_table
#print axioms Automata.MarkProjection.projection_stable
#print axioms Automata.MarkProjection.history_items
#print axioms Automata.MarkProjection.project_accepts
#print axioms Automata.compileFO_correct
#print axioms Automata.ltlTable_correct
#print axioms LTL.finiteValid_of_pure_iff
#print axioms Game.Unbounded.root_beyond_finite
#print axioms ModalDerivations.mix_AX_EX
#print axioms ModalDerivations.ex_grand
#print axioms ModalDerivations.ag_invariants
#print axioms ModalDerivations.ag_all
#print axioms ModalDerivations.existential_path
#print axioms FineTypes.letter_correct
#print axioms FineTypes.tau_correct
#print axioms FineTypes.choose_letter
#print axioms FineTypes.refine_type
#print axioms FineTypes.type_laws
#print axioms FineTypes.refine_with_game_form
#print axioms FineTypes.supported_successor
#print axioms FineTypes.response_step
#print axioms FineTypes.TypeContext.initially
#print axioms FineTypes.TypeContext.finite_nodes
#print axioms FineTypes.TypeContext.selection_or_spoiler
#print axioms FineTypes.TypeContext.reply_formula
#print axioms FineTypes.TypeContext.model_finite
#print axioms FineTypes.TypeContext.step_truth
#print axioms FineTypes.TypeContext.path_parity
#print axioms Effectivity.Reports.combine
#print axioms Effectivity.finite_game_form
#print axioms Effectivity.ArenaData.finite_model
#print axioms Effectivity.ArenaData.successor_iff
#print axioms Effectivity.ArenaData.holds_step_iff
#print axioms Effectivity.empty_coalition_iff
#print axioms Effectivity.grand_coalition_iff
#print axioms Effectivity.restrict_to_support
#print axioms Consistent.choose_disjunct
#print axioms Consistent.add_memory
#print axioms Consistent.add_witness

end ATLstar.Audit
