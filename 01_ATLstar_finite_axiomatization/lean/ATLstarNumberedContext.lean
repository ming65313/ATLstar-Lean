import ATLstarMonitorAcceptance

/-! Equation (c-6.8). Obtain the initial numbered coarse type from a
consistent normal form using the genuine M rule and the checked run theorem. -/
namespace ATLstar.Automata.Numbered
open Formula BooleanReasoning ModalDerivations StrategicGoal FineTypes
variable {n p : Nat} (N : Numbered (BitVec p)) (base : Nat)
local notation "F" => Formula n

theorem ag_now (a : F) : Entails (ag a) a := by
  have unfoldG : Provable (imp (always a) (andList [a,nextTime a,nextTime (always a)])) :=
    .base .t5 a bot bot 0 0 rfl
  exact chain (.base .a2 (always a) bot bot 0 0 rfl)
    (from_one unfoldG (fun _ h => (eval_imp ..).mpr (fun g => ((eval_imp ..).mp h g).1)))

theorem parity_persists : Entails (N.parityFormula (n:=n) base) (always (N.parityFormula base)) := by
  let pi := N.parityFormula (n:=n) base
  have pure : (imp pi (always pi)).PureLTL := ⟨N.parity_pure _,True.intro,N.parity_pure _⟩
  apply Formula.PureLTL.provable.{0} pure
  intro M w k
  apply (M.holds_imp ..).mpr
  intro h
  apply (M.holds_always ..).mpr
  exact fun j _ => (N.parity_at base M w j).mpr ((N.parity_at base M w k).mp h)

noncomputable def body (l : F) := conj l (conj (N.register base).laws (N.parityFormula base))
noncomputable def invariant (l : F) := ag (N.body base l)

noncomputable def context (l : F) : TypeContext n (N.extra+1) where
  names := N.names base
  invariant := N.invariant base l
  numberTest := (N.register base).number
  nextNumber := fun _ => (N.register base).change
  update i a := by
    let inv := N.invariant base l
    let src := conj (conj inv ((N.register base).number i)) (letter (N.names base) a)
    have invHere : Entails src inv := object_tautology _ (fun _ => (eval_imp ..).mpr (fun h => h.1.1))
    have keep : Entails src (ax inv) := chain invHere (ag_invariants (N.body base l)).2
    have current := chain invHere (ag_now (N.body base l))
    have laws : Entails src (conj (N.register base).laws (letter (N.names base) a)) :=
      pair_under (from_one current (fun _ h => (eval_imp ..).mpr (fun s => ((eval_imp ..).mp h s).2.1))) (entails_right ..)
    exact chain (pair_under keep (chain laws ((N.register base).next_number a))) (chain (combine_A ..) (map_A (combine_X ..)))

theorem invariant_local_rule (l : F) : Entails (N.invariant base l) l :=
  chain (ag_now (N.body base l)) (entails_left ..)

theorem invariant_parity_rule (l : F) : Entails (N.invariant base l) (allPaths (N.parityFormula base)) := by
  have project : Entails (N.body base l) (N.parityFormula base) :=
    object_tautology _ (fun _ => (eval_imp ..).mpr (fun h => h.2.2))
  have now : Entails (always (N.body base l)) (N.body base l) :=
    from_one (show Provable (imp (always (N.body base l)) (andList [N.body base l,nextTime (N.body base l),
      nextTime (always (N.body base l))])) from .base .t5 _ bot bot 0 0 rfl)
      (fun _ h => (eval_imp ..).mpr (fun g => ((eval_imp ..).mp h g).1))
  exact map_A (chain now project)

theorem initial_consistent (b l : F) (f : LTL) (reads : N.Recognizes (Linear.Connective.always f))
    (boolean : IsBoolean b) (h : Consistent (normalForm b l f.embed))
    (fresh : ∀ j∈(normalForm b l f.embed).letters, j∉N.bits base) :
    Consistent (conj b (conj (N.invariant base l) ((N.register base).number N.initial))) := by
  let R := N.register base
  let form := normalForm b l f.embed
  let memory := memoryCondition (R.updates (n:=n))
  let src := conj form memory
  have admiss := R.admissible (neg form) (normalForm_state boolean ..) fresh
  have consistent := Consistent.add_memory R.updates admiss h
  have mem : Entails src memory := entails_right ..
  have lRule : Entails src (ag l) := object_tautology _ (fun _ => (eval_imp ..).mpr (fun s => s.1.2.1))
  have objective : Entails src (allPaths (Linear.Connective.always f).embed) :=
    object_tautology _ (fun _ => (eval_imp ..).mpr (fun s => s.1.2.2))
  have q0 : Entails src (R.number N.initial) := by
    have ini := R.initial_number (n:=n)
    change Entails memory (R.number (N.decodeState base 0)) at ini
    rw [N.decode_zero] at ini
    exact chain mem ini
  have laws : Entails src (ag R.laws) := by
    have extract : Entails memory (ag R.laws) := by change Entails (memoryCondition R.updates) _; rw [R.memory_eq]; exact entails_right ..
    exact chain mem extract
  have bits := chain laws (map_AG R.linearize)
  have number_state : (R.number (n:=n) N.initial).isState=true := tau_state ..
  have qAll : Entails src (allPaths (R.number N.initial)) := chain q0
    (.base .a5 (R.number N.initial) bot bot 0 0 (by simp [axiomInstance,number_state]))
  have chk := N.checked_run (n:=n) base (Linear.Connective.always f) reads
  have unpack : Entails (conj (conj (R.number N.initial) (always R.linearLaw)) (Linear.Connective.always f).embed)
      (N.parityFormula base) := from_one chk (fun _ law => (eval_imp ..).mpr (fun x =>
        ((eval_iffF ..).mp ((eval_imp ..).mp law x.1)).mp x.2))
  have runStart := chain (pair_under qAll bits) (combine_A ..)
  have pi := chain (chain (pair_under runStart objective) (combine_A ..)) (map_A unpack)
  have forever := chain pi (map_A (N.parity_persists base))
  have all := chain (pair_under lRule (chain (pair_under laws forever) (combine_AG ..))) (combine_AG ..)
  exact consistent.consequence (pair_under (object_tautology _ (fun _ => (eval_imp ..).mpr (fun s => s.1.1))) (pair_under all q0))

/-- The consistency premise of c6-4 suffices to obtain the machine, its
fresh register and an actual initial coarse type. -/
theorem prepare (b l : F) (f : LTL) (boolean : IsBoolean b) (h : Consistent (normalForm b l f.embed)) :
    ∃ (p : Nat) (N : Numbered (BitVec p)), N.Recognizes (Linear.Connective.always f) ∧
      Covered (N.names p) b ∧ Covered (N.names p) l ∧
      ∃ v : (N.context p l).Coarse, v.val.1=N.initial ∧ Consistent (conj b ((N.context p l).description v.val)) := by
  let original := (normalForm b l f.embed).letters
  let bound := original.foldr Nat.max 0 + 1
  have upper (xs : List Nat) (j) (mem : j∈xs) : j≤xs.foldr Nat.max 0 := by
    induction xs with
    | nil => cases mem
    | cons a xs ih =>
      rcases List.mem_cons.mp mem with rfl | tail
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih tail) (Nat.le_max_right ..)
  let goal := Linear.Connective.always f
  let p := max (letterWidth goal) bound
  have width : letterWidth goal≤p := Nat.le_max_left ..
  obtain ⟨N,recognizes⟩ := numbered_of_muller (ltlTable goal p width)
  have reads : N.Recognizes goal := fun input w bits =>
    (recognizes input).trans (ltlTable_correct goal width input w bits)
  have below (j) (mem : j∈original) : j<p :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (upper original j mem)) (Nat.le_max_right ..)
  have fresh (j) (mem : j∈original) : j∉N.bits p := fun other =>
    (Nat.not_le_of_lt (below j mem)) (List.mem_range'_1.mp other).1
  have cover (j) (mem : j∈original) : j∈N.names p := List.mem_append_left _ (List.mem_range.mpr (below j mem))
  have hb : Covered (N.names p) b := fun j hj => cover j (List.mem_append_left _ hj)
  have hl : Covered (N.names p) l := by
    intro j hj
    apply cover
    change j∈b.letters ++ (l.letters ++ _)
    exact List.mem_append_right _ (List.mem_append_left _ hj)
  have initial := N.initial_consistent p b l f reads boolean h fresh
  exact ⟨p,N,reads,hb,hl,(N.context p l).initially initial⟩

end ATLstar.Automata.Numbered
