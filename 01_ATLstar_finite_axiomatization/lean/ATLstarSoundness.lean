import ATLstarWitnessCopy
import ATLstarMetatheory

/-! Discharge the witness rule W_f and obtain soundness of the complete
calculus (including checked derivations that use any number of witnesses). -/
namespace ATLstar
universe u
open Formula
variable {n : Nat}

private theorem replace_state (a : Formula n) (table : List (Nat × Formula n))
    (state : ∀ b ∈ table, b.2.isState = true) (ha : a.isState = true) :
    (a.replace table).isState = true := by
  induction a with
  | atom p =>
    change (match table.find? (fun e : Nat × Formula n => e.1 == p) with | some e => e.2 | none => atom p).isState = true
    split
    next e h => exact state e (List.mem_of_find?_eq_some h)
    next => rfl
  | bot | can => rfl
  | neg a ih => exact ih ha
  | conj a b ia ib =>
    exact Bool.and_eq_true_iff.mpr ⟨ia (Bool.and_eq_true_iff.mp ha).1,ib (Bool.and_eq_true_iff.mp ha).2⟩
  | nextTime | untilF => cases ha

private theorem pure_replace_letters (a : Formula n) (table : List (Nat × Formula n))
    (alphabet : List Nat) (ok : a.ltlOver alphabet = true) (allowed : Nat → Prop)
    (terms : ∀ p ∈ alphabet, ∀ j ∈ ((atom p).replace table).letters, allowed j) :
    ∀ j ∈ (a.replace table).letters, allowed j := by
  induction a with
  | atom p => exact terms p (List.contains_iff_mem.mp ok)
  | bot => simp [letters,replace,subst]
  | neg a ih | nextTime a ih => exact ih ok
  | conj a b ia ib | untilF a b ia ib =>
    intro j hj
    exact (List.mem_append.mp hj).elim (ia (Bool.and_eq_true_iff.mp ok).1 j)
      (ib (Bool.and_eq_true_iff.mp ok).2 j)
  | can => cases ok

namespace WitnessData
variable (d : WitnessData n) (ok : d.Formed)
include ok

theorem objective_fresh (i) : avoids (can d.coalition (d.objective i)) d.allNames = true := by
  suffices h : ∀ j ∈ (d.objective i).letters, j ∉ d.allNames by simpa [avoids,letters] using h
  apply pure_replace_letters (d.rho i) _ _ (ok.rho i)
  intro p hp
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hp
  have nodup := (List.nodup_append.mp (List.nodup_append.mp ok.templates).1).1
  have unique : (d.inputsTable.map Prod.fst).Nodup := by
    simpa [inputsTable,xNames,List.map_map,Function.comp_def] using nodup
  rw [replace_key _ unique (show (d.x l,d.test l) ∈ d.inputsTable from
    List.mem_map.mpr ⟨l,by simp,rfl⟩)]
  simpa [avoids] using ok.fresh l

/-- Equation (s-7), expressed directly in the original CGS. -/
theorem positive_iff_strategic (cert : Valid.{u} d.certificate) (M : CGS.{u} n) (P : d.Policies M)
    (i) (s : M.State) : P.positive i s ↔ M.StateHolds (can d.coalition (d.objective i)) s := by
  let D := d.copies M P
  let v := D.model.fromState (s,D.initial)
  exact (d.readP M P ok (s,D.initial) i).symm.trans
    ((d.candidate_iff_objective D.model cert ok.templates ok.state ok.follow i v 0
        (d.witness_in_copy M P ok cert v 0)).trans
      ((d.projectFresh M P (d.objective_fresh ok i) v 0).trans (M.holds_at_state rfl (D.project v) 0)))

theorem substitute_witness (η : Formula n) (state : η.isState = true) (fresh : avoids η d.reserved = true)
    (premise : Valid.{u} (conj d.certificate (imp d.witnessCondition η))) :
    Valid.{u} (η.replace d.candidates) := by
  classical
  have cert : Valid.{u} d.certificate := fun M v k => (premise M v k).1
  intro M w k
  let P := Classical.choice (d.policies_exist M)
  let D := d.copies M P
  let path := D.model.fromState (w.val k,D.initial)
  have given := (D.model.holds_imp _ _ path 0).mp (premise D.model path 0).2
    (d.witness_in_copy M P ok cert path 0)
  let image := fun p => (atom p : Formula n).replace d.candidates
  have subState : (η.replace d.candidates).isState = true := by
    apply replace_state η _ _ state
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    rfl
  apply (M.holds_state_congr _ subState (D.project path) w 0 k rfl).mp
  apply (D.holds_project_subst (fun p => p ∉ d.reserved) image _ η (by simpa [avoids] using fresh) path 0).mp given
  intro p hp v j
  by_cases ex : ∃ i, d.p i = p
  · obtain ⟨i,rfl⟩ := ex
    have unique : (d.candidates.map Prod.fst).Nodup := by
      simpa [candidates,pNames,List.map_map,Function.comp_def] using (List.nodup_append.mp ok.distinct).2.1
    change D.value (d.p i) (v.val j) ↔ M.Holds ((atom (d.p i)).replace d.candidates) _ j
    rw [replace_key _ unique (show (d.p i,can d.coalition (d.objective i)) ∈ d.candidates from
      List.mem_map.mpr ⟨i,by simp,rfl⟩)]
    exact (d.readP M P ok _ i).trans ((d.positive_iff_strategic ok cert M P i _).trans
      (M.holds_at_state rfl (D.project v) j).symm)
  · have keys : d.candidates.find? (fun e => e.1 == p) = none := by
      apply List.find?_eq_none.mpr
      intro e he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      simpa using (show d.p i ≠ p from fun h => ex ⟨i,h⟩)
    have same : image p = atom p := by simp [image,replace,subst,keys]
    rw [same]
    exact d.readOther M P _ (fun i h => ex ⟨i,h⟩)
      (fun i h => hp (h ▸ List.mem_append_right _ (name_mem d.e i))) _

end WitnessData

theorem valid_witness (d : WitnessData n) (η : Formula n) : RuleSound.{u} (.witness d η) := by
  intro ps a expanded premises
  simp only [expand,witnessClause,guard] at expanded
  split at expanded <;> try contradiction
  rename_i first
  split at expanded <;> try contradiction
  rename_i second
  split at expanded <;> try contradiction
  rename_i third
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_finRange,forall_const] at first second third
  simp at expanded
  obtain ⟨rfl,rfl⟩ := expanded
  have ok : d.Formed := ⟨first.1.1,fun i => (second i).1,fun i => (second i).2,
    fun i => (third i).1,fun i => (third i).2⟩
  exact d.substitute_witness ok η first.1.2 first.2 (premises _ (by simp))

theorem provable_valid {a : Formula n} (h : Provable a) : Valid.{u} a :=
  sound_of_witness valid_witness h

theorem checked_valid {proof : List (Instruction n)} {a : Formula n} (ok : check proof a = true) :
    Valid.{u} a := provable_valid (check_sound ok)

theorem mainClaim_of_finite_realization (models : ∀ n, 0 < n → FiniteStateRealization.{u} n) :
    MainClaim.{u} := mainClaim_of_witness_and_finite_realization (fun _ _ => valid_witness) models

end ATLstar

