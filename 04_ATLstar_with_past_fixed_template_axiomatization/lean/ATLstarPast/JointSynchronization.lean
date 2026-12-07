import ATLstarPast.JointHistories
import ATLstarPast.LinearWords

/-! Arbitrarily mixed linear goals can share a historical prefix whenever
their existential closures are jointly consistent in the fixed calculus. -/
namespace ATLstarPast.JointSynchronization
open Expr BooleanReasoning CanonicalTypes CanonicalWalk JointHistories LinearCompleteness LinearWords
variable {n m : Nat}
local notation "F" => Formula n

private theorem member_support {fs : List F} {a : F} (mem : a ∈ fs) : a ∈ support (allOf fs) := by
  induction fs with
  | nil => cases mem
  | cons f fs ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (self_in_support a))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih rest))

private theorem index_bound {S : List F} (v : JointHistories.Vertex S m) (i : Fin m) :
    i.val < v.val.length := by
  simpa only [(row_size v.property.1).1] using i.isLt

private def component {S : List F} (v : JointHistories.Vertex S m) (i : Fin m) : CanonicalTypes.Vertex S := by
  let f := v.val[i.val]'(index_bound v i)
  have mem : f ∈ v.val := List.getElem_mem (index_bound v i)
  have consistent : Consistent f := some_consistent (v.property.2.consequence (tautology _
    (fun env => (eval_imp ..).mpr (fun here => (eval_allOf ..).mp here _ (List.mem_map_of_mem mem)))))
  exact ⟨f, (row_size v.property.1).2 _ mem, consistent⟩

private def project {S : List F} {root : JointHistories.Vertex S m}
    (route : Segment edge root) (i : Fin m) : Segment typeEdge (component root i) where
  len := route.len
  vertex := fun j => component (route.vertex j) i
  first := congrArg (fun v => component v i) route.first
  legal j h :=
    (route.legal j h).atIndex i.val (index_bound (route.vertex j) i) (index_bound (route.vertex (j + 1)) i)

/-- Simultaneously realize a finite family of arbitrary temporal path
objectives by periodic words agreeing up to one common evaluation point. -/
theorem jointly_periodic (target : Fin m → F) (ids : List Nat)
    (linear : ∀ i, Linear (target i))
    (covered : ∀ i p, p ∈ atoms (target i) → p ∈ ids)
    (consistent : Consistent (joint (List.ofFn target))) :
    ∃ (k : Nat) (words : Fin m → Word),
      (∀ i j t, t ≤ k → words i t = words j t) ∧
      ∀ i, holds (words i) (target i) k ∧ UltimatelyPeriodic (words i) := by
  classical
  let goals := List.ofFn target
  let scope := conj (allOf goals) (allOf (ids.map atom))
  let S := tracked scope
  have listed : ∀ a ∈ goals, a ∈ S := fun a mem =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_append_left _ (member_support mem)))))
  have atomListed (p : Nat) (mem : p ∈ ids) : (.atom p : F) ∈ S :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_append_right _ (member_support (List.mem_map_of_mem mem))))))
  have targets : ∀ a ∈ goals, Proves (imp (joint goals) (somePath a)) := by
    intro a mem
    exact tautology _ (fun env => (eval_imp ..).mpr (fun facts =>
      (eval_allOf ..).mp facts _ (List.mem_map_of_mem mem)))
  obtain ⟨chosen, raw, together, truth⟩ := choose_targets S goals consistent targets listed
  have size : goals.length = m := List.length_ofFn
  let current : JointHistories.Vertex S m :=
    ⟨chosen, size ▸ raw, together.consequence (tautology _ (by simp))⟩
  obtain ⟨root, origin, route, finish⟩ := reaches_origin current
  have possible (i : Fin m) :
      ∃ trace : Nat → CanonicalTypes.Vertex S,
        (∀ j, j ≤ route.len → trace j = component (route.vertex j) i) ∧
        trace 0 = component root i ∧ (∀ j, typeEdge (trace j) (trace (j + 1))) ∧
        UltimatelyPeriodic trace ∧ ∀ a b, untilF a b ∈ S → ∀ j,
          Member (trace j).val (untilF a b) → ∃ t, j ≤ t ∧ Member (trace t).val b :=
    fair_extend scope (project route i)
  let traces (i : Fin m) := (possible i).choose
  let facts (i : Fin m) := (possible i).choose_spec
  let words : Fin m → Word := fun i t p => p ∈ ids ∧ Member (traces i t).val (.atom p)
  refine ⟨route.len, words, ?_, fun i => ?_⟩
  · intro i j t bound
    funext p
    apply propext
    change (p ∈ ids ∧ Member (traces i t).val (.atom p)) ↔
      (p ∈ ids ∧ Member (traces j t).val (.atom p))
    have first : traces i t = component (route.vertex t) i := (facts i).1 t bound
    have other : traces j t = component (route.vertex t) j := (facts j).1 t bound
    rw [first, other]
    apply and_congr_right
    intro mem
    exact state_agreement (route.vertex t) ⟨.atom p, rfl⟩ (atomListed p mem)
      (List.getElem_mem (index_bound (route.vertex t) i)) (List.getElem_mem (index_bound (route.vertex t) j))
  · let trace := traces i
    let game := traceGame.{0} trace
    let path := tracePath.{0} trace
    have began : ¬ Member (trace 0).val (previous top) := by
      rw [show trace 0 = component root i from (facts i).2.1]
      exact origin_component root origin (List.getElem_mem (index_bound root i))
    have goalPresent : target i ∈ goals := List.mem_ofFn.mpr ⟨i, rfl⟩
    have marked : Member (trace route.len).val (target i) := by
      rw [show trace route.len = component (route.vertex route.len) i from (facts i).1 _ (Nat.le_refl _), finish]
      have signed := truth i.val (index_bound current i) (by simp [size])
      simpa [component, goals] using signed
    have achieved : game.Holds (target i) path route.len :=
      (trace_truth trace began (facts i).2.2.1 (facts i).2.2.2.2 game path (fun _ _ => Iff.rfl)
        (linear i) (listed _ goalPresent) route.len).mp marked
    have replace : ∀ t p, p ∈ atoms (target i) → (words i t p ↔ observe game path t p) :=
      fun t p mem => ⟨And.right, fun hit => ⟨covered i p mem, hit⟩⟩
    exact ⟨(congruent (linear i) replace route.len).mpr ((observe_correct game path (linear i) _).mpr achieved),
      (facts i).2.2.2.1.map (fun v p => p ∈ ids ∧ Member v.val (.atom p))⟩

end ATLstarPast.JointSynchronization
