import ATLstarTypePowers

/-! Consistent next types (c-7.4) and the one-step consequence of a
reply for every compatible fine type (c-10.1). -/
namespace ATLstar.FineTypes
open Formula BooleanReasoning CanonicalTypes Effectivity ModalDerivations
variable {n : Nat}
local notation "F" => Formula n

theorem map_EX {a b : F} (ab : Provable (imp a b)) : Provable (imp (ex a) (ex b)) :=
  map_E (map_X ab)

theorem consistent_of_EX {base a : F} (h : Consistent base) (edge : Provable (imp base (ex a))) :
    Consistent a := by
  intro no
  have alwaysNot := (nec_G no).mp (show Provable (imp (always (neg a))
    (andList [neg a,nextTime (neg a),nextTime (always (neg a))])) from .base .t5 (neg a) bot bot 0 0 rfl)
  have nextNot : Provable (nextTime (neg a)) := from_one alwaysNot (fun _ all => all.2.1)
  have dual : Provable (iffF (nextTime (neg a)) (neg (nextTime a))) := .base .t2 a bot bot 0 0 rfl
  have deny := nec_A (from_two nextNot dual (b:=iffF (nextTime (neg a)) (neg (nextTime a)))
    (d:=neg (nextTime a)) (by simp only [eval_iffF]; exact fun _ x law => law.mp x))
  exact h (from_two edge deny (by simp only [ex,somePath,eval_neg,eval_imp]; grind))

/-- Every supported letter admits a consistent next description. The common
part of the destination is the invariant together with the prescribed next
number; the hypothesis is its universal one-step update from the source. -/
theorem supported_successor (names : List Nat) {base d fixed : F}
    (cube : d∈cubes (tests names)) (h : Consistent (conj base d))
    (update : Provable (imp base (ax fixed))) (a : BitVec names.length)
    (allowed : support (powers names d) a) :
    Provable (imp (conj base d) (ex (conj fixed (letter names a)))) ∧
    Consistent (conj fixed (letter names a)) := by
  let X : Target (BitVec names.length) := (· = a)
  have cd : Consistent d := h.consequence (object_tautology _ (fun v => (eval_imp ..).mpr And.right))
  have power := (grand_coalition_iff (type_laws names cube cd) (finite_alphabet _) X).mpr ⟨a,rfl,allowed⟩
  have sign : Provable (imp d (step (grand n) (tau names X))) :=
    object_tautology _ (fun v => (eval_imp ..).mpr (power v))
  have toEX := from_one (ex_grand (tau names X) (tau_state ..))
    (b:=imp (step (grand n) (tau names X)) (ex (tau names X)))
    (by simp only [eval_iffF,eval_imp]; exact fun _ law => law.mpr)
  have literal : Provable (imp (tau (n:=n) names X) (letter names a)) :=
    object_tautology _ (fun v => (eval_imp ..).mpr (fun hx =>
      (letter_correct ..).mpr ((tau_correct ..).mp hx)))
  have both : Provable (imp (conj base d) (conj (ax fixed) (ex (letter names a)))) :=
    from_two update (chain (chain sign toEX) (map_EX literal)) (by simp only [eval_imp,eval_conj]; grind)
  have edge := chain both (mix_AX_EX fixed (letter names a))
  exact ⟨edge,consistent_of_EX h edge⟩

/-- Finite disjunction elimination for all consistent one-step refinements.
A counterexample to the implication itself admits a fine refinement. -/
theorem by_refinements (names : List Nat) (base result : F)
    (each : ∀ d∈cubes (tests names), Consistent (conj base d) →
      Provable (imp (conj base d) result)) : Provable (imp base result) := by
  classical
  apply Classical.byContradiction
  intro denied
  have counter : Consistent (conj base (neg result)) := denied
  obtain ⟨d,mem,h⟩ := refine_type counter names
  have sub : Consistent (conj base d) := h.consequence (object_tautology _
    (by simp only [eval_imp,eval_conj]; grind))
  exact h (from_one (each d mem sub) (by simp only [eval_neg,eval_imp,eval_conj]; grind))

/-- Equation (c-10.1) for a chosen reply to every fine refinement. -/
theorem response_step (names : List Nat) (base fixed target : F) (update : Provable (imp base (ax fixed)))
    (response : ∀ d∈cubes (tests names), Consistent (conj base d) →
      ∃ a : BitVec names.length, support (powers names d) a ∧ Provable (imp (conj fixed (letter names a)) target)) :
    Provable (imp base (ex target)) := by
  apply by_refinements names
  intro d mem consistent
  obtain ⟨a,allowed,belongs⟩ := response d mem consistent
  exact chain (supported_successor names mem consistent update a allowed).1 (map_EX belongs)

end ATLstar.FineTypes
