import ATLstarFineTypes
import ATLstarModalDerivations

/-! Derive the one-step powers of a consistent signed description from the
object axioms C1--C4 and the coalition monotonicity rule. -/
namespace ATLstar.FineTypes
open Formula BooleanReasoning CanonicalTypes Effectivity
variable {n : Nat}
local notation "F" => Formula n

open ModalDerivations

theorem world_for {d : F} (consistent : Consistent d) {a : F} (law : Provable a) :
    ∃ v, eval v d ∧ eval v a := by
  classical
  apply Classical.byContradiction
  intro none
  apply consistent
  apply law.mp
  apply object_tautology
  exact fun v => (eval_imp ..).mpr (fun yes hd => none ⟨v,hd,yes⟩)

/-- The sign assigned by a fine type to a one-step test. -/
noncomputable def powers (names : List Nat) (d : F) (c : Coalition n)
    (X : Target (BitVec names.length)) := Member d (step c (tau names X))

theorem type_laws (names : List Nat) {d : F} (cube : d∈cubes (tests names))
    (consistent : Consistent d) : Laws (powers names d) := by
  classical
  have sign (v : F → Prop) (dv : eval v d) (c : Coalition n) (X : Target (BitVec names.length)) :
      powers names d c X ↔ eval v (step c (tau names X)) :=
    decides cube (test_mem names c X) v dv
  have promote {c : Coalition n} {X Y : Target (BitVec names.length)} (inc : Included X Y) :
      Provable (imp (step c (tau names X)) (step c (tau names Y))) :=
    map_step c (tau_state ..) (tau_state ..) (object_tautology _ (fun v =>
      (eval_imp ..).mpr (fun h => (tau_correct ..).mpr (inc _ ((tau_correct ..).mp h)))))
  constructor
  · intro c
    have yes : Provable (step c (top : F)) := .base .c1 bot bot bot c 0 rfl
    have goal : Provable (step c (tau names whole)) :=
      yes.mp (map_step c rfl (tau_state ..) (object_tautology _ (fun v =>
        (eval_imp ..).mpr (fun _ => (tau_correct ..).mpr True.intro))))
    obtain ⟨v,dv,h⟩ := world_for consistent goal
    exact (sign v dv c whole).mpr h
  · intro c bad
    have no : Provable (neg (step c (bot : F))) := .base .c2 bot bot bot c 0 rfl
    have reduce : Provable (imp (step c (tau names empty)) (step c bot)) :=
      map_step c (tau_state ..) rfl (object_tautology _ (fun v =>
        (eval_imp ..).mpr (fun h => ((tau_correct ..).mp h : False).elim)))
    obtain ⟨v,dv,h⟩ := world_for consistent (reduce.pair no)
    exact h.2 ((eval_imp ..).mp h.1 ((sign v dv c empty).mp bad))
  · intro c X Y included yes
    obtain ⟨v,dv,rule⟩ := world_for consistent (promote (c:=c) included)
    exact (sign v dv c Y).mpr ((eval_imp ..).mp rule ((sign v dv c X).mp yes))
  · intro c e X Y disjoint hx hy
    let a : F := tau names X
    let b : F := tau names Y
    have sa : a.isState=true := tau_state .. 
    have sb : b.isState=true := tau_state ..
    have merge : Provable (imp (conj (step c a) (step e b)) (step (c ||| e) (conj a b))) :=
      .base .c3 a b bot c e (by simp [axiomInstance,sa,sb,disjoint])
    have rewriteTarget : Provable (imp (step (c ||| e) (conj a b)) (step (c ||| e) (tau names (meet X Y)))) :=
      map_step _ (Bool.and_eq_true_iff.mpr ⟨sa,sb⟩) (tau_state ..) (object_tautology _ (fun v =>
        (eval_imp ..).mpr (fun h => (tau_correct ..).mpr ⟨(tau_correct ..).mp h.1,(tau_correct ..).mp h.2⟩)))
    obtain ⟨v,dv,h⟩ := world_for consistent (merge.pair rewriteTarget)
    exact (sign v dv _ _).mpr ((eval_imp ..).mp h.2 ((eval_imp ..).mp h.1
      ⟨(sign v dv c X).mp hx,(sign v dv e Y).mp hy⟩))
  · intro X absent
    let a : F := tau names X
    let complement : Target (BitVec names.length) := fun v => ¬ X v
    have sa : a.isState=true := tau_state ..
    have grandAxiom : Provable (imp (neg (step 0 (neg a))) (step (grand n) a)) :=
      .base .c4 a bot bot 0 0 (by simp [axiomInstance,sa,grand])
    have complementRule : Provable (imp (step 0 (neg a)) (step 0 (tau names complement))) :=
      map_step 0 sa (tau_state ..) (object_tautology _ (fun v => (eval_imp ..).mpr
        (fun h => (tau_correct ..).mpr (fun yes => h ((tau_correct ..).mpr yes)))))
    obtain ⟨v,dv,h⟩ := world_for consistent (grandAxiom.pair complementRule)
    apply (sign v dv _ _).mpr
    apply (eval_imp ..).mp h.1
    exact fun negStep => absent ((sign v dv 0 complement).mpr ((eval_imp ..).mp h.2 negStep))

/-- From a consistent coarse description choose a consistent fine refinement
and a finite table realizing all its positive and negative one-step signs. -/
theorem refine_with_game_form {base : F} (h : Consistent base) (names : List Nat) :
    ∃ d∈cubes (tests names), Consistent (conj base d) ∧
      ∃ T : GameForm n (BitVec names.length), (∀ joint, support (powers names d) (T.outcome joint)) ∧
        ∀ c X, T.Enforces c X ↔ powers names d c X := by
  obtain ⟨d,mem,hd⟩ := refine_type h names
  have cd : Consistent d := hd.consequence (object_tautology _ (fun v =>
    (eval_imp ..).mpr And.right))
  exact ⟨d,mem,hd,finite_game_form (type_laws names mem cd) (finite_alphabet _)⟩

end ATLstar.FineTypes
