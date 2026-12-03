import ATLstarTypeModel
import ATLstarNormalRealization

/-! Read every Boolean combination of one-step tests in the finite type
model, including tests whose target is an arbitrary Boolean formula (c11-2). -/
namespace ATLstar.FineTypes
open Formula BooleanReasoning ModalDerivations CanonicalTypes StrategicGoal
variable {n m : Nat}
local notation "F" => Formula n

abbrev Covered (names : List Nat) (a : F) := ∀ j∈a.letters,j∈names

def booleanTarget (names : List Nat) (a : F) (bits : BitVec names.length) :=
  eval (fun f => match f with
    | atom j => bits.getLsbD (names.idxOf j)=true
    | _ => False) a

theorem read_name {names : List Nat} (v : F → Prop) {j : Nat} (mem : j∈names) :
    (reading names v).getLsbD (names.idxOf j)=true ↔ v (atom j) := by
  have bound := List.idxOf_lt_length_of_mem mem
  have bit := read_bit names v ⟨_,bound⟩
  change _ ↔ v (atom names[names.idxOf j]) at bit
  simpa only [List.getElem_idxOf] using bit

theorem boolean_reading (names : List Nat) (a : F) (plain : IsBoolean a) (cover : Covered names a) (v) :
    booleanTarget names a (reading names v) ↔ eval v a := by
  induction a with
  | atom j => exact read_name v (cover j (by simp [letters]))
  | bot => rfl
  | can | nextTime | untilF => cases plain
  | neg a ih => exact not_congr (ih plain cover)
  | conj a b ia ib =>
    exact and_congr (ia plain.1 (fun j h => cover j (List.mem_append_left _ h)))
      (ib plain.2 (fun j h => cover j (List.mem_append_right _ h)))

noncomputable def canonicalTests (names : List Nat) : F → F
  | .atom j => atom j
  | .bot => bot
  | .neg a => neg (canonicalTests names a)
  | .conj a b => conj (canonicalTests names a) (canonicalTests names b)
  | .can c (.nextTime b) => step c (tau names (booleanTarget names b))
  | _ => bot

theorem canonical_equiv (names : List Nat) (a : F) (localOK : IsLocal a) (cover : Covered names a) :
    Provable (iffF a (canonicalTests names a)) := by
  induction a with
  | atom | bot => exact object_tautology _ (by simp [canonicalTests])
  | nextTime | untilF => cases localOK
  | neg a ih => exact from_one (ih localOK cover) (fun _ h => (eval_iffF ..).mpr (not_congr ((eval_iffF ..).mp h)))
  | conj a b ia ib =>
    apply from_two (ia localOK.1 (fun j h => cover j (List.mem_append_left _ h)))
      (ib localOK.2 (fun j h => cover j (List.mem_append_right _ h)))
    exact fun _ ha hb => (eval_iffF ..).mpr (and_congr ((eval_iffF ..).mp ha) ((eval_iffF ..).mp hb))
  | can c b _ =>
    cases b with
    | nextTime b =>
      have eq (v) := (tau_correct names (booleanTarget names b) v).trans (boolean_reading names b localOK cover v)
      have toTarget : Entails b (tau names (booleanTarget names b)) :=
        object_tautology _ (fun v => (eval_imp ..).mpr (eq v).mpr)
      have ofTarget : Entails (tau names (booleanTarget names b)) b :=
        object_tautology _ (fun v => (eval_imp ..).mpr (eq v).mp)
      exact (map_step c (IsBoolean.state localOK) (tau_state ..) toTarget).pair
        (map_step c (tau_state ..) (IsBoolean.state localOK) ofTarget)
    | _ => cases localOK

namespace TypeContext
variable (D : TypeContext n m) (choose : (v : D.Coarse) → D.Fine v) (initial : D.Coarse)
abbrev fineDescription (s : Sigma D.Fine) := conj (D.description s.1.val) s.2.val

private theorem canonical_truth (nd : D.names.Nodup) (w : (D.data choose initial).model.Path) (k)
    (v : F → Prop) (assignment : eval v (D.fineDescription (w.val k)))
    (a : F) (valid : IsLocal a) (cover : Covered D.names a) :
    eval v (canonicalTests D.names a) ↔ (D.data choose initial).model.Holds (canonicalTests D.names a) w k := by
  induction a with
  | atom j =>
    have bits := (letter_correct ..).mp assignment.1.2
    have key := read_name v (cover j (by simp [letters]))
    rw [bits] at key
    exact key.symm
  | bot => rfl
  | neg a ia => exact not_congr (ia valid cover)
  | conj a b ia ib =>
    exact and_congr (ia valid.1 (fun j h => cover j (List.mem_append_left _ h)))
      (ib valid.2 (fun j h => cover j (List.mem_append_right _ h)))
  | nextTime | untilF => cases valid
  | can c b _ =>
    cases b with
    | nextTime b =>
      let X := booleanTarget D.names b
      exact (decides (w.val k).2.property.1 (test_mem D.names c X) v assignment.2).symm.trans
        (D.step_truth choose initial nd w k c X).symm
    | _ => cases valid

/-- Local truth at any fine type is equivalent to syntactic consistency
after adjoining the formula to the complete fine description. -/
theorem local_truth (nd : D.names.Nodup) (w : (D.data choose initial).model.Path) (k) (a : F)
    (localOK : IsLocal a) (cover : Covered D.names a) :
    (D.data choose initial).model.Holds a w k ↔ Consistent (conj (D.fineDescription (w.val k)) a) := by
  classical
  let s := w.val k
  let M := (D.data choose initial).model
  have equiv := canonical_equiv D.names a localOK cover
  have actual := (M.holds_iff ..).mp (provable_valid equiv M w k)
  constructor
  · intro h deny
    obtain ⟨v,src,both⟩ := world_for s.2.property.2 (equiv.pair deny)
    have encoded := (D.canonical_truth choose initial nd w k v src a localOK cover).mpr (actual.mp h)
    exact both.2 ⟨src,((eval_iffF ..).mp both.1).mpr encoded⟩
  · intro h
    obtain ⟨v,atSource,yes⟩ := world_for h equiv
    exact actual.mpr ((D.canonical_truth choose initial nd w k v atSource.1 a localOK cover).mp
      (((eval_iffF ..).mp yes).mp atSource.2))

theorem invariant_local (nd : D.names.Nodup) (w : (D.data choose initial).model.Path) (k) (a : F)
    (localOK : IsLocal a) (cover : Covered D.names a) (forces : Entails D.invariant a) :
    (D.data choose initial).model.Holds a w k := by
  apply (D.local_truth choose initial nd w k a localOK cover).mpr
  let s := w.val k
  have base : Entails (D.fineDescription s) D.invariant :=
    object_tautology _ (fun _ => (eval_imp ..).mpr (fun h => h.1.1.1))
  exact s.2.property.2.consequence (pair_under (entails_self _) (chain base forces))

end TypeContext
end ATLstar.FineTypes
