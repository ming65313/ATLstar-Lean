import ATLstarTypeSuccessors
import ATLstarParity

/-! The coarse and fine vertices of c10-1. Membership in either vertex set
is syntactic consistency. The numbering update is the one-step conclusion
used from c6-4. -/
namespace ATLstar.FineTypes
open Formula BooleanReasoning CanonicalTypes Effectivity ModalDerivations
variable {n m : Nat}

structure TypeContext (n m : Nat) where
  names : List Nat
  invariant : Formula n
  numberTest : Fin m → Formula n
  nextNumber : Fin m → BitVec names.length → Fin m
  update : ∀ i a, Provable (imp (conj (conj invariant (numberTest i)) (letter names a))
    (ax (conj invariant (numberTest (nextNumber i a)))))

namespace TypeContext
variable (D : TypeContext n m)
abbrev Label := BitVec D.names.length

def description (v : Fin m × D.Label) :=
  conj (conj D.invariant (D.numberTest v.1)) (letter D.names v.2)

abbrev Coarse := {v : Fin m × D.Label // Consistent (D.description v)}
abbrev Fine (v : D.Coarse) := {d : Formula n // d∈cubes (tests D.names) ∧ Consistent (conj (D.description v.val) d)}
abbrev Node := Sum D.Coarse (Sigma D.Fine)

theorem initially {i : Fin m} {initial : Formula n}
    (h : Consistent (conj initial (conj D.invariant (D.numberTest i)))) :
    ∃ v : D.Coarse, v.val.1=i ∧ Consistent (conj initial (D.description v.val)) := by
  obtain ⟨a,ha⟩ := choose_letter h D.names
  have joined : Consistent (conj initial (D.description (i,a))) :=
    ha.consequence (object_tautology _ (by simp only [description,eval_imp,eval_conj]; grind))
  have coarse := joined.consequence (object_tautology (imp (conj initial (D.description (i,a))) (D.description (i,a)))
    (fun v => (eval_imp ..).mpr And.right))
  exact ⟨⟨(i,a),coarse⟩,rfl,joined⟩

theorem fine_exists (v : D.Coarse) : Nonempty (D.Fine v) := by
  obtain ⟨d,mem,h⟩ := refine_type v.property D.names
  exact ⟨⟨d,mem,h⟩⟩

def allowed {v : D.Coarse} (e : D.Fine v) := support (powers D.names e.val)

theorem local_laws {v : D.Coarse} (e : D.Fine v) : Laws (powers D.names e.val) :=
  type_laws _ e.property.1 (e.property.2.consequence (object_tautology _ (fun _ => (eval_imp ..).mpr And.right)))

theorem some_label {v : D.Coarse} (e : D.Fine v) : ∃ a, D.allowed e a :=
  support_nonempty (D.local_laws e) (finite_alphabet _)

def advance (v : D.Coarse) (a : D.Label) : Fin m × D.Label := (D.nextNumber v.val.1 v.val.2,a)

def successor {v : D.Coarse} (e : D.Fine v) (a : D.Label) (h : D.allowed e a) : D.Coarse :=
  ⟨D.advance v a,(supported_successor D.names e.property.1 e.property.2 (D.update ..) a h).2⟩

def edge : D.Node → D.Node → Prop
  | .inl v, .inr ⟨w,_⟩ => v=w
  | .inr ⟨v,e⟩, .inl w => ∃ a, D.allowed e a ∧ D.advance v a=w.val
  | _,_ => False

def arena : Game.Arena D.Node where
  owner := Sum.elim (fun _ => false) (fun _ => true)
  edge := D.edge
  serial s := by
    cases s with
    | inl v => obtain ⟨e⟩ := D.fine_exists v; exact ⟨.inr ⟨v,e⟩,rfl⟩
    | inr f =>
      obtain ⟨v,e⟩ := f
      obtain ⟨a,h⟩ := D.some_label e
      exact ⟨.inl (D.successor e a h),a,h,rfl⟩

def priority : D.Node → Fin m
  | .inl v => v.val.1
  | .inr ⟨v,_⟩ => v.val.1

private theorem finite_list {A : Type} (xs : List A) (full : ∀ a, a∈xs) : CGS.FinitelyMany A :=
  ⟨xs.length,xs.get,fun a => List.mem_iff_get.mp (full a)⟩

private noncomputable def select {A : Type} (xs : List A) (P : A → Prop) : List {x // P x} := by
  classical
  exact xs.filterMap (fun x => if h : P x then some ⟨x,h⟩ else none)

private theorem selected {A : Type} {P : A → Prop} (xs : List A) (x : Subtype P)
    (mem : x.val∈xs) : x∈select xs P := by
  classical
  exact List.mem_filterMap.mpr ⟨x.val,mem,by simp [x.property]⟩

noncomputable def coarseList : List D.Coarse :=
  select ((List.finRange m).flatMap (fun i => (alphabet _).map (fun a => (i,a)))) _

theorem coarse_mem (v : D.Coarse) : v∈D.coarseList := by
  apply selected
  exact List.mem_flatMap.mpr ⟨v.val.1,List.mem_finRange _,List.mem_map.mpr ⟨_,alphabet_mem v.val.2,rfl⟩⟩

noncomputable def fineList (v : D.Coarse) : List (D.Fine v) := select (cubes (tests D.names)) _

theorem fine_mem {v : D.Coarse} (e : D.Fine v) : e∈D.fineList v := selected _ e e.property.1

noncomputable def finePairs := D.coarseList.flatMap fun v => (D.fineList v).map (Sigma.mk v)

theorem pair_mem (s : Sigma D.Fine) : s∈D.finePairs := by
  obtain ⟨v,e⟩ := s
  exact List.mem_flatMap.mpr ⟨v,D.coarse_mem v,List.mem_map.mpr ⟨e,D.fine_mem e,rfl⟩⟩

theorem finite_pairs : CGS.FinitelyMany (Sigma D.Fine) := finite_list D.finePairs D.pair_mem

theorem finite_nodes : CGS.FinitelyMany D.Node := by
  let pairs := D.finePairs
  apply finite_list ((D.coarseList.map Sum.inl) ++ pairs.map Sum.inr)
  intro node
  cases node with
  | inl v => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,D.coarse_mem v,rfl⟩)
  | inr s => exact List.mem_append_right _ (List.mem_map.mpr ⟨s,D.pair_mem s,rfl⟩)

/-- Both positions of one round carry the number of the same coarse type. -/
def interleave (v : Nat → D.Coarse) (e : (k : Nat) → D.Fine (v k)) (j : Nat) : D.Node :=
  if j%2=0 then .inl (v (j/2)) else .inr ⟨v (j/2),e (j/2)⟩

@[simp] theorem interleave_even (v) (e) (k) : D.interleave v e (2*k) = .inl (v k) := by
  simp [interleave]

@[simp] theorem interleave_odd (v) (e) (k) : D.interleave v e (2*k+1) = .inr ⟨v k,e k⟩ := by
  have half : (2*k+1)/2=k := by omega
  have odd : ¬(2*k+1)%2=0 := by omega
  simp only [interleave,ite_eq_right odd]
  exact congrArg (fun j => (Sum.inr ⟨v j,e j⟩ : D.Node)) half

theorem round_parity (v) (e) (side : Nat → Bool) (p : Bool) :
    Game.ParityWin (fun a => (D.priority a).val) side p (D.interleave v e) ↔
      Game.ParityWin (fun a : D.Coarse => a.val.1.val) side p v := by
  have recurs (c : Nat) : Game.Recurs (fun j => (D.priority (D.interleave v e j)).val=c) ↔
      Game.Recurs (fun j => (v j).val.1.val=c) := by
    have eq (j) : D.priority (D.interleave v e j)=(v (j/2)).val.1 := by unfold interleave; split <;> rfl
    constructor
    · intro h j
      obtain ⟨t,le,yes⟩ := h (2*j)
      exact ⟨t/2,by omega,by simpa only [eq] using yes⟩
    · intro h j
      obtain ⟨t,le,yes⟩ := h j
      exact ⟨2*t,by omega,by simpa [priority] using yes⟩
  simp only [Game.ParityWin,recurs]

end TypeContext
end ATLstar.FineTypes
