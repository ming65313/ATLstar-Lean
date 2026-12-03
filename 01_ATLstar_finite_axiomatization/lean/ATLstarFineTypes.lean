import ATLstarCanonicalTypes
import ATLstarConsistency
import ATLstarGameForm

/-! The finite target formulas and the complete one-step descriptions of c7. -/
namespace ATLstar.FineTypes
open Formula BooleanReasoning CanonicalTypes Effectivity
variable {n : Nat}
local notation "F" => Formula n

/-- Encode a subset of the valuations of a finite list of proposition letters. -/
def alphabet (p : Nat) := (List.range (2^p)).map (BitVec.ofNat p)

theorem alphabet_mem {p} (a : BitVec p) : a∈alphabet p :=
  List.mem_map.mpr ⟨a.toNat,List.mem_range.mpr a.isLt,by simp⟩

theorem finite_alphabet (p : Nat) : CGS.FinitelyMany (BitVec p) :=
  ⟨2^p,fun i => BitVec.ofNat _ i.val,fun a => ⟨⟨a.toNat,a.isLt⟩,by simp⟩⟩

def letter (names : List Nat) (a : BitVec names.length) : F :=
  (List.finRange names.length).foldr (fun (i : Fin names.length) tail =>
    conj (if a.getLsbD i then atom names[i] else neg (atom names[i])) tail) top

noncomputable def reading (names : List Nat) (v : F → Prop) : BitVec names.length := by
  classical
  exact (BitVec.ofBoolListLE (names.map (fun j => decide (v (atom j))))).cast (by simp)

theorem read_bit (names : List Nat) (v : F → Prop) (i : Fin names.length) :
    (reading names v).getLsbD i=true ↔ v (atom names[i]) := by
  classical
  simp only [reading,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  simp [i.isLt]

theorem letter_correct (names : List Nat) (a : BitVec names.length) (v : F → Prop) :
    eval v (letter names a) ↔ reading names v=a := by
  classical
  have bits (xs : List (Fin names.length)) :
      eval v (xs.foldr (fun (i : Fin names.length) tail =>
        conj (if a.getLsbD i then atom names[i] else neg (atom names[i])) tail) top) ↔
        ∀ i∈xs, (reading names v).getLsbD i=a.getLsbD i := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.foldr_cons,eval_conj,ih,List.forall_mem_cons]
      apply and_congr_left
      intro _
      have h := read_bit names v i
      cases ha : a.getLsbD i <;> cases hr : (reading names v).getLsbD i <;>
        simp_all [eval]
  rw [letter,bits]
  constructor
  · intro yes
    exact BitVec.eq_of_getElem_eq fun j hj => yes ⟨j,hj⟩ (List.mem_finRange _)
  · intro eq i _
    rw [eq]

theorem letter_state (names : List Nat) (a : BitVec names.length) :
    (letter (n:=n) names a).isState=true := by
  unfold letter
  induction List.finRange names.length with
  | nil => rfl
  | cons i xs ih =>
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,ih⟩
    split <;> rfl

noncomputable def tau (names : List Nat) (X : Target (BitVec names.length)) : F := by
  classical
  exact orList (((alphabet _).filter (fun a => decide (X a))).map (letter names))

theorem tau_correct (names : List Nat) (X : Target (BitVec names.length)) (v : F → Prop) :
    eval v (tau names X) ↔ X (reading names v) := by
  classical
  simp only [tau,eval_orList,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨a,⟨_,ha⟩,rfl⟩,occurs⟩
    exact (letter_correct .. |>.mp occurs) ▸ ha
  · intro yes
    exact ⟨_,⟨_,⟨alphabet_mem _,yes⟩,rfl⟩,(letter_correct ..).mpr rfl⟩

theorem tau_state (names : List Nat) (X : Target (BitVec names.length)) :
    (tau (n:=n) names X).isState=true := by
  classical
  have valid (xs : List F) (ok : ∀ a∈xs, a.isState=true) : (orList xs).isState=true := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      cases xs with
      | nil => exact ok a (by simp)
      | cons b bs =>
        change (a.isState && (orList (b::bs)).isState)=true
        exact Bool.and_eq_true_iff.mpr ⟨ok a (by simp),ih (fun _ h => ok _ (List.mem_cons_of_mem _ h))⟩
  apply valid
  intro f hf
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hf
  exact letter_state names a

/-- Enumerate all coalition/target tests, including the empty coalition and empty target. -/
noncomputable def tests (names : List Nat) : List F :=
  let pool := alphabet names.length
  (List.finRange (Reports.catalog (n:=n) pool).length).map fun b =>
    step (Reports.group pool b) (tau names (Reports.target pool b))

theorem test_mem (names : List Nat) (c : Coalition n) (X : Target (BitVec names.length)) :
    step c (tau names X)∈tests names := by
  obtain ⟨b,hc,hX⟩ := Reports.code_for (pool:=alphabet names.length) alphabet_mem c X
  exact List.mem_map.mpr ⟨b,List.mem_finRange b,by rw [hc,hX]⟩

/-- c7-1 at a chosen initial number: select a concrete current letter
while preserving every formula in the initial consistent description. -/
theorem choose_letter {base : F} (consistent : Consistent base) (names : List Nat) :
    ∃ a : BitVec names.length, Consistent (conj base (letter names a)) := by
  let descriptions := (alphabet names.length).map (letter (n:=n) names)
  have cover : Provable (orList descriptions) := by
    apply object_tautology
    intro v
    exact (eval_orList ..).mpr ⟨_,List.mem_map.mpr ⟨_,alphabet_mem _,rfl⟩,
      (letter_correct names (reading names v) v).mpr rfl⟩
  have joined := consistent.consequence (cover.mp (object_tautology (imp (orList descriptions)
    (imp base (conj base (orList descriptions)))) (by simp only [eval_imp,eval_conj]; grind)))
  obtain ⟨_,mem,h⟩ := Consistent.choose_disjunct descriptions joined
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨a,h⟩

theorem refine_type {base : F} (consistent : Consistent base) (names : List Nat) :
    ∃ d∈cubes (tests names), Consistent (conj base d) := by
  classical
  have coverProof : Provable (orList (cubes (tests (n:=n) names))) := by
    apply object_tautology
    intro v
    apply (eval_orList ..).mpr
    generalize tests (n:=n) names = xs
    induction xs with
    | nil => exact ⟨top,by simp [cubes],eval_top v⟩
    | cons a xs ih =>
      obtain ⟨d,mem,hd⟩ := ih
      by_cases yes : eval v a
      · exact ⟨_,mem_cubes.mpr ⟨d,mem,Or.inl rfl⟩,⟨yes,hd⟩⟩
      · exact ⟨_,mem_cubes.mpr ⟨d,mem,Or.inr rfl⟩,⟨yes,hd⟩⟩
  apply Consistent.choose_disjunct
  apply consistent.consequence
  exact coverProof.mp (object_tautology _ (by simp only [eval_imp,eval_conj]; exact fun _ h b => ⟨b,h⟩))

end ATLstar.FineTypes
