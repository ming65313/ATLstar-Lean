import ATLstarLocalTruth

/-! Boolean memory inputs implementing a deterministic numbering update.
The initial all-zero code may denote any chosen initial number. -/
namespace ATLstar.FineTypes
open Formula BooleanReasoning ModalDerivations StrategicGoal
variable {n : Nat}
local notation "F" => Formula n

theorem letter_boolean (names : List Nat) (a : BitVec names.length) : IsBoolean (letter (n:=n) names a) := by
  unfold letter
  induction List.finRange names.length with
  | nil => trivial
  | cons i xs ih =>
    constructor
    · split <;> trivial
    · exact ih

theorem tau_boolean (names : List Nat) (X : Effectivity.Target (BitVec names.length)) : IsBoolean (tau (n:=n) names X) := by
  classical
  have lists (fs : List F) (ok : ∀ f∈fs, IsBoolean f) : IsBoolean (orList fs) := by
    induction fs with
    | nil => trivial
    | cons a fs ih =>
      cases fs with
      | nil => exact ok a (by simp)
      | cons b bs =>
        exact ⟨ok a (by simp),ih (fun f h => ok f (List.mem_cons_of_mem _ h))⟩
  apply lists
  intro f hf
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hf
  exact letter_boolean names a

theorem IsBoolean_memory {a : F} (ok : IsBoolean a) (bits : List Nat) : memoryTest bits a=true := by
  induction a with
  | atom | bot => rfl
  | neg a ih => exact ih ok
  | conj a b ia ib => exact Bool.and_eq_true_iff.mpr ⟨ia ok.1,ib ok.2⟩
  | _ => cases ok

structure Register (S : Type) where
  names : List Nat
  bits : List Nat
  distinct : bits.Nodup
  encode : S → BitVec bits.length
  decode : BitVec bits.length → S
  restore : ∀ s, decode (encode s)=s
  change : BitVec names.length → S

namespace Register
variable {S : Type} (R : Register S)
abbrev Pos := Fin R.bits.length

noncomputable def bitInput (j : R.Pos) : F :=
  tau R.names (fun a => (R.encode (R.change a)).getLsbD j=true)

noncomputable def number (i : S) : F := tau R.bits (fun b => R.decode b=i)

noncomputable def updates : List (Nat × F) :=
  (List.finRange R.bits.length).map fun j => (R.bits[j],R.bitInput j)

theorem keys : (R.updates (n:=n)).map Prod.fst=R.bits := by
  apply List.ext_getElem
  · simp [updates]
  · intro j hj hj'
    simp [updates]

def bitLaw (entry : Nat × F) :=
  conj (imp entry.2 (ax (atom entry.1))) (imp (neg entry.2) (ax (neg (atom entry.1))))

noncomputable def laws : F := andList (R.updates.map bitLaw)

theorem memory_eq : memoryCondition (R.updates (n:=n)) =
    conj (andList (R.bits.map (fun p => neg (atom p)))) (ag R.laws) := by
  unfold memoryCondition
  rw [R.keys]
  rfl

theorem admissible (a : F) (state : a.isState=true) (apart : ∀ x∈a.letters,x∉R.bits) :
    memoryClause R.updates a=some ([imp (memoryCondition R.updates) a],a) := by
  have ok : R.updates.all (fun x : Nat × F => memoryTest R.bits x.2)=true := by
    apply List.all_eq_true.mpr
    intro entry he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact IsBoolean_memory (tau_boolean ..) _
  have fresh : avoids a R.bits=true := by simpa [avoids] using apart
  simp [memoryClause,R.keys,R.distinct,state,fresh,ok]

theorem initial_number : Entails (memoryCondition (R.updates (n:=n))) (R.number (R.decode 0)) := by
  rw [R.memory_eq]
  apply object_tautology
  intro v
  apply (eval_imp ..).mpr
  intro now
  apply (tau_correct ..).mpr
  apply congrArg R.decode
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hb := (eval_andList ..).mp now.1 _ (List.mem_map.mpr ⟨R.bits[j],List.getElem_mem hj,rfl⟩)
  have no : ¬ v (atom R.bits[j]) := hb
  have bit := read_bit R.bits v ⟨j,hj⟩
  change _ ↔ v (atom R.bits[j]) at bit
  change (reading R.bits v).getLsbD j=(0 : BitVec R.bits.length).getLsbD j
  calc
    _ = false := Bool.eq_false_iff.mpr (fun yes => no (bit.mp yes))
    _ = (0 : BitVec R.bits.length).getLsbD j := by simp

private theorem law_for (j : R.Pos) : Entails (R.laws (n:=n)) (bitLaw (R.bits[j],R.bitInput j)) :=
  project_item (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩,rfl⟩)

def literal (bits : List Nat) (code : BitVec bits.length) (j : Fin bits.length) : F :=
  if code.getLsbD j then atom bits[j] else neg (atom bits[j])

theorem next_bit (a : BitVec R.names.length) (j : R.Pos) :
    Entails (conj (R.laws (n:=n)) (letter R.names a)) (ax (literal R.bits (R.encode (R.change a)) j)) := by
  have rule := R.law_for (n:=n) j
  by_cases yes : (R.encode (R.change a)).getLsbD j=true
  · rw [literal,ite_eq_left yes]
    apply from_one rule
    intro v law
    apply (eval_imp ..).mpr
    intro src
    have here := (letter_correct ..).mp src.2
    have setBit : eval v (R.bitInput j) := (tau_correct ..).mpr (here.symm ▸ yes)
    exact (eval_imp ..).mp (((eval_imp ..).mp law src.1).1) setBit
  · rw [literal,ite_eq_right yes]
    apply from_one rule
    intro v law
    apply (eval_imp ..).mpr
    intro src
    have here := (letter_correct ..).mp src.2
    have clear : ¬ eval v (R.bitInput j) := fun bit => yes (here ▸ (tau_correct ..).mp bit)
    exact (eval_imp ..).mp (((eval_imp ..).mp law src.1).2) clear

theorem next_number (a : BitVec R.names.length) :
    Entails (conj (R.laws (n:=n)) (letter R.names a)) (ax (R.number (R.change a))) := by
  let src : F := conj R.laws (letter R.names a)
  let code := R.encode (R.change a)
  have fold (js : List R.Pos) : Entails src (ax (js.foldr (fun j rest => conj (literal R.bits code j) rest) top)) := by
    induction js with
    | nil =>
      exact under_theorem _ (.base .c1 bot bot bot 0 0 rfl)
    | cons j xs ih =>
      exact chain (pair_under (R.next_bit a j) ih)
        (chain (combine_A ..) (map_A (combine_X ..)))
  have codeStep : Entails src (ax (letter R.bits code)) := fold (List.finRange _)
  apply chain codeStep
  apply map_A
  apply map_X
  apply object_tautology
  intro v
  exact (eval_imp ..).mpr (fun h => (tau_correct ..).mpr
    ((congrArg R.decode ((letter_correct ..).mp h)).trans (R.restore _)))

end Register
end ATLstar.FineTypes
