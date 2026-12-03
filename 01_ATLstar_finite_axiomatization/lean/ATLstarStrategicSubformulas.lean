import ATLstarStrategicGoal

/-! Locate an innermost strategic subformula and mark all its occurrences
without modifying previously produced witness conditions (c6-3). -/
namespace ATLstar.StrategicGoal
open Formula
variable {n : Nat}
local notation "F" => Formula n

def strategicParts : F → List F
  | .atom _ | .bot => []
  | .can c f => can c f :: strategicParts f
  | .neg f | .nextTime f => strategicParts f
  | .conj f g | .untilF f g => strategicParts f ++ strategicParts g

theorem innermost (a : F) : strategicParts a=[] ∨
    ∃ c g, can c g∈strategicParts a ∧ strategicParts g=[] := by
  induction a with
  | atom | bot => exact Or.inl rfl
  | neg a ih | nextTime a ih => exact ih
  | can c g ih =>
    right
    rcases ih with none | ⟨e,b,mem,pure⟩
    · exact ⟨c,g,by simp [strategicParts],none⟩
    · exact ⟨e,b,List.mem_cons_of_mem _ mem,pure⟩
  | conj a b ia ib | untilF a b ia ib =>
    rcases ia with empty | ⟨e,g,mem,pure⟩
    · rcases ib with empty' | ⟨e,g,mem,pure⟩
      · exact Or.inl (by simp [strategicParts,empty,empty'])
      · exact Or.inr ⟨e,g,List.mem_append_right _ mem,pure⟩
    · exact Or.inr ⟨e,g,List.mem_append_left _ mem,pure⟩

def mark (target : F) (name : Nat) : F → F
  | .atom j => atom j
  | .bot => bot
  | .can c a => if can c a=target then atom name else can c (mark target name a)
  | .neg a => neg (mark target name a)
  | .nextTime a => nextTime (mark target name a)
  | .conj a b => conj (mark target name a) (mark target name b)
  | .untilF a b => untilF (mark target name a) (mark target name b)

theorem mark_decreases (target : F) (name) (a : F) :
    (strategicParts (mark target name a)).length≤(strategicParts a).length ∧
    (target∈strategicParts a → (strategicParts (mark target name a)).length<(strategicParts a).length) := by
  induction a with
  | atom | bot => simp [mark,strategicParts]
  | neg a ih | nextTime a ih => exact ih
  | can c a ih =>
    by_cases eq : can c a=target
    · simp [mark,eq,strategicParts]
    · simp only [mark,eq,↓reduceIte,strategicParts,List.length_cons,List.mem_cons]
      exact ⟨by omega,fun h => by have lt := ih.2 (h.resolve_left (Ne.symm eq)); omega⟩
  | conj a b ia ib | untilF a b ia ib =>
    simp only [mark,strategicParts,List.length_append,List.mem_append]
    exact ⟨by omega,fun h => h.elim (fun ha => by have := ia.2 ha; omega) (fun hb => by have := ib.2 hb; omega)⟩

theorem mark_state (a target : F) (name) : (mark target name a).isState=a.isState := by
  induction a with
  | atom | bot | nextTime | untilF => rfl
  | can c f ih => unfold mark; split <;> rfl
  | neg a ia => exact ia
  | conj a b ia ib => simp only [mark,isState,ia,ib]

theorem plug_fresh (a : F) (hole) (value : F) (fresh : hole∉a.letters) : plug a hole value=a := by
  induction a with
  | atom j => have ne : j≠hole := by simpa [letters,eq_comm] using fresh
              simp [plug,subst,ne]
  | bot => rfl
  | neg a ia => exact congrArg neg (ia fresh)
  | can c a ia => exact congrArg (can c) (ia fresh)
  | nextTime a ia => exact congrArg nextTime (ia fresh)
  | conj a b ia ib | untilF a b ia ib =>
    have l := ia (fun h => fresh (List.mem_append_left _ h))
    have r := ib (fun h => fresh (List.mem_append_right _ h))
    first | change conj _ _=conj _ _ | change untilF _ _=untilF _ _
    first | exact congr (congrArg conj l) r | exact congr (congrArg untilF l) r

/-- Filling the marked holes restores the old syntax or produces the new
candidate formula, depending on the value being inserted. -/
theorem fill_mark (a target : F) (hole name : Nat) (fresh : hole∉a.letters) :
    plug (mark target hole a) hole target=a ∧
    plug (mark target hole a) hole (atom name)=mark target name a := by
  induction a with
  | atom j =>
    have h : j≠hole := by simpa [letters,eq_comm] using fresh
    simp [mark,plug,subst,h]
  | bot => exact ⟨rfl,rfl⟩
  | can c a ih =>
    by_cases eq : can c a=target
    · simp [mark,eq,plug,subst]
    · rcases ih fresh with ⟨restore,rename⟩
      simp only [mark,eq,↓reduceIte]
      exact ⟨congrArg (can c) restore,congrArg (can c) rename⟩
  | neg a ih => exact ⟨congrArg neg (ih fresh).1,congrArg neg (ih fresh).2⟩
  | nextTime a ih => exact ⟨congrArg nextTime (ih fresh).1,congrArg nextTime (ih fresh).2⟩
  | conj a b ia ib | untilF a b ia ib =>
    obtain ⟨l,l'⟩ := ia (fun h => fresh (List.mem_append_left _ h))
    obtain ⟨r,r'⟩ := ib (fun h => fresh (List.mem_append_right _ h))
    constructor <;> first | change conj _ _=conj _ _ | change untilF _ _=untilF _ _
    all_goals first | exact congr (congrArg conj l) r | exact congr (congrArg conj l') r'
                    | exact congr (congrArg untilF l) r | exact congr (congrArg untilF l') r'

def IsBoolean : F → Prop
  | .atom _ | .bot => True
  | .neg a => IsBoolean a
  | .conj a b => IsBoolean a ∧ IsBoolean b
  | _ => False

theorem boolean_of_state (a : F) (state : a.isState=true) (pure : strategicParts a=[]) : IsBoolean a := by
  induction a with
  | atom | bot => trivial
  | nextTime | untilF => cases state
  | can => cases pure
  | neg a ia => exact ia state pure
  | conj a b ia ib =>
    have both := List.append_eq_nil_iff.mp pure
    exact ⟨ia (Bool.and_eq_true_iff.mp state).1 both.1,ib (Bool.and_eq_true_iff.mp state).2 both.2⟩

theorem atomic_inputs (a : F) (pure : strategicParts a=[]) (b : F) (mem : b∈inputs a) : ∃ j,b=atom j := by
  induction a with
  | atom j => exact ⟨j,by simpa [inputs] using mem⟩
  | bot => cases mem
  | can => cases pure
  | neg a ia | nextTime a ia => exact ia pure mem
  | conj a b ia ib | untilF a b ia ib =>
    have both := List.append_eq_nil_iff.mp pure
    exact (List.mem_append.mp mem).elim (ia both.1) (ib both.2)

end ATLstar.StrategicGoal
