import ATLstarCounterplay

/-! The fresh previous-vertex bits of c10-3 and the application of LC.
Rows may repeat the same underlying coarse vertex. -/
namespace ATLstar.CounterMemory
open Formula BooleanReasoning ModalDerivations StrategicGoal FineTypes FineTypes.Register
variable {n m : Nat}
local notation "F" => Formula n

structure Rows (n m : Nat) where
  source : Fin m → Formula n
  dest : Fin m → Formula n
  sourceBool : ∀ i, IsBoolean (source i)
  destBool : ∀ i, IsBoolean (dest i)

namespace Rows
variable (R : Rows n m) (base : Nat)

def name (base : Nat) (i : Fin m) := base+i.val
def cell (base : Nat) (i : Fin m) : F := atom (name base i)
def entries := (List.finRange m).map (fun i => (name base i,R.source i))
def region := orList ((List.finRange m).map R.source)
def zero := andList ((List.finRange m).map (fun i => neg (cell (n:=n) base i)))
def remembered := orList ((List.finRange m).map (fun i => conj (cell base i) (R.dest i)))
def admissible := conj R.region (disj (zero (n:=n) (m:=m) base) (R.remembered base))
def kernel := andList ((R.entries base).map bitLaw)
def linear := andList ((R.entries base).map linearBit)
def gamma := conj (always R.region) (always (andList ((List.finRange m).map (fun i => imp (R.source i) (nextTime (R.dest i))))))

theorem bool_andList (xs : List F) (ok : ∀ a∈xs,IsBoolean a) : IsBoolean (andList xs) := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => exact ok a (by simp)
    | cons b bs => exact ⟨ok a (by simp),ih (fun f h => ok f (List.mem_cons_of_mem _ h))⟩

theorem bool_orList (xs : List F) (ok : ∀ a∈xs,IsBoolean a) : IsBoolean (orList xs) := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => exact ok a (by simp)
    | cons b bs => exact ⟨ok a (by simp),ih (fun f h => ok f (List.mem_cons_of_mem _ h))⟩

theorem region_bool : IsBoolean R.region := by
  apply bool_orList
  intro f hf; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf; exact R.sourceBool i

theorem admissible_bool : IsBoolean (R.admissible base) := by
  refine ⟨R.region_bool,bool_andList _ ?_,bool_orList _ ?_⟩
  · intro f hf; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf; trivial
  · intro f hf; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf; exact ⟨True.intro,R.destBool i⟩

theorem memory_eq : memoryCondition (R.entries base) = conj (zero (m:=m) base) (ag (R.kernel base)) := by
  simp only [memoryCondition,zero,kernel,entries,cell,List.map_map,Function.comp_def,bitLaw]

theorem keys : (R.entries base).map Prod.fst=List.range' base m := by
  apply List.ext_getElem
  · simp [entries]
  · intro i hi hi'; simp [entries,name]

theorem entry (i : Fin m) : (name base i,R.source i)∈R.entries base :=
  List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩

theorem global (a : F) : Entails (ag a) a := Automata.Numbered.ag_now a

private theorem remember_step (body : F) (i : Fin m)
    (edge : Entails (conj (ag body) (R.source i)) (ex (R.dest i)))
    (inside : Entails (R.dest i) R.region) :
    Entails (conj (conj (ag body) (ag (R.kernel base))) (R.source i)) (ex (R.admissible base)) := by
  let src := conj (conj (ag body) (ag (R.kernel base))) (R.source i)
  have step : Entails src (ex (R.dest i)) := chain
    (object_tautology (imp src (conj (ag body) (R.source i))) (fun _ => (eval_imp ..).mpr (fun h => ⟨h.1.1,h.2⟩))) edge
  have law : Entails (R.kernel base) (bitLaw (name base i,R.source i)) :=
    project_item (List.mem_map.mpr ⟨_,R.entry base i,rfl⟩)
  have log : Entails src (ax (cell base i)) :=
    from_one (chain (global (R.kernel base)) law) (fun _ h => (eval_imp ..).mpr (fun x =>
      (eval_imp ..).mp (((eval_imp ..).mp h x.1.2).1) x.2))
  have enter : Entails (conj (cell base i) (R.dest i)) (R.admissible base) := by
    apply from_one inside
    intro v dest
    apply (eval_imp ..).mpr
    intro hit
    exact ⟨(eval_imp ..).mp dest hit.2,(eval_disj ..).mpr (Or.inr ((eval_orList ..).mpr
      ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩,hit⟩))⟩
  exact chain (chain (pair_under log step) (mix_AX_EX ..)) (FineTypes.map_EX enter)

theorem path_exists (body : F) (steps : ∀ i, Entails (conj (ag body) (R.source i)) (ex (R.dest i)))
    (inside : ∀ i,Entails (R.dest i) R.region) :
    Entails (conj (conj (ag body) R.region) (memoryCondition (R.entries base))) (somePath (always (R.admissible base))) := by
  let inv := conj (ag body) (ag (R.kernel base))
  have combined : Entails (conj inv R.region) (ex (R.admissible base)) := by
    apply split_cases
    intro f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    exact R.remember_step base body i (steps i) (inside i)
  have closed : Entails inv (imp (R.admissible base) (ex (R.admissible base))) :=
    from_one combined (fun _ both => (eval_imp ..).mpr (fun h => (eval_imp ..).mpr (fun s =>
      (eval_imp ..).mp both ⟨h,s.1⟩)))
  have select := path_under_invariants body (R.kernel base) (R.admissible base) (R.admissible_bool base).state closed
  rw [R.memory_eq]
  apply chain _ select
  apply object_tautology
  intro v
  exact (eval_imp ..).mpr (fun h => ⟨⟨h.1.1,h.2.2⟩,h.1.2,(eval_disj ..).mpr (Or.inl h.2.1)⟩)

end Rows
end ATLstar.CounterMemory
