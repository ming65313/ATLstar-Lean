import ATLstarWitnessIteration
import ATLstarFiniteConjunctions

/-! Equation (c-6.7): collect the local one-step constraints and the pure
temporal constraints of every witness, with proofs in both directions. -/
namespace ATLstar.StrategicGoal
open Formula ModalDerivations BooleanReasoning
variable {n : Nat}
local notation "F" => Formula n

namespace Group
def localPart (g : Group n) (i : g.data.Index) :=
  andList (((List.range (2^g.data.inputs)).map (BitVec.ofNat g.data.inputs)).map (g.data.oneStep i))

def pathPart (g : Group n) (i : g.data.Index) :=
  imp (g.data.marked i) (iffF (atom (g.data.p i)) (g.data.objective i))

theorem has_row (g : Group n) (i : g.data.Index) :
    Entails g.wit (ag (conj (g.localPart i) (allPaths (g.pathPart i)))) :=
  map_AG (project_item (f:=g.data.condition i)
    (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))

theorem collect_rows (g : Group n) {s : F}
    (localRules : ∀ i,Entails s (ag (g.localPart i))) (pathRules : ∀ i,Entails s (ag (g.pathPart i))) :
    Entails s g.wit := by
  apply ag_list
  intro f hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
  exact chain (pair_under (localRules i) (chain (pathRules i) (ag_all_backward _))) (combine_AG ..)
end Group

def rows (gs : List (Group n)) (part : (g : Group n) → g.data.Index → F) :=
  gs.flatMap fun g => (List.finRange _).map (part g)

theorem row_mem {gs : List (Group n)} {g : Group n} (hg : g∈gs) (part) (i : g.data.Index) :
    part g i∈rows gs part := List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩

def localRules (gs : List (Group n)) := andList (rows gs Group.localPart)
def pathRules (gs : List (Group n)) := andList (rows gs Group.pathPart)
def obligations (gs : List (Group n)) := conj (ag (localRules gs)) (ag (pathRules gs))

private theorem group_item (gs : List (Group n)) {g : Group n} (hg : g∈gs) :
    Entails (conditions gs top) g.wit :=
  object_tautology _ (fun _ => (eval_imp ..).mpr (fun h => ((conditions_eval ..).mp h).2 g hg))

private theorem condition_intro {s : F} (gs : List (Group n)) (initial : F)
    (start : Entails s initial) (each : ∀ g∈gs,Entails s g.wit) : Entails s (conditions gs initial) := by
  induction gs generalizing initial with
  | nil => exact start
  | cons g gs ih => exact ih _ (pair_under start (each _ (by simp))) (fun q h => each q (List.mem_cons_of_mem _ h))

theorem collect_witnesses (gs : List (Group n)) :
    Provable (iffF (conditions gs top) (obligations gs)) := by
  have forward : Entails (conditions gs top) (obligations gs) := by
    apply pair_under
    · apply ag_list
      intro f hf
      obtain ⟨g,hg,mem⟩ := List.mem_flatMap.mp hf
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      exact chain (chain (group_item gs hg) (g.has_row i)) (map_AG (entails_left ..))
    · apply ag_list
      intro f hf
      obtain ⟨g,hg,mem⟩ := List.mem_flatMap.mp hf
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      exact chain (chain (chain (group_item gs hg) (g.has_row i)) (map_AG (entails_right ..))) (ag_all_forward _)
  have backward : Entails (obligations gs) (conditions gs top) := by
    apply condition_intro gs top (entails_top _)
    intro g hg
    apply g.collect_rows
    · exact fun i => chain (entails_left ..) (map_AG (project_item (row_mem hg Group.localPart i)))
    · exact fun i => chain (entails_right ..) (map_AG (project_item (row_mem hg Group.pathPart i)))
  exact forward.pair backward

/-- Boolean combinations of current propositions and one-step strategic
tests on Boolean state formulas, exactly the local fragment used in c6. -/
def IsLocal : F → Prop
  | .atom _ | .bot => True
  | .neg a => IsLocal a
  | .conj a b => IsLocal a ∧ IsLocal b
  | .can _ (.nextTime a) => IsBoolean a
  | _ => False

private theorem list_closed (P : F → Prop) (unit : P top)
    (both : ∀ a b, P a → P b → P (conj a b)) (fs : List F) (ok : ∀ f∈fs,P f) : P (andList fs) := by
  induction fs with
  | nil => exact unit
  | cons a fs ih =>
    cases fs with
    | nil => exact ok a (by simp)
    | cons b bs => exact both _ _ (ok _ (by simp)) (ih (fun f h => ok f (List.mem_cons_of_mem _ h)))

private theorem local_list (fs : List F) (ok : ∀ f∈fs,IsLocal f) : IsLocal (andList fs) :=
  list_closed _ True.intro (fun _ _ x y => ⟨x,y⟩) fs ok

private theorem pure_list (fs : List F) (ok : ∀ f∈fs,f.PureLTL) : (andList fs).PureLTL :=
  list_closed _ True.intro (fun _ _ x y => ⟨x,y⟩) fs ok

private theorem pure_subst (a : F) (pure : a.PureLTL) (image : Nat → F)
    (ok : ∀ j,(image j).PureLTL) : (a.subst image).PureLTL := by
  induction a with
  | atom j => exact ok j
  | bot => trivial
  | can => cases pure
  | neg a ih | nextTime a ih => exact ih pure
  | conj a b ia ib | untilF a b ia ib => exact ⟨ia pure.1,ib pure.2⟩

private theorem pure_replace (a : F) (pure : a.PureLTL) (table : List (Nat × F))
    (ok : ∀ entry∈table,entry.2.PureLTL) : (a.replace table).PureLTL := by
  apply pure_subst _ pure
  intro j
  split
  next e found => exact ok _ (List.mem_of_find?_eq_some found)
  next => trivial

theorem Group.path_pure (g : Group n) (i : g.data.Index) : (g.pathPart i).PureLTL := by
  have tests (e) (mem : e∈g.data.inputsTable) : e.2.PureLTL := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    obtain ⟨p,hp⟩ := g.atomicTests j
    change (g.data.test j).PureLTL
    rw [hp]
    trivial
  have obj := pure_replace _ (pure_of_alphabet (g.formed.rho i)) _ tests
  have marked : (g.data.marked i).PureLTL := by
    apply pure_replace _ (pure_of_alphabet (g.formed.follow i))
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact tests _ h
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      trivial
  exact ⟨marked,⟨True.intro,obj⟩,⟨obj,True.intro⟩⟩

theorem Group.local_syntax (g : Group n) (i : g.data.Index) : IsLocal (g.localPart i) := by
  have test j : IsLocal (g.data.test j) := by obtain ⟨p,eq⟩ := g.atomicTests j; rw [eq]; trivial
  apply local_list
  intro f hf
  obtain ⟨bits,_,rfl⟩ := List.mem_map.mp hf
  have pattern : IsLocal (g.data.pattern bits g.data.test) := by
    constructor <;> apply local_list <;> intro f hf <;> obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf <;> exact test j
  exact ⟨pattern,⟨True.intro,True.intro,True.intro⟩,⟨True.intro,True.intro,True.intro⟩⟩

theorem local_syntax (gs : List (Group n)) : IsLocal (localRules gs) := by
  apply local_list
  intro f hf
  obtain ⟨g,_,h⟩ := List.mem_flatMap.mp hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact g.local_syntax i

theorem path_pure (gs : List (Group n)) : (pathRules gs).PureLTL := by
  apply pure_list
  intro f hf
  obtain ⟨g,_,h⟩ := List.mem_flatMap.mp hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact g.path_pure i

end ATLstar.StrategicGoal
