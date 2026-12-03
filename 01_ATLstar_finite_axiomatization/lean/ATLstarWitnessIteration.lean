import ATLstarStrategicSubformulas
import ATLstarModalDerivations

/-! Iterate the actual witness rule until the original state formula becomes
Boolean. The ordered list of certificates also records the inverse replacements. -/
namespace ATLstar.StrategicGoal
open Formula BooleanReasoning
variable {n : Nat}
local notation "F" => Formula n

structure Group (n : Nat) where
  data : WitnessData n
  first : data.Index
  formed : data.Formed
  certified : Provable data.certificate
  linearGoal : strategicParts (data.objective first)=[]
  atomicTests : ∀ j, ∃ p, data.test j=atom p

namespace Group
def target (g : Group n) := can g.data.coalition (g.data.objective g.first)
def candidate (g : Group n) := g.data.p g.first
def wit (g : Group n) := g.data.witnessCondition
def reduce (g : Group n) (a : F) := mark g.target g.candidate a
end Group

/-- The freshness set is threaded through the entire derivation, including
the letters of earlier formulas and all five columns of each earlier group. -/
inductive Reduction : List Nat → F → F → List (Group n) → Prop where
  | done (context : List Nat) (a : F) (plain : IsBoolean a) : Reduction context a a []
  | step {context : List Nat} {a b : F} {gs : List (Group n)} (g : Group n)
      (occurs : g.target∈strategicParts a)
      (fresh : ∀ x∈context++a.letters,x∉g.data.allNames)
      (later : Reduction (g.data.allNames++(context++a.letters)) (g.reduce a) b gs) :
      Reduction context a b (g::gs)

def conditions (gs : List (Group n)) (initial : F) :=
  gs.foldl (fun old g => conj old g.wit) initial

theorem conditions_eval (gs : List (Group n)) (initial : F) (v) :
    eval v (conditions gs initial) ↔ eval v initial ∧ ∀ g∈gs,eval v g.wit := by
  induction gs generalizing initial with
  | nil => simp [conditions]
  | cons g gs ih =>
    change eval v (conditions gs (conj initial g.wit)) ↔ _
    rw [ih]
    simp only [eval_conj,List.forall_mem_cons]
    grind

theorem Reduction.plain {ctx a b gs} (r : Reduction (n:=n) ctx a b gs) : IsBoolean b := by
  induction r with
  | done _ _ plain => exact plain
  | step _ _ _ _ ih => exact ih

private theorem below_fresh (xs : List Nat) (x : Nat) (mem : x∈xs) : x≤xs.foldr Nat.max 0 := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.le_max_left .. 
    · exact Nat.le_trans (ih tail) (Nat.le_max_right ..)

private theorem iterate (context : List Nat) (a previous : F)
    (state : a.isState=true) (prevState : previous.isState=true) (consistent : Consistent (conj a previous)) :
    ∃ b groups, Reduction context a b groups ∧ Consistent (conj b (conditions groups previous)) := by
  classical
  rcases innermost a with pure | ⟨c,goal,occurs,linear⟩
  · exact ⟨a,[],.done context a (boolean_of_state a state pure),consistent⟩
  · let target := can c goal
    let names := a.letters++previous.letters
    let hole := names.foldr Nat.max 0 + 1
    have absent : hole∉names := fun mem => Nat.not_succ_le_self _ (below_fresh names hole mem)
    have freeA : hole∉a.letters := fun h => absent (List.mem_append_left _ h)
    have freeP : hole∉previous.letters := fun h => absent (List.mem_append_right _ h)
    let frame := conj (mark target hole a) previous
    have frameState : frame.isState=true := Bool.and_eq_true_iff.mpr
      ⟨(mark_state a target hole).trans state,prevState⟩
    have restore : plug frame hole target=conj a previous := by
      change conj _ _=conj _ _
      exact congr ((congrArg conj (fill_mark a target hole hole freeA).1)) (plug_fresh previous hole target freeP)
    obtain ⟨d,i,coal,formed,initial,inputs_ok,fresh,cert,added⟩ :=
      consistent_replacement_inputs c goal frame hole frameState (restore ▸ consistent) (context++a.letters)
    let g : Group n := ⟨d,i,formed,cert,initial ▸ linear,
      fun j => atomic_inputs goal linear _ (inputs_ok j)⟩
    have same : g.target=target := by change can d.coalition (d.objective i)=can c goal; rw [coal,initial]
    have renamed : plug frame hole (atom (d.p i))=conj (g.reduce a) previous := by
      change _=conj (mark g.target (d.p i) a) previous
      rw [same]
      change conj _ _=conj _ _
      exact congr (congrArg conj (fill_mark a target hole (d.p i) freeA).2)
        (plug_fresh previous hole (atom (d.p i)) freeP)
    rw [renamed] at added
    have next : Consistent (conj (g.reduce a) (conj previous g.wit)) :=
      added.consequence (object_tautology _ (fun _ => (eval_imp ..).mpr (fun h => ⟨h.1.1,h.1.2,h.2⟩)))
    have member : g.target∈strategicParts a := same ▸ occurs
    have smaller : (strategicParts (g.reduce a)).length<(strategicParts a).length :=
      (mark_decreases g.target g.candidate a).2 member
    obtain ⟨b,gs,r,ok⟩ := iterate (g.data.allNames++(context++a.letters)) (g.reduce a) (conj previous g.wit)
      ((mark_state ..).trans state) (Bool.and_eq_true_iff.mpr ⟨prevState,rfl⟩) next
    exact ⟨b,g::gs,.step g member fresh r,ok⟩
termination_by (strategicParts a).length

/-- Given a consistent state formula and any finite forbidden set, obtain
a Boolean formula consistent with the conjunction of all its witnesses. -/
theorem normalize_state (context : List Nat) (a : F) (state : a.isState=true) (consistent : Consistent a) :
    ∃ b gs, Reduction context a b gs ∧ IsBoolean b ∧ Consistent (conj b (conditions gs top)) := by
  have start : Consistent (conj a top) := consistent.consequence (object_tautology _ (by simp))
  obtain ⟨b,gs,r,ok⟩ := iterate context a top state rfl start
  exact ⟨b,gs,r,r.plain,ok⟩

end ATLstar.StrategicGoal
