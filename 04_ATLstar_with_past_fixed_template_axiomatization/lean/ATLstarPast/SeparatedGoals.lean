import ATLstarPast.CanonicalStrategy

/-! Move separated history tests across a strategic modality without
splitting the common strategy across the remaining future disjuncts. -/
namespace ATLstarPast.SeparatedGoals
open Expr Calculus BooleanReasoning CanonicalTypes CanonicalStrategy
variable {n : Nat}
local notation "F" => Formula n

structure Branch (n : Nat) where
  history : Formula.State n
  target : Formula n

def goal (branches : List (Branch n)) : F :=
  orList (branches.map fun b => conj b.history.val b.target)

noncomputable def selected (d : F) (branches : List (Branch n)) : F := by
  classical
  exact orList ((branches.filter (fun b => decide (Member d b.history.val))).map Branch.target)

private theorem goals_here (d : F) (branches : List (Branch n)) (env : F → Prop)
    {tests : List F} (cube : d ∈ cubes tests)
    (tracked : ∀ b ∈ branches, b.history.val ∈ tests) (here : eval env d) :
    eval env (goal branches) ↔ eval env (selected d branches) := by
  classical
  simp only [goal, selected, eval_orList, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨b, member, rfl⟩, yes, hit⟩
    exact ⟨b.target, ⟨b, ⟨member, (decides cube (tracked b member) env here).mpr yes⟩, rfl⟩, hit⟩
  · rintro ⟨_, ⟨b, ⟨member, known⟩, rfl⟩, hit⟩
    exact ⟨conj b.history.val b.target, ⟨b, member, rfl⟩, known env here, hit⟩

/-- One signed case can retain a whole disjunction under the strategy. -/
theorem inside_case (c : Coalition n) (tests : List F) (states : ∀ a ∈ tests, a.isState = true)
    (branches : List (Branch n)) (tracked : ∀ b ∈ branches, b.history.val ∈ tests)
    {d : F} (cube : d ∈ cubes tests) :
    Proves (imp d (iffF (can c (goal branches)) (can c (selected d branches)))) := by
  let original := goal branches
  let simplified := selected d branches
  let mark : Formula.State n := ⟨d, cube_state tests states cube⟩
  have forward : Proves (imp (conj d original) (conj d simplified)) :=
    tautology _ (fun env => (eval_imp ..).mpr (fun h =>
      ⟨h.1, (goals_here d branches env cube tracked h.1).mp h.2⟩))
  have backward : Proves (imp (conj d simplified) (conj d original)) :=
    tautology _ (fun env => (eval_imp ..).mpr (fun h =>
      ⟨h.1, (goals_here d branches env cube tracked h.1).mpr h.2⟩))
  let left := iffF (can c (conj d original)) (conj d (can c original))
  let right := iffF (can c (conj d simplified)) (conj d (can c simplified))
  let changeGoal := iffF (can c (conj d original)) (can c (conj d simplified))
  have replacement : Proves changeGoal :=
    fromTwo (OneStep.mapCan c forward) (OneStep.mapCan c backward) (by simp [changeGoal]; grind)
  apply consequence [left, right, changeGoal]
  · intro f mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact OneStep.extractState c mark original
    · exact OneStep.extractState c mark simplified
    · exact replacement
  · change ∀ env, (∀ a ∈ [left, right, changeGoal], eval env a) →
      eval env (imp d (iffF (can c original) (can c simplified)))
    simp only [left, right, changeGoal, List.forall_mem_cons, List.not_mem_nil, false_implies,
      eval_imp, eval_iffF, eval_conj]
    grind

noncomputable def splitGoal (c : Coalition n) (tests : List F) (branches : List (Branch n)) : F :=
  orList ((cubes tests).map fun d => conj d (can c (selected d branches)))

/-- A finite metaproof splits on the specified history tests without changing
the fixed template list. Different results may use different selected branches. -/
theorem split_goal (c : Coalition n) (tests : List F) (states : ∀ a ∈ tests, a.isState = true)
    (branches : List (Branch n)) (tracked : ∀ b ∈ branches, b.history.val ∈ tests) :
    Proves (iffF (can c (goal branches)) (splitGoal c tests branches)) := by
  let stop := can c (goal branches)
  let cases := splitGoal c tests branches
  have forward : Proves (imp stop cases) := by
    apply cases_rule (cover tests)
    intro d member
    apply fromOne (inside_case c tests states branches tracked member)
    intro env relation
    apply (eval_imp ..).mpr
    intro atD
    apply (eval_imp ..).mpr
    intro win
    apply (eval_orList ..).mpr
    exact ⟨_, List.mem_map.mpr ⟨d, member, rfl⟩,
      atD, (eval_iffF ..).mp ((eval_imp ..).mp relation atD) |>.mp win⟩
  have backward : Proves (imp cases stop) := by
    apply cases_left ((cubes tests).map fun d => conj d (can c (selected d branches)))
    intro a member
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp member
    apply fromOne (inside_case c tests states branches tracked hd)
    intro env relation
    apply (eval_imp ..).mpr
    intro both
    exact (eval_iffF ..).mp ((eval_imp ..).mp relation both.1) |>.mpr both.2
  exact fromTwo forward backward (by simp; grind)

end ATLstarPast.SeparatedGoals

