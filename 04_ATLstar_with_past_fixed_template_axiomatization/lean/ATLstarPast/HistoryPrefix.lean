import ATLstarPast.SeparatedCompleteness

/-! An exact finite past on a fixed list of proposition letters, expressed in
the original object language. The most recent description is stored first. -/
namespace ATLstarPast.HistoryPrefix
open Expr BooleanReasoning CanonicalTypes TemporalDerivations LinearWords FlatCompleteness
variable {n : Nat}
local notation "F" => Formula n

def describe : List F → F
  | [] => depth 0
  | d :: rest => previous (conj d (describe rest))

def observations : List F → Word
  | [], _, _ => False
  | d :: rest, j, p =>
    if j = rest.length then Member d (.atom p) else observations rest j p

def Tracked (ids : List Nat) (history : List F) : Prop :=
  ∀ d ∈ history, d ∈ cubes (ids.map atom)

theorem cube_pure (ids : List Nat) {d : F} (mem : d ∈ cubes (ids.map atom)) :
    PurePast d := by
  induction ids generalizing d with
  | nil =>
    have eq : d = top := List.mem_singleton.mp mem
    rw [eq]
    exact .neg .bot
  | cons p ids ih =>
    obtain ⟨d, tail, rfl | rfl⟩ := mem_cubes.mp mem
    · exact .both (.atom p) (ih tail)
    · exact .both (.neg (.atom p)) (ih tail)

theorem pure {ids : List Nat} {history : List F} (tracked : Tracked ids history) :
    PurePast (describe history) := by
  induction history with
  | nil => exact depth_pure 0
  | cons d rest ih =>
    exact .prior (.both (cube_pure ids (tracked d List.mem_cons_self))
      (ih (fun a mem => tracked a (List.mem_cons_of_mem _ mem))))

theorem at_depth (history : List F) (game : Game.{0} n) (w : game.Path) {k : Nat}
    (hasPast : game.Holds (describe history) w k) : k = history.length := by
  induction history generalizing k with
  | nil => exact (depth_truth game w 0 k).mp hasPast
  | cons a rest ih =>
    have prev : 0 < k ∧ game.Holds a w (k - 1) ∧ game.Holds (describe rest) w (k - 1) := hasPast
    have len := ih prev.2.2
    simp only [List.length_cons]
    omega

theorem current_cube {ids : List Nat} {d : F} (cube : d ∈ cubes (ids.map atom))
    (game : Game.{0} n) (w : game.Path) {k : Nat} (hit : game.Holds d w k)
    (p : Nat) (tracked : p ∈ ids) :
    game.value p (w.val k) ↔ Member d (.atom p) := by
  let env := fun a => game.Holds a w k
  have record := (LinearCompleteness.eval_holds game w k d).mpr hit
  have mem : (.atom p : F) ∈ ids.map atom := List.mem_map_of_mem tracked
  exact (decides cube mem env record).symm

theorem reads {ids : List Nat} {history : List F} (tracked : Tracked ids history)
    (game : Game.{0} n) (w : game.Path) (hit : game.Holds (describe history) w history.length) :
    ∀ j, j < history.length → ∀ p ∈ ids, game.value p (w.val j) ↔ observations history j p := by
  induction history with
  | nil => simp
  | cons d rest ih =>
    have prior : game.Holds d w rest.length ∧ game.Holds (describe rest) w rest.length := hit.2
    intro j before p hp
    by_cases current : j = rest.length
    · subst j
      simpa [observations] using
        current_cube (tracked d List.mem_cons_self) game w prior.1 p hp
    · rw [observations, ite_eq_right current]
      exact ih (fun a mem => tracked a (List.mem_cons_of_mem _ mem)) prior.2 j (by simp at before; omega) p hp

/-- A successor description remains consistent when its already determined
prefix is included explicitly as a history test. -/
theorem descend {source d target : F} {history : List F} (pureNext : PurePast (describe (d :: history)))
    (nextDescription : Consistent (conj source (nextTime target)))
    (old : Proves (imp source (conj d (describe history)))) :
    Consistent (conj (allPaths (describe (d :: history))) target) := by
  intro denial
  let marked := allPaths (describe (d :: history))
  have advance : Proves (imp source (nextTime (describe (d :: history)))) :=
    fromTwo old (nextPrevious (conj d (describe history))) (by simp [describe] <;> grind)
  have toState : Proves (imp (describe (d :: history)) marked) :=
    fromOne (SeparatedCompleteness.all_past_equivalent pureNext) (by simp [marked] <;> grind)
  have advanceState : Proves (imp source (nextTime marked)) :=
    fromTwo advance (mapX toState) (by simp <;> grind)
  have joined : Proves (imp (conj source (nextTime target)) (nextTime (conj marked target))) :=
    fromTwo advanceState (nextConj marked target) (by simp <;> grind)
  have impossible : Proves (neg (nextTime (conj marked target))) :=
    fromTwo (necX denial) (nextNot (conj marked target)) (by simp [marked] <;> grind)
  exact nextDescription (fromTwo joined impossible (by simp <;> grind))

end ATLstarPast.HistoryPrefix
