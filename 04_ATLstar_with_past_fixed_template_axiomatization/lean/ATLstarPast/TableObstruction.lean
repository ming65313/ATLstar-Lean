import ATLstarPast.BuchiRegion
import ATLstarPast.Soundness

/-! A global exact finite formula table for one proposition is impossible.
The same row would have to classify unboundedly many distinct delays. -/
namespace ATLstarPast.TableObstruction
open Expr BooleanReasoning BuchiRegion ReachabilityRegion Effectivity
open Game
universe u
variable {n : Nat} {V : Type u}

private def countdown : Option Nat → Option Nat
  | none | some 0 => none
  | some (d + 1) => some d

private def delayGame (n p : Nat) : Game n where
  State := Option Nat
  nonemptyState := ⟨none⟩
  Action := fun _ _ => Unit
  nonemptyAction := fun _ _ => ⟨()⟩
  outcome := fun s _ => countdown s
  value := fun a s => a = p ∧ s = some 0

private def delayedWord (d t : Nat) : Option Nat := if t ≤ d then some (d - t) else none

private theorem delayed_step (d t : Nat) :
    countdown (delayedWord d t) = delayedWord d (t + 1) := by
  by_cases prior : t < d
  · have eq : d - t = (d - (t + 1)) + 1 := by omega
    simp [delayedWord, show t ≤ d by omega, show t + 1 ≤ d by omega, eq, countdown]
  · by_cases atEnd : t = d
    · subst t
      simp [delayedWord, show ¬ d + 1 ≤ d by omega, countdown]
    · simp [delayedWord, show ¬ t ≤ d by omega, show ¬ t + 1 ≤ d by omega, countdown]

private def delayed (n p d : Nat) : (delayGame n p).Path :=
  ⟨delayedWord d, fun t => ⟨fun _ => (), delayed_step d t⟩⟩

private theorem deterministic {p : Nat} {w v : (delayGame n p).Path} {k : Nat}
    (same : w.val k = v.val k) (d : Nat) : w.val (k + d) = v.val (k + d) := by
  induction d with
  | zero => exact same
  | succ d ih =>
    obtain ⟨_, left⟩ := w.property (k + d)
    obtain ⟨_, right⟩ := v.property (k + d)
    change countdown (w.val (k + d)) = w.val (k + d + 1) at left
    change countdown (v.val (k + d)) = v.val (k + d + 1) at right
    exact left.symm.trans ((congrArg countdown ih).trans right)

private def test (p : Nat) : Nat → Formula n
  | 0 => .atom p
  | k + 1 => OneStep.step 0 (test p k)

private theorem test_correct (p d : Nat) (w : (delayGame n p).Path) (k : Nat) :
    (delayGame n p).Holds (test p d) w k ↔ w.val (k + d) = some 0 := by
  induction d generalizing w k with
  | zero =>
    change (p = p ∧ w.val (k + 0) = some 0) ↔ _
    simp
  | succ d ih =>
    let g := delayGame n p
    change g.HoldsWith g.stateValuation (allPaths (nextTime (test p d))) w k ↔ _
    rw [g.holds_allPaths]
    constructor
    · intro all
      have yes := all w (SameHistory.refl g w k)
      have result := (ih w (k + 1)).mp yes
      simpa only [show k + 1 + d = k + (d + 1) by omega] using result
    · intro hit v shared
      change g.Holds (test p d) v (k + 1)
      apply (ih v (k + 1)).mpr
      rw [show k + 1 + d = k + (d + 1) by omega]
      exact (deterministic (shared k (Nat.le_refl _)) (d + 1)).trans hit

private theorem code_test (T : Table n V) (unguarded : Proves T.guard.val) (p : Nat) (B : Target V)
    (reads : Proves (iffF (.atom p) (region T.vertices T.rows B).val)) :
    ∀ d, ∃ X : Target V, Proves (iffF (test p d) (region T.vertices T.rows X).val) := by
  intro d
  induction d with
  | zero => exact ⟨B, reads⟩
  | succ d ih =>
    obtain ⟨X, hx⟩ := ih
    let a := test (n := n) p d
    let z := (region T.vertices T.rows X).val
    have forward : Proves (imp (OneStep.step 0 a) (OneStep.step 0 z)) :=
      OneStep.mapStep 0 (fromOne hx (by simp; grind))
    have backward : Proves (imp (OneStep.step 0 z) (OneStep.step 0 a)) :=
      OneStep.mapStep 0 (fromOne hx (by simp; grind))
    have converse : Proves (iffF (OneStep.step 0 a) (OneStep.step 0 z)) :=
      fromTwo forward backward (by simp; grind)
    refine ⟨fun v => T.force 0 v X, ?_⟩
    exact fromTwo converse (unguarded.mp (T.predecessor 0 X)) (fun env h f =>
      (eval_iffF ..).mpr (((eval_iffF ..).mp h).trans ((eval_iffF ..).mp f)))

private theorem row_holds (T : Table n V) (unguarded : Proves T.guard.val) (g : Game n) (w : g.Path) (k : Nat) :
    ∃ v, g.Holds (T.rows v).val w k := by
  have truth := Calculus.soundness (unguarded.mp T.exhaustive) g w k
  let env := fun a => g.Holds a w k
  obtain ⟨f, listed, holds⟩ := (eval_orList env _).mp
    ((LinearCompleteness.eval_holds g w k _).mpr truth)
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp listed
  exact ⟨v, (LinearCompleteness.eval_holds ..).mp holds⟩

private theorem reads_region (T : Table n V) (g : Game n) (w : g.Path) (k : Nat)
    (v : V) (row : g.Holds (T.rows v).val w k) (X : Target V) :
    g.Holds (region T.vertices T.rows X).val w k ↔ X v := by
  let env := fun a => g.Holds a w k
  have atV : eval env (T.rows v).val := (LinearCompleteness.eval_holds ..).mpr row
  have characterization := (LinearCompleteness.eval_holds g w k (region T.vertices T.rows X).val).symm.trans
    (eval_region T.vertices T.rows X env)
  refine characterization.trans ⟨?_, fun yes => ⟨v, T.full v, yes, atV⟩⟩
  rintro ⟨y, _, hy, atY⟩
  exact (T.unique env y v atY atV) ▸ hy

/-- No finite globally exact table with exhaustive rows can even classify
one atom. In particular, such a table cannot be obtained just by refining
a consistent requirement while keeping global exactness. -/
theorem no_global_atom (T : Table n V) (unguarded : Proves T.guard.val) (p : Nat) (B : Target V)
    (reads : Proves (iffF (.atom p) (region T.vertices T.rows B).val)) : False := by
  classical
  let g := delayGame n p
  let row (d : Nat) := (row_holds T unguarded g (delayed n p d) 0).choose
  have atRow (d : Nat) : g.Holds (T.rows (row d)).val (delayed n p d) 0 :=
    (row_holds T unguarded g (delayed n p d) 0).choose_spec
  have injection {i j : Nat} (same : row i = row j) : i = j := by
    obtain ⟨X, law⟩ := code_test T unguarded p B reads i
    have test_at (d : Nat) : g.Holds (test p i) (delayed n p d) 0 ↔ X (row d) :=
      ((Game.holds_iff (game := g)).mp (Calculus.soundness law g (delayed n p d) 0)).trans
        (reads_region T g (delayed n p d) 0 (row d) (atRow d) X)
    have hit : g.Holds (test p i) (delayed n p i) 0 := by
      apply (test_correct p i (delayed n p i) 0).mpr
      simp [delayed, delayedWord] <;> rfl
    have atJ := (test_at j).mpr (same ▸ (test_at i).mp hit)
    have equality := (test_correct p i (delayed n p j) 0).mp atJ
    rw [Nat.zero_add] at equality
    change delayedWord j i = some 0 at equality
    by_cases le : i ≤ j
    · simp [delayedWord, le] at equality
      omega
    · simp [delayedWord, le] at equality
  let selected := (List.range (T.vertices.length + 1)).map row
  have distinct : selected.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj eq
    have hi' : i < (List.range (T.vertices.length + 1)).length := by simpa [selected] using hi
    have hj' : j < (List.range (T.vertices.length + 1)).length := by simpa [selected] using hj
    have heq : row ((List.range (T.vertices.length + 1))[i]'hi') =
        row ((List.range (T.vertices.length + 1))[j]'hj') := by
      simpa [selected, List.getElem_map] using eq
    rw [List.getElem_range, List.getElem_range] at heq
    exact injection heq
  have bound := distinct.length_le_of_subset (fun h _ => T.full h)
  simp [selected] at bound
  omega

end ATLstarPast.TableObstruction





