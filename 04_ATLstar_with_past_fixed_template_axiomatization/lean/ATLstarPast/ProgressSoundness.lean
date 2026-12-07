import ATLstarPast.Persistence
import ATLstarPast.Metatheory

namespace ATLstarPast.Calculus
open Expr Game
universe u

set_option linter.unusedSimpArgs false in
theorem persistence_admissible {n : Nat} (pol : Polarity) (coalition : Coalition n)
    {rule : Rule n} (member : rule ∈ (progressRules n pol coalition).take 2) :
    rule.Admissible.{u} := by
  cases pol <;> simp [progressRules, op] at member
  all_goals rcases member with rfl | rfl
  all_goals
    intro state path prior game lab w k
    simp only [Template.instantiate, Expr.subst, Expr.subst_imp, Expr.subst_iffF,
      Expr.subst_dual, Expr.subst_disj, Expr.subst_always, Game.holds_imp]
  · intro h
    apply game.direct_exit lab coalition _ _ _ (state 1).property _ h
    intro v t hGoal
    exact (Game.holds_iff.mp (prior (iffF (nextTime (atom (.path 0))) (atom (.path 0)))
      (by simp) game lab v t)).mpr hGoal
  · intro h
    apply game.direct_residual lab coalition _ _ (state 3).property _ h
    intro v t hStop hGoal
    have guarded := prior (imp (neg (atom (.state 3)))
      (iffF (atom (.path 0)) (nextTime (atom (.path 0))))) (by simp) game lab v t
    exact (Game.holds_iff.mp (Game.holds_imp.mp guarded hStop)).mp hGoal
  · intro h
    apply game.dual_exit lab coalition _ _ _ (state 1).property _ h
    intro v t hGoal
    exact (Game.holds_iff.mp (prior (iffF (nextTime (atom (.path 0))) (atom (.path 0)))
      (by simp) game lab v t)).mpr hGoal
  · intro h
    apply game.dual_residual lab coalition _ _ (state 3).property _ h
    intro v t hStop hGoal
    have guarded := prior (imp (neg (atom (.state 3)))
      (iffF (atom (.path 0)) (nextTime (atom (.path 0))))) (by simp) game lab v t
    exact (Game.holds_iff.mp (Game.holds_imp.mp guarded hStop)).mp hGoal

/-- Remaining admissibility obligations for the full calculus: the finite
    segment and cyclic segment schemata, for both polarities. -/
def SplicingSound (n : Nat) : Prop :=
  ∀ pol C rule, rule ∈ (progressRules n pol C).drop 2 → rule.Admissible.{u}

theorem sound_given_splicing {n : Nat} (splicing : SplicingSound.{u} n)
    {f : Formula n} (proof : Proves f) : Valid.{u} f := by
  apply sound_given_progress _ proof
  intro pol C rule member
  have split := List.take_append_drop 2 (progressRules n pol C)
  rw [← split, List.mem_append] at member
  exact member.elim (persistence_admissible pol C) (splicing pol C rule)

end ATLstarPast.Calculus

