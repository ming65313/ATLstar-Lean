import ATLstarPast.CanonicalStrategy
import ATLstarPast.LinearCompleteness
import ATLstarPast.Metatheory

/-! Exact reduction of weak completeness to realization of consistent state
requirements. The state requirement can refer to the history at its point. -/
namespace ATLstarPast.Calculus
open Expr BooleanReasoning CanonicalTypes
universe u
variable {n : Nat}

theorem pathCurrent (a : Formula n) : Proves (imp (allPaths a) a) := by
  let rule : Rule n := zeroPremise (imp (allPaths (.atom (.path 0))) (.atom (.path 0)))
  have member : rule ∈ rules n := by simp [rules, pathRules, rule]
  exact Derivable.infer rule member noStateHoles (pathImage [a]) (by simp [rule, zeroPremise])

theorem consistent_somePath {a : Formula n} (consistent : Consistent a) :
    Consistent (somePath a) := by
  intro denial
  have double : Proves (neg (neg (allPaths (neg a)))) := denial
  have universal : Proves (allPaths (neg a)) := fromOne double (by simp)
  exact consistent (universal.mp (pathCurrent (neg a)))

/-- The countermodel statement needed for state requirements at arbitrary
positions in the history-preserving semantics. -/
def StateRealization (n : Nat) : Prop :=
  ∀ f : Formula n, f.isState = true → Consistent f →
    ∃ (game : Game.{u} n) (word : game.Path) (k : Nat), game.Holds f word k

theorem realization_iff_weak_completeness :
    StateRealization.{u} n ↔ WeakCompleteness.{u} n := by
  classical
  constructor
  · intro realizes f valid
    apply Classical.byContradiction
    intro no
    have consistent : Consistent (neg f) := fun dn => no (fromOne dn (by simp))
    obtain ⟨game, word, k, someFailure⟩ := realizes _ rfl (consistent_somePath consistent)
    have universal : game.Holds (allPaths (neg (neg f))) word k := by
      refine ⟨game.defaultStrategy, fun v _ => ?_⟩
      exact fun failure => failure (valid game v k)
    exact someFailure universal
  · intro complete f _ consistent
    apply Classical.byContradiction
    intro no
    apply consistent
    apply complete
    intro g w k holds
    exact no ⟨g, w, k, holds⟩


/-- The consistency expansion furnished by definable witnesses. The
substitution and the proof of the instantiated condition use the ordinary
theorem-level rule. Any candidate replacing the draft's witness condition
must supply this proof, or a different model-realization argument. -/
theorem consistent_definitional_expansion (image : Nat → Formula.State n)
    (requirement conditions : Formula n)
    (check : Proves (Expr.subst (fun i => (image i).val) conditions))
    (prior : Consistent (Expr.subst (fun i => (image i).val) requirement)) :
    Consistent (conj requirement conditions) := by
  intro denial
  have instantiated : Proves (neg (conj
      (Expr.subst (fun i => (image i).val) requirement)
      (Expr.subst (fun i => (image i).val) conditions))) :=
    Derivable.uniformSubstitution _ image denial
  exact prior (fromTwo instantiated check (by simp; grind))

end ATLstarPast.Calculus



