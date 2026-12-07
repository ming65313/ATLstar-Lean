import ATLstarPast.Continuations

namespace ATLstarPast.Calculus
open Expr Game
universe u

set_option linter.unusedSimpArgs false in
theorem normal_admissible {n : Nat} (pol : Polarity) (C : Coalition n) {rule : Rule n}
    (member : rule ∈ normalRules n pol C) : rule.Admissible.{u} := by
  cases pol <;>
    simp only [normalRules, op, List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals
    rcases member with rfl | rfl | rfl
  all_goals
    intro state path prior game lab word k
    simp only [zeroPremise, Template.instantiate, Expr.subst, Expr.subst_iffF,
      Expr.subst_imp, Expr.subst_dual, Game.holds_iff, Game.holds_imp]
  · exact game.can_state_conj lab C (state 0).property word k
  · exact game.can_next lab C _ word k
  · intro h
    apply game.can_mono lab C _ h
    intro v _ ha
    exact Game.holds_imp.mp (prior (imp (atom (.path 0)) (atom (.path 1)))
      (by simp) game lab v k) ha
  · exact game.dual_state_conj lab C (state 0).property word k
  · exact game.dual_next lab C _ word k
  · intro h
    apply game.dual_mono lab C _ h
    intro v _ ha
    exact Game.holds_imp.mp (prior (imp (atom (.path 0)) (atom (.path 1)))
      (by simp) game lab v k) ha

theorem grand_admissible (n : Nat) :
    (zeroPremise (iffF (can (grand n) (atom (.path 0))) (somePath (atom (.path 0))))).Admissible.{u} := by
  intro state path _ game lab w k
  simp only [zeroPremise, Template.instantiate, Expr.subst, Expr.subst_iffF,
    Expr.subst_somePath, Game.holds_iff, Game.holds_somePath]
  constructor
  · rintro ⟨strategy, h⟩
    have outcome := game.play_outcome w k (grand n) strategy
    exact ⟨_, outcome.1, h _ outcome⟩
  · rintro ⟨v, hv, proof⟩
    obtain ⟨strategy, forces⟩ := game.grand_force hv
    exact ⟨strategy, fun out outcome => forces out outcome ▸ proof⟩

theorem disjoint_admissible {n : Nat} {C D : Coalition n} (h : disjoint C D) :
    (disjointRule C D).Admissible.{u} := by
  intro state path _ game lab w k
  simp only [disjointRule, zeroPremise, Template.instantiate, Expr.subst, Expr.subst_imp,
    Game.holds_imp, Game.HoldsWith]
  exact fun hBoth => game.disjoint_merge lab h hBoth.1 hBoth.2

theorem subtraction_admissible {n : Nat} {C D : Coalition n} (h : contained C D) :
    (subtractionRule C D).Admissible.{u} := by
  intro state path _ game lab w k
  simp only [subtractionRule, zeroPremise, Template.instantiate, Expr.subst, Expr.subst_imp,
    Expr.subst_dual, Game.holds_imp, Game.HoldsWith]
  intro hBoth
  exact game.coalition_subtraction lab h hBoth.1 hBoth.2

theorem pair_admissible {n : Nat} {C D : Coalition n} {rule : Rule n}
    (member : rule ∈ pairRules C D) : rule.Admissible.{u} := by
  rw [pairRules, List.mem_append] at member
  rcases member with h | h
  · split at h
    · rename_i disj
      have eq : rule = disjointRule C D := List.mem_singleton.mp h
      subst rule
      exact disjoint_admissible disj
    · simp at h
  · split at h
    · rename_i incl
      have eq : rule = subtractionRule C D := List.mem_singleton.mp h
      subst rule
      exact subtraction_admissible incl
    · simp at h

/-- These obligations are the eight instances per coalition of the four
    progress schemata. This predicate is a proof target, not an axiom. -/
def ProgressSound (n : Nat) : Prop :=
  ∀ pol C rule, rule ∈ progressRules n pol C → rule.Admissible.{u}

theorem coalition_admissible {n : Nat} (progress : ProgressSound.{u} n)
    {C : Coalition n} {rule : Rule n} (member : rule ∈ coalitionRules C) :
    rule.Admissible.{u} := by
  simp only [coalitionRules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with ((((rfl | rfl) | direct) | dualMode) | directProgress) | dualProgress
  · intro state path _ game lab w k
    refine ⟨game.defaultStrategy, fun v _ => ?_⟩
    exact Game.holds_top
  · intro state path _ game lab w k
    rintro ⟨strategy, h⟩
    exact h _ (game.play_outcome w k C strategy)
  · exact normal_admissible .direct C direct
  · exact normal_admissible .dual C dualMode
  · exact progress .direct C rule directProgress
  · exact progress .dual C rule dualProgress

theorem admissible_of_progress {n : Nat} (progress : ProgressSound.{u} n)
    {rule : Rule n} (member : rule ∈ rules n) : rule.Admissible.{u} := by
  simp only [rules, List.mem_append, List.mem_singleton] at member
  rcases member with (((((prop | future) | past) | paths) | rfl) | single) | pair
  · exact propositional_admissible prop
  · exact future_admissible future
  · exact past_admissible past
  · exact path_admissible paths
  · exact grand_admissible n
  · obtain ⟨C, _, h⟩ := List.mem_flatMap.mp single
    exact coalition_admissible progress h
  · obtain ⟨C, _, h⟩ := List.mem_flatMap.mp pair
    obtain ⟨D, _, h⟩ := List.mem_flatMap.mp h
    exact pair_admissible (C := C) (D := D) h

theorem sound_given_progress {n : Nat} (progress : ProgressSound.{u} n)
    {f : Formula n} (proof : Proves f) : Valid.{u} f :=
  (sound_of_admissible (fun _ member => admissible_of_progress progress member) proof).valid

/-- Weak completeness for the intended state-labelled semantics. -/
def WeakCompleteness (n : Nat) : Prop :=
  ∀ f : Formula n, Valid.{u} f → Proves f

end ATLstarPast.Calculus

