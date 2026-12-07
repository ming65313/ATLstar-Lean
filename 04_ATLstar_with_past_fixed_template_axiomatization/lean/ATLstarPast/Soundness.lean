import ATLstarPast.RestartSoundness

namespace ATLstarPast.Calculus
open Expr Game
universe u

set_option linter.unusedSimpArgs false in
theorem cyclic_admissible {n : Nat} (pol : Polarity) (C : Coalition n) {rule : Rule n}
    (member : rule ∈ (progressRules n pol C).drop 3) : rule.Admissible.{u} := by
  cases pol <;> simp [progressRules, op] at member <;> subst rule
  · intro state path prior game lab word k
    have shift v t := (Game.holds_iff.mp (prior (iffF (nextTime (atom (.path 0))) (atom (.path 0)))
      (by simp) game lab v t)).mp
    have step v t := (Game.holds_imp.mp (prior
      (imp (atom (.state 3))
        (can C (disj (untilF (atom (.state 0)) (conj (atom (.state 0)) (atom (.state 1))))
          (disj (untilF (atom (.state 0)) (conj (atom (.state 0))
            (conj (atom (.state 2)) (nextTime (atom (.state 3))))))
            (conj (always (atom (.state 0))) (atom (.path 0)))))))
      (by simp) game lab v t))
    apply Game.holds_imp.mpr
    exact fun ready => game.direct_cycle lab C _ _ _ _ _ (state 0).property (state 1).property
      (state 2).property (state 3).property shift step ready
  · intro state path prior game lab word k
    have shift v t := (Game.holds_iff.mp (prior (iffF (nextTime (atom (.path 0))) (atom (.path 0)))
      (by simp) game lab v t)).mp
    have step v t := (Game.holds_imp.mp (prior
      (imp (atom (.state 3))
        (dual C (disj (untilF (atom (.state 0)) (conj (atom (.state 0)) (atom (.state 1))))
          (disj (untilF (atom (.state 0)) (conj (atom (.state 0))
            (conj (atom (.state 2)) (nextTime (atom (.state 3))))))
            (conj (always (atom (.state 0))) (atom (.path 0)))))))
      (by simp) game lab v t))
    apply Game.holds_imp.mpr
    exact fun ready => game.dual_cycle lab C _ _ _ _ _ (state 0).property
      (state 2).property shift step ready

theorem splicing_sound (n : Nat) : SplicingSound.{u} n := by
  intro pol C rule member
  have split := List.take_append_drop 1 ((progressRules n pol C).drop 2)
  rw [← split, List.mem_append] at member
  rcases member with step | cyclic
  · exact last_step_admissible pol C step
  · rw [List.drop_drop] at cyclic
    exact cyclic_admissible pol C cyclic

/-- Soundness of every fixed template and of theorem-level uniform substitution. -/
theorem soundness {n : Nat} {f : Formula n} (proof : Proves f) : Valid.{u} f :=
  sound_given_splicing (splicing_sound n) proof

end ATLstarPast.Calculus

