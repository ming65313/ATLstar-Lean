import ATLstarPast.ProgressSoundness

namespace ATLstarPast

/-- The census distinguishes the fixed rule list from uniform substitution,
    which is a separate theorem-level constructor. -/
example : (Calculus.rules 1).length = 77 := by decide
set_option maxRecDepth 2000 in
example : (Calculus.rules 2).length = 121 := by decide

private def historyExample : Game 1 where
  State := Bool
  nonemptyState := ⟨true⟩
  Action _ _ := Bool
  nonemptyAction _ _ := ⟨false⟩
  outcome _ move := move 0
  value _ state := state = true

private def firstThenFalse : historyExample.Path :=
  ⟨fun t => decide (t = 0), fun k => ⟨fun _ => decide (k + 1 = 0), rfl⟩⟩

/-- Switching at position 1 retains the true proposition at position 0. -/
example : historyExample.Holds (.can 1 (.previous (.atom 0))) firstThenFalse 1 := by
  refine ⟨historyExample.defaultStrategy, fun v outcome => ⟨by decide, ?_⟩⟩
  change v.val 0 = true
  rw [outcome.1 0 (by decide)]
  rfl

/-- At position 0, the strong previous operator is false on every result. -/
example : ¬ historyExample.Holds (.can 1 (.previous (.atom 0))) firstThenFalse 0 := by
  rintro ⟨strategy, guarantee⟩
  have result := guarantee _ (historyExample.play_outcome firstThenFalse 0 1 strategy)
  exact Nat.lt_irrefl 0 result.1

end ATLstarPast


