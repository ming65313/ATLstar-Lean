import ATLstarPast.ProgressSoundness

namespace ATLstarPast
open Expr Game
universe u

theorem least_task {pred : Nat → Prop} (h : ∃ j, pred j) :
    ∃ j, pred j ∧ ∀ i, i < j → ¬ pred i := by
  classical
  obtain ⟨j, hj⟩ := h
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases lower : ∃ i, i < j ∧ pred i
    · obtain ⟨i, hi, hp⟩ := lower
      exact ih i hi hp
    · exact ⟨j, hj, fun i hi hp => lower ⟨i, hi, hp⟩⟩

namespace Game
variable {n : Nat} (game : Game.{u} n) (lab : game.HistoryValuation)

/-- Assign continuation strategies by finite histories. Invariance of the
    trigger and the continuation guarantee makes the representative irrelevant. -/
theorem patch_table (C : Coalition n) (root : game.Path) (start : Nat)
    (trigger : game.Path → Nat → Prop)
    (invariant : ∀ {v out t}, game.SameHistory v out t → (trigger v t ↔ trigger out t))
    (goal : Formula n)
    (can : ∀ v t, trigger v t → game.HoldsWith lab (.can C goal) v t) :
    ∃ table : List game.State → game.State → Option game.Strategy,
      ∀ v t, game.SameHistory v root start → start ≤ t →
        (¬ trigger v t → table (game.earlier v.val start t) (v.val t) = none) ∧
        (trigger v t → ∃ strategy,
          table (game.earlier v.val start t) (v.val t) = some strategy ∧
          ∀ out, game.Outcome v t C strategy out → game.HoldsWith lab goal out t) := by
  classical
  let eligible (past : List game.State) (state : game.State) :=
    ∃ v : game.Path, game.SameHistory v root start ∧
      game.earlier v.val start (start + past.length) = past ∧
      v.val (start + past.length) = state ∧ trigger v (start + past.length)
  have chosen (past : List game.State) (state : game.State) (found : eligible past state) :
      ∃ strategy : game.Strategy,
        ∀ v, game.SameHistory v root start →
          game.earlier v.val start (start + past.length) = past →
          v.val (start + past.length) = state →
          ∀ out, game.Outcome v (start + past.length) C strategy out →
            game.HoldsWith lab goal out (start + past.length) := by
    obtain ⟨rep, repRoot, repPast, repState, repTrigger⟩ := found
    obtain ⟨strategy, succeeds⟩ := can rep (start + past.length) repTrigger
    refine ⟨strategy, fun v vRoot vPast vState out hOut => ?_⟩
    have agree := game.history_from_earlier (show start ≤ start + past.length by omega)
      (SameHistory.trans game vRoot (SameHistory.symm game repRoot))
      (vPast.trans repPast.symm) (vState.trans repState.symm)
    exact succeeds out ((game.outcome_congr agree).mp hOut)
  let table (past : List game.State) (state : game.State) : Option game.Strategy :=
    if found : eligible past state then some (Classical.choose (chosen past state found))
    else none
  refine ⟨table, fun v t vRoot ht => ⟨fun quiet => ?_, fun trig => ?_⟩⟩
  · have len : start + (game.earlier v.val start t).length = t := by
      rw [game.earlier_length]
      omega
    have absent : ¬ eligible (game.earlier v.val start t) (v.val t) := by
      rintro ⟨rep, repRoot, repPast, repState, repTrigger⟩
      rw [len] at repPast repState repTrigger
      have agree := game.history_from_earlier ht
        (SameHistory.trans game repRoot (SameHistory.symm game vRoot)) repPast repState
      exact quiet ((invariant agree).mp repTrigger)
    exact dite_eq_right absent
  · let past := game.earlier v.val start t
    have len : start + past.length = t := by
      simp only [past, game.earlier_length]
      omega
    have found : eligible past (v.val t) := by
      refine ⟨v, vRoot, ?_, ?_, ?_⟩
      · rw [len]
      · rw [len]
      · rw [len]; exact trig
    let strategy := Classical.choose (chosen past (v.val t) found)
    refine ⟨strategy, dite_eq_left found, fun out hOut => ?_⟩
    have atTime : game.Outcome v (start + past.length) C strategy out := by
      rw [len]
      exact hOut
    have holds := Classical.choose_spec (chosen past (v.val t) found)
      v vRoot (by rw [len]) (by rw [len]) out atTime
    simpa only [len] using holds

theorem direct_splice_last (C : Coalition n) (a b c d alternative : Formula n)
    (ha : a.isState = true) (hb : b.isState = true) (hc : c.isState = true)
    {w : game.Path} {k : Nat}
    (h : game.HoldsWith lab (.can C
      (disj (untilF a (disj b (conj c (.can C (.nextTime d))))) alternative)) w k) :
    game.HoldsWith lab (.can C (disj (untilF a (disj b (conj c (.nextTime d)))) alternative))
      w k := by
  classical
  obtain ⟨original, guarantee⟩ := h
  let trigger (v : game.Path) (t : Nat) :=
    (∀ j, k ≤ j → j < t → game.HoldsWith lab a v j) ∧
    ¬ game.HoldsWith lab b v t ∧ game.HoldsWith lab c v t ∧
      game.HoldsWith lab (.can C (.nextTime d)) v t
  have invariant {v out : game.Path} {t : Nat} (same : game.SameHistory v out t) :
      trigger v t ↔ trigger out t := by
    have first (j : Nat) (hj : j < t) := game.state_history_invariant lab a ha
      (SameHistory.mono game same (Nat.le_of_lt hj))
    exact and_congr
      ⟨fun h j hj ht => (first j ht).mp (h j hj ht),
       fun h j hj ht => (first j ht).mpr (h j hj ht)⟩
      (and_congr (not_congr (game.state_history_invariant lab b hb same))
        (and_congr (game.state_history_invariant lab c hc same)
          (game.state_history_invariant lab (.can C (.nextTime d)) rfl same)))
  obtain ⟨table, ht⟩ := game.patch_table lab C w k trigger invariant (.nextTime d)
    (fun _ _ marked => marked.2.2.2)
  refine ⟨game.patch table original, fun v hv => Game.holds_disj.mpr ?_⟩
  by_cases event : ∃ t, k ≤ t ∧ trigger v t
  · obtain ⟨t, ⟨kt, marked⟩, first⟩ := least_task event
    obtain ⟨continuation, chosen, wins⟩ := (ht v t hv.1 kt).2 marked
    have tail := game.restrict_patch_outcome kt hv
      (fun j jk jt => (ht v j hv.1 jk).1 (fun h => first j jt ⟨jk, h⟩)) chosen
    exact Or.inl ⟨t, kt, Game.holds_disj.mpr (Or.inr ⟨marked.2.2.1, wins v tail⟩), marked.1⟩
  · have before := game.patch_outcome_original hv
      (fun t kt => (ht v t hv.1 kt).1 (fun found => event ⟨t, kt, found⟩))
    cases Game.holds_disj.mp (guarantee v before) with
    | inl finite =>
      obtain ⟨t, kt, target, preceding⟩ := finite
      by_cases finish : game.HoldsWith lab b v t
      · exact Or.inl ⟨t, kt, Game.holds_disj.mpr (Or.inl finish), preceding⟩
      · cases Game.holds_disj.mp target with
        | inl hb' => exact (finish hb').elim
        | inr remaining => exact (event ⟨t, kt, preceding, finish, remaining⟩).elim
    | inr other => exact Or.inr other

theorem dual_splice_last (C : Coalition n) (a b c d alternative : Formula n)
    (ha : a.isState = true) (hc : c.isState = true)
    {w : game.Path} {k : Nat}
    (h : game.HoldsWith lab (dual C
      (disj (untilF a (disj b (conj c (dual C (.nextTime d))))) alternative)) w k) :
    game.HoldsWith lab (dual C (disj (untilF a (disj b (conj c (.nextTime d)))) alternative))
      w k := by
  apply (game.dual_holds _ _ _ _ _).mpr
  intro original
  obtain ⟨v, hv, goal⟩ := (game.dual_holds _ _ _ _ _).mp h original
  cases Game.holds_disj.mp goal with
  | inr other => exact ⟨v, hv, Game.holds_disj.mpr (Or.inr other)⟩
  | inl finite =>
    obtain ⟨t, ht, target, before⟩ := finite
    cases Game.holds_disj.mp target with
    | inl bNow =>
      exact ⟨v, hv, Game.holds_disj.mpr
        (Or.inl ⟨t, ht, Game.holds_disj.mpr (Or.inl bNow), before⟩)⟩
    | inr hit =>
      obtain ⟨out, tail, hNext⟩ := (game.dual_holds _ _ _ _ _).mp hit.2
        (game.restrict original (game.earlier v.val k t))
      have outcome := game.continue_outcome ht hv.1 (fun j hj _ => hv.2 j hj) tail
      refine ⟨out, outcome, Game.holds_disj.mpr
        (Or.inl ⟨t, ht, Game.holds_disj.mpr (Or.inr ⟨?_, hNext⟩), ?_⟩)⟩
      · exact (game.state_history_invariant lab c hc tail.1).mpr hit.1
      · intro j hj hj'
        exact (game.state_history_invariant lab a ha
          (SameHistory.mono game tail.1 (Nat.le_of_lt hj'))).mpr (before j hj hj')

end Game

namespace Calculus

theorem last_step_admissible {n : Nat} (pol : Polarity) (C : Coalition n) {rule : Rule n}
    (member : rule ∈ ((progressRules n pol C).drop 2).take 1) : rule.Admissible.{u} := by
  cases pol <;> simp [progressRules, op] at member <;> subst rule
  · intro state path _ game lab w k
    apply Game.holds_imp.mpr
    exact fun h => game.direct_splice_last lab C _ _ _ _ _
      (state 0).property (state 1).property (state 2).property h
  · intro state path _ game lab w k
    apply Game.holds_imp.mpr
    exact fun h => game.dual_splice_last lab C _ _ _ _ _
      (state 0).property (state 2).property h

end Calculus
end ATLstarPast


