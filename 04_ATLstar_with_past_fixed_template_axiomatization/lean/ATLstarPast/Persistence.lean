import ATLstarPast.Patching

namespace ATLstarPast
open Expr Game
universe u

private theorem first_time {p : Nat → Prop} (h : ∃ t, p t) :
    ∃ t, p t ∧ ∀ j, j < t → ¬ p j := by
  classical
  obtain ⟨t, ht⟩ := h
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases earlier : ∃ j, j < t ∧ p j
    · obtain ⟨j, hj, hp⟩ := earlier
      exact ih j hj hp
    · exact ⟨t, ht, fun j hj hp => earlier ⟨j, hj, hp⟩⟩

private theorem advance_before {goal stop : Nat → Prop} {start current : Nat}
    (hstart : goal start) (time : start ≤ current)
    (step : ∀ k, ¬ stop k → goal k → goal (k + 1))
    (before : ∀ j, start ≤ j → j < current → ¬ stop j) :
    goal current := by
  induction current with
  | zero =>
    have eq : start = 0 := by omega
    exact eq ▸ hstart
  | succ k ih =>
    by_cases eq : start = k + 1
    · exact eq ▸ hstart
    · exact step k (before k (by omega) (by omega))
        (ih (by omega) (fun j hj hj' => before j hj (by omega)))

namespace Game
variable {n : Nat} (game : Game.{u} n) (lab : game.HistoryValuation)

theorem direct_before_stop (C : Coalition n) (goal stop : Formula n)
    (stateStop : stop.isState = true)
    (advance : ∀ v k,
      ¬ game.HoldsWith lab stop v k →
      game.HoldsWith lab goal v k → game.HoldsWith lab goal v (k + 1))
    {w : game.Path} {k : Nat}
    (h : game.HoldsWith lab (.can C goal) w k) :
    ∃ strategy : game.Strategy, ∀ v, game.Outcome w k C strategy v →
      game.HoldsWith lab goal v k ∧
      ∀ t, k ≤ t → (∀ j, k ≤ j → j < t → ¬ game.HoldsWith lab stop v j) →
        game.HoldsWith lab (.can C goal) v t := by
  obtain ⟨strategy, guarantee⟩ := h
  refine ⟨strategy, fun v hv => ⟨guarantee v hv, fun t ht before => ?_⟩⟩
  refine ⟨game.restrict strategy (game.earlier v.val k t), fun out outcome => ?_⟩
  have full := game.continue_outcome ht hv.1 (fun j hj _ => hv.2 j hj) outcome
  refine advance_before (guarantee out full) ht (advance out) (fun j hj hj' => ?_)
  have same := SameHistory.mono game outcome.1 (show j ≤ t by omega)
  exact fun stopNow =>
    before j hj hj' ((game.state_history_invariant lab stop stateStop same).mp stopNow)

private theorem residual_result (goal stop retained : Formula n) {v : game.Path} {k : Nat}
    (holdsGoal : game.HoldsWith lab goal v k)
    (keep : ∀ t, k ≤ t → (∀ j, k ≤ j → j < t → ¬ game.HoldsWith lab stop v j) →
      game.HoldsWith lab retained v t) :
    game.HoldsWith lab
      (disj (untilF (conj retained (neg stop)) (conj retained stop))
        (conj (always (conj retained (neg stop))) goal)) v k := by
  classical
  apply Game.holds_disj.mpr
  by_cases hit : ∃ t, k ≤ t ∧ game.HoldsWith lab stop v t
  · obtain ⟨t, ⟨ht, hstop⟩, least⟩ := first_time hit
    have before j (hj : k ≤ j) (hj' : j < t) :
        ¬ game.HoldsWith lab stop v j := fun stopNow => least j hj' ⟨hj, stopNow⟩
    exact Or.inl ⟨t, ht, ⟨keep t ht before, hstop⟩,
      fun j hj hj' => ⟨keep j hj (fun s hs hs' => before s hs (by omega)), before j hj hj'⟩⟩
  · exact Or.inr ⟨Game.holds_always.mpr (fun j hj =>
      ⟨keep j hj (fun s hs _ hstop => hit ⟨s, hs, hstop⟩), fun hstop => hit ⟨j, hj, hstop⟩⟩),
      holdsGoal⟩

theorem direct_residual (C : Coalition n) (goal stop : Formula n)
    (stateStop : stop.isState = true)
    (advance : ∀ v k,
      ¬ game.HoldsWith lab stop v k →
      game.HoldsWith lab goal v k → game.HoldsWith lab goal v (k + 1))
    {w : game.Path} {k : Nat}
    (h : game.HoldsWith lab (.can C goal) w k) :
    game.HoldsWith lab (.can C
      (disj (untilF (conj (.can C goal) (neg stop)) (conj (.can C goal) stop))
        (conj (always (conj (.can C goal) (neg stop))) goal))) w k := by
  classical
  obtain ⟨strategy, guarantee⟩ := game.direct_before_stop lab C goal stop stateStop advance h
  exact ⟨strategy, fun v hv =>
    game.residual_result lab goal stop _ (guarantee v hv).1 (guarantee v hv).2⟩

theorem exit_progress_step (stay stop condition : Formula n)
    (shift : ∀ v k, game.HoldsWith lab condition v k →
      game.HoldsWith lab condition v (k + 1)) (v : game.Path) (k : Nat)
    (noExit : ¬ game.HoldsWith lab stop v k) :
    game.HoldsWith lab (disj (untilF stay stop) (conj (always stay) condition)) v k →
    game.HoldsWith lab (disj (untilF stay stop) (conj (always stay) condition)) v (k + 1) := by
  intro progress
  apply Game.holds_disj.mpr
  cases Game.holds_disj.mp progress with
  | inl untilExit =>
    obtain ⟨t, ht, exitNow, before⟩ := untilExit
    have different : t ≠ k := fun eq => noExit (eq ▸ exitNow)
    exact Or.inl ⟨t, by omega, exitNow, fun j hj hj' => before j (by omega) hj'⟩
  | inr h =>
    exact Or.inr ⟨Game.holds_always.mpr (fun t ht => Game.holds_always.mp h.1 t (by omega)),
      shift v k h.2⟩

private theorem exit_result (stay stop condition retained : Formula n) {v : game.Path} {k : Nat}
    (progress : game.HoldsWith lab (disj (untilF stay stop) (conj (always stay) condition)) v k)
    (keep : ∀ t, k ≤ t → (∀ j, k ≤ j → j < t → ¬ game.HoldsWith lab stop v j) →
      game.HoldsWith lab retained v t) :
    game.HoldsWith lab
      (disj (untilF (conj stay retained) stop)
        (conj (always (conj stay retained)) condition)) v k := by
  classical
  apply Game.holds_disj.mpr
  by_cases hit : ∃ t, k ≤ t ∧ game.HoldsWith lab stop v t
  · obtain ⟨t, ⟨ht, hstop⟩, least⟩ := first_time hit
    have before j (hj : k ≤ j) (hj' : j < t) :
        ¬ game.HoldsWith lab stop v j := fun stopNow => least j hj' ⟨hj, stopNow⟩
    refine Or.inl ⟨t, ht, hstop, fun j hj hj' => ⟨?_,
      keep j hj (fun s hs hs' => before s hs (by omega))⟩⟩
    cases Game.holds_disj.mp progress with
    | inl untilExit =>
      obtain ⟨finish, hf, hexit, hstay⟩ := untilExit
      have htf : t ≤ finish := Nat.le_of_not_gt (fun h => least finish h ⟨hf, hexit⟩)
      exact hstay j hj (by omega)
    | inr forever => exact Game.holds_always.mp forever.1 j hj
  · cases Game.holds_disj.mp progress with
    | inl untilExit =>
      obtain ⟨t, ht, hs, _⟩ := untilExit
      exact (hit ⟨t, ht, hs⟩).elim
    | inr holds =>
      exact Or.inr ⟨Game.holds_always.mpr (fun j hj =>
        ⟨Game.holds_always.mp holds.1 j hj,
          keep j hj (fun t ht _ hstop => hit ⟨t, ht, hstop⟩)⟩), holds.2⟩

theorem direct_exit (C : Coalition n) (stay stop condition : Formula n)
    (stateStop : stop.isState = true)
    (shift : ∀ v k, game.HoldsWith lab condition v k →
      game.HoldsWith lab condition v (k + 1))
    {w : game.Path} {k : Nat}
    (h : game.HoldsWith lab (.can C (disj (untilF stay stop) (conj (always stay) condition))) w k) :
    game.HoldsWith lab (.can C (disj
      (untilF (conj stay (.can C (disj (untilF stay stop) (conj (always stay) condition)))) stop)
      (conj (always (conj stay (.can C (disj (untilF stay stop) (conj (always stay) condition)))))
        condition))) w k := by
  classical
  obtain ⟨strategy, guarantee⟩ := game.direct_before_stop lab C _ stop stateStop
    (game.exit_progress_step lab stay stop condition shift) h
  exact ⟨strategy, fun v hv =>
    game.exit_result lab stay stop condition _ (guarantee v hv).1 (guarantee v hv).2⟩

end Game
namespace Game

variable {n : Nat} (game : Game.{u} n)

theorem history_from_earlier {w v : game.Path} {start finish : Nat} (time : start ≤ finish)
    (base : game.SameHistory w v start)
    (earlierEq : game.earlier w.val start finish = game.earlier v.val start finish)
    (lastEq : w.val finish = v.val finish) : game.SameHistory w v finish := by
  intro j hj
  by_cases prior : j ≤ start
  · exact base j prior
  by_cases last : j = finish
  · exact last ▸ lastEq
  have hw : j - start < (game.earlier w.val start finish).length := by
    rw [game.earlier_length]
    omega
  have hv : j - start < (game.earlier v.val start finish).length := by
    rw [game.earlier_length]
    omega
  have eq := congrArg (fun l : List game.State => l[j - start]?) earlierEq
  rw [List.getElem?_eq_getElem hw, List.getElem?_eq_getElem hv, game.earlier_get,
    game.earlier_get] at eq
  have index : start + (j - start) = j := by omega
  exact index ▸ Option.some.inj eq

variable (lab : game.HistoryValuation)

theorem dual_before_stop (C : Coalition n) (goal stop : Formula n)
    (stateStop : stop.isState = true)
    (advance : ∀ v k,
      ¬ game.HoldsWith lab stop v k →
      game.HoldsWith lab goal v k → game.HoldsWith lab goal v (k + 1))
    {w : game.Path} {k : Nat}
    (h : game.HoldsWith lab (dual C goal) w k)
    (original : game.Strategy) :
    ∃ v, game.Outcome w k C original v ∧ game.HoldsWith lab goal v k ∧
      ∀ t, k ≤ t → (∀ j, k ≤ j → j < t → ¬ game.HoldsWith lab stop v j) →
        game.HoldsWith lab (dual C goal) v t := by
  classical
  let flag (v : game.Path) (t : Nat) :=
    (∀ j, k ≤ j → j < t → ¬ game.HoldsWith lab stop v j) ∧
      ¬ game.HoldsWith lab (dual C goal) v t
  have flag_congr {v out : game.Path} {t : Nat} (hist : game.SameHistory v out t) :
      flag v t ↔ flag out t := by
    have inv (j : Nat) (hj : j < t) :=
      game.state_history_invariant lab stop stateStop
        (SameHistory.mono game hist (Nat.le_of_lt hj))
    have strategic := game.state_history_invariant lab (dual C goal) rfl hist
    exact and_congr
      ⟨fun h j hk hj hStop => h j hk hj ((inv j hj).mpr hStop),
       fun h j hk hj hStop => h j hk hj ((inv j hj).mp hStop)⟩
      (not_congr strategic)
  let eligible (past : List game.State) (state : game.State) :=
    ∃ rep : game.Path, game.SameHistory rep w k ∧
      game.earlier rep.val k (k + past.length) = past ∧
      rep.val (k + past.length) = state ∧ flag rep (k + past.length)
  have choice_for (past : List game.State) (state : game.State) (found : eligible past state) :
      ∃ continuation : game.Strategy, ∀ rep,
        game.SameHistory rep w k → game.earlier rep.val k (k + past.length) = past →
        rep.val (k + past.length) = state → ∀ out,
          game.Outcome rep (k + past.length) C continuation out →
          ¬ game.HoldsWith lab goal out (k + past.length) := by
    obtain ⟨v, rootEq, earlierEq, lastEq, failed⟩ := found
    have winNeg : game.HoldsWith lab (.can C (.neg goal)) v (k + past.length) :=
      Classical.not_not.mp failed.2
    obtain ⟨continuation, guarantee⟩ := winNeg
    refine ⟨continuation, fun rep repRoot repPast repLast out outcome => ?_⟩
    have repEq := game.history_from_earlier (show k ≤ k + past.length by omega)
      (SameHistory.trans game repRoot (SameHistory.symm game rootEq))
      (repPast.trans earlierEq.symm) (repLast.trans lastEq.symm)
    exact guarantee out ((game.outcome_congr repEq).mp outcome)
  let table (past : List game.State) (state : game.State) : Option game.Strategy :=
    if found : eligible past state then some (Classical.choose (choice_for past state found))
    else none
  obtain ⟨v, modified, goalAtStart⟩ :=
    (game.dual_holds lab C goal w k).mp h (game.patch table original)
  have time_eq (t : Nat) (ht : k ≤ t) :
      k + (game.earlier v.val k t).length = t := by
    rw [game.earlier_length]
    omega
  have quiet (t : Nat) (ht : k ≤ t) (noFlag : ¬ flag v t) :
      table (game.earlier v.val k t) (v.val t) = none := by
    have notEligible : ¬ eligible (game.earlier v.val k t) (v.val t) := by
      rintro ⟨rep, repRoot, earlierEq, lastEq, flagged⟩
      rw [time_eq t ht] at earlierEq lastEq flagged
      have same := game.history_from_earlier ht
        (SameHistory.trans game repRoot (SameHistory.symm game modified.1)) earlierEq lastEq
      exact noFlag ((flag_congr same).mp flagged)
    exact dite_eq_right notEligible
  have unflagged : ∀ t, k ≤ t → ¬ flag v t := by
    intro t ht contrary
    have event : ∃ u, k ≤ u ∧ flag v u := ⟨t, ht, contrary⟩
    obtain ⟨first, ⟨firstTime, flagged⟩, earlier⟩ := first_time event
    let past := game.earlier v.val k first
    have len : k + past.length = first := time_eq first firstTime
    have found : eligible past (v.val first) := by
      refine ⟨v, modified.1, ?_, ?_, ?_⟩
      · rw [len]
      · rw [len]
      · rw [len]
        exact flagged
    let continuation := Classical.choose (choice_for past (v.val first) found)
    have picked : table past (v.val first) = some continuation := dite_eq_left found
    have tail := game.restrict_patch_outcome firstTime modified
      (fun j hj hj' => quiet j hj (fun hf => earlier j hj' ⟨hj, hf⟩)) picked
    have defeat := Classical.choose_spec (choice_for past (v.val first) found)
    have fails : ¬ game.HoldsWith lab goal v first := by
      have atTime : game.Outcome v (k + past.length) C continuation v := by rw [len]; exact tail
      have bad := defeat v modified.1 (by rw [len]) (by rw [len]) v atTime
      simpa only [len] using bad
    exact fails (advance_before goalAtStart firstTime (advance v) flagged.1)
  refine ⟨v, game.patch_outcome_original modified (fun j hj => quiet j hj (unflagged j hj)),
    goalAtStart, fun t ht before => ?_⟩
  exact Classical.byContradiction (fun lacks => unflagged t ht ⟨before, lacks⟩)

theorem dual_residual (C : Coalition n) (goal stop : Formula n)
    (stateStop : stop.isState = true)
    (advance : ∀ v k,
      ¬ game.HoldsWith lab stop v k →
      game.HoldsWith lab goal v k → game.HoldsWith lab goal v (k + 1))
    {w : game.Path} {k : Nat}
    (h : game.HoldsWith lab (dual C goal) w k) :
    game.HoldsWith lab (dual C
      (disj (untilF (conj (dual C goal) (neg stop)) (conj (dual C goal) stop))
        (conj (always (conj (dual C goal) (neg stop))) goal))) w k := by
  apply (game.dual_holds _ _ _ _ _).mpr
  intro original
  obtain ⟨v, outcome, holdsGoal, keep⟩ :=
    game.dual_before_stop lab C goal stop stateStop advance h original
  exact ⟨v, outcome, game.residual_result lab goal stop _ holdsGoal keep⟩

theorem dual_exit (C : Coalition n) (stay stop condition : Formula n)
    (stateStop : stop.isState = true)
    (shift : ∀ v k, game.HoldsWith lab condition v k →
      game.HoldsWith lab condition v (k + 1))
    {w : game.Path} {k : Nat}
    (h : game.HoldsWith lab (dual C (disj (untilF stay stop) (conj (always stay) condition))) w k) :
    game.HoldsWith lab (dual C (disj
      (untilF (conj stay (dual C (disj (untilF stay stop) (conj (always stay) condition)))) stop)
      (conj (always (conj stay (dual C (disj (untilF stay stop) (conj (always stay) condition)))))
        condition))) w k := by
  apply (game.dual_holds _ _ _ _ _).mpr
  intro original
  obtain ⟨v, outcome, progress, keep⟩ := game.dual_before_stop lab C _ stop stateStop
    (game.exit_progress_step lab stay stop condition shift) h original
  exact ⟨v, outcome, game.exit_result lab stay stop condition _ progress keep⟩

end Game

end ATLstarPast



