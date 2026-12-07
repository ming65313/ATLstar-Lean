import ATLstarPast.StrategicSoundness

namespace ATLstarPast.Game

open Expr
universe u
variable {n : Nat} (game : Game.{u} n)

/-- The local outcome condition at a single step. -/
def FollowsAt (start : Nat) (C : Coalition n) (strategy : game.Strategy)
    (word : game.Path) (k : Nat) : Prop :=
  ∃ move : game.Joint (word.val k),
    (∀ i, C.getLsbD i.val = true →
      move i = strategy (game.earlier word.val start k) (word.val k) i) ∧
    game.outcome (word.val k) move = word.val (k + 1)

theorem followsAt_congr {start k : Nat} {C : Coalition n} {strategy : game.Strategy}
    {w v : game.Path} (same : game.SameHistory w v (k + 1)) :
    game.FollowsAt start C strategy w k ↔ game.FollowsAt start C strategy v k := by
  have histories := game.earlier_eq (start := start)
    (SameHistory.mono game same (Nat.le_succ k))
  unfold FollowsAt
  rw [histories, same k (Nat.le_succ k), same (k + 1) (Nat.le_refl _)]

/-- Restriction of a strategy after the already-completed part of its own history. -/
def restrict (strategy : game.Strategy) (initial : List game.State) : game.Strategy :=
  fun history state => strategy (initial ++ history) state

theorem continue_outcome {root intermediate word : game.Path} {start cut : Nat}
    {C : Coalition n} {strategy : game.Strategy} (time : start ≤ cut)
    (same : game.SameHistory intermediate root start)
    (before : ∀ k, start ≤ k → k < cut → game.FollowsAt start C strategy intermediate k)
    (later : game.Outcome intermediate cut C
      (game.restrict strategy (game.earlier intermediate.val start cut)) word) :
    game.Outcome root start C strategy word := by
  refine ⟨SameHistory.trans game (SameHistory.mono game later.1 time) same,
    fun k hk => ?_⟩
  change game.FollowsAt start C strategy word k
  by_cases h : k < cut
  · exact (game.followsAt_congr (SameHistory.mono game later.1 (by omega))).mpr (before k hk h)
  · have hc : cut ≤ k := by omega
    obtain ⟨joint, agrees, edge⟩ := later.2 k hc
    have hp := game.earlier_eq (start := start) later.1
    have hlist := game.earlier_append word.val time hc
    refine ⟨joint, fun i hi => ?_, edge⟩
    rw [hlist, hp]
    exact agrees i hi

theorem earlier_one (word : Nat → game.State) (start : Nat) :
    game.earlier word start (start + 1) = [word start] := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have eq : i = 0 := by simp at hj; omega
    subst i
    rw [game.earlier_get]
    simp

/-- Joint continuation conditioned on the actual first successor. -/
def joinAfterFirst (first : game.Strategy) (continuation : game.State → game.Strategy) :
    game.Strategy :=
  fun history state =>
    match history with
    | [] => first [] state
    | _ :: tail => continuation (tail.headD state) tail state

theorem join_first_matches (first : game.Strategy)
    (continuation : game.State → game.Strategy) (word : game.Path) (start : Nat)
    (C : Coalition n) (h : game.FollowsAt start C (game.joinAfterFirst first continuation)
      word start) :
    game.FollowsAt start C first word start := by
  simpa only [FollowsAt, earlier_self, joinAfterFirst] using h

theorem join_tail_matches (first : game.Strategy)
    (continuation : game.State → game.Strategy) (word : game.Path) (start k : Nat)
    (hk : start + 1 ≤ k) (C : Coalition n)
    (h : game.FollowsAt start C (game.joinAfterFirst first continuation) word k) :
    game.FollowsAt (start + 1) C (continuation (word.val (start + 1))) word k := by
  have split := game.earlier_append word.val (show start ≤ start + 1 by omega) hk
  rw [game.earlier_one] at split
  have head : (game.earlier word.val (start + 1) k).headD (word.val k) =
      word.val (start + 1) := by
    by_cases eq : k = start + 1
    · rw [eq, game.earlier_self]
      rfl
    · have nonempty : 0 < (game.earlier word.val (start + 1) k).length := by
        rw [game.earlier_length]
        omega
      have hhead (xs : List game.State) (hh : 0 < xs.length) :
          xs.headD (word.val k) = xs[0] := by
        cases xs with
        | nil => exact (Nat.not_lt_zero _ hh).elim
        | cons => rfl
      rw [hhead _ nonempty, game.earlier_get]
  unfold FollowsAt at h ⊢
  rw [split] at h
  simpa only [List.singleton_append, joinAfterFirst, head] using h

theorem can_next (valuation : game.HistoryValuation) (C : Coalition n)
    (a : Formula n) (w : game.Path) (k : Nat) :
    game.HoldsWith valuation (.can C (.nextTime a)) w k ↔
      game.HoldsWith valuation (.can C (.nextTime (.can C a))) w k := by
  classical
  constructor
  · rintro ⟨strategy, guarantee⟩
    refine ⟨strategy, fun word outcome => ?_⟩
    exact ⟨game.restrict strategy (game.earlier word.val k (k + 1)),
      fun out tail => guarantee out (game.continue_outcome (by omega) outcome.1
        (fun j hj _ => outcome.2 j hj) tail)⟩
  · rintro ⟨first, guarantee⟩
    let available (state : game.State) := ∃ word : game.Path,
      game.Outcome w k C first word ∧ word.val (k + 1) = state
    have choose_tail (state : game.State) (h : available state) :
        ∃ word : game.Path, game.Outcome w k C first word ∧ word.val (k + 1) = state ∧
          ∃ strategy : game.Strategy, ∀ out, game.Outcome word (k + 1) C strategy out →
            game.HoldsWith valuation a out (k + 1) := by
      obtain ⟨word, hw, hs⟩ := h
      exact ⟨word, hw, hs, guarantee word hw⟩
    let tail (state : game.State) : game.Strategy :=
      if h : available state then Classical.choose (Classical.choose_spec (choose_tail state h)).2.2
      else game.defaultStrategy
    refine ⟨game.joinAfterFirst first tail, fun v hv => ?_⟩
    let continuation := game.restrict first (game.earlier v.val k (k + 1))
    have next_outcome := game.play_outcome v (k + 1) C continuation
    have avail : available (v.val (k + 1)) := by
      refine ⟨_, game.continue_outcome (by omega) hv.1 (fun j hj hj' => ?_) next_outcome,
        next_outcome.1 (k + 1) (by omega)⟩
      have eq : j = k := by omega
      subst j
      exact game.join_first_matches first tail v k C (hv.2 k (by omega))
    let selected := Classical.choose (choose_tail (v.val (k + 1)) avail)
    have agree : game.SameHistory v selected (k + 1) := by
      intro j hj
      by_cases eq : j = k + 1
      · exact eq ▸ (Classical.choose_spec (choose_tail (v.val (k + 1)) avail)).2.1.symm
      · exact (hv.1 j (by omega)).trans
          (((Classical.choose_spec (choose_tail (v.val (k + 1)) avail)).1.1 j (by omega)).symm)
    have outcome : game.Outcome selected (k + 1) C (tail (v.val (k + 1))) v :=
      ⟨agree, fun j hj => game.join_tail_matches first tail v k j hj C (hv.2 j (by omega))⟩
    have holds := Classical.choose_spec
      (Classical.choose_spec (choose_tail (v.val (k + 1)) avail)).2.2
    dsimp [tail] at outcome
    rw [dite_eq_left avail] at outcome
    exact holds v outcome

theorem dual_next (valuation : game.HistoryValuation) (C : Coalition n)
    (a : Formula n) (w : game.Path) (k : Nat) :
    game.HoldsWith valuation (dual C (.nextTime a)) w k ↔
      game.HoldsWith valuation (dual C (.nextTime (dual C a))) w k := by
  classical
  change (¬ game.HoldsWith valuation (.can C (.nextTime (.neg a))) w k) ↔ _
  rw [game.can_next]
  simp only [Expr.dual, HoldsWith, Classical.not_not]

end ATLstarPast.Game



