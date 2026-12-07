import ATLstarPast.InfiniteSplicing

namespace ATLstarPast
open Expr Game
universe u

private theorem greatest_task {p : Nat → Prop} {bound : Nat} (h : ∃ t, t ≤ bound ∧ p t) :
    ∃ t, t ≤ bound ∧ p t ∧ ∀ j, t < j → j ≤ bound → ¬ p j := by
  classical
  induction bound with
  | zero =>
    obtain ⟨t, ht, hp⟩ := h
    exact ⟨t, ht, hp, fun j h1 h2 => by omega⟩
  | succ bound ih =>
    by_cases last : p (bound + 1)
    · exact ⟨bound + 1, Nat.le_refl _, last, fun j hj hj' => by omega⟩
    · obtain ⟨t, ht, hp⟩ := h
      have ht' : t ≤ bound := by
        by_cases eq : t = bound + 1
        · exact (last (eq ▸ hp)).elim
        · omega
      obtain ⟨j, hj, hpj, top⟩ := ih ⟨t, ht', hp⟩
      refine ⟨j, by omega, hpj, fun i hji hi ni => ?_⟩
      by_cases eq : i = bound + 1
      · exact last (eq ▸ ni)
      · exact top i hji (by omega) ni

namespace Game
variable {n : Nat} (game : Game.{u} n)

def scanLast (table : List game.State → game.State → Option game.Strategy)
    (seen rest : List game.State) (current : game.State)
    (fallback : game.Joint current) : game.Joint current :=
  match rest with
  | [] => (table seen current).elim fallback (fun continuation => continuation [] current)
  | state :: tail =>
    let backup := (table seen state).elim fallback
      (fun continuation => continuation (state :: tail) current)
    scanLast table (seen ++ [state]) tail current backup

def restart (table : List game.State → game.State → Option game.Strategy)
    (original : game.Strategy) : game.Strategy :=
  fun past state => game.scanLast table [] past state (original past state)

theorem scanLast_split (table : List game.State → game.State → Option game.Strategy)
    (seen passed rest : List game.State) (current : game.State) (initial : game.Joint current) :
    ∃ backup, game.scanLast table seen (passed ++ rest) current initial =
      game.scanLast table (seen ++ passed) rest current backup := by
  induction passed generalizing seen initial with
  | nil => exact ⟨initial, by simp⟩
  | cons state tail ih =>
    rw [List.cons_append, scanLast]
    simpa only [List.append_assoc, List.singleton_append] using
      ih (seen ++ [state]) ((table seen state).elim initial
        (fun continuation => continuation (state :: (tail ++ rest)) current))

theorem scanLast_quiet (table : List game.State → game.State → Option game.Strategy)
    (seen rest : List game.State) (current : game.State) (fallback : game.Joint current)
    (quiet : ∀ i (hi : i < rest.length), table (seen ++ rest.take i) rest[i] = none)
    (noCurrent : table (seen ++ rest) current = none) :
    game.scanLast table seen rest current fallback = fallback := by
  induction rest generalizing seen with
  | nil =>
    simp only [List.append_nil] at noCurrent
    rw [scanLast, noCurrent]
    rfl
  | cons state tail ih =>
    have unmarked := quiet 0 (by simp)
    simp only [List.take_zero, List.append_nil, List.getElem_cons_zero] at unmarked
    rw [scanLast, unmarked]
    apply ih
    · intro i hi
      have prior := quiet (i + 1) (by simpa using hi)
      change table (seen ++ state :: tail.take i) tail[i] = none at prior
      simpa [List.append_assoc] using prior
    · simpa [List.append_assoc] using noCurrent

theorem restart_marked (table : List game.State → game.State → Option game.Strategy)
    (original : game.Strategy) (v : game.Path) {start cut current : Nat}
    (before : start ≤ cut) (after : cut ≤ current) {strategy : game.Strategy}
    (chosen : table (game.earlier v.val start cut) (v.val cut) = some strategy)
    (quiet : ∀ t, cut < t → t ≤ current → table (game.earlier v.val start t) (v.val t) = none) :
    game.restart table original (game.earlier v.val start current) (v.val current) =
      strategy (game.earlier v.val cut current) (v.val current) := by
  let passed := game.earlier v.val start cut
  let rest := game.earlier v.val cut current
  have split : game.earlier v.val start current = passed ++ rest :=
    game.earlier_append v.val before after
  unfold restart
  rw [split]
  obtain ⟨backup, eq⟩ := game.scanLast_split table [] passed rest (v.val current)
    (original (passed ++ rest) (v.val current))
  rw [eq, List.nil_append]
  by_cases eqTime : cut = current
  · subst current
    dsimp [rest]
    rw [game.earlier_self, scanLast, chosen]
    rfl
  · have ht : cut + 1 ≤ current := by omega
    have splitTail := game.earlier_append v.val (show cut ≤ cut + 1 by omega) ht
    rw [game.earlier_one] at splitTail
    have hrest : rest = v.val cut :: game.earlier v.val (cut + 1) current := splitTail
    rw [hrest, scanLast]
    change game.scanLast table (passed ++ [v.val cut])
      (game.earlier v.val (cut + 1) current) (v.val current)
      ((table passed (v.val cut)).elim backup
        (fun next => next (v.val cut :: game.earlier v.val (cut + 1) current) (v.val current))) = _
    rw [show table passed (v.val cut) = some strategy from chosen]
    change game.scanLast table (passed ++ [v.val cut]) _ _ _ = _
    have retained : passed ++ [v.val cut] = game.earlier v.val start (cut + 1) := by
      rw [game.earlier_append v.val before (show cut ≤ cut + 1 by omega), game.earlier_one]
    rw [retained, splitTail]
    apply game.scanLast_quiet
    · intro i hi
      have hi' : i < current - (cut + 1) := by simpa using hi
      rw [game.earlier_take v.val (Nat.le_of_lt hi'), game.earlier_get]
      rw [← game.earlier_append v.val (show start ≤ cut + 1 by omega)
        (show cut + 1 ≤ cut + 1 + i by omega)]
      exact quiet (cut + 1 + i) (by omega) (by omega)
    · rw [← game.earlier_append v.val (show start ≤ cut + 1 by omega) ht]
      exact quiet current (by omega) (Nat.le_refl _)

variable (lab : game.HistoryValuation)

theorem direct_cycle (C : Coalition n) (a b c d alternative : Formula n)
    (ha : a.isState = true) (hb : b.isState = true) (hc : c.isState = true) (hd : d.isState = true)
    (shift : ∀ v t, game.HoldsWith lab alternative v (t + 1) →
      game.HoldsWith lab alternative v t)
    (premise : ∀ v t, game.HoldsWith lab d v t →
      game.HoldsWith lab (.can C (disj (untilF a (conj a b))
        (disj (untilF a (conj a (conj c (nextTime d)))) (conj (always a) alternative)))) v t)
    {root : game.Path} {start : Nat} (rootReady : game.HoldsWith lab d root start) :
    game.HoldsWith lab (.can C
      (disj (untilF a (conj a b)) (conj (always a) (disj (always (eventually c)) alternative))))
      root start := by
  classical
  let localGoal := disj (untilF a (conj a b))
    (disj (untilF a (conj a (conj c (nextTime d)))) (conj (always a) alternative))
  let mark (v : game.Path) (t : Nat) :=
    start ≤ t ∧ game.SameHistory v root start ∧ game.HoldsWith lab d v t ∧
      (t = start ∨ (game.HoldsWith lab a v (t - 1) ∧ game.HoldsWith lab c v (t - 1)))
  have invariant {v out : game.Path} {t : Nat} (hist : game.SameHistory v out t) :
      mark v t ↔ mark out t := by
    by_cases ht : start ≤ t
    · have anchor := SameHistory.mono game hist ht
      have initial : game.SameHistory v root start ↔ game.SameHistory out root start :=
        ⟨fun h => SameHistory.trans game (SameHistory.symm game anchor) h,
         fun h => SameHistory.trans game anchor h⟩
      have earlier := SameHistory.mono game hist (Nat.sub_le t 1)
      exact and_congr Iff.rfl (and_congr initial
        (and_congr (game.state_history_invariant lab d hd hist)
          (or_congr Iff.rfl (and_congr (game.state_history_invariant lab a ha earlier)
            (game.state_history_invariant lab c hc earlier)))))
    · simp [mark, ht]
  obtain ⟨table, chosen⟩ := game.patch_table lab C root start mark invariant localGoal
    (fun v t hv => premise v t hv.2.2.1)
  refine ⟨game.restart table game.defaultStrategy, fun v hv => ?_⟩
  have marksStart : mark v start := ⟨Nat.le_refl _, hv.1,
    (game.state_history_invariant lab d hd hv.1).mpr rootReady, Or.inl rfl⟩
  have segment {cut bound : Nat} (time : cut ≤ bound) (marked : mark v cut)
      (quiet : ∀ j, cut < j → j ≤ bound → ¬ mark v j) :
      ∃ out : game.Path, game.SameHistory out v bound ∧ game.HoldsWith lab localGoal out cut := by
    obtain ⟨strategy, chosenStep, guarantees⟩ := (chosen v cut hv.1 marked.1).2 marked
    let next := game.restrict strategy (game.earlier v.val cut bound)
    have following := game.play_outcome v bound C next
    have within (j : Nat) (hj : cut ≤ j) (hj' : j < bound) :
        game.FollowsAt cut C strategy v j := by
      obtain ⟨move, agrees, edge⟩ := hv.2 j (Nat.le_trans marked.1 hj)
      refine ⟨move, fun i hi => ?_, edge⟩
      rw [← game.restart_marked table game.defaultStrategy v marked.1 hj chosenStep
        (fun l h1 h2 => (chosen v l hv.1 (by omega)).1 (quiet l h1 (by omega)))]
      exact agrees i hi
    exact ⟨_, following.1, guarantees _ (game.continue_outcome time
      (SameHistory.refl game v cut) within following)⟩
  have makeMark (t : Nat) (ht : start ≤ t)
      (aNow : game.HoldsWith lab a v t) (cNow : game.HoldsWith lab c v t)
      (dNext : game.HoldsWith lab d v (t + 1)) : mark v (t + 1) := by
    refine ⟨by omega, hv.1, dNext, Or.inr ?_⟩
    simpa using And.intro aNow cNow
  have a_before_b (t : Nat) (ht : start ≤ t)
      (noB : ∀ j, start ≤ j → j < t → ¬ game.HoldsWith lab b v j) :
      game.HoldsWith lab a v t := by
    apply Classical.byContradiction
    intro noA
    obtain ⟨cut, time, marked, quiet⟩ :=
      greatest_task (show ∃ u, u ≤ t ∧ mark v u from ⟨start, ht, marksStart⟩)
    obtain ⟨out, same, progress⟩ := segment time marked quiet
    have ai (j : Nat) (hj : j ≤ t) := game.state_history_invariant lab a ha
      (SameHistory.mono game same hj)
    have bi (j : Nat) (hj : j ≤ t) := game.state_history_invariant lab b hb
      (SameHistory.mono game same hj)
    have ci (j : Nat) (hj : j ≤ t) := game.state_history_invariant lab c hc
      (SameHistory.mono game same hj)
    have di (j : Nat) (hj : j ≤ t) := game.state_history_invariant lab d hd
      (SameHistory.mono game same hj)
    change game.HoldsWith lab (disj _ _) out cut at progress
    cases Game.holds_disj.mp progress with
    | inl finite =>
      obtain ⟨j, hj, hEnd, safe⟩ := finite
      by_cases early : j < t
      · exact noB j (Nat.le_trans marked.1 hj) early ((bi j (by omega)).mp hEnd.2)
      · by_cases eq : j = t
        · exact noA ((ai t (by omega)).mp (eq ▸ hEnd.1))
        · exact noA ((ai t (by omega)).mp (safe t time (by omega)))
    | inr rest =>
      cases Game.holds_disj.mp rest with
      | inl round =>
        obtain ⟨j, hj, hEnd, safe⟩ := round
        by_cases early : j < t
        · exact quiet (j + 1) (by omega) (by omega)
            (makeMark j (Nat.le_trans marked.1 hj)
              ((ai j (by omega)).mp hEnd.1) ((ci j (by omega)).mp hEnd.2.1)
              ((di (j + 1) (by omega)).mp hEnd.2.2))
        · by_cases eq : j = t
          · exact noA ((ai t (by omega)).mp (eq ▸ hEnd.1))
          · exact noA ((ai t (by omega)).mp (safe t time (by omega)))
      | inr forever =>
        exact noA ((ai t (by omega)).mp (Game.holds_always.mp forever.1 t time))
  apply Game.holds_disj.mpr
  by_cases hasB : ∃ j, start ≤ j ∧ game.HoldsWith lab b v j
  · obtain ⟨j, ⟨hj, bNow⟩, first⟩ := least_task hasB
    have keeps t (ht : start ≤ t) (htj : t ≤ j) :
        game.HoldsWith lab a v t :=
      a_before_b t ht (fun u hu h' hb' => first u (by omega) ⟨hu, hb'⟩)
    exact Or.inl ⟨j, hj, ⟨keeps j hj (by omega), bNow⟩, fun t ht ht' => keeps t ht (by omega)⟩
  · have foreverA := Game.holds_always.mpr (fun t ht =>
      a_before_b t ht (fun j hj _ h' => hasB ⟨j, hj, h'⟩))
    refine Or.inr ⟨foreverA, Game.holds_disj.mpr ?_⟩
    by_cases unbounded : ∀ t, start ≤ t → ∃ j, t < j ∧ mark v j
    · left
      apply Game.holds_always.mpr
      intro t ht
      obtain ⟨j, hj, marked⟩ := unbounded t ht
      refine Game.holds_eventually.mpr ⟨j - 1, by omega, ?_⟩
      exact (marked.2.2.2.resolve_left (by omega)).2
    · simp only [Classical.not_forall, not_exists] at unbounded
      obtain ⟨bound, bt, noAfter⟩ := unbounded
      obtain ⟨cut, time, marked, quiet⟩ :=
        greatest_task (show ∃ u, u ≤ bound ∧ mark v u from ⟨start, bt, marksStart⟩)
      have afterCut (j : Nat) (hj : cut < j) : ¬ mark v j := by
        by_cases limited : j ≤ bound
        · exact quiet j hj limited
        · exact fun h => noAfter j ⟨by omega, h⟩
      obtain ⟨strategy, chosenStep, wins⟩ := (chosen v cut hv.1 marked.1).2 marked
      have outcome : game.Outcome v cut C strategy v := by
        refine ⟨SameHistory.refl game _ _, fun t ht => ?_⟩
        obtain ⟨move, agrees, edge⟩ := hv.2 t (by omega)
        refine ⟨move, fun i hi => ?_, edge⟩
        rw [← game.restart_marked table game.defaultStrategy v marked.1 ht chosenStep
          (fun j hj _ => (chosen v j hv.1 (by omega)).1 (afterCut j hj))]
        exact agrees i hi
      have progress := wins v outcome
      change game.HoldsWith lab (disj _ _) v cut at progress
      cases Game.holds_disj.mp progress with
      | inl finite =>
        obtain ⟨t, ht, hit, _⟩ := finite
        exact (hasB ⟨t, Nat.le_trans marked.1 ht, hit.2⟩).elim
      | inr rest =>
        cases Game.holds_disj.mp rest with
        | inl round =>
          obtain ⟨t, ht, hit, _⟩ := round
          exact (afterCut (t + 1) (by omega)
            (makeMark t (Nat.le_trans marked.1 ht) hit.1 hit.2.1 hit.2.2)).elim
        | inr endless =>
          exact Or.inr (propagate_back marked.1 (shift v) endless.2)

end Game
end ATLstarPast



