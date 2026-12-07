import ATLstarPast.ReachabilityRegion
import ATLstarPast.LastStepSoundness

/-! The finite reachability regions also give actual winning strategies and
counterplays in concurrent games. A winning move descends the least stage. -/
namespace ATLstarPast.Game
open Expr Effectivity ReachabilityRegion
universe u
variable {n : Nat} (game : Game.{u} n)

def forces (coal : Coalition n) (state : game.State) (X : Target game.State) : Prop :=
  ∃ offer : game.Joint state, ∀ joint : game.Joint state,
    (∀ i, coal.getLsbD i.val = true → joint i = offer i) → X (game.outcome state joint)

theorem forces_mono (coal : Coalition n) (state : game.State) (X Y : Target game.State)
    (subset : Included X Y) (h : game.forces coal state X) : game.forces coal state Y := by
  obtain ⟨offer, guarantee⟩ := h
  exact ⟨offer, fun joint agreement => subset _ (guarantee joint agreement)⟩

/-- A positive reachability stage suffices, even when the game has
infinitely many states. The strategy can choose its move by current rank. -/
theorem can_reach_of_stage (coal : Coalition n) (a : Formula n) (goal : Target game.State)
    (reads : ∀ v t, game.Holds a v t ↔ goal (v.val t)) (word : game.Path) (start : Nat)
    (wins : winning goal (game.forces coal) (word.val start)) :
    game.Holds (can coal (eventually a)) word start := by
  classical
  let power := game.forces coal
  let W := winning goal power
  let rank (state : game.State) (h : W state) :=
    (least_task (pred := fun k => stage goal power k state) h).choose
  have assigned (state : game.State) (h : W state) :
      stage goal power (rank state h) state :=
    (least_task (pred := fun k => stage goal power k state) h).choose_spec.1
  have smallest (state : game.State) (h : W state) {k} (stageHit : stage goal power k state) :
      rank state h ≤ k := by
    apply Classical.byContradiction
    intro no
    exact (least_task (pred := fun k => stage goal power k state) h).choose_spec.2
      k (by change k < rank state h; omega) stageHit
  let descent (state : game.State) (h : W state) (dest : game.State) :=
    ∃ next : W dest, rank dest next < rank state h
  have chooseMove (state : game.State) (h : W state) (outstanding : ¬goal state) :
      power state (descent state h) := by
    have membership := assigned state h
    cases level : rank state h with
    | zero =>
      rw [level] at membership
      exact (outstanding membership).elim
    | succ j =>
      rw [level] at membership
      have advance : power state (stage goal power j) := membership.resolve_left outstanding
      apply game.forces_mono coal state _ _ _ advance
      intro dest atStage
      have next : W dest := ⟨j, atStage⟩
      exact ⟨next, by have bound := smallest dest next atStage; omega⟩
  let strategy : game.Strategy := fun before state =>
    if test : W state ∧ ¬goal state then (chooseMove state test.1 test.2).choose
    else game.defaultStrategy before state
  refine ⟨strategy, fun v outcome => ?_⟩
  apply (Game.holds_eventually (game := game)).mpr
  have hit (r : Nat) : ∀ t, start ≤ t → ∀ h : W (v.val t), rank (v.val t) h = r →
      ∃ j, t ≤ j ∧ goal (v.val j) := by
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro t ht h level
      by_cases met : goal (v.val t)
      · exact ⟨t, Nat.le_refl _, met⟩
      · obtain ⟨move, same, transition⟩ := outcome.2 t ht
        have advances : descent (v.val t) h (game.outcome (v.val t) move) :=
          (chooseMove (v.val t) h met).choose_spec move (by
            intro i hi
            simpa [strategy, h, met] using same i hi)
        rw [transition] at advances
        obtain ⟨next, smaller⟩ := advances
        obtain ⟨j, hj, yes⟩ := ih (rank (v.val (t + 1)) next) (by omega)
          (t + 1) (by omega) next rfl
        exact ⟨j, by omega, yes⟩
  have first : W (v.val start) := (outcome.1 start (Nat.le_refl _)).symm ▸ wins
  obtain ⟨j, ht, yes⟩ := hit _ start (Nat.le_refl _) first rfl
  exact ⟨j, ht, (reads v j).mpr yes⟩

/-- Outside the finite reachability region, every proposed coalition
strategy has an outcome staying outside it forever. -/
theorem cannot_reach_of_outside (finite : FinitelyMany game.State) (coal : Coalition n)
    (a : Formula n) (goal : Target game.State)
    (reads : ∀ v t, game.Holds a v t ↔ goal (v.val t)) (word : game.Path) (start : Nat)
    (loses : ¬ winning goal (game.forces coal) (word.val start)) :
    ¬ game.Holds (can coal (eventually a)) word start := by
  classical
  let W := winning goal (game.forces coal)
  have response (state : game.State) (outside : ¬ W state) (offer : game.Joint state) :
      ∃ joint : game.Joint state,
        (∀ i, coal.getLsbD i.val = true → joint i = offer i) ∧
        ¬ W (game.outcome state joint) := by
    apply Classical.byContradiction
    intro no
    apply outside
    apply closed finite (game.forces_mono coal) state
    exact ⟨offer, fun joint agrees => Classical.byContradiction (fun h => no ⟨joint, agrees, h⟩)⟩
  rintro ⟨strategy, guarantee⟩
  let reply : game.Strategy := fun past state =>
    if outside : ¬ W state then (response state outside (strategy past state)).choose
    else strategy past state
  let v := game.play word start reply
  have outcome : game.Outcome word start coal strategy v := by
    refine ⟨fun t ht => game.play_agrees word start reply ht, fun t ht => ?_⟩
    let past := game.earlier v.val start t
    let state := v.val t
    refine ⟨reply past state, ?_, (game.play_step word start reply ht).symm⟩
    intro i hi
    by_cases outside : ¬ W state
    · simpa [reply, outside] using (response state outside (strategy past state)).choose_spec.1 i hi
    · change reply past state i = strategy past state i
      unfold reply
      rw [dite_eq_right outside]
  have all (d : Nat) : ¬ W (v.val (start + d)) := by
    induction d with
    | zero =>
      rw [Nat.add_zero, outcome.1 _ (Nat.le_refl _)]
      exact loses
    | succ d ih =>
      rw [Nat.add_succ]
      change ¬ W (game.playWord word start reply (start + d + 1))
      rw [game.play_step word start reply (show start ≤ start + d by omega)]
      let state := v.val (start + d)
      let past := game.earlier v.val start (start + d)
      change ¬ W (game.outcome state (reply past state))
      have same : reply past state = (response state ih (strategy past state)).choose := by
        unfold reply
        rw [dite_eq_left ih]
      rw [same]
      exact (response state ih (strategy past state)).choose_spec.2
  obtain ⟨t, ht, found⟩ := (Game.holds_eventually (game := game)).mp (guarantee v outcome)
  have bad := all (t - start)
  rw [show start + (t - start) = t by omega] at bad
  exact bad ⟨0, (reads v t).mp found⟩

theorem can_reach_iff (finite : FinitelyMany game.State) (coal : Coalition n)
    (a : Formula n) (goal : Target game.State)
    (reads : ∀ v t, game.Holds a v t ↔ goal (v.val t)) (word : game.Path) (start : Nat) :
    game.Holds (can coal (eventually a)) word start ↔
      winning goal (game.forces coal) (word.val start) := by
  classical
  exact ⟨fun yes => Classical.byContradiction (fun no =>
    game.cannot_reach_of_outside finite coal a goal reads word start no yes),
    game.can_reach_of_stage coal a goal reads word start⟩


/-- The action test for a one-step target measured along paths sharing the current history. -/
theorem can_next_iff_forces_here (coal : Coalition n) (a : Formula n) (target : Target game.State)
    (w : game.Path) (k : Nat)
    (reads : ∀ v, game.SameHistory v w k → (game.Holds a v (k + 1) ↔ target (v.val (k + 1)))) :
    game.Holds (can coal (nextTime a)) w k ↔ game.forces coal (w.val k) target := by
  classical
  let current := w.val k
  let transfer (offer : game.Joint current) (s : game.State) (eq : s = current) : game.Joint s :=
    Eq.mp (congrArg game.Joint eq.symm) offer
  let override (offer : game.Joint current) (otherwise : game.Strategy) : game.Strategy :=
    fun past s => if h : s = current ∧ past = [] then transfer offer s h.1 else otherwise past s
  have initial (offer : game.Joint current) (otherwise : game.Strategy) :
      override offer otherwise [] current = offer := by simp [override, transfer]
  have noninitial (offer : game.Joint current) (otherwise : game.Strategy)
      (v : game.Path) (t : Nat) (later : k < t) :
      override offer otherwise (game.earlier v.val k t) (v.val t) =
      otherwise (game.earlier v.val k t) (v.val t) := by
    have nonempty : game.earlier v.val k t ≠ [] := by
      intro eq
      have lengths := game.earlier_length v.val k t
      rw [eq, List.length_nil] at lengths
      omega
    simp [override, nonempty]
  have extend (offer : game.Joint current) (otherwise : game.Strategy) (v : game.Path)
      (same : v.val k = current) :
      override offer otherwise (game.earlier v.val k k) (v.val k) =
        transfer offer (v.val k) same := by simp [override, earlier_self, same]
  constructor
  · rintro ⟨σ, wins⟩
    refine ⟨σ [] current, fun joint agrees => ?_⟩
    let patched := override joint σ
    let v := game.play w k patched
    have pref := (game.play_outcome w k coal patched).1
    have resultAtFirst : v.val (k + 1) = game.outcome current joint := by
      have eq := game.play_step w k patched (Nat.le_refl k)
      change v.val (k + 1) =
        game.outcome (v.val k) (patched (game.earlier v.val k k) (v.val k)) at eq
      simp only [earlier_self] at eq
      have same : v.val k = current := pref k (Nat.le_refl _)
      rw [same] at eq
      exact eq.trans (congrArg (game.outcome current) (initial joint σ))
    have obeys : game.Outcome w k coal σ v := by
      refine ⟨pref, fun t ht => ?_⟩
      by_cases first : t = k
      · subst t
        have belong : game.FollowsAt k coal σ v k := by
          unfold Game.FollowsAt
          rw [earlier_self, pref k (Nat.le_refl _), resultAtFirst]
          exact ⟨joint, agrees, rfl⟩
        exact belong
      · obtain ⟨played, followed, transition⟩ := (game.play_outcome w k coal patched).2 t ht
        exact ⟨played, fun i hi => (followed i hi).trans
          (congrFun (noninitial joint σ v t (by omega)) i), transition⟩
    exact resultAtFirst ▸ (reads v pref).mp (wins v obeys)
  · rintro ⟨offer, guarantees⟩
    refine ⟨override offer game.defaultStrategy, fun v out => ?_⟩
    apply (reads v out.1).mpr
    obtain ⟨move, followed, transition⟩ := out.2 k (Nat.le_refl _)
    let eq := out.1 k (Nat.le_refl _)
    have play : target (game.outcome (v.val k) move) := by
      have atState (s : game.State) (same : s = current) (actual : game.Joint s)
          (agreement : ∀ i, coal.getLsbD i.val = true → actual i = transfer offer s same i) :
          target (game.outcome s actual) := by
        cases same
        exact guarantees actual (by simpa [transfer] using agreement)
      apply atState (v.val k) eq move
      intro i hi
      exact (followed i hi).trans (congrFun (extend offer game.defaultStrategy v eq) i)
    exact transition ▸ play

/-- The action test for a one-step target whose truth depends on the state. -/
theorem can_next_iff_forces (coal : Coalition n) (a : Formula n) (target : Target game.State)
    (reads : ∀ v t, game.Holds a v t ↔ target (v.val t)) (w : game.Path) (k : Nat) :
    game.Holds (can coal (nextTime a)) w k ↔ game.forces coal (w.val k) target :=
  game.can_next_iff_forces_here coal a target w k (fun v _ => reads v (k + 1))

end ATLstarPast.Game




