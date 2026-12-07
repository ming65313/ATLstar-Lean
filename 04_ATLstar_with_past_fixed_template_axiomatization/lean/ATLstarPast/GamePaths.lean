import ATLstarPast.Semantics

namespace ATLstarPast.Game

universe u
variable {n : Nat} (game : Game.{u} n)

@[simp] theorem earlier_length (word : Nat → game.State) (start current : Nat) :
    (game.earlier word start current).length = current - start := by
  simp [earlier]

theorem earlier_get (word : Nat → game.State) (start current i : Nat)
    (hi : i < (game.earlier word start current).length) :
    (game.earlier word start current)[i] = word (start + i) := by
  simp [earlier]

@[simp] theorem earlier_self (word : Nat → game.State) (k : Nat) :
    game.earlier word k k = [] := by
  apply List.length_eq_zero_iff.mp
  simp

theorem earlier_append (word : Nat → game.State) {start cut current : Nat}
    (before : start ≤ cut) (after : cut ≤ current) :
    game.earlier word start current =
      game.earlier word start cut ++ game.earlier word cut current := by
  apply List.ext_getElem
  · simp
    omega
  · intro i hi hj
    rw [game.earlier_get]
    by_cases h : i < (game.earlier word start cut).length
    · rw [List.getElem_append_left h, game.earlier_get]
    · rw [List.getElem_append_right (by omega), game.earlier_get]
      simp only [earlier_length]
      congr 1
      have h' : cut - start ≤ i := by simpa [earlier_length] using (Nat.le_of_not_gt h)
      omega

/-- A legal continuation obtained by playing the supplied joint strategy. -/
noncomputable def playWord (source : game.Path) (start : Nat)
    (strategy : game.Strategy) (k : Nat) : game.State :=
  match k with
  | 0 => source.val 0
  | t + 1 =>
    if t + 1 ≤ start then source.val (t + 1)
    else
      let state := playWord source start strategy t
      let history := (List.finRange (t - start)).map
        (fun i => playWord source start strategy (start + i.val))
      game.outcome state (strategy history state)
termination_by k
decreasing_by all_goals first | omega | have := i.isLt; omega

theorem play_agrees (source : game.Path) (start : Nat) (strategy : game.Strategy)
    {k : Nat} (hk : k ≤ start) : game.playWord source start strategy k = source.val k := by
  cases k with
  | zero => rw [playWord]
  | succ k => rw [playWord, ite_eq_left hk]

theorem play_step (source : game.Path) (start : Nat) (strategy : game.Strategy)
    {k : Nat} (hk : start ≤ k) :
    game.playWord source start strategy (k + 1) =
      game.outcome (game.playWord source start strategy k)
        (strategy (game.earlier (game.playWord source start strategy) start k)
          (game.playWord source start strategy k)) := by
  rw [playWord, ite_eq_right (by omega)]
  rfl

noncomputable def play (source : game.Path) (start : Nat)
    (strategy : game.Strategy) : game.Path :=
  ⟨game.playWord source start strategy, fun k => by
    by_cases hk : k < start
    · rw [game.play_agrees _ _ _ (show k ≤ start by omega),
          game.play_agrees _ _ _ (show k + 1 ≤ start by omega)]
      exact source.property k
    · exact ⟨strategy (game.earlier (game.playWord source start strategy) start k)
        (game.playWord source start strategy k), (game.play_step _ _ _ (by omega)).symm⟩⟩

theorem play_outcome (source : game.Path) (start : Nat) (C : Coalition n)
    (strategy : game.Strategy) : game.Outcome source start C strategy
      (game.play source start strategy) := by
  refine ⟨fun k hk => game.play_agrees _ _ _ hk, fun k hk => ?_⟩
  exact ⟨strategy (game.earlier _ start k) _, fun _ _ => rfl, (game.play_step _ _ _ hk).symm⟩

theorem empty_outcome {source word : game.Path} {k : Nat} {strategy : game.Strategy} :
    game.Outcome source k 0 strategy word ↔ game.SameHistory word source k := by
  constructor
  · exact And.left
  · intro h
    refine ⟨h, fun i _ => ?_⟩
    obtain ⟨move, hmove⟩ := word.property i
    exact ⟨move, fun j hj => by simp at hj, hmove⟩

@[simp] theorem holds_allPaths (valuation : game.HistoryValuation) (a : Formula n)
    (w : game.Path) (k : Nat) : game.HoldsWith valuation (Expr.allPaths a) w k ↔
      ∀ v, game.SameHistory v w k → game.HoldsWith valuation a v k := by
  constructor
  · rintro ⟨strategy, h⟩ v hv
    exact h v ((game.empty_outcome).mpr hv)
  · intro h
    exact ⟨game.defaultStrategy, fun v hv => h v ((game.empty_outcome).mp hv)⟩

@[simp] theorem holds_somePath (valuation : game.HistoryValuation) (a : Formula n)
    (w : game.Path) (k : Nat) : game.HoldsWith valuation (Expr.somePath a) w k ↔
      ∃ v, game.SameHistory v w k ∧ game.HoldsWith valuation a v k := by
  classical
  change (¬ game.HoldsWith valuation (Expr.allPaths (.neg a)) w k) ↔ _
  simp only [holds_allPaths, HoldsWith, Classical.not_forall, Classical.not_not, exists_prop]

theorem grand_member (i : Fin n) :
    (~~~(0 : BitVec n)).getLsbD i.val = true := by
  simp [i.isLt]

/-- The grand coalition can force any continuation which shares the given past. -/
theorem grand_force {source word : game.Path} {start : Nat}
    (h : game.SameHistory word source start) :
    ∃ strategy : game.Strategy, ∀ out,
      game.Outcome source start (~~~(0 : BitVec n)) strategy out → out = word := by
  classical
  let move (k : Nat) := Classical.choose (word.property k)
  let strategy : game.Strategy := fun history state =>
    if eq : word.val (start + history.length) = state then eq ▸ move (start + history.length)
    else game.defaultStrategy history state
  have strategy_at (k : Nat) (hk : start ≤ k) (history : List game.State)
      (hlen : history.length = k - start) :
      strategy history (word.val k) = move k := by
    have heq : start + history.length = k := by omega
    subst k
    simp [strategy]
  refine ⟨strategy, fun out hout => Subtype.ext (funext fun k => ?_)⟩
  induction k with
  | zero => exact (hout.1 0 (by omega)).trans (h 0 (by omega)).symm
  | succ k ih =>
    by_cases hk : k < start
    · exact (hout.1 (k + 1) (by omega)).trans (h (k + 1) (by omega)).symm
    · obtain ⟨joint, agrees, edge⟩ := hout.2 k (by omega)
      have hs (state : game.State) (eq : state = word.val k) (actions : game.Joint state)
          (ha : ∀ i, actions i = strategy (game.earlier out.val start k) state i) :
          game.outcome state actions = word.val (k + 1) := by
        subst state
        have joint_eq : actions = move k := by
          funext i
          rw [ha i, strategy_at k (by omega) _ (game.earlier_length _ _ _)]
        rw [joint_eq]
        exact Classical.choose_spec (word.property k)
      exact edge.symm.trans (hs _ ih joint (fun i => agrees i (grand_member i)))

end ATLstarPast.Game




