import ATLstarPast.GuardedTable

/-! A nontrivial coalition must allow both outcomes. It can promise the
disjunction of the two eventualities, while it cannot promise either alone. -/
namespace ATLstarPast.SplittingExample
open Expr
private def fork : Game 2 where
  State := Option Bool
  nonemptyState := ⟨none⟩
  Action := fun _ _ => Bool
  nonemptyAction := fun _ _ => ⟨false⟩
  outcome := fun s joint => match s with
    | none => some (joint 1)
    | some side => some side
  value := fun p s => (p = 0 ∧ s = some false) ∨ (p = 1 ∧ s = some true)

private def branch (side : Bool) : fork.Path :=
  ⟨fun t => if t = 0 then none else some side, fun t => by
    refine ⟨fun _ => side, ?_⟩
    cases t <;> rfl⟩

private theorem branch_outcome (strategy : fork.Strategy) (side : Bool) :
    fork.Outcome (branch false) 0 1 strategy (branch side) := by
  refine ⟨?_, fun t _ => ?_⟩
  · intro t ht
    have eq : t = 0 := by omega
    subst t
    rfl
  · let before := fork.earlier (branch side).val 0 t
    let state := (branch side).val t
    let move : fork.Joint state := fun i => if i = 1 then side else strategy before state i
    refine ⟨move, ?_, ?_⟩
    · intro i mem
      have ne : i ≠ 1 := by
        intro eq
        subst i
        contradiction
      simp [move, ne, state, before]
    · cases t with
      | zero => rfl
      | succ k => rfl

theorem split_without_choosing_a_disjunct :
    let p : Formula 2 := .atom 0
    let q : Formula 2 := .atom 1
    fork.Holds (can 1 (disj (eventually p) (eventually q))) (branch false) 0 ∧
      ¬ fork.Holds (can 1 (eventually p)) (branch false) 0 ∧
      ¬ fork.Holds (can 1 (eventually q)) (branch false) 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fork.defaultStrategy, fun v out => ?_⟩
    obtain ⟨joint, _, transition⟩ := out.2 0 (Nat.le_refl _)
    have first : v.val 0 = none := out.1 0 (Nat.le_refl _)
    rw [first] at transition
    have branch : some (joint 1) = v.val 1 := transition
    apply (Game.holds_disj (game := fork)).mpr
    cases h : joint 1 with
    | false =>
      exact Or.inl ((Game.holds_eventually (game := fork)).mpr
        ⟨1, by omega, Or.inl ⟨rfl, (h ▸ branch).symm⟩⟩)
    | true =>
      exact Or.inr ((Game.holds_eventually (game := fork)).mpr
        ⟨1, by omega, Or.inr ⟨rfl, (h ▸ branch).symm⟩⟩)
  · rintro ⟨strategy, wins⟩
    obtain ⟨t, _, hit⟩ := (Game.holds_eventually (game := fork)).mp
      (wins (branch true) (branch_outcome strategy true))
    cases t <;> simp [Game.HoldsWith, Game.stateValuation, fork, branch] at hit
  · rintro ⟨strategy, wins⟩
    obtain ⟨t, _, hit⟩ := (Game.holds_eventually (game := fork)).mp
      (wins (branch false) (branch_outcome strategy false))
    cases t <;> simp [Game.HoldsWith, Game.stateValuation, fork, branch] at hit


/-- Both outcomes have infinitely many visits, but their recurring labels
are different. A single strategy proves the disjunction of the objectives. -/
theorem split_repeated_visits :
    let p : Formula 2 := .atom 0
    let q : Formula 2 := .atom 1
    fork.Holds (can 1 (disj (always (eventually p)) (always (eventually q)))) (branch false) 0 ∧
      ¬ fork.Holds (can 1 (always (eventually p))) (branch false) 0 ∧
      ¬ fork.Holds (can 1 (always (eventually q))) (branch false) 0 := by
  dsimp only
  have oneVisit (f : Formula 2) (win : fork.Holds (can 1 (always (eventually f))) (branch false) 0) :
      fork.Holds (can 1 (eventually f)) (branch false) 0 := by
    obtain ⟨strategy, ensures⟩ := win
    exact ⟨strategy, fun v out => (Game.holds_always (game := fork)).mp (ensures v out) 0 (Nat.le_refl _)⟩
  have weaker := split_without_choosing_a_disjunct
  refine ⟨?_, fun no => weaker.2.1 (oneVisit _ no), fun no => weaker.2.2 (oneVisit _ no)⟩
  refine ⟨fork.defaultStrategy, fun v out => ?_⟩
  obtain ⟨joint, _, transition⟩ := out.2 0 (Nat.le_refl _)
  have first : v.val 0 = none := out.1 0 (Nat.le_refl _)
  rw [first] at transition
  have firstHit : v.val 1 = some (joint 1) := transition.symm
  have all (d : Nat) : v.val (1 + d) = some (joint 1) := by
    induction d with
    | zero => exact firstHit
    | succ d ih =>
      obtain ⟨_, edge⟩ := v.property (1 + d)
      rw [ih] at edge
      exact edge.symm
  have recurring (f : Formula 2)
      (hit : ∀ t, v.val t = some (joint 1) → fork.Holds f v t) :
      fork.Holds (always (eventually f)) v 0 := by
    apply (Game.holds_always (game := fork)).mpr
    intro t _
    refine (Game.holds_eventually (game := fork)).mpr ⟨1 + t, by omega, hit _ (all t)⟩
  apply (Game.holds_disj (game := fork)).mpr
  cases side : joint 1 with
  | false => exact .inl (recurring (.atom 0) (fun _ eq => Or.inl ⟨rfl, eq.trans (congrArg some side)⟩))
  | true => exact .inr (recurring (.atom 1) (fun _ eq => Or.inr ⟨rfl, eq.trans (congrArg some side)⟩))


private def forkRows (x : Option Bool) : Formula.State 2 :=
  match x with
  | none => ⟨conj (neg (.atom 0)) (neg (.atom 1)), rfl⟩
  | some false => ⟨conj (.atom 0) (neg (.atom 1)), rfl⟩
  | some true => ⟨conj (neg (.atom 0)) (.atom 1), rfl⟩

private def forkLabels : List (Option Bool) := [none, some false, some true]

private noncomputable def forkGuard : Formula.State 2 :=
  GuardedTable.guard forkLabels forkRows fork.forces

private theorem fork_guard_holds (w : fork.Path) (k : Nat) : fork.Holds forkGuard.val w k := by
  apply GuardedTable.holds_guard forkLabels forkRows fork.forces fork id
  · intro x
    cases x with
    | none => simp [forkLabels]
    | some bit => cases bit <;> simp [forkLabels]
  · intro out t x
    cases x with
    | none =>
      cases ht : out.val t with
      | none => simp [ht, forkRows, fork, Game.Holds, Game.HoldsWith, Game.stateValuation]
      | some b => cases b <;> simp [ht, forkRows, fork, Game.Holds, Game.HoldsWith, Game.stateValuation]
    | some side =>
      cases side <;> cases ht : out.val t <;>
        first
        | simp [ht, forkRows, fork, Game.Holds, Game.HoldsWith, Game.stateValuation]
        | (rename_i b; cases b <;> simp [ht, forkRows, fork, Game.Holds, Game.HoldsWith, Game.stateValuation])
  · exact fun _ _ _ => Iff.rfl

/-- The separation example persists inside a nonvacuous object-language
guard encoding the full one-step table of its three states. -/
theorem split_repeated_consistent_in_guard :
    let p : Formula 2 := .atom 0
    let q : Formula 2 := .atom 1
    let first := can 1 (always (eventually p))
    let second := can 1 (always (eventually q))
    let either := can 1 (disj (always (eventually p)) (always (eventually q)))
    CanonicalTypes.Consistent (conj forkGuard.val (conj either (conj (neg first) (neg second)))) := by
  dsimp only
  intro proof
  have no := Calculus.soundness proof fork (branch false) 0
  exact no ⟨fork_guard_holds (branch false) 0, split_repeated_visits⟩

end ATLstarPast.SplittingExample





