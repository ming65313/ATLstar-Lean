import ATLstarPast.Syntax

/-! Perfect information, pure strategies, and history-preserving path switching. -/
namespace ATLstarPast

universe u

structure Game (n : Nat) where
  State : Type u
  nonemptyState : Nonempty State
  Action : State → Fin n → Type u
  nonemptyAction : ∀ state agent, Nonempty (Action state agent)
  outcome : (state : State) → ((agent : Fin n) → Action state agent) → State
  value : Nat → State → Prop

namespace Game

variable {n : Nat} (game : Game.{u} n)

abbrev Joint (state : game.State) := (agent : Fin n) → game.Action state agent

def Successor (state next : game.State) : Prop := ∃ move, game.outcome state move = next

def Path := {word : Nat → game.State // ∀ k, game.Successor (word k) (word (k + 1))}

/-- The joint move supplies a component for each agent. Only the components
    in the chosen coalition are constrained by an outcome of this strategy. -/
def Strategy := List game.State → (state : game.State) → game.Joint state

/-- The states from the specified start up to, but excluding, the current state. -/
def earlier (word : Nat → game.State) (start current : Nat) : List game.State :=
  (List.finRange (current - start)).map (fun offset => word (start + offset.val))

/-- Two full paths agree on the nonempty past up to and including the switch. -/
def SameHistory (first second : game.Path) (current : Nat) : Prop :=
  ∀ i, i ≤ current → first.val i = second.val i

theorem SameHistory.refl (word : game.Path) (k : Nat) : game.SameHistory word word k :=
  fun _ _ => rfl

theorem SameHistory.symm {w v : game.Path} {k : Nat}
    (h : game.SameHistory w v k) : game.SameHistory v w k :=
  fun i hi => (h i hi).symm

theorem SameHistory.trans {w v u : game.Path} {k : Nat}
    (h : game.SameHistory w v k) (i : game.SameHistory v u k) : game.SameHistory w u k :=
  fun j hj => (h j hj).trans (i j hj)

theorem SameHistory.mono {w v : game.Path} {k l : Nat}
    (h : game.SameHistory w v l) (hk : k ≤ l) : game.SameHistory w v k :=
  fun i hi => h i (Nat.le_trans hi hk)

theorem earlier_eq {w v : game.Path} {start current : Nat} (h : game.SameHistory w v current) :
    game.earlier w.val start current = game.earlier v.val start current := by
  unfold earlier
  apply List.map_congr_left
  intro i _
  apply h
  have := i.isLt
  omega

/-- Only continuation moves are constrained. The strategy sees the history
    from the evaluation point, while all truth clauses see the full history. -/
def Outcome (source : game.Path) (start : Nat) (coalition : Coalition n)
    (strategy : game.Strategy) (word : game.Path) : Prop :=
  game.SameHistory word source start ∧
  ∀ k, start ≤ k → ∃ move : game.Joint (word.val k),
    (∀ i, coalition.getLsbD i.val = true →
      move i = strategy (game.earlier word.val start k) (word.val k) i) ∧
    game.outcome (word.val k) move = word.val (k + 1)

theorem outcome_congr {w v out : game.Path} {k : Nat} {C : Coalition n}
    {strategy : game.Strategy} (h : game.SameHistory w v k) :
    game.Outcome w k C strategy out ↔ game.Outcome v k C strategy out := by
  constructor
  · intro hOut
    exact ⟨SameHistory.trans game hOut.1 h, hOut.2⟩
  · intro hOut
    exact ⟨SameHistory.trans game hOut.1 (SameHistory.symm game h), hOut.2⟩

noncomputable def defaultStrategy : game.Strategy :=
  fun _ state i => Classical.choice (game.nonemptyAction state i)

/-- Valuations on complete histories are useful for the substitution lemma.
    State-labelled concurrent games are the special case below. -/
structure HistoryValuation where
  holds : Nat → game.Path → Nat → Prop
  invariant : ∀ p w v k, game.SameHistory w v k → (holds p w k ↔ holds p v k)

def stateValuation : game.HistoryValuation where
  holds p w k := game.value p (w.val k)
  invariant p w v k h := by rw [h k (Nat.le_refl k)]

def HoldsWith (valuation : game.HistoryValuation) : Formula n → game.Path → Nat → Prop
  | .atom p, w, k => valuation.holds p w k
  | .bot, _, _ => False
  | .neg a, w, k => ¬ HoldsWith valuation a w k
  | .conj a b, w, k => HoldsWith valuation a w k ∧ HoldsWith valuation b w k
  | .nextTime a, w, k => HoldsWith valuation a w (k + 1)
  | .untilF a b, w, k =>
    ∃ t, k ≤ t ∧ HoldsWith valuation b w t ∧ ∀ j, k ≤ j → j < t → HoldsWith valuation a w j
  | .previous a, w, k => 0 < k ∧ HoldsWith valuation a w (k - 1)
  | .since a b, w, k =>
    ∃ t, t ≤ k ∧ HoldsWith valuation b w t ∧ ∀ j, t < j → j ≤ k → HoldsWith valuation a w j
  | .can C a, w, k =>
    ∃ strategy : game.Strategy, ∀ v : game.Path,
      game.Outcome w k C strategy v → HoldsWith valuation a v k

abbrev Holds : Formula n → game.Path → Nat → Prop :=
  game.HoldsWith game.stateValuation

variable (valuation : game.HistoryValuation)

theorem state_history_invariant (f : Formula n) (hf : f.isState = true)
    {w v : game.Path} {k : Nat} (h : game.SameHistory w v k) :
    game.HoldsWith valuation f w k ↔ game.HoldsWith valuation f v k := by
  induction f with
  | atom p => exact valuation.invariant p w v k h
  | bot => rfl
  | neg a ih => exact not_congr (ih hf)
  | conj a b ha hb =>
    simp only [Formula.isState, Expr.isState, Bool.and_eq_true] at hf
    exact and_congr (ha hf.1) (hb hf.2)
  | nextTime | untilF | previous | since => cases hf
  | can C a _ =>
    simp only [HoldsWith]
    constructor
    · rintro ⟨strategy, proof⟩
      exact ⟨strategy, fun out hOut => proof out ((game.outcome_congr h).mpr hOut)⟩
    · rintro ⟨strategy, proof⟩
      exact ⟨strategy, fun out hOut => proof out ((game.outcome_congr h).mp hOut)⟩

theorem dual_holds (C : Coalition n) (f : Formula n) (w : game.Path) (k : Nat) :
    game.HoldsWith valuation (Expr.dual C f) w k ↔
      ∀ strategy : game.Strategy, ∃ v : game.Path,
        game.Outcome w k C strategy v ∧ game.HoldsWith valuation f v k := by
  classical
  change (¬ ∃ strategy : game.Strategy, ∀ v : game.Path,
    game.Outcome w k C strategy v → ¬ game.HoldsWith valuation f v k) ↔ _
  simp only [not_exists, Classical.not_forall, Classical.not_not, exists_prop]

theorem history_previous (f : Formula n) (hf : f.isState = true)
    {w v : game.Path} {k : Nat} (h : game.SameHistory w v k) :
    game.HoldsWith valuation (.previous f) w k ↔ game.HoldsWith valuation (.previous f) v k := by
  change (0 < k ∧ game.HoldsWith valuation f w (k - 1)) ↔
    (0 < k ∧ game.HoldsWith valuation f v (k - 1))
  exact and_congr_right fun _ => game.state_history_invariant valuation f hf
    (SameHistory.mono game h (Nat.sub_le k 1))

theorem history_since (a b : Formula n) (ha : a.isState = true) (hb : b.isState = true)
    {w v : game.Path} {k : Nat} (h : game.SameHistory w v k) :
    game.HoldsWith valuation (.since a b) w k ↔ game.HoldsWith valuation (.since a b) v k := by
  simp only [HoldsWith]
  constructor
  · rintro ⟨t, ht, hb', holds⟩
    exact ⟨t, ht,
      (game.state_history_invariant valuation b hb (SameHistory.mono game h ht)).mp hb',
      fun j hj hj' =>
        (game.state_history_invariant valuation a ha (SameHistory.mono game h hj')).mp
          (holds j hj hj')⟩
  · rintro ⟨t, ht, hb', holds⟩
    exact ⟨t, ht,
      (game.state_history_invariant valuation b hb (SameHistory.mono game h ht)).mpr hb',
      fun j hj hj' =>
        (game.state_history_invariant valuation a ha (SameHistory.mono game h hj')).mpr
          (holds j hj hj')⟩

def substituteValuation (image : Nat → Formula.State n) : game.HistoryValuation where
  holds p w k := game.HoldsWith valuation (image p).val w k
  invariant p _ _ _ h := game.state_history_invariant valuation (image p).val (image p).property h

theorem holds_subst (image : Nat → Formula.State n) (f : Formula n)
    (w : game.Path) (k : Nat) :
    game.HoldsWith valuation (f.subst (fun p => (image p).val)) w k ↔
    game.HoldsWith (game.substituteValuation valuation image) f w k := by
  induction f generalizing w k <;> simp_all [Expr.subst, HoldsWith, substituteValuation]

end Game

/-- Validity for the requested state-labelled concurrent games. -/
def Valid {n : Nat} (f : Formula n) : Prop :=
  ∀ (game : Game.{u} n) (word : game.Path) (current : Nat), game.Holds f word current

/-- The proof of substitution can work with invariant valuations on histories. -/
def HistoryValid {n : Nat} (f : Formula n) : Prop :=
  ∀ (game : Game.{u} n) (valuation : game.HistoryValuation)
    (word : game.Path) (current : Nat), game.HoldsWith valuation f word current

theorem HistoryValid.valid {n : Nat} {f : Formula n} (h : HistoryValid.{u} f) :
    Valid.{u} f :=
  fun game => h game game.stateValuation

theorem HistoryValid.substitution {n : Nat} {f : Formula n} (h : HistoryValid.{u} f)
    (image : Nat → Formula.State n) :
    HistoryValid.{u} (f.subst (fun p => (image p).val)) := by
  intro game valuation word current
  exact (game.holds_subst valuation image f word current).mpr
    (h game (game.substituteValuation valuation image) word current)

end ATLstarPast

