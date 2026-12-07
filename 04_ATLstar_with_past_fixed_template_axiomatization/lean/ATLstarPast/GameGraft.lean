import ATLstarPast.HistoryCopy
import ATLstarPast.OneChoiceGame
import ATLstarPast.ReachabilityGame

/-! Attach a finite game form to existing child games without replacing the
history carried by the incoming path. -/
namespace ATLstarPast.GameGraft
open Expr Effectivity LinearWords Game.Copy
universe u
variable {n : Nat} {V : Type u}

structure Branch (n : Nat) where
  game : Game.{u} n
  path : game.Path
  finite : game.Finite

inductive State (V : Type u) (cut : Nat) (child : V → Type u) where
  | before (index : Fin cut)
  | choice
  | inside (label : V) (state : child label)

variable (T : GameForm n V) (cut : Nat) (prefixWord : Word) (root : Nat → Prop) (children : V → Branch.{u} n)

def action : State V cut (fun v => (children v).game.State) → Fin n → Type u
  | .before _, _ => PUnit
  | .choice, _ => T.Action
  | .inside v s, i => (children v).game.Action s i

def step : (s : State V cut (fun v => (children v).game.State)) →
    ((i : Fin n) → action T cut children s i) → State V cut (fun v => (children v).game.State)
  | .before j, _ => if h : j.val + 1 < cut then .before ⟨j.val + 1, h⟩ else .choice
  | .choice, move =>
    .inside (T.outcome move) ((children (T.outcome move)).path.val (cut + 1))
  | .inside v s, joint => .inside v ((children v).game.outcome s joint)

def game : Game.{u} n where
  State := State V cut (fun v => (children v).game.State)
  nonemptyState := ⟨.choice⟩
  Action := action T cut children
  nonemptyAction := fun s i => match s with
    | .before _ => ⟨PUnit.unit⟩
    | .choice => T.available
    | .inside v s => (children v).game.nonemptyAction s i
  outcome := step T cut children
  value := fun p s => match s with
    | .before i => prefixWord i.val p
    | .choice => root p
    | .inside v s => (children v).game.value p s

local notation "G" => game T cut prefixWord root children

noncomputable def copy (label : V) : (children label).game.Copy G := by
  classical
  let origin := (children label).path.val (cut + 1)
  exact {
    encode := fun s => State.inside label s
    decode := fun s => match s with
      | .before _ | .choice => origin
      | .inside v x => if eq : v = label then eq ▸ x else origin
    retr := by intro s; simp
    up := fun _ _ x => x
    down := fun _ _ x => x
    down_up := fun _ _ _ => rfl
    up_down := fun _ _ _ => rfl
    step := fun _ _ => rfl
    atom := fun _ _ => Iff.rfl
  }

def walk (moves : Fin n → T.Action) (j : Nat) : (G).State :=
  if h : j < cut then .before ⟨j, h⟩
  else if j = cut then .choice
  else .inside (T.outcome moves) ((children (T.outcome moves)).path.val j)

theorem walk_before (moves : Fin n → T.Action) {j : Nat} (h : j < cut) :
    walk T cut prefixWord root children moves j = .before ⟨j, h⟩ := by
  simp [walk, h] <;> rfl

@[simp] theorem walk_choice (moves : Fin n → T.Action) :
    walk T cut prefixWord root children moves cut = .choice := by
  simp [walk] <;> rfl

theorem walk_after (moves : Fin n → T.Action) {j : Nat} (h : cut < j) :
    walk T cut prefixWord root children moves j = .inside (T.outcome moves) ((children (T.outcome moves)).path.val j) := by
  simp [walk, show ¬ j < cut by omega, show j ≠ cut by omega] <;> rfl

def branch (moves : Fin n → T.Action) : (G).Path :=
  ⟨walk T cut prefixWord root children moves, fun j => by
    by_cases prior : j < cut
    · rw [walk_before T cut prefixWord root children moves prior]
      refine ⟨fun _ => PUnit.unit, ?_⟩
      by_cases nextPrior : j + 1 < cut
      · rw [walk_before T cut prefixWord root children moves nextPrior]
        simp [game, step, nextPrior]
      · rw [show j + 1 = cut by omega, walk_choice]
        change (if h : j + 1 < cut then State.before ⟨j + 1, h⟩ else State.choice) = _
        simp [nextPrior]
    · by_cases current : j = cut
      · subst j
        rw [walk_choice, walk_after T cut prefixWord root children moves (by omega)]
        exact ⟨moves, rfl⟩
      · rw [walk_after T cut prefixWord root children moves (by omega),
          walk_after T cut prefixWord root children moves (by omega)]
        obtain ⟨move, valid⟩ := (children (T.outcome moves)).path.property j
        exact ⟨move, congrArg (State.inside (T.outcome moves)) valid⟩⟩

noncomputable def sample : Fin n → T.Action := fun _ => Classical.choice T.available

noncomputable def initial : (G).Path :=
  branch T cut prefixWord root children (sample T)

theorem history_between_branches (first second : Fin n → T.Action) :
    (G).SameHistory (branch T cut prefixWord root children first)
      (branch T cut prefixWord root children second) cut := by
  intro j hj
  change walk T cut prefixWord root children first j = walk T cut prefixWord root children second j
  by_cases earlier : j < cut
  · rw [walk_before T cut prefixWord root children first earlier, walk_before T cut prefixWord root children second earlier]
  · rw [show j = cut by omega, walk_choice, walk_choice]

theorem related_branch (moves : Fin n → T.Action) (ids : List Nat)
    (pastMatches : ∀ j, j < cut → ∀ p ∈ ids,
      (children (T.outcome moves)).game.value p ((children (T.outcome moves)).path.val j) ↔ prefixWord j p)
    (currentMatches : ∀ p ∈ ids,
      (children (T.outcome moves)).game.value p ((children (T.outcome moves)).path.val cut) ↔ root p) :
    (copy T cut prefixWord root children (T.outcome moves)).Related ids (cut + 1)
      (children (T.outcome moves)).path (branch T cut prefixWord root children moves) := by
  refine ⟨?_, fun j hj => walk_after T cut prefixWord root children moves (by omega)⟩
  intro j before p tracked
  change (children (T.outcome moves)).game.value p ((children (T.outcome moves)).path.val j) ↔
    (G).value p (walk T cut prefixWord root children moves j)
  by_cases prior : j < cut
  · rw [walk_before T cut prefixWord root children moves prior]
    exact pastMatches j prior p tracked
  · rw [show j = cut by omega, walk_choice]
    exact currentMatches p tracked

theorem can_iff (coal : Coalition n) (a : Formula n) (accepts : Target V)
    (state : Formula.isState a = true) (shape : FutureStrategic a) (ids : List Nat)
    (covered : ∀ p ∈ atoms a, p ∈ ids)
    (pastMatches : ∀ v j, j < cut → ∀ p ∈ ids,
      (children v).game.value p ((children v).path.val j) ↔ prefixWord j p)
    (currentMatches : ∀ v p, p ∈ ids →
      ((children v).game.value p ((children v).path.val cut) ↔ root p))
    (labels : ∀ joint : Fin n → T.Action,
      (children (T.outcome joint)).game.Holds a (children (T.outcome joint)).path (cut + 1) ↔ accepts (T.outcome joint)) :
    (G).Holds (can coal (nextTime a)) (initial T cut prefixWord root children) cut ↔ T.Enforces coal accepts := by
  let target (s : (G).State) := match s with
    | .inside v _ => accepts v
    | _ => False
  let w := initial T cut prefixWord root children
  have reads (v : (G).Path) (history : (G).SameHistory v w cut) :
      (G).Holds a v (cut + 1) ↔ target (v.val (cut + 1)) := by
    have here : v.val cut = .choice := (history cut (Nat.le_refl _)).trans (walk_choice ..)
    have atStep := v.property cut
    rw [here] at atStep
    obtain ⟨joint, transition⟩ := atStep
    let label := T.outcome joint
    let anchor := branch T cut prefixWord root children joint
    have same : (G).SameHistory v anchor (cut + 1) := by
      intro j bound
      by_cases early : j ≤ cut
      · exact (history j early).trans
          (history_between_branches T cut prefixWord root children (sample T) joint j early)
      · have eq : j = cut + 1 := by omega
        subst j
        exact transition.symm.trans (walk_after T cut prefixWord root children joint (by omega)).symm
    let copied := copy T cut prefixWord root children label
    have related := related_branch T cut prefixWord root children joint ids
      (pastMatches label) (currentMatches label)
    obtain ⟨out, follows, compared⟩ := copied.incoming related (Nat.le_refl _) 0
      (children label).game.defaultStrategy ((G).empty_outcome.mpr same)
    have invariant :=
      (children label).game.state_history_invariant (children label).game.stateValuation a state follows.1
    have transfer := (copied.preserves shape covered compared (Nat.le_refl _)).symm.trans invariant
    have last : target (v.val (cut + 1)) ↔ accepts label := by
      rw [← transition]
      exact Iff.rfl
    exact transfer.trans ((labels joint).trans last.symm)
  have main := (G).can_next_iff_forces_here coal a target w cut reads
  have start : w.val cut = .choice := walk_choice ..
  rw [start] at main
  exact main

include T cut prefixWord root children in
theorem finite (labels : FinitelyMany V) : (G).Finite := by
  classical
  obtain ⟨k, enumerate, onto⟩ := labels
  let pool := List.ofFn enumerate
  let before : List (G).State := (List.finRange cut).map State.before
  let inside (v : V) : List (G).State :=
    (List.ofFn (children v).finite.1.choose_spec.choose).map (State.inside v)
  let states : List (G).State := List.cons .choice (before ++ pool.flatMap inside)
  have covers (s : (G).State) : s ∈ states := by
    cases s with
    | choice => exact List.mem_cons_self
    | before i =>
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩))
    | inside v s =>
      apply List.mem_cons_of_mem
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨v, List.mem_ofFn.mpr (onto v),
        List.mem_map.mpr ⟨s, List.mem_ofFn.mpr ((children v).finite.1.choose_spec.choose_spec s), rfl⟩⟩
  refine ⟨⟨states.length, fun i => states[i], fun s => List.mem_iff_get.mp (covers s)⟩, ?_⟩
  intro s i
  cases s with
  | choice => exact T.finite
  | before => exact ⟨1, fun _ => PUnit.unit, fun x => by cases x; exact ⟨0, rfl⟩⟩
  | inside v s => exact (children v).finite.2 s i

end ATLstarPast.GameGraft
