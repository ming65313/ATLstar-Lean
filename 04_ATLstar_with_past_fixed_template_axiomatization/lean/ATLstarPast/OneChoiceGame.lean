import ATLstarPast.Lasso
import ATLstarPast.GameForm

namespace ATLstarPast.Game
universe u

def Finite {n : Nat} (game : Game.{u} n) : Prop :=
  Effectivity.FinitelyMany game.State ∧ ∀ s i, Effectivity.FinitelyMany (game.Action s i)

end ATLstarPast.Game

/-! A finite concurrent game with one joint choice. Each outcome has its own
deterministic tail, and all outcomes share the same finite state history. -/
namespace ATLstarPast.OneChoiceGame
open Expr Effectivity LinearWords
universe u
variable {n : Nat} {V : Type u}

inductive State (V : Type u) (cut : Nat) (bound : V → Nat) where
  | before (index : Fin cut)
  | choice
  | tail (label : V) (offset : Fin (bound label))

def actions {cut : Nat} {bound : V → Nat} (T : GameForm n V) : State V cut bound → Type u
  | .choice => T.Action
  | _ => PUnit

def outcome (T : GameForm n V) (cut : Nat) {words : V → Word} (cycles : ∀ v, Lasso (words v)) :
    (s : State V cut (fun v => (cycles v).limit)) → (Fin n → actions T s) →
      State V cut (fun v => (cycles v).limit)
  | .before i, _ => if h : i.val + 1 < cut then .before ⟨i.val + 1, h⟩ else .choice
  | .choice, moves => .tail (T.outcome moves) ((cycles (T.outcome moves)).index (cut + 1))
  | .tail label offset, _ => .tail label ((cycles label).advance offset)

def game (T : GameForm n V) (cut : Nat) (past : Word) (root : Nat → Prop) (words : V → Word)
    (cycles : ∀ v, Lasso (words v)) : Game.{u} n where
  State := State V cut (fun v => (cycles v).limit)
  nonemptyState := ⟨.choice⟩
  Action := fun s _ => actions T s
  nonemptyAction := fun s _ => by
    cases s
    · exact ⟨PUnit.unit⟩
    · exact T.available
    · exact ⟨PUnit.unit⟩
  outcome := outcome T cut cycles
  value := fun p s => match s with
    | .before i => past i.val p
    | .choice => root p
    | .tail label offset => words label offset.val p

variable (T : GameForm n V) (cut : Nat) (past : Word) (root : Nat → Prop) (words : V → Word)
  (cycles : ∀ v, Lasso (words v))
local notation "G" => game T cut past root words cycles

def branchState (moves : Fin n → T.Action) (k : Nat) : (G).State :=
  if h : k < cut then .before ⟨k, h⟩
  else if k = cut then .choice
  else .tail (T.outcome moves) ((cycles (T.outcome moves)).index k)

theorem branchState_before (moves : Fin n → T.Action) {k : Nat} (h : k < cut) :
    branchState T cut past root words cycles moves k = .before ⟨k, h⟩ := by
  simp [branchState, h] <;> rfl

@[simp] theorem branchState_choice (moves : Fin n → T.Action) :
    branchState T cut past root words cycles moves cut = .choice := by
  simp [branchState] <;> rfl

theorem branchState_after (moves : Fin n → T.Action) {k : Nat} (h : cut < k) :
    branchState T cut past root words cycles moves k =
      .tail (T.outcome moves) ((cycles (T.outcome moves)).index k) := by
  simp [branchState, show ¬ k < cut by omega, show k ≠ cut by omega] <;> rfl

def branch (moves : Fin n → T.Action) : (G).Path :=
  ⟨branchState T cut past root words cycles moves, fun k => by
    by_cases earlier : k < cut
    · rw [branchState_before T cut past root words cycles moves earlier]
      refine ⟨fun _ => PUnit.unit, ?_⟩
      by_cases nextEarlier : k + 1 < cut
      · rw [branchState_before T cut past root words cycles moves nextEarlier]
        simp [game, outcome, nextEarlier]
      · rw [show k + 1 = cut by omega, branchState_choice]
        change (if h : k + 1 < cut then State.before ⟨k + 1, h⟩ else State.choice) = _
        simp [nextEarlier]
    · by_cases current : k = cut
      · subst k
        rw [branchState_choice, branchState_after T cut past root words cycles moves (by omega)]
        exact ⟨moves, rfl⟩
      · have later : cut < k := by omega
        rw [branchState_after T cut past root words cycles moves later,
          branchState_after T cut past root words cycles moves (by omega)]
        exact ⟨fun _ => PUnit.unit,
          congrArg (State.tail (T.outcome moves)) ((cycles _).index_succ k).symm⟩⟩

noncomputable def initialPath : (G).Path :=
  branch T cut past root words cycles (fun _ => Classical.choice T.available)

theorem branch_observation (moves : Fin n → T.Action) (k p : Nat) :
    observe G (branch T cut past root words cycles moves) k p ↔
      if k < cut then past k p else if k = cut then root p else words (T.outcome moves) k p := by
  change (G).value p (branchState T cut past root words cycles moves k) ↔ _
  by_cases earlier : k < cut
  · rw [branchState_before T cut past root words cycles moves earlier]
    simp [game, earlier]
  · by_cases current : k = cut
    · subst k
      rw [branchState_choice]
      simp [game]
    · rw [branchState_after T cut past root words cycles moves (by omega)]
      simpa [game, earlier, current] using
        Iff.of_eq (congrFun ((cycles (T.outcome moves)).reads k) p)

private theorem branch_outcome (coal : Coalition n) (strategy : (G).Strategy)
    (moves : Fin n → T.Action)
    (agrees : ∀ i, coal.getLsbD i.val = true → moves i = strategy [] .choice i) :
    (G).Outcome (initialPath T cut past root words cycles) cut coal strategy
      (branch T cut past root words cycles moves) := by
  refine ⟨?_, fun k le => ?_⟩
  · intro i hi
    change branchState T cut past root words cycles moves i =
      branchState T cut past root words cycles _ i
    by_cases earlier : i < cut
    · simp [branchState, earlier] <;> rfl
    · have eq : i = cut := by omega
      rw [eq, branchState_choice, branchState_choice]
  · change ∃ joint : (G).Joint (branchState T cut past root words cycles moves k),
      (∀ i, coal.getLsbD i.val = true → joint i =
        strategy ((G).earlier (branchState T cut past root words cycles moves) cut k)
          (branchState T cut past root words cycles moves k) i) ∧
      (G).outcome (branchState T cut past root words cycles moves k) joint =
        branchState T cut past root words cycles moves (k + 1)
    by_cases current : k = cut
    · subst k
      rw [branchState_choice T cut past root words cycles moves,
        branchState_after T cut past root words cycles moves (k := cut + 1) (by omega)]
      refine ⟨moves, ?_, rfl⟩
      rw [Game.earlier_self]
      exact agrees
    · rw [branchState_after T cut past root words cycles moves (k := k) (by omega),
        branchState_after T cut past root words cycles moves (k := k + 1) (by omega)]
      exact ⟨strategy _ _ , fun _ _ => rfl,
        congrArg (State.tail (T.outcome moves)) ((cycles _).index_succ k).symm⟩

private theorem determined (v : (G).Path) (moves : Fin n → T.Action)
    (history : (G).SameHistory v (initialPath T cut past root words cycles) cut)
    (second : v.val (cut + 1) = .tail (T.outcome moves) ((cycles (T.outcome moves)).index (cut + 1))) :
    v = branch T cut past root words cycles moves := by
  have after (j : Nat) :
      v.val (cut + 1 + j) = .tail (T.outcome moves) ((cycles (T.outcome moves)).index (cut + 1 + j)) := by
    induction j with
    | zero => exact second
    | succ j ih =>
      rw [Nat.add_succ]
      have transition := v.property (cut + 1 + j)
      rw [ih] at transition
      obtain ⟨_, edge⟩ := transition
      exact edge.symm.trans
        (congrArg (State.tail (T.outcome moves)) ((cycles _).index_succ (cut + 1 + j)).symm)
  apply Subtype.ext
  funext k
  change v.val k = branchState T cut past root words cycles moves k
  by_cases earlier : k ≤ cut
  · rw [history k earlier]
    change branchState T cut past root words cycles _ k = _
    by_cases strict : k < cut
    · simp [branchState, strict] <;> rfl
    · have eq : k = cut := by omega
      rw [eq, branchState_choice, branchState_choice]
  · rw [branchState_after T cut past root words cycles moves (by omega)]
    simpa only [show cut + 1 + (k - (cut + 1)) = k by omega] using after (k - (cut + 1))

/-- For arbitrary path goals evaluated at the choice point, all outcomes
have the shared history and their matching deterministic tail. -/
theorem can_iff (coal : Coalition n) (objective : Formula n) (accepts : Target V)
    (labels : ∀ moves : Fin n → T.Action,
      (G).Holds objective (branch T cut past root words cycles moves) cut ↔ accepts (T.outcome moves)) :
    (G).Holds (can coal objective) (initialPath T cut past root words cycles) cut ↔ T.Enforces coal accepts := by
  constructor
  · rintro ⟨strategy, wins⟩
    exact ⟨strategy [] .choice, fun moves agrees => (labels moves).mp
      (wins _ (branch_outcome T cut past root words cycles coal strategy moves agrees))⟩
  · rintro ⟨offer, forces⟩
    let choose : (G).Strategy := fun _ s => match s with
      | .choice => offer
      | .before _ | .tail _ _ => fun _ => PUnit.unit
    refine ⟨choose, fun v out => ?_⟩
    have rootAt : v.val cut = .choice := (out.1 cut (Nat.le_refl _)).trans (branchState_choice ..)
    have moveAt := out.2 cut (Nat.le_refl _)
    change ∃ joint : (G).Joint (v.val cut),
      (∀ i, coal.getLsbD i.val = true → joint i = choose [] (v.val cut) i) ∧
      (G).outcome (v.val cut) joint = v.val (cut + 1) at moveAt
    rw [rootAt] at moveAt
    obtain ⟨joint, agrees, edge⟩ := moveAt
    have second : v.val (cut + 1) = .tail (T.outcome joint) ((cycles (T.outcome joint)).index (cut + 1)) :=
      edge.symm
    rw [determined T cut past root words cycles v joint out.1 second]
    exact (labels joint).mpr (forces joint agrees)

include T cut past root words cycles in
theorem finite (labels : FinitelyMany V) : (G).Finite := by
  obtain ⟨k, enumerate, onto⟩ := labels
  let pool := List.ofFn enumerate
  let before : List (G).State := (List.finRange cut).map State.before
  let states := State.choice :: before ++ pool.flatMap (fun label =>
    (List.finRange ((cycles label).limit)).map (State.tail label))
  have covers (s : (G).State) : s ∈ states := by
    cases s with
    | choice => exact List.mem_cons_self
    | before i =>
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩))
    | tail label offset =>
      apply List.mem_cons_of_mem
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨label, List.mem_ofFn.mpr (onto label),
        List.mem_map.mpr ⟨offset, List.mem_finRange _, rfl⟩⟩)
  refine ⟨⟨states.length, fun i => states[i], fun s => List.mem_iff_get.mp (covers s)⟩, ?_⟩
  intro s i
  cases s with
  | choice => exact T.finite
  | before | tail =>
    exact ⟨1, fun _ => PUnit.unit, fun x => by cases x; exact ⟨0, rfl⟩⟩

end ATLstarPast.OneChoiceGame
