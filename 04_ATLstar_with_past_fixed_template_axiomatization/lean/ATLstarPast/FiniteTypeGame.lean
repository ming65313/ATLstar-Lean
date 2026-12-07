import ATLstarPast.GameForm
import ATLstarPast.ReachabilityGame

/-! One concurrent game realizes a whole finite local table. Its reachability
classification is simultaneous over all coalitions and all state labels. -/
namespace ATLstarPast.FiniteTypeGame
open Expr Effectivity ReachabilityRegion
universe u
variable {n : Nat} {V : Type u}

noncomputable def formAt (finite : FinitelyMany V)
    (powers : V → Coalition n → Target V → Prop) (laws : ∀ v, Laws (powers v)) (v : V) :
    GameForm n V := (finite_game_form (laws v) finite).choose

noncomputable def assemble [Nonempty V] (finite : FinitelyMany V)
    (powers : V → Coalition n → Target V → Prop) (laws : ∀ v, Laws (powers v))
    (valuation : Nat → Target V) : Game.{u} n where
  State := V
  nonemptyState := inferInstance
  Action := fun v _ => (formAt finite powers laws v).Action
  nonemptyAction := fun v _ => (formAt finite powers laws v).available
  outcome := fun v => (formAt finite powers laws v).outcome
  value := valuation

variable [Nonempty V] (finite : FinitelyMany V)
variable (powers : V → Coalition n → Target V → Prop) (laws : ∀ v, Laws (powers v))
variable (valuation : Nat → Target V)
local notation "G" => assemble finite powers laws valuation

theorem forces_iff (coal : Coalition n) (v : V) (X : Target V) :
    (G).forces coal v X ↔ powers v coal X :=
  (finite_game_form (laws v) finite).choose_spec.2 coal X

theorem forces_eq (coal : Coalition n) : (G).forces coal = (fun v X => powers v coal X) :=
  funext (fun v => funext (fun X => propext (forces_iff finite powers laws valuation coal v X)))

theorem reaches_iff (coal : Coalition n) (a : Formula n) (goal : Target V)
    (reads : ∀ (w : (G).Path) k, (G).Holds a w k ↔ goal (w.val k)) (w : (G).Path) (k : Nat) :
    (G).Holds (can coal (eventually a)) w k ↔
      winning goal (fun v X => powers v coal X) (w.val k) := by
  exact ((G).can_reach_iff finite coal a goal reads w k).trans
    (by simp only [forces_eq finite powers laws valuation coal]; exact Iff.rfl)

/-- All coalitions and proposition letters are handled in the same game. -/
theorem realizes_reachability_signs :
    ∀ (coal : Coalition n) (p : Nat) (w : (G).Path) (k : Nat),
      (G).Holds (can coal (eventually (.atom p))) w k ↔
        winning (valuation p) (fun v X => powers v coal X) (w.val k) :=
  fun coal p w k => reaches_iff finite powers laws valuation coal (.atom p) (valuation p)
    (fun _ _ => Iff.rfl) w k

/-- The same strategy may reach the left target on some outcomes and the
right target on others. The predecessor is computed for their union. -/
theorem realizes_split_reachability (coal : Coalition n) (p q : Nat) (w : (G).Path) (k : Nat) :
    (G).Holds (can coal (disj (eventually (.atom p)) (eventually (.atom q)))) w k ↔
      winning (fun v => valuation p v ∨ valuation q v)
        (fun v X => powers v coal X) (w.val k) := by
  refine Iff.trans ?_ (reaches_iff finite powers laws valuation coal
    (disj (.atom p) (.atom q)) _ (fun _ _ => Game.holds_disj) w k)
  have pathEquiv (v : (G).Path) :
      (G).Holds (disj (eventually (.atom p)) (eventually (.atom q))) v k ↔
        (G).Holds (eventually (disj (.atom p) (.atom q))) v k := by
    unfold Game.Holds
    simp only [Game.holds_disj, Game.holds_eventually]
    constructor
    · rintro (⟨t, ht, left⟩ | ⟨t, ht, right⟩)
      · exact ⟨t, ht, .inl left⟩
      · exact ⟨t, ht, .inr right⟩
    · rintro ⟨t, ht, left | right⟩
      · exact .inl ⟨t, ht, left⟩
      · exact .inr ⟨t, ht, right⟩
  constructor
  · rintro ⟨strategy, wins⟩
    exact ⟨strategy, fun v out => (pathEquiv v).mp (wins v out)⟩
  · rintro ⟨strategy, wins⟩
    exact ⟨strategy, fun v out => (pathEquiv v).mpr (wins v out)⟩

end ATLstarPast.FiniteTypeGame




