import ATLstarPast.Calculus
import ATLstarPast.Semantics

/-! Truth laws for the linear operators and soundness of their fixed schemata. -/
namespace ATLstarPast
open Expr

universe u

namespace Game

variable {n : Nat} {game : Game.{u} n} {valuation : game.HistoryValuation}
  {w : game.Path} {k : Nat} {a b : Formula n}

@[simp] theorem holds_top : game.HoldsWith valuation (top : Formula n) w k := by
  simp [top, HoldsWith]

@[simp] theorem holds_imp : game.HoldsWith valuation (imp a b) w k ↔
    (game.HoldsWith valuation a w k → game.HoldsWith valuation b w k) := by
  classical
  simp [imp, HoldsWith]

@[simp] theorem holds_iff : game.HoldsWith valuation (iffF a b) w k ↔
    (game.HoldsWith valuation a w k ↔ game.HoldsWith valuation b w k) := by
  simp only [iffF, HoldsWith, holds_imp]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

@[simp] theorem holds_disj : game.HoldsWith valuation (disj a b) w k ↔
    (game.HoldsWith valuation a w k ∨ game.HoldsWith valuation b w k) := by
  classical
  simp only [disj, HoldsWith]
  grind

@[simp] theorem holds_eventually : game.HoldsWith valuation (eventually a) w k ↔
    ∃ t, k ≤ t ∧ game.HoldsWith valuation a w t := by
  unfold eventually
  simp only [HoldsWith, top, not_false_eq_true, implies_true, and_true]

@[simp] theorem holds_always : game.HoldsWith valuation (always a) w k ↔
    ∀ t, k ≤ t → game.HoldsWith valuation a w t := by
  classical
  simp [always, holds_eventually, HoldsWith]

@[simp] theorem holds_historically : game.HoldsWith valuation (historically a) w k ↔
    ∀ t, t ≤ k → game.HoldsWith valuation a w t := by
  classical
  change (¬ ∃ t, t ≤ k ∧ ¬ game.HoldsWith valuation a w t ∧
    ∀ j, t < j → j ≤ k → game.HoldsWith valuation (top : Formula n) w j) ↔ _
  simp

theorem until_unfold :
    game.HoldsWith valuation (untilF a b) w k ↔
      (game.HoldsWith valuation b w k ∨
        (game.HoldsWith valuation a w k ∧ game.HoldsWith valuation (untilF a b) w (k + 1))) := by
  simp only [HoldsWith]
  constructor
  · rintro ⟨t, ht, hb, path⟩
    by_cases h : t = k
    · exact Or.inl (h ▸ hb)
    · exact Or.inr ⟨path k (by omega) (by omega), t, by omega, hb,
        fun j hj hj' => path j (by omega) hj'⟩
  · rintro (hb | ⟨ha, t, ht, hb, path⟩)
    · exact ⟨k, Nat.le_refl _, hb, fun j hj hj' => by omega⟩
    · refine ⟨t, by omega, hb, fun j hj hj' => ?_⟩
      by_cases h : j = k
      · exact h ▸ ha
      · exact path j (by omega) hj'

theorem since_unfold :
    game.HoldsWith valuation (since a b) w k ↔
      (game.HoldsWith valuation b w k ∨
        (game.HoldsWith valuation a w k ∧ game.HoldsWith valuation (previous (since a b)) w k)) := by
  simp only [HoldsWith]
  constructor
  · rintro ⟨t, ht, hb, path⟩
    by_cases h : t = k
    · exact Or.inl (h ▸ hb)
    · exact Or.inr ⟨path k (by omega) (by omega), by omega, t, by omega, hb,
        fun j hj hj' => path j hj (by omega)⟩
  · rintro (hb | ⟨ha, h0, t, ht, hb, path⟩)
    · exact ⟨k, Nat.le_refl _, hb, fun j hj hj' => by omega⟩
    · refine ⟨t, by omega, hb, fun j hj hj' => ?_⟩
      by_cases h : j = k
      · exact h ▸ ha
      · exact path j hj (by omega)

theorem future_induction (step : ∀ t, k ≤ t →
    game.HoldsWith valuation a w t → game.HoldsWith valuation a w (t + 1))
    (start : game.HoldsWith valuation a w k) :
    ∀ t, k ≤ t → game.HoldsWith valuation a w t := by
  intro t
  induction t with
  | zero =>
    intro ht
    have : k = 0 := by omega
    exact this ▸ start
  | succ t ih =>
    intro ht
    by_cases eq : k = t + 1
    · exact eq ▸ start
    · exact step t (by omega) (ih (by omega))

theorem past_induction (step : ∀ t, t ≤ k →
    game.HoldsWith valuation a w t → game.HoldsWith valuation (previous a) w t)
    (start : game.HoldsWith valuation a w k) :
    ∀ t, t ≤ k → game.HoldsWith valuation a w t := by
  have run (gap : Nat) (hgap : gap ≤ k) :
      game.HoldsWith valuation a w (k - gap) := by
    induction gap with
    | zero => simpa using start
    | succ gap ih =>
      have h := step (k - gap) (Nat.sub_le _ _) (ih (by omega))
      have eq : k - (gap + 1) = (k - gap) - 1 := by omega
      rw [eq]
      exact h.2
  intro t ht
  have eq : k - (k - t) = t := by omega
  rw [← eq]
  exact run (k - t) (Nat.sub_le _ _)

end Game

def Rule.Admissible {n : Nat} (rule : Rule n) : Prop :=
  ∀ (state : Nat → Formula.State n) (path : Nat → Formula n),
    (∀ p ∈ rule.premises, HistoryValid.{u} (Template.instantiate state path p)) →
    HistoryValid.{u} (Template.instantiate state path rule.conclusion)

namespace Calculus

/-- The substitution constructor reduces to semantic substitution on invariant
    history valuations. Each fixed-template constructor uses admissibility. -/
theorem sound_of_admissible {n : Nat} {rules : List (Rule n)}
    (sound : ∀ r ∈ rules, r.Admissible.{u}) {f : Formula n} (proof : Derivable rules f) :
    HistoryValid.{u} f := by
  induction proof with
  | infer rule member state path prior ih => exact sound rule member state path ih
  | uniformSubstitution f image _ ih => exact ih.substitution image

set_option linter.unusedSimpArgs false in
theorem propositional_admissible {n : Nat} {rule : Rule n}
    (member : rule ∈ propositionalRules n) : rule.Admissible.{u} := by
  simp only [propositionalRules, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro state path prior game lab w k
    classical
    simp only [zeroPremise, Template.instantiate, Expr.subst, Expr.subst_top, Expr.subst_imp,
      Expr.subst_disj, Expr.subst_iffF, Expr.subst_eventually, Expr.subst_always,
      Expr.subst_historically]
  all_goals
    try (simp only [Game.holds_imp, Game.HoldsWith]
         ; grind)
  have hp := prior (atom (.path 0)) (by simp) game lab w k
  have hi := prior (imp (atom (.path 0)) (atom (.path 1))) (by simp) game lab w k
  exact (Game.holds_imp.mp hi) hp

set_option linter.unusedSimpArgs false in
theorem future_admissible {n : Nat} {rule : Rule n}
    (member : rule ∈ futureRules n) : rule.Admissible.{u} := by
  simp only [futureRules, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro state path prior game lab w k
    classical
    simp only [zeroPremise, Template.instantiate, Expr.subst, Expr.subst_top, Expr.subst_imp,
      Expr.subst_disj, Expr.subst_iffF, Expr.subst_eventually, Expr.subst_always,
      Expr.subst_historically]
  · simp [Game.HoldsWith]
  · simp only [Game.holds_iff, Game.HoldsWith]
  · simp only [Game.holds_imp, Game.HoldsWith]
    exact fun h => h
  · simp only [Game.holds_imp, Game.holds_always]
    exact fun h h' t ht => h t ht (h' t ht)
  · simp only [Game.holds_imp, Game.holds_always,
      Game.HoldsWith]
    intro h
    exact ⟨h k (by omega), h (k + 1) (by omega), fun t ht => h t (by omega)⟩
  · simp only [Game.holds_imp, Game.holds_always,
      Game.HoldsWith]
    intro step start
    exact Game.future_induction step start
  · simp only [Game.holds_iff, Game.holds_disj]
    exact Game.until_unfold
  · simp only [Game.holds_imp,
      Game.holds_eventually, Game.HoldsWith]
    rintro ⟨t, ht, h, _⟩
    exact ⟨t, ht, h⟩
  · apply Game.holds_always.mpr
    intro t _
    exact prior (atom (.path 0)) (by simp) game lab w t

set_option linter.unusedSimpArgs false in
theorem past_admissible {n : Nat} {rule : Rule n}
    (member : rule ∈ pastRules n) : rule.Admissible.{u} := by
  simp only [pastRules, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro state path prior game lab w k
    classical
    simp only [zeroPremise, Template.instantiate, Expr.subst, Expr.subst_top, Expr.subst_imp,
      Expr.subst_disj, Expr.subst_iffF, Expr.subst_eventually, Expr.subst_always,
      Expr.subst_historically]
  · simp only [Game.holds_imp, Game.HoldsWith]
    rintro ⟨_, h⟩ ⟨hk, ha⟩
    exact ⟨hk, h ha⟩
  · simp only [Game.holds_imp,
      Game.holds_historically]
    exact fun h h' t ht => h t ht (h' t ht)
  · simp [Game.HoldsWith]
    try exact fun h _ => h
  · simp only [Game.holds_iff, Game.HoldsWith,
      Game.holds_top, and_true]
    grind
  · simp [Game.HoldsWith]
    try exact fun h _ => h
  · simp only [Game.holds_iff, Game.HoldsWith,
      Game.holds_top, and_true]
    by_cases hk : 0 < k
    · have eq : k - 1 + 1 = k := by omega
      rw [eq]
    · simp [hk]
  · simp only [Game.holds_iff, Game.holds_disj]
    exact Game.since_unfold
  · simp only [Game.holds_imp,
      Game.holds_historically]
    exact Game.past_induction
  · refine ⟨0, Nat.zero_le _, ?_, fun j _ _ => Game.holds_top⟩
    simp [Game.HoldsWith]
  · apply Game.holds_historically.mpr
    intro t _
    exact prior (atom (.path 0)) (by simp) game lab w t
  · apply Game.holds_imp.mpr
    intro hk
    exact ⟨hk.1, prior (atom (.path 0)) (by simp) game lab w (k - 1)⟩
  · have hp (j : Nat) := Game.holds_iff.mp (prior (iffF (atom (.path 0)) (atom (.path 1))) (by simp) game lab w j)
    have hr (j : Nat) := Game.holds_iff.mp (prior (iffF (atom (.path 2)) (atom (.path 3))) (by simp) game lab w j)
    change (∀ j, game.HoldsWith lab (path 0) w j ↔ game.HoldsWith lab (path 1) w j) at hp
    change (∀ j, game.HoldsWith lab (path 2) w j ↔ game.HoldsWith lab (path 3) w j) at hr
    simp only [Game.holds_iff, Game.HoldsWith, hp, hr]

end Calculus
end ATLstarPast



