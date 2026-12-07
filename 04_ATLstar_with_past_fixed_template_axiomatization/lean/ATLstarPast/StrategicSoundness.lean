import ATLstarPast.GamePaths
import ATLstarPast.LinearSoundness

namespace ATLstarPast
open Expr
universe u

namespace Game
variable {n : Nat} (game : Game.{u} n)

theorem can_mono (valuation : game.HistoryValuation) (C : Coalition n)
    {a b : Formula n} {w : game.Path} {k : Nat}
    (h : ∀ v, game.SameHistory v w k →
      game.HoldsWith valuation a v k → game.HoldsWith valuation b v k) :
    game.HoldsWith valuation (.can C a) w k → game.HoldsWith valuation (.can C b) w k := by
  rintro ⟨strategy, proof⟩
  exact ⟨strategy, fun v outcome => h v outcome.1 (proof v outcome)⟩

theorem dual_mono (valuation : game.HistoryValuation) (C : Coalition n)
    {a b : Formula n} {w : game.Path} {k : Nat}
    (h : ∀ v, game.SameHistory v w k →
      game.HoldsWith valuation a v k → game.HoldsWith valuation b v k) :
    game.HoldsWith valuation (dual C a) w k → game.HoldsWith valuation (dual C b) w k := by
  intro goal
  apply (game.dual_holds valuation C b w k).mpr
  intro strategy
  obtain ⟨v, outcome, hv⟩ := (game.dual_holds valuation C a w k).mp goal strategy
  exact ⟨v, outcome, h v outcome.1 hv⟩

theorem can_state_conj (valuation : game.HistoryValuation) (C : Coalition n)
    {a b : Formula n} (ha : a.isState = true) (w : game.Path) (k : Nat) :
    game.HoldsWith valuation (.can C (.conj a b)) w k ↔
      (game.HoldsWith valuation a w k ∧ game.HoldsWith valuation (.can C b) w k) := by
  constructor
  · rintro ⟨strategy, proof⟩
    have hOut := game.play_outcome w k C strategy
    exact ⟨(game.state_history_invariant valuation a ha hOut.1).mp
      (proof _ hOut).1, ⟨strategy, fun v hv => (proof v hv).2⟩⟩
  · rintro ⟨ha', strategy, proof⟩
    exact ⟨strategy, fun v hv =>
      ⟨(game.state_history_invariant valuation a ha hv.1).mpr ha', proof v hv⟩⟩

theorem dual_state_conj (valuation : game.HistoryValuation) (C : Coalition n)
    {a b : Formula n} (ha : a.isState = true) (w : game.Path) (k : Nat) :
    game.HoldsWith valuation (dual C (.conj a b)) w k ↔
      (game.HoldsWith valuation a w k ∧ game.HoldsWith valuation (dual C b) w k) := by
  rw [game.dual_holds, game.dual_holds]
  constructor
  · intro h
    obtain ⟨v, hv, hAnd⟩ := h game.defaultStrategy
    refine ⟨(game.state_history_invariant valuation a ha hv.1).mp hAnd.1, ?_⟩
    intro strategy
    obtain ⟨out, hout, proof⟩ := h strategy
    exact ⟨out, hout, proof.2⟩
  · rintro ⟨ha', h⟩ strategy
    obtain ⟨v, hv, hb⟩ := h strategy
    exact ⟨v, hv, (game.state_history_invariant valuation a ha hv.1).mpr ha', hb⟩

/-- Merge two strategies, preferring the left strategy on its coalition. -/
def merge (C : Coalition n) (left right : game.Strategy) : game.Strategy :=
  fun past state i => if C.getLsbD i.val then left past state i else right past state i

theorem outcome_merge_left {w v : game.Path} {k : Nat} {C D : Coalition n}
    {left right : game.Strategy} (sub : ∀ i : Fin n,
      C.getLsbD i.val = true → D.getLsbD i.val = true)
    (h : game.Outcome w k D (game.merge C left right) v) : game.Outcome w k C left v := by
  refine ⟨h.1, fun j hj => ?_⟩
  obtain ⟨move, agrees, transition⟩ := h.2 j hj
  exact ⟨move, fun i hi => by simpa [merge, hi] using agrees i (sub i hi), transition⟩

theorem outcome_merge_right {w v : game.Path} {k : Nat} {C D E : Coalition n}
    {left right : game.Strategy}
    (sub : ∀ i : Fin n, E.getLsbD i.val = true →
      D.getLsbD i.val = true ∧ C.getLsbD i.val = false)
    (h : game.Outcome w k D (game.merge C left right) v) : game.Outcome w k E right v := by
  refine ⟨h.1, fun j hj => ?_⟩
  obtain ⟨move, agrees, transition⟩ := h.2 j hj
  exact ⟨move, fun i hi => by
    obtain ⟨hd, hc⟩ := sub i hi
    simpa only [merge, hc, Bool.false_eq_true, ite_false] using agrees i hd, transition⟩

theorem disjoint_merge (valuation : game.HistoryValuation)
    {C D : Coalition n} (disjoint : Calculus.disjoint C D)
    {a b : Formula n} {w : game.Path} {k : Nat}
    (ha : game.HoldsWith valuation (.can C a) w k)
    (hb : game.HoldsWith valuation (.can D b) w k) :
    game.HoldsWith valuation (.can (C ||| D) (.conj a b)) w k := by
  obtain ⟨left, hl⟩ := ha
  obtain ⟨right, hr⟩ := hb
  refine ⟨game.merge C left right, fun v hv => ?_⟩
  refine ⟨hl v (game.outcome_merge_left (fun i hi => by simp [hi]) hv),
    hr v (game.outcome_merge_right (fun i hi => ?_) hv)⟩
  have both := congrArg (fun coalition : Coalition n => coalition.getLsbD i.val) disjoint
  change (C &&& D).getLsbD i.val = (0 : Coalition n).getLsbD i.val at both
  rw [BitVec.getLsbD_and, hi, Bool.and_true] at both
  exact ⟨by simp [hi], both.trans (by simp)⟩

theorem coalition_subtraction (valuation : game.HistoryValuation)
    {C D : Coalition n} (sub : Calculus.contained C D)
    {a b : Formula n} {w : game.Path} {k : Nat}
    (ha : game.HoldsWith valuation (.can C a) w k)
    (hb : game.HoldsWith valuation (dual D b) w k) :
    game.HoldsWith valuation (dual (D &&& ~~~C) (.conj a b)) w k := by
  obtain ⟨left, hl⟩ := ha
  apply (game.dual_holds _ _ _ _ _).mpr
  intro right
  obtain ⟨v, hv, hb'⟩ := (game.dual_holds _ _ _ _ _).mp hb (game.merge C left right)
  have hleft (i : Fin n) (hi : C.getLsbD i.val = true) : D.getLsbD i.val = true := by
    have both := congrArg (fun coalition : Coalition n => coalition.getLsbD i.val) sub
    simpa [BitVec.getLsbD_and, hi] using both
  have hright (i : Fin n) (hi : (D &&& ~~~C).getLsbD i.val = true) :
      D.getLsbD i.val = true ∧ C.getLsbD i.val = false := by
    simpa [BitVec.getLsbD_and, BitVec.getLsbD_not, i.isLt] using hi
  exact ⟨v, game.outcome_merge_right hright hv, hl v (game.outcome_merge_left hleft hv), hb'⟩

end Game

namespace Calculus
open Game

set_option linter.unusedSimpArgs false in
theorem path_admissible {n : Nat} {rule : Rule n} (member : rule ∈ pathRules n) :
    rule.Admissible.{u} := by
  simp only [pathRules, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro state path prior game lab w k
    simp only [zeroPremise, Template.instantiate, Expr.subst, Expr.subst_imp,
      Expr.subst_iffF, Expr.subst_allPaths, Expr.subst_somePath, Game.holds_imp,
      Game.holds_iff, Game.holds_allPaths, Game.holds_somePath]
  · exact fun implication antecedent v h => implication v h (antecedent v h)
  · exact fun h => h w (SameHistory.refl game w k)
  · exact fun h v hv out hout => h out (SameHistory.trans game hout hv)
  · exact fun h v hv => ⟨w, SameHistory.symm game hv, h⟩
  · exact fun h v hv =>
      (game.state_history_invariant lab (state 0).val (state 0).property hv).mpr h
  · simp only [Game.HoldsWith, Game.holds_allPaths]
    exact fun h v hv => h v (SameHistory.mono game hv (by omega))
  · constructor
    · intro h
      exact h w (SameHistory.refl game w k)
    · exact fun h v hv =>
        (game.history_previous lab (state 0).val (state 0).property hv).mpr h
  · constructor
    · intro h
      exact h w (SameHistory.refl game w k)
    · exact fun h v hv =>
        (game.history_since lab (state 0).val (state 1).val (state 0).property (state 1).property hv).mpr h
  · exact fun v _ => prior (atom (.path 0)) (by simp) game lab v k

end Calculus
end ATLstarPast



