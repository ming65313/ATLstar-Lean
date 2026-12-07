import ATLstarPast.HistoryTree
import ATLstarPast.HistoryTests
import ATLstarPast.Soundness
import ATLstarPast.CompletenessReduction

/-! Section 11 of the paper (plus the Section 6.3 bridge from automata to requests):
    - `LinearFutureTarget`, `AutomatonPackage`, and `AutomatonProvider` interface for Section 6
    - Derivation of Lemma 6.2 (`request_step`, `request_progress`, Streett tail shift-invariance)
    - Subformula extraction and `SteppedRequestSystem` construction for any original-language formula
    - Past-monitor truth verification along every root-starting path of `treeGame`
    - Lemma 11.1 (Truth Lemma) for all original-language state subformulas
    - Original-language weak completeness (both history-preserving and standard memoryful semantics)
      parameterized by `AutomatonProvider`. -/
namespace ATLstarPast.HistoryTests
variable {n : Nat}

def Test.leaves : Test n → List (Formula.State n)
  | .leaf f => [f]
  | .negative a => a.leaves
  | .both a b => a.leaves ++ b.leaves
  | .yesterday a => a.leaves
  | .since a b => a.leaves ++ b.leaves

def Test.allSubtests : Test n → List (Test n)
  | .leaf f => [.leaf f]
  | .negative a => .negative a :: a.allSubtests
  | .both a b => .both a b :: (a.allSubtests ++ b.allSubtests)
  | .yesterday a => .yesterday a :: a.allSubtests
  | .since a b => .since a b :: (a.allSubtests ++ b.allSubtests)

theorem Test.self_mem_allSubtests (t : Test n) : t ∈ t.allSubtests := by
  cases t <;> simp [Test.allSubtests]

theorem Test.subtests_closed_neg {a : Test n} {x : Test n} (h : x ∈ a.allSubtests) :
    x ∈ (Test.negative a).allSubtests := List.mem_cons_of_mem _ h

theorem Test.subtests_closed_both_left {a b x : Test n} (h : x ∈ a.allSubtests) :
    x ∈ (Test.both a b).allSubtests := List.mem_cons_of_mem _ (List.mem_append_left _ h)

theorem Test.subtests_closed_both_right {a b x : Test n} (h : x ∈ b.allSubtests) :
    x ∈ (Test.both a b).allSubtests := List.mem_cons_of_mem _ (List.mem_append_right _ h)

theorem Test.subtests_closed_yesterday {a x : Test n} (h : x ∈ a.allSubtests) :
    x ∈ (Test.yesterday a).allSubtests := List.mem_cons_of_mem _ h

theorem Test.subtests_closed_since_left {a b x : Test n} (h : x ∈ a.allSubtests) :
    x ∈ (Test.since a b).allSubtests := List.mem_cons_of_mem _ (List.mem_append_left _ h)

theorem Test.subtests_closed_since_right {a b x : Test n} (h : x ∈ b.allSubtests) :
    x ∈ (Test.since a b).allSubtests := List.mem_cons_of_mem _ (List.mem_append_right _ h)

end ATLstarPast.HistoryTests

namespace ATLstarPast.TruthAndOrigComplete
open Expr Calculus BooleanReasoning TemporalDerivations OneStep
open LinearCompleteness CanonicalTypes CanonicalStrategy Effectivity
open OriginAndPastState QueueProgress RelativeLayering QueueConfig HistoryTree HistoryTests
universe u

/-! ### Helper utilities on formulas, tests, and games -/

section Helpers
variable {n : Nat}
local notation "F" => Formula n

def exprSize : F → Nat
  | .atom _ => 1
  | .bot => 1
  | .neg a => exprSize a + 1
  | .conj a b => exprSize a + exprSize b + 1
  | .nextTime a => exprSize a + 1
  | .untilF a b => exprSize a + exprSize b + 1
  | .previous a => exprSize a + 1
  | .since a b => exprSize a + exprSize b + 1
  | .can _ a => exprSize a + 1

def andList : List F → F
  | [] => top
  | f :: fs => conj f (andList fs)

theorem eval_andList (v : F → Prop) (fs : List F) :
    eval v (andList fs) ↔ ∀ f ∈ fs, eval v f := by
  induction fs with
  | nil => simp [andList, eval_top]
  | cons f fs ih =>
    simp only [andList, eval_conj, List.mem_cons, forall_eq_or_imp, ih]

theorem holds_andList (game : Game.{u} n) (fs : List F) (w : game.Path) (k : Nat) :
    game.Holds (andList fs) w k ↔ ∀ f ∈ fs, game.Holds f w k := by
  induction fs with
  | nil =>
    simp [andList, Expr.top, Game.Holds, Game.HoldsWith]
  | cons f fs ih =>
    simp only [andList, Game.Holds, Game.HoldsWith, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ => ih

theorem holds_orList (game : Game.{u} n) (fs : List F) (w : game.Path) (k : Nat) :
    game.Holds (orList fs) w k ↔ ∃ f ∈ fs, game.Holds f w k := by
  induction fs with
  | nil =>
    simp [orList, Game.Holds, Game.HoldsWith]
  | cons f fs ih =>
    cases fs with
    | nil =>
      simp [orList]
    | cons g gs =>
      change (¬ (¬ game.Holds f w k ∧ ¬ game.Holds (orList (g :: gs)) w k)) ↔
        ∃ h ∈ f :: g :: gs, game.Holds h w k
      constructor
      · intro h
        by_cases hf : game.Holds f w k
        · exact ⟨f, List.mem_cons_self, hf⟩
        · have hrest : game.Holds (orList (g :: gs)) w k := Classical.byContradiction fun hnr => h ⟨hf, hnr⟩
          obtain ⟨x, hx, hxv⟩ := ih.mp hrest
          exact ⟨x, List.mem_cons_of_mem _ hx, hxv⟩
      · rintro ⟨x, hx, hxv⟩ ⟨hf, hnr⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hf hxv
        · exact hnr (ih.mpr ⟨x, hx', hxv⟩)

/-- Every pure-linear Streett pair formula `GF p → GF q` as an `ATL*` formula. -/
def streettPairFormula (pq : Test n × Test n) : F :=
  imp (always (eventually pq.1.state.val)) (always (eventually pq.2.state.val))

/-- Conjunction of Streett pair formulas `⋀ (GF p → GF q)`. -/
def streettTail (pairs : List (Test n × Test n)) : F :=
  andList (pairs.map streettPairFormula)

theorem linear_streettPair (p q : F) (hp : Linear p) (hq : Linear q) :
    Linear (imp (always (eventually p)) (always (eventually q))) :=
  linearImp (linearAlways (linearEventually hp)) (linearAlways (linearEventually hq))

theorem shift_inv_GF (p : F) :
    Proves (iffF (nextTime (always (eventually p))) (always (eventually p))) := by
  have hLin : Linear (iffF (nextTime (always (eventually (.atom 0))))
      (always (eventually (.atom 0))) : F) :=
    linearIff (.next (linearAlways (linearEventually (.atom 0))))
      (linearAlways (linearEventually (.atom 0)))
  have hValid : ∀ (w : LinearWords.Word) (k : Nat),
      LinearWords.holds w (iffF (nextTime (always (eventually (.atom 0))))
        (always (eventually (.atom 0))) : F) k := by
    intro w k
    simp only [holds_iffF, holds_always, holds_eventually, LinearWords.holds]
    constructor
    · intro h j hj
      by_cases hEq : j = k
      · obtain ⟨t, ht, hpt⟩ := h (k + 1) (Nat.le_refl _)
        exact ⟨t, by omega, hpt⟩
      · exact h j (by omega)
    · intro h j hj
      exact h j (by omega)
  simpa [Expr.subst, iffF, always, eventually, imp, neg, top] using
    proves_subst_of_word_valid hLin hValid (fun _ => p)

theorem shift_inv_streettPair (pq : Test n × Test n) :
    Proves (iffF (nextTime (streettPairFormula pq)) (streettPairFormula pq)) := by
  have hp := shift_inv_GF pq.1.state.val
  have hq := shift_inv_GF pq.2.state.val
  have hImpX : Proves (iffF (nextTime (imp (always (eventually pq.1.state.val))
      (always (eventually pq.2.state.val))))
      (imp (nextTime (always (eventually pq.1.state.val)))
           (nextTime (always (eventually pq.2.state.val))))) := by
    have hLin : Linear (iffF (nextTime (imp (.atom 0) (.atom 1)))
        (imp (nextTime (.atom 0)) (nextTime (.atom 1))) : F) :=
      linearIff (.next (linearImp (.atom 0) (.atom 1))) (linearImp (.next (.atom 0)) (.next (.atom 1)))
    have hValid : ∀ (w : LinearWords.Word) (k : Nat),
        LinearWords.holds w (iffF (nextTime (imp (.atom 0) (.atom 1)))
          (imp (nextTime (.atom 0)) (nextTime (.atom 1))) : F) k := by
      intro w k; simp [LinearWords.holds]
    simpa [Expr.subst, iffF, imp, neg] using
      proves_subst_of_word_valid hLin hValid (fun i => if i = 0 then always (eventually pq.1.state.val)
        else always (eventually pq.2.state.val))
  have hSub : Proves (iffF (imp (nextTime (always (eventually pq.1.state.val)))
      (nextTime (always (eventually pq.2.state.val))))
      (imp (always (eventually pq.1.state.val)) (always (eventually pq.2.state.val)))) :=
    fromTwo hp hq (by simp; grind)
  exact iff_trans hImpX hSub

theorem shift_inv_streettTail (pairs : List (Test n × Test n)) :
    Proves (iffF (nextTime (streettTail pairs)) (streettTail pairs)) := by
  induction pairs with
  | nil =>
    have hLin : Linear (iffF (nextTime (top : F)) (top : F)) :=
      linearIff (.next linearTop) linearTop
    simpa [streettTail, andList, Expr.subst, iffF, top, neg] using
      proves_subst_of_word_valid hLin (fun w k => by simp [LinearWords.holds]) (fun _ => bot)
  | cons pq rest ih =>
    have hHead := shift_inv_streettPair pq
    have hConjX : Proves (iffF (nextTime (conj (streettPairFormula pq) (streettTail rest)))
        (conj (nextTime (streettPairFormula pq)) (nextTime (streettTail rest)))) := by
      have hLin : Linear (iffF (nextTime (conj (.atom 0) (.atom 1)))
          (conj (nextTime (.atom 0)) (nextTime (.atom 1))) : F) :=
        linearIff (.next (.conj (.atom 0) (.atom 1))) (.conj (.next (.atom 0)) (.next (.atom 1)))
      simpa [Expr.subst, iffF, imp, neg] using
        proves_subst_of_word_valid hLin (fun w k => by simp [LinearWords.holds])
          (fun i => if i = 0 then streettPairFormula pq else streettTail rest)
    have hComb : Proves (iffF (conj (nextTime (streettPairFormula pq)) (nextTime (streettTail rest)))
        (conj (streettPairFormula pq) (streettTail rest))) :=
      fromTwo hHead ih (by simp; grind)
    exact iff_trans hConjX hComb

theorem streettTail_implies_mem {pairs : List (Test n × Test n)} {pq : Test n × Test n}
    (hMem : pq ∈ pairs) :
    Proves (imp (streettTail pairs) (streettPairFormula pq)) := by
  apply tautology
  intro v
  rw [eval_imp, streettTail, eval_andList]
  intro hAll
  exact hAll _ (List.mem_map.mpr ⟨pq, hMem, rfl⟩)

theorem holds_always_eventually_iff (game : Game.{u} n) (f : F) (w : game.Path) (start : Nat) :
    game.Holds (always (eventually f)) w start ↔ InfinitelyOften (fun t => game.Holds f w t) := by
  simp only [Expr.always, Expr.eventually, Expr.neg, Expr.top, Game.Holds, Game.HoldsWith, InfinitelyOften]
  constructor
  · intro h k
    by_cases hle : start ≤ k
    · have hk : ¬ ¬ ∃ t, k ≤ t ∧ game.Holds f w t ∧ ∀ j, k ≤ j → j < t → ¬ False := by
        intro hNo
        exact h ⟨k, hle, hNo, fun _ _ _ => not_false⟩
      obtain ⟨t, ht, hft, _⟩ := Classical.not_not.mp hk
      exact ⟨t, ht, hft⟩
    · have hk : ¬ ¬ ∃ t, start ≤ t ∧ game.Holds f w t ∧ ∀ j, start ≤ j → j < t → ¬ False := by
        intro hNo
        exact h ⟨start, Nat.le_refl _, hNo, fun _ _ _ => not_false⟩
      obtain ⟨t, ht, hft, _⟩ := Classical.not_not.mp hk
      exact ⟨t, by omega, hft⟩
  · rintro h ⟨t, ht, hNo, _⟩
    obtain ⟨m, hm, hfm⟩ := h t
    exact hNo ⟨m, hm, hfm, fun _ _ _ => not_false⟩

theorem holds_streettTail_iff (game : Game.{u} n) (pairs : List (Test n × Test n))
    (w : game.Path) (start : Nat) :
    game.Holds (streettTail pairs) w start ↔
      ∀ pq ∈ pairs, InfinitelyOften (fun t => game.Holds pq.1.state.val w t) →
        InfinitelyOften (fun t => game.Holds pq.2.state.val w t) := by
  rw [streettTail, holds_andList]
  constructor
  · intro h pq hpq hpInf
    have hPair := h _ (List.mem_map.mpr ⟨pq, hpq, rfl⟩)
    simp only [streettPairFormula, Expr.imp, Expr.neg, Game.Holds, Game.HoldsWith] at hPair
    have hpGF := (holds_always_eventually_iff game pq.1.state.val w start).mpr hpInf
    have hqGF : game.Holds (always (eventually pq.2.state.val)) w start :=
      Classical.byContradiction fun hnq => hPair ⟨hpGF, hnq⟩
    exact (holds_always_eventually_iff game pq.2.state.val w start).mp hqGF
  · intro h f hf
    obtain ⟨pq, hpq, rfl⟩ := List.mem_map.mp hf
    simp only [streettPairFormula, Expr.imp, Expr.neg, Game.Holds, Game.HoldsWith]
    rintro ⟨hpGF, hnqGF⟩
    have hpInf := (holds_always_eventually_iff game pq.1.state.val w start).mp hpGF
    exact hnqGF ((holds_always_eventually_iff game pq.2.state.val w start).mpr (h pq hpq hpInf))

/-- Every strategy in any concurrent game has at least one outcome path from `(word, start)`. -/
private noncomputable def outcomeSeq (game : Game.{u} n) (σ : game.Strategy)
    (st0 : game.State) : Nat → List game.State × game.State
  | 0 => ([], st0)
  | d + 1 =>
    let p := outcomeSeq game σ st0 d
    (p.1 ++ [p.2], game.outcome p.2 (σ p.1 p.2))

theorem Game.exists_outcome (game : Game.{u} n) (word : game.Path) (start : Nat)
    (C : Coalition n) (σ : game.Strategy) :
    ∃ v : game.Path, game.Outcome word start C σ v := by
  let seq := outcomeSeq game σ (word.val start)
  let vWord (t : Nat) : game.State :=
    if t < start then word.val t else (seq (t - start)).2
  have hHist : ∀ d, (seq d).1 = game.earlier vWord start (start + d) := by
    intro d
    induction d with
    | zero =>
      simp only [seq, outcomeSeq, Game.earlier]
      rw [show start + 0 - start = 0 by omega]; rfl
    | succ d ih =>
      have h1 : (seq (d + 1)).1 = (seq d).1 ++ [(seq d).2] := rfl
      rw [h1, ih]
      unfold Game.earlier
      rw [show start + d - start = d by omega, show start + (d + 1) - start = d + 1 by omega]
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [List.length_append, List.length_map, List.length_finRange, List.length_singleton] at hk1
        by_cases hlt : k < d
        · simp [List.getElem_append_left, hlt]
        · have hEq : k = d := by omega
          subst hEq
          simp [vWord, show ¬ start + k < start by omega]
  have hValid : ∀ t, game.Successor (vWord t) (vWord (t + 1)) := by
    intro t
    by_cases h1 : t + 1 < start
    · have h0 : t < start := by omega
      simpa [vWord, h0, h1] using word.property t
    · by_cases h0 : t < start
      · have hEq : t + 1 = start := by omega
        have hSub : t + 1 - start = 0 := by omega
        simp only [vWord, h0, h1, ↓reduceIte, hSub, seq, outcomeSeq]
        exact hEq ▸ word.property t
      · have hSub : t + 1 - start = (t - start) + 1 := by omega
        simp only [vWord, h0, h1, ↓reduceIte, hSub]
        exact ⟨σ (seq (t - start)).1 (seq (t - start)).2, rfl⟩
  let v : game.Path := ⟨vWord, hValid⟩
  refine ⟨v, ?_, ?_⟩
  · intro i hi
    by_cases hlt : i < start
    · simp [v, vWord, hlt]
    · have hEq : i = start := by omega
      subst hEq; simp [v, vWord, seq, outcomeSeq]
  · intro k hk
    have hnot0 : ¬ k < start := by omega
    have hnot1 : ¬ k + 1 < start := by omega
    have hSub : k + 1 - start = (k - start) + 1 := by omega
    have hEar : game.earlier v.val start k = (seq (k - start)).1 := by
      have := hHist (k - start)
      simpa [v, show start + (k - start) = k by omega] using this.symm
    have hSt : v.val k = (seq (k - start)).2 := by simp [v, vWord, hnot0]
    have hSt1 : v.val (k + 1) = (seq ((k - start) + 1)).2 := by simp [v, vWord, hnot1, hSub]
    refine ⟨σ (game.earlier v.val start k) (v.val k), fun _ _ => rfl, ?_⟩
    rw [hEar, hSt, hSt1]
    rfl

theorem Game.outcome_empty_of_sameHistory (game : Game.{u} n) (word v : game.Path) (start : Nat)
    (σ : game.Strategy) (hSame : game.SameHistory v word start) :
    game.Outcome word start (0 : Coalition n) σ v := by
  refine ⟨hSame, fun k _ => ?_⟩
  obtain ⟨move, hMove⟩ := v.property k
  refine ⟨move, fun a ha => ?_, hMove⟩
  simp at ha

/-- Any consistent state formula `f` implies that `EF f` is consistent with `¬b`.
    Wait: we also need `grandCan` as a clean theorem! -/
theorem grandCan_iff (a : F) : Proves (iffF (can (Effectivity.grand n) a) (somePath a)) := by
  have hEqG : Effectivity.grand n = Calculus.grand n := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [Effectivity.grand, Calculus.grand, hi]
  rw [hEqG]
  let r := zeroPremise (iffF (can (Calculus.grand n) (.atom (.path 0))) (somePath (.atom (.path 0))))
  have hMem : r ∈ rules n := by
    simp [rules, grandCan, r]
  exact Derivable.infer r hMem noStateHoles (pathImage [a]) (by simp [r, zeroPremise, somePath])

theorem neg_grandCan_iff (a : F) :
    Proves (iffF (neg (can (Effectivity.grand n) a)) (can (0 : Coalition n) (neg a))) :=
  fromOne (grandCan_iff a) (by simp [somePath, allPaths]; grind)

theorem op_extract_imp (pol : Polarity) (coal : Coalition n) (chi : Formula.State n) {a b : F}
    (h : Proves (imp chi.val (iffF a b))) :
    Proves (imp chi.val (iffF (op pol coal a) (op pol coal b))) := by
  have h1 : Proves (imp (conj chi.val a) b) := fromOne h (by simp; grind)
  have h2 : Proves (imp (conj chi.val b) a) := fromOne h (by simp; grind)
  have m1 : Proves (imp (op pol coal (conj chi.val a)) (op pol coal b)) := mapOp pol coal h1
  have m2 : Proves (imp (op pol coal (conj chi.val b)) (op pol coal a)) := mapOp pol coal h2
  have e1 := extractStateOp pol coal chi a
  have e2 := extractStateOp pol coal chi b
  have p1 : Proves (imp (conj chi.val (op pol coal a)) (op pol coal b)) :=
    fromTwo m1 e1 (by simp; grind)
  have p2 : Proves (imp (conj chi.val (op pol coal b)) (op pol coal a)) :=
    fromTwo m2 e2 (by simp; grind)
  exact fromTwo p1 p2 (by simp; grind)

theorem assignment1 {a p : F} (hCons : Consistent a) (hp : Proves p) :
    ∃ v, eval v a ∧ eval v p := by
  obtain ⟨v, hva, hRules⟩ := assignment hCons [p] (by simpa using hp)
  exact ⟨v, hva, hRules _ List.mem_cons_self⟩

theorem member_of_proves_imp {base : List F} {t a b : F} (ht : t ∈ cubes base)
    (hCons : Consistent t) (hb : b ∈ base) (ha : Member t a) (hImp : Proves (imp a b)) :
    Member t b := by
  obtain ⟨v, htv, hRules⟩ := assignment hCons [imp a b] (by simpa using hImp)
  have hbv : eval v b := (eval_imp ..).mp (hRules _ List.mem_cons_self) (ha v htv)
  exact (decides ht hb v htv).mpr hbv

theorem member_neg_iff {base : List F} {t a : F} (ht : t ∈ cubes base)
    (hCons : Consistent t) (ha : a ∈ base) :
    Member t (neg a) ↔ ¬ Member t a := by
  obtain ⟨v, htv, _⟩ := assignment hCons [] (by simp)
  constructor
  · intro hna hma
    exact (eval_neg ..).mp (hna v htv) (hma v htv)
  · intro hna
    have hnv : ¬ eval v a := fun hva => hna ((decides ht ha v htv).mpr hva)
    intro w htw
    rw [eval_neg]
    intro hwa
    exact hnv ((decides ht ha v htv).mp ((decides ht ha w htw).mpr hwa))

theorem member_conj_iff {base : List F} {t a b : F} (ht : t ∈ cubes base)
    (hCons : Consistent t) (ha : a ∈ base) (hb : b ∈ base) :
    Member t (conj a b) ↔ Member t a ∧ Member t b := by
  constructor
  · intro h
    exact ⟨fun v hv => ((eval_conj ..).mp (h v hv)).1, fun v hv => ((eval_conj ..).mp (h v hv)).2⟩
  · rintro ⟨hma, hmb⟩ v hv
    exact (eval_conj ..).mpr ⟨hma v hv, hmb v hv⟩

theorem member_orList_exists {base : List F} {t : F} {fs : List F}
    (ht : t ∈ cubes base) (hCons : Consistent t)
    (hSub : ∀ f ∈ fs, f ∈ base) (hMem : Member t (orList fs)) :
    ∃ f ∈ fs, Member t f := by
  obtain ⟨v, htv, _⟩ := assignment hCons [] (by simp)
  obtain ⟨f, hf, hfv⟩ := (eval_orList v fs).mp (hMem v htv)
  exact ⟨f, hf, (decides ht (hSub f hf) v htv).mpr hfv⟩

end Helpers

/-! ### Section 6 Automaton Interface (`LinearFutureTarget`, `AutomatonPackage`, `AutomatonProvider`) -/

/-- A pure-future linear path formula parameterized by a nonempty finite list of state-formula inputs. -/
structure LinearFutureTarget (n : Nat) where
  inputs : List (Formula.State n)
  inputs_nonempty : inputs ≠ []
  pattern : Formula n
  isFuture : PastMonitor.Future pattern
  atoms_bound : ∀ p ∈ LinearWords.atoms pattern, p < inputs.length

def LinearFutureTarget.targetFormula {n : Nat} (T : LinearFutureTarget n) : Formula n :=
  T.pattern.subst (fun i => (T.inputs.getD i ⟨.bot, rfl⟩).val)

/-- Section 6 automaton & order-monitor data for a single pure-future linear target `T`. -/
structure AutomatonPackage (n : Nat) (T : LinearFutureTarget n) where
  numRanks : Nat
  numRanks_pos : 0 < numRanks
  Psi : Fin numRanks → Formula n
  initRank : Fin numRanks → Test n
  dStep : Fin numRanks → Fin numRanks → Test n
  dDrop : Fin numRanks → Test n
  posStreett : Fin numRanks → List (Test n × Test n)
  negStreett : Fin numRanks → List (Test n × Test n)
  posStreett_nonempty : ∀ r, posStreett r ≠ []
  negStreett_nonempty : ∀ r, negStreett r ≠ []
  initRank_leaves : ∀ r, ∀ f ∈ (initRank r).leaves, f ∈ T.inputs
  dStep_leaves : ∀ r s, ∀ f ∈ (dStep r s).leaves, f ∈ T.inputs
  dDrop_leaves : ∀ r, ∀ f ∈ (dDrop r).leaves, f ∈ T.inputs
  posStreett_leaves : ∀ r pq, pq ∈ posStreett r →
    (∀ f ∈ pq.1.leaves, f ∈ T.inputs) ∧ (∀ f ∈ pq.2.leaves, f ∈ T.inputs)
  negStreett_leaves : ∀ r pq, pq ∈ negStreett r →
    (∀ f ∈ pq.1.leaves, f ∈ T.inputs) ∧ (∀ f ∈ pq.2.leaves, f ∈ T.inputs)
  initRank_cover :
    Proves (orList ((List.finRange numRanks).map fun r => (initRank r).state.val))
  initRank_equiv : ∀ r,
    Proves (imp (initRank r).state.val (iffF (Psi r) T.targetFormula))
  dStep_only_le : ∀ r s, r.val < s.val → Proves (neg (dStep r s).state.val)
  dStep_cover : ∀ r,
    Proves (orList ((List.finRange numRanks).map fun s => (dStep r s).state.val))
  dStep_residual : ∀ r s,
    Proves (imp (dStep r s).state.val (iffF (Psi r) (nextTime (Psi s))))
  dDrop_iff : ∀ r,
    Proves (iffF (dDrop r).state.val
      (orList (((List.finRange numRanks).filter fun s => decide (s.val < r.val)).map
        fun s => (dStep r s).state.val)))
  pos_tail_equiv : ∀ r,
    Proves (imp (always (neg (dDrop r).state.val)) (iffF (Psi r) (streettTail (posStreett r))))
  neg_tail_equiv : ∀ r,
    Proves (imp (always (neg (dDrop r).state.val)) (iffF (neg (Psi r)) (streettTail (negStreett r))))

/-- A provider constructing an `AutomatonPackage` for every pure-future linear target.
    Instantiated unconditionally in `AperiodicAutomata.lean` (Appendix A + Section 6). -/
abbrev AutomatonProvider (n : Nat) := (T : LinearFutureTarget n) → AutomatonPackage n T

namespace AutomatonPackage
variable {n : Nat} {T : LinearFutureTarget n} (pkg : AutomatonPackage n T)
local notation "F" => Formula n

/-- All `HistoryTests.Test` objects mentioned in `pkg` (so their subtests can be placed in `base`). -/
def allTests : List (Test n) :=
  (List.finRange pkg.numRanks).flatMap fun r =>
    pkg.initRank r :: pkg.dDrop r ::
      ((List.finRange pkg.numRanks).map fun s => pkg.dStep r s) ++
      (pkg.posStreett r).flatMap (fun pq => [pq.1, pq.2]) ++
      (pkg.negStreett r).flatMap (fun pq => [pq.1, pq.2])

theorem not_dDrop_implies_dStep_self (r : Fin pkg.numRanks) :
    Proves (imp (neg (pkg.dDrop r).state.val) (pkg.dStep r r).state.val) := by
  let gtList := (List.finRange pkg.numRanks).filter fun s => decide (r.val < s.val)
  let premises : List F :=
    orList ((List.finRange pkg.numRanks).map fun s => (pkg.dStep r s).state.val) ::
    iffF (pkg.dDrop r).state.val
      (orList (((List.finRange pkg.numRanks).filter fun s => decide (s.val < r.val)).map
        fun s => (pkg.dStep r s).state.val)) ::
    gtList.map fun s => neg (pkg.dStep r s).state.val
  apply consequence premises
  · intro f hf
    simp only [premises, List.mem_cons] at hf
    rcases hf with rfl | rfl | hgt
    · exact pkg.dStep_cover r
    · exact pkg.dDrop_iff r
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hgt
      have hlt : r.val < s.val := of_decide_eq_true (List.mem_filter.mp hs).2
      exact pkg.dStep_only_le r s hlt
  · intro v env
    simp only [premises, List.forall_mem_cons, eval_imp, eval_neg, eval_iffF] at env ⊢
    obtain ⟨hCov, hDropIff, hGt⟩ := env
    intro hNotDrop
    obtain ⟨f, hf, hfv⟩ := (eval_orList v _).mp hCov
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf
    by_cases hlt : s.val < r.val
    · exfalso
      apply hNotDrop
      apply hDropIff.mpr
      apply (eval_orList v _).mpr
      refine ⟨(pkg.dStep r s).state.val, ?_, hfv⟩
      exact List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨List.mem_finRange s, decide_eq_true hlt⟩, rfl⟩
    · by_cases hgt' : r.val < s.val
      · exfalso
        have hNeg := hGt (neg (pkg.dStep r s).state.val)
          (List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨List.mem_finRange s, decide_eq_true hgt'⟩, rfl⟩)
        exact (eval_neg ..).mp hNeg hfv
      · have hEq : s = r := Fin.ext (by omega)
        exact hEq ▸ hfv

/-- Signed target formula `Ψ_r` (positive) or `¬Ψ_r` (negative). -/
def signedPsi (isNeg : Bool) (r : Fin pkg.numRanks) : F :=
  if isNeg then neg (pkg.Psi r) else pkg.Psi r

def signedStreett (isNeg : Bool) (r : Fin pkg.numRanks) : List (Test n × Test n) :=
  if isNeg then pkg.negStreett r else pkg.posStreett r

theorem signedStreett_nonempty (isNeg : Bool) (r : Fin pkg.numRanks) :
    pkg.signedStreett isNeg r ≠ [] := by
  cases isNeg
  · exact pkg.posStreett_nonempty r
  · exact pkg.negStreett_nonempty r

theorem signed_dStep_residual (isNeg : Bool) (r s : Fin pkg.numRanks) :
    Proves (imp (pkg.dStep r s).state.val
      (iffF (pkg.signedPsi isNeg r) (nextTime (pkg.signedPsi isNeg s)))) := by
  cases isNeg
  · exact pkg.dStep_residual r s
  · simp only [signedPsi, ↓reduceIte]
    have hXNeg : Proves (iffF (nextTime (neg (pkg.Psi s))) (neg (nextTime (pkg.Psi s)))) := by
      have hLin : Linear (iffF (nextTime (neg (.atom 0))) (neg (nextTime (.atom 0))) : F) :=
        linearIff (.next (.neg (.atom 0))) (.neg (.next (.atom 0)))
      simpa [Expr.subst, iffF, imp, neg] using
        proves_subst_of_word_valid hLin (fun w k => by simp [LinearWords.holds]) (fun _ => pkg.Psi s)
    exact fromTwo (pkg.dStep_residual r s) hXNeg (by simp; grind)

theorem signed_tail_equiv (isNeg : Bool) (r : Fin pkg.numRanks) :
    Proves (imp (always (neg (pkg.dDrop r).state.val))
      (iffF (pkg.signedPsi isNeg r) (streettTail (pkg.signedStreett isNeg r)))) := by
  cases isNeg
  · exact pkg.pos_tail_equiv r
  · exact pkg.neg_tail_equiv r

/-- Lemma 6.2 Equation (6.3): one-step residual law `W_r ∧ d_{rs} → P_M W_s`. -/
theorem request_step (pol : Polarity) (coal : Coalition n) (isNeg : Bool)
    (r s : Fin pkg.numRanks) :
    Proves (imp (conj (op pol coal (pkg.signedPsi isNeg r)) (pkg.dStep r s).state.val)
      (op pol coal (nextTime (op pol coal (pkg.signedPsi isNeg s))))) := by
  have hRes := pkg.signed_dStep_residual isNeg r s
  have hImp : Proves (imp (conj (pkg.dStep r s).state.val (pkg.signedPsi isNeg r))
      (nextTime (pkg.signedPsi isNeg s))) := fromOne hRes (by simp; grind)
  have hOp : Proves (imp (op pol coal (conj (pkg.dStep r s).state.val (pkg.signedPsi isNeg r)))
      (op pol coal (nextTime (pkg.signedPsi isNeg s)))) := mapOp pol coal hImp
  have hExt := extractStateOp pol coal (pkg.dStep r s).state (pkg.signedPsi isNeg r)
  have hComp := nextComposeOp pol coal (pkg.signedPsi isNeg s)
  have h1 : Proves (imp (conj (pkg.dStep r s).state.val (op pol coal (pkg.signedPsi isNeg r)))
      (op pol coal (nextTime (pkg.signedPsi isNeg s)))) :=
    fromTwo hOp hExt (by simp; grind)
  exact fromTwo h1 hComp (by simp; grind)

/-- Lemma 6.2 Equation (6.4): conditional progress law via rule `(R)` and tail replacement. -/
theorem request_progress (pol : Polarity) (coal : Coalition n) (isNeg : Bool)
    (r : Fin pkg.numRanks) :
    let W : Formula.State n := ⟨op pol coal (pkg.signedPsi isNeg r), op_isState pol coal _⟩
    let d : Formula.State n := (pkg.dDrop r).state
    let Pi := streettTail (pkg.signedStreett isNeg r)
    Proves (imp W.val (op pol coal (persist (conj W.val (neg d.val)) (conj W.val d.val) Pi))) := by
  intro W d Pi
  have hStable : Proves (imp (neg d.val)
      (iffF (pkg.signedPsi isNeg r) (nextTime (pkg.signedPsi isNeg r)))) :=
    imp_trans (pkg.not_dDrop_implies_dStep_self r) (pkg.signed_dStep_residual isNeg r r)
  have hRuleR := ruleR pol coal d (pkg.signedPsi isNeg r) hStable
  have hGDrop : Proves (imp (always (conj W.val (neg d.val))) (always (neg d.val))) :=
    mapG (tautology _ (by simp))
  have hTail : Proves (imp (conj (always (conj W.val (neg d.val))) (pkg.signedPsi isNeg r))
      (conj (always (conj W.val (neg d.val))) Pi)) :=
    fromTwo hGDrop (pkg.signed_tail_equiv isNeg r) (by simp; grind)
  have hPers : Proves (imp (persist (conj W.val (neg d.val)) (conj W.val d.val) (pkg.signedPsi isNeg r))
      (persist (conj W.val (neg d.val)) (conj W.val d.val) Pi)) :=
    fromOne hTail (by simp [persist]; grind)
  exact imp_trans hRuleR (mapOp pol coal hPers)

/-- Turn `(pol, coal, isNeg, r)` into a `QueueConfig.RequestSpec n`. -/
def toRequestSpec (pol : Polarity) (coal : Coalition n)
    (proper : pol = .dual → coal ≠ Effectivity.grand n)
    (isNeg : Bool) (r : Fin pkg.numRanks) : RequestSpec n where
  pol := pol
  coal := coal
  proper := proper
  W := ⟨op pol coal (pkg.signedPsi isNeg r), op_isState pol coal _⟩
  d := (pkg.dDrop r).state
  Pi := streettTail (pkg.signedStreett isNeg r)
  streett := (pkg.signedStreett isNeg r).map fun pq => (pq.1.state, pq.2.state)
  streett_nonempty := by
    intro hNil
    exact pkg.signedStreett_nonempty isNeg r (List.map_eq_nil_iff.mp hNil)
  shift := shift_inv_streettTail (pkg.signedStreett isNeg r)
  progress := pkg.request_progress pol coal isNeg r
  streett_valid := by
    intro pq hpq
    obtain ⟨raw, hRaw, rfl⟩ := List.mem_map.mp hpq
    exact streettTail_implies_mem hRaw

end AutomatonPackage

/-! ### Decomposing original-language formulas into `LinearFutureTarget` and state subformulas -/

section Subformulas
variable {n : Nat}
local notation "F" => Formula n

def shiftAtoms (offset : Nat) : F → F
  | .atom p => .atom (p + offset)
  | .bot => .bot
  | .neg a => .neg (shiftAtoms offset a)
  | .conj a b => .conj (shiftAtoms offset a) (shiftAtoms offset b)
  | .nextTime a => .nextTime (shiftAtoms offset a)
  | .untilF a b => .untilF (shiftAtoms offset a) (shiftAtoms offset b)
  | .previous a => .previous (shiftAtoms offset a)
  | .since a b => .since (shiftAtoms offset a) (shiftAtoms offset b)
  | .can C a => .can C (shiftAtoms offset a)

def formulaAtoms : F → List Nat
  | .atom p => [p]
  | .bot => []
  | .neg a => formulaAtoms a
  | .conj a b => formulaAtoms a ++ formulaAtoms b
  | .nextTime a => formulaAtoms a
  | .untilF a b => formulaAtoms a ++ formulaAtoms b
  | .previous a => formulaAtoms a
  | .since a b => formulaAtoms a ++ formulaAtoms b
  | .can _ a => formulaAtoms a

theorem shiftAtoms_future (offset : Nat) {f : F} (hf : PastMonitor.Future f) :
    PastMonitor.Future (shiftAtoms offset f) := by
  induction hf with
  | atom p => exact .atom (p + offset)
  | bot => exact .bot
  | neg _ ih => exact .neg ih
  | conj _ _ ih1 ih2 => exact .conj ih1 ih2
  | next _ ih => exact .next ih
  | untilCase _ _ ih1 ih2 => exact .untilCase ih1 ih2

theorem subst_shiftAtoms (offset : Nat) (f : F) (img : Nat → F) :
    (shiftAtoms offset f).subst img = f.subst (fun i => img (i + offset)) := by
  induction f with
  | atom p => rfl
  | bot => rfl
  | neg a ih => simp [shiftAtoms, Expr.subst, ih]
  | conj a b iha ihb => simp [shiftAtoms, Expr.subst, iha, ihb]
  | nextTime a ih => simp [shiftAtoms, Expr.subst, ih]
  | untilF a b iha ihb => simp [shiftAtoms, Expr.subst, iha, ihb]
  | previous a ih => simp [shiftAtoms, Expr.subst, ih]
  | since a b iha ihb => simp [shiftAtoms, Expr.subst, iha, ihb]
  | can C a ih => simp [shiftAtoms, Expr.subst, ih]

private theorem shiftAtoms_linearAtoms (g : F) (off : Nat) (x : Nat)
    (hx : x ∈ LinearWords.atoms (shiftAtoms off g)) :
    ∃ y ∈ LinearWords.atoms g, x = y + off := by
  induction g with
  | atom p => simp [shiftAtoms, LinearWords.atoms] at hx; exact ⟨p, by simp [LinearWords.atoms], hx⟩
  | bot => simp [shiftAtoms, LinearWords.atoms] at hx
  | neg g ih | nextTime g ih | previous g ih | can _ g ih => exact ih hx
  | conj g1 g2 ih1 ih2 | untilF g1 g2 ih1 ih2 | since g1 g2 ih1 ih2 =>
    simp only [shiftAtoms, LinearWords.atoms, List.mem_append] at hx ⊢
    rcases hx with h1 | h2
    · obtain ⟨y, hy, rfl⟩ := ih1 h1; exact ⟨y, Or.inl hy, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := ih2 h2; exact ⟨y, Or.inr hy, rfl⟩

/-- Extract a `LinearFutureTarget` from any original-language formula `f` (`f.hasPast = false`).
    Maximal state subformulas become the `inputs`. -/
def extractTarget : (f : F) → f.hasPast = false → LinearFutureTarget n
  | .atom p, _ => ⟨[⟨.atom p, rfl⟩], by simp, .atom 0, .atom 0, by simp [LinearWords.atoms]⟩
  | .bot, _ => ⟨[⟨.bot, rfl⟩], by simp, .atom 0, .atom 0, by simp [LinearWords.atoms]⟩
  | .can C a, _ => ⟨[⟨.can C a, rfl⟩], by simp, .atom 0, .atom 0, by simp [LinearWords.atoms]⟩
  | .previous _, hnp => False.elim (Bool.noConfusion hnp)
  | .since _ _, hnp => False.elim (Bool.noConfusion hnp)
  | .neg a, hnp =>
    if hs : Formula.isState (.neg a) = true then
      ⟨[⟨.neg a, hs⟩], by simp, .atom 0, .atom 0, by simp [LinearWords.atoms]⟩
    else
      let ta := extractTarget a hnp
      ⟨ta.inputs, ta.inputs_nonempty, .neg ta.pattern, .neg ta.isFuture, ta.atoms_bound⟩
  | .nextTime a, hnp =>
    let ta := extractTarget a hnp
    ⟨ta.inputs, ta.inputs_nonempty, .nextTime ta.pattern, .next ta.isFuture, ta.atoms_bound⟩
  | .conj a b, hnp =>
    if hs : Formula.isState (.conj a b) = true then
      ⟨[⟨.conj a b, hs⟩], by simp, .atom 0, .atom 0, by simp [LinearWords.atoms]⟩
    else
      let ta := extractTarget a (Bool.or_eq_false_iff.mp hnp).1
      let tb := extractTarget b (Bool.or_eq_false_iff.mp hnp).2
      ⟨ta.inputs ++ tb.inputs, by simp [ta.inputs_nonempty],
        .conj ta.pattern (shiftAtoms ta.inputs.length tb.pattern),
        .conj ta.isFuture (shiftAtoms_future _ tb.isFuture),
        fun p hp => by
          simp only [LinearWords.atoms, List.mem_append, List.length_append] at hp ⊢
          rcases hp with h1 | h2
          · have := ta.atoms_bound p h1; omega
          · obtain ⟨y, hy, rfl⟩ := shiftAtoms_linearAtoms _ _ p h2
            have := tb.atoms_bound y hy; omega⟩
  | .untilF a b, hnp =>
    let ta := extractTarget a (Bool.or_eq_false_iff.mp hnp).1
    let tb := extractTarget b (Bool.or_eq_false_iff.mp hnp).2
    ⟨ta.inputs ++ tb.inputs, by simp [ta.inputs_nonempty],
      .untilF ta.pattern (shiftAtoms ta.inputs.length tb.pattern),
      .untilCase ta.isFuture (shiftAtoms_future _ tb.isFuture),
      fun p hp => by
        simp only [LinearWords.atoms, List.mem_append, List.length_append] at hp ⊢
        rcases hp with h1 | h2
        · have := ta.atoms_bound p h1; omega
        · obtain ⟨y, hy, rfl⟩ := shiftAtoms_linearAtoms _ _ p h2
          have := tb.atoms_bound y hy; omega⟩

private theorem getD_append_left {α : Type _} (xs ys : List α) (d : α) {i : Nat} (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp [List.getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type _} (xs ys : List α) (d : α) (i : Nat) :
    (xs ++ ys).getD (i + xs.length) d = ys.getD i d := by
  have hge : xs.length ≤ i + xs.length := Nat.le_add_left _ _
  simp [List.getD, List.getElem?_append_right hge, show i + xs.length - xs.length = i by omega]

private theorem shiftAtoms_formulaAtoms (g : F) (off : Nat) (x : Nat)
    (hx : x ∈ formulaAtoms (shiftAtoms off g)) :
    ∃ y ∈ formulaAtoms g, x = y + off := by
  induction g with
  | atom p => simp [shiftAtoms, formulaAtoms] at hx; exact ⟨p, by simp [formulaAtoms], hx⟩
  | bot => simp [shiftAtoms, formulaAtoms] at hx
  | neg g ih | nextTime g ih | previous g ih | can _ g ih => exact ih hx
  | conj g1 g2 ih1 ih2 | untilF g1 g2 ih1 ih2 | since g1 g2 ih1 ih2 =>
    simp only [shiftAtoms, formulaAtoms, List.mem_append] at hx ⊢
    rcases hx with h1 | h2
    · obtain ⟨y, hy, rfl⟩ := ih1 h1; exact ⟨y, Or.inl hy, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := ih2 h2; exact ⟨y, Or.inr hy, rfl⟩

theorem extractTarget_bound (f : F) (hnp : f.hasPast = false) :
    ∀ p, p ∈ formulaAtoms (extractTarget f hnp).pattern → p < (extractTarget f hnp).inputs.length := by
  induction f with
  | atom p => intro q hq; simp [extractTarget, formulaAtoms] at hq ⊢; omega
  | bot => intro q hq; simp [extractTarget, formulaAtoms] at hq ⊢; omega
  | can C a _ => intro q hq; simp [extractTarget, formulaAtoms] at hq ⊢; omega
  | previous _ => cases hnp
  | since _ _ => cases hnp
  | neg a iha =>
    intro q hq
    by_cases hs : Formula.isState (neg a) = true
    · simp only [extractTarget, hs, ↓reduceDIte, formulaAtoms, List.mem_singleton, List.length_singleton] at hq ⊢
      omega
    · simp only [extractTarget, hs, ↓reduceDIte] at hq ⊢
      exact iha hnp q hq
  | nextTime a iha =>
    intro q hq
    exact iha hnp q hq
  | conj a b iha ihb =>
    intro q hq
    by_cases hs : Formula.isState (conj a b) = true
    · unfold extractTarget at hq ⊢; rw [dif_pos hs] at hq ⊢
      simp [formulaAtoms] at hq ⊢; omega
    · unfold extractTarget at hq ⊢; rw [dif_neg hs] at hq ⊢
      simp only [formulaAtoms, List.mem_append, List.length_append] at hq ⊢
      rcases hq with h1 | h2
      · have := iha (Bool.or_eq_false_iff.mp hnp).1 q h1; omega
      · obtain ⟨y, hy, rfl⟩ := shiftAtoms_formulaAtoms _ _ q h2
        have := ihb (Bool.or_eq_false_iff.mp hnp).2 y hy
        omega
  | untilF a b iha ihb =>
    intro q hq
    simp only [extractTarget, formulaAtoms, List.mem_append, List.length_append] at hq ⊢
    rcases hq with h1 | h2
    · have := iha (Bool.or_eq_false_iff.mp hnp).1 q h1; omega
    · obtain ⟨y, hy, rfl⟩ := shiftAtoms_formulaAtoms _ _ q h2
      have := ihb (Bool.or_eq_false_iff.mp hnp).2 y hy
      omega

private theorem subst_congr_on_atoms {f : F} {img1 img2 : Nat → F}
    (h : ∀ p ∈ formulaAtoms f, img1 p = img2 p) : f.subst img1 = f.subst img2 := by
  induction f with
  | atom p => exact h p (by simp [formulaAtoms])
  | bot => rfl
  | neg a ih => exact congrArg Expr.neg (ih h)
  | nextTime a ih => exact congrArg Expr.nextTime (ih h)
  | previous a ih => exact congrArg Expr.previous (ih h)
  | can C a ih => exact congrArg (Expr.can C) (ih h)
  | conj a b iha ihb =>
    simp only [Expr.subst]
    rw [iha (fun p hp => h p (List.mem_append_left _ hp)), ihb (fun p hp => h p (List.mem_append_right _ hp))]
  | untilF a b iha ihb =>
    simp only [Expr.subst]
    rw [iha (fun p hp => h p (List.mem_append_left _ hp)), ihb (fun p hp => h p (List.mem_append_right _ hp))]
  | since a b iha ihb =>
    simp only [Expr.subst]
    rw [iha (fun p hp => h p (List.mem_append_left _ hp)), ihb (fun p hp => h p (List.mem_append_right _ hp))]

theorem extractTarget_eq (f : F) (hnp : f.hasPast = false) :
    (extractTarget f hnp).targetFormula = f := by
  induction f with
  | atom p => simp [extractTarget, LinearFutureTarget.targetFormula, Expr.subst, List.getD]
  | bot => simp [extractTarget, LinearFutureTarget.targetFormula, Expr.subst, List.getD]
  | can C a _ => simp [extractTarget, LinearFutureTarget.targetFormula, Expr.subst, List.getD]
  | previous _ => cases hnp
  | since _ _ => cases hnp
  | neg a iha =>
    by_cases hs : Formula.isState (neg a) = true
    · simp [extractTarget, hs, LinearFutureTarget.targetFormula, Expr.subst, List.getD]
    · simp only [extractTarget, hs, ↓reduceDIte, LinearFutureTarget.targetFormula, Expr.subst]
      exact congrArg Expr.neg (iha hnp)
  | nextTime a iha =>
    simp only [extractTarget, LinearFutureTarget.targetFormula, Expr.subst]
    exact congrArg Expr.nextTime (iha hnp)
  | conj a b iha ihb =>
    by_cases hs : Formula.isState (conj a b) = true
    · simp [extractTarget, hs, LinearFutureTarget.targetFormula, Expr.subst, List.getD]
    · have hnpA : a.hasPast = false := (Bool.or_eq_false_iff.mp hnp).1
      have hnpB : b.hasPast = false := (Bool.or_eq_false_iff.mp hnp).2
      unfold extractTarget LinearFutureTarget.targetFormula; rw [dif_neg hs]
      simp only [Expr.subst, subst_shiftAtoms]
      have ha1 := iha hnpA
      have hb1 := ihb hnpB
      have hLeft : (extractTarget a hnpA).pattern.subst
          (fun i => (((extractTarget a hnpA).inputs ++ (extractTarget b hnpB).inputs).getD i ⟨.bot, rfl⟩).val) = a := by
        rw [subst_congr_on_atoms (img2 := fun i => ((extractTarget a hnpA).inputs.getD i ⟨.bot, rfl⟩).val)]
        · exact ha1
        · intro p hp
          have hlt := extractTarget_bound a hnpA p hp
          rw [getD_append_left _ _ _ hlt]
      have hRight : (extractTarget b hnpB).pattern.subst
          (fun i => (((extractTarget a hnpA).inputs ++ (extractTarget b hnpB).inputs).getD
            (i + (extractTarget a hnpA).inputs.length) ⟨.bot, rfl⟩).val) = b := by
        rw [subst_congr_on_atoms (img2 := fun i => ((extractTarget b hnpB).inputs.getD i ⟨.bot, rfl⟩).val)]
        · exact hb1
        · intro p _
          rw [getD_append_right]
      rw [hLeft, hRight]
  | untilF a b iha ihb =>
    have hnpA : a.hasPast = false := (Bool.or_eq_false_iff.mp hnp).1
    have hnpB : b.hasPast = false := (Bool.or_eq_false_iff.mp hnp).2
    simp only [extractTarget, LinearFutureTarget.targetFormula, Expr.subst, subst_shiftAtoms]
    have ha1 := iha hnpA
    have hb1 := ihb hnpB
    have hLeft : (extractTarget a hnpA).pattern.subst
        (fun i => (((extractTarget a hnpA).inputs ++ (extractTarget b hnpB).inputs).getD i ⟨.bot, rfl⟩).val) = a := by
      rw [subst_congr_on_atoms (img2 := fun i => ((extractTarget a hnpA).inputs.getD i ⟨.bot, rfl⟩).val)]
      · exact ha1
      · intro p hp
        have hlt := extractTarget_bound a hnpA p hp
        rw [getD_append_left _ _ _ hlt]
    have hRight : (extractTarget b hnpB).pattern.subst
        (fun i => (((extractTarget a hnpA).inputs ++ (extractTarget b hnpB).inputs).getD
          (i + (extractTarget a hnpA).inputs.length) ⟨.bot, rfl⟩).val) = b := by
      rw [subst_congr_on_atoms (img2 := fun i => ((extractTarget b hnpB).inputs.getD i ⟨.bot, rfl⟩).val)]
      · exact hb1
      · intro p _
        rw [getD_append_right]
    rw [hLeft, hRight]

theorem extractTarget_inputs_size (f : F) (hnp : f.hasPast = false) :
    ∀ g ∈ (extractTarget f hnp).inputs, exprSize g.val ≤ exprSize f ∧ g.val.hasPast = false := by
  induction f with
  | atom p => intro g hg; simp [extractTarget] at hg; subst hg; exact ⟨Nat.le_refl _, rfl⟩
  | bot => intro g hg; simp [extractTarget] at hg; subst hg; exact ⟨Nat.le_refl _, rfl⟩
  | can C a _ => intro g hg; simp [extractTarget] at hg; subst hg; exact ⟨Nat.le_refl _, hnp⟩
  | previous _ => cases hnp
  | since _ _ => cases hnp
  | neg a iha =>
    intro g hg
    by_cases hs : Formula.isState (neg a) = true
    · simp [extractTarget, hs] at hg; subst hg; exact ⟨Nat.le_refl _, hnp⟩
    · simp only [extractTarget, hs, ↓reduceDIte] at hg
      have := iha hnp g hg; exact ⟨Nat.le_trans this.1 (by simp [exprSize]), this.2⟩
  | nextTime a iha =>
    intro g hg
    have := iha hnp g hg; exact ⟨Nat.le_trans this.1 (by simp [exprSize]), this.2⟩
  | conj a b iha ihb =>
    intro g hg
    by_cases hs : Formula.isState (conj a b) = true
    · unfold extractTarget at hg; rw [dif_pos hs] at hg; simp at hg; subst hg; exact ⟨Nat.le_refl _, hnp⟩
    · unfold extractTarget at hg; rw [dif_neg hs] at hg
      simp only [List.mem_append] at hg
      rcases hg with h1 | h2
      · have := iha (Bool.or_eq_false_iff.mp hnp).1 g h1
        exact ⟨Nat.le_trans this.1 (by simp [exprSize]; omega), this.2⟩
      · have := ihb (Bool.or_eq_false_iff.mp hnp).2 g h2
        exact ⟨Nat.le_trans this.1 (by simp [exprSize]; omega), this.2⟩
  | untilF a b iha ihb =>
    intro g hg
    simp only [extractTarget, List.mem_append] at hg
    rcases hg with h1 | h2
    · have := iha (Bool.or_eq_false_iff.mp hnp).1 g h1
      exact ⟨Nat.le_trans this.1 (by simp [exprSize]; omega), this.2⟩
    · have := ihb (Bool.or_eq_false_iff.mp hnp).2 g h2
      exact ⟨Nat.le_trans this.1 (by simp [exprSize]; omega), this.2⟩

/-- Collect all subformulas of `f`. -/
def allSubformulas : F → List F
  | .atom p => [.atom p]
  | .bot => [.bot]
  | .neg a => .neg a :: allSubformulas a
  | .conj a b => .conj a b :: (allSubformulas a ++ allSubformulas b)
  | .nextTime a => .nextTime a :: allSubformulas a
  | .untilF a b => .untilF a b :: (allSubformulas a ++ allSubformulas b)
  | .previous a => .previous a :: allSubformulas a
  | .since a b => .since a b :: (allSubformulas a ++ allSubformulas b)
  | .can C a => .can C a :: allSubformulas a

theorem self_mem_allSubformulas (f : F) : f ∈ allSubformulas f := by
  cases f <;> simp [allSubformulas]

theorem allSubformulas_trans {f g h : F} (hg : g ∈ allSubformulas f) (hh : h ∈ allSubformulas g) :
    h ∈ allSubformulas f := by
  induction f with
  | atom _ | bot =>
    simp only [allSubformulas, List.mem_singleton] at hg
    subst hg; exact hh
  | neg a ih | nextTime a ih | previous a ih | can _ a ih =>
    simp only [allSubformulas, List.mem_cons] at hg
    rcases hg with rfl | hg'
    · exact hh
    · exact List.mem_cons_of_mem _ (ih hg')
  | conj a b iha ihb | untilF a b iha ihb | since a b iha ihb =>
    simp only [allSubformulas, List.mem_cons, List.mem_append] at hg
    rcases hg with rfl | hg' | hg'
    · exact hh
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (iha hg'))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihb hg'))

theorem allSubformulas_noPast {f g : F} (hnp : f.hasPast = false) (hg : g ∈ allSubformulas f) :
    g.hasPast = false := by
  induction f with
  | atom _ | bot =>
    simp only [allSubformulas, List.mem_singleton] at hg; subst hg; exact hnp
  | previous _ => cases hnp
  | since _ _ => cases hnp
  | neg a ih | nextTime a ih | can _ a ih =>
    simp only [allSubformulas, List.mem_cons] at hg
    rcases hg with rfl | hg'
    · exact hnp
    · exact ih hnp hg'
  | conj a b iha ihb | untilF a b iha ihb =>
    simp only [allSubformulas, List.mem_cons, List.mem_append] at hg
    rcases hg with rfl | hg' | hg'
    · exact hnp
    · exact iha (Bool.or_eq_false_iff.mp hnp).1 hg'
    · exact ihb (Bool.or_eq_false_iff.mp hnp).2 hg'

theorem extractTarget_inputs_subformula (f : F) (hnp : f.hasPast = false) :
    ∀ g ∈ (extractTarget f hnp).inputs, g.val ∈ allSubformulas f := by
  induction f with
  | atom _ | bot | can _ _ =>
    intro g hg; simp [extractTarget] at hg; subst hg; exact self_mem_allSubformulas _
  | previous _ => cases hnp
  | since _ _ => cases hnp
  | neg a iha =>
    intro g hg
    by_cases hs : Formula.isState (neg a) = true
    · simp [extractTarget, hs] at hg; subst hg; exact self_mem_allSubformulas _
    · simp only [extractTarget, hs, ↓reduceDIte] at hg
      exact List.mem_cons_of_mem _ (iha hnp g hg)
  | nextTime a iha =>
    intro g hg
    exact List.mem_cons_of_mem _ (iha hnp g hg)
  | conj a b iha ihb =>
    intro g hg
    by_cases hs : Formula.isState (conj a b) = true
    · unfold extractTarget at hg; rw [dif_pos hs] at hg; simp at hg; subst hg; exact self_mem_allSubformulas _
    · unfold extractTarget at hg; rw [dif_neg hs] at hg
      simp only [List.mem_append] at hg
      rcases hg with h1 | h2
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (iha (Bool.or_eq_false_iff.mp hnp).1 g h1))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihb (Bool.or_eq_false_iff.mp hnp).2 g h2))
  | untilF a b iha ihb =>
    intro g hg
    simp only [extractTarget, List.mem_append] at hg
    rcases hg with h1 | h2
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (iha (Bool.or_eq_false_iff.mp hnp).1 g h1))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihb (Bool.or_eq_false_iff.mp hnp).2 g h2))

/-- Collect all strategic subformulas `(C, α)` appearing in `f` (with `hasPast = false`). -/
def canSubformulas : (f : F) → f.hasPast = false → List (Coalition n × { a : F // a.hasPast = false })
  | .atom _, _ => []
  | .bot, _ => []
  | .previous _, hnp => False.elim (Bool.noConfusion hnp)
  | .since _ _, hnp => False.elim (Bool.noConfusion hnp)
  | .neg a, hnp => canSubformulas a hnp
  | .nextTime a, hnp => canSubformulas a hnp
  | .conj a b, hnp =>
      canSubformulas a (Bool.or_eq_false_iff.mp hnp).1 ++
      canSubformulas b (Bool.or_eq_false_iff.mp hnp).2
  | .untilF a b, hnp =>
      canSubformulas a (Bool.or_eq_false_iff.mp hnp).1 ++
      canSubformulas b (Bool.or_eq_false_iff.mp hnp).2
  | .can C a, hnp => (C, ⟨a, hnp⟩) :: canSubformulas a hnp

theorem canSubformulas_mem {f : F} (hnp : f.hasPast = false) {C : Coalition n} {a : F}
    (hMem : Expr.can C a ∈ allSubformulas f) :
    ∃ ha : a.hasPast = false, (C, ⟨a, ha⟩) ∈ canSubformulas f hnp := by
  induction f with
  | atom _ | bot => simp [allSubformulas] at hMem
  | previous _ => cases hnp
  | since _ _ => cases hnp
  | neg x ih | nextTime x ih =>
    simp only [allSubformulas, List.mem_cons] at hMem
    rcases hMem with hEq | hSub
    · cases hEq
    · exact ih hnp hSub
  | conj x y ihx ihy | untilF x y ihx ihy =>
    simp only [allSubformulas, List.mem_cons, List.mem_append] at hMem
    rcases hMem with hEq | hSub | hSub
    · cases hEq
    · obtain ⟨ha, hm⟩ := ihx (Bool.or_eq_false_iff.mp hnp).1 hSub
      exact ⟨ha, List.mem_append_left _ hm⟩
    · obtain ⟨ha, hm⟩ := ihy (Bool.or_eq_false_iff.mp hnp).2 hSub
      exact ⟨ha, List.mem_append_right _ hm⟩
  | can K x ih =>
    simp only [allSubformulas, List.mem_cons] at hMem
    rcases hMem with hEq | hSub
    · cases hEq
      exact ⟨hnp, List.mem_cons_self⟩
    · obtain ⟨ha, hm⟩ := ih hnp hSub
      exact ⟨ha, List.mem_cons_of_mem _ hm⟩

theorem canSubformulas_sub {f : F} (hnp : f.hasPast = false)
    {C : Coalition n} {a : { a : F // a.hasPast = false }}
    (hMem : (C, a) ∈ canSubformulas f hnp) :
    Expr.can C a.val ∈ allSubformulas f := by
  induction f with
  | atom _ | bot => cases hMem
  | previous _ => cases hnp
  | since _ _ => cases hnp
  | neg x ih | nextTime x ih =>
    exact List.mem_cons_of_mem _ (ih hnp hMem)
  | conj x y ihx ihy | untilF x y ihx ihy =>
    simp only [canSubformulas, List.mem_append] at hMem
    rcases hMem with h1 | h2
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihx _ h1))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihy _ h2))
  | can K x ih =>
    simp only [canSubformulas, List.mem_cons] at hMem
    rcases hMem with hEq | hSub
    · cases hEq; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hnp hSub)

end Subformulas

/-! ### Building `SteppedRequestSystem` from an original-language goal and `AutomatonProvider` -/

section ModelConstruction
variable {n : Nat}
local notation "F" => Formula n

/-- A single ranked family entry (representing all ranks `0..pkg.numRanks-1` of one signed request). -/
structure Family (n : Nat) where
  pol : Polarity
  coal : Coalition n
  proper : pol = .dual → coal ≠ Effectivity.grand n
  isNeg : Bool
  target : LinearFutureTarget n
  pkg : AutomatonPackage n target

/-- A concrete ranked request: family index + rank inside that family. -/
structure RankedId (fams : List (Family n)) where
  fam : Fin fams.length
  rank : Fin (fams[fam].pkg.numRanks)

/-- Enumerate all `RankedId fams` as a list. -/
def allRankedIds (fams : List (Family n)) : List (RankedId fams) :=
  (List.finRange fams.length).flatMap fun fi =>
    (List.finRange (fams[fi].pkg.numRanks)).map fun r => ⟨fi, r⟩

theorem mem_allRankedIds {fams : List (Family n)} (id : RankedId fams) :
    id ∈ allRankedIds fams :=
  List.mem_flatMap.mpr ⟨id.fam, List.mem_finRange _,
    List.mem_map.mpr ⟨id.rank, List.mem_finRange _, rfl⟩⟩

private theorem nodup_map_inj {α β : Type _} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hMem => ?_, ih hl.2⟩
    obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hMem
    exact hl.1 (hf b a hEq ▸ hb)

theorem allRankedIds_getElem_inj {fams : List (Family n)} :
    (allRankedIds fams).Nodup := by
  have hAux : ∀ (l : List (Fin fams.length)), l.Nodup →
      (l.flatMap fun fi => (List.finRange (fams[fi].pkg.numRanks)).map fun r =>
        (⟨fi, r⟩ : RankedId fams)).Nodup := by
    intro l hl
    induction l with
    | nil => exact List.nodup_nil
    | cons fi rest ih =>
      rw [List.nodup_cons] at hl
      simp only [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨?_, ih hl.2, ?_⟩
      · exact nodup_map_inj (fun r1 r2 h => by injection h) (List.nodup_finRange _)
      · intro x hx y hy hEq
        obtain ⟨r1, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨fi2, hfi2, hy2⟩ := List.mem_flatMap.mp hy
        obtain ⟨r2, _, rfl⟩ := List.mem_map.mp hy2
        cases hEq
        exact hl.1 hfi2
  exact hAux _ (List.nodup_finRange _)

private theorem nodup_getElem_inj {α : Type _} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hEq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => cases hi
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
        exact (hnd.1 (hEq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj))).elim
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hEq
        exact (hnd.1 (hEq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi))).elim
      | succ j =>
        simp only [List.getElem_cons_succ] at hEq
        exact congrArg Nat.succ (ih hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) hEq)

/-- Bijection between `RankedId fams` and `Fin (allRankedIds fams).length`. -/
noncomputable def rankedToFin {fams : List (Family n)} (id : RankedId fams) :
    Fin (allRankedIds fams).length :=
  let h := List.mem_iff_getElem.mp (mem_allRankedIds id)
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩

theorem rankedToFin_getElem {fams : List (Family n)} (id : RankedId fams) :
    (allRankedIds fams)[(rankedToFin id).val] = id :=
  (Classical.choose_spec (List.mem_iff_getElem.mp (mem_allRankedIds id))).2

@[simp] theorem rankedToFin_getElem_fin {fams : List (Family n)} (id : RankedId fams) :
    (allRankedIds fams)[rankedToFin id] = id :=
  rankedToFin_getElem id

/-- Positive families for a list of strategic subformulas `(C, α)`:
    - Every `(C, α)` yields a positive family `(direct, C, isNeg=false)`.
    - Every `(grand n, α)` additionally yields a normalized positive family `(direct, 0, isNeg=true)`. -/
def posFamilies (prov : AutomatonProvider n)
    (cans : List (Coalition n × { a : F // a.hasPast = false })) : List (Family n) :=
  cans.flatMap fun (C, a) =>
    let T := extractTarget a.val a.property
    let pkg := prov T
    let posF : Family n := ⟨.direct, C, (fun h => by cases h), false, T, pkg⟩
    if C = Effectivity.grand n then
      [posF, ⟨.direct, 0, (fun h => by cases h), true, T, pkg⟩]
    else
      [posF]

/-- Negative families for a list of strategic subformulas `(C, α)`:
    - Every `(C, α)` with `C ≠ grand n` yields a negative family `(dual, C, isNeg=true)`. -/
def negFamilies (prov : AutomatonProvider n)
    (cans : List (Coalition n × { a : F // a.hasPast = false })) : List (Family n) :=
  cans.flatMap fun (C, a) =>
    if hNe : C ≠ Effectivity.grand n then
      let T := extractTarget a.val a.property
      [⟨.dual, C, fun _ => hNe, true, T, prov T⟩]
    else
      []

theorem posFamilies_pol (prov : AutomatonProvider n)
    (cans : List (Coalition n × { a : F // a.hasPast = false }))
    (fam : Family n) (hMem : fam ∈ posFamilies prov cans) : fam.pol = .direct := by
  obtain ⟨⟨C, a⟩, _, hf⟩ := List.mem_flatMap.mp hMem
  dsimp only at hf
  split at hf <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  · rcases hf with rfl | rfl <;> rfl
  · rcases hf with rfl; rfl

theorem negFamilies_pol (prov : AutomatonProvider n)
    (cans : List (Coalition n × { a : F // a.hasPast = false }))
    (fam : Family n) (hMem : fam ∈ negFamilies prov cans) : fam.pol = .dual := by
  obtain ⟨⟨C, a⟩, _, hf⟩ := List.mem_flatMap.mp hMem
  dsimp only at hf
  split at hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl; rfl
  · cases hf

/-- Base state formulas for the canonical history tree of `goal` (Section 8.1 & 11.1). -/
def buildBase (goal : F) (posFams negFams : List (Family n)) : List F :=
  let subStates : List F := (allSubformulas goal).filter fun f => Formula.isState f
  let famFormulas (fams : List (Family n)) : List F :=
    fams.flatMap fun fam =>
      let ws := (List.finRange fam.pkg.numRanks).map fun r =>
        op fam.pol fam.coal (fam.pkg.signedPsi fam.isNeg r)
      let tests := fam.pkg.allTests.flatMap fun τ =>
        τ.allSubtests.map fun σ => σ.state.val
      ws ++ tests
  (stateY ⟨top, rfl⟩).val :: subStates ++ famFormulas posFams ++ famFormulas negFams

theorem buildBase_state (goal : F) (posFams negFams : List (Family n)) :
    ∀ f ∈ buildBase goal posFams negFams, Formula.isState f = true := by
  intro f hf
  simp only [buildBase, List.mem_append, List.mem_cons] at hf
  rcases hf with ((rfl | hSub) | hPos) | hNeg
  · rfl
  · exact (List.mem_filter.mp hSub).2
  · obtain ⟨fam, _, hf2⟩ := List.mem_flatMap.mp hPos
    rcases List.mem_append.mp hf2 with hW | hT
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hW
      exact op_isState _ _ _
    · obtain ⟨τ, _, hσ⟩ := List.mem_flatMap.mp hT
      obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hσ
      exact σ.state.property
  · obtain ⟨fam, _, hf2⟩ := List.mem_flatMap.mp hNeg
    rcases List.mem_append.mp hf2 with hW | hT
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hW
      exact op_isState _ _ _
    · obtain ⟨τ, _, hσ⟩ := List.mem_flatMap.mp hT
      obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hσ
      exact σ.state.property

/-- Deterministic next rank inside a family given a base cube `t`:
    if `Member t (dDrop r)` and `Consistent t`, choose `s < r` with `Member t (dStep r s)`;
    otherwise keep `r`. -/
noncomputable def nextRank (pkg : AutomatonPackage n T) (t : F) (r : Fin pkg.numRanks) :
    Fin pkg.numRanks := by
  classical
  exact if hEx : ∃ s : Fin pkg.numRanks, s.val < r.val ∧ Member t (pkg.dStep r s).state.val then
    Classical.choose hEx
  else
    r

theorem nextRank_le (pkg : AutomatonPackage n T) (t : F) (r : Fin pkg.numRanks) :
    (nextRank pkg t r).val ≤ r.val := by
  unfold nextRank
  split
  · rename_i hEx
    exact Nat.le_of_lt (Classical.choose_spec hEx).1
  · exact Nat.le_refl _

theorem nextRank_lt_of_dDrop {base : List F} {T : LinearFutureTarget n}
    (pkg : AutomatonPackage n T)
    (hDStepIn : ∀ r s, (pkg.dStep r s).state.val ∈ base)
    {t : F} (ht : t ∈ cubes base) (hCons : Consistent t)
    (r : Fin pkg.numRanks) (hd : Member t (pkg.dDrop r).state.val) :
    (nextRank pkg t r).val < r.val ∧ Member t (pkg.dStep r (nextRank pkg t r)).state.val := by
  let ltList := ((List.finRange pkg.numRanks).filter fun s => decide (s.val < r.val)).map
    fun s => (pkg.dStep r s).state.val
  have hOrMem : Member t (orList ltList) := by
    obtain ⟨v, htv, hIffV⟩ := assignment1 hCons (pkg.dDrop_iff r)
    have hOrV : eval v (orList ltList) :=
      ((eval_iffF ..).mp hIffV).mp (hd v htv)
    obtain ⟨f, hf, hfv⟩ := (eval_orList v ltList).mp hOrV
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hf
    have hMemS : Member t (pkg.dStep r s).state.val :=
      (decides ht (hDStepIn r s) v htv).mpr hfv
    intro w htw
    exact (eval_orList w ltList).mpr ⟨(pkg.dStep r s).state.val,
      List.mem_map.mpr ⟨s, hs, rfl⟩, hMemS w htw⟩
  have hSub : ∀ f ∈ ltList, f ∈ base := by
    intro f hf
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf
    exact hDStepIn r s
  obtain ⟨f, hf, hmf⟩ := member_orList_exists ht hCons hSub hOrMem
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hf
  have hlt : s.val < r.val := of_decide_eq_true (List.mem_filter.mp hs).2
  have hEx : ∃ s' : Fin pkg.numRanks, s'.val < r.val ∧ Member t (pkg.dStep r s').state.val :=
    ⟨s, hlt, hmf⟩
  unfold nextRank
  rw [dite_eq_left hEx]
  exact Classical.choose_spec hEx

theorem nextRank_eq_of_not_dDrop {base : List F} {T : LinearFutureTarget n}
    (pkg : AutomatonPackage n T)
    (hDDropIn : ∀ r, (pkg.dDrop r).state.val ∈ base)
    {t : F} (ht : t ∈ cubes base) (hCons : Consistent t)
    (r : Fin pkg.numRanks) (hnd : ¬ Member t (pkg.dDrop r).state.val) :
    nextRank pkg t r = r := by
  unfold nextRank
  split
  · rename_i hEx
    exfalso
    obtain ⟨s, hlt, hms⟩ := hEx
    apply hnd
    have hImp : Proves (imp (pkg.dStep r s).state.val (pkg.dDrop r).state.val) := by
      apply fromOne (pkg.dDrop_iff r)
      intro v hIff
      rw [eval_imp]
      intro hsv
      apply ((eval_iffF ..).mp hIff).mpr
      apply (eval_orList v _).mpr
      exact ⟨(pkg.dStep r s).state.val,
        List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨List.mem_finRange s, decide_eq_true hlt⟩, rfl⟩,
        hsv⟩
    exact member_of_proves_imp ht hCons (hDDropIn r) hms hImp
  · rfl

theorem nextRank_member_dStep {base : List F} {T : LinearFutureTarget n}
    (pkg : AutomatonPackage n T)
    (hDStepIn : ∀ r s, (pkg.dStep r s).state.val ∈ base)
    (hDDropIn : ∀ r, (pkg.dDrop r).state.val ∈ base)
    {t : F} (ht : t ∈ cubes base) (hCons : Consistent t) (r : Fin pkg.numRanks) :
    Member t (pkg.dStep r (nextRank pkg t r)).state.val := by
  by_cases hd : Member t (pkg.dDrop r).state.val
  · exact (nextRank_lt_of_dDrop pkg hDStepIn ht hCons r hd).2
  · rw [nextRank_eq_of_not_dDrop pkg hDDropIn ht hCons r hd]
    have hnd : Member t (neg (pkg.dDrop r).state.val) :=
      (member_neg_iff ht hCons (hDDropIn r)).mpr hd
    exact member_of_proves_imp ht hCons (hDStepIn r r) hnd (pkg.not_dDrop_implies_dStep_self r)

/-- Evaluate any dependent function on `RankedId fams` at `(allRankedIds fams)[rankedToFin id]`. -/
theorem ranked_eval {fams : List (Family n)} {α : Type _} (g : RankedId fams → α) (id : RankedId fams) :
    g ((allRankedIds fams)[rankedToFin id]) = g id :=
  congrArg g (rankedToFin_getElem_fin id)

def fam_toSpec {fams : List (Family n)} (rid : RankedId fams) : RequestSpec n :=
  let fam := fams[rid.fam]
  fam.pkg.toRequestSpec fam.pol fam.coal fam.proper fam.isNeg rid.rank

/-- Helper: build the base `RequestSystem n` before equipping it with `nextReq`. -/
def buildReqSys (prov : AutomatonProvider n)
    (goal : F) (hGoalNoPast : goal.hasPast = false) : RequestSystem n :=
  let cans := canSubformulas goal hGoalNoPast
  let posFams := posFamilies prov cans
  let negFams := negFamilies prov cans
  let posIds := allRankedIds posFams
  let negIds := allRankedIds negFams
  { base := buildBase goal posFams negFams
    baseState := buildBase_state goal posFams negFams
    numPos := posIds.length
    numNeg := negIds.length
    posReq := fun i => fam_toSpec (posIds[i])
    negReq := fun j => fam_toSpec (negIds[j])
    pos_pol := fun i => posFamilies_pol prov cans _ (List.getElem_mem (posIds[i]).fam.isLt)
    neg_pol := fun j => negFamilies_pol prov cans _ (List.getElem_mem (negIds[j]).fam.isLt) }

private theorem mem_allTests_dStep {T : LinearFutureTarget n} (pkg : AutomatonPackage n T)
    (r s : Fin pkg.numRanks) : pkg.dStep r s ∈ pkg.allTests :=
  List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩))))⟩

private theorem mem_allTests_dDrop {T : LinearFutureTarget n} (pkg : AutomatonPackage n T)
    (r : Fin pkg.numRanks) : pkg.dDrop r ∈ pkg.allTests :=
  List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_cons_of_mem _ List.mem_cons_self⟩

private theorem mem_allTests_streett {T : LinearFutureTarget n} (pkg : AutomatonPackage n T)
    (isNeg : Bool) (r : Fin pkg.numRanks) (pq : Test n × Test n)
    (hpq : pq ∈ pkg.signedStreett isNeg r) :
    pq.1 ∈ pkg.allTests ∧ pq.2 ∈ pkg.allTests := by
  constructor <;> (
    apply List.mem_flatMap.mpr
    refine ⟨r, List.mem_finRange _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)⟩
    cases isNeg
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨pq, hpq, by simp⟩))
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨pq, hpq, by simp⟩))

private noncomputable def nextFamId {fams : List (Family n)} (t : F)
    (i : Fin (allRankedIds fams).length) : Fin (allRankedIds fams).length :=
  let rid := (allRankedIds fams)[i]
  rankedToFin ⟨rid.fam, nextRank (fams[rid.fam]).pkg t rid.rank⟩

private theorem nextFamId_getElem {fams : List (Family n)} (t : F)
    (i : Fin (allRankedIds fams).length) :
    (allRankedIds fams)[(nextFamId t i).val] =
      ⟨((allRankedIds fams)[i]).fam, nextRank (fams[((allRankedIds fams)[i]).fam]).pkg t ((allRankedIds fams)[i]).rank⟩ :=
  rankedToFin_getElem _

private theorem nextFamId_same {fams : List (Family n)} {base : List F}
    (hDDropIn : ∀ (fi : Fin fams.length) (r : Fin fams[fi].pkg.numRanks), (fams[fi].pkg.dDrop r).state.val ∈ base)
    {t : F} (ht : t ∈ cubes base) (hCons : Consistent t)
    (i : Fin (allRankedIds fams).length)
    (hnd : ¬ Member t (fams[((allRankedIds fams)[i]).fam].pkg.dDrop ((allRankedIds fams)[i]).rank).state.val) :
    nextFamId t i = i := by
  have hSame := nextRank_eq_of_not_dDrop _ (hDDropIn ((allRankedIds fams)[i]).fam) ht hCons
    ((allRankedIds fams)[i]).rank hnd
  have hGet : (allRankedIds fams)[(nextFamId t i).val]'(nextFamId t i).isLt =
      (allRankedIds fams)[i.val]'i.isLt := by
    rw [nextFamId_getElem, hSame]
    rfl
  exact Fin.ext (nodup_getElem_inj allRankedIds_getElem_inj (nextFamId t i).isLt i.isLt hGet)

private theorem nextFamId_coal {fams : List (Family n)} (t : F)
    (i : Fin (allRankedIds fams).length) :
    (fam_toSpec ((allRankedIds fams)[nextFamId t i])).coal =
      (fam_toSpec ((allRankedIds fams)[i])).coal := by
  have h := congrArg (fun rid : RankedId fams => (fam_toSpec rid).coal) (nextFamId_getElem t i)
  exact h

private theorem nextFamId_step_aux {fams : List (Family n)} (t : F)
    (rid1 rid2 rid' : RankedId fams) (hEq : rid' = rid2)
    (hPr : Proves (imp t (op (fam_toSpec rid1).pol (fam_toSpec rid1).coal
      (nextTime (fam_toSpec rid2).W.val)))) :
    Proves (imp t (op (fam_toSpec rid1).pol (fam_toSpec rid1).coal
      (nextTime (fam_toSpec rid').W.val))) :=
  hEq ▸ hPr

private theorem nextFamId_step {fams : List (Family n)} {base : List F}
    (hDStepIn : ∀ (fi : Fin fams.length) (r s : Fin fams[fi].pkg.numRanks), (fams[fi].pkg.dStep r s).state.val ∈ base)
    (hDDropIn : ∀ (fi : Fin fams.length) (r : Fin fams[fi].pkg.numRanks), (fams[fi].pkg.dDrop r).state.val ∈ base)
    {t : F} (ht : t ∈ cubes base) (hCons : Consistent t)
    (i : Fin (allRankedIds fams).length)
    (hW : Member t (fam_toSpec ((allRankedIds fams)[i])).W.val) :
    Proves (imp t (op (fam_toSpec ((allRankedIds fams)[i])).pol (fam_toSpec ((allRankedIds fams)[i])).coal
      (nextTime (fam_toSpec ((allRankedIds fams)[nextFamId t i])).W.val))) := by
  let rid := (allRankedIds fams)[i]
  let fam := fams[rid.fam]
  let s := nextRank fam.pkg t rid.rank
  have hMemS : Member t (fam.pkg.dStep rid.rank s).state.val :=
    nextRank_member_dStep fam.pkg (hDStepIn rid.fam) (hDDropIn rid.fam) ht hCons rid.rank
  have hStep := fam.pkg.request_step fam.pol fam.coal fam.isNeg rid.rank s
  have hImpWD : Proves (imp t (conj (op fam.pol fam.coal (fam.pkg.signedPsi fam.isNeg rid.rank))
      (fam.pkg.dStep rid.rank s).state.val)) :=
    tautology _ (fun v => (eval_imp ..).mpr (fun htv => (eval_conj ..).mpr ⟨hW v htv, hMemS v htv⟩))
  exact nextFamId_step_aux t rid ⟨rid.fam, s⟩ ((allRankedIds fams)[nextFamId t i])
    (nextFamId_getElem t i) (imp_trans hImpWD hStep)

/-- Build the `SteppedRequestSystem n` for an original-language goal formula `goal` (`goal.hasPast = false`). -/
noncomputable def buildSystem (prov : AutomatonProvider n)
    (goal : F) (hGoalNoPast : goal.hasPast = false) : SteppedRequestSystem n :=
  let cans := canSubformulas goal hGoalNoPast
  let posFams := posFamilies prov cans
  let negFams := negFamilies prov cans
  let posIds := allRankedIds posFams
  let negIds := allRankedIds negFams
  let reqSys := buildReqSys prov goal hGoalNoPast
  let base := reqSys.base
  have hBaseTestPos : ∀ (fi : Fin posFams.length) (τ : Test n),
      τ ∈ posFams[fi].pkg.allTests → τ.state.val ∈ base := fun fi τ hτ =>
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨posFams[fi], List.getElem_mem fi.isLt, List.mem_append_right _
        (List.mem_flatMap.mpr ⟨τ, hτ, List.mem_map.mpr ⟨τ, τ.self_mem_allSubtests, rfl⟩⟩)⟩))
  have hBaseTestNeg : ∀ (fi : Fin negFams.length) (τ : Test n),
      τ ∈ negFams[fi].pkg.allTests → τ.state.val ∈ base := fun fi τ hτ =>
    List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨negFams[fi], List.getElem_mem fi.isLt, List.mem_append_right _
        (List.mem_flatMap.mpr ⟨τ, hτ, List.mem_map.mpr ⟨τ, τ.self_mem_allSubtests, rfl⟩⟩)⟩)
  { toRequestSystem := reqSys
    base_has_W := fun r => by
      cases r with
      | inl i =>
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨posFams[(posIds[i.val]'i.isLt).fam], List.getElem_mem _, List.mem_append_left _
            (List.mem_map.mpr ⟨(posIds[i.val]'i.isLt).rank, List.mem_finRange _, rfl⟩)⟩))
      | inr j =>
        exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨negFams[(negIds[j.val]'j.isLt).fam], List.getElem_mem _, List.mem_append_left _
            (List.mem_map.mpr ⟨(negIds[j.val]'j.isLt).rank, List.mem_finRange _, rfl⟩)⟩)
    base_has_d := fun r => by
      cases r with
      | inl i => exact hBaseTestPos (posIds[i.val]'i.isLt).fam _ (mem_allTests_dDrop _ _)
      | inr j => exact hBaseTestNeg (negIds[j.val]'j.isLt).fam _ (mem_allTests_dDrop _ _)
    base_has_P := fun it => by
      rcases it with ⟨r, idx⟩
      cases r with
      | inl i =>
        let rid := posIds[i.val]'i.isLt
        let fam := posFams[rid.fam]
        have h0 : idx.val < ((fam.pkg.signedStreett fam.isNeg rid.rank).map fun pq : Test n × Test n => (pq.1.state, pq.2.state)).length := idx.isLt
        have hLt : idx.val < (fam.pkg.signedStreett fam.isNeg rid.rank).length := by
          simpa only [List.length_map] using h0
        let pq := (fam.pkg.signedStreett fam.isNeg rid.rank)[idx.val]'hLt
        have hEq : (reqSys.itemP ⟨.inl i, idx⟩).val = pq.1.state.val := by
          change (((fam.pkg.signedStreett fam.isNeg rid.rank).map fun pq : Test n × Test n => (pq.1.state, pq.2.state))[idx.val]'h0).1.val = pq.1.state.val
          simp only [List.getElem_map, pq]
        rw [hEq]
        exact hBaseTestPos rid.fam pq.1 (mem_allTests_streett fam.pkg fam.isNeg rid.rank pq (List.getElem_mem hLt)).1
      | inr j =>
        let rid := negIds[j.val]'j.isLt
        let fam := negFams[rid.fam]
        have h0 : idx.val < ((fam.pkg.signedStreett fam.isNeg rid.rank).map fun pq : Test n × Test n => (pq.1.state, pq.2.state)).length := idx.isLt
        have hLt : idx.val < (fam.pkg.signedStreett fam.isNeg rid.rank).length := by
          simpa only [List.length_map] using h0
        let pq := (fam.pkg.signedStreett fam.isNeg rid.rank)[idx.val]'hLt
        have hEq : (reqSys.itemP ⟨.inr j, idx⟩).val = pq.1.state.val := by
          change (((fam.pkg.signedStreett fam.isNeg rid.rank).map fun pq : Test n × Test n => (pq.1.state, pq.2.state))[idx.val]'h0).1.val = pq.1.state.val
          simp only [List.getElem_map, pq]
        rw [hEq]
        exact hBaseTestNeg rid.fam pq.1 (mem_allTests_streett fam.pkg fam.isNeg rid.rank pq (List.getElem_mem hLt)).1
    base_has_Q := fun it => by
      rcases it with ⟨r, idx⟩
      cases r with
      | inl i =>
        let rid := posIds[i.val]'i.isLt
        let fam := posFams[rid.fam]
        have h0 : idx.val < ((fam.pkg.signedStreett fam.isNeg rid.rank).map fun pq : Test n × Test n => (pq.1.state, pq.2.state)).length := idx.isLt
        have hLt : idx.val < (fam.pkg.signedStreett fam.isNeg rid.rank).length := by
          simpa only [List.length_map] using h0
        let pq := (fam.pkg.signedStreett fam.isNeg rid.rank)[idx.val]'hLt
        have hEq : (reqSys.itemQ ⟨.inl i, idx⟩).val = pq.2.state.val := by
          change (((fam.pkg.signedStreett fam.isNeg rid.rank).map fun pq : Test n × Test n => (pq.1.state, pq.2.state))[idx.val]'h0).2.val = pq.2.state.val
          simp only [List.getElem_map, pq]
        rw [hEq]
        exact hBaseTestPos rid.fam pq.2 (mem_allTests_streett fam.pkg fam.isNeg rid.rank pq (List.getElem_mem hLt)).2
      | inr j =>
        let rid := negIds[j.val]'j.isLt
        let fam := negFams[rid.fam]
        have h0 : idx.val < ((fam.pkg.signedStreett fam.isNeg rid.rank).map fun pq : Test n × Test n => (pq.1.state, pq.2.state)).length := idx.isLt
        have hLt : idx.val < (fam.pkg.signedStreett fam.isNeg rid.rank).length := by
          simpa only [List.length_map] using h0
        let pq := (fam.pkg.signedStreett fam.isNeg rid.rank)[idx.val]'hLt
        have hEq : (reqSys.itemQ ⟨.inr j, idx⟩).val = pq.2.state.val := by
          change (((fam.pkg.signedStreett fam.isNeg rid.rank).map fun pq : Test n × Test n => (pq.1.state, pq.2.state))[idx.val]'h0).2.val = pq.2.state.val
          simp only [List.getElem_map, pq]
        rw [hEq]
        exact hBaseTestNeg rid.fam pq.2 (mem_allTests_streett fam.pkg fam.isNeg rid.rank pq (List.getElem_mem hLt)).2
    rank := fun r =>
      match r with
      | .inl i => (posIds[i.val]'i.isLt).rank.val
      | .inr j => (negIds[j.val]'j.isLt).rank.val
    nextReq := fun t r =>
      match r with
      | .inl i => .inl (nextFamId t i)
      | .inr j => .inr (nextFamId t j)
    nextReq_pos := fun t i => ⟨nextFamId t i, rfl, nextFamId_coal t i⟩
    nextReq_neg := fun t j => ⟨nextFamId t j, rfl, nextFamId_coal t j⟩
    nextReq_same := fun t ht hCons r hnd => by
      cases r with
      | inl i =>
        exact congrArg Sum.inl (nextFamId_same (fun fi r' => hBaseTestPos fi _ (mem_allTests_dDrop _ r')) ht hCons i hnd)
      | inr j =>
        exact congrArg Sum.inr (nextFamId_same (fun fi r' => hBaseTestNeg fi _ (mem_allTests_dDrop _ r')) ht hCons j hnd)
    nextReq_rank_le := fun t _ _ r => by
      cases r with
      | inl i =>
        dsimp only
        have hEq := congrArg (fun rid : RankedId posFams => rid.rank.val) (nextFamId_getElem (fams := posFams) t i)
        exact hEq.symm ▸ nextRank_le _ t _
      | inr j =>
        dsimp only
        have hEq := congrArg (fun rid : RankedId negFams => rid.rank.val) (nextFamId_getElem (fams := negFams) t j)
        exact hEq.symm ▸ nextRank_le _ t _
    nextReq_rank_lt := fun t ht hCons r hd => by
      cases r with
      | inl i =>
        dsimp only
        have hEq := congrArg (fun rid : RankedId posFams => rid.rank.val) (nextFamId_getElem (fams := posFams) t i)
        exact hEq.symm ▸ (nextRank_lt_of_dDrop _ (fun r' s' => hBaseTestPos ((allRankedIds posFams)[i.val]'i.isLt).fam _ (mem_allTests_dStep _ r' s'))
          ht hCons ((allRankedIds posFams)[i.val]'i.isLt).rank hd).1
      | inr j =>
        dsimp only
        have hEq := congrArg (fun rid : RankedId negFams => rid.rank.val) (nextFamId_getElem (fams := negFams) t j)
        exact hEq.symm ▸ (nextRank_lt_of_dDrop _ (fun r' s' => hBaseTestNeg ((allRankedIds negFams)[j.val]'j.isLt).fam _ (mem_allTests_dStep _ r' s'))
          ht hCons ((allRankedIds negFams)[j.val]'j.isLt).rank hd).1
    nextReq_step := fun t ht hCons r hW => by
      cases r with
      | inl i =>
        exact nextFamId_step (fun fi r' s' => hBaseTestPos fi _ (mem_allTests_dStep _ r' s'))
          (fun fi r' => hBaseTestPos fi _ (mem_allTests_dDrop _ r')) ht hCons i hW
      | inr j =>
        exact nextFamId_step (fun fi r' s' => hBaseTestNeg fi _ (mem_allTests_dStep _ r' s'))
          (fun fi r' => hBaseTestNeg fi _ (mem_allTests_dDrop _ r')) ht hCons j hW }

/-! ### Past-monitor verification along every root-starting path of `treeGame` (Section 11.1) -/

/-- Along an `Edge c1 c2` (where `Consistent (conj c1 (nextTime c2))`), any provable one-step
    equivalence `X a ↔ b` transfers membership on consistent base cubes. -/
private theorem edge_y_step {base : List F} {c1 c2 : F} (hc1 : c1 ∈ cubes base) (hc2 : c2 ∈ cubes base)
    (hEdge : Edge c1 c2) (a : Formula.State n) (ha : a.val ∈ base) (hya : (stateY a).val ∈ base) :
    Member c2 (stateY a).val ↔ Member c1 a.val := by
  classical
  have hYRec := y_rec a
  obtain ⟨v, ⟨hc1v, hXc2v⟩, hRules⟩ := assignment hEdge
    [iffF (nextTime (stateY a).val) a.val,
     imp (nextTime c2) (if Member c2 (stateY a).val then nextTime (stateY a).val
       else nextTime (neg (stateY a).val)),
     imp (nextTime (neg (stateY a).val)) (neg (nextTime (stateY a).val))] (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hYRec
    · by_cases hm : Member c2 (stateY a).val
      · rw [if_pos hm]
        exact mapX (tautology _ (fun w => (eval_imp ..).mpr (hm w)))
      · rw [if_neg hm]
        have hCons2 : Consistent c2 := by
          intro hNo
          have hXN : Proves (imp (nextTime (neg c2)) (neg (nextTime c2))) := by
            have hLin : Linear (imp (nextTime (neg (.atom 0))) (neg (nextTime (.atom 0))) : F) :=
              linearImp (.next (.neg (.atom 0))) (.neg (.next (.atom 0)))
            simpa [Expr.subst, imp, neg] using
              proves_subst_of_word_valid hLin (fun w k => by simp [LinearWords.holds]) (fun _ => c2)
          exact hEdge (fromTwo hXN (necX hNo) (by simp; grind))
        have hNegM := (member_neg_iff hc2 hCons2 hya).mpr hm
        exact mapX (tautology _ (fun w => (eval_imp ..).mpr (hNegM w)))
    · have hLin : Linear (imp (nextTime (neg (.atom 0))) (neg (nextTime (.atom 0))) : F) :=
        linearImp (.next (.neg (.atom 0))) (.neg (.next (.atom 0)))
      simpa [Expr.subst, imp, neg] using
        proves_subst_of_word_valid hLin (fun w k => by simp [LinearWords.holds]) (fun _ => (stateY a).val))
  have hIff := (eval_iffF ..).mp (hRules _ List.mem_cons_self)
  have hStep := (eval_imp ..).mp (hRules _ (List.mem_cons_of_mem _ List.mem_cons_self)) hXc2v
  have hXNeg := (eval_imp ..).mp (hRules _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  constructor
  · intro hm
    rw [if_pos hm] at hStep
    exact (decides hc1 ha v hc1v).mpr (hIff.mp hStep)
  · intro hm
    apply Classical.byContradiction
    intro hnm
    rw [if_neg hnm] at hStep
    exact (eval_neg ..).mp (hXNeg hStep) (hIff.mpr (hm v hc1v))

private theorem edge_s_step {base : List F} {c1 c2 : F} (hc1 : c1 ∈ cubes base) (hc2 : c2 ∈ cubes base)
    (hEdge : Edge c1 c2) (a b : Formula.State n)
    (ha : a.val ∈ base) (hb : b.val ∈ base) (hsab : (stateS a b).val ∈ base) :
    Member c2 (stateS a b).val ↔ Member c2 b.val ∨ (Member c2 a.val ∧ Member c1 (stateS a b).val) := by
  classical
  have hCons2 : Consistent c2 := by
    intro hNo
    have hXN : Proves (imp (nextTime (neg c2)) (neg (nextTime c2))) := by
      have hLin : Linear (imp (nextTime (neg (.atom 0))) (neg (nextTime (.atom 0))) : F) :=
        linearImp (.next (.neg (.atom 0))) (.neg (.next (.atom 0)))
      simpa [Expr.subst, imp, neg] using
        proves_subst_of_word_valid hLin (fun w k => by simp [LinearWords.holds]) (fun _ => c2)
    exact hEdge (fromTwo hXN (necX hNo) (by simp; grind))
  have hXImp (x : F) (hx : x ∈ base) :
      Proves (imp (nextTime c2) (if Member c2 x then nextTime x else nextTime (neg x))) := by
    by_cases hm : Member c2 x
    · rw [if_pos hm]; exact mapX (tautology _ (fun w => (eval_imp ..).mpr (hm w)))
    · rw [if_neg hm]
      have hnm' := (member_neg_iff hc2 hCons2 hx).mpr hm
      exact mapX (tautology _ (fun w => (eval_imp ..).mpr (hnm' w)))
  have hXNeg (x : F) : Proves (imp (nextTime (neg x)) (neg (nextTime x))) := by
    have hLin : Linear (imp (nextTime (neg (.atom 0))) (neg (nextTime (.atom 0))) : F) :=
      linearImp (.next (.neg (.atom 0))) (.neg (.next (.atom 0)))
    simpa [Expr.subst, imp, neg] using
      proves_subst_of_word_valid hLin (fun w k => by simp [LinearWords.holds]) (fun _ => x)
  obtain ⟨v, ⟨hc1v, hXc2v⟩, hRules⟩ := assignment hEdge
    [iffF (nextTime (stateS a b).val) (disj (nextTime b.val) (conj (nextTime a.val) (stateS a b).val)),
     imp (nextTime c2) (if Member c2 (stateS a b).val then nextTime (stateS a b).val else nextTime (neg (stateS a b).val)),
     imp (nextTime c2) (if Member c2 b.val then nextTime b.val else nextTime (neg b.val)),
     imp (nextTime c2) (if Member c2 a.val then nextTime a.val else nextTime (neg a.val)),
     imp (nextTime (neg (stateS a b).val)) (neg (nextTime (stateS a b).val)),
     imp (nextTime (neg b.val)) (neg (nextTime b.val)),
     imp (nextTime (neg a.val)) (neg (nextTime a.val))] (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s_rec a b
    · exact hXImp _ hsab
    · exact hXImp _ hb
    · exact hXImp _ ha
    · exact hXNeg _
    · exact hXNeg _
    · exact hXNeg _)
  have hRec := (eval_iffF ..).mp (hRules _ List.mem_cons_self)
  have hStS := (eval_imp ..).mp (hRules _ (List.mem_cons_of_mem _ List.mem_cons_self)) hXc2v
  have hStB := (eval_imp ..).mp (hRules _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hXc2v
  have hStA := (eval_imp ..).mp (hRules _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hXc2v
  have hNStS := (eval_imp ..).mp (hRules _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have hNStB := (eval_imp ..).mp (hRules _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  have hNStA := (eval_imp ..).mp (hRules _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  have hEvalX (x : F) (hx : x ∈ base)
      (hS : eval v (if Member c2 x then nextTime x else nextTime (neg x)))
      (hN : eval v (nextTime (neg x)) → eval v (neg (nextTime x))) :
      eval v (nextTime x) ↔ Member c2 x := by
    by_cases hm : Member c2 x
    · rw [if_pos hm] at hS; exact ⟨fun _ => hm, fun _ => hS⟩
    · rw [if_neg hm] at hS
      exact ⟨fun hx' => ((eval_neg ..).mp (hN hS) hx').elim, fun hm' => (hm hm').elim⟩
  have hXS := hEvalX _ hsab hStS hNStS
  have hXB := hEvalX _ hb hStB hNStB
  have hXA := hEvalX _ ha hStA hNStA
  have hC1S : eval v (stateS a b).val ↔ Member c1 (stateS a b).val :=
    ⟨(decides hc1 hsab v hc1v).mpr, fun hm => hm v hc1v⟩
  rw [← hXS, hRec, eval_disj, eval_conj, hXB, hXA, hC1S]

/-- Section 11.1 Past-Monitor Verification: for any `Test n` whose subtests are in `S.base`,
    if its leaves agree with cube membership along a root-starting path `word`, then `τ.state`
    agrees with cube membership at every position `k` of `word`. -/
theorem past_test_truth {S : SteppedRequestSystem n} (root : Vertex S.base)
    (hBaseB : (stateY ⟨top, rfl⟩).val ∈ S.base)
    (hRootNotB : ¬ Member root.val (stateY ⟨top, rfl⟩).val)
    (word : (S.treeGame.{u} root).Path) (hStart : word.val 0 = ⟨[]⟩)
    (τ : Test n)
    (hSubInBase : ∀ σ ∈ τ.allSubtests, σ.state.val ∈ S.base)
    (hLeaves : ∀ f ∈ τ.leaves, ∀ k,
      (S.treeGame.{u} root).Holds f.val word k ↔
        Member (S.nodeAt root (word.val k).down).cube f.val) :
    ∀ k, (S.treeGame.{u} root).Holds τ.state.val word k ↔
      Member (S.nodeAt root (word.val k).down).cube τ.state.val := by
  let G := S.treeGame.{u} root
  let nd (k : Nat) := S.nodeAt root (word.val k).down
  have hNd0 : nd 0 = S.rootNode root := by simp [nd, hStart, SteppedRequestSystem.nodeAt]
  induction τ with
  | leaf f =>
    exact hLeaves f (by simp [Test.leaves])
  | negative a ih =>
    intro k
    have haBase : a.state.val ∈ S.base := hSubInBase a (Test.subtests_closed_neg a.self_mem_allSubtests)
    have hIH := ih (fun σ hσ => hSubInBase σ (Test.subtests_closed_neg hσ)) hLeaves k
    change ¬ G.Holds a.state.val word k ↔ Member (nd k).cube (neg a.state.val)
    rw [hIH, member_neg_iff (nd k).cube_mem (nd k).cube_cons haBase]
  | both a b iha ihb =>
    intro k
    have haBase : a.state.val ∈ S.base := hSubInBase a (Test.subtests_closed_both_left a.self_mem_allSubtests)
    have hbBase : b.state.val ∈ S.base := hSubInBase b (Test.subtests_closed_both_right b.self_mem_allSubtests)
    have hIHa := iha (fun σ hσ => hSubInBase σ (Test.subtests_closed_both_left hσ))
      (fun f hf => hLeaves f (List.mem_append_left _ hf)) k
    have hIHb := ihb (fun σ hσ => hSubInBase σ (Test.subtests_closed_both_right hσ))
      (fun f hf => hLeaves f (List.mem_append_right _ hf)) k
    change (G.Holds a.state.val word k ∧ G.Holds b.state.val word k) ↔
      Member (nd k).cube (conj a.state.val b.state.val)
    rw [hIHa, hIHb, member_conj_iff (nd k).cube_mem (nd k).cube_cons haBase hbBase]
  | yesterday a ih =>
    have haBase : a.state.val ∈ S.base := hSubInBase a (Test.subtests_closed_yesterday a.self_mem_allSubtests)
    have hyaBase : (stateY a.state).val ∈ S.base := hSubInBase (.yesterday a) (Test.self_mem_allSubtests _)
    have hIHa := ih (fun σ hσ => hSubInBase σ (Test.subtests_closed_yesterday hσ)) hLeaves
    intro k
    have hSem : G.Holds (stateY a.state).val word k ↔ (0 < k ∧ G.Holds a.state.val word (k - 1)) := by
      have hSound := soundness (stateY_iff a.state) G word k
      exact (Game.holds_iff.mp hSound)
    change G.Holds (stateY a.state).val word k ↔ Member (nd k).cube (stateY a.state).val
    rw [hSem]
    cases k with
    | zero =>
      rw [hNd0]
      change (0 < 0 ∧ _) ↔ Member root.val (stateY a.state).val
      constructor
      · rintro ⟨h, _⟩; exact (Nat.not_lt_zero 0 h).elim
      · intro hMem
        exfalso
        have hNegB : Member root.val (neg (stateY ⟨top, rfl⟩).val) :=
          (member_neg_iff root.property.1 root.property.2 hBaseB).mpr hRootNotB
        have hImp : Proves (imp (neg (stateY ⟨top, rfl⟩).val) (neg (stateY a.state).val)) :=
          fromTwo (stateY_iff (⟨top, rfl⟩ : Formula.State n)) (past_init a.state a.state) (by simp; grind)
        obtain ⟨v, hv, hImpV⟩ := assignment1 root.property.2 hImp
        exact (eval_neg ..).mp ((eval_imp ..).mp hImpV (hNegB v hv)) (hMem v hv)
    | succ k =>
      simp only [Nat.zero_lt_succ, true_and, Nat.add_sub_cancel]
      rw [hIHa k]
      exact (edge_y_step (nd k).cube_mem (nd (k + 1)).cube_mem (S.treeGame_edge root word k)
        a.state haBase hyaBase).symm
  | since a b iha ihb =>
    have haBase : a.state.val ∈ S.base := hSubInBase a (Test.subtests_closed_since_left a.self_mem_allSubtests)
    have hbBase : b.state.val ∈ S.base := hSubInBase b (Test.subtests_closed_since_right b.self_mem_allSubtests)
    have hsBase : (stateS a.state b.state).val ∈ S.base := hSubInBase (.since a b) (Test.self_mem_allSubtests _)
    have hIHa := iha (fun σ hσ => hSubInBase σ (Test.subtests_closed_since_left hσ))
      (fun f hf => hLeaves f (List.mem_append_left _ hf))
    have hIHb := ihb (fun σ hσ => hSubInBase σ (Test.subtests_closed_since_right hσ))
      (fun f hf => hLeaves f (List.mem_append_right _ hf))
    intro k
    change G.Holds (stateS a.state b.state).val word k ↔ Member (nd k).cube (stateS a.state b.state).val
    induction k with
    | zero =>
      have hSound : G.Holds (stateS a.state b.state).val word 0 ↔ G.Holds (since a.state.val b.state.val) word 0 :=
        Game.holds_iff.mp (soundness (stateS_iff a.state b.state) G word 0)
      have hZero : G.Holds (since a.state.val b.state.val) word 0 ↔ G.Holds b.state.val word 0 := by
        simp only [Game.Holds, Game.HoldsWith]
        constructor
        · rintro ⟨t, ht, hbt, _⟩
          have h0 : t = 0 := by omega
          subst h0
          exact hbt
        · intro hb0; exact ⟨0, Nat.le_refl _, hb0, fun j h1 h2 => by omega⟩
      rw [hSound, hZero, hIHb 0]
      simp only [nd, hStart, SteppedRequestSystem.nodeAt, SteppedRequestSystem.rootNode]
      have hNegB : Member root.val (neg (stateY ⟨top, rfl⟩).val) :=
        (member_neg_iff root.property.1 root.property.2 hBaseB).mpr hRootNotB
      have hInitIff : Proves (imp (neg (stateY ⟨top, rfl⟩).val) (iffF (stateS a.state b.state).val b.state.val)) :=
        fromTwo (stateY_iff (⟨top, rfl⟩ : Formula.State n)) (past_init a.state b.state) (by simp; grind)
      obtain ⟨v, hv, hImpV⟩ := assignment1 root.property.2 hInitIff
      have hIffV := (eval_iffF ..).mp ((eval_imp ..).mp hImpV (hNegB v hv))
      constructor
      · intro hmb; exact (decides root.property.1 hsBase v hv).mpr (hIffV.mpr (hmb v hv))
      · intro hms; exact (decides root.property.1 hbBase v hv).mpr (hIffV.mp (hms v hv))
    | succ k ihk =>
      have hSound1 : G.Holds (stateS a.state b.state).val word (k + 1) ↔ G.Holds (since a.state.val b.state.val) word (k + 1) :=
        Game.holds_iff.mp (soundness (stateS_iff a.state b.state) G word (k + 1))
      have hSound0 : G.Holds (stateS a.state b.state).val word k ↔ G.Holds (since a.state.val b.state.val) word k :=
        Game.holds_iff.mp (soundness (stateS_iff a.state b.state) G word k)
      have hStepSem : G.Holds (since a.state.val b.state.val) word (k + 1) ↔
          G.Holds b.state.val word (k + 1) ∨
            (G.Holds a.state.val word (k + 1) ∧ G.Holds (since a.state.val b.state.val) word k) := by
        simp only [Game.Holds, Game.HoldsWith]
        constructor
        · rintro ⟨t, ht, hbt, hat⟩
          by_cases hEq : t = k + 1
          · exact Or.inl (hEq ▸ hbt)
          · exact Or.inr ⟨hat (k + 1) (by omega) (Nat.le_refl _),
              t, by omega, hbt, fun j hj1 hj2 => hat j hj1 (by omega)⟩
        · rintro (hb1 | ⟨ha1, t, ht, hbt, hat⟩)
          · exact ⟨k + 1, Nat.le_refl _, hb1, fun j h1 h2 => by omega⟩
          · refine ⟨t, by omega, hbt, fun j hj1 hj2 => ?_⟩
            by_cases hEq : j = k + 1
            · exact hEq ▸ ha1
            · exact hat j hj1 (by omega)
      rw [hSound1, hStepSem, ← hSound0, hIHb (k + 1), hIHa (k + 1), ihk]
      exact (edge_s_step (nd k).cube_mem (nd (k + 1)).cube_mem (S.treeGame_edge root word k)
        a.state b.state haBase hbBase hsBase).symm

end ModelConstruction

/-! ### Lemma 11.1: Truth Lemma and Original-Language Weak Completeness (Section 11.2) -/

section TruthLemma
variable {n : Nat}
local notation "F" => Formula n

/-- Soundness bridge from a fair tracked run of `pkg` on a path `v` in `treeGame` to truth
    of `T.targetFormula` (when `isNeg = false`) or `neg T.targetFormula` (when `isNeg = true`). -/
private theorem fair_run_implies_target
    {S : SteppedRequestSystem n} (root : Vertex S.base)
    {T : LinearFutureTarget n} (pkg : AutomatonPackage n T)
    (isNeg : Bool)
    (v : (S.treeGame.{u} root).Path) (start stable : Nat)
    (hStartLe : start ≤ stable)
    (rSeq : Nat → Fin pkg.numRanks)
    (hInit : (S.treeGame.{u} root).Holds (pkg.initRank (rSeq start)).state.val v start)
    (hStep : ∀ t, start ≤ t →
      (S.treeGame.{u} root).Holds (pkg.dStep (rSeq t) (rSeq (t + 1))).state.val v t)
    (hStableEq : ∀ t, stable ≤ t → rSeq t = rSeq stable)
    (hNoDrop : ∀ t, stable ≤ t →
      ¬ (S.treeGame.{u} root).Holds (pkg.dDrop (rSeq stable)).state.val v t)
    (hFair : ∀ pq ∈ pkg.signedStreett isNeg (rSeq stable),
      InfinitelyOften (fun t => (S.treeGame.{u} root).Holds pq.1.state.val v t) →
      InfinitelyOften (fun t => (S.treeGame.{u} root).Holds pq.2.state.val v t)) :
    (S.treeGame.{u} root).Holds (if isNeg then neg T.targetFormula else T.targetFormula) v start := by
  let G := S.treeGame.{u} root
  -- 1. Streett tail holds at `stable`
  have hTail : G.Holds (streettTail (pkg.signedStreett isNeg (rSeq stable))) v stable :=
    (holds_streettTail_iff G _ v stable).mpr hFair
  -- 2. `G ¬dDrop` holds at `stable`
  have hAlwaysNoDrop : G.Holds (always (neg (pkg.dDrop (rSeq stable)).state.val)) v stable := by
    simp only [Expr.always, Expr.neg, Expr.top, Game.Holds, Game.HoldsWith]
    rintro ⟨t, ht, hdt, _⟩
    exact hdt (hNoDrop t ht)
  -- 3. By soundness of `signed_tail_equiv`, `signedPsi isNeg (rSeq stable)` holds at `stable`
  have hPsiStable : G.Holds (pkg.signedPsi isNeg (rSeq stable)) v stable := by
    have hSound := Game.holds_imp.mp (soundness (pkg.signed_tail_equiv isNeg (rSeq stable)) G v stable)
    exact (Game.holds_iff.mp (hSound hAlwaysNoDrop)).mpr hTail
  -- 4. Pull `signedPsi` back from `stable` to `start` using soundness of `signed_dStep_residual`
  have hPull : ∀ d, start + d ≤ stable →
      (G.Holds (pkg.signedPsi isNeg (rSeq (start + d))) v (start + d) ↔
       G.Holds (pkg.signedPsi isNeg (rSeq stable)) v stable) := by
    intro d
    -- Induct on `stable - (start + d)`
    suffices ∀ m k, start ≤ k → k + m = stable →
        (G.Holds (pkg.signedPsi isNeg (rSeq k)) v k ↔
         G.Holds (pkg.signedPsi isNeg (rSeq stable)) v stable) by
      intro hle
      exact this (stable - (start + d)) (start + d) (Nat.le_add_right _ _) (by omega)
    intro m
    induction m with
    | zero =>
      intro k _ hEq
      have hks : k = stable := by omega
      subst hks; exact Iff.rfl
    | succ m ih =>
      intro k hle hEq
      have hRes := Game.holds_imp.mp
        (soundness (pkg.signed_dStep_residual isNeg (rSeq k) (rSeq (k + 1))) G v k) (hStep k hle)
      have hStepIff : G.Holds (pkg.signedPsi isNeg (rSeq k)) v k ↔
          G.Holds (pkg.signedPsi isNeg (rSeq (k + 1))) v (k + 1) := Game.holds_iff.mp hRes
      exact hStepIff.trans (ih (k + 1) (by omega) (by omega))
  have hPsiStart : G.Holds (pkg.signedPsi isNeg (rSeq start)) v start :=
    (hPull 0 (by omega)).mpr hPsiStable
  -- 5. By soundness of `initRank_equiv`, `signedPsi` at `start` equals `targetFormula` (or its negation)
  have hInitSound := Game.holds_iff.mp
    (Game.holds_imp.mp (soundness (pkg.initRank_equiv (rSeq start)) G v start) hInit)
  cases isNeg
  · exact hInitSound.mp hPsiStart
  · intro hT
    exact hPsiStart (hInitSound.mpr hT)

/-- Helper: extract a positive family index for `(C, a, isNeg=false)` from `posFamilies`. -/
private theorem exists_posFamily_direct (prov : AutomatonProvider n)
    (cans : List (Coalition n × { a : F // a.hasPast = false }))
    {C : Coalition n} {a : { a : F // a.hasPast = false }}
    (hMem : (C, a) ∈ cans) :
    ∃ fi : Fin (posFamilies prov cans).length,
      (posFamilies prov cans)[fi] =
        ⟨.direct, C, (fun h => by cases h), false, extractTarget a.val a.property, prov (extractTarget a.val a.property)⟩ := by
  have hIn : (⟨.direct, C, (fun h => by cases h), false,
      extractTarget a.val a.property, prov (extractTarget a.val a.property)⟩ : Family n) ∈ posFamilies prov cans := by
    apply List.mem_flatMap.mpr
    refine ⟨(C, a), hMem, ?_⟩
    dsimp only
    split <;> simp
  obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hIn
  exact ⟨⟨k, hk⟩, hEq⟩

/-- Helper: extract the normalized positive family index for `(grand n, a, isNeg=true)` from `posFamilies`. -/
private theorem exists_posFamily_negGrand (prov : AutomatonProvider n)
    (cans : List (Coalition n × { a : F // a.hasPast = false }))
    {a : { a : F // a.hasPast = false }}
    (hMem : (Effectivity.grand n, a) ∈ cans) :
    ∃ fi : Fin (posFamilies prov cans).length,
      (posFamilies prov cans)[fi] =
        ⟨.direct, 0, (fun h => by cases h), true, extractTarget a.val a.property, prov (extractTarget a.val a.property)⟩ := by
  have hIn : (⟨.direct, 0, (fun h => by cases h), true,
      extractTarget a.val a.property, prov (extractTarget a.val a.property)⟩ : Family n) ∈ posFamilies prov cans := by
    apply List.mem_flatMap.mpr
    refine ⟨(Effectivity.grand n, a), hMem, ?_⟩
    simp
  obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hIn
  exact ⟨⟨k, hk⟩, hEq⟩

/-- Helper: extract a negative family index for `(C, a, isNeg=true)` when `C ≠ grand n` from `negFamilies`. -/
private theorem exists_negFamily (prov : AutomatonProvider n)
    (cans : List (Coalition n × { a : F // a.hasPast = false }))
    {C : Coalition n} {a : { a : F // a.hasPast = false }}
    (hNe : C ≠ Effectivity.grand n) (hMem : (C, a) ∈ cans) :
    ∃ fi : Fin (negFamilies prov cans).length,
      (negFamilies prov cans)[fi] =
        ⟨.dual, C, fun _ => hNe, true, extractTarget a.val a.property, prov (extractTarget a.val a.property)⟩ := by
  have hIn : (⟨.dual, C, fun _ => hNe, true,
      extractTarget a.val a.property, prov (extractTarget a.val a.property)⟩ : Family n) ∈ negFamilies prov cans := by
    apply List.mem_flatMap.mpr
    refine ⟨(C, a), hMem, ?_⟩
    simp [hNe]
  obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hIn
  exact ⟨⟨k, hk⟩, hEq⟩

private theorem nextFamId_ranked {fams : List (Family n)} (t : F) (rid : RankedId fams) :
    nextFamId t (rankedToFin rid) = rankedToFin ⟨rid.fam, nextRank (fams[rid.fam]).pkg t rid.rank⟩ :=
  ranked_eval (fun r : RankedId fams => rankedToFin ⟨r.fam, nextRank (fams[r.fam]).pkg t r.rank⟩) rid

private theorem pos_spec_ranked (prov : AutomatonProvider n) (goal : F) (hGoalNoPast : goal.hasPast = false)
    (rid : RankedId (posFamilies prov (canSubformulas goal hGoalNoPast))) :
    (buildSystem prov goal hGoalNoPast).sys.spec (.inl (rankedToFin rid)) = fam_toSpec rid :=
  ranked_eval fam_toSpec rid

private theorem neg_spec_ranked (prov : AutomatonProvider n) (goal : F) (hGoalNoPast : goal.hasPast = false)
    (rid : RankedId (negFamilies prov (canSubformulas goal hGoalNoPast))) :
    (buildSystem prov goal hGoalNoPast).sys.spec (.inr (rankedToFin rid)) = fam_toSpec rid :=
  ranked_eval fam_toSpec rid

/-- Clean cast-free bridge for a tracked positive-family request along a path `v` in `buildSystem`. -/
private theorem pos_family_fair_implies_target (prov : AutomatonProvider n)
    (goal : F) (hGoalNoPast : goal.hasPast = false)
    (root : Vertex (buildSystem prov goal hGoalNoPast).base)
    (fi : Fin (posFamilies prov (canSubformulas goal hGoalNoPast)).length)
    (r0 : Fin ((posFamilies prov (canSubformulas goal hGoalNoPast))[fi]).pkg.numRanks)
    (v : ((buildSystem prov goal hGoalNoPast).treeGame.{u} root).Path)
    (k stable : Nat) (hStLe : k ≤ stable)
    (reqSeq : Nat → (buildSystem prov goal hGoalNoPast).sys.ReqId)
    (hReqStart : reqSeq k = .inl (rankedToFin ⟨fi, r0⟩))
    (hReqStep : ∀ t, k ≤ t →
      reqSeq (t + 1) = (buildSystem prov goal hGoalNoPast).nextReq
        ((buildSystem prov goal hGoalNoPast).nodeAt root (v.val t).down).cube (reqSeq t))
    (hStConst : ∀ t, stable ≤ t → reqSeq t = reqSeq stable ∧
      ¬ Member ((buildSystem prov goal hGoalNoPast).nodeAt root (v.val t).down).cube
          ((buildSystem prov goal hGoalNoPast).sys.spec (reqSeq stable)).d.val)
    (hFair : ∀ idx : Fin ((buildSystem prov goal hGoalNoPast).sys.spec (reqSeq stable)).streett.length,
      let it : (buildSystem prov goal hGoalNoPast).sys.Item := ⟨reqSeq stable, idx⟩
      InfinitelyOften (fun t => Member ((buildSystem prov goal hGoalNoPast).nodeAt root (v.val t).down).cube
        ((buildSystem prov goal hGoalNoPast).sys.itemP it).val) →
      InfinitelyOften (fun t => Member ((buildSystem prov goal hGoalNoPast).nodeAt root (v.val t).down).cube
        ((buildSystem prov goal hGoalNoPast).sys.itemQ it).val))
    (hInitMem : Member ((buildSystem prov goal hGoalNoPast).nodeAt root (v.val k).down).cube
      (((posFamilies prov (canSubformulas goal hGoalNoPast))[fi]).pkg.initRank r0).state.val)
    (hTestTruth : ∀ (τ : Test n),
      τ ∈ ((posFamilies prov (canSubformulas goal hGoalNoPast))[fi]).pkg.allTests →
      (∀ f ∈ τ.leaves, f ∈ ((posFamilies prov (canSubformulas goal hGoalNoPast))[fi]).target.inputs) →
      ∀ t, ((buildSystem prov goal hGoalNoPast).treeGame.{u} root).Holds τ.state.val v t ↔
        Member ((buildSystem prov goal hGoalNoPast).nodeAt root (v.val t).down).cube τ.state.val)
    (hTestInBase : ∀ (τ : Test n),
      τ ∈ ((posFamilies prov (canSubformulas goal hGoalNoPast))[fi]).pkg.allTests →
      τ.state.val ∈ (buildSystem prov goal hGoalNoPast).base) :
    let fam := (posFamilies prov (canSubformulas goal hGoalNoPast))[fi]
    ((buildSystem prov goal hGoalNoPast).treeGame.{u} root).Holds
      (if fam.isNeg then neg fam.target.targetFormula else fam.target.targetFormula) v k := by
  let S := buildSystem prov goal hGoalNoPast
  let posFams := posFamilies prov (canSubformulas goal hGoalNoPast)
  let fam := posFams[fi]
  have hTrack : ∀ t, k ≤ t → ∃ r : Fin fam.pkg.numRanks, reqSeq t = .inl (rankedToFin ⟨fi, r⟩) := by
    intro t ht
    induction t with
    | zero =>
      have h0 : k = 0 := by omega
      subst h0
      exact ⟨r0, hReqStart⟩
    | succ t iht =>
      by_cases hEq : k = t + 1
      · subst hEq; exact ⟨r0, hReqStart⟩
      · obtain ⟨rt, hrt⟩ := iht (by omega)
        refine ⟨nextRank fam.pkg (S.nodeAt root (v.val t).down).cube rt, ?_⟩
        rw [hReqStep t (by omega), hrt]
        exact congrArg Sum.inl (nextFamId_ranked _ ⟨fi, rt⟩)
  let rSeq (t : Nat) : Fin fam.pkg.numRanks :=
    if ht : k ≤ t then Classical.choose (hTrack t ht) else r0
  have hrSpec (t : Nat) (ht : k ≤ t) : reqSeq t = .inl (rankedToFin ⟨fi, rSeq t⟩) := by
    simp only [rSeq, dite_eq_left ht]; exact Classical.choose_spec (hTrack t ht)
  have hFinInj : ∀ {r1 r2 : Fin fam.pkg.numRanks},
      (Sum.inl (rankedToFin (fams := posFams) ⟨fi, r1⟩) : S.sys.ReqId) = .inl (rankedToFin ⟨fi, r2⟩) →
      r1 = r2 := by
    intro r1 r2 h
    have h1 := congrArg (fun x : Fin (allRankedIds posFams).length => (allRankedIds posFams)[x.val]) (Sum.inl.inj h)
    simp only [rankedToFin_getElem] at h1
    injection h1
  have hrStart : rSeq k = r0 := hFinInj ((hrSpec k (Nat.le_refl _)).symm.trans hReqStart)
  apply fair_run_implies_target root fam.pkg fam.isNeg v k stable hStLe rSeq
  · rw [hrStart]
    exact (hTestTruth _ (List.mem_flatMap.mpr ⟨r0, List.mem_finRange _, List.mem_cons_self⟩)
      (fam.pkg.initRank_leaves r0) k).mpr hInitMem
  · intro t ht
    have hStepT := hReqStep t ht
    rw [hrSpec t ht, hrSpec (t + 1) (by omega)] at hStepT
    have hStepT' : (Sum.inl (rankedToFin (fams := posFams) ⟨fi, rSeq (t + 1)⟩) : S.sys.ReqId) =
        .inl (rankedToFin ⟨fi, nextRank fam.pkg (S.nodeAt root (v.val t).down).cube (rSeq t)⟩) :=
      hStepT.trans (congrArg Sum.inl (nextFamId_ranked _ ⟨fi, rSeq t⟩))
    have hNextEq : rSeq (t + 1) = nextRank fam.pkg (S.nodeAt root (v.val t).down).cube (rSeq t) :=
      hFinInj hStepT'
    rw [hNextEq]
    apply (hTestTruth _ (mem_allTests_dStep fam.pkg _ _) (fam.pkg.dStep_leaves _ _) t).mpr
    exact nextRank_member_dStep fam.pkg
      (fun r s => hTestInBase _ (mem_allTests_dStep fam.pkg r s))
      (fun r => hTestInBase _ (mem_allTests_dDrop fam.pkg r))
      (S.nodeAt root (v.val t).down).cube_mem (S.nodeAt root (v.val t).down).cube_cons (rSeq t)
  · intro t ht
    exact hFinInj ((hrSpec t (by omega)).symm.trans ((hStConst t ht).1.trans (hrSpec stable hStLe)))
  · intro t ht hH
    have hnd := (hStConst t ht).2
    have hSpecEq : S.sys.spec (reqSeq stable) = fam_toSpec (fams := posFams) ⟨fi, rSeq stable⟩ := by
      rw [hrSpec stable hStLe]; exact pos_spec_ranked prov goal hGoalNoPast ⟨fi, rSeq stable⟩
    rw [hSpecEq] at hnd
    exact hnd ((hTestTruth _ (mem_allTests_dDrop fam.pkg _) (fam.pkg.dDrop_leaves _) t).mp hH)
  · intro pq hpq hpInf
    obtain ⟨idx, hIdxLt, hIdxEq⟩ := List.mem_iff_getElem.mp hpq
    have hSpecEq : S.sys.spec (reqSeq stable) = fam_toSpec (fams := posFams) ⟨fi, rSeq stable⟩ := by
      rw [hrSpec stable hStLe]; exact pos_spec_ranked prov goal hGoalNoPast ⟨fi, rSeq stable⟩
    have hLen : idx < (S.sys.spec (reqSeq stable)).streett.length := by
      rw [hSpecEq]
      simpa only [fam_toSpec, AutomatonPackage.toRequestSpec, List.length_map] using hIdxLt
    have hFairIdx := hFair ⟨idx, hLen⟩
    have hStreettEq : (S.sys.spec (reqSeq stable)).streett =
        (fam.pkg.signedStreett fam.isNeg (rSeq stable)).map fun x => (x.1.state, x.2.state) := by
      rw [hSpecEq]; rfl
    have hPEq : (S.sys.itemP ⟨reqSeq stable, ⟨idx, hLen⟩⟩).val = pq.1.state.val := by
      simp only [RequestSystem.itemP]
      have h1 : (S.sys.spec (reqSeq stable)).streett[idx]'hLen = (pq.1.state, pq.2.state) := by
        have := congrArg (fun l => l[idx]?) hStreettEq
        simp only [List.getElem?_eq_getElem hLen, List.getElem?_map,
          List.getElem?_eq_getElem hIdxLt, Option.map_some, Option.some.injEq, hIdxEq] at this
        exact this
      exact congrArg (fun p => p.1.val) h1
    have hQEq : (S.sys.itemQ ⟨reqSeq stable, ⟨idx, hLen⟩⟩).val = pq.2.state.val := by
      simp only [RequestSystem.itemQ]
      have h1 : (S.sys.spec (reqSeq stable)).streett[idx]'hLen = (pq.1.state, pq.2.state) := by
        have := congrArg (fun l => l[idx]?) hStreettEq
        simp only [List.getElem?_eq_getElem hLen, List.getElem?_map,
          List.getElem?_eq_getElem hIdxLt, Option.map_some, Option.some.injEq, hIdxEq] at this
        exact this
      exact congrArg (fun p => p.2.val) h1
    have hLeavesPQ : (∀ f ∈ pq.1.leaves, f ∈ fam.target.inputs) ∧ (∀ f ∈ pq.2.leaves, f ∈ fam.target.inputs) := by
      cases hN : fam.isNeg
      · rw [AutomatonPackage.signedStreett, hN] at hpq; exact fam.pkg.posStreett_leaves _ pq hpq
      · rw [AutomatonPackage.signedStreett, hN] at hpq; exact fam.pkg.negStreett_leaves _ pq hpq
    have hTestsPQ := mem_allTests_streett fam.pkg fam.isNeg (rSeq stable) pq hpq
    have hpMem : InfinitelyOften (fun t => Member (S.nodeAt root (v.val t).down).cube
        (S.sys.itemP ⟨reqSeq stable, ⟨idx, hLen⟩⟩).val) := by
      rw [hPEq]
      intro M; obtain ⟨t, ht, hH⟩ := hpInf M
      exact ⟨t, ht, (hTestTruth pq.1 hTestsPQ.1 hLeavesPQ.1 t).mp hH⟩
    have hqMem := hFairIdx hpMem
    rw [hQEq] at hqMem
    intro M; obtain ⟨t, ht, hM⟩ := hqMem M
    exact ⟨t, ht, (hTestTruth pq.2 hTestsPQ.2 hLeavesPQ.2 t).mpr hM⟩

/-- Clean cast-free bridge for a tracked negative-family request along a path `v` in `buildSystem`. -/
private theorem neg_family_fair_implies_target (prov : AutomatonProvider n)
    (goal : F) (hGoalNoPast : goal.hasPast = false)
    (root : Vertex (buildSystem prov goal hGoalNoPast).base)
    (fi : Fin (negFamilies prov (canSubformulas goal hGoalNoPast)).length)
    (r0 : Fin ((negFamilies prov (canSubformulas goal hGoalNoPast))[fi]).pkg.numRanks)
    (v : ((buildSystem prov goal hGoalNoPast).treeGame.{u} root).Path)
    (k stable : Nat) (hStLe : k ≤ stable)
    (reqSeq : Nat → (buildSystem prov goal hGoalNoPast).sys.ReqId)
    (hReqStart : reqSeq k = .inr (rankedToFin ⟨fi, r0⟩))
    (hReqStep : ∀ t, k ≤ t →
      reqSeq (t + 1) = (buildSystem prov goal hGoalNoPast).nextReq
        ((buildSystem prov goal hGoalNoPast).nodeAt root (v.val t).down).cube (reqSeq t))
    (hStConst : ∀ t, stable ≤ t → reqSeq t = reqSeq stable ∧
      ¬ Member ((buildSystem prov goal hGoalNoPast).nodeAt root (v.val t).down).cube
          ((buildSystem prov goal hGoalNoPast).sys.spec (reqSeq stable)).d.val)
    (hFair : ∀ idx : Fin ((buildSystem prov goal hGoalNoPast).sys.spec (reqSeq stable)).streett.length,
      let it : (buildSystem prov goal hGoalNoPast).sys.Item := ⟨reqSeq stable, idx⟩
      InfinitelyOften (fun t => Member ((buildSystem prov goal hGoalNoPast).nodeAt root (v.val t).down).cube
        ((buildSystem prov goal hGoalNoPast).sys.itemP it).val) →
      InfinitelyOften (fun t => Member ((buildSystem prov goal hGoalNoPast).nodeAt root (v.val t).down).cube
        ((buildSystem prov goal hGoalNoPast).sys.itemQ it).val))
    (hInitMem : Member ((buildSystem prov goal hGoalNoPast).nodeAt root (v.val k).down).cube
      (((negFamilies prov (canSubformulas goal hGoalNoPast))[fi]).pkg.initRank r0).state.val)
    (hTestTruth : ∀ (τ : Test n),
      τ ∈ ((negFamilies prov (canSubformulas goal hGoalNoPast))[fi]).pkg.allTests →
      (∀ f ∈ τ.leaves, f ∈ ((negFamilies prov (canSubformulas goal hGoalNoPast))[fi]).target.inputs) →
      ∀ t, ((buildSystem prov goal hGoalNoPast).treeGame.{u} root).Holds τ.state.val v t ↔
        Member ((buildSystem prov goal hGoalNoPast).nodeAt root (v.val t).down).cube τ.state.val)
    (hTestInBase : ∀ (τ : Test n),
      τ ∈ ((negFamilies prov (canSubformulas goal hGoalNoPast))[fi]).pkg.allTests →
      τ.state.val ∈ (buildSystem prov goal hGoalNoPast).base) :
    let fam := (negFamilies prov (canSubformulas goal hGoalNoPast))[fi]
    ((buildSystem prov goal hGoalNoPast).treeGame.{u} root).Holds
      (if fam.isNeg then neg fam.target.targetFormula else fam.target.targetFormula) v k := by
  let S := buildSystem prov goal hGoalNoPast
  let negFams := negFamilies prov (canSubformulas goal hGoalNoPast)
  let fam := negFams[fi]
  have hTrack : ∀ t, k ≤ t → ∃ r : Fin fam.pkg.numRanks, reqSeq t = .inr (rankedToFin ⟨fi, r⟩) := by
    intro t ht
    induction t with
    | zero =>
      have h0 : k = 0 := by omega
      subst h0
      exact ⟨r0, hReqStart⟩
    | succ t iht =>
      by_cases hEq : k = t + 1
      · subst hEq; exact ⟨r0, hReqStart⟩
      · obtain ⟨rt, hrt⟩ := iht (by omega)
        refine ⟨nextRank fam.pkg (S.nodeAt root (v.val t).down).cube rt, ?_⟩
        rw [hReqStep t (by omega), hrt]
        exact congrArg Sum.inr (nextFamId_ranked _ ⟨fi, rt⟩)
  let rSeq (t : Nat) : Fin fam.pkg.numRanks :=
    if ht : k ≤ t then Classical.choose (hTrack t ht) else r0
  have hrSpec (t : Nat) (ht : k ≤ t) : reqSeq t = .inr (rankedToFin ⟨fi, rSeq t⟩) := by
    simp only [rSeq, dite_eq_left ht]; exact Classical.choose_spec (hTrack t ht)
  have hFinInj : ∀ {r1 r2 : Fin fam.pkg.numRanks},
      (Sum.inr (rankedToFin (fams := negFams) ⟨fi, r1⟩) : S.sys.ReqId) = .inr (rankedToFin ⟨fi, r2⟩) →
      r1 = r2 := by
    intro r1 r2 h
    have h1 := congrArg (fun x : Fin (allRankedIds negFams).length => (allRankedIds negFams)[x.val]) (Sum.inr.inj h)
    simp only [rankedToFin_getElem] at h1
    injection h1
  have hrStart : rSeq k = r0 := hFinInj ((hrSpec k (Nat.le_refl _)).symm.trans hReqStart)
  apply fair_run_implies_target root fam.pkg fam.isNeg v k stable hStLe rSeq
  · rw [hrStart]
    exact (hTestTruth _ (List.mem_flatMap.mpr ⟨r0, List.mem_finRange _, List.mem_cons_self⟩)
      (fam.pkg.initRank_leaves r0) k).mpr hInitMem
  · intro t ht
    have hStepT := hReqStep t ht
    rw [hrSpec t ht, hrSpec (t + 1) (by omega)] at hStepT
    have hStepT' : (Sum.inr (rankedToFin (fams := negFams) ⟨fi, rSeq (t + 1)⟩) : S.sys.ReqId) =
        .inr (rankedToFin ⟨fi, nextRank fam.pkg (S.nodeAt root (v.val t).down).cube (rSeq t)⟩) :=
      hStepT.trans (congrArg Sum.inr (nextFamId_ranked _ ⟨fi, rSeq t⟩))
    have hNextEq : rSeq (t + 1) = nextRank fam.pkg (S.nodeAt root (v.val t).down).cube (rSeq t) :=
      hFinInj hStepT'
    rw [hNextEq]
    apply (hTestTruth _ (mem_allTests_dStep fam.pkg _ _) (fam.pkg.dStep_leaves _ _) t).mpr
    exact nextRank_member_dStep fam.pkg
      (fun r s => hTestInBase _ (mem_allTests_dStep fam.pkg r s))
      (fun r => hTestInBase _ (mem_allTests_dDrop fam.pkg r))
      (S.nodeAt root (v.val t).down).cube_mem (S.nodeAt root (v.val t).down).cube_cons (rSeq t)
  · intro t ht
    exact hFinInj ((hrSpec t (by omega)).symm.trans ((hStConst t ht).1.trans (hrSpec stable hStLe)))
  · intro t ht hH
    have hnd := (hStConst t ht).2
    have hSpecEq : S.sys.spec (reqSeq stable) = fam_toSpec (fams := negFams) ⟨fi, rSeq stable⟩ := by
      rw [hrSpec stable hStLe]; exact neg_spec_ranked prov goal hGoalNoPast ⟨fi, rSeq stable⟩
    rw [hSpecEq] at hnd
    exact hnd ((hTestTruth _ (mem_allTests_dDrop fam.pkg _) (fam.pkg.dDrop_leaves _) t).mp hH)
  · intro pq hpq hpInf
    obtain ⟨idx, hIdxLt, hIdxEq⟩ := List.mem_iff_getElem.mp hpq
    have hSpecEq : S.sys.spec (reqSeq stable) = fam_toSpec (fams := negFams) ⟨fi, rSeq stable⟩ := by
      rw [hrSpec stable hStLe]; exact neg_spec_ranked prov goal hGoalNoPast ⟨fi, rSeq stable⟩
    have hLen : idx < (S.sys.spec (reqSeq stable)).streett.length := by
      rw [hSpecEq]
      simpa only [fam_toSpec, AutomatonPackage.toRequestSpec, List.length_map] using hIdxLt
    have hFairIdx := hFair ⟨idx, hLen⟩
    have hStreettEq : (S.sys.spec (reqSeq stable)).streett =
        (fam.pkg.signedStreett fam.isNeg (rSeq stable)).map fun x => (x.1.state, x.2.state) := by
      rw [hSpecEq]; rfl
    have hPEq : (S.sys.itemP ⟨reqSeq stable, ⟨idx, hLen⟩⟩).val = pq.1.state.val := by
      simp only [RequestSystem.itemP]
      have h1 : (S.sys.spec (reqSeq stable)).streett[idx]'hLen = (pq.1.state, pq.2.state) := by
        have := congrArg (fun l => l[idx]?) hStreettEq
        simp only [List.getElem?_eq_getElem hLen, List.getElem?_map,
          List.getElem?_eq_getElem hIdxLt, Option.map_some, Option.some.injEq, hIdxEq] at this
        exact this
      exact congrArg (fun p => p.1.val) h1
    have hQEq : (S.sys.itemQ ⟨reqSeq stable, ⟨idx, hLen⟩⟩).val = pq.2.state.val := by
      simp only [RequestSystem.itemQ]
      have h1 : (S.sys.spec (reqSeq stable)).streett[idx]'hLen = (pq.1.state, pq.2.state) := by
        have := congrArg (fun l => l[idx]?) hStreettEq
        simp only [List.getElem?_eq_getElem hLen, List.getElem?_map,
          List.getElem?_eq_getElem hIdxLt, Option.map_some, Option.some.injEq, hIdxEq] at this
        exact this
      exact congrArg (fun p => p.2.val) h1
    have hLeavesPQ : (∀ f ∈ pq.1.leaves, f ∈ fam.target.inputs) ∧ (∀ f ∈ pq.2.leaves, f ∈ fam.target.inputs) := by
      cases hN : fam.isNeg
      · rw [AutomatonPackage.signedStreett, hN] at hpq; exact fam.pkg.posStreett_leaves _ pq hpq
      · rw [AutomatonPackage.signedStreett, hN] at hpq; exact fam.pkg.negStreett_leaves _ pq hpq
    have hTestsPQ := mem_allTests_streett fam.pkg fam.isNeg (rSeq stable) pq hpq
    have hpMem : InfinitelyOften (fun t => Member (S.nodeAt root (v.val t).down).cube
        (S.sys.itemP ⟨reqSeq stable, ⟨idx, hLen⟩⟩).val) := by
      rw [hPEq]
      intro M; obtain ⟨t, ht, hH⟩ := hpInf M
      exact ⟨t, ht, (hTestTruth pq.1 hTestsPQ.1 hLeavesPQ.1 t).mp hH⟩
    have hqMem := hFairIdx hpMem
    rw [hQEq] at hqMem
    intro M; obtain ⟨t, ht, hM⟩ := hqMem M
    exact ⟨t, ht, (hTestTruth pq.2 hTestsPQ.2 hLeavesPQ.2 t).mpr hM⟩

/-- Helper: pick an initial rank `r0` for any family `fam` whose tests are in `S.base`. -/
private theorem exists_initRank_member {S : SteppedRequestSystem n} (u : SteppedRequestSystem.TreeNode S)
    {T : LinearFutureTarget n} (pkg : AutomatonPackage n T)
    (hInitInBase : ∀ r : Fin pkg.numRanks, (pkg.initRank r).state.val ∈ S.base) :
    ∃ r0 : Fin pkg.numRanks, Member u.cube (pkg.initRank r0).state.val := by
  have hInitCov : Member u.cube (orList ((List.finRange pkg.numRanks).map fun r => (pkg.initRank r).state.val)) := by
    obtain ⟨v, hv, hCovV⟩ := assignment1 u.cube_cons pkg.initRank_cover
    obtain ⟨f, hf, hfv⟩ := (eval_orList v _).mp hCovV
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf
    have hmr := (decides u.cube_mem (hInitInBase r) v hv).mpr hfv
    intro w htw
    exact (eval_orList w _).mpr ⟨_, List.mem_map.mpr ⟨r, List.mem_finRange _, rfl⟩, hmr w htw⟩
  obtain ⟨f0, hf0, hMemInit0⟩ := member_orList_exists u.cube_mem u.cube_cons
    (fun f hf => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf; exact hInitInBase r) hInitCov
  obtain ⟨r0, _, rfl⟩ := List.mem_map.mp hf0
  exact ⟨r0, hMemInit0⟩

/-- Lemma 11.1 (Truth Lemma): for every original-language state subformula `χ` of `goal`,
    on every path `word` starting from the root `⟨[]⟩`, `treeGame.Holds χ word k` holds iff
    `Member (S.nodeAt root (word.val k).down).cube χ`. -/
theorem truth_lemma (prov : AutomatonProvider n) (goal : F) (hGoalNoPast : goal.hasPast = false)
    (root : Vertex (buildSystem prov goal hGoalNoPast).base)
    (hRootNotB : ¬ Member root.val (stateY ⟨top, rfl⟩).val) :
    ∀ χ : F, χ ∈ allSubformulas goal → Formula.isState χ = true →
      ∀ (word : ((buildSystem prov goal hGoalNoPast).treeGame.{u} root).Path),
        word.val 0 = ⟨[]⟩ → ∀ k,
          ((buildSystem prov goal hGoalNoPast).treeGame.{u} root).Holds χ word k ↔
            Member ((buildSystem prov goal hGoalNoPast).nodeAt root (word.val k).down).cube χ := by
  let S := buildSystem prov goal hGoalNoPast
  let G := S.treeGame.{u} root
  have hBaseB : (stateY ⟨top, rfl⟩).val ∈ S.base := by
    simp [S, buildSystem, buildReqSys, buildBase]
  have hSubInBase : ∀ f, f ∈ allSubformulas goal → Formula.isState f = true → f ∈ S.base := by
    intro f hf hs
    simp only [S, buildSystem, buildReqSys, buildBase, List.mem_append, List.mem_cons]
    left; left; right
    exact List.mem_filter.mpr ⟨hf, hs⟩
  suffices ∀ sz χ, exprSize χ ≤ sz → χ ∈ allSubformulas goal → Formula.isState χ = true →
      ∀ (word : G.Path), word.val 0 = ⟨[]⟩ → ∀ k,
        G.Holds χ word k ↔ Member (S.nodeAt root (word.val k).down).cube χ by
    intro χ hSub hSt word hW0 k
    exact this (exprSize χ) χ (Nat.le_refl _) hSub hSt word hW0 k
  intro sz
  induction sz with
  | zero =>
    intro χ hSz
    cases χ <;> simp [exprSize] at hSz
  | succ sz ih =>
    intro χ hSz hSub hSt word hW0 k
    let u := S.nodeAt root (word.val k).down
    cases χ with
    | atom p => rfl
    | bot =>
      constructor
      · intro h; exact h.elim
      · intro hMem
        obtain ⟨v, hv, _⟩ := assignment u.cube_cons [] (by simp)
        exact hMem v hv
    | neg a =>
      have haSt : Formula.isState a = true := hSt
      have haSub : a ∈ allSubformulas goal :=
        allSubformulas_trans hSub (List.mem_cons_of_mem _ (self_mem_allSubformulas a))
      have haSz : exprSize a ≤ sz := by simp [exprSize] at hSz; omega
      have hIH := ih a haSz haSub haSt word hW0 k
      change ¬ G.Holds a word k ↔ Member u.cube (neg a)
      rw [hIH, member_neg_iff u.cube_mem u.cube_cons (hSubInBase a haSub haSt)]
    | conj a b =>
      simp only [Formula.isState, Expr.isState, Bool.and_eq_true] at hSt
      have haSub : a ∈ allSubformulas goal :=
        allSubformulas_trans hSub (List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_allSubformulas a)))
      have hbSub : b ∈ allSubformulas goal :=
        allSubformulas_trans hSub (List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_allSubformulas b)))
      have haSz : exprSize a ≤ sz := by simp [exprSize] at hSz; omega
      have hbSz : exprSize b ≤ sz := by simp [exprSize] at hSz; omega
      have hIHa := ih a haSz haSub hSt.1 word hW0 k
      have hIHb := ih b hbSz hbSub hSt.2 word hW0 k
      change (G.Holds a word k ∧ G.Holds b word k) ↔ Member u.cube (conj a b)
      rw [hIHa, hIHb, member_conj_iff u.cube_mem u.cube_cons
        (hSubInBase a haSub hSt.1) (hSubInBase b hbSub hSt.2)]
    | nextTime _ | untilF _ _ | previous _ | since _ _ => cases hSt
    | can C α =>
      obtain ⟨hαNoPast, hInCans⟩ := canSubformulas_mem hGoalNoPast hSub
      let T := extractTarget α hαNoPast
      have hTeq : T.targetFormula = α := extractTarget_eq α hαNoPast
      have hLeafTruth : ∀ (v : G.Path), v.val 0 = ⟨[]⟩ → ∀ f ∈ T.inputs, ∀ t,
          G.Holds f.val v t ↔ Member (S.nodeAt root (v.val t).down).cube f.val := by
        intro v hv0 f hf t
        have hSizeLe := (extractTarget_inputs_size α hαNoPast f hf).1
        have hSubF : f.val ∈ allSubformulas goal :=
          allSubformulas_trans hSub (List.mem_cons_of_mem _ (extractTarget_inputs_subformula α hαNoPast f hf))
        have hSzF : exprSize f.val ≤ sz := by simp [exprSize] at hSz; omega
        exact ih f.val hSzF hSubF f.property v hv0 t
      have hPosFamTestsSub (fi : Fin (posFamilies prov (canSubformulas goal hGoalNoPast)).length)
          (τ : Test n) (hτ : τ ∈ (posFamilies prov (canSubformulas goal hGoalNoPast))[fi].pkg.allTests)
          (σ : Test n) (hσ : σ ∈ τ.allSubtests) : σ.state.val ∈ S.base :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨_, List.getElem_mem fi.isLt, List.mem_append_right _
            (List.mem_flatMap.mpr ⟨τ, hτ, List.mem_map.mpr ⟨σ, hσ, rfl⟩⟩)⟩))
      have hNegFamTestsSub (fi : Fin (negFamilies prov (canSubformulas goal hGoalNoPast)).length)
          (τ : Test n) (hτ : τ ∈ (negFamilies prov (canSubformulas goal hGoalNoPast))[fi].pkg.allTests)
          (σ : Test n) (hσ : σ ∈ τ.allSubtests) : σ.state.val ∈ S.base :=
        List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨_, List.getElem_mem fi.isLt, List.mem_append_right _
            (List.mem_flatMap.mpr ⟨τ, hτ, List.mem_map.mpr ⟨σ, hσ, rfl⟩⟩)⟩)
      constructor
      · -- (→) Contrapositive: `¬ Member u.cube (can C α) → ¬ G.Holds (can C α) word k`
        intro ⟨σ, hσ⟩
        apply Classical.byContradiction
        intro hNotMemCan
        have hMemNegCan : Member u.cube (neg (can C α)) :=
          (member_neg_iff u.cube_mem u.cube_cons (hSubInBase _ hSub rfl)).mpr hNotMemCan
        by_cases hGrand : C = Effectivity.grand n
        · subst hGrand
          obtain ⟨fiNG, hFiNG⟩ := exists_posFamily_negGrand prov (canSubformulas goal hGoalNoPast) hInCans
          let fam := (posFamilies prov (canSubformulas goal hGoalNoPast))[fiNG]
          have hFamTarget : fam.target = T := congrArg Family.target hFiNG
          have hFamNeg : fam.isNeg = true := congrArg Family.isNeg hFiNG
          have hFamCoal : fam.coal = 0 := congrArg Family.coal hFiNG
          have hFamPol : fam.pol = .direct := congrArg Family.pol hFiNG
          obtain ⟨r0, hMemInit0⟩ := exists_initRank_member u fam.pkg (fun r =>
            hPosFamTestsSub fiNG _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange _, List.mem_cons_self⟩)
              _ (Test.self_mem_allSubtests _))
          have hIff1 := op_extract_imp .direct (Effectivity.grand n) (fam.pkg.initRank r0).state
            (fam.pkg.initRank_equiv r0)
          have hIff2 := neg_grandCan_iff (fam.pkg.Psi r0)
          have hImpW : Proves (imp (conj (fam.pkg.initRank r0).state.val (neg (can (Effectivity.grand n) α)))
              (op fam.pol fam.coal (fam.pkg.signedPsi fam.isNeg r0))) := by
            rw [hFamPol, hFamCoal, hFamNeg, AutomatonPackage.signedPsi, if_pos rfl]
            rw [← hTeq, ← hFamTarget]
            exact fromTwo hIff1 hIff2 (by simp [op]; grind)
          let i0 : Fin S.numPos := rankedToFin ⟨fiNG, r0⟩
          have hSpec0 : S.posReq i0 = fam_toSpec (fams := posFamilies prov (canSubformulas goal hGoalNoPast)) ⟨fiNG, r0⟩ :=
            pos_spec_ranked prov goal hGoalNoPast ⟨fiNG, r0⟩
          have hW0Eq : (S.posReq i0).W.val = op fam.pol fam.coal (fam.pkg.signedPsi fam.isNeg r0) :=
            congrArg (fun sp => sp.W.val) hSpec0
          have hMemW0 : Member u.cube (S.posReq i0).W.val := by
            rw [hW0Eq]
            exact member_of_proves_imp u.cube_mem u.cube_cons (hW0Eq ▸ S.base_has_W (.inl i0))
              (fun v hv => (eval_conj ..).mpr ⟨hMemInit0 v hv, hMemNegCan v hv⟩) hImpW
          obtain ⟨v, hOutσ⟩ := Game.exists_outcome G word k (Effectivity.grand n) σ
          have hv0 : v.val 0 = ⟨[]⟩ := (hOutσ.1 0 (Nat.zero_le k)).trans hW0
          obtain ⟨σ0, hσ0⟩ := S.positive_strategy_fair root word k i0 hMemW0
          have hCoal0 : (S.posReq i0).coal = 0 :=
            (congrArg RequestSpec.coal hSpec0).trans hFamCoal
          obtain ⟨reqSeq, stable, hReqStart, hStLe, hReqStep, hStConst, hFair⟩ :=
            hσ0 v (hCoal0.symm ▸ Game.outcome_empty_of_sameHistory G word v k σ0 hOutσ.1)
          have hRes := pos_family_fair_implies_target prov goal hGoalNoPast root fiNG r0 v k stable hStLe
            reqSeq hReqStart hReqStep hStConst hFair
            (by simpa [S, fam, u, hOutσ.1 k (Nat.le_refl _)] using hMemInit0)
            (fun τ hτ hLv t => past_test_truth root hBaseB hRootNotB v hv0 τ
              (hPosFamTestsSub fiNG τ hτ) (fun f hf => hLeafTruth v hv0 f (hFamTarget ▸ hLv f hf)) t)
            (fun τ hτ => hPosFamTestsSub fiNG τ hτ _ (Test.self_mem_allSubtests _))
          dsimp only at hRes
          rw [hFamNeg, if_pos rfl, hFamTarget, hTeq] at hRes
          exact hRes (hσ v hOutσ)
        · obtain ⟨fiNeg, hFiNeg⟩ := exists_negFamily prov (canSubformulas goal hGoalNoPast) hGrand hInCans
          let fam := (negFamilies prov (canSubformulas goal hGoalNoPast))[fiNeg]
          have hFamTarget : fam.target = T := congrArg Family.target hFiNeg
          have hFamNeg : fam.isNeg = true := congrArg Family.isNeg hFiNeg
          have hFamCoal : fam.coal = C := congrArg Family.coal hFiNeg
          have hFamPol : fam.pol = .dual := congrArg Family.pol hFiNeg
          obtain ⟨r0, hMemInit0⟩ := exists_initRank_member u fam.pkg (fun r =>
            hNegFamTestsSub fiNeg _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange _, List.mem_cons_self⟩)
              _ (Test.self_mem_allSubtests _))
          have hIff1 := op_extract_imp .direct C (fam.pkg.initRank r0).state (fam.pkg.initRank_equiv r0)
          have hDbl : Proves (iffF (op .dual C (neg (fam.pkg.Psi r0))) (neg (can C (fam.pkg.Psi r0)))) := by
            have h1 := mapOp_iff .direct C (tautology (iffF (neg (neg (fam.pkg.Psi r0))) (fam.pkg.Psi r0)) (by simp))
            exact fromOne h1 (by simp [op, Expr.dual]; grind)
          have hImpW : Proves (imp (conj (fam.pkg.initRank r0).state.val (neg (can C α)))
              (op fam.pol fam.coal (fam.pkg.signedPsi fam.isNeg r0))) := by
            rw [hFamPol, hFamCoal, hFamNeg, AutomatonPackage.signedPsi, if_pos rfl]
            rw [← hTeq, ← hFamTarget]
            exact fromTwo hIff1 hDbl (by simp [op]; grind)
          let j0 : Fin S.numNeg := rankedToFin ⟨fiNeg, r0⟩
          have hSpec0 : S.negReq j0 = fam_toSpec (fams := negFamilies prov (canSubformulas goal hGoalNoPast)) ⟨fiNeg, r0⟩ :=
            neg_spec_ranked prov goal hGoalNoPast ⟨fiNeg, r0⟩
          have hW0Eq : (S.negReq j0).W.val = op fam.pol fam.coal (fam.pkg.signedPsi fam.isNeg r0) :=
            congrArg (fun sp => sp.W.val) hSpec0
          have hMemW0 : Member u.cube (S.negReq j0).W.val := by
            rw [hW0Eq]
            exact member_of_proves_imp u.cube_mem u.cube_cons (hW0Eq ▸ S.base_has_W (.inr j0))
              (fun v hv => (eval_conj ..).mpr ⟨hMemInit0 v hv, hMemNegCan v hv⟩) hImpW
          have hCoalNeg : (S.negReq j0).coal = C :=
            (congrArg RequestSpec.coal hSpec0).trans hFamCoal
          obtain ⟨v, reqSeq, stable, hOutNeg, hReqStart, hStLe, hReqStep, hStConst, hFair⟩ :=
            S.negative_counterpath_fair root word k j0 hMemW0 σ
          have hOutC : G.Outcome word k C σ v := hCoalNeg ▸ hOutNeg
          have hv0 : v.val 0 = ⟨[]⟩ := (hOutC.1 0 (Nat.zero_le k)).trans hW0
          have hRes := neg_family_fair_implies_target prov goal hGoalNoPast root fiNeg r0 v k stable hStLe
            reqSeq hReqStart hReqStep hStConst hFair
            (by simpa [S, fam, u, hOutC.1 k (Nat.le_refl _)] using hMemInit0)
            (fun τ hτ hLv t => past_test_truth root hBaseB hRootNotB v hv0 τ
              (hNegFamTestsSub fiNeg τ hτ) (fun f hf => hLeafTruth v hv0 f (hFamTarget ▸ hLv f hf)) t)
            (fun τ hτ => hNegFamTestsSub fiNeg τ hτ _ (Test.self_mem_allSubtests _))
          dsimp only at hRes
          rw [hFamNeg, if_pos rfl, hFamTarget, hTeq] at hRes
          exact hRes (hσ v hOutC)
      · -- (←) Positive direction: `Member u.cube (can C α) → G.Holds (can C α) word k`
        intro hMemCan
        obtain ⟨fiPos, hFiPos⟩ := exists_posFamily_direct prov (canSubformulas goal hGoalNoPast) hInCans
        let fam := (posFamilies prov (canSubformulas goal hGoalNoPast))[fiPos]
        have hFamTarget : fam.target = T := congrArg Family.target hFiPos
        have hFamNeg : fam.isNeg = false := congrArg Family.isNeg hFiPos
        have hFamCoal : fam.coal = C := congrArg Family.coal hFiPos
        have hFamPol : fam.pol = .direct := congrArg Family.pol hFiPos
        obtain ⟨r0, hMemInit0⟩ := exists_initRank_member u fam.pkg (fun r =>
          hPosFamTestsSub fiPos _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange _, List.mem_cons_self⟩)
            _ (Test.self_mem_allSubtests _))
        have hIff1 := op_extract_imp .direct C (fam.pkg.initRank r0).state (fam.pkg.initRank_equiv r0)
        have hImpW : Proves (imp (conj (fam.pkg.initRank r0).state.val (can C α))
            (op fam.pol fam.coal (fam.pkg.signedPsi fam.isNeg r0))) := by
          rw [hFamPol, hFamCoal, hFamNeg, AutomatonPackage.signedPsi, if_neg Bool.false_ne_true]
          rw [← hTeq, ← hFamTarget]
          exact fromOne hIff1 (by simp [op]; grind)
        let i0 : Fin S.numPos := rankedToFin ⟨fiPos, r0⟩
        have hSpec0 : S.posReq i0 = fam_toSpec (fams := posFamilies prov (canSubformulas goal hGoalNoPast)) ⟨fiPos, r0⟩ :=
          pos_spec_ranked prov goal hGoalNoPast ⟨fiPos, r0⟩
        have hW0Eq : (S.posReq i0).W.val = op fam.pol fam.coal (fam.pkg.signedPsi fam.isNeg r0) :=
          congrArg (fun sp => sp.W.val) hSpec0
        have hMemW0 : Member u.cube (S.posReq i0).W.val := by
          rw [hW0Eq]
          exact member_of_proves_imp u.cube_mem u.cube_cons (hW0Eq ▸ S.base_has_W (.inl i0))
            (fun v hv => (eval_conj ..).mpr ⟨hMemInit0 v hv, hMemCan v hv⟩) hImpW
        have hCoalPos : (S.posReq i0).coal = C :=
          (congrArg RequestSpec.coal hSpec0).trans hFamCoal
        obtain ⟨σ, hσ⟩ := S.positive_strategy_fair root word k i0 hMemW0
        refine ⟨σ, fun v hOutC => ?_⟩
        have hv0 : v.val 0 = ⟨[]⟩ := (hOutC.1 0 (Nat.zero_le k)).trans hW0
        obtain ⟨reqSeq, stable, hReqStart, hStLe, hReqStep, hStConst, hFair⟩ := hσ v (hCoalPos.symm ▸ hOutC)
        have hRes := pos_family_fair_implies_target prov goal hGoalNoPast root fiPos r0 v k stable hStLe
          reqSeq hReqStart hReqStep hStConst hFair
          (by simpa [S, fam, u, hOutC.1 k (Nat.le_refl _)] using hMemInit0)
          (fun τ hτ hLv t => past_test_truth root hBaseB hRootNotB v hv0 τ
            (hPosFamTestsSub fiPos τ hτ) (fun f hf => hLeafTruth v hv0 f (hFamTarget ▸ hLv f hf)) t)
          (fun τ hτ => hPosFamTestsSub fiPos τ hτ _ (Test.self_mem_allSubtests _))
        dsimp only at hRes
        rw [hFamNeg, if_neg Bool.false_ne_true, hFamTarget, hTeq] at hRes
        exact hRes

/-- Realization of any consistent original-language state formula at position `0` (standard semantics)
    and at some position `k` (history-preserving semantics), given an `AutomatonProvider`. -/
theorem orig_state_realization_given_provider (prov : AutomatonProvider n)
    (phi : F) (hState : Formula.isState phi = true) (hNoPast : phi.hasPast = false)
    (hCons : Consistent phi) :
    ∃ (game : Game.{u} n) (word : game.Path), game.Holds phi word 0 := by
  let goal := somePath (eventually phi)
  have hGoalNoPast : goal.hasPast = false := by
    simp [goal, somePath, allPaths, eventually, top, Expr.hasPast, hNoPast]
  have hGoalState : Formula.isState goal = true := rfl
  let S := buildSystem prov goal hGoalNoPast
  have hConsOrigin : Consistent (conj (neg (previous top)) goal) :=
    consistent_origin_EF hCons
  have hConsOriginState : Consistent (conj (neg (stateY ⟨top, rfl⟩).val) goal) := by
    have hIff := stateY_iff (⟨top, rfl⟩ : Formula.State n)
    exact hConsOrigin.consequence (fromOne hIff (by simp; grind))
  -- Extract a consistent cube `root ∈ cubes S.base` consistent with `¬stateY top ∧ goal`!
  have hExRoot : ∃ t ∈ cubes S.base, Consistent (conj t (conj (neg (stateY ⟨top, rfl⟩).val) goal)) := by
    apply Classical.byContradiction
    intro hNone
    have hAll : ∀ t ∈ cubes S.base, Proves (imp (conj (neg (stateY ⟨top, rfl⟩).val) goal) (neg t)) := by
      intro t ht
      have hIncons : ¬ Consistent (conj t (conj (neg (stateY ⟨top, rfl⟩).val) goal)) :=
        fun hc => hNone ⟨t, ht, hc⟩
      have hNeg : Proves (neg (conj t (conj (neg (stateY ⟨top, rfl⟩).val) goal))) :=
        Classical.not_not.mp hIncons
      exact fromOne hNeg (by simp; grind)
    have hNegCover : Proves (imp (conj (neg (stateY ⟨top, rfl⟩).val) goal) (neg (orList (cubes S.base)))) := by
      apply consequence ((cubes S.base).map fun t => imp (conj (neg (stateY ⟨top, rfl⟩).val) goal) (neg t))
      · intro f hf
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
        exact hAll t ht
      · intro v env
        rw [eval_imp, eval_neg, eval_orList]
        intro hPrem ⟨t, ht, htv⟩
        have hImp := env _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
        exact (eval_neg ..).mp ((eval_imp ..).mp hImp hPrem) htv
    exact hConsOriginState (fromTwo hNegCover (cover S.base) (by simp; grind))
  obtain ⟨rootCube, hRootMem, hRootConsBoth⟩ := hExRoot
  have hRootCons : Consistent rootCube :=
    hRootConsBoth.consequence (tautology _ (by simp; intro _ h _ _; exact h))
  let root : Vertex S.base := ⟨rootCube, hRootMem, hRootCons⟩
  have hBaseB : (stateY ⟨top, rfl⟩).val ∈ S.base := by simp [S, buildSystem, buildReqSys, buildBase]
  have hGoalInBase : goal ∈ S.base := by
    simp only [S, buildSystem, buildReqSys, buildBase, List.mem_append, List.mem_cons]
    left; left; right
    exact List.mem_filter.mpr ⟨self_mem_allSubformulas goal, hGoalState⟩
  have hRootNotB : ¬ Member root.val (stateY ⟨top, rfl⟩).val := by
    intro hm
    exact hRootConsBoth (tautology _ (fun v => by
      simp only [eval_neg, eval_conj]; rintro ⟨hr, hnb, _⟩; exact hnb (hm v hr)))
  have hRootGoal : Member root.val goal := by
    obtain ⟨v, ⟨hrv, _, hgv⟩, _⟩ := assignment hRootConsBoth [] (by simp)
    exact (decides hRootMem hGoalInBase v hrv).mpr hgv
  -- Build a root-starting path `word0` in `treeGame root`
  let G := S.treeGame.{u} root
  let rootPath : G.Path :=
    let seq := outcomeSeq G G.defaultStrategy ⟨[]⟩
    ⟨fun t => (seq t).2, fun t => ⟨G.defaultStrategy (seq t).1 (seq t).2, rfl⟩⟩
  have hRP0 : rootPath.val 0 = ⟨[]⟩ := rfl
  -- By Truth Lemma at `k = 0`, `G.Holds (somePath (eventually phi)) rootPath 0`!
  have hHoldsGoal : G.Holds goal rootPath 0 :=
    (truth_lemma prov goal hGoalNoPast root hRootNotB goal (self_mem_allSubformulas goal)
      hGoalState rootPath hRP0 0).mpr (by simpa [SteppedRequestSystem.nodeAt, SteppedRequestSystem.rootNode, hRP0] using hRootGoal)
  -- Unpack `somePath (eventually phi)` to get a path `v` and position `k` with `G.Holds phi v k`!
  have hEv : ∃ v : G.Path, G.Holds (eventually phi) v 0 := by
    apply Classical.byContradiction
    intro hNo
    apply hHoldsGoal
    refine ⟨G.defaultStrategy, fun v _ hEvV => hNo ⟨v, hEvV⟩⟩
  obtain ⟨v, k, _, hPhiVK, _⟩ := hEv
  -- Shift `v` to start at `k` using Lemma 2.1 (`original_suffix_invariant`)!
  refine ⟨G, shiftPath G v k, ?_⟩
  exact (original_suffix_invariant G hNoPast v k 0).mp (by simpa using hPhiVK)

/-- Original-language weak completeness (Theorem 1.1(2)) parameterized by `AutomatonProvider`:
    every original-language formula (`hasPast = false`) valid in standard memoryful CGS semantics
    (at position `0`) is provable in `\sys`. -/
theorem orig_weak_completeness_given_provider (prov : AutomatonProvider n)
    (f : F) (hNoPast : f.hasPast = false)
    (hValid0 : ∀ (game : Game.{u} n) (word : game.Path), game.Holds f word 0) :
    Proves f := by
  -- Reduce to the state formula `allPaths f`
  have hAFNoPast : (allPaths f).hasPast = false := hNoPast
  have hAFState : Formula.isState (allPaths f) = true := rfl
  have hProvesAF : Proves (allPaths f) := by
    apply Classical.byContradiction
    intro hNotProv
    have hCons : Consistent (neg (allPaths f)) := fun dn => hNotProv (fromOne dn (by simp))
    obtain ⟨game, word, hNegAF⟩ := orig_state_realization_given_provider.{u} prov
      (neg (allPaths f)) hAFState hAFNoPast hCons
    apply hNegAF
    exact ⟨game.defaultStrategy, fun v _ => hValid0 game v⟩
  exact fromTwo hProvesAF (pathCurrent f) (by simp; intro _ h1 h2; exact h2 h1)

end TruthLemma
end ATLstarPast.TruthAndOrigComplete
