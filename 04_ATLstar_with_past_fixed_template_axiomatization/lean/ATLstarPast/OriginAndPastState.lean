import ATLstarPast.HistoryTests
import ATLstarPast.LinearWords
import ATLstarPast.CompletenessReduction

/-! Lemmas from Sections 2.3 and 5.2-5.3 of the paper:
    - Original-language history independence (Lemma 2.1)
    - Origin elimination (Lemma 5.2)
    - Pure-past state tests and their provable initial/step recurrences (Section 5.3)
    - Linear substitution helper and congruence helpers for strategic/temporal operators. -/
namespace ATLstarPast.OriginAndPastState
open Expr Calculus BooleanReasoning TemporalDerivations OneStep LinearCompleteness
universe u
variable {n : Nat}
local notation "F" => Formula n

/-! ### LinearWords.holds simp lemmas -/

@[simp] theorem holds_top (w : LinearWords.Word) (k : Nat) :
    LinearWords.holds w (Expr.top : F) k := fun h => h

@[simp] theorem holds_imp (w : LinearWords.Word) (a b : F) (k : Nat) :
    LinearWords.holds w (Expr.imp a b) k ↔ (LinearWords.holds w a k → LinearWords.holds w b k) := by
  classical
  change (¬ (LinearWords.holds w a k ∧ ¬ LinearWords.holds w b k)) ↔ _
  grind

@[simp] theorem holds_disj (w : LinearWords.Word) (a b : F) (k : Nat) :
    LinearWords.holds w (Expr.disj a b) k ↔ (LinearWords.holds w a k ∨ LinearWords.holds w b k) := by
  classical
  change (¬ (¬ LinearWords.holds w a k ∧ ¬ LinearWords.holds w b k)) ↔ _
  grind

@[simp] theorem holds_iffF (w : LinearWords.Word) (a b : F) (k : Nat) :
    LinearWords.holds w (Expr.iffF a b) k ↔ (LinearWords.holds w a k ↔ LinearWords.holds w b k) := by
  simp [Expr.iffF, LinearWords.holds]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

@[simp] theorem holds_eventually (w : LinearWords.Word) (a : F) (k : Nat) :
    LinearWords.holds w (Expr.eventually a) k ↔ ∃ j, k ≤ j ∧ LinearWords.holds w a j := by
  simp [Expr.eventually, LinearWords.holds]

@[simp] theorem holds_always (w : LinearWords.Word) (a : F) (k : Nat) :
    LinearWords.holds w (Expr.always a) k ↔ ∀ j, k ≤ j → LinearWords.holds w a j := by
  classical
  simp [Expr.always, LinearWords.holds]

/-! ### Linear validity bridge & closure helpers -/

theorem linearTop : Linear (Expr.top : F) := .neg .bot
theorem linearImp {a b : F} (ha : Linear a) (hb : Linear b) : Linear (Expr.imp a b) :=
  .neg (.conj ha (.neg hb))
theorem linearDisj {a b : F} (ha : Linear a) (hb : Linear b) : Linear (Expr.disj a b) :=
  .neg (.conj (.neg ha) (.neg hb))
theorem linearIff {a b : F} (ha : Linear a) (hb : Linear b) : Linear (Expr.iffF a b) :=
  .conj (linearImp ha hb) (linearImp hb ha)
theorem linearEventually {a : F} (ha : Linear a) : Linear (Expr.eventually a) :=
  .untilCase linearTop ha
theorem linearAlways {a : F} (ha : Linear a) : Linear (Expr.always a) :=
  .neg (linearEventually (.neg ha))
theorem linearHistorically {a : F} (ha : Linear a) : Linear (Expr.historically a) :=
  .neg (.since linearTop (.neg ha))

/-- Any linear formula valid on all ω-words can be instantiated by arbitrary path formulas. -/
theorem proves_subst_of_word_valid {f : F} (lin : Linear f)
    (valid : ∀ (w : LinearWords.Word) (k : Nat), LinearWords.holds w f k)
    (image : Nat → F) : Proves (f.subst image) := by
  apply LinearCompleteness.complete_subst.{0} lin _ image
  intro game word k
  exact (LinearWords.observe_correct game word lin k).mp (valid (LinearWords.observe game word) k)

theorem proves_of_word_valid {f : F} (lin : Linear f)
    (valid : ∀ (w : LinearWords.Word) (k : Nat), LinearWords.holds w f k) : Proves f := by
  simpa using proves_subst_of_word_valid lin valid Expr.atom

/-! ### Congruence and path-quantifier derived rules -/

theorem iff_mp {a b : F} (h : Proves (iffF a b)) : Proves (imp a b) :=
  fromOne h (by simp; grind)

theorem iff_mpr {a b : F} (h : Proves (iffF a b)) : Proves (imp b a) :=
  fromOne h (by simp; grind)

theorem iff_intro {a b : F} (h1 : Proves (imp a b)) (h2 : Proves (imp b a)) :
    Proves (iffF a b) :=
  fromTwo h1 h2 (by simp; grind)

theorem iff_symm {a b : F} (h : Proves (iffF a b)) : Proves (iffF b a) :=
  fromOne h (by simp; grind)

theorem iff_trans {a b c : F} (h1 : Proves (iffF a b)) (h2 : Proves (iffF b c)) :
    Proves (iffF a c) :=
  fromTwo h1 h2 (by simp; grind)

theorem imp_trans {a b c : F} (h1 : Proves (imp a b)) (h2 : Proves (imp b c)) :
    Proves (imp a c) :=
  fromTwo h1 h2 (by simp; grind)

theorem mapX_iff {a b : F} (h : Proves (iffF a b)) : Proves (iffF (nextTime a) (nextTime b)) :=
  iff_intro (mapX (iff_mp h)) (mapX (iff_mpr h))

theorem mapG_iff {a b : F} (h : Proves (iffF a b)) : Proves (iffF (always a) (always b)) :=
  iff_intro (mapG (iff_mp h)) (mapG (iff_mpr h))

theorem mapOp_iff (pol : Polarity) (c : Coalition n) {a b : F} (h : Proves (iffF a b)) :
    Proves (iffF (op pol c a) (op pol c b)) :=
  iff_intro (mapOp pol c (iff_mp h)) (mapOp pol c (iff_mpr h))

theorem mapUntil {a a' b b' : F} (ha : Proves (imp a a')) (hb : Proves (imp b b')) :
    Proves (imp (untilF a b) (untilF a' b')) := by
  have ga : Proves (always (imp a a')) := necG ha
  have gb : Proves (always (imp b b')) := necG hb
  let f : F := imp (conj (always (imp (.atom 0) (.atom 1))) (always (imp (.atom 2) (.atom 3))))
    (imp (untilF (.atom 0) (.atom 2)) (untilF (.atom 1) (.atom 3)))
  have lin : Linear f :=
    linearImp (.conj (linearAlways (linearImp (.atom 0) (.atom 1)))
        (linearAlways (linearImp (.atom 2) (.atom 3))))
      (linearImp (.untilCase (.atom 0) (.atom 2)) (.untilCase (.atom 1) (.atom 3)))
  have scheme : Proves (f.subst (fun i => match i with | 0 => a | 1 => a' | 2 => b | _ => b')) := by
    apply proves_subst_of_word_valid lin
    intro w k
    simp only [f, holds_imp, holds_always, LinearWords.holds]
    rintro ⟨hba, hbb⟩ ⟨j, hkj, hbj, hai⟩
    exact ⟨j, hkj, hbb j hkj hbj, fun i hki hij => hba i hki (hai i hki hij)⟩
  have inst : Proves (imp (conj (always (imp a a')) (always (imp b b')))
      (imp (untilF a b) (untilF a' b'))) := scheme
  have both : Proves (conj (always (imp a a')) (always (imp b b'))) :=
    fromTwo ga gb (fun _ x y => ⟨x, y⟩)
  exact both.mp inst

theorem mapUntil_iff {a a' b b' : F} (ha : Proves (iffF a a')) (hb : Proves (iffF b b')) :
    Proves (iffF (untilF a b) (untilF a' b')) :=
  iff_intro (mapUntil (iff_mp ha) (iff_mp hb)) (mapUntil (iff_mpr ha) (iff_mpr hb))

theorem mapSince_iff {a a' b b' : F} (ha : Proves (iffF a a')) (hb : Proves (iffF b b')) :
    Proves (iffF (since a b) (since a' b')) := by
  apply inferPast ⟨11, by simp [pastRules]⟩ [a, a', b, b']
  intro p hp
  change p ∈ [_, _] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ha
  · exact hb

theorem mapY_iff {a b : F} (h : Proves (iffF a b)) : Proves (iffF (previous a) (previous b)) :=
  iff_intro (mapY (iff_mp h)) (mapY (iff_mpr h))

theorem necA {a : F} (h : Proves a) : Proves (allPaths a) := by
  let r : Rule n := ⟨[.atom (.path 0)], allPaths (.atom (.path 0))⟩
  have member : r ∈ rules n := by simp [rules, pathRules, r]
  exact Derivable.infer r member noStateHoles (pathImage [a])
    (by simpa [r, Template.instantiate, Expr.subst, pathImage] using h)

theorem mapA {a b : F} (h : Proves (imp a b)) : Proves (imp (allPaths a) (allPaths b)) :=
  mapCan 0 h

theorem mapA_iff {a b : F} (h : Proves (iffF a b)) : Proves (iffF (allPaths a) (allPaths b)) :=
  mapOp_iff .direct 0 h

theorem mapE {a b : F} (h : Proves (imp a b)) : Proves (imp (somePath a) (somePath b)) := by
  have contra : Proves (imp (neg b) (neg a)) := fromOne h (by simp; grind)
  exact fromOne (mapA contra) (by simp [somePath]; grind)

theorem stateToA (a : Formula.State n) : Proves (imp a.val (allPaths a.val)) := by
  let r : Rule n := zeroPremise (imp (.atom (.state 0)) (allPaths (.atom (.state 0))))
  have member : r ∈ rules n := by simp [rules, pathRules, r]
  exact Derivable.infer r member (fun _ => a) (pathImage []) (by simp [r, zeroPremise])

theorem stateIffA (a : Formula.State n) : Proves (iffF (allPaths a.val) a.val) :=
  iff_intro (pathCurrent a.val) (stateToA a)

theorem nextComposeOp (pol : Polarity) (c : Coalition n) (f : F) :
    Proves (iffF (op pol c (nextTime f)) (op pol c (nextTime (op pol c f)))) := by
  let r := zeroPremise
    (iffF (op pol c (nextTime (.atom (.path 0)))) (op pol c (nextTime (op pol c (.atom (.path 0))))))
  have present : r ∈ coalitionRules c := by
    cases pol <;> simp [coalitionRules, normalRules, r]
  have member : r ∈ rules n := by
    simp only [rules, List.mem_append]
    exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨c, mem_coalitions c, present⟩))
  have raw := Derivable.infer r member noStateHoles (pathImage [f]) (by simp [r, zeroPremise])
  cases pol <;> exact raw

theorem subtractionCan {c d : Coalition n} (sub : (c &&& d) = c) (a b : F) :
    Proves (imp (conj (can c a) (dual d b)) (dual (d &&& ~~~c) (conj a b))) := by
  have member : subtractionRule c d ∈ rules n := by
    simp only [rules, List.mem_append]
    exact Or.inr (List.mem_flatMap.mpr ⟨c, mem_coalitions c,
      List.mem_flatMap.mpr ⟨d, mem_coalitions d, by simp [pairRules, sub]⟩⟩)
  exact Derivable.infer _ member noStateHoles (pathImage [a, b])
    (by simp [subtractionRule, zeroPremise])

/-! ### Lemma 5.2: Origin elimination -/

theorem always_unfold (a : F) :
    Proves (imp (always a) (conj a (conj (nextTime a) (nextTime (always a))))) :=
  inferFuture ⟨4, by simp [futureRules]⟩ [a] (by simp [futureRules, zeroPremise])

theorem always_current (a : F) : Proves (imp (always a) a) :=
  fromOne (always_unfold a) (by simp; grind)

theorem always_next (a : F) : Proves (imp (always a) (nextTime (always a))) :=
  fromOne (always_unfold a) (by simp; grind)

/-- Lemma 5.2 (Origin elimination): if `¬b → G γ` is provable, then `γ` is provable. -/
theorem origin_elimination {g : F} (h : Proves (imp (neg (previous top)) (always g))) : Proves g := by
  let r : F := neg (always g)
  have insidePast : Proves (imp r (previous top)) := fromOne h (by simp [r]; grind)
  have forwardOutside : Proves (imp (neg r) (nextTime (neg r))) := by
    have step := always_next g
    have dn1 : Proves (imp (neg r) (always g)) := tautology _ (by simp [r])
    have dn2 : Proves (imp (nextTime (always g)) (nextTime (neg r))) :=
      mapX (tautology _ (by simp [r]))
    exact imp_trans dn1 (imp_trans step dn2)
  have noR : Proves (neg r) := refute_backward_closed insidePast forwardOutside
  have ag : Proves (always g) := fromOne noR (by simp [r])
  exact ag.mp (always_current g)

/-- Root consistency used in Section 11.1: if `φ` is consistent, then `¬b ∧ EF φ` is consistent. -/
theorem consistent_origin_EF {phi : F} (cons : CanonicalTypes.Consistent phi) :
    CanonicalTypes.Consistent (conj (neg (previous top)) (somePath (eventually phi))) := by
  intro denial
  have h1 : Proves (imp (neg (previous top)) (allPaths (neg (eventually phi)))) :=
    fromOne denial (by simp [somePath])
  have h2 : Proves (imp (allPaths (neg (eventually phi))) (neg (eventually phi))) :=
    pathCurrent _
  have h3 : Proves (imp (neg (eventually phi)) (always (neg phi))) := by
    have ren : Proves (iffF (eventually (neg (neg phi))) (eventually phi)) :=
      inferFuture ⟨0, by simp [futureRules]⟩ [phi] (by simp [futureRules, zeroPremise])
    exact fromOne ren (by simp [always]; grind)
  have h4 : Proves (imp (neg (previous top)) (always (neg phi))) :=
    imp_trans h1 (imp_trans h2 h3)
  exact cons (origin_elimination h4)

/-! ### Section 5.3: Pure-past state tests and Equations (5.1)-(5.3) -/

def stateY (a : Formula.State n) : Formula.State n := ⟨allPaths (previous a.val), rfl⟩
def stateS (a b : Formula.State n) : Formula.State n := ⟨allPaths (since a.val b.val), rfl⟩

theorem stateY_iff (a : Formula.State n) : Proves (iffF (stateY a).val (previous a.val)) := by
  let x : Template n := .atom (.state 0)
  let r := zeroPremise (iffF (allPaths (previous x)) (previous x))
  have member : r ∈ rules n := by simp [rules, pathRules, r, x]
  exact Derivable.infer _ member (fun _ => a) (pathImage []) (by simp [r, zeroPremise])

theorem stateS_iff (a b : Formula.State n) :
    Proves (iffF (stateS a b).val (since a.val b.val)) := by
  let x : Template n := .atom (.state 0)
  let y : Template n := .atom (.state 1)
  let r := zeroPremise (iffF (allPaths (since x y)) (since x y))
  have member : r ∈ rules n := by simp [rules, pathRules, r, x, y]
  exact Derivable.infer _ member (fun i => if i = 0 then a else b) (pathImage [])
    (by simp [r, zeroPremise])

/-- Equation (5.1): root initial values for stateified past tests. -/
theorem past_init (a b : Formula.State n) :
    Proves (imp (neg (previous top))
      (conj (neg (stateY a).val) (iffF (stateS a b).val b.val))) := by
  have hy : Proves (iffF (stateY a).val (previous a.val)) := stateY_iff a
  have hs : Proves (iffF (stateS a b).val (since a.val b.val)) := stateS_iff a b
  have htopY : Proves (imp (previous a.val) (previous top)) := previousTop a.val
  have htopS : Proves (imp (previous (since a.val b.val)) (previous top)) := previousTop _
  have hunf : Proves (iffF (since a.val b.val) (disj b.val (conj a.val (previous (since a.val b.val))))) :=
    sinceUnfold a.val b.val
  apply consequence [iffF (stateY a).val (previous a.val),
    iffF (stateS a b).val (since a.val b.val),
    imp (previous a.val) (previous top),
    imp (previous (since a.val b.val)) (previous top),
    iffF (since a.val b.val) (disj b.val (conj a.val (previous (since a.val b.val))))]
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hy
    · exact hs
    · exact htopY
    · exact htopS
    · exact hunf
  · intro v env
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies,
      eval_iffF, eval_imp, eval_conj, eval_neg, eval_disj] at env ⊢
    grind

/-- Equation (5.2): one-step recurrence for `y(χ)`. -/
theorem y_rec (a : Formula.State n) : Proves (iffF (nextTime (stateY a).val) a.val) :=
  iff_trans (mapX_iff (stateY_iff a)) (nextPrevious a.val)

/-- Equation (5.3): one-step recurrence for `s(χ, η)`. -/
theorem s_rec (a b : Formula.State n) :
    Proves (iffF (nextTime (stateS a b).val)
      (disj (nextTime b.val) (conj (nextTime a.val) (stateS a b).val))) := by
  have h1 : Proves (iffF (nextTime (stateS a b).val) (nextTime (since a.val b.val))) :=
    mapX_iff (stateS_iff a b)
  let tmpl : F := iffF (nextTime (since (.atom 0) (.atom 1)))
    (disj (nextTime (.atom 1)) (conj (nextTime (.atom 0)) (since (.atom 0) (.atom 1))))
  have lin : Linear tmpl :=
    linearIff (.next (.since (.atom 0) (.atom 1)))
      (linearDisj (.next (.atom 1)) (.conj (.next (.atom 0)) (.since (.atom 0) (.atom 1))))
  have h2 : Proves (iffF (nextTime (since a.val b.val))
      (disj (nextTime b.val) (conj (nextTime a.val) (since a.val b.val)))) := by
    apply proves_subst_of_word_valid lin _ (fun i => if i = 0 then a.val else b.val)
    intro w k
    simp only [tmpl, holds_iffF, holds_disj, LinearWords.holds]
    constructor
    · rintro ⟨j, hjk, hbj, hai⟩
      by_cases hEq : j = k + 1
      · exact Or.inl (hEq ▸ hbj)
      · exact Or.inr ⟨hai (k + 1) (by omega) (Nat.le_refl _), j, by omega, hbj,
          fun i hij hik => hai i hij (by omega)⟩
    · rintro (hb1 | ⟨ha1, j, hjk, hbj, hai⟩)
      · exact ⟨k + 1, Nat.le_refl _, hb1, fun _ hi1 hi2 => by omega⟩
      · refine ⟨j, by omega, hbj, fun i hij hik => ?_⟩
        by_cases hEq : i = k + 1
        · exact hEq ▸ ha1
        · exact hai i hij (by omega)
  have h3 : Proves (iffF (disj (nextTime b.val) (conj (nextTime a.val) (since a.val b.val)))
      (disj (nextTime b.val) (conj (nextTime a.val) (stateS a b).val))) :=
    fromOne (stateS_iff a b) (by simp; grind)
  exact iff_trans h1 (iff_trans h2 h3)

/-! ### Lemma 2.1: History independence for the original ATL* fragment (`hasPast = false`) -/

def shiftPath (game : Game.{u} n) (word : game.Path) (start : Nat) : game.Path :=
  ⟨fun k => word.val (start + k), fun k => by
    have h := word.property (start + k)
    simpa only [Nat.add_assoc] using h⟩

def splicePath (game : Game.{u} n) (word : game.Path) (start : Nat)
    (tail : game.Path) (matchStart : tail.val 0 = word.val start) : game.Path :=
  ⟨fun t => if t < start then word.val t else tail.val (t - start), by
    intro t
    by_cases h1 : t + 1 < start
    · have h0 : t < start := by omega
      simpa [h0, h1] using word.property t
    · by_cases h0 : t < start
      · have hEq : t + 1 = start := by omega
        have hSub : t + 1 - start = 0 := by omega
        simp only [h0, h1, ↓reduceIte, hSub, matchStart]
        exact hEq ▸ word.property t
      · have hSub : t + 1 - start = (t - start) + 1 := by omega
        simp only [h0, h1, ↓reduceIte, hSub]
        exact tail.property (t - start)⟩

theorem shift_splicePath (game : Game.{u} n) (word : game.Path) (start : Nat)
    (tail : game.Path) (matchStart : tail.val 0 = word.val start) :
    shiftPath game (splicePath game word start tail matchStart) start = tail := by
  apply Subtype.ext
  funext k
  simp [shiftPath, splicePath, show ¬ start + k < start by omega]

theorem outcome_shiftPath (game : Game.{u} n) (word : game.Path) (start k : Nat)
    (C : Coalition n) (σ : game.Strategy) (v : game.Path)
    (hOut : game.Outcome word (start + k) C σ v) :
    game.Outcome (shiftPath game word start) k C σ (shiftPath game v start) := by
  refine ⟨fun i hi => hOut.1 (start + i) (by omega), fun t ht => ?_⟩
  obtain ⟨move, agrees, step⟩ := hOut.2 (start + t) (by omega)
  refine ⟨move, ?_, by simpa [shiftPath, Nat.add_assoc] using step⟩
  intro i hi
  have hEar : game.earlier (shiftPath game v start).val k t =
      game.earlier v.val (start + k) (start + t) := by
    unfold Game.earlier
    have hEq : t - k = (start + t) - (start + k) := by omega
    rw [hEq]
    apply List.map_congr_left
    intro offset _
    simp [shiftPath, Nat.add_assoc]
  rw [hEar]
  exact agrees i hi

private theorem transport_move (game : Game.{u} n) {s1 s2 next : game.State}
    (eq : s1 = s2) (C : Coalition n) (hist : List game.State) (σ : game.Strategy)
    (move : game.Joint s2)
    (agrees : ∀ i, C.getLsbD i.val = true → move i = σ hist s2 i)
    (step : game.outcome s2 move = next) :
    ∃ move' : game.Joint s1,
      (∀ i, C.getLsbD i.val = true → move' i = σ hist s1 i) ∧
      game.outcome s1 move' = next := by
  subst eq
  exact ⟨move, agrees, step⟩

theorem outcome_splicePath (game : Game.{u} n) (word : game.Path) (start k : Nat)
    (C : Coalition n) (σ : game.Strategy) (tail : game.Path)
    (hOut : game.Outcome (shiftPath game word start) k C σ tail) :
    ∃ (h0 : tail.val 0 = word.val start),
      game.Outcome word (start + k) C σ (splicePath game word start tail h0) := by
  have h0 : tail.val 0 = word.val start := by
    simpa [shiftPath] using hOut.1 0 (Nat.zero_le k)
  refine ⟨h0, ?_, ?_⟩
  · intro i hi
    by_cases hlt : i < start
    · simp [splicePath, hlt]
    · simp only [splicePath, hlt, ↓reduceIte]
      have h := hOut.1 (i - start) (by omega)
      simpa [shiftPath, show start + (i - start) = i by omega] using h
  · intro t ht
    have hnotlt : ¬ t < start := by omega
    have hnotlt1 : ¬ t + 1 < start := by omega
    obtain ⟨move, agrees, step⟩ := hOut.2 (t - start) (by omega)
    have hState : (splicePath game word start tail h0).val t = tail.val (t - start) := by
      simp [splicePath, hnotlt]
    have hState1 : (splicePath game word start tail h0).val (t + 1) = tail.val ((t - start) + 1) := by
      simp [splicePath, hnotlt1, show t + 1 - start = (t - start) + 1 by omega]
    have hEar : game.earlier (splicePath game word start tail h0).val (start + k) t =
        game.earlier tail.val k (t - start) := by
      unfold Game.earlier
      have hEq : t - (start + k) = (t - start) - k := by omega
      rw [hEq]
      apply List.map_congr_left
      intro offset _
      simp [splicePath, show ¬ start + k + offset.val < start by omega,
        show start + k + offset.val - start = k + offset.val by omega]
    rw [hEar, hState1]
    exact transport_move game hState C _ σ move agrees step

/-- Lemma 2.1: Original-language (`hasPast = false`) truth at `start + k` equals
    truth at `k` on the shifted suffix path `shiftPath game word start`. -/
theorem original_suffix_invariant (game : Game.{u} n) {f : F} (noPast : f.hasPast = false) :
    ∀ (word : game.Path) (start k : Nat),
      game.Holds f word (start + k) ↔ game.Holds f (shiftPath game word start) k := by
  induction f with
  | atom p =>
    intro word start k
    rfl
  | bot =>
    intro word start k
    rfl
  | neg a ih =>
    intro word start k
    exact not_congr (ih noPast word start k)
  | conj a b iha ihb =>
    simp only [Expr.hasPast, Bool.or_eq_false_iff] at noPast
    intro word start k
    exact and_congr (iha noPast.1 word start k) (ihb noPast.2 word start k)
  | nextTime a ih =>
    intro word start k
    change game.Holds a word (start + k + 1) ↔ game.Holds a (shiftPath game word start) (k + 1)
    rw [Nat.add_assoc]
    exact ih noPast word start (k + 1)
  | untilF a b iha ihb =>
    simp only [Expr.hasPast, Bool.or_eq_false_iff] at noPast
    intro word start k
    change (∃ t, start + k ≤ t ∧ game.Holds b word t ∧
        ∀ j, start + k ≤ j → j < t → game.Holds a word j) ↔
      (∃ t, k ≤ t ∧ game.Holds b (shiftPath game word start) t ∧
        ∀ j, k ≤ j → j < t → game.Holds a (shiftPath game word start) j)
    constructor
    · rintro ⟨t, hkt, hbt, haj⟩
      refine ⟨t - start, by omega, (ihb noPast.2 word start (t - start)).mp
        (by simpa [show start + (t - start) = t by omega] using hbt), fun j hkj hjt => ?_⟩
      exact (iha noPast.1 word start j).mp (haj (start + j) (by omega) (by omega))
    · rintro ⟨t, hkt, hbt, haj⟩
      refine ⟨start + t, by omega, (ihb noPast.2 word start t).mpr hbt, fun j hkj hjt => ?_⟩
      have h := (iha noPast.1 word start (j - start)).mpr (haj (j - start) (by omega) (by omega))
      simpa [show start + (j - start) = j by omega] using h
  | previous _ => cases noPast
  | since _ _ => cases noPast
  | can C a ih =>
    intro word start k
    change (∃ σ : game.Strategy, ∀ v, game.Outcome word (start + k) C σ v → game.Holds a v (start + k)) ↔
      (∃ σ : game.Strategy, ∀ v, game.Outcome (shiftPath game word start) k C σ v → game.Holds a v k)
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨σ, fun tail hOut => ?_⟩
      obtain ⟨h0, hSp⟩ := outcome_splicePath game word start k C σ tail hOut
      have hHolds := hσ _ hSp
      have hSh := (ih noPast (splicePath game word start tail h0) start k).mp hHolds
      rwa [shift_splicePath] at hSh
    · rintro ⟨σ, hσ⟩
      refine ⟨σ, fun v hOut => ?_⟩
      have hSh := outcome_shiftPath game word start k C σ v hOut
      exact (ih noPast v start k).mpr (hσ _ hSh)

end ATLstarPast.OriginAndPastState
