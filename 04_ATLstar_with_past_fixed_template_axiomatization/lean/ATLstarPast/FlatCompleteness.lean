import ATLstarPast.CanonicalStrategy
import ATLstarPast.OneChoiceGame
import ATLstarPast.CompletenessReduction
import ATLstarPast.Soundness
import ATLstarPast.HistorySynchronization
import ATLstarPast.JointSynchronization

/-! A common game for arbitrary Boolean combinations of nonnested strategic
goals. Every result label has one compatible linear continuation. -/
namespace ATLstarPast.FlatCompleteness
open Expr BooleanReasoning CanonicalTypes CanonicalStrategy Effectivity
open LinearCompleteness LinearWords
variable {n : Nat}
local notation "F" => Formula n

inductive Flat : F → Prop where
  | atom (p : Nat) : Flat (.atom p)
  | bot : Flat bot
  | neg {a} : Flat a → Flat (neg a)
  | both {a b} : Flat a → Flat b → Flat (conj a b)
  | strategic (c : Coalition n) {a} : Linear a → Flat (can c a)

theorem Flat.state {a : F} (h : Flat a) : a.isState = true := by
  induction h with
  | atom | bot | strategic => rfl
  | neg _ ih => exact ih
  | both _ _ ia ib => exact Bool.and_eq_true_iff.mpr ⟨ia, ib⟩

def goals : F → List (Coalition n × F)
  | .can c a => [(c, a)]
  | .neg a => goals a
  | .conj a b => goals a ++ goals b
  | _ => []

def names (f : F) : List F := (goals f).map Prod.snd

private def atomicTests (f past : F) : List F := (atoms f ++ atoms past).map atom

theorem goals_linear {f : F} (flat : Flat f) : ∀ pair ∈ goals f, Linear pair.2 := by
  induction flat with
  | atom | bot => simp [goals]
  | neg _ ih => exact ih
  | both _ _ ia ib =>
    intro pair mem
    exact (List.mem_append.mp mem).elim (ia pair) (ib pair)
  | strategic c linear =>
    intro pair mem
    have eq := List.mem_singleton.mp mem
    subst pair
    exact linear

private theorem goal_atoms (f : F) {entry : Coalition n × F} (mem : entry ∈ goals f)
    {p : Nat} (used : p ∈ atoms entry.2) : p ∈ atoms f := by
  induction f with
  | can c a =>
    have eq := List.mem_singleton.mp mem
    subst entry
    exact used
  | neg a ih => exact ih mem
  | conj a b ia ib =>
    rcases List.mem_append.mp mem with left | right
    · exact List.mem_append_left _ (ia left)
    · exact List.mem_append_right _ (ib right)
  | _ => cases mem

private theorem names_linear {f : F} (flat : Flat f) : ∀ a ∈ names f, Linear a := by
  intro a mem
  obtain ⟨pair, known, rfl⟩ := List.mem_map.mp mem
  exact goals_linear flat pair known

private theorem root_state {f past : F} {d : F} (mem : d ∈ cubes (atomicTests f past)) : d.isState = true :=
  cube_state _ (fun a hit => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hit
    rfl) mem

private theorem cube_future (fs : List F) (each : ∀ a ∈ fs, PastMonitor.Future a) {d : F}
    (mem : d ∈ cubes fs) : PastMonitor.Future d := by
  induction fs generalizing d with
  | nil =>
    have eq : d = top := List.mem_singleton.mp mem
    rw [eq]
    exact .neg .bot
  | cons a fs ih =>
    obtain ⟨tail, ht, rfl | rfl⟩ := mem_cubes.mp mem
    · exact .conj (each a (by simp)) (ih (fun x hx => each x (List.mem_cons_of_mem _ hx)) ht)
    · exact .conj (.neg (each a (by simp))) (ih (fun x hx => each x (List.mem_cons_of_mem _ hx)) ht)

private theorem root_future {f past : F} {d : F} (mem : d ∈ cubes (atomicTests f past)) :
    PastMonitor.Future d :=
  cube_future _ (fun a hit => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hit
    exact .atom p) mem

theorem letter_closed (P : F → Prop) (truth : P top)
    (negative : ∀ f, P f → P (neg f)) (both : ∀ a b, P a → P b → P (conj a b))
    (xs : List F) (each : ∀ a ∈ xs, P a) (code : BitVec xs.length) :
    P (letter xs code) := by
  unfold letter
  induction List.finRange xs.length with
  | nil => exact truth
  | cons i rest ih =>
    apply both _ _ _ ih
    have yes := each xs[i] (List.getElem_mem i.isLt)
    split
    · exact yes
    · exact negative _ yes

private theorem word_label (xs : List F) (w : Word) (cut : Nat) (code : BitVec xs.length)
    (compatible : holds w (letter xs code) cut) {a : F} (mem : a ∈ xs) :
    holds w a cut ↔ accepts xs a code := by
  let valuation := fun (f : F) => holds w f cut
  have reads := (letter_correct xs code valuation).mp ((eval_word ..).mpr compatible)
  exact ((eval_word w cut a).symm.trans (accepts_reading xs mem valuation).symm).trans
    (by rw [reads])

private theorem read_formula (g : Game.{0} n) (w : g.Path) (k : Nat) (env : F → Prop)
    {f : F} (flat : Flat f)
    (atomReads : ∀ p ∈ atoms f, eval env (.atom p) ↔ g.Holds (.atom p) w k)
    (goalReads : ∀ pair ∈ goals f, eval env (can pair.1 pair.2) ↔ g.Holds (can pair.1 pair.2) w k) :
    eval env f ↔ g.Holds f w k := by
  induction flat with
  | atom p => exact atomReads p (by simp [atoms])
  | bot => exact Iff.rfl
  | neg _ ih => exact not_congr (ih atomReads goalReads)
  | both _ _ ia ib =>
    exact and_congr
      (ia (fun p mem => atomReads p (List.mem_append_left _ mem))
        (fun x mem => goalReads x (List.mem_append_left _ mem)))
      (ib (fun p mem => atomReads p (List.mem_append_right _ mem))
        (fun x mem => goalReads x (List.mem_append_right _ mem)))
  | @strategic c a linear => exact goalReads (c, a) (by simp [goals])


/-- The shared prefix and the compatible continuations needed to read a
chosen family of result labels at a single history. -/
private def CommonWords (past : F) (d : F) (xs : List F)
    (possible : BitVec xs.length → Prop) (position : Nat → Prop) : Prop :=
  ∃ cut before, position cut ∧ holds before past cut ∧ holds before d cut ∧
    ∀ code, possible code → ∃ w : Word,
      (∀ j, j < cut → w j = before j) ∧
      holds w (conj d (letter xs code)) cut ∧ CanonicalWalk.UltimatelyPeriodic w

private theorem realize {f past : F} (flat : Flat f) (pastOnly : PurePast past)
    (consistent : Consistent (conj (allPaths past) f)) (position : Nat → Prop)
    (initialWords : ∀ d ∈ cubes (atomicTests f past), ∀ possible : BitVec (names f).length → Prop,
      (∃ code, possible code) →
      ∀ source : F, Consistent source →
      (∀ code, possible code → Proves (imp source (somePath (conj past (conj d (letter (names f) code)))))) →
      CommonWords past d (names f) possible position) :
    ∃ (game : Game.{0} n) (path : game.Path) (cut : Nat),
      position cut ∧ game.Finite ∧ game.Holds past path cut ∧ game.Holds f path cut := by
  classical
  let xs := names f
  obtain ⟨atomType, sourceConsistent⟩ := choose_initial (atomicTests f past) consistent
  let src := conj (conj (allPaths past) f) atomType.val
  have sourceState : Formula.isState src = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, flat.state⟩,
      root_state atomType.property.1⟩
  obtain ⟨fine, fineMem, refined, T, allowed, exactPower⟩ := refine_with_game_form .current sourceConsistent xs

  have wordFor (code : BitVec xs.length) (supported : Effectivity.support (powers .current xs fine) code) :
      Proves (imp (conj src fine) (somePath (conj past (conj atomType.val (letter xs code))))) := by
    let label := letter xs code
    have baseFine : Consistent fine := refined.consequence (tautology _ (by simp))
    have raw : Proves (imp fine (can (Calculus.grand n) label)) :=
      supported_grand .current baseFine xs code fineMem supported
    have some : Proves (imp (conj src fine) (somePath label)) :=
      fromTwo raw (OneStep.grandCan label) (fun env available exactGrand =>
        (eval_imp ..).mpr (fun here => (eval_iffF ..).mp exactGrand |>.mp
          ((eval_imp ..).mp available here.2)))
    let mark : Formula.State n :=
      ⟨conj (allPaths past) atomType.val, Bool.and_eq_true_iff.mpr ⟨rfl, root_state atomType.property.1⟩⟩
    have context : Proves (imp (conj src fine) mark.val) := tautology _ (by simp [src, mark] <;> grind)
    have both : Proves (imp (conj src fine) (conj mark.val (somePath label))) :=
      fromTwo context some (by simp <;> grind)
    have inside : Proves (imp (conj mark.val label) (conj past (conj atomType.val label))) :=
      fromOne (Calculus.pathCurrent past) (by simp [mark] <;> grind)
    have placed : Proves (imp (conj src fine) (somePath (conj mark.val label))) :=
      fromTwo both (PathChoice.extractSome mark label) (by simp <;> grind)
    exact fromTwo placed (PathChoice.mapSome inside) (by simp <;> grind)
  let sample : Fin n → T.Action := fun _ => Classical.choice T.available
  obtain ⟨cut, before, atPosition, pastTruth, rootTruth, compatible⟩ :=
    initialWords atomType.val atomType.property.1 (Effectivity.support (powers .current xs fine))
      ⟨T.outcome sample, allowed sample⟩ (conj src fine) refined wordFor
  let wordForResult : BitVec xs.length → Word := fun code =>
    if supported : Effectivity.support (powers .current xs fine) code then (compatible code supported).choose
    else fun _ _ => False
  have guaranteed (code : BitVec xs.length) (good : Effectivity.support (powers .current xs fine) code) :
      (∀ j, j < cut → wordForResult code j = before j) ∧
      holds (wordForResult code) (conj atomType.val (letter xs code)) cut := by
    have h := (compatible code good).choose_spec
    simpa only [wordForResult, dite_eq_left good] using And.intro h.1 h.2.1
  have periodic (code : BitVec xs.length) : CanonicalWalk.UltimatelyPeriodic (wordForResult code) := by
    by_cases valid : Effectivity.support (powers .current xs fine) code
    · simpa only [wordForResult, dite_eq_left valid] using (compatible code valid).choose_spec.2.2
    · exact ⟨0, 1, by omega, fun j _ => by simp [wordForResult, valid]⟩
  let cycles := fun code => Lasso.ofPeriodic (periodic code)
  let equation (entry : Coalition n × F) := iffF (can entry.1 entry.2)
    (can entry.1 (tau xs (accepts xs entry.2)))
  have equationProof (entry : Coalition n × F) (mem : entry ∈ goals f) : Proves (equation entry) := by
    have inNames : entry.2 ∈ xs := List.mem_map.mpr ⟨entry, mem, rfl⟩
    exact query_listed .current xs entry.1 inNames
  obtain ⟨env, selected, equations⟩ := assignment refined ((goals f).map equation) (by
    intro a member
    obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp member
    exact equationProof entry mem)
  let root := fun p => eval env (.atom p)
  let game := OneChoiceGame.game T cut before root wordForResult cycles
  let branch := OneChoiceGame.branch T cut before root wordForResult cycles
  let w := OneChoiceGame.initialPath T cut before root wordForResult cycles
  have sameAtChoice (p : Nat) (key : p ∈ atoms f ++ atoms past) (obs : Word)
      (ok : holds obs atomType.val cut) : root p ↔ obs cut p := by
    have tracked : (.atom p : F) ∈ atomicTests f past := List.mem_map.mpr ⟨p, key, rfl⟩
    have atomValid := (eval_word obs cut atomType.val).mpr ok
    exact (decides atomType.property.1 tracked env selected.1.2).symm.trans
      (decides atomType.property.1 tracked _ atomValid)
  have observeBranch (moves : Fin n → T.Action) (j p : Nat) :=
    OneChoiceGame.branch_observation T cut before root wordForResult cycles moves j p
  have truthAtBranch (entry : Coalition n × F) (mem : entry ∈ goals f) (moves : Fin n → T.Action) :
      game.Holds entry.2 (branch moves) cut ↔ accepts xs entry.2 (T.outcome moves) := by
    let code := T.outcome moves
    let tail := wordForResult code
    have codeTruth := guaranteed code (allowed moves)
    have observed (j p : Nat) (uses : p ∈ atoms entry.2) :
        observe game (branch moves) j p ↔ tail j p := by
      by_cases earlier : j < cut
      · rw [show tail j = before j from codeTruth.1 j earlier]
        exact (observeBranch moves j p).trans (by rw [ite_eq_left earlier])
      · by_cases current : j = cut
        · subst j
          have sameAt := sameAtChoice p (List.mem_append_left _ (goal_atoms f mem uses)) tail codeTruth.2.1
          exact ((observeBranch moves cut p).trans (by simp)).trans sameAt
        · exact (observeBranch moves j p).trans (by rw [ite_eq_right earlier, ite_eq_right current])
    have linear := goals_linear flat entry mem
    have inNames : entry.2 ∈ xs := List.mem_map.mpr ⟨entry, mem, rfl⟩
    exact ((observe_correct game (branch moves) linear cut).symm.trans
      (congruent linear observed cut)).trans (word_label xs tail cut code codeTruth.2.2 inNames)
  have checkGoal (entry : Coalition n × F) (mem : entry ∈ goals f) :
      eval env (can entry.1 entry.2) ↔ game.Holds (can entry.1 entry.2) w cut := by
    let X := accepts xs entry.2
    have equationTruth := equations (equation entry) (List.mem_map.mpr ⟨entry, mem, rfl⟩)
    have coded : eval env (can entry.1 entry.2) ↔ eval env (query .current entry.1 (tau xs X)) :=
      (eval_iffF ..).mp equationTruth
    have signs := decides fineMem (test_mem .current xs entry.1 X) env selected.2
    exact coded.trans (signs.symm.trans ((exactPower entry.1 X).symm.trans
      (OneChoiceGame.can_iff T cut before root wordForResult cycles entry.1 entry.2 X (truthAtBranch entry mem)).symm))
  have pastHit : game.Holds past w cut := by
    apply (observe_correct game w pastOnly.linear cut).mp
    apply (past_congruent pastOnly cut ?_).mpr pastTruth
    intro j bound p uses
    have seen := observeBranch sample j p
    by_cases earlier : j < cut
    · exact seen.trans (by rw [ite_eq_left earlier])
    · have eq : j = cut := by omega
      subst j
      have sameAt := sameAtChoice p (List.mem_append_right _ uses) before rootTruth
      exact (seen.trans (by simp)).trans sameAt
  have atomReads (p : Nat) : eval env (.atom p) ↔ game.Holds (.atom p) w cut := by
    exact ((observeBranch sample cut p).trans (by simp [root])).symm
  exact ⟨game, w, cut, atPosition,
    OneChoiceGame.finite T cut before root wordForResult cycles (finite_alphabet _), pastHit,
    (read_formula game w cut env flat (fun p _ => atomReads p) checkGoal).mp selected.1.1.2⟩

private theorem at_origin_words {past d : F} {xs : List F}
    (possible : BitVec xs.length → Prop) (any : ∃ code, possible code)
    (each : ∀ code, possible code → ∃ w : Word,
      holds w (conj past (conj d (letter xs code))) 0 ∧ CanonicalWalk.UltimatelyPeriodic w) :
    CommonWords past d xs possible (· = 0) := by
  obtain ⟨sample, existsSample⟩ := any
  obtain ⟨before, hb, _⟩ := each sample existsSample
  refine ⟨0, before, rfl, hb.1, hb.2.1, fun code possibleCode => ?_⟩
  obtain ⟨word, hit, periodic⟩ := each code possibleCode
  exact ⟨word, fun _ before => (Nat.not_lt_zero _ before).elim, hit.2, periodic⟩

/-- Raw consistency suffices for the future flat fragment. The constructed
game simultaneously realizes the positive and negative strategic goals. -/
theorem future_model {f : F} (flat : Flat f) (future : ∀ a ∈ names f, PastMonitor.Future a)
    (consistent : Consistent f) : ∃ (game : Game.{0} n) (path : game.Path), game.Finite ∧ game.Holds f path 0 := by
  have initial : Consistent (conj (allPaths top) f) :=
    consistent.consequence (fromOne (show Proves (allPaths (top : F)) from OneStep.canTop 0) (by simp; grind))
  obtain ⟨game, path, cut, atOrigin, finite, _, hit⟩ :=
    realize flat (.neg .bot) initial (· = 0) (by
      intro d mem possible any source sourceCons entails
      have each (code : BitVec (names f).length) (ok : possible code) :=
        JointHistories.some_consistent (sourceCons.consequence (entails code ok))
      apply at_origin_words possible any
      intro code proof
      have label : PastMonitor.Future (letter (names f) code) :=
        letter_closed PastMonitor.Future (.neg .bot) (fun _ => .neg) (fun _ _ => .conj) _ future code
      exact future_periodic_word (.conj (.neg .bot) (.conj (root_future mem) label)) (each code proof))
  exact ⟨game, path, finite, atOrigin ▸ hit⟩

/-- The state test for an empty strict past, using the original language. -/
def originTest : Formula.State n := ⟨allPaths (neg (previous top)), rfl⟩

/-- Flat goals may use arbitrary past and future operators when consistency
is taken at the start of the history. All branches then share that start. -/
theorem origin_model {f : F} (flat : Flat f) (consistent : Consistent (conj originTest.val f)) :
    ∃ (game : Game.{0} n) (path : game.Path), game.Finite ∧ game.Holds f path 0 := by
  obtain ⟨game, path, cut, atOrigin, finite, _, hit⟩ :=
    realize flat (.neg (.prior (.neg .bot))) consistent (· = 0) (by
      intro d mem possible any source sourceCons entails
      have each (code : BitVec (names f).length) (ok : possible code) :=
        JointHistories.some_consistent (sourceCons.consequence (entails code ok))
      apply at_origin_words possible any
      intro code proof
      have targetLinear : Linear (conj (neg (previous top)) (conj d (letter (names f) code))) :=
        .conj (.neg (.previous (.neg .bot))) (.conj (future_linear (root_future mem))
          (letter_closed Linear (.neg .bot) (fun _ => .neg) (fun _ _ => .conj) _ (names_linear flat) code))
      obtain ⟨g, w, k, truth, periodic⟩ := periodic_model_of_consistent.{0} targetLinear (each code proof)
      have zero : k = 0 := by
        by_cases pos : 0 < k
        · exact (truth.1 ⟨pos, Game.holds_top⟩).elim
        · omega
      exact ⟨observe g w, (observe_correct g w targetLinear 0).mpr (zero ▸ truth), periodic⟩)
  exact ⟨game, path, finite, atOrigin ▸ hit⟩

private theorem letter_future_covered {f : F} (future : ∀ a ∈ names f, PastMonitor.Future a)
    (code : BitVec (names f).length) :
    PastMonitor.Future (letter (names f) code) ∧ ∀ p ∈ atoms (letter (names f) code), p ∈ atoms f := by
  apply letter_closed (fun a => PastMonitor.Future a ∧ ∀ p ∈ atoms a, p ∈ atoms f)
  · exact ⟨.neg .bot, by simp [atoms, top]⟩
  · exact fun _ h => ⟨.neg h.1, h.2⟩
  · exact fun _ _ ha hb => ⟨.conj ha.1 hb.1, fun p hp =>
      (List.mem_append.mp hp).elim (ha.2 p) (hb.2 p)⟩
  · intro a mem
    obtain ⟨entry, hit, rfl⟩ := List.mem_map.mp mem
    exact ⟨future entry.2 (List.mem_map.mpr ⟨entry, hit, rfl⟩),
      fun _ used => goal_atoms f hit used⟩

private theorem cube_at {ids : List Nat} {d : F} (cube : d ∈ cubes (ids.map atom))
    {w v : Word} {k : Nat} (equal : w k = v k) : holds w d k ↔ holds v d k := by
  induction ids generalizing d with
  | nil =>
    have eq : d = top := List.mem_singleton.mp cube
    subst d
    rfl
  | cons p ids ih =>
    obtain ⟨tail, mem, rfl | rfl⟩ := mem_cubes.mp cube
    · exact and_congr (Iff.of_eq (congrFun equal p)) (ih mem)
    · exact and_congr (not_congr (Iff.of_eq (congrFun equal p))) (ih mem)

/-- A positive or negative pure-past requirement and all the future flat
goals are realized at one history, from their original joint consistency. -/
theorem history_model {f past : F} (flat : Flat f) (pastOnly : PurePast past)
    (future : ∀ a ∈ names f, PastMonitor.Future a)
    (consistent : Consistent (conj (allPaths past) f)) :
    ∃ (game : Game.{0} n) (path : game.Path) (cut : Nat),
      game.Finite ∧ game.Holds past path cut ∧ game.Holds f path cut := by
  obtain ⟨game, path, cut, _, finite, pastHit, hit⟩ :=
    realize flat pastOnly consistent (fun _ => True) (by
      intro d cube possible any source sourceCons entails
      have each (code : BitVec (names f).length) (ok : possible code) :=
        JointHistories.some_consistent (sourceCons.consequence (entails code ok))
      obtain ⟨sample, sampleOK⟩ := any
      let R := {code : BitVec (names f).length // possible code}
      let target (r : R) := letter (names f) r.val
      obtain ⟨cut, before, word, pastHit, rootHit, aligned⟩ :=
        HistorySynchronization.synchronized (I := R) ⟨sample, sampleOK⟩ pastOnly
          (atoms f ++ atoms past) cube target
          (fun r => (letter_future_covered future r.val).1)
          (fun r p mem => List.mem_append_left _ ((letter_future_covered future r.val).2 p mem))
          (fun r => each r.val r.property)
      refine ⟨cut, before, trivial, pastHit, rootHit, fun code ok => ?_⟩
      let r : R := ⟨code, ok⟩
      have same := (aligned r).1
      have readRoot := (cube_at cube (same cut (Nat.le_refl _))).mpr rootHit
      exact ⟨word r, fun j prior => same j (Nat.le_of_lt prior),
        ⟨readRoot, (aligned r).2.2.1⟩, (aligned r).2.2.2⟩)
  exact ⟨game, path, cut, finite, pastHit, hit⟩



theorem cube_atoms {ids : List Nat} {d : F} (mem : d ∈ cubes (ids.map atom)) :
    ∀ p ∈ atoms d, p ∈ ids := by
  induction ids generalizing d with
  | nil =>
    have eq : d = top := List.mem_singleton.mp mem
    subst d
    simp [atoms, top]
  | cons a ids ih =>
    obtain ⟨d, tail, rfl | rfl⟩ := mem_cubes.mp mem
    all_goals
      intro p used
      have either : p = a ∨ p ∈ atoms d := by simpa [atoms] using used
      exact either.elim (fun h => h ▸ List.mem_cons_self) (fun h => List.mem_cons_of_mem _ (ih tail p h))

private theorem linear_letter {f : F} (flat : Flat f) (code : BitVec (names f).length) :
    Linear (letter (names f) code) ∧ ∀ p ∈ atoms (letter (names f) code), p ∈ atoms f := by
  apply letter_closed (fun a => Linear a ∧ ∀ p ∈ atoms a, p ∈ atoms f)
  · exact ⟨.neg .bot, by simp [atoms, top]⟩
  · exact fun _ h => ⟨.neg h.1, h.2⟩
  · exact fun _ _ ha hb => ⟨.conj ha.1 hb.1, fun p hp =>
      (List.mem_append.mp hp).elim (ha.2 p) (hb.2 p)⟩
  · intro a mem
    obtain ⟨entry, hit, rfl⟩ := List.mem_map.mp mem
    exact ⟨goals_linear flat entry hit, fun _ used => goal_atoms f hit used⟩

/-- Arbitrary mixed linear path goals, including both past operators,
are realized under the same pure-past test in a finite concurrent game. -/
theorem mixed_history_model {f past : F} (flat : Flat f) (pastOnly : PurePast past)
    (consistent : Consistent (conj (allPaths past) f)) :
    ∃ (game : Game.{0} n) (path : game.Path) (cut : Nat),
      game.Finite ∧ game.Holds past path cut ∧ game.Holds f path cut := by
  classical
  obtain ⟨game, path, cut, _, finite, pastHit, hit⟩ :=
    realize flat pastOnly consistent (fun _ => True) (by
      intro d cube possible any source sourceCons each
      let pool := (List.finRange (2 ^ (names f).length)).map BitVec.ofFin
      let codes := pool.filter (fun code => decide (possible code))
      have covers (code : BitVec (names f).length) (ok : possible code) : code ∈ codes := by
        apply List.mem_filter.mpr
        refine ⟨?_, decide_eq_true ok⟩
        cases code with
        | ofFin i => exact List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩
      have allowed (i : Fin codes.length) : possible codes[i] :=
        of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2
      let target (i : Fin codes.length) := conj past (conj d (letter (names f) codes[i]))
      have joint : Consistent (JointHistories.joint (List.ofFn target)) := by
        apply sourceCons.consequence
        apply JointHistories.entails_all
        intro a mem
        obtain ⟨g, member, rfl⟩ := List.mem_map.mp mem
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
        exact each codes[i] (allowed i)
      have linear (i : Fin codes.length) : Linear (target i) :=
        .conj pastOnly.linear (.conj (future_linear (root_future cube)) (linear_letter flat codes[i]).1)
      let ids := atoms f ++ atoms past
      have tracks (i : Fin codes.length) (p : Nat) (mem : p ∈ atoms (target i)) : p ∈ ids := by
        rcases List.mem_append.mp mem with pastAtom | other
        · exact List.mem_append_right _ pastAtom
        · rcases List.mem_append.mp other with cubeAtom | goalAtom
          · exact cube_atoms cube p cubeAtom
          · exact List.mem_append_left _ ((linear_letter flat codes[i]).2 p goalAtom)
      obtain ⟨k, words, aligned, holdsAll⟩ :=
        JointSynchronization.jointly_periodic target ids linear tracks joint
      obtain ⟨sample, sampleOK⟩ := any
      obtain ⟨i, _⟩ := List.mem_iff_get.mp (covers sample sampleOK)
      have reads := (holdsAll i).1
      refine ⟨k, words i, trivial, reads.1, reads.2.1, fun code ok => ?_⟩
      obtain ⟨j, value⟩ := List.mem_iff_get.mp (covers code ok)
      have codeAt : codes[j] = code := value
      have read : holds (words j) (conj d (letter (names f) codes[j])) k := (holdsAll j).1.2
      rw [codeAt] at read
      exact ⟨words j, fun t before => aligned j i t (Nat.le_of_lt before), read, (holdsAll j).2⟩)
  exact ⟨game, path, cut, finite, pastHit, hit⟩

/-- Finite realizability from raw consistency for the full nonnested
strategic fragment, at an arbitrary finite history. -/
theorem mixed_model {f : F} (flat : Flat f) (consistent : Consistent f) :
    ∃ (game : Game.{0} n) (path : game.Path) (k : Nat), game.Finite ∧ game.Holds f path k := by
  have withTop : Consistent (conj (allPaths top) f) :=
    consistent.consequence (fromOne (show Proves (allPaths (top : F)) from OneStep.canTop 0)
      (by simp <;> grind))
  obtain ⟨game, path, cut, finite, _, hit⟩ := mixed_history_model flat (.neg .bot) withTop
  exact ⟨game, path, cut, finite, hit⟩

theorem mixed_finite_iff {f : F} (flat : Flat f) :
    Proves f ↔ ∀ (game : Game.{0} n) (w : game.Path) (k : Nat), game.Finite → game.Holds f w k := by
  constructor
  · exact fun proof game w k _ => Calculus.soundness proof game w k
  · intro valid
    classical
    apply Classical.byContradiction
    intro no
    have consistent : Consistent (neg f) := fun double => no (fromOne double (by simp))
    obtain ⟨game, w, k, finite, fails⟩ := mixed_model (.neg flat) consistent
    exact fails (valid game w k finite)

/-- A pure-past test has the same truth value on every outcome that shares
the history through the evaluation point. -/
theorem all_past_iff (game : Game.{0} n) (w : game.Path) (k : Nat)
    {past : F} (pastOnly : PurePast past) :
    game.Holds (allPaths past) w k ↔ game.Holds past w k := by
  constructor
  · intro all
    exact (Game.holds_imp (game := game)).mp (Calculus.soundness (Calculus.pathCurrent past) game w k) all
  · intro hit
    refine ⟨game.defaultStrategy, fun v out => ?_⟩
    apply (observe_correct game v pastOnly.linear k).mp
    apply (past_congruent pastOnly k ?_).mpr ((observe_correct game w pastOnly.linear k).mpr hit)
    intro j bound p _
    change game.value p (v.val j) ↔ game.value p (w.val j)
    rw [out.1 j bound]

/-- Completeness of the guarded flat fragment at arbitrary histories,
with countermodels in finite concurrent games. -/
theorem history_finite_iff {f past : F} (flat : Flat f) (pastOnly : PurePast past)
    (future : ∀ a ∈ names f, PastMonitor.Future a) :
    Proves (imp (allPaths past) f) ↔
      ∀ (game : Game.{0} n) (w : game.Path) (k : Nat), game.Finite →
        game.Holds past w k → game.Holds f w k := by
  constructor
  · intro proof game w k _ hit
    exact (Game.holds_imp (game := game)).mp (Calculus.soundness proof game w k)
      ((all_past_iff game w k pastOnly).mpr hit)
  · intro valid
    classical
    apply Classical.byContradiction
    intro no
    have inconsistent : Consistent (conj (allPaths past) (neg f)) := no
    obtain ⟨game, w, k, finite, pastHit, fails⟩ := history_model (.neg flat) pastOnly future inconsistent
    exact fails (valid game w k finite pastHit)


/-- The path test saying exactly this many transitions have already occurred. -/
def depth : Nat → F
  | 0 => neg (previous top)
  | k + 1 => previous (depth k)

theorem depth_pure (k : Nat) : PurePast (depth k : F) := by
  induction k with
  | zero => exact .neg (.prior (.neg .bot))
  | succ _ ih => exact .prior ih

theorem depth_truth (game : Game.{0} n) (w : game.Path) (k t : Nat) :
    game.Holds (depth k) w t ↔ t = k := by
  induction k generalizing t with
  | zero =>
    change (¬ (0 < t ∧ game.Holds top w (t - 1))) ↔ t = 0
    simp [Game.holds_top]
  | succ k ih =>
    change (0 < t ∧ game.Holds (depth k) w (t - 1)) ↔ t = k + 1
    rw [ih]
    omega

/-- At any specified depth a mixed flat state formula is realizable in a
finite game exactly when it is consistent with the object-language depth test. -/
theorem depth_iff {f : F} (flat : Flat f) (k : Nat) :
    Consistent (conj (allPaths (depth k)) f) ↔
      ∃ (game : Game.{0} n) (w : game.Path), game.Finite ∧ game.Holds f w k := by
  constructor
  · intro consistent
    obtain ⟨game, w, t, finite, depthHit, hit⟩ := mixed_history_model flat (depth_pure k) consistent
    exact ⟨game, w, finite, (depth_truth game w k t).mp depthHit ▸ hit⟩
  · rintro ⟨game, w, _, hit⟩ no
    have valid := Calculus.soundness no game w k
    exact valid ⟨(all_past_iff game w k (depth_pure k)).mpr ((depth_truth game w k k).mpr rfl), hit⟩

/-- Adding one exact finite depth is admissible for consistency in the
entire flat strategic fragment. -/
theorem exists_consistent_depth {f : F} (flat : Flat f) (consistent : Consistent f) :
    ∃ k, Consistent (conj (allPaths (depth k)) f) := by
  obtain ⟨game, w, k, finite, hit⟩ := mixed_model flat consistent
  exact ⟨k, (depth_iff flat k).mpr ⟨game, w, finite, hit⟩⟩

/-- Weak completeness on the flat future fragment, even for validity tested
only at position zero. -/
theorem future_complete {f : F} (flat : Flat f) (future : ∀ a ∈ names f, PastMonitor.Future a)
    (valid : ∀ (game : Game.{0} n) (w : game.Path), game.Finite → game.Holds f w 0) : Proves f := by
  classical
  apply Classical.byContradiction
  intro no
  have con : Consistent (neg f) := fun double => no (fromOne double (by simp))
  obtain ⟨game, w, finite, fails⟩ := future_model (.neg flat) future con
  exact fails (valid game w finite)

/-- For the flat language with past, the appropriate provable conclusion
of validity at position zero is its implication from the origin test. -/
theorem origin_complete {f : F} (flat : Flat f)
    (valid : ∀ (game : Game.{0} n) (w : game.Path), game.Finite → game.Holds f w 0) :
    Proves (imp originTest.val f) := by
  classical
  apply Classical.byContradiction
  intro no
  have con : Consistent (conj originTest.val (neg f)) := no
  obtain ⟨game, w, finite, fails⟩ := origin_model (.neg flat) con
  exact fails (valid game w finite)


theorem future_finite_iff {f : F} (flat : Flat f) (future : ∀ a ∈ names f, PastMonitor.Future a) :
    Proves f ↔ ∀ (game : Game.{0} n) (w : game.Path), game.Finite → game.Holds f w 0 :=
  ⟨fun proof g w _ => Calculus.soundness proof g w 0, future_complete flat future⟩

theorem origin_finite_iff {f : F} (flat : Flat f) :
    Proves (imp originTest.val f) ↔
      ∀ (game : Game.{0} n) (w : game.Path), game.Finite → game.Holds f w 0 := by
  constructor
  · intro proof game w _
    apply (Game.holds_imp (game := game)).mp (Calculus.soundness proof game w 0)
    exact ⟨game.defaultStrategy, fun _ _ prior => (Nat.lt_irrefl 0 prior.1).elim⟩
  · exact origin_complete flat


structure Requirement (n : Nat) where
  coalition : Coalition n
  objective : Formula n
  positive : Bool

def Requirement.formula (r : Requirement n) : Formula n :=
  if r.positive then can r.coalition r.objective else neg (can r.coalition r.objective)

def bundle (rs : List (Requirement n)) : Formula n :=
  rs.foldr (fun req remaining => conj req.formula remaining) top

private theorem bundle_shape (rs : List (Requirement n))
    (linear : ∀ r ∈ rs, Linear r.objective) : Flat (bundle rs) := by
  induction rs with
  | nil => exact .neg .bot
  | cons r rs ih =>
    have hit : Flat (can r.coalition r.objective) :=
      .strategic _ (linear r List.mem_cons_self)
    apply Flat.both _ (ih (fun s hm => linear s (List.mem_cons_of_mem _ hm)))
    cases h : r.positive
    · simpa [Requirement.formula, h] using Flat.neg hit
    · simpa [Requirement.formula, h] using hit

private theorem bundle_names (rs : List (Requirement n)) :
    names (bundle rs) = rs.map Requirement.objective := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases h : r.positive <;> simp [bundle, names, goals, Requirement.formula, h] at ih ⊢ <;> exact ih

private theorem bundle_read (rs : List (Requirement n)) (game : Game.{0} n) (path : game.Path) (k : Nat)
    (h : game.Holds (bundle rs) path k) :
    ∀ r ∈ rs, game.Holds (can r.coalition r.objective) path k ↔ r.positive = true := by
  induction rs with
  | nil => simp
  | cons r rest ih =>
    intro goal mem
    rcases List.mem_cons.mp mem with rfl | member
    · have atCurrent := h.1
      cases hsign : goal.positive
      · have absent : ¬ game.Holds (can goal.coalition goal.objective) path k := by
          change game.Holds goal.formula path k at atCurrent
          simpa [Requirement.formula, hsign, Game.Holds, Game.HoldsWith] using atCurrent
        exact ⟨False.elim ∘ absent, fun impossible => nomatch impossible⟩
      · have present : game.Holds (can goal.coalition goal.objective) path k := by
          change game.Holds goal.formula path k at atCurrent
          simpa [Requirement.formula, hsign] using atCurrent
        exact ⟨fun _ => rfl, fun _ => present⟩
    · exact ih h.2 goal member

/-- All signed goals get their requested truth value in the same finite
concurrent game. The goals may use different coalitions. -/
theorem future_family (rs : List (Requirement n))
    (future : ∀ r ∈ rs, PastMonitor.Future r.objective)
    (consistent : Consistent (bundle rs)) :
    ∃ (game : Game.{0} n) (path : game.Path), game.Finite ∧
      ∀ r ∈ rs, game.Holds (can r.coalition r.objective) path 0 ↔ r.positive = true := by
  have shape := bundle_shape rs (fun r mem => future_linear (future r mem))
  have futureNames : ∀ a ∈ names (bundle rs), PastMonitor.Future a := by
    rw [bundle_names]
    intro a mem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    exact future r hr
  obtain ⟨game, path, finite, yes⟩ := future_model shape futureNames consistent
  exact ⟨game, path, finite, bundle_read rs game path 0 yes⟩


/-- Realize a finite list of signed future goals together, at a history
satisfying the given pure-past test. -/
theorem history_family (rs : List (Requirement n)) {past : F} (pastOnly : PurePast past)
    (future : ∀ r ∈ rs, PastMonitor.Future r.objective)
    (consistent : Consistent (conj (allPaths past) (bundle rs))) :
    ∃ (game : Game.{0} n) (path : game.Path) (k : Nat), game.Finite ∧ game.Holds past path k ∧
      ∀ r ∈ rs, game.Holds (can r.coalition r.objective) path k ↔ r.positive = true := by
  have shape := bundle_shape rs (fun r mem => future_linear (future r mem))
  have futureNames : ∀ a ∈ names (bundle rs), PastMonitor.Future a := by
    rw [bundle_names]
    intro a mem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    exact future r hr
  obtain ⟨game, path, k, finite, hitPast, yes⟩ := history_model shape pastOnly futureNames consistent
  exact ⟨game, path, k, finite, hitPast, bundle_read rs game path k yes⟩


/-- A finite list of signed mixed temporal strategic goals, with a common
past requirement, is realized by a single finite game. -/
theorem mixed_family (rs : List (Requirement n)) {past : F} (pastOnly : PurePast past)
    (linear : ∀ r ∈ rs, Linear r.objective)
    (consistent : Consistent (conj (allPaths past) (bundle rs))) :
    ∃ (game : Game.{0} n) (path : game.Path) (k : Nat), game.Finite ∧ game.Holds past path k ∧
      ∀ r ∈ rs, game.Holds (can r.coalition r.objective) path k ↔ r.positive = true := by
  obtain ⟨game, path, k, finite, hitPast, yes⟩ := mixed_history_model (bundle_shape rs linear) pastOnly consistent
  exact ⟨game, path, k, finite, hitPast, bundle_read rs game path k yes⟩

end ATLstarPast.FlatCompleteness
