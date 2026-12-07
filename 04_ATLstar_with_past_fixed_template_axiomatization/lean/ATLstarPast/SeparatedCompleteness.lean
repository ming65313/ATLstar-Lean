import ATLstarPast.FlatCompleteness
import ATLstarPast.HistoryTests
import ATLstarPast.SeparatedGoals

/-! Completeness for flat goals already separated into pure past tests
and future linear goals. All goals are reduced at the same history case. -/
namespace ATLstarPast.SeparatedCompleteness
open Expr Calculus BooleanReasoning CanonicalTypes LinearWords FlatCompleteness
variable {n : Nat}
local notation "F" => Formula n

private theorem needs_history {a : F} (past : PurePast a) :
    ∃ t : HistoryTests.Test n, t.path = a := by
  induction past with
  | atom p => exact ⟨.leaf ⟨.atom p, rfl⟩, rfl⟩
  | bot => exact ⟨.leaf ⟨bot, rfl⟩, rfl⟩
  | neg _ ih =>
    obtain ⟨t, rfl⟩ := ih
    exact ⟨.negative t, rfl⟩
  | both _ _ ia ib =>
    obtain ⟨t, rfl⟩ := ia
    obtain ⟨s, rfl⟩ := ib
    exact ⟨.both t s, rfl⟩
  | prior _ ih =>
    obtain ⟨t, rfl⟩ := ih
    exact ⟨.yesterday t, rfl⟩
  | since _ _ ia ib =>
    obtain ⟨t, rfl⟩ := ia
    obtain ⟨s, rfl⟩ := ib
    exact ⟨.since t s, rfl⟩

private theorem state_all (x : Formula.State n) : Proves (imp x.val (allPaths x.val)) := by
  let a : Template n := .atom (.state 0)
  let r := zeroPremise (imp a (allPaths a))
  have listed : r ∈ rules n := by simp [rules, pathRules, r, a]
  exact Derivable.infer r listed (fun _ => x) (pathImage []) (by simp [r, zeroPremise])

/-- A history test is stable under universal path quantification, as a
theorem of the fixed Hilbert calculus. -/
theorem all_past_equivalent {a : F} (past : PurePast a) : Proves (iffF (allPaths a) a) := by
  obtain ⟨t, rfl⟩ := needs_history past
  have truth := t.equivalent
  have fromState : Proves (imp t.state.val t.path) :=
    fromOne truth (fun _ h => (eval_imp ..).mpr ((eval_iffF ..).mp h).mpr)
  have lift : Proves (imp (allPaths t.state.val) (allPaths t.path)) := OneStep.mapCan 0 fromState
  have toAll : Proves (imp t.path (allPaths t.path)) := by
    have toState : Proves (imp t.path (allPaths t.state.val)) :=
      fromTwo truth (state_all t.state) (by simp; grind)
    exact fromTwo toState lift (by simp; grind)
  exact fromTwo (pathCurrent t.path) toAll (by simp; grind)


private theorem combine_past {x a d p : F} (current : PurePast a) (past : PurePast p)
    (currentEq : Proves (iffF x a)) (restEq : Proves (iffF d (allPaths p))) :
    Proves (iffF (conj x d) (allPaths (conj a p))) := by
  let premises := [iffF x a, iffF d (allPaths p), iffF (allPaths p) p,
    iffF (allPaths (conj a p)) (conj a p)]
  apply consequence premises
  · intro f member
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact currentEq
    · exact restEq
    · exact all_past_equivalent past
    · exact all_past_equivalent (.both current past)
  · simp [premises]
    grind

private theorem cube_past (tests : List F) (allPure : ∀ a ∈ tests, PurePast a) {d : F}
    (cube : d ∈ cubes (tests.map allPaths)) :
    ∃ past, PurePast past ∧ Proves (iffF d (allPaths past)) := by
  induction tests generalizing d with
  | nil =>
    have eq : d = top := List.mem_singleton.mp cube
    subst d
    have pure : PurePast (top : F) := .neg .bot
    exact ⟨top, pure, fromOne (all_past_equivalent pure) (by simp)⟩
  | cons a tests ih =>
    obtain ⟨rest, mem, signed⟩ := mem_cubes.mp cube
    obtain ⟨p, past, proof⟩ := ih (fun x hx => allPure x (List.mem_cons_of_mem _ hx)) mem
    have current := allPure a List.mem_cons_self
    have eq := all_past_equivalent current
    rcases signed with rfl | rfl
    · exact ⟨conj a p, .both current past, combine_past current past eq proof⟩
    · have opposite : Proves (iffF (neg (allPaths a)) (neg a)) :=
        fromOne eq (fun _ e => (eval_iffF ..).mpr (not_congr ((eval_iffF ..).mp e)))
      exact ⟨conj (neg a) p, .both (.neg current) past, combine_past (.neg current) past opposite proof⟩

structure Branch (n : Nat) where
  history : Formula n
  past : PurePast history
  target : Formula n
  future : PastMonitor.Future target

def Branch.guarded (b : Branch n) : SeparatedGoals.Branch n :=
  ⟨⟨allPaths b.history, rfl⟩, b.target⟩

inductive Separated (n : Nat) where
  | atom (p : Nat)
  | bot
  | neg (f : Separated n)
  | both (f g : Separated n)
  | history (a : Formula n) (pure : PurePast a)
  | strategic (c : Coalition n) (branches : List (Branch n))

def Separated.formula : Separated n → F
  | .atom p => .atom p
  | .bot => Expr.bot
  | .neg f => Expr.neg f.formula
  | .both f g => conj f.formula g.formula
  | .history a _ => allPaths a
  | .strategic c bs => can c (SeparatedGoals.goal (bs.map Branch.guarded))

def Separated.histories : Separated n → List F
  | .atom _ | .bot => []
  | .neg f => f.histories
  | .both f g => f.histories ++ g.histories
  | .history a _ => [a]
  | .strategic _ bs => bs.map Branch.history

theorem Separated.pure (f : Separated n) : ∀ a ∈ f.histories, PurePast a := by
  induction f with
  | atom | bot => simp [Separated.histories]
  | neg _ ih => exact ih
  | both f g ihf ihg =>
    intro a mem
    exact (List.mem_append.mp mem).elim (ihf a) (ihg a)
  | history a pure =>
    intro b mem
    have eq := List.mem_singleton.mp mem
    subst b
    exact pure
  | strategic c bs =>
    intro a mem
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
    exact b.past

private theorem future_orList (targets : List F) (each : ∀ a ∈ targets, PastMonitor.Future a) :
    PastMonitor.Future (orList targets) := by
  induction targets with
  | nil => exact .bot
  | cons a rest ih =>
    cases rest with
    | nil => exact each a List.mem_cons_self
    | cons b rest =>
      exact .neg (.conj (.neg (each a List.mem_cons_self))
        (.neg (ih (fun x hx => each x (List.mem_cons_of_mem _ hx)))))

private theorem future_selected (d : F) (branches : List (Branch n)) :
    PastMonitor.Future (SeparatedGoals.selected d (branches.map Branch.guarded)) := by
  unfold SeparatedGoals.selected
  apply future_orList
  intro a mem
  obtain ⟨b, kept, rfl⟩ := List.mem_map.mp mem
  obtain ⟨original, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp kept).1
  exact original.future

private theorem reduce (f : Separated n) (tests : List F) {d : F}
    (cube : d ∈ cubes (tests.map allPaths))
    (covered : ∀ a ∈ f.histories, a ∈ tests) :
    ∃ target, Flat target ∧ (∀ a ∈ names target, PastMonitor.Future a) ∧
      Proves (imp d (iffF f.formula target)) := by
  classical
  induction f with
  | atom p => exact ⟨.atom p, .atom p, by simp [names, goals], tautology _ (by simp [Separated.formula])⟩
  | bot => exact ⟨bot, .bot, by simp [names, goals], tautology _ (by simp [Separated.formula])⟩
  | neg f ih =>
    obtain ⟨a, flat, future, eq⟩ := ih covered
    exact ⟨neg a, .neg flat, future, fromOne eq (by simp [Separated.formula]; grind)⟩
  | both f g ihf ihg =>
    obtain ⟨a, flatA, futureA, eqA⟩ := ihf (fun x hx => covered x (List.mem_append_left _ hx))
    obtain ⟨b, flatB, futureB, eqB⟩ := ihg (fun x hx => covered x (List.mem_append_right _ hx))
    refine ⟨conj a b, .both flatA flatB, ?_, fromTwo eqA eqB (by simp [Separated.formula]; grind)⟩
    intro x mem
    have code : x ∈ names a ++ names b := by simpa [names, goals] using mem
    exact (List.mem_append.mp code).elim (futureA x) (futureB x)
  | history a _ =>
    have mem : allPaths a ∈ tests.map allPaths := List.mem_map.mpr ⟨a, covered _ List.mem_cons_self, rfl⟩
    by_cases yes : Member d (allPaths a)
    · refine ⟨top, .neg .bot, by simp [names, goals, top], tautology _ ?_⟩
      intro env
      exact (eval_imp ..).mpr (fun here => (eval_iffF ..).mpr
        ⟨fun _ => eval_top _, fun _ => yes _ here⟩)
    · refine ⟨bot, .bot, by simp [names, goals], tautology _ ?_⟩
      intro env
      exact (eval_imp ..).mpr (fun here => (eval_iffF ..).mpr
        ⟨fun hit => yes ((decides cube mem _ here).mpr hit), False.elim⟩)
  | strategic c bs =>
    let listed := bs.map Branch.guarded
    let target := SeparatedGoals.selected d listed
    have future : PastMonitor.Future target := future_selected d bs
    refine ⟨can c target, .strategic c (future_linear future), ?_, ?_⟩
    · intro a mem
      have eq : a = target := List.mem_singleton.mp mem
      subst a
      exact future
    · apply SeparatedGoals.inside_case c (tests.map allPaths) _ listed _ cube
      · intro a mem
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
        rfl
      · intro a mem
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp mem
        exact List.mem_map.mpr ⟨b.history, covered _ (List.mem_map_of_mem hb), rfl⟩

/-- Raw consistency of a separated flat formula gives a finite model at
some history. The history case is chosen once for the entire formula. -/
theorem finite_model (f : Separated n) (consistent : Consistent f.formula) :
    ∃ (game : Game.{0} n) (w : game.Path) (k : Nat), game.Finite ∧ game.Holds f.formula w k := by
  obtain ⟨d, source⟩ := choose_initial (f.histories.map allPaths) consistent
  obtain ⟨past, pure, describes⟩ := cube_past _ f.pure d.property.1
  obtain ⟨target, flat, future, reduces⟩ := reduce f f.histories d.property.1 (fun _ => id)
  have both : Consistent (conj (allPaths past) target) :=
    source.consequence (fromTwo describes reduces (by simp; grind))
  obtain ⟨game, w, k, finite, history, hit⟩ := history_model flat pure future both
  have guard := (all_past_iff game w k pure).mpr history
  have inCube : game.Holds d.val w k :=
    (Game.holds_iff (game := game)).mp (soundness describes game w k) |>.mpr guard
  have same := (Game.holds_imp (game := game)).mp (soundness reduces game w k) inCube
  exact ⟨game, w, k, finite, (Game.holds_iff (game := game)).mp same |>.mpr hit⟩

theorem finite_valid_iff (f : Separated n) :
    Proves f.formula ↔ ∀ (game : Game.{0} n) (w : game.Path) (k : Nat), game.Finite → game.Holds f.formula w k := by
  constructor
  · exact fun proof game w k _ => soundness proof game w k
  · intro valid
    classical
    apply Classical.byContradiction
    intro no
    have consistent : Consistent (Separated.neg f).formula := fun double => no (fromOne double (by simp [Separated.formula]))
    obtain ⟨game, w, k, finite, fails⟩ := finite_model (.neg f) consistent
    exact fails (valid game w k finite)

end ATLstarPast.SeparatedCompleteness
