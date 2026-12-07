import ATLstarPast.LayeredCompleteness

/-! Mixed temporal strategic goals can occur alongside nested next
choices. The next-yesterday identity lets both use the same layer. -/
namespace ATLstarPast.NestedNext
open Expr BooleanReasoning CanonicalTypes TemporalDerivations LinearCompleteness
open FlatCompleteness LayeredCompleteness
variable {n : Nat}
local notation "F" => Formula n

inductive Fragment : F → Prop where
  | atom (p : Nat) : Fragment (.atom p)
  | bot : Fragment bot
  | neg {a} : Fragment a → Fragment (neg a)
  | both {a b} : Fragment a → Fragment b → Fragment (conj a b)
  | temporal (c : Coalition n) {a} : Linear a → Fragment (can c a)
  | strategicNext (c : Coalition n) {a} : Fragment a → Fragment (can c (nextTime a))

private theorem iff_trans {a b c : F} (h : Proves (iffF a b)) (j : Proves (iffF b c)) :
    Proves (iffF a c) :=
  fromTwo h j (fun _ ab bc => (eval_iffF ..).mpr (((eval_iffF ..).mp ab).trans ((eval_iffF ..).mp bc)))

private theorem mapCanIff (c : Coalition n) {a b : F} (h : Proves (iffF a b)) :
    Proves (iffF (can c a) (can c b)) := by
  have to : Proves (imp a b) := fromOne h (fun _ ab => (eval_imp ..).mpr ((eval_iffF ..).mp ab).mp)
  have back : Proves (imp b a) := fromOne h (fun _ ab => (eval_imp ..).mpr ((eval_iffF ..).mp ab).mpr)
  exact fromTwo (OneStep.mapCan c to) (OneStep.mapCan c back) (by simp <;> grind)

private theorem mapStepIff (c : Coalition n) {a b : F} (h : Proves (iffF a b)) :
    Proves (iffF (can c (nextTime a)) (can c (nextTime b))) := by
  have to : Proves (imp a b) := fromOne h (fun _ ab => (eval_imp ..).mpr ((eval_iffF ..).mp ab).mp)
  have back : Proves (imp b a) := fromOne h (fun _ ab => (eval_imp ..).mpr ((eval_iffF ..).mp ab).mpr)
  exact fromTwo (OneStep.mapStep c to) (OneStep.mapStep c back) (by simp [OneStep.step] <;> grind)

/-- Postpone the strategic goal by one move while retaining the history
at which the original path formula must be read. -/
theorem postpone (c : Coalition n) (a : F) :
    Proves (iffF (can c a) (can c (nextTime (can c (previous a))))) := by
  have reindex : Proves (iffF a (nextTime (previous a))) :=
    fromOne (nextPrevious a) (fun _ eq => (eval_iffF ..).mpr ((eval_iffF ..).mp eq).symm)
  exact iff_trans (mapCanIff c reindex) (OneStep.nextCompose c (previous a))

private theorem linear_padded (c : Coalition n) (a : F) (linear : Linear a) (m : Nat) :
    ∃ b, Layered m b ∧ Proves (iffF (can c a) b) := by
  induction m generalizing a with
  | zero => exact ⟨can c a, Flat.strategic c linear, tautology _ (by simp)⟩
  | succ m ih =>
    obtain ⟨b, child, law⟩ := ih (previous a) (.previous linear)
    exact ⟨can c (nextTime b), OneLayer.strategic c child, iff_trans (postpone c a) (mapStepIff c law)⟩

/-- Arbitrary Boolean combinations of pure linear strategic goals and
nested next choices have a derivably equivalent stratified formula. -/
theorem normalize {f : F} (shape : Fragment f) :
    ∃ d : Nat, ∀ m, d ≤ m → ∃ a, Layered m a ∧ Proves (iffF f a) := by
  induction shape with
  | atom p =>
    refine ⟨0, fun m _ => ⟨.atom p, ?_, tautology _ (by simp)⟩⟩
    cases m with
    | zero => exact Flat.atom p
    | succ _ => exact OneLayer.atom p
  | bot => exact ⟨0, fun m _ => ⟨bot, LayeredCompleteness.bot_layer m, tautology _ (by simp)⟩⟩
  | neg _ ih =>
    obtain ⟨d, normal⟩ := ih
    refine ⟨d, fun m mem => ?_⟩
    obtain ⟨b, layer, proof⟩ := normal m mem
    exact ⟨neg b, LayeredCompleteness.neg_layer layer, fromOne proof (by simp <;> grind)⟩
  | both _ _ ia ib =>
    obtain ⟨a, first⟩ := ia
    obtain ⟨b, second⟩ := ib
    refine ⟨max a b, fun m mem => ?_⟩
    obtain ⟨x, fmtX, proofX⟩ := first m (Nat.le_trans (Nat.le_max_left _ _) mem)
    obtain ⟨y, fmtY, proofY⟩ := second m (Nat.le_trans (Nat.le_max_right _ _) mem)
    exact ⟨conj x y, LayeredCompleteness.both_layer fmtX fmtY, fromTwo proofX proofY (by simp <;> grind)⟩
  | @temporal c a linear => exact ⟨0, fun m _ => linear_padded c a linear m⟩
  | @strategicNext c a _ ih =>
    obtain ⟨d, normal⟩ := ih
    refine ⟨d + 1, fun m mem => ?_⟩
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨b, child, proof⟩ := normal m (Nat.le_of_succ_le_succ mem)
      exact ⟨can c (nextTime b), OneLayer.strategic c child, mapStepIff c proof⟩

theorem finite_model_from_depth {f : F} (shape : Fragment f) (k : Nat)
    (consistent : Consistent (conj (allPaths (depth k)) f)) :
    ∃ (g : Game.{0} n) (w : g.Path), g.Finite ∧ g.Holds f w k := by
  obtain ⟨d, norm⟩ := normalize shape
  obtain ⟨a, layer, eq⟩ := norm d (Nat.le_refl _)
  have reduced : Consistent (conj (allPaths (depth k)) a) :=
    consistent.consequence (fromOne eq (by simp <;> grind))
  obtain ⟨g, w, finite, yes⟩ := depth_model layer k reduced
  exact ⟨g, w, finite, (Game.holds_iff (game := g)).mp (Calculus.soundness eq g w k) |>.mpr yes⟩

theorem depth_finite_iff {f : F} (shape : Fragment f) (k : Nat) :
    Proves (imp (allPaths (depth k)) f) ↔
      ∀ (g : Game.{0} n) (w : g.Path), g.Finite → g.Holds f w k := by
  constructor
  · intro proof g w _
    exact (Game.holds_imp (game := g)).mp (Calculus.soundness proof g w k)
      ((all_past_iff g w k (depth_pure k)).mpr ((depth_truth g w k k).mpr rfl))
  · intro valid
    classical
    apply Classical.byContradiction
    intro no
    obtain ⟨g, w, finite, fails⟩ := finite_model_from_depth (.neg shape) k no
    exact fails (valid g w finite)


structure Branch (n : Nat) where
  nextTest : Formula.State n
  objective : Formula n

def Branch.here (b : Branch n) : F := conj (nextTime b.nextTest.val) b.objective

def Branch.there (b : Branch n) : SeparatedGoals.Branch n :=
  ⟨b.nextTest, previous b.objective⟩

private theorem branch_reindex (b : Branch n) :
    Proves (iffF b.here (nextTime (conj b.nextTest.val (previous b.objective)))) := by
  let x := b.nextTest.val
  let y := previous b.objective
  have left : Proves (imp (nextTime (conj x y)) (nextTime x)) :=
    mapX (tautology (imp (conj x y) x) (by simp <;> grind))
  have right : Proves (imp (nextTime (conj x y)) (nextTime y)) :=
    mapX (tautology (imp (conj x y) y) (by simp))
  have collect : Proves (iffF (conj (nextTime x) (nextTime y)) (nextTime (conj x y))) :=
    fromTwo (nextConj x y)
      (fromTwo left right (by simp <;> grind) :
        Proves (imp (nextTime (conj x y)) (conj (nextTime x) (nextTime y)))) (by simp <;> grind)
  have reindex : Proves (iffF b.here (conj (nextTime x) (nextTime y))) :=
    fromOne (nextPrevious b.objective) (by simp [Branch.here, x, y] <;> grind)
  exact iff_trans reindex collect

private theorem disjoin_equivalents {B : Type} (bs : List B) (left right : B → F)
    (equal : ∀ b ∈ bs, Proves (iffF (left b) (right b))) :
    Proves (iffF (orList (bs.map left)) (orList (bs.map right))) := by
  apply consequence (bs.map (fun b => iffF (left b) (right b)))
  · intro a mem
    obtain ⟨b, ok, rfl⟩ := List.mem_map.mp mem
    exact equal b ok
  · intro env laws
    have applyLaw (b) (mem : b ∈ bs) :=
      (eval_iffF ..).mp (laws _ (List.mem_map_of_mem mem))
    apply (eval_iffF ..).mpr
    constructor
    · intro hit
      obtain ⟨a, mem, yes⟩ := (eval_orList ..).mp hit
      obtain ⟨b, listed, rfl⟩ := List.mem_map.mp mem
      exact (eval_orList ..).mpr ⟨_, List.mem_map_of_mem listed, (applyLaw b listed).mp yes⟩
    · intro hit
      obtain ⟨a, mem, yes⟩ := (eval_orList ..).mp hit
      obtain ⟨b, listed, rfl⟩ := List.mem_map.mp mem
      exact (eval_orList ..).mpr ⟨_, List.mem_map_of_mem listed, (applyLaw b listed).mpr yes⟩

private theorem next_orList_iff (fs : List F) :
    Proves (iffF (orList (fs.map nextTime)) (nextTime (orList fs))) := by
  have backward : Proves (imp (orList (fs.map nextTime)) (nextTime (orList fs))) := by
    apply cases_left
    intro a mem
    obtain ⟨b, listed, rfl⟩ := List.mem_map.mp mem
    apply mapX
    apply tautology
    intro env
    exact (eval_imp ..).mpr (fun hit => (eval_orList ..).mpr ⟨b, listed, hit⟩)
  exact fromTwo backward (next_orList fs) (by simp <;> grind)

/-- Dismantle the next tests at one common successor, keeping the complete
disjunction of possible objectives under the same coalition quantifier. -/
theorem next_guarded (c : Coalition n) (branches : List (Branch n)) :
    Proves (iffF (can c (orList (branches.map Branch.here)))
      (can c (nextTime (SeparatedGoals.splitGoal c
        (branches.map (fun b => b.nextTest.val)) (branches.map Branch.there))))) := by
  let cases := branches.map Branch.there
  let tests := branches.map (fun b => b.nextTest.val)
  let goal := SeparatedGoals.goal cases
  have switched : Proves (iffF (orList (branches.map Branch.here)) (nextTime goal)) := by
    have branchLaws := disjoin_equivalents branches Branch.here
      (fun b => nextTime (conj b.nextTest.val (previous b.objective))) (fun b _ => branch_reindex b)
    have moved := next_orList_iff (branches.map (fun b => conj b.nextTest.val (previous b.objective)))
    exact iff_trans branchLaws (by simpa [goal, cases, SeparatedGoals.goal, Branch.there, List.map_map, Function.comp_def] using moved)
  have oneCase : Proves (iffF (can c goal) (SeparatedGoals.splitGoal c tests cases)) := by
    apply SeparatedGoals.split_goal
    · intro f mem
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
      exact b.nextTest.property
    · intro gated mem
      obtain ⟨b, inList, rfl⟩ := List.mem_map.mp mem
      exact List.mem_map_of_mem inList
  exact iff_trans (mapCanIff c switched) (iff_trans (OneStep.nextCompose c goal) (mapStepIff c oneCase))

private theorem orList_fragment (fs : List F) (each : ∀ a ∈ fs, Fragment a) : Fragment (orList fs) := by
  induction fs with
  | nil => exact .bot
  | cons a rest ih =>
    cases rest with
    | nil => exact each a List.mem_cons_self
    | cons b rest =>
      exact .neg (.both (.neg (each a List.mem_cons_self))
        (.neg (ih (fun f hf => each f (List.mem_cons_of_mem _ hf)))))

private theorem orList_linear (fs : List F) (each : ∀ a ∈ fs, Linear a) : Linear (orList fs) := by
  induction fs with
  | nil => exact .bot
  | cons a rest ih =>
    cases rest with
    | nil => exact each a List.mem_cons_self
    | cons b rest =>
      exact .neg (.conj (.neg (each a List.mem_cons_self))
        (.neg (ih (fun f hf => each f (List.mem_cons_of_mem _ hf)))))

private theorem cube_fragment (fs : List F) (each : ∀ a ∈ fs, Fragment a) {d : F}
    (cube : d ∈ cubes fs) : Fragment d := by
  induction fs generalizing d with
  | nil =>
    have eq : d = top := List.mem_singleton.mp cube
    rw [eq]
    exact .neg .bot
  | cons a rest ih =>
    have head := each a List.mem_cons_self
    obtain ⟨b, mem, rfl | rfl⟩ := mem_cubes.mp cube
    · exact .both head (ih (fun a ha => each a (List.mem_cons_of_mem _ ha)) mem)
    · exact .both (.neg head) (ih (fun a ha => each a (List.mem_cons_of_mem _ ha)) mem)

/-- The guarded next goal is provably equivalent to a fragment formula
even when each accepting branch has a different unbounded linear objective. -/
theorem guarded_fragment (c : Coalition n) (branches : List (Branch n))
    (guards : ∀ b ∈ branches, Fragment b.nextTest.val)
    (objectives : ∀ b ∈ branches, Linear b.objective) :
    ∃ a, Fragment a ∧ Proves (iffF (can c (orList (branches.map Branch.here))) a) := by
  refine ⟨_, .strategicNext c ?_, next_guarded c branches⟩
  unfold SeparatedGoals.splitGoal
  apply orList_fragment
  intro a mem
  obtain ⟨d, cube, rfl⟩ := List.mem_map.mp mem
  have concrete : Fragment d := by
    apply cube_fragment _ _ cube
    intro a ma
    obtain ⟨b, listed, rfl⟩ := List.mem_map.mp ma
    exact guards b listed
  refine Fragment.both concrete (Fragment.temporal c ?_)
  unfold SeparatedGoals.selected
  apply orList_linear
  intro a kept
  obtain ⟨b, mb, rfl⟩ := List.mem_map.mp kept
  obtain ⟨original, listed, rfl⟩ := List.mem_map.mp (List.mem_filter.mp mb).1
  exact .previous (objectives original listed)


/-- Finite Boolean combinations of the guarded strategic goals, also
allowing further next-choice nesting above them. -/
inductive Guarded : F → Prop where
  | plain {a : F} : Fragment a → Guarded a
  | alternatives (c : Coalition n) (branches : List (Branch n))
      (guards : ∀ b ∈ branches, Fragment b.nextTest.val)
      (objectives : ∀ b ∈ branches, Linear b.objective) :
      Guarded (can c (orList (branches.map Branch.here)))
  | neg {a} : Guarded a → Guarded (neg a)
  | both {a b} : Guarded a → Guarded b → Guarded (conj a b)
  | strategicNext (c : Coalition n) {a} : Guarded a → Guarded (can c (nextTime a))

theorem Guarded.reduce {a : F} (shape : Guarded a) :
    ∃ b, Fragment b ∧ Proves (iffF a b) := by
  induction shape with
  | plain shape => exact ⟨_, shape, tautology _ (by simp)⟩
  | alternatives c branches guards objectives => exact guarded_fragment c branches guards objectives
  | neg _ ih =>
    obtain ⟨b, hx, eq⟩ := ih
    exact ⟨Expr.neg b, .neg hx, fromOne eq (by simp <;> grind)⟩
  | both _ _ ia ib =>
    obtain ⟨b, hx, eqB⟩ := ia
    obtain ⟨d, hy, eqD⟩ := ib
    exact ⟨conj b d, .both hx hy, fromTwo eqB eqD (by simp <;> grind)⟩
  | strategicNext c _ ih =>
    obtain ⟨b, hx, eq⟩ := ih
    exact ⟨can c (nextTime b), .strategicNext c hx, mapStepIff c eq⟩

theorem Guarded.finite_model {f : F} (shape : Guarded f) (k : Nat)
    (consistent : Consistent (conj (allPaths (depth k)) f)) :
    ∃ (g : Game.{0} n) (w : g.Path), g.Finite ∧ g.Holds f w k := by
  obtain ⟨a, fragment, eq⟩ := shape.reduce
  have reduced : Consistent (conj (allPaths (depth k)) a) :=
    consistent.consequence (fromOne eq (by simp <;> grind))
  obtain ⟨g, w, finite, hit⟩ := finite_model_from_depth fragment k reduced
  exact ⟨g, w, finite, (Game.holds_iff (game := g)).mp (Calculus.soundness eq g w k) |>.mpr hit⟩

theorem Guarded.depth_finite_iff {f : F} (shape : Guarded f) (k : Nat) :
    Proves (imp (allPaths (depth k)) f) ↔
      ∀ (g : Game.{0} n) (w : g.Path), g.Finite → g.Holds f w k := by
  constructor
  · intro proof g w _
    exact (Game.holds_imp (game := g)).mp (Calculus.soundness proof g w k)
      ((all_past_iff g w k (depth_pure k)).mpr ((depth_truth g w k k).mpr rfl))
  · intro valid
    classical
    apply Classical.byContradiction
    intro no
    obtain ⟨g, w, finite, fails⟩ := Guarded.finite_model (.neg shape) k no
    exact fails (valid g w finite)

end ATLstarPast.NestedNext
