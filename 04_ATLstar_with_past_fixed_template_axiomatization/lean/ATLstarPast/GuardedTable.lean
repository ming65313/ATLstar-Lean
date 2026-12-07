import ATLstarPast.BuchiRegion
import ATLstarPast.FiniteTypeGame
import ATLstarPast.Soundness

/-! Compile a concrete finite one-step specification into one persistent
object-language guard. Enumeration is part of the proof, not a new rule. -/
namespace ATLstarPast.GuardedTable
open Expr BooleanReasoning Effectivity BuchiRegion ReachabilityRegion
universe u v
variable {n : Nat} {V : Type u}
local notation "F" => Formula n

private def allOf : List F → F := List.foldr conj top

private theorem eval_allOf (v : F → Prop) (xs : List F) :
    eval v (allOf xs) ↔ ∀ x ∈ xs, eval v x := by
  induction xs with
  | nil => simp [allOf]
  | cons a rest ih =>
    change eval v (conj a (allOf rest)) ↔ _
    simp only [eval_conj, ih, List.forall_mem_cons]

variable (pool : List V) (rows : V → Formula.State n) (power : Coalition n → V → Target V → Prop)
local notation "R" => region pool rows

noncomputable def clause (c : Coalition n) (X : Target V) : F :=
  iffF (OneStep.step c (R X).val) (R (fun v => power c v X)).val

noncomputable def clauses : List F :=
  (List.finRange (Reports.catalog (n := n) pool).length).map
    (fun id => clause pool rows power (Reports.group pool id) (Reports.target pool id))

noncomputable def body : F :=
  conj (orList (pool.map (fun v => (rows v).val))) (allOf (clauses pool rows power))

noncomputable def guard : Formula.State n :=
  ⟨allPaths (always (body pool rows power)), rfl⟩

private theorem clause_in (full : ∀ v, v ∈ pool) (c : Coalition n) (X : Target V) :
    clause pool rows power c X ∈ clauses pool rows power := by
  obtain ⟨id, hc, hX⟩ := Reports.code_for (pool := pool) full c X
  exact List.mem_map.mpr ⟨id, List.mem_finRange id, by rw [hc, hX]⟩

private theorem project : Proves (imp (guard pool rows power).val (body pool rows power)) := by
  let b := body pool rows power
  have here : Proves (imp (always b) b) := by
    have law : Proves (imp (always b) (conj b (conj (nextTime b) (nextTime (always b))))) :=
      TemporalDerivations.inferFuture ⟨4, by simp [Calculus.futureRules]⟩ [b]
        (by simp [Calculus.futureRules, Calculus.zeroPremise])
    exact fromOne law (by simp; grind)
  exact fromTwo (Calculus.pathCurrent (always b)) here (by
    change ∀ v, eval v (imp (allPaths (always b)) (always b)) → eval v (imp (always b) b) →
      eval v (imp (allPaths (always b)) b)
    simp only [eval_imp]
    exact fun _ h k w => k (h w))

/-- Package the clauses under one guard using only propositional reasoning,
path reflexivity, and the persistent-invariant theorem. -/
noncomputable def make (full : ∀ v, v ∈ pool)
    (unique : ∀ (env : F → Prop) x y, eval env (rows x).val → eval env (rows y).val → x = y)
    (mono : ∀ c v X Y, Included X Y → power c v X → power c v Y) : Table n V where
  guard := guard pool rows power
  persistent := RelativeInduction.global_guard (body pool rows power)
  vertices := pool
  full := full
  rows := rows
  exhaustive := fromOne (project pool rows power) (by
    change ∀ v, eval v (imp (guard pool rows power).val (body pool rows power)) →
      eval v (imp (guard pool rows power).val (orList (pool.map (fun x => (rows x).val))))
    simp only [eval_imp, body, eval_conj]
    exact fun _ follows now => (follows now).1)
  unique := unique
  force := power
  mono := mono
  predecessor := fun c X => fromOne (project pool rows power) (by
    change ∀ v, eval v (imp (guard pool rows power).val (body pool rows power)) →
      eval v (imp (guard pool rows power).val (clause pool rows power c X))
    simp only [eval_imp, body, eval_conj, eval_allOf]
    exact fun _ follows now => (follows now).2 _ (clause_in pool rows power full c X))


/-- Read a disjunction of named state rows as a target on the underlying game. -/
theorem read_region (game : Game.{v} n) (label : game.State → V) (full : ∀ v, v ∈ pool)
    (reads : ∀ w k x, game.Holds (rows x).val w k ↔ label (w.val k) = x)
    (X : Target V) (w : game.Path) (k : Nat) :
    game.Holds (R X).val w k ↔ X (label (w.val k)) := by
  let env := fun f => game.Holds f w k
  refine ((LinearCompleteness.eval_holds ..).symm.trans (eval_region pool rows X env)).trans ?_
  constructor
  · rintro ⟨x, _, found, row⟩
    exact ((reads w k x).mp ((LinearCompleteness.eval_holds ..).mp row)).symm ▸ found
  · intro found
    exact ⟨_, full _, found, (LinearCompleteness.eval_holds ..).mpr ((reads w k _).mpr rfl)⟩


/-- The same guarded table is realized by any game whose local transitions
have the specified powers on the state labels. -/
theorem holds_guard (game : Game.{v} n) (label : game.State → V) (full : ∀ v, v ∈ pool)
    (reads : ∀ w k x, game.Holds (rows x).val w k ↔ label (w.val k) = x)
    (actual : ∀ c s X, game.forces c s (fun t => X (label t)) ↔ power c (label s) X)
    (w : game.Path) (k : Nat) :
    game.Holds (guard pool rows power).val w k := by
  let readRegion := read_region pool rows game label full reads
  change game.HoldsWith game.stateValuation (allPaths (always (body pool rows power))) w k
  apply (game.holds_allPaths ..).mpr
  intro out _
  apply (Game.holds_always (game := game)).mpr
  intro t _
  let env := fun f => game.Holds f out t
  apply (LinearCompleteness.eval_holds ..).mp
  change eval env (body pool rows power)
  simp only [body, eval_conj, eval_orList, eval_allOf]
  constructor
  · let x := label (out.val t)
    exact ⟨(rows x).val, List.mem_map.mpr ⟨x, full x, rfl⟩,
      (LinearCompleteness.eval_holds ..).mpr ((reads out t x).mpr rfl)⟩
  · intro f mem
    obtain ⟨id, _, rfl⟩ := List.mem_map.mp mem
    let c := Reports.group pool id
    let X := Reports.target pool id
    change eval env (clause pool rows power c X)
    apply (LinearCompleteness.eval_holds ..).mpr
    apply (Game.holds_iff (game := game)).mpr
    exact (game.can_next_iff_forces c (R X).val (fun s => X (label s)) (readRegion X) out t).trans
      ((actual c (out.val t) X).trans (readRegion (fun x => power c x X) out t).symm)

/-- Each initial history of a finite assembly whose labels match its rows
witnesses the object-language guard, providing an actual consistent instance. -/
theorem assembled_guard_consistent [Nonempty V] (finite : FinitelyMany V)
    (full : ∀ v, v ∈ pool) (laws : ∀ v, Laws (fun c X => power c v X))
    (valuation : Nat → Target V)
    (reads : let game := FiniteTypeGame.assemble finite (fun v c X => power c v X) laws valuation
      ∀ (w : game.Path) k x, game.Holds (rows x).val w k ↔ w.val k = x)
    (w : (FiniteTypeGame.assemble finite (fun v c X => power c v X) laws valuation).Path) (k : Nat) :
    CanonicalTypes.Consistent (guard pool rows power).val := by
  let game := FiniteTypeGame.assemble finite (fun v c X => power c v X) laws valuation
  have yes : game.Holds (guard pool rows power).val w k :=
    holds_guard pool rows power game id full reads
      (fun c s X => FiniteTypeGame.forces_iff finite (fun v c X => power c v X) laws valuation c s X) w k
  exact fun no => (Calculus.soundness no game w k) yes


private noncomputable def initialPath (game : Game.{v} n) (state : game.State) : game.Path := by
  let word : Nat → game.State := Nat.rec state (fun _ s => game.outcome s (game.defaultStrategy [] s))
  exact ⟨word, fun k => ⟨game.defaultStrategy [] (word k), rfl⟩⟩

/-- Once the guarded table has been added consistently, every supported
Boolean combination of nested signed goals is realized in one assembly.
Resolving consistency of the added guard is a separate metatheorem. -/
theorem realize_supported [Nonempty V] (finite : FinitelyMany V) (full : ∀ v, v ∈ pool)
    (unique : ∀ (env : F → Prop) x y, eval env (rows x).val → eval env (rows y).val → x = y)
    (laws : ∀ v, Laws (fun c X => power c v X)) (valuation : Nat → Target V)
    (reads : let game := FiniteTypeGame.assemble finite (fun v c X => power c v X) laws valuation
      ∀ (w : game.Path) k x, game.Holds (rows x).val w k ↔ w.val k = x)
    {base : F → Prop}
    (labels : ∀ a, base a → ∃ X : Target V, Under (guard pool rows power) (iffF a (R X).val))
    {f : F} (supported : Table.Supported base f)
    (consistent : CanonicalTypes.Consistent (conj (guard pool rows power).val f)) :
    let game := FiniteTypeGame.assemble finite (fun v c X => power c v X) laws valuation
    ∃ w : game.Path, game.Holds f w 0 := by
  classical
  let table := make pool rows power full unique (fun c s X Y includeXY h => (laws s).up c X Y includeXY h)
  let game := FiniteTypeGame.assemble finite (fun v c X => power c v X) laws valuation
  have baseClassification : ∀ a, base a → ∃ X : Target V,
      Under table.guard (iffF a (region table.vertices table.rows X).val) := labels
  obtain ⟨X, result⟩ := table.classify baseClassification supported
  have law : Proves (imp (guard pool rows power).val (iffF f (R X).val)) := result
  have inhabited : ∃ x : V, X x := by
    apply Classical.byContradiction
    intro no
    apply consistent
    apply fromOne law
    intro env prem pair
    have guarded := (eval_imp ..).mp prem pair.1
    have inRegion := (eval_iffF ..).mp guarded |>.mp pair.2
    obtain ⟨x, _, hx, _⟩ := (eval_region ..).mp inRegion
    exact no ⟨x, hx⟩
  obtain ⟨x, yes⟩ := inhabited
  let w := initialPath game x
  have behavior (c : Coalition n) (s : game.State) (Y : Target V) :
      game.forces c s (fun t => Y (id t)) ↔ power c (id s) Y :=
    FiniteTypeGame.forces_iff finite (fun v c X => power c v X) laws valuation c s Y
  have guardHolds := holds_guard pool rows power game id full reads behavior w 0
  have valid := Calculus.soundness law game w 0
  have iffHolds := (Game.holds_imp (game := game)).mp valid guardHolds
  have fits := (read_region pool rows game id full reads X w 0).mpr yes
  exact ⟨w, ((Game.holds_iff (game := game)).mp iffHolds).mpr fits⟩

end ATLstarPast.GuardedTable



