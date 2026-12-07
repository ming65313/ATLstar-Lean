import ATLstarPast.ReachabilityRegion
import ATLstarPast.RelativeInduction

/-! Finite classification for Büchi goals. The inner iteration is a
reachability least fixed point. The outer iteration starts from all vertices
and descends to the greatest fixed point of repeatable reachability. -/
namespace ATLstarPast.BuchiRegion
open Expr BooleanReasoning Effectivity ReachabilityRegion
universe u
variable {V : Type u}

def round (goal : Target V) (force : V → Target V → Prop) (remaining : Target V) : Target V :=
  ReachabilityRegion.winning (fun v => goal v ∧ force v remaining) force

def layer (goal : Target V) (force : V → Target V → Prop) : Nat → Target V
  | 0 => whole
  | k + 1 => round goal force (layer goal force k)

def wins (goal : Target V) (force : V → Target V → Prop) : Target V :=
  fun v => ∀ k, layer goal force k v

variable {goal : Target V} {force : V → Target V → Prop}

theorem round_mono (mono : ∀ v X Y, Included X Y → force v X → force v Y)
    {X Y : Target V} (inc : Included X Y) : Included (round goal force X) (round goal force Y) :=
  goal_mono (fun v h => ⟨h.1, mono v _ _ inc h.2⟩) mono

theorem layer_step (mono : ∀ v X Y, Included X Y → force v X → force v Y) (k : Nat) :
    Included (layer goal force (k + 1)) (layer goal force k) := by
  induction k with
  | zero => exact fun _ _ => trivial
  | succ k ih => exact round_mono mono ih

theorem layer_mono (mono : ∀ v X Y, Included X Y → force v X → force v Y)
    {i j : Nat} (ij : i ≤ j) : Included (layer goal force j) (layer goal force i) := by
  induction j generalizing i with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    exact fun _ h => h
  | succ j ih =>
    by_cases eq : i = j + 1
    · subst i
      exact fun _ h => h
    · exact fun v h => ih (i := i) (by omega) v (layer_step mono j v h)

theorem stabilizes (finite : FinitelyMany V)
    (mono : ∀ v X Y, Included X Y → force v X → force v Y) :
    ∃ k, ∀ v, layer goal force k v ↔ wins goal force v := by
  classical
  obtain ⟨k, fixed⟩ := finite_ascending finite (fun i v => ¬ layer goal force i v)
    (fun _ _ le v absent hit => absent (layer_mono mono le v hit))
  refine ⟨k, fun v => ⟨?_, fun every => every k⟩⟩
  intro atK j
  exact Classical.byContradiction (fun no => (fixed v).mpr ⟨j, no⟩ atK)

theorem fixed (finite : FinitelyMany V)
    (mono : ∀ v X Y, Included X Y → force v X → force v Y) (v : V) :
    round goal force (wins goal force) v ↔ wins goal force v := by
  have bound (k : Nat) : Included (wins goal force) (layer goal force k) :=
    fun _ h => h k
  constructor
  · intro once k
    cases k with
    | zero => trivial
    | succ k => exact round_mono mono (bound k) _ once
  · intro all
    obtain ⟨k, stable⟩ := stabilizes finite mono
    exact round_mono mono (fun w h => (stable w).mp h) _ (all (k + 1))

/-- The region contains every postfixpoint of one repeatable round. -/
theorem greatest (mono : ∀ v X Y, Included X Y → force v X → force v Y)
    {X : Target V} (post : Included X (round goal force X)) :
    Included X (wins goal force) := by
  have atLayer (k : Nat) : Included X (layer goal force k) := by
    induction k with
    | zero => exact fun _ _ => trivial
    | succ k ih => exact fun v h => round_mono mono ih v (post v h)
  exact fun v hx k => atLayer k v hx

variable {n : Nat}


/-- The background is a single state formula in the object language. -/
abbrev Under (guard : Formula.State n) (f : Formula n) : Prop := Proves (imp guard.val f)

/-- The same finite table decides one-step moves for every coalition.
Exhaustiveness and exactness are required only under the persistent background
of the specified model construction. -/
structure Table (n : Nat) (V : Type u) where
  guard : Formula.State n
  persistent : Proves (imp guard.val (allPaths (always guard.val)))
  vertices : List V
  full : ∀ v, v ∈ vertices
  rows : V → Formula.State n
  exhaustive : Under guard (orList (vertices.map (fun v => (rows v).val)))
  unique : ∀ (env : Formula n → Prop) x y,
    eval env (rows x).val → eval env (rows y).val → x = y
  force : Coalition n → V → Target V → Prop
  mono : ∀ c v X Y, Included X Y → force c v X → force c v Y
  predecessor : ∀ c X, Under guard (iffF (OneStep.step c (region vertices rows X).val)
    (region vertices rows (fun v => force c v X)).val)

private theorem underOne {g : Formula.State n} {a b : Formula n} (h : Under g a)
    (law : ∀ env, eval env a → eval env b) : Under g b := by
  apply fromOne h
  simp only [eval_imp]
  exact fun env premise guard => law env (premise guard)

private theorem underTwo {g : Formula.State n} {a b c : Formula n}
    (h : Under g a) (k : Under g b) (law : ∀ env, eval env a → eval env b → eval env c) :
    Under g c := by
  apply fromTwo h k
  simp only [eval_imp]
  exact fun env left right guard => law env (left guard) (right guard)

private theorem under {g : Formula.State n} {a : Formula n} (h : Proves a) : Under g a :=
  fromOne h (fun _ proved => (eval_imp ..).mpr (fun _ => proved))


namespace Table
variable (T : Table n V)
local notation "F" => Formula n
local notation "R" => region T.vertices T.rows
local notation "P" => Under T.guard

include T in
theorem finite : FinitelyMany V :=
  ⟨T.vertices.length, fun i => T.vertices[i], fun v => List.mem_iff_get.mp (T.full v)⟩

theorem include_formula {X Y : Target V} (inc : Included X Y) :
    Proves (imp (R X).val (R Y).val) := by
  apply tautology
  intro env
  apply (eval_imp ..).mpr
  intro inX
  obtain ⟨v, mem, hx, row⟩ := (eval_region ..).mp inX
  exact (eval_region ..).mpr ⟨v, mem, inc v hx, row⟩

theorem whole_formula : Under T.guard (R whole).val := by
  apply underOne T.exhaustive
  intro env h
  obtain ⟨f, listed, hf⟩ := (eval_orList ..).mp h
  obtain ⟨v, mem, rfl⟩ := List.mem_map.mp listed
  exact (eval_region ..).mpr ⟨v, mem, trivial, hf⟩


private theorem union_formula (X Y : Target V) :
    Proves (imp (R (fun v => X v ∨ Y v)).val (disj (R X).val (R Y).val)) := by
  apply tautology
  intro env
  apply (eval_imp ..).mpr
  intro h
  obtain ⟨v, mem, hx | hy, row⟩ := (eval_region ..).mp h
  · exact (eval_disj ..).mpr (.inl ((eval_region ..).mpr ⟨v, mem, hx, row⟩))
  · exact (eval_disj ..).mpr (.inr ((eval_region ..).mpr ⟨v, mem, hy, row⟩))

private theorem intersection_formula (X Y : Target V) :
    Proves (iffF (R (fun v => X v ∧ Y v)).val (conj (R X).val (R Y).val)) := by
  apply tautology
  intro env
  apply (eval_iffF ..).mpr
  constructor
  · intro yes
    obtain ⟨v, mem, ⟨hx, hy⟩, row⟩ := (eval_region ..).mp yes
    exact ⟨(eval_region ..).mpr ⟨v, mem, hx, row⟩, (eval_region ..).mpr ⟨v, mem, hy, row⟩⟩
  · rintro ⟨left, right⟩
    obtain ⟨v, mem, hx, fv⟩ := (eval_region ..).mp left
    obtain ⟨w, _, hy, fw⟩ := (eval_region ..).mp right
    have eq := T.unique env v w fv fw
    exact (eval_region ..).mpr ⟨v, mem, ⟨hx, eq.symm ▸ hy⟩, fv⟩


private theorem compose {g : Formula.State n} {a b c : F}
    (h : Under g (imp a b)) (k : Under g (imp b c)) :
    Under g (imp a c) := underTwo h k (by simp; grind)

private theorem equivalence {g : Formula.State n} {a b : F}
    (h : Under g (imp a b)) (k : Under g (imp b a)) :
    Under g (iffF a b) := underTwo h k (by simp; grind)

/-- Classify reachability by a region obtained from the finite one-step
table. Every proof remains under the same background as the table. -/
theorem reach_formula (c : Coalition n) (b : Formula.State n) (B : Target V)
    (target : P (iffF b.val (R B).val)) :
    P (iffF (can c (eventually b.val)) (R (winning B (T.force c))).val) := by
  let W := winning B (T.force c)
  let want := can c (eventually b.val)
  have base : P (imp (R B).val want) :=
    compose (underOne target (by simp; grind)) (under (StrategicInduction.reachHere c b))
  have inner (k : Nat) : P (imp (R (stage B (T.force c) k)).val want) := by
    induction k with
    | zero => exact base
    | succ k ih =>
      let old := stage B (T.force c) k
      have take : P (imp (R (fun v => T.force c v old)).val want) :=
        compose (underOne (T.predecessor c old) (by simp; grind))
          (compose (RelativeInduction.next T.guard T.persistent c ih)
            (under (StrategicInduction.reachFromNext c b)))
      have throughCases : P (imp (disj (R B).val (R (fun v => T.force c v old)).val) want) :=
        underTwo base take (by simp; grind)
      exact compose (under (T.union_formula B _)) throughCases
  obtain ⟨k, stable⟩ := ReachabilityRegion.stabilizes (goal := B) T.finite (T.mono c)
  have positive : P (imp (R W).val want) :=
    compose (under (T.include_formula (fun v proof => (stable v).mpr proof))) (inner k)
  have here : P (imp b.val (R W).val) :=
    compose (underOne (b := imp b.val (R B).val) target (by simp; grind))
      (under (T.include_formula (fun v hit => ⟨0, hit⟩)))
  have next : P (imp (OneStep.step c (R W).val) (R W).val) :=
    compose (underOne (T.predecessor c W) (by simp; grind))
      (under (T.include_formula (fun v yes => ReachabilityRegion.closed T.finite (T.mono c) v yes)))
  have closure : P (imp (disj b.val (OneStep.step c (R W).val)) (R W).val) :=
    underTwo here next (by simp; grind)
  exact equivalence (RelativeInduction.guarded_reach T.guard T.persistent c b (R W) closure) positive

private theorem round_formula (c : Coalition n) (b : Formula.State n) (B Z : Target V)
    (target : P (iffF b.val (R B).val)) :
    P (iffF (can c (eventually (conj b.val (OneStep.step c (R Z).val))))
      (R (round B (T.force c) Z)).val) := by
  let a : Formula.State n := ⟨conj b.val (OneStep.step c (R Z).val), by
    change (b.val.isState && true) = true
    simp [b.property]⟩
  have goal : P (iffF a.val (R (fun v => B v ∧ T.force c v Z)).val) := by
    let middle := conj (R B).val (R (fun v => T.force c v Z)).val
    have replacement : P (iffF a.val middle) := by
      apply underTwo target (T.predecessor c Z)
      change ∀ env, eval env (iffF b.val (R B).val) →
        eval env (iffF (OneStep.step c (R Z).val) (R (fun v => T.force c v Z)).val) →
        eval env (iffF (conj b.val (OneStep.step c (R Z).val)) middle)
      simp only [middle, eval_iffF, eval_conj]
      grind
    have meet := T.intersection_formula B (fun v => T.force c v Z)
    exact underTwo replacement (under meet) (fun env h g =>
      (eval_iffF ..).mpr (((eval_iffF ..).mp h).trans ((eval_iffF ..).mp g).symm))
  exact T.reach_formula c a _ goal

/-- Both signs of the Büchi goal are derived from the region synthesized
by the two finite iterations, under the persistent guard of the table. -/
theorem buchi_formula (c : Coalition n) (b : Formula.State n) (B : Target V)
    (target : P (iffF b.val (R B).val)) :
    P (iffF (can c (always (eventually b.val))) (R (wins B (T.force c))).val) := by
  let W := wins B (T.force c)
  let want := can c (always (eventually b.val))
  have outer (k : Nat) : P (imp want (R (layer B (T.force c) k)).val) := by
    induction k with
    | zero =>
      change P (imp want (R whole).val)
      exact underOne T.whole_formula (fun v provided => (eval_imp ..).mpr (fun _ => provided))
    | succ k ih =>
      let earlier := layer B (T.force c) k
      change P (imp want (R (round B (T.force c) earlier)).val)
      have must : P (imp want (can c (eventually (conj b.val (OneStep.step c (R earlier).val))))) :=
        RelativeInduction.guarded_repeated_reaches T.guard T.persistent c b (R earlier) ih
      exact compose must (underOne (T.round_formula c b B earlier target) (by simp; grind))
  obtain ⟨k, stable⟩ := BuchiRegion.stabilizes (goal := B) T.finite (T.mono c)
  have necessary : P (imp want (R W).val) :=
    compose (outer k) (under (T.include_formula (fun v h => (stable v).mp h)))
  have reset : P (imp (R W).val (R (round B (T.force c) W)).val) :=
    under (T.include_formula (fun v h => (fixed T.finite (T.mono c) v).mpr h))
  have repeatable : P (imp (R W).val
      (can c (eventually (conj b.val (OneStep.step c (R W).val))))) :=
    compose reset (underOne (T.round_formula c b B W target) (by simp; grind))
  exact equivalence necessary
    (RelativeInduction.guarded_repeated_visits T.guard T.persistent c b (R W) repeatable)


theorem complement_formula (X : Target V) :
    P (iffF (R (fun v => ¬ X v)).val (neg (R X).val)) := by
  classical
  apply underOne T.whole_formula
  intro env someRow
  apply (eval_iffF ..).mpr
  constructor
  · intro outside inside
    obtain ⟨x, _, notX, rowX⟩ := (eval_region ..).mp outside
    obtain ⟨y, _, yesY, rowY⟩ := (eval_region ..).mp inside
    exact notX ((T.unique env y x rowY rowX) ▸ yesY)
  · intro outside
    obtain ⟨x, mem, _, rowX⟩ := (eval_region ..).mp someRow
    have notX : ¬ X x := fun yes => outside ((eval_region ..).mpr ⟨x, mem, yes, rowX⟩)
    exact (eval_region ..).mpr ⟨x, mem, notX, rowX⟩

theorem next_formula (c : Coalition n) (a : F) (A : Target V)
    (h : P (iffF a (R A).val)) :
    P (iffF (OneStep.step c a) (R (fun v => T.force c v A)).val) := by
  have forward : P (imp (OneStep.step c a) (OneStep.step c (R A).val)) :=
    RelativeInduction.next T.guard T.persistent c (underOne h (by simp; grind))
  have backward : P (imp (OneStep.step c (R A).val) (OneStep.step c a)) :=
    RelativeInduction.next T.guard T.persistent c (underOne h (by simp; grind))
  have equivalent := equivalence forward backward
  exact underTwo equivalent (T.predecessor c A) (fun v p q =>
    (eval_iffF ..).mpr (((eval_iffF ..).mp p).trans ((eval_iffF ..).mp q)))

/-- The classifier can be iterated in a single fixed table. The base tests
are supplied separately, so they can include already-coded past tests. -/
inductive Supported (base : F → Prop) : F → Prop where
  | given {a} : a.isState = true → base a → Supported base a
  | bot : Supported base bot
  | neg {a} : Supported base a → Supported base (neg a)
  | conj {a b} : Supported base a → Supported base b → Supported base (conj a b)
  | next (c : Coalition n) {a} : Supported base a → Supported base (OneStep.step c a)
  | reach (c : Coalition n) {a} : Supported base a → Supported base (can c (eventually a))
  | buchi (c : Coalition n) {a} : Supported base a → Supported base (can c (always (eventually a)))

theorem Supported.state {base : F → Prop} {a : F} (f : Supported base a) : a.isState = true := by
  induction f with
  | given h _ => exact h
  | neg _ ih => exact ih
  | conj _ _ left right => exact Bool.and_eq_true_iff.mpr ⟨left, right⟩
  | bot | next | reach | buchi => rfl

theorem classify {base : F → Prop}
    (labels : ∀ a, base a → ∃ X : Target V, P (iffF a (R X).val))
    {f : F} (supported : Supported base f) :
    ∃ X : Target V, P (iffF f (R X).val) := by
  induction supported with
  | given _ mem => exact labels _ mem
  | bot =>
    refine ⟨empty, under (tautology _ ?_)⟩
    intro v
    apply (eval_iffF ..).mpr
    exact ⟨fun bad => bad.elim, fun seen => by
      obtain ⟨_, _, impossible, _⟩ := (eval_region ..).mp seen
      exact impossible⟩
  | neg _ ih =>
    obtain ⟨X, atX⟩ := ih
    refine ⟨fun v => ¬ X v, underTwo atX (T.complement_formula X) ?_⟩
    intro v checked complement
    exact (eval_iffF ..).mpr ((not_congr ((eval_iffF ..).mp checked)).trans
      ((eval_iffF ..).mp complement).symm)
  | @conj a b _ _ ia ib =>
    obtain ⟨X, atX⟩ := ia
    obtain ⟨Y, atY⟩ := ib
    have pair : P (iffF (conj a b) (conj (R X).val (R Y).val)) := underTwo atX atY (by
      simp only [eval_iffF, eval_conj]
      exact fun _ x y => and_congr x y)
    refine ⟨fun v => X v ∧ Y v, underTwo pair (under (T.intersection_formula X Y)) ?_⟩
    intro v h g
    exact (eval_iffF ..).mpr (((eval_iffF ..).mp h).trans ((eval_iffF ..).mp g).symm)
  | next c _ ih =>
    obtain ⟨X, known⟩ := ih
    exact ⟨_, T.next_formula c _ X known⟩
  | reach c support ih =>
    obtain ⟨X, known⟩ := ih
    exact ⟨_, T.reach_formula c ⟨_, support.state⟩ X known⟩
  | buchi c support ih =>
    obtain ⟨X, known⟩ := ih
    exact ⟨_, T.buchi_formula c ⟨_, support.state⟩ X known⟩

/-- One table provides signed derivations for every supported goal,
including several nested goals for different coalitions. -/
theorem classify_each {base : F → Prop}
    (labels : ∀ a, base a → ∃ X : Target V, P (iffF a (R X).val))
    (goals : List F) (supported : ∀ f ∈ goals, Supported base f) :
    ∃ table : F → Target V, ∀ f ∈ goals, P (iffF f (R (table f)).val) := by
  classical
  let table := fun f => if mem : f ∈ goals then (T.classify labels (supported f mem)).choose else empty
  refine ⟨table, fun f mem => ?_⟩
  have checked := (T.classify labels (supported f mem)).choose_spec
  simpa only [table, dite_eq_left mem] using checked


/-- Classify a disjunction of two Büchi goals with the same coalition
strategy. Different outcomes may satisfy different disjuncts. -/
theorem classify_buchi_disjunction {base : F → Prop}
    (labels : ∀ a, base a → ∃ X : Target V, P (iffF a (R X).val))
    (c : Coalition n) {a b : F} (left : Supported base a) (right : Supported base b) :
    ∃ X : Target V, P (iffF (can c (disj (always (eventually a)) (always (eventually b))))
      (R X).val) := by
  have union : Supported base (disj a b) := .neg (.conj (.neg left) (.neg right))
  obtain ⟨X, classified⟩ := T.classify labels (.buchi c union)
  have equiv := StrategicInduction.canRepeatedOr c ⟨a, left.state⟩ ⟨b, right.state⟩
  exact ⟨X, underTwo (under equiv) classified (fun _ h k =>
    (eval_iffF ..).mpr (((eval_iffF ..).mp h).trans ((eval_iffF ..).mp k)))⟩

end Table
end ATLstarPast.BuchiRegion






