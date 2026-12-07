import ATLstarPast.CanonicalStrategy

/-! Joint successor selection for the queue construction. A positive
obligation is enforceable by its coalition. A dual obligation meets every
target that its coalition can enforce. The entire configured prefix counts
as one obligation, using its combined modality. -/
namespace ATLstarPast.JointSuccessor
open Effectivity

universe u
variable {n : Nat} {V : Type u}

structure Goal (n : Nat) (V : Type u) where
  coalition : Coalition n
  target : Target V

def Hit (power : Coalition n → Target V → Prop) (g : Goal n V) : Prop :=
  ∀ X, power g.coalition X → ∃ v, X v ∧ g.target v

theorem hit_iff_not_enforces_complement {power : Coalition n → Target V → Prop}
    (laws : Laws power) (g : Goal n V) :
    Hit power g ↔ ¬ power g.coalition (fun v => ¬ g.target v) := by
  classical
  constructor
  · intro hit avoids
    obtain ⟨v, nv, yes⟩ := hit _ avoids
    exact nv yes
  · intro notAvoids X canX
    apply Classical.byContradiction
    intro no
    apply notAvoids
    exact laws.up _ X _ (fun v hx yes => no ⟨v, hx, yes⟩) canX

def coalitionOf : List (Goal n V) → Coalition n
  | [] => 0
  | g :: rest => g.coalition ||| coalitionOf rest

theorem coalitionOf_member (goals : List (Goal n V)) (i : Fin n) :
    Reports.Member (coalitionOf goals) i ↔
      ∃ g ∈ goals, Reports.Member g.coalition i := by
  induction goals with
  | nil => simp [coalitionOf, Reports.Member]
  | cons g rest ih =>
    change ((g.coalition ||| coalitionOf rest).getLsbD i.val = true) ↔ _
    simp only [BitVec.getLsbD_or, Bool.or_eq_true]
    change (Reports.Member g.coalition i ∨ Reports.Member (coalitionOf rest) i) ↔ _
    rw [ih]
    simp only [List.mem_cons]
    grind

theorem disjoint_of_no_shared_member {c e : Coalition n}
    (exclusive : ∀ i : Fin n, Reports.Member c i → Reports.Member e i → False) :
    c &&& e = 0 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  simp
  intro left
  apply Bool.eq_false_iff.mpr
  intro right
  exact exclusive ⟨j,hj⟩ left right

def compatible (goals : List (Goal n V)) : Prop :=
  goals.Pairwise (fun g h => g.coalition &&& h.coalition = 0)

def common (power : Coalition n → Target V → Prop) (goals : List (Goal n V)) :
    Target V := fun v => support power v ∧ ∀ g ∈ goals, g.target v

theorem enforce_common {power : Coalition n → Target V → Prop}
    (laws : Laws power) (finite : FinitelyMany V) (goals : List (Goal n V))
    (disjoint : compatible goals) (positive : ∀ g ∈ goals, power g.coalition g.target) :
    power (coalitionOf goals) (common power goals) := by
  induction goals with
  | nil =>
    exact laws.up 0 (support power) _ (fun v hv => ⟨hv, by simp⟩)
      (support_enforceable laws finite)
  | cons g rest ih =>
    obtain ⟨separate, disjointRest⟩ := List.pairwise_cons.mp disjoint
    have noOverlap : g.coalition &&& coalitionOf rest = 0 := by
      apply disjoint_of_no_shared_member
      intro i hi joined
      obtain ⟨h, mem, jh⟩ := (coalitionOf_member rest i).mp joined
      have different := congrArg (fun c : Coalition n => c.getLsbD i.val) (separate h mem)
      simp [Reports.Member] at hi jh different
      simp [hi, jh] at different
    have restPowers := ih disjointRest (fun h mem => positive h (List.mem_cons_of_mem _ mem))
    have both := laws.union _ _ _ _ noOverlap (positive g (by simp)) restPowers
    exact laws.up _ _ _ (fun v hv => ⟨hv.2.1, fun h mem =>
      (List.mem_cons.mp mem).elim (fun eq => eq ▸ hv.1) (hv.2.2 h)⟩) both

/-- The positive case of the joint selection lemma, including the empty prefix. -/
theorem choose_positive {power : Coalition n → Target V → Prop}
    (laws : Laws power) (finite : FinitelyMany V) (goals : List (Goal n V))
    (disjoint : compatible goals) (positive : ∀ g ∈ goals, power g.coalition g.target) :
    ∃ v, common power goals v := by
  classical
  apply Classical.byContradiction
  intro no
  exact laws.safe _ (laws.up _ _ empty (fun v hv => no ⟨v, hv⟩)
    (enforce_common laws finite goals disjoint positive))

/-- Both cases involving a negative request reduce to this statement. When
the negative is in the prefix its coalition has already had the positive
prefix coalitions subtracted. -/
theorem choose_mixed {power : Coalition n → Target V → Prop}
    (laws : Laws power) (finite : FinitelyMany V) (goals : List (Goal n V))
    (disjoint : compatible goals) (positive : ∀ g ∈ goals, power g.coalition g.target)
    (negative : Goal n V) (hits : Hit power negative)
    (included : ∀ g ∈ goals, ∀ i : Fin n,
      Reports.Member g.coalition i → Reports.Member negative.coalition i) :
    ∃ v, common power goals v ∧ negative.target v := by
  apply hits
  apply coalition_mono laws (c := coalitionOf goals)
  · intro i hi
    obtain ⟨g, mem, hg⟩ := (coalitionOf_member goals i).mp hi
    exact included g mem i hg
  · exact enforce_common laws finite goals disjoint positive

section Syntactic

open Expr BooleanReasoning CanonicalTypes CanonicalStrategy
local notation "F" => Formula n

theorem read_source_power {source row : F} (names : List F)
    (description : row ∈ cubes (tests .next names))
    (consistent : Consistent (conj source row))
    (coalition : Coalition n) (X : Target (BitVec names.length))
    (law : Proves (imp source (query .next coalition (tau names X)))) :
    powers .next names row coalition X := by
  obtain ⟨v, both, laws⟩ := assignment consistent
    [imp source (query .next coalition (tau names X))] (by simpa using law)
  have atSource := (eval_imp v source (query .next coalition (tau names X))).mp
    (laws _ List.mem_cons_self) both.1
  exact (decides description (test_mem .next names coalition X) v both.2).mpr atSource

theorem positive_from_source {source row : F} (names : List F)
    (description : row ∈ cubes (tests .next names))
    (consistent : Consistent (conj source row)) (coalition : Coalition n)
    {goal : F} (listed : goal ∈ names)
    (law : Proves (imp source (can coalition (nextTime goal)))) :
    powers .next names row coalition (accepts names goal) := by
  have compare := query_listed .next names coalition listed
  have lifted : Proves (imp source (query .next coalition (tau names (accepts names goal)))) :=
    fromTwo law compare (by simp [query, payload]; grind)
  exact read_source_power names description consistent coalition _ lifted

theorem negative_from_source {source row : F} (names : List F)
    (description : row ∈ cubes (tests .next names))
    (consistent : Consistent (conj source row)) (coalition : Coalition n)
    {goal : F} (listed : goal ∈ names)
    (law : Proves (imp source (dual coalition (nextTime goal)))) :
    Hit (powers .next names row) ⟨coalition, accepts names goal⟩ := by
  have rowCons : Consistent row := consistent.consequence (tautology _ (by simp))
  apply (hit_iff_not_enforces_complement (type_laws .next names description rowCons) _).mpr
  intro avoids
  let X : Target (BitVec names.length) := fun v => ¬ accepts names goal v
  have toNeg : Proves (imp (tau names X) (neg goal)) := by
    apply tautology
    intro v
    exact (eval_imp ..).mpr (fun ht yes => (tau_correct ..).mp ht
      ((accepts_reading names listed v).mpr yes))
  have pushes := mapQuery .next coalition toNeg
  have lifts := OneStep.mapCan coalition
    (fromOne (TemporalDerivations.nextNot goal) (by simp; grind) :
      Proves (imp (nextTime (neg goal)) (neg (nextTime goal))))
  obtain ⟨v, both, proved⟩ := assignment consistent
    [imp source (dual coalition (nextTime goal)),
      imp (query .next coalition (tau names X)) (query .next coalition (neg goal)),
      imp (can coalition (nextTime (neg goal))) (can coalition (neg (nextTime goal)))] (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact law
    · exact pushes
    · exact lifts)
  have excluded := (eval_imp v source (dual coalition (nextTime goal))).mp
    (proved _ List.mem_cons_self) both.1
  have accepted : eval v (query .next coalition (tau names X)) := avoids v both.2
  have pre := (eval_imp v (query .next coalition (tau names X)) (query .next coalition (neg goal))).mp
    (proved _ (by simp)) accepted
  exact excluded ((eval_imp v (can coalition (nextTime (neg goal)))
    (can coalition (neg (nextTime goal)))).mp (proved _ (by simp)) pre)

theorem label_entails_target (names : List F) {goal : F} (listed : goal ∈ names)
    {code : BitVec names.length} (yes : accepts names goal code) :
    Proves (imp (letter names code) goal) := by
  apply tautology
  intro v
  apply (eval_imp ..).mpr
  intro label
  exact (accepts_reading names listed v).mp ((letter_correct ..).mp label ▸ yes)

end Syntactic

end ATLstarPast.JointSuccessor

