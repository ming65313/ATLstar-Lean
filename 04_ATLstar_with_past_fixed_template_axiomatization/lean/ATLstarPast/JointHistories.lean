import ATLstarPast.PathChoice
import ATLstarPast.CanonicalOrigin

/-! Backward reachability for simultaneous existential requirements.
A row contains one linear type per continuation, at the same history. -/
namespace ATLstarPast.JointHistories
open Expr BooleanReasoning CanonicalTypes CanonicalWalk TemporalDerivations PathChoice
variable {n : Nat}
local notation "F" => Formula n

def allOf (fs : List F) : F := fs.foldr conj top

@[simp] theorem eval_allOf (v : F → Prop) (fs : List F) :
    eval v (allOf fs) ↔ ∀ f ∈ fs, eval v f := by
  induction fs with
  | nil => simp [allOf]
  | cons a fs ih =>
    change (eval v a ∧ eval v (allOf fs)) ↔ _
    rw [ih, List.forall_mem_cons]


theorem entails_all (fs : List F) {base : F} (each : ∀ a ∈ fs, Proves (imp base a)) :
    Proves (imp base (allOf fs)) := by
  induction fs with
  | nil => exact tautology _ (by simp)
  | cons a fs ih =>
    exact fromTwo (each a List.mem_cons_self) (ih (fun b hb => each b (List.mem_cons_of_mem _ hb)))
      (by simp [allOf] <;> grind)

def joint (row : List F) : F := allOf (row.map somePath)

theorem extract {base : F} {tests : List F} (consistent : Consistent base)
    (cover : Proves (imp base (orList tests))) :
    ∃ f ∈ tests, Consistent (conj base f) := by
  classical
  apply Classical.byContradiction
  intro no
  have eliminate : Proves (imp (orList tests) (neg base)) := by
    apply cases_left
    intro f mem
    have bad : Proves (neg (conj base f)) := Classical.byContradiction (fun h => no ⟨f, mem, h⟩)
    exact fromOne bad (by simp <;> grind)
  exact consistent (fromTwo cover eliminate (by simp <;> grind))

theorem some_consistent {f : F} (h : Consistent (somePath f)) : Consistent f := by
  intro no
  have deny : Proves (imp f bot) := fromOne no (by simp)
  exact h (fromTwo (mapSome deny) someBot (by simp <;> grind))

theorem previous_consistent {f : F} (h : Consistent (previous f)) : Consistent f := by
  intro no
  have deny : Proves (imp f bot) := fromOne no (by simp)
  exact h (fromTwo (mapY deny) previousBot (by simp <;> grind))

theorem choose_previous {base target : F} (S : List F) (consistent : Consistent base)
    (hasPast : Proves (imp base (previous top))) (hasTarget : Proves (imp base (somePath target))) :
    ∃ e ∈ cubes S, Consistent (conj base (somePath (conj target (previous e)))) := by
  let mark : Formula.State n := ⟨allPaths (previous top), rfl⟩
  let cases := (cubes S).map (fun e => conj target (previous e))
  have liftGuard : Proves (imp base mark.val) :=
    fromTwo hasPast previousTopState (by simp [mark] <;> grind)
  have both : Proves (imp base (somePath (conj mark.val target))) :=
    fromTwo (fromTwo liftGuard hasTarget (by simp <;> grind) :
      Proves (imp base (conj mark.val (somePath target)))) (extractSome mark target) (by simp <;> grind)
  have cover : Proves (imp (conj mark.val target) (orList cases)) := by
    apply fromTwo previousTopState (previousCover S)
    intro v state old
    apply (eval_imp ..).mpr
    rintro ⟨hasMark, hit⟩
    have hasDepth := (eval_iffF ..).mp state |>.mp hasMark
    obtain ⟨a, known, yes⟩ := (eval_orList ..).mp ((eval_imp ..).mp old hasDepth)
    obtain ⟨e, mem, rfl⟩ := List.mem_map.mp known
    exact (eval_orList ..).mpr ⟨_, List.mem_map.mpr ⟨e, mem, rfl⟩, hit, yes⟩
  have rule : Proves (imp base (orList (cases.map somePath))) :=
    fromTwo both (someCases cases cover) (by simp <;> grind)
  obtain ⟨f, mem, hf⟩ := extract consistent rule
  obtain ⟨a, there, rfl⟩ := List.mem_map.mp mem
  obtain ⟨e, cube, rfl⟩ := List.mem_map.mp there
  exact ⟨e, cube, hf⟩

def rows (S : List F) : Nat → List (List F)
  | 0 => [[]]
  | m + 1 => (cubes S).flatMap (fun e => (rows S m).map (List.cons e))

theorem row_size {S : List F} {m : Nat} {es : List F} (h : es ∈ rows S m) :
    es.length = m ∧ ∀ e ∈ es, e ∈ cubes S := by
  induction m generalizing es with
  | zero =>
    have eq := List.mem_singleton.mp h
    subst es
    simp
  | succ m ih =>
    obtain ⟨a, ha, more⟩ := List.mem_flatMap.mp h
    obtain ⟨rest, mem, rfl⟩ := List.mem_map.mp more
    obtain ⟨len, saved⟩ := ih mem
    exact ⟨by simp [len], fun e he => (List.mem_cons.mp he).elim (fun eq => eq ▸ ha) (saved e)⟩

inductive RowEdge : List F → List F → Prop where
  | nil : RowEdge [] []
  | cons {e d : F} {es ds : List F} : Edge e d → RowEdge es ds → RowEdge (e :: es) (d :: ds)

theorem RowEdge.atIndex {es ds : List F} (edge : RowEdge es ds) :
    ∀ i (he : i < es.length) (hd : i < ds.length), Edge es[i] ds[i] := by
  induction edge with
  | nil => intro i h; simp at h
  | cons first _ ih =>
    intro i he hd
    cases i with
    | zero => exact first
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ he) (Nat.lt_of_succ_lt_succ hd)

def previousChoices (es ds : List F) : F :=
  allOf (List.zipWith (fun e d => somePath (conj d (previous e))) es ds)

theorem choose_row (S targets : List F) {base : F} (consistent : Consistent base)
    (hasPast : Proves (imp base (previous top)))
    (hasTargets : ∀ d ∈ targets, Proves (imp base (somePath d))) :
    ∃ earlier ∈ rows S targets.length, RowEdge earlier targets ∧
      Consistent (conj base (previousChoices earlier targets)) := by
  induction targets generalizing base with
  | nil =>
    exact ⟨[], List.mem_singleton_self _,
      .nil, consistent.consequence (tautology _ (by simp [previousChoices, allOf]))⟩
  | cons d rest ih =>
    obtain ⟨e, cube, next⟩ := choose_previous S consistent hasPast (hasTargets d List.mem_cons_self)
    obtain ⟨es, mem, edges, last⟩ := ih next
      (fromOne hasPast (by simp <;> grind))
      (fun f hf => fromOne (hasTargets f (List.mem_cons_of_mem _ hf)) (by simp <;> grind))
    refine ⟨e :: es, List.mem_flatMap.mpr ⟨e, cube, List.mem_map.mpr ⟨es, mem, rfl⟩⟩,
      .cons (edge_of_some_previous next) edges, last.consequence ?_⟩
    exact tautology _ (by simp [previousChoices, allOf]; grind)

theorem previous_joint {es ds : List F} (edge : RowEdge es ds) :
    Proves (imp (conj (previous top) (previousChoices es ds)) (previous (joint es))) := by
  induction edge with
  | nil => exact tautology _ (by simp [joint, allOf, previousChoices])
  | @cons e d es ds step rest ih =>
    have witness : Proves (imp (somePath (conj d (previous e))) (previous (somePath e))) :=
      fromTwo (mapSome (tautology (imp (conj d (previous e)) (previous e)) (by simp)))
        (somePrevious e) (by simp <;> grind)
    have combine := previousBoth (somePath e) (joint es)
    have one : Proves (imp (conj (previous top) (previousChoices (e :: es) (d :: ds)))
        (conj (previous (somePath e)) (previous (joint es)))) := by
      apply fromTwo witness ih
      change ∀ v, eval v (imp (somePath (conj d (previous e))) (previous (somePath e))) →
        eval v (imp (conj (previous top) (previousChoices es ds)) (previous (joint es))) →
        eval v (imp (conj (previous top) (conj (somePath (conj d (previous e))) (previousChoices es ds)))
          (conj (previous (somePath e)) (previous (joint es))))
      simp only [eval_imp, eval_conj]
      grind
    exact fromTwo one combine (by simp only [joint, allOf, List.map_cons, List.foldr_cons, eval_imp]; grind)

def Vertex (S : List F) (m : Nat) :=
  {row : List F // row ∈ rows S m ∧ Consistent (joint row)}

def edge {S : List F} {m : Nat} (e d : Vertex S m) : Prop :=
  RowEdge e.val d.val

def atOrigin {S : List F} {m : Nat} (d : Vertex S m) : Prop :=
  Consistent (conj (joint d.val) (neg (previous top)))

private theorem refute_previous {r : F} (closed : Proves (imp r (previous r))) : Proves (neg r) := by
  have depth : Proves (imp r (previous top)) :=
    fromTwo closed (previousTop r) (by simp <;> grind)
  have deny : Proves (imp (neg (previous r)) (neg r)) := fromOne closed (by simp <;> grind)
  have push : Proves (imp (neg r) (nextTime (neg (previous r)))) :=
    fromTwo (nextPrevious r) (nextNot (previous r)) (by simp <;> grind)
  have along : Proves (imp (neg r) (nextTime (neg r))) :=
    fromTwo push (mapX deny) (by simp <;> grind)
  exact refute_backward_closed depth along

/-- The whole tuple reaches its designated current types from one common
origin. Every vertex on the route records joint consistency. -/
theorem reaches_origin {S : List F} {m : Nat} (target : Vertex S m) :
    ∃ root, atOrigin root ∧ ∃ path : Segment edge root, path.vertex path.len = target := by
  classical
  apply Classical.byContradiction
  intro no
  let V := Vertex S m
  let listed (r : List F) := ∃ v : V, v.val = r ∧ Reach edge v target
  let rowsIn := (rows S m).filter (fun r => decide (listed r))
  let region := orList (rowsIn.map joint)
  have inclusion (v : V) (route : Reach edge v target) : Proves (imp (joint v.val) region) := by
    apply tautology
    intro env
    apply (eval_imp ..).mpr
    intro hit
    have inRows : v.val ∈ rowsIn :=
      List.mem_filter.mpr ⟨v.property.1, decide_eq_true ⟨v, rfl, route⟩⟩
    exact (eval_orList ..).mpr ⟨_, List.mem_map.mpr ⟨_, inRows, rfl⟩, hit⟩
  have closed : Proves (imp region (previous region)) := by
    apply cases_left
    intro f mem
    obtain ⟨r, entry, rfl⟩ := List.mem_map.mp mem
    obtain ⟨v, rfl, route⟩ := of_decide_eq_true (List.mem_filter.mp entry).2
    have past : Proves (imp (joint v.val) (previous top)) := by
      have forced : ¬ atOrigin v := fun origin => no ⟨v, origin, route.route⟩
      have denial : Proves (neg (conj (joint v.val) (neg (previous top)))) :=
        Classical.byContradiction forced
      exact fromOne denial (by simp <;> grind)
    let base := conj (joint v.val) (neg (previous region))
    have cannot : ¬ Consistent base := by
      intro both
      have hasPast : Proves (imp base (previous top)) := fromOne past (by simp [base] <;> grind)
      have hasTargets : ∀ d ∈ v.val, Proves (imp base (somePath d)) := by
        intro d hd
        apply tautology
        intro env
        apply (eval_imp ..).mpr
        intro value
        exact (eval_allOf env (v.val.map somePath)).mp value.1 _ (List.mem_map_of_mem hd)
      obtain ⟨es, cube, steps, possible⟩ := choose_row S v.val both hasPast hasTargets
      have prev : Proves (imp (conj base (previousChoices es v.val)) (previous (joint es))) :=
        fromTwo hasPast (previous_joint steps) (by simp <;> grind)
      have earlier : Consistent (joint es) := previous_consistent (possible.consequence prev)
      have size := (row_size v.property.1).1
      let source : V := ⟨es, size ▸ cube, earlier⟩
      have advances : Reach edge source target := route.prepend steps
      have inRegion := mapY (inclusion source advances)
      exact possible (fromTwo prev inRegion (by simp [base, source] <;> grind))
    have impossible : Proves (neg base) := Classical.byContradiction cannot
    exact fromOne impossible (by simp [base] <;> grind)
  exact target.property.2 (fromTwo (inclusion target .start) (refute_previous closed) (by simp <;> grind))


/-- Choose a signed type for every existential goal while keeping the
conjunction of those existential type requirements consistent. -/
theorem choose_targets (S targets : List F) {base : F} (consistent : Consistent base)
    (hasTargets : ∀ d ∈ targets, Proves (imp base (somePath d)))
    (tracked : ∀ a ∈ targets, a ∈ S) :
    ∃ row ∈ rows S targets.length, Consistent (conj base (joint row)) ∧
      ∀ i (hr : i < row.length) (ht : i < targets.length), Member row[i] targets[i] := by
  induction targets generalizing base with
  | nil =>
    exact ⟨[], List.mem_singleton_self _,
      consistent.consequence (tautology _ (by simp [joint, allOf])), fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | cons target rest ih =>
    let cases := (cubes S).map (conj target)
    have cover : Proves (imp target (orList cases)) := by
      apply fromOne (CanonicalTypes.cover S)
      intro v covered
      apply (eval_imp ..).mpr
      intro hit
      obtain ⟨d, mem, hd⟩ := (eval_orList ..).mp covered
      exact (eval_orList ..).mpr ⟨_, List.mem_map.mpr ⟨d, mem, rfl⟩, hit, hd⟩
    have existsCase : Proves (imp base (orList (cases.map somePath))) :=
      fromTwo (hasTargets target List.mem_cons_self) (someCases cases cover) (by simp <;> grind)
    obtain ⟨pick, inList, next⟩ := extract consistent existsCase
    obtain ⟨desc, inCases, rfl⟩ := List.mem_map.mp inList
    obtain ⟨d, inCubes, rfl⟩ := List.mem_map.mp inCases
    have cooccurs : Consistent (conj target d) :=
      some_consistent (next.consequence (tautology _ (by simp <;> grind)))
    have sign (mem : target ∈ S) : Member d target := by
      obtain ⟨v, both, _⟩ := assignment cooccurs [] (by simp)
      exact (decides inCubes mem v both.2).mpr both.1
    obtain ⟨tail, mem, possible, other⟩ := ih next (fun f hf =>
      fromOne (hasTargets f (List.mem_cons_of_mem _ hf)) (by simp <;> grind)) (fun f hf => tracked f (List.mem_cons_of_mem _ hf))
    have weaken : Proves (imp (somePath (conj target d)) (somePath d)) :=
      mapSome (tautology (imp (conj target d) d) (by simp))
    refine ⟨d :: tail, List.mem_flatMap.mpr ⟨d, inCubes, List.mem_map.mpr ⟨tail, mem, rfl⟩⟩,
      possible.consequence (fromOne weaken (by simp [joint, allOf] <;> grind)), ?_⟩
    intro i hr ht
    cases i with
    | zero => exact sign (tracked target List.mem_cons_self)
    | succ i => exact other i (Nat.lt_of_succ_lt_succ hr) (Nat.lt_of_succ_lt_succ ht)

/-- At a jointly consistent history, two path types agree on every
tracked state formula, including each tracked proposition. -/
theorem state_agreement {S : List F} {m : Nat} (v : Vertex S m) (s : Formula.State n)
    (recorded : s.val ∈ S) {a b : F} (ha : a ∈ v.val) (hb : b ∈ v.val) :
    Member a s.val ↔ Member b s.val := by
  classical
  have forces (e : F) (he : e ∈ v.val) (state : Formula.State n) (hit : Member e state.val) :
      Proves (imp (joint v.val) state.val) := by
    have refineGoal : Proves (imp e (conj state.val e)) :=
      tautology _ (fun env => (eval_imp ..).mpr (fun current => ⟨hit env current, current⟩))
    have extractCurrent : Proves (imp (somePath e) state.val) :=
      fromTwo (mapSome refineGoal) (extractSome state e) (by simp <;> grind)
    apply fromOne extractCurrent
    intro env law
    apply (eval_imp ..).mpr
    intro all
    exact (eval_imp ..).mp law ((eval_allOf ..).mp all _ (List.mem_map_of_mem he))
  have agrees (e f : F) (he : e ∈ v.val) (hf : f ∈ v.val) (hit : Member e s.val) : Member f s.val := by
    apply Classical.byContradiction
    intro absent
    have signed : Member f (neg s.val) := by
      intro env here current
      exact absent ((decides ((row_size v.property.1).2 f hf) recorded env here).mpr current)
    exact v.property.2 (fromTwo (forces e he s hit) (forces f hf ⟨neg s.val, s.property⟩ signed)
      (by simp <;> grind))
  exact ⟨agrees a b ha hb, agrees b a hb ha⟩

theorem origin_component {S : List F} {m : Nat} (root : Vertex S m) (atRoot : atOrigin root)
    {f : F} (mem : f ∈ root.val) : ¬ Member f (previous top) := by
  intro yes
  have toward : Proves (imp f (previous top)) :=
    tautology _ (fun env => (eval_imp ..).mpr (yes env))
  have forces : Proves (imp (somePath f) (previous top)) :=
    fromTwo (mapSome toward) somePreviousTop (by simp <;> grind)
  apply atRoot
  apply fromOne forces
  intro env law
  intro both
  exact both.2 ((eval_imp ..).mp law ((eval_allOf ..).mp both.1 _ (List.mem_map_of_mem mem)))

end ATLstarPast.JointHistories
