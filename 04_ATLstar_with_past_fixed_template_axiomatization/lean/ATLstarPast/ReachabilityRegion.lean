import ATLstarPast.StrategicInduction
import ATLstarPast.Effectivity

/-! Generate the existential reachability region from finite one-step data,
then exclude the remaining rows by a derivation in the fixed calculus. -/
namespace ATLstarPast.ReachabilityRegion
open Expr BooleanReasoning CanonicalTypes Effectivity
universe u
variable {V : Type u}

def stage (goal : Target V) (force : V → Target V → Prop) : Nat → Target V
  | 0 => goal
  | k + 1 => fun v => goal v ∨ force v (stage goal force k)

def winning (goal : Target V) (force : V → Target V → Prop) : Target V :=
  fun v => ∃ k, stage goal force k v

variable {goal : Target V} {force : V → Target V → Prop}

theorem stage_step (mono : ∀ v X Y, Included X Y → force v X → force v Y) (k : Nat) :
    Included (stage goal force k) (stage goal force (k + 1)) := by
  induction k with
  | zero => exact fun _ h => Or.inl h
  | succ k ih => exact fun v h => h.imp id (mono v _ _ ih)

theorem stage_mono (mono : ∀ v X Y, Included X Y → force v X → force v Y)
    {i j : Nat} (ij : i ≤ j) : Included (stage goal force i) (stage goal force j) := by
  induction j generalizing i with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    exact fun _ h => h
  | succ j ih =>
    by_cases eq : i = j + 1
    · subst i
      exact fun _ h => h
    · exact fun v h => stage_step mono j v (ih (i := i) (by omega) v h)

/-- A monotone sequence of subsets of a finite universe reaches its union. -/
theorem finite_ascending (finite : FinitelyMany V) (sets : Nat → Target V)
    (increases : ∀ i j, i ≤ j → Included (sets i) (sets j)) :
    ∃ k, ∀ v, sets k v ↔ ∃ j, sets j v := by
  classical
  obtain ⟨size, code, onto⟩ := finite
  have bound (xs : List V) : ∃ k, ∀ v ∈ xs, (∃ j, sets j v) → sets k v := by
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons v rest ih =>
      obtain ⟨i, covered⟩ := ih
      by_cases win : ∃ j, sets j v
      · obtain ⟨j, atJ⟩ := win
        refine ⟨max i j, fun x mem hx => ?_⟩
        rcases List.mem_cons.mp mem with rfl | later
        · exact increases j _ (Nat.le_max_right i j) _ atJ
        · exact increases i _ (Nat.le_max_left i j) _ (covered _ later hx)
      · refine ⟨i, fun x mem hx => ?_⟩
        rcases List.mem_cons.mp mem with rfl | later
        · exact (win hx).elim
        · exact covered _ later hx
  obtain ⟨k, atK⟩ := bound (List.ofFn code)
  exact ⟨k, fun v => ⟨fun h => ⟨k, h⟩, atK v (List.mem_ofFn.mpr (onto v))⟩⟩

theorem stabilizes (finite : FinitelyMany V)
    (mono : ∀ v X Y, Included X Y → force v X → force v Y) :
    ∃ k, ∀ v, stage goal force k v ↔ winning goal force v :=
  finite_ascending finite (stage goal force) (fun _ _ h => stage_mono mono h)

theorem goal_mono {larger : Target V} (inc : Included goal larger)
    (mono : ∀ v X Y, Included X Y → force v X → force v Y) :
    Included (winning goal force) (winning larger force) := by
  have advance (k : Nat) : Included (stage goal force k) (stage larger force k) := by
    induction k with
    | zero => exact inc
    | succ k ih => exact fun v h => h.imp (inc v) (mono v _ _ ih)
  exact fun v ⟨k, h⟩ => ⟨k, advance k v h⟩

theorem closed (finite : FinitelyMany V)
    (mono : ∀ v X Y, Included X Y → force v X → force v Y) (v : V)
    (move : force v (winning goal force)) : winning goal force v := by
  obtain ⟨k, all⟩ := stabilizes finite mono
  exact ⟨k + 1, Or.inr (mono v _ _ (fun x h => (all x).mpr h) move)⟩

variable {n : Nat}
local notation "F" => Formula n

private theorem disjunction_state (fs : List F) (states : ∀ f ∈ fs, f.isState = true) :
    Formula.isState (orList fs) = true := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases fs with
    | nil => exact states f (by simp)
    | cons g gs =>
      change (f.isState && Formula.isState (orList (g :: gs))) = true
      exact Bool.and_eq_true_iff.mpr ⟨states f (by simp), ih (fun a ha => states a (List.mem_cons_of_mem _ ha))⟩

noncomputable def region (vertices : List V) (rows : V → Formula.State n) (targets : Target V) :
    Formula.State n := by
  classical
  let marked := (vertices.filter (fun v => decide (targets v))).map (fun v => (rows v).val)
  exact ⟨orList marked, disjunction_state marked (fun f mem => by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp mem
    exact (rows v).property)⟩

theorem eval_region (vertices : List V) (rows : V → Formula.State n)
    (targets : Target V) (v : F → Prop) :
    eval v (region vertices rows targets).val ↔
      ∃ x ∈ vertices, targets x ∧ eval v (rows x).val := by
  classical
  simp only [region, eval_orList, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨x, ⟨mem, yes⟩, rfl⟩, hit⟩
    exact ⟨x, mem, yes, hit⟩
  · rintro ⟨x, mem, yes, hit⟩
    exact ⟨(rows x).val, ⟨x, ⟨mem, yes⟩, rfl⟩, hit⟩

/-- From a finite exhaustive table with accurate negative one-step signs,
the algorithmically generated losing rows refute strategic reachability.
The table is used only in the metaproof, through finite Boolean derivations. -/
theorem excludes_losing (coal : Coalition n) (b : Formula.State n)
    (vertices : List V) (full : ∀ v, v ∈ vertices) (rows : V → Formula.State n)
    (exhaustive : Proves (orList (vertices.map (fun v => (rows v).val))))
    (unique : ∀ (env : F → Prop) x y, eval env (rows x).val → eval env (rows y).val → x = y)
    (goalSign : ∀ x, ¬ goal x → Proves (imp (rows x).val (neg b.val)))
    (moveSign : ∀ x X, ¬ force x X →
      Proves (imp (rows x).val (neg (OneStep.step coal (region vertices rows X).val))))
    (mono : ∀ v X Y, Included X Y → force v X → force v Y)
    (x : V) (loses : ¬ winning goal force x) :
    Proves (imp (rows x).val (neg (can coal (eventually b.val)))) := by
  classical
  let W := winning goal force
  let z := region vertices rows W
  let claim := disj b.val (OneStep.step coal z.val)
  have finite : FinitelyMany V :=
    ⟨vertices.length, fun i => vertices[i], fun v => List.mem_iff_get.mp (full v)⟩
  have negativeGoal (y : V) (hy : ¬ W y) : Proves (imp (rows y).val (neg b.val)) :=
    goalSign y (fun target => hy ⟨0, target⟩)
  have negativeMove (y : V) (hy : ¬ W y) :
      Proves (imp (rows y).val (neg (OneStep.step coal z.val))) :=
    moveSign y W (fun move => hy (closed finite mono y move))
  have closure : Proves (imp claim z.val) := by
    apply cases_rule exhaustive
    intro f mem
    obtain ⟨y, listed, rfl⟩ := List.mem_map.mp mem
    by_cases win : W y
    · apply tautology
      intro env
      exact (eval_imp ..).mpr (fun row => (eval_imp ..).mpr (fun _ =>
        (eval_region ..).mpr ⟨y, listed, win, row⟩))
    · apply fromTwo (negativeGoal y win) (negativeMove y win)
      simp only [claim, eval_imp, eval_disj, eval_neg]
      grind
  have denial : Proves (imp (rows x).val (neg z.val)) := by
    apply tautology
    intro env
    apply (eval_imp ..).mpr
    intro atX inZ
    obtain ⟨y, _, win, atY⟩ := (eval_region ..).mp inZ
    exact loses ((unique env y x atY atX) ▸ win)
  exact fromTwo (StrategicInduction.reachability coal b z closure) denial (by simp; grind)

end ATLstarPast.ReachabilityRegion



