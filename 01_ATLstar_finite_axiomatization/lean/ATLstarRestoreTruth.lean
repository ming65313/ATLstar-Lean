import ATLstarWitnessIteration
import ATLstarSoundness

/-! Undo the full list of candidate replacements at a state satisfying the
witnesses. A witness only has to hold at the current state. Its AG guard
propagates it along each suffix and every strategic continuation. -/
namespace ATLstar.StrategicGoal
open Formula ModalDerivations
universe u
variable {n : Nat} (M : CGS.{u} n)

private theorem witness_future (g : Group n) (w : M.Path) (k) (h : M.Holds g.wit w k)
    (j) (le : k≤j) : M.Holds g.wit w j := by
  have pr := provable_valid (ag_invariants (andList ((List.finRange (g.data.extraStates+1)).map g.data.condition))).1 M w k
  have all : M.Holds (ag g.wit) w k := (M.holds_imp ..).mp pr h
  let tail := M.suffix w k
  have start : tail.val 0=w.val k := by simp [tail,CGS.suffix]
  have alwaysW := (M.holds_allPaths ..).mp all tail start
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le le
  exact (M.holds_suffix ..).mp ((M.holds_always ..).mp alwaysW l (Nat.zero_le _))

theorem Group.reduce_truth (g : Group n) (a : Formula n) : ∀ (w : M.Path) (k),
    M.Holds g.wit w k → (M.Holds (g.reduce a) w k ↔ M.Holds a w k) := by
  change ∀ w k, M.Holds g.wit w k → (M.Holds (mark g.target g.candidate a) w k ↔ M.Holds a w k)
  induction a with
  | atom | bot => intros; rfl
  | neg a ih => intro w k h; exact not_congr (ih w k h)
  | conj a b ia ib => intro w k h; exact and_congr (ia w k h) (ib w k h)
  | nextTime a ih => intro w k h; exact ih w (k+1) (witness_future M g w k h _ (by omega))
  | untilF a b ia ib =>
    intro w k h
    constructor
    · rintro ⟨t,kt,hit,before⟩
      exact ⟨t,kt,(ib w t (witness_future M g w k h t kt)).mp hit,
        fun j kj jt => (ia w j (witness_future M g w k h j kj)).mp (before j kj jt)⟩
    · rintro ⟨t,kt,hit,before⟩
      exact ⟨t,kt,(ib w t (witness_future M g w k h t kt)).mpr hit,
        fun j kj jt => (ia w j (witness_future M g w k h j kj)).mpr (before j kj jt)⟩
  | can c a ih =>
    intro w k h
    by_cases eq : can c a=g.target
    · rw [mark,ite_eq_left eq,eq]
      exact g.data.candidate_iff_objective M (provable_valid g.certified) g.formed.templates
        g.formed.state g.formed.follow g.first w k h
    · simp only [mark,eq,↓reduceIte,CGS.Holds]
      have localW (v : M.Path) (start : v.val 0=w.val k) : M.Holds g.wit v 0 :=
        (M.holds_state_congr g.wit rfl w v k 0 start.symm).mp h
      constructor <;> rintro ⟨strat,all⟩
      · exact ⟨strat,fun v hv => (ih v 0 (localW v hv.1)).mp (all v hv)⟩
      · exact ⟨strat,fun v hv => (ih v 0 (localW v hv.1)).mpr (all v hv)⟩

theorem Reduction.restore_truth {ctx a b groups} (r : Reduction (n:=n) ctx a b groups) (w : M.Path) (k)
    (witnesses : ∀ g∈groups,M.Holds g.wit w k) : M.Holds b w k ↔ M.Holds a w k := by
  induction r with
  | done => rfl
  | step g _ _ _ ih =>
    exact (ih (fun q hq => witnesses q (List.mem_cons_of_mem _ hq))).trans
      (g.reduce_truth M _ w k (witnesses g (by simp)))

theorem conditions_truth (groups : List (Group n)) (initial : Formula n) (w : M.Path) (k) :
    M.Holds (conditions groups initial) w k ↔ M.Holds initial w k ∧ ∀ g∈groups,M.Holds g.wit w k := by
  induction groups generalizing initial with
  | nil => simp [conditions]
  | cons g gs ih =>
    change M.Holds (conditions gs (conj initial g.wit)) w k ↔ _
    rw [ih,M.holds_conj]
    simp only [List.forall_mem_cons]
    grind

/-- A finite model for the Boolean formula and all its witnesses is a finite
model for the original state formula at the very same state. -/
theorem Reduction.restore_state {ctx a b groups} (r : Reduction (n:=n) ctx a b groups) (s : M.State)
    (h : M.StateHolds (conj b (conditions groups top)) s) : M.StateHolds a s :=
  (r.restore_truth M (M.fromState s) 0 ((conditions_truth M groups top _ _).mp h.2).2).mp h.1

end ATLstar.StrategicGoal
