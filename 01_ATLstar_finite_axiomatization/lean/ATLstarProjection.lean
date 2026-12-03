import ATLstarModal

/-! Equation (s-4). Copies may record the entire incoming joint action.
The strategy transferred back to the original game reads only the state history. -/
namespace ATLstar.CGS
universe u
open Formula
variable {n : Nat} {M : CGS.{u} n} {B : Type u}

/-- Decoration is updated by the joint action, so different actions with the same
original successor may lead to different copies. -/
structure CopyData (M : CGS.{u} n) (B : Type u) where
  initial : B
  update : (s : M.State) → B → M.Joint s → B
  value : Nat → M.State × B → Prop

namespace CopyData
variable (D : CopyData M B)

abbrev model : CGS.{u} n where
  State := M.State × B
  inhabitedState := M.inhabitedState.elim (fun s => ⟨(s, D.initial)⟩)
  Action := fun t => M.Action t.1
  inhabitedAction := fun t => M.inhabitedAction t.1
  outcome := fun t j => (M.outcome t.1 j, D.update t.1 t.2 j)
  value := D.value

def project (v : D.model.Path) : M.Path :=
  ⟨fun k => (v.val k).1, fun k => by
    obtain ⟨j, hj⟩ := v.property k
    exact ⟨j, congrArg Prod.fst hj⟩⟩

def pullStrategy {c : Coalition n} (σ : M.Strategy c) : D.model.Strategy c :=
  fun past t => σ (past.map Prod.fst) t.1

theorem project_outcome {c : Coalition n} (σ : M.Strategy c) {t : D.model.State}
    {v : D.model.Path} (h : D.model.Outcome t c (D.pullStrategy σ) v) :
    M.Outcome t.1 c σ (D.project v) := by
  refine ⟨congrArg Prod.fst h.1, fun k => ?_⟩
  obtain ⟨j, hj, heq⟩ := h.2 k
  exact ⟨j, by simpa [pullStrategy, project, List.map_map, Function.comp_def] using hj,
    congrArg Prod.fst heq⟩

/-- Each prefix stores the selected lifted past and a function assigning memory
to the possible next observed state. -/
private def decorate (next : List D.model.State → D.model.State → M.State → B)
    (initial : B) (past : List M.State) : List D.model.State × (M.State → B) :=
  past.foldl (fun (h, mem) s => (h ++ [(s, mem s)], next h (s, mem s))) ([], fun _ => initial)

private theorem decorate_snoc (next) (initial : B) (past : List M.State) (s : M.State) :
    D.decorate next initial (past ++ [s]) =
    ((D.decorate next initial past).1 ++ [(s, (D.decorate next initial past).2 s)],
     next (D.decorate next initial past).1 (s, (D.decorate next initial past).2 s)) := by
  simp [decorate, List.foldl_append]

/-- An observing strategy on decorated histories can be implemented on the base
game by choosing one compatible representative for every reachable prefix. -/
theorem lift_strategy {c : Coalition n} (σ : D.model.Strategy c) (t : D.model.State) :
    ∃ τ : M.Strategy c, ∀ v : M.Path, M.Outcome t.1 c τ v →
      ∃ w : D.model.Path, D.model.Outcome t c σ w ∧ D.project w = v := by
  classical
  let OK (h : List D.model.State) (z : D.model.State) (s : M.State) (j : M.Joint z.1) :=
    M.Agrees j (σ h z) ∧ M.outcome z.1 j = s
  let action (h : List D.model.State) (z : D.model.State) (s : M.State) : M.Joint z.1 :=
    if ex : ∃ j, OK h z s j then ex.choose else M.defaultJoint z.1
  have spec {h z s} (ex : ∃ j, OK h z s j) : OK h z s (action h z s) := by
    simpa [action, ex] using ex.choose_spec
  let next (h : List D.model.State) (z : D.model.State) (s : M.State) :=
    D.update z.1 z.2 (action h z s)
  let dec := D.decorate next t.2
  let τ : M.Strategy c := fun past s => σ (dec past).1 (s, (dec past).2 s)
  refine ⟨τ, fun v hv => ?_⟩
  let past (k : Nat) := (List.range k).map v.val
  let z (k : Nat) : D.model.State := (v.val k, (dec (past k)).2 (v.val k))
  have snoc (k : Nat) : past (k+1) = past k ++ [v.val k] := by simp [past, List.range_succ]
  have repr (k : Nat) : (dec (past k)).1 = (List.range k).map z := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [snoc, show dec (past k ++ [v.val k]) = _ from D.decorate_snoc next t.2 _ _]
      rw [List.range_succ, List.map_append]
      change (dec (past k)).1 ++ [z k] = _
      rw [ih]
      rfl
  have stepSpec (k : Nat) : OK (dec (past k)).1 (z k) (v.val (k+1))
      (action (dec (past k)).1 (z k) (v.val (k+1))) := by
    apply spec
    exact hv.2 k
  have stepEq (k : Nat) : D.model.outcome (z k) (action (dec (past k)).1 (z k) (v.val (k+1))) =
      z (k+1) := by
    apply Prod.ext
    · exact (stepSpec k).2
    · change next (dec (past k)).1 (z k) _ = (dec (past (k+1))).2 _
      rw [snoc]
      exact congrFun (congrArg Prod.snd (D.decorate_snoc next t.2 (past k) (v.val k))).symm _
  let w : D.model.Path := ⟨z, fun k => ⟨_, stepEq k⟩⟩
  refine ⟨w, ⟨Prod.ext hv.1 rfl, fun k => ⟨_, ?_, stepEq k⟩⟩, rfl⟩
  change ∀ i hi, _ = σ ((List.range k).map z) (z k) i hi
  rw [← repr]
  exact (stepSpec k).1

theorem holds_project_subst (allowed : Nat → Prop) (image : Nat → Formula n)
    (values : ∀ p, allowed p → ∀ (w : D.model.Path) k, D.value p (w.val k) ↔ M.Holds (image p) (D.project w) k)
    (a : Formula n) (letters : ∀ p ∈ a.letters, allowed p) (w : D.model.Path) (k : Nat) :
    D.model.Holds a w k ↔ M.Holds (a.subst image) (D.project w) k := by
  induction a generalizing w k with
  | atom p => exact values p (letters p (by simp [Formula.letters])) w k
  | bot => rfl
  | neg a ih => exact not_congr (ih letters w k)
  | conj a b ia ib =>
    exact and_congr (ia (fun p hp => letters p (List.mem_append_left _ hp)) w k)
      (ib (fun p hp => letters p (List.mem_append_right _ hp)) w k)
  | nextTime a ih => exact ih letters w (k+1)
  | untilF a b ia ib =>
    have ah := ia (fun p hp => letters p (List.mem_append_left _ hp))
    have bh := ib (fun p hp => letters p (List.mem_append_right _ hp))
    simp only [Formula.subst, Holds, ah, bh]
  | can c a ih =>
    constructor
    · rintro ⟨σ, hσ⟩
      obtain ⟨τ, lift⟩ := D.lift_strategy σ (w.val k)
      refine ⟨τ, fun v hv => ?_⟩
      obtain ⟨z, hz, rfl⟩ := lift v hv
      exact (ih letters z 0).mp (hσ z hz)
    · rintro ⟨τ, hτ⟩
      exact ⟨D.pullStrategy τ, fun z hz => (ih letters z 0).mpr (hτ _ (D.project_outcome τ hz))⟩

theorem holds_project (allowed : Nat → Prop)
    (values : ∀ p, allowed p → ∀ z, D.value p z ↔ M.value p z.1)
    (a : Formula n) (letters : ∀ p ∈ a.letters, allowed p) (w : D.model.Path) (k : Nat) :
    D.model.Holds a w k ↔ M.Holds a (D.project w) k := by
  simpa only [Formula.subst_id] using D.holds_project_subst allowed atom
    (fun p hp v j => values p hp (v.val j)) a letters w k

end CopyData
end ATLstar.CGS

