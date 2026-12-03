import ATLstarSemantics

/-! Paths, outcome extensions, and the two action characterizations in (s-2). -/
namespace ATLstar.CGS
universe u
variable {n : Nat} (M : CGS.{u} n)
open Formula

abbrev Joint (s : M.State) := (i : Fin n) → M.Action s i
abbrev Move (s : M.State) (c : Coalition n) :=
  (i : Fin n) → c.getLsbD i.val = true → M.Action s i
def Agrees {s : M.State} {c : Coalition n} (j : M.Joint s) (x : M.Move s c) :=
  ∀ i hi, j i = x i hi

noncomputable def defaultJoint (s : M.State) : M.Joint s :=
  fun i => Classical.choice (M.inhabitedAction s i)

noncomputable def completeMove {s : M.State} {c : Coalition n} (x : M.Move s c) : M.Joint s :=
  fun i => if hi : c.getLsbD i.val = true then x i hi else M.defaultJoint s i

theorem completeMove_agrees {s : M.State} {c : Coalition n} (x : M.Move s c) :
    M.Agrees (M.completeMove x) x := by
  intro i hi
  simp [completeMove, hi]

/-- The pair at time k contains exactly the k earlier states and the current state. -/
def history (policy : List M.State → (s : M.State) → M.Joint s) (s : M.State) :
    Nat → List M.State × M.State
  | 0 => ([], s)
  | k+1 =>
    let (before, t) := history policy s k
    (before ++ [t], M.outcome t (policy before t))

theorem history_before (policy) (s : M.State) (k : Nat) :
    (M.history policy s k).1 = (List.range k).map (fun j => (M.history policy s j).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (M.history policy s k).1 ++ [_] = _
    rw [ih, List.range_succ, List.map_append]
    rfl

def play (policy : List M.State → (s : M.State) → M.Joint s) (s : M.State) : M.Path :=
  ⟨fun k => (M.history policy s k).2,
   fun k => ⟨policy (M.history policy s k).1 (M.history policy s k).2, rfl⟩⟩

theorem play_outcome {c : Coalition n} (σ : M.Strategy c) (policy)
    (h : ∀ past s, M.Agrees (policy past s) (σ past s)) (s : M.State) :
    M.Outcome s c σ (M.play policy s) := by
  refine ⟨rfl, fun k => ⟨policy (M.history policy s k).1 (M.history policy s k).2, ?_, rfl⟩⟩
  simpa only [play, ← M.history_before, Agrees] using h (M.history policy s k).1 (M.history policy s k).2

noncomputable def fromState (s : M.State) : M.Path :=
  M.play (fun _ t => M.defaultJoint t) s

def StateHolds (a : Formula n) (s : M.State) : Prop := M.Holds a (M.fromState s) 0

theorem holds_at_state {a : Formula n} (ha : a.isState = true) (w : M.Path) (k : Nat) :
    M.Holds a w k ↔ M.StateHolds a (w.val k) :=
  M.holds_state_congr a ha w (M.fromState _) k 0 rfl

/-- Keep the prescribed joint action on the first move, then follow the strategy. -/
theorem outcome_with_first {c : Coalition n} {s : M.State} (σ : M.Strategy c)
    (j : M.Joint s) (hj : M.Agrees j (σ [] s)) :
    ∃ w : M.Path, M.Outcome s c σ w ∧ w.val 1 = M.outcome s j := by
  classical
  let policy (past : List M.State) (t : M.State) : M.Joint t :=
    if eq : t = s then
      if past = [] then eq ▸ j else M.completeMove (σ past t)
    else M.completeMove (σ past t)
  have compatible : ∀ past t, M.Agrees (policy past t) (σ past t) := by
    intro past t
    by_cases eq : t = s
    · subst t
      by_cases hp : past = []
      · subst past
        simpa [policy] using hj
      · simpa [policy, hp] using M.completeMove_agrees (σ past s)
    · simpa [policy, eq] using M.completeMove_agrees (σ past t)
  refine ⟨M.play policy s, M.play_outcome σ policy compatible s, ?_⟩
  change M.outcome s (policy [] s) = _
  simp [policy]

theorem holds_step {a : Formula n} (ha : a.isState = true) (c : Coalition n)
    (w : M.Path) (k : Nat) :
    M.Holds (step c a) w k ↔ ∃ x : M.Move (w.val k) c,
      ∀ j : M.Joint (w.val k), M.Agrees j x → M.StateHolds a (M.outcome _ j) := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ [] _, fun j hj => ?_⟩
    obtain ⟨v, hv, heq⟩ := M.outcome_with_first σ j hj
    exact heq ▸ (M.holds_at_state ha v 1).mp (hσ v hv)
  · rintro ⟨x, hx⟩
    let σ : M.Strategy c := fun _ t i hi =>
      if eq : t = w.val k then eq ▸ x i hi else M.defaultJoint t i
    refine ⟨σ, fun v hv => (M.holds_at_state ha v 1).mpr ?_⟩
    obtain ⟨h0, hsteps⟩ := hv
    obtain ⟨j, hj, hnext⟩ := hsteps 0
    rw [← hnext]
    have atStart (t : M.State) (eq : t = w.val k) (act : M.Joint t)
        (hact : M.Agrees act (σ [] t)) : M.StateHolds a (M.outcome t act) := by
      subst t
      exact hx act (by simpa [σ] using hact)
    exact atStart _ h0 j hj

theorem holds_dualStep {a : Formula n} (ha : a.isState = true) (c : Coalition n)
    (w : M.Path) (k : Nat) :
    M.Holds (dualStep c a) w k ↔ ∀ x : M.Move (w.val k) c,
      ∃ j : M.Joint (w.val k), M.Agrees j x ∧ M.StateHolds a (M.outcome _ j) := by
  classical
  change (¬ M.Holds (step c (neg a)) w k) ↔ _
  rw [M.holds_step (a := neg a) ha]
  change (¬ ∃ x, ∀ j, M.Agrees j x → ¬ M.StateHolds a (M.outcome _ j)) ↔ _
  grind

end ATLstar.CGS
