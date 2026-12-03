import ATLstarCertificates

/-! Strategic truth in the constructed model (c11-3). On the positive side the
coalition picks a forcing move. On the negative side a new counterpath must
be built for each proposed strategy. Both use the automaton state before the move. -/
namespace ATLstar.CGS
universe u
open Formula
variable {n : Nat} (M : CGS.{u} n) {Q : Type}

def track (update : Q → M.State → Q) (initial : Q) (v : M.Path) (k : Nat) :=
  ((List.range k).map v.val).foldl update initial

theorem track_next (update : Q → M.State → Q) (initial : Q) (v : M.Path) (k : Nat) :
    M.track update initial v (k+1) = update (M.track update initial v k) (v.val k) := by
  simp [track, List.range_succ, List.foldl_append]

/-- Local semantic hypotheses verified on the reachable region in the finite
model construction. The path law is needed only for paths bearing all marks. -/
structure CandidateLaws (c : Coalition n) (region : M.State → Prop)
    (update : Q → M.State → Q) (candidate mark : Q → M.State → Prop)
    (objective : Q → Formula n) : Prop where
  closed : ∀ s t, region s → M.Successor s t → region t
  win : ∀ q s, region s → candidate q s → ∃ x : M.Move s c, ∀ j : M.Joint s,
    M.Agrees j x → mark q (M.outcome s j) ∧ candidate (update q s) (M.outcome s j)
  lose : ∀ q s, region s → ¬ candidate q s → ∀ x : M.Move s c, ∃ j : M.Joint s,
    M.Agrees j x ∧ mark q (M.outcome s j) ∧ ¬ candidate (update q s) (M.outcome s j)
  path : ∀ q (v : M.Path), region (v.val 0) →
    (∀ k, mark (M.track update q v k) (v.val (k+1))) →
    (candidate q (v.val 0) ↔ M.Holds (objective q) v 0)

theorem candidate_iff_can {c : Coalition n} {region : M.State → Prop}
    {update : Q → M.State → Q} {candidate mark : Q → M.State → Prop} {objective : Q → Formula n}
    (h : M.CandidateLaws c region update candidate mark objective)
    (i : Q) (w : M.Path) (k : Nat) (hr : region (w.val k)) :
    candidate i (w.val k) ↔ M.Holds (can c (objective i)) w k := by
  classical
  have stays (v : M.Path) (hv : v.val 0 = w.val k) (j : Nat) : region (v.val j) := by
    induction j with
    | zero => exact hv ▸ hr
    | succ j ih => exact h.closed _ _ ih (v.property j)
  constructor
  · intro start
    let move (q : Q) (s : M.State) : M.Move s c :=
      if ok : region s ∧ candidate q s then (h.win q s ok.1 ok.2).choose
      else fun a _ => M.defaultJoint s a
    have good (q s) (r : region s) (p : candidate q s) (j : M.Joint s)
        (hj : M.Agrees j (move q s)) :
        mark q (M.outcome s j) ∧ candidate (update q s) (M.outcome s j) := by
      apply (h.win q s r p).choose_spec j
      simpa [move, r, p] using hj
    let σ : M.Strategy c := fun past s => move (past.foldl update i) s
    refine ⟨σ, fun v hv => ?_⟩
    have step (j : Nat) (p : candidate (M.track update i v j) (v.val j)) :
        mark (M.track update i v j) (v.val (j+1)) ∧
        candidate (M.track update i v (j+1)) (v.val (j+1)) := by
      obtain ⟨act, agree, edge⟩ := hv.2 j
      rw [M.track_next, ← edge]
      exact good _ _ (stays v hv.1 j) p act agree
    have initial : candidate i (v.val 0) := hv.1 ▸ start
    have invariant (j : Nat) : candidate (M.track update i v j) (v.val j) := by
      induction j with
      | zero => exact initial
      | succ j ih => exact (step j ih).2
    exact (h.path i v (stays v hv.1 0) (fun j => (step j (invariant j)).1)).mp initial
  · rintro ⟨σ, guarantee⟩
    apply Classical.byContradiction
    intro start
    let policy (past : List M.State) (s : M.State) : M.Joint s :=
      let q := past.foldl update i
      if ok : region s ∧ ¬ candidate q s then (h.lose q s ok.1 ok.2 (σ past s)).choose
      else M.completeMove (σ past s)
    have agree (past s) : M.Agrees (policy past s) (σ past s) := by
      by_cases ok : region s ∧ ¬ candidate (past.foldl update i) s
      · simpa only [policy, dite_eq_left ok] using (h.lose _ _ ok.1 ok.2 (σ past s)).choose_spec.1
      · simpa only [policy, dite_eq_right ok] using M.completeMove_agrees (σ past s)
    let v := M.play policy (w.val k)
    have hv := M.play_outcome σ policy agree (w.val k)
    have step (j : Nat) (p : ¬ candidate (M.track update i v j) (v.val j)) :
        mark (M.track update i v j) (v.val (j+1)) ∧
        ¬ candidate (M.track update i v (j+1)) (v.val (j+1)) := by
      let before := (M.history policy (w.val k) j).1
      have past : before = (List.range j).map v.val := M.history_before .. 
      let q := before.foldl update i
      have agreedIndex : q = M.track update i v j := by simp only [q, past, track]
      have r := stays v rfl j
      have neg : ¬ candidate q (v.val j) := agreedIndex ▸ p
      have prop := (h.lose q (v.val j) r neg (σ before (v.val j))).choose_spec.2
      rw [M.track_next, ← agreedIndex]
      change mark q (M.outcome _ (policy before (v.val j))) ∧
        ¬ candidate (update q (v.val j)) (M.outcome _ (policy before (v.val j)))
      simpa [policy, q, r, neg, -not_and] using prop
    have invariant (j : Nat) : ¬ candidate (M.track update i v j) (v.val j) := by
      induction j with
      | zero => exact start
      | succ j ih => exact (step j ih).2
    exact start ((h.path i v hr (fun j => (step j (invariant j)).1)).mpr (guarantee v hv))

end ATLstar.CGS

namespace ATLstar.WitnessData
open Formula
universe u
variable {n : Nat} (d : WitnessData n) (M : CGS.{u} n)

def pack : {m : Nat} → (Fin m → Bool) → BitVec m
  | 0, _ => 0
  | m+1, f => (pack (m := m) (fun i => f i.succ)).concat (f 0)

theorem bit_pack {m : Nat} (f : Fin m → Bool) (i : Fin m) :
    (pack f).getLsbD i.val = f i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero => exact BitVec.getLsbD_concat_zero ..
    | succ i => exact (BitVec.getLsbD_concat_succ ..).trans (ih _ i)

noncomputable def inputAt (s : M.State) : BitVec d.inputs := by
  classical
  exact pack (fun l => decide (M.StateHolds (d.test l) s))

theorem inputAt_bit (s : M.State) (l : Fin d.inputs) :
    (d.inputAt M s).getLsbD l.val = true ↔ M.StateHolds (d.test l) s := by
  classical
  simp only [inputAt, bit_pack, decide_eq_true_eq]

/-- Equation (c-11.1) for the actual formulas formed by witnessClause.
The matching premise is the mark half of (s-6), after template substitution. -/
theorem candidate_of_witnessCondition
    (stateTest : ∀ j, (d.test j).isState = true)
    (matchMarks : ∀ i (v : M.Path),
      (∀ j, M.value (d.e (M.track (fun q s => d.delta q (d.inputAt M s)) i v j)) (v.val (j+1))) →
      M.Holds (d.marked i) v 0)
    (i) (w : M.Path) (k : Nat) (hw : M.Holds d.witnessCondition w k) :
    M.value (d.p i) (w.val k) ↔ M.Holds (can d.coalition (d.objective i)) w k := by
  classical
  let region (s : M.State) := M.StateHolds d.witnessCondition s
  let body := andList ((List.finRange (d.extraStates+1)).map d.condition)
  have localLaw (s : M.State) (hr : region s) (q) :
      M.Holds (d.condition q) (M.fromState s) 0 := by
    have all := (M.holds_allPaths (always body) _ _).mp hr (M.fromState s) rfl
    exact (M.holds_andList _ _ _).mp ((M.holds_always _ _ _).mp all 0 (Nat.le_refl _)) _
      (List.mem_map.mpr ⟨q, by simp, rfl⟩)
  have stepLaw (s : M.State) (hr : region s) (q) :
      let v := M.fromState s
      let h := d.delta q (d.inputAt M s)
      (M.value (d.p q) s → M.Holds (step d.coalition (conj (atom (d.e q)) (atom (d.p h)))) v 0) ∧
      (¬ M.value (d.p q) s → M.Holds (dualStep d.coalition (conj (atom (d.e q)) (neg (atom (d.p h))))) v 0) := by
    let bs := d.inputAt M s
    have hit : bs ∈ (List.range (2 ^ d.inputs)).map (BitVec.ofNat d.inputs) :=
      List.mem_map.mpr ⟨bs.toNat, List.mem_range.mpr bs.isLt, by simp⟩
    have one := (M.holds_andList _ _ _).mp (localLaw s hr q).1 (d.oneStep q bs)
      (List.mem_map.mpr ⟨bs, hit, rfl⟩)
    have pattern := (d.holds_pattern M (M.fromState s) bs d.test 0).mpr (fun j => by
      exact (M.holds_at_state (stateTest j) _ _).trans (d.inputAt_bit M s j).symm)
    have implications := (M.holds_imp _ _ _ _).mp one pattern
    exact ⟨(M.holds_imp _ _ _ _).mp implications.1, (M.holds_imp _ _ _ _).mp implications.2⟩
  apply M.candidate_iff_can (region := region)
    (update := fun q s => d.delta q (d.inputAt M s)) (mark := fun q => M.value (d.e q))
    (candidate := fun q => M.value (d.p q)) (objective := d.objective) _ i w k
  · exact (M.holds_at_state (a := d.witnessCondition) rfl w k).mp hw
  constructor
  · intro s t hr edge
    apply (M.holds_allPaths (always body) (M.fromState t) 0).mpr
    intro v hv
    have e : M.Successor s (v.val 0) := hv ▸ edge
    have hall := (M.holds_allPaths (always body) (M.fromState s) 0).mp hr (M.prepend s v e) rfl
    exact (M.holds_always body v 0).mpr (fun j _ => (M.holds_prepend body s v e j).mp
      ((M.holds_always _ _ _).mp hall (j+1) (Nat.zero_le _)))
  · intro q s hr hp
    exact (M.holds_step (a := conj (atom _) (atom _)) rfl _ _ _).mp ((stepLaw s hr q).1 hp)
  · intro q s hr hp
    exact (M.holds_dualStep (a := conj (atom _) (neg (atom _))) rfl _ _ _).mp ((stepLaw s hr q).2 hp)
  · intro q v hr marks
    have pathLaw := (M.holds_allPaths _ (M.fromState (v.val 0)) 0).mp
      (localLaw (v.val 0) hr q).2 v rfl
    exact (M.holds_iff _ _ v 0).mp ((M.holds_imp _ _ v 0).mp pathLaw (matchMarks q v marks))

end ATLstar.WitnessData
