import ATLstarActions

/-! Path quantification, coalition axioms, and the ordinary rules of the manuscript. -/
namespace ATLstar
universe u
open Formula
variable {n : Nat}

namespace CGS
variable (M : CGS.{u} n)

theorem outcome_empty {s : M.State} (σ : M.Strategy 0) (v : M.Path) :
    M.Outcome s 0 σ v ↔ v.val 0 = s := by
  refine ⟨And.left, fun h => ⟨h, fun k => ?_⟩⟩
  obtain ⟨j, hj⟩ := v.property k
  exact ⟨j, fun i hi => by simp at hi, hj⟩

theorem holds_allPaths (a : Formula n) (w : M.Path) (k : Nat) :
    M.Holds (allPaths a) w k ↔ ∀ v : M.Path, v.val 0 = w.val k → M.Holds a v 0 := by
  constructor
  · rintro ⟨σ, h⟩ v hv
    exact h v ((M.outcome_empty σ v).mpr hv)
  · intro h
    exact ⟨fun _ s i _ => M.defaultJoint s i, fun v hv => h v hv.1⟩

theorem holds_somePath (a : Formula n) (w : M.Path) (k : Nat) :
    M.Holds (somePath a) w k ↔ ∃ v : M.Path, v.val 0 = w.val k ∧ M.Holds a v 0 := by
  classical
  change (¬ M.Holds (allPaths (neg a)) w k) ↔ _
  rw [M.holds_allPaths]
  simp only [M.holds_neg]
  grind

def prepend (s : M.State) (w : M.Path) (h : M.Successor s (w.val 0)) : M.Path :=
  ⟨fun k => match k with | 0 => s | j+1 => w.val j,
   fun k => by cases k with | zero => exact h | succ j => exact w.property j⟩

theorem holds_prepend (a : Formula n) (s : M.State) (w : M.Path)
    (h : M.Successor s (w.val 0)) (k : Nat) :
    M.Holds a (M.prepend s w h) (k+1) ↔ M.Holds a w k := by
  have tail : M.suffix (M.prepend s w h) 1 = w := by
    apply Subtype.ext
    funext j
    change (M.prepend s w h).val (1+j) = w.val j
    rw [Nat.add_comm]
    rfl
  simpa only [tail, Nat.add_comm 1] using
    (M.holds_suffix a (M.prepend s w h) 1 k).symm

/-- Reinterpret each letter by the truth set of its simultaneous replacement. -/
def revalue (image : Nat → Formula n) : CGS.{u} n :=
  { M with value := fun p s => M.StateHolds (image p) s }

theorem holds_subst (image : Nat → Formula n) (hi : ∀ p, (image p).isState = true)
    (a : Formula n) (w : M.Path) (k : Nat) :
    (M.revalue image).Holds a w k ↔ M.Holds (a.subst image) w k := by
  induction a generalizing w k with
  | atom p => exact (M.holds_at_state (hi p) w k).symm
  | bot => rfl
  | neg a ih => exact not_congr (ih w k)
  | conj a b ia ib => exact and_congr (ia w k) (ib w k)
  | nextTime a ih => exact ih w (k+1)
  | untilF a b ia ib =>
    simp only [subst, Holds, ia, ib]
  | can c a ih =>
    change (∃ σ : M.Strategy c, ∀ v : M.Path, M.Outcome (w.val k) c σ v →
      (M.revalue image).Holds a v 0) ↔ _
    simp only [subst, Holds, ih]
end CGS

theorem valid_c1 (c : Coalition n) : Valid.{u} (step c top) := by
  intro M w k
  exact ⟨fun _ s i _ => M.defaultJoint s i, fun v _ => M.holds_top v 1⟩

theorem valid_c2 (c : Coalition n) : Valid.{u} (neg (step c bot)) := by
  intro M w k hex
  obtain ⟨x, h⟩ := (M.holds_step (a := bot) rfl c w k).mp hex
  exact h (M.completeMove x) (M.completeMove_agrees x)

theorem valid_c3 (c e : Coalition n) {a b : Formula n} (ha : a.isState = true)
    (hb : b.isState = true) (hd : c &&& e = 0) :
    Valid.{u} (imp (conj (step c a) (step e b)) (step (c ||| e) (conj a b))) := by
  intro M w k
  apply (M.holds_imp _ _ w k).mpr
  rintro ⟨hc, he⟩
  obtain ⟨x, hx⟩ := (M.holds_step ha c w k).mp hc
  obtain ⟨y, hy⟩ := (M.holds_step hb e w k).mp he
  apply (M.holds_step (a := conj a b) (by simp [isState, ha, hb]) _ w k).mpr
  let z : M.Move (w.val k) (c ||| e) := fun i _ =>
    if hi : c.getLsbD i.val = true then x i hi else M.completeMove y i
  refine ⟨z, fun j hj => ⟨hx j ?_, hy j ?_⟩⟩
  · intro i hi
    have eq := hj i (by simp [hi])
    simpa [z, hi] using eq
  · intro i hi
    have hz := congrArg (fun t : Coalition n => t.getLsbD i.val) hd
    have off : c.getLsbD i.val = false := by
      change (c &&& e).getLsbD i.val = (0 : Coalition n).getLsbD i.val at hz
      rw [BitVec.getLsbD_and, hi, Bool.and_true] at hz
      exact hz.trans (by simp)
    have eq := hj i (by simp [hi])
    simpa only [z, off, Bool.false_eq_true, dite_false, CGS.completeMove, hi, dite_true] using eq

theorem valid_c4 {a : Formula n} (ha : a.isState = true) :
    Valid.{u} (imp (dualStep 0 a) (step (~~~(0 : Coalition n)) a)) := by
  intro M w k
  apply (M.holds_imp _ _ w k).mpr
  intro h
  obtain ⟨j, _, hj⟩ := (M.holds_dualStep ha 0 w k).mp h (fun i _ => M.defaultJoint _ i)
  apply (M.holds_step ha _ w k).mpr
  refine ⟨fun i _ => j i, fun l hl => ?_⟩
  have eq : l = j := funext fun i => hl i (by simp [i.isLt])
  exact eq ▸ hj

theorem valid_a1 (a b : Formula n) :
    Valid.{u} (imp (allPaths (imp a b)) (imp (allPaths a) (allPaths b))) := by
  intro M w k
  simp only [CGS.holds_imp, CGS.holds_allPaths]
  exact fun hab ha v hv => hab v hv (ha v hv)

theorem valid_a2 (a : Formula n) : Valid.{u} (imp (allPaths a) a) := by
  intro M w k
  apply (M.holds_imp _ _ w k).mpr
  intro h
  have hh := (M.holds_allPaths a w k).mp h (M.suffix w k) (by simp [CGS.suffix])
  simpa using (M.holds_suffix a w k 0).mp hh

theorem valid_a3 (a : Formula n) : Valid.{u} (imp (allPaths a) (allPaths (allPaths a))) := by
  intro M w k
  simp only [CGS.holds_imp, CGS.holds_allPaths]
  exact fun h v hv z hz => h z (hz.trans hv)

theorem valid_a4 (a : Formula n) : Valid.{u} (imp a (allPaths (somePath a))) := by
  intro M w k
  simp only [CGS.holds_imp, CGS.holds_allPaths, CGS.holds_somePath]
  intro h v hv
  exact ⟨M.suffix w k, by simpa [CGS.suffix] using hv.symm,
    (M.holds_suffix a w k 0).mpr (by simpa using h)⟩

theorem valid_a5 {a : Formula n} (ha : a.isState = true) :
    Valid.{u} (imp a (allPaths a)) := by
  intro M w k
  simp only [CGS.holds_imp, CGS.holds_allPaths]
  exact fun h v hv => (M.holds_state_congr a ha w v k 0 hv.symm).mp h

theorem valid_a6 (a : Formula n) : Valid.{u} (imp (ax a) (nextTime (allPaths a))) := by
  intro M w k
  apply (M.holds_imp _ _ w k).mpr
  intro h
  apply (M.holds_allPaths a w (k+1)).mpr
  intro v hv
  have edge : M.Successor (w.val k) (v.val 0) := hv ▸ w.property k
  have h' := (M.holds_allPaths (nextTime a) w k).mp h (M.prepend _ v edge) rfl
  exact (M.holds_prepend a _ v edge 0).mp h'

theorem valid_necA {a : Formula n} (h : Valid.{u} a) : Valid.{u} (allPaths a) := by
  intro M w k
  exact (M.holds_allPaths a w k).mpr (fun v _ => h M v 0)

theorem valid_monotone (c : Coalition n) {a b : Formula n} (h : Valid.{u} (imp a b)) :
    Valid.{u} (imp (step c a) (step c b)) := by
  intro M w k
  apply (M.holds_imp _ _ w k).mpr
  rintro ⟨σ, hσ⟩
  exact ⟨σ, fun v hv => (M.holds_imp a b v 1).mp (h M v 1) (hσ v hv)⟩

theorem valid_us {a : Formula n} (table : List (Nat × Formula n))
    (hs : ∀ entry ∈ table, entry.2.isState = true) (h : Valid.{u} a) :
    Valid.{u} (a.replace table) := by
  intro M w k
  let image := fun p => (atom p : Formula n).replace table
  have hi : ∀ p, (image p).isState = true := by
    intro p
    change (match table.find? (fun e : Nat × Formula n => e.1 == p) with
      | some e => e.2 | none => atom p).isState = true
    split
    next e he => exact hs e (List.mem_of_find?_eq_some he)
    next => rfl
  exact (M.holds_subst image hi a w k).mp (h (M.revalue image) w k)

end ATLstar
