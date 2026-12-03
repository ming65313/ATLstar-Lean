import ATLstarMemory
import ATLstarLTL

/-! Formula meanings for the actual finite witness certificate, and the two-state
certificate for F x. Time k names the state before input k is read. -/
namespace ATLstar
universe u
open Formula
variable {n : Nat}

theorem CGS.holds_orList (M : CGS.{u} n) (fs : List (Formula n)) (w : M.Path) (k : Nat) :
    M.Holds (orList fs) w k ↔ ∃ f ∈ fs, M.Holds f w k := by
  induction fs with
  | nil => simp [orList, CGS.Holds]
  | cons a rest ih =>
    cases rest with
    | nil => simp [orList]
    | cons b bs =>
      change M.Holds (disj a (orList (b :: bs))) w k ↔ _
      rw [M.holds_disj, ih]
      simp [List.mem_cons, or_and_right, exists_or]

namespace WitnessData
variable (d : WitnessData n) (M : CGS.{u} n) (w : M.Path)

theorem holds_pattern (bs : BitVec d.inputs) (input : Fin d.inputs → Formula n) (k : Nat) :
    M.Holds (d.pattern bs input) w k ↔
      ∀ j : Fin d.inputs, M.Holds (input j) w k ↔ bs.getLsbD j.val = true := by
  simp only [pattern, M.holds_conj, M.holds_andList, List.forall_mem_map, List.mem_filter,
    List.mem_finRange, true_and, Bool.not_eq_true', M.holds_neg]
  constructor
  · rintro ⟨yes, no⟩ j
    cases eq : bs.getLsbD j.val with
    | true => exact ⟨fun _ => rfl, fun _ => yes j eq⟩
    | false => exact ⟨fun hh => (no j eq hh).elim, by simp⟩
  · intro h
    exact ⟨fun j eq => (h j).mpr eq, fun j eq hh => Bool.noConfusion (eq.symm.trans ((h j).mp hh))⟩

theorem holds_parity (k : Nat) : M.Holds d.parity w k ↔
    ∃ i, d.accept i = true ∧ (∀ j, k ≤ j → ∃ t, j ≤ t ∧ M.value (d.z i) (w.val t)) ∧
      ∀ h, h < i → ∃ t, k ≤ t ∧ ∀ l, t ≤ l → ¬ M.value (d.z h) (w.val l) := by
  rw [parity, CGS.holds_orList]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, h⟩
    refine ⟨i, hi, (M.holds_always _ w k).mp h.1 |> fun hall j hj => (M.holds_eventually _ w j).mp (hall j hj), ?_⟩
    simpa [CGS.holds_andList, CGS.holds_eventually, CGS.holds_always, CGS.Holds] using h.2
  · rintro ⟨i, hi, inf, low⟩
    refine ⟨_, ⟨i, hi, rfl⟩, (M.holds_always _ w k).mpr (fun j hj => (M.holds_eventually _ w j).mpr (inf j hj)), ?_⟩
    simpa [CGS.holds_andList, CGS.holds_eventually, CGS.holds_always, CGS.Holds] using low

theorem holds_followLaw (k : Nat) : M.Holds d.followLaw w k ↔
    ∀ j, k ≤ j → ∀ h, M.value (d.z h) (w.val j) → M.value (d.v h) (w.val (j+1)) := by
  simp [followLaw, CGS.holds_always, CGS.holds_andList, CGS.holds_imp, CGS.Holds]

structure RunAt (k : Nat) : Prop where
  active : ∀ j, k ≤ j → ∃ i, M.value (d.z i) (w.val j)
  unique : ∀ j, k ≤ j → ∀ i h, M.value (d.z i) (w.val j) → M.value (d.z h) (w.val j) → i = h
  step : ∀ j, k ≤ j → ∀ i (bs : BitVec d.inputs), M.value (d.z i) (w.val j) →
    (∀ l, M.value (d.x l) (w.val j) ↔ bs.getLsbD l.val = true) →
    M.value (d.z (d.delta i bs)) (w.val (j+1))

theorem run_of_law (k : Nat) (h : M.Holds d.runLaw w k) : d.RunAt M w k := by
  have law := (M.holds_always _ w k).mp h
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    have full := (M.holds_orList _ w j).mp (law j hj).1
    obtain ⟨_, hf, holds⟩ := full
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    exact ⟨i, holds⟩
  · intro j hj i l hi hl
    by_cases eq : i = l
    · exact eq
    · have ex := (M.holds_andList _ w j).mp (law j hj).2.1
      have bad := ex (neg (conj (atom (d.z i)) (atom (d.z l)))) (by
        apply List.mem_flatMap.mpr
        exact ⟨i, by simp, List.mem_map.mpr ⟨l, by simp [Ne.symm eq], rfl⟩⟩)
      exact (bad ⟨hi, hl⟩).elim
  · intro j hj i bs hz inp
    have transitions := (M.holds_andList (List.flatMap _ _) w j).mp (law j hj).2.2
    have hits : bs ∈ (List.range (2 ^ d.inputs)).map (BitVec.ofNat d.inputs) :=
      List.mem_map.mpr ⟨bs.toNat, List.mem_range.mpr bs.isLt, by simp⟩
    have one := transitions (imp (conj (atom (d.z i)) (d.pattern bs (fun l => atom (d.x l))))
        (nextTime (atom (d.z (d.delta i bs))))) (by
      apply List.mem_flatMap.mpr
      exact ⟨i, by simp, List.mem_map.mpr ⟨bs, hits, rfl⟩⟩)
    exact (M.holds_imp _ _ w j).mp one ⟨hz, (d.holds_pattern M w bs _ j).mpr inp⟩

theorem certificate_at (k : Nat) :
    M.Holds d.certificate w k ↔ (M.Holds d.runLaw w k → ∀ i,
      M.value (d.z i) (w.val k) → (M.Holds (d.rho i) w k ↔ M.Holds d.parity w k) ∧
        (M.Holds (d.follow i) w k ↔ M.Holds d.followLaw w k)) := by
  simp [certificate, CGS.holds_imp, CGS.holds_andList, CGS.holds_iff, CGS.Holds]
end WitnessData

namespace EventuallyCertificate
/-- The paper's numbers 1 and 2 have Lean indices 0 and 1. -/
def data (c : Coalition n) (test : Formula n) : WitnessData n where
  inputs := 1
  extraStates := 1
  coalition := c
  test := fun _ => test
  x := fun _ => 0
  z := fun i => 1 + i.val
  v := fun i => 3 + i.val
  p := fun i => 5 + i.val
  e := fun i => 7 + i.val
  rho := fun i => if i = 0 then top else eventually (atom 0)
  follow := fun i =>
    let x := atom 0
    let old := nextTime (atom 4)
    let new := nextTime (nextTime (always (atom 3)))
    if i = 0 then nextTime (always (atom 3)) else
      disj (untilF (conj (neg x) old) (conj x (conj old new))) (always (conj (neg x) old))
  accept := fun i => i == 0
  delta := fun i b => if i = 0 || b.getLsbD 0 then 0 else 1

private theorem first_after {P : Nat → Prop} {k t : Nat} (lo : k ≤ t) (pt : P t) :
    ∃ b, k ≤ b ∧ P b ∧ ∀ j, k ≤ j → j < b → ¬ P j := by
  classical
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases earlier : ∃ j, k ≤ j ∧ j < t ∧ P j
    · obtain ⟨j, hkj, hjt, hp⟩ := earlier
      exact ih j hjt hkj hp
    · exact ⟨t, lo, pt, fun j hkj hjt hp => earlier ⟨j, hkj, hjt, hp⟩⟩

/-- A two-state run starting at k. Values x, old and new are read from the
word; old j and new j denote the marks checked for the step out of j. -/
private theorem waiting {k : Nat} (x done old new : Nat → Prop)
    (start : ¬ done k) (step : ∀ j, k ≤ j → (done (j+1) ↔ done j ∨ x j)) :
    ((∃ t, k ≤ t ∧ x t) ↔ ∀ j, k ≤ j → ∃ t, j ≤ t ∧ done t) ∧
    (((∃ t, k ≤ t ∧ (x t ∧ old t ∧ ∀ j, t < j → new j) ∧
        ∀ j, k ≤ j → j < t → ¬ x j ∧ old j) ∨
      (∀ j, k ≤ j → ¬ x j ∧ old j)) ↔
      ∀ j, k ≤ j → (done j → new j) ∧ (¬ done j → old j)) := by
  classical
  have seen (j : Nat) (hj : k ≤ j) : done j ↔ ∃ l, k ≤ l ∧ l < j ∧ x l := by
    induction j with
    | zero =>
      have eq : k=0 := by omega
      subst k
      grind
    | succ j ih =>
      by_cases same : k = j+1
      · subst k
        grind
      have hj' : k ≤ j := by omega
      specialize ih hj'
      rw [step j hj', ih]
      constructor
      · rintro (⟨l, hkl, hlj, hxl⟩ | h)
        · exact ⟨l, hkl, by omega, hxl⟩
        · exact ⟨j, hj', by omega, h⟩
      · rintro ⟨l, hkl, hlj, h⟩
        by_cases eq : l = j
        · exact Or.inr (eq ▸ h)
        · exact Or.inl ⟨l, hkl, by omega, h⟩
  by_cases ex : ∃ t, k ≤ t ∧ x t
  · obtain ⟨t, ht, xt⟩ := ex
    obtain ⟨b, hb, xb, first⟩ := first_after ht xt
    have eq (j : Nat) (hj : k ≤ j) : done j ↔ b < j := by
      rw [seen j hj]
      constructor
      · rintro ⟨l, hl, lt, xl⟩
        have hbl : b ≤ l := by
          apply Classical.byContradiction
          intro no
          exact first l hl (by omega) xl
        omega
      · exact fun h => ⟨b, hb, h, xb⟩
    constructor
    · exact ⟨fun _ j hj => ⟨max j (b+1), by omega, (eq _ (by omega)).mpr (by omega)⟩, fun _ => ⟨b, hb, xb⟩⟩
    · constructor
      · rintro (⟨t, ht, ⟨xt, ot, nt⟩, before⟩ | allOld) j hj
        · have same : t = b := by
            by_cases tb : t < b
            · exact (first t ht tb xt).elim
            · by_cases bt : b < t
              · exact ((before b hb bt).1 xb).elim
              · omega
          subst t
          rw [eq j hj]
          exact ⟨fun h => nt j h, fun h => if e : j=b then e ▸ ot else (before j hj (by omega)).2⟩
        · exact ((allOld b hb).1 xb).elim
      · intro h
        exact Or.inl ⟨b, hb, ⟨xb, (h b hb).2 (by simp [eq b hb]),
          fun j hj => (h j (by omega)).1 ((eq j (by omega)).mpr hj)⟩,
          fun j hj lt => ⟨first j hj lt, (h j hj).2 (by simp [eq j hj]; omega)⟩⟩
  · have nx (j) (hj : k ≤ j) : ¬ x j := fun h => ex ⟨j, hj, h⟩
    have nd (j) (hj : k ≤ j) : ¬ done j := fun h => by
      obtain ⟨l, hl, _, xl⟩ := (seen j hj).mp h
      exact nx l hl xl
    constructor
    · exact ⟨fun h => (ex h).elim, fun h => by
        obtain ⟨t, ht, dt⟩ := h k (Nat.le_refl _)
        exact (nd t ht dt).elim⟩
    · constructor
      · rintro (⟨t, ht, ⟨xt, _, _⟩, _⟩ | allOld) j hj
        · exact (nx t ht xt).elim
        · exact ⟨fun h => (nd j hj h).elim, fun _ => (allOld j hj).2⟩
      · exact fun h => Or.inr (fun j hj => ⟨nx j hj, (h j hj).2 (nd j hj)⟩)

private theorem shift_all (p : Nat → Prop) (k : Nat) :
    (∀ t, k+1 ≤ t → p t) ↔ ∀ j, k ≤ j → p (j+1) := by
  constructor
  · exact fun h j hj => h _ (by omega)
  · intro h t ht
    cases t with
    | zero => omega
    | succ t => exact h t (by omega)

/-- Semantic validity of the actual certificate formula for the paper's F x
example, on arbitrary paths, for either initial automaton state. -/
theorem certificate_valid (c : Coalition n) (test : Formula n) :
    Valid.{u} (data c test).certificate := by
  classical
  intro M w k
  let d := data c test
  let x j := M.value 0 (w.val j)
  let done j := M.value 1 (w.val j)
  let pending j := M.value 2 (w.val j)
  let old j := M.value 4 (w.val (j+1))
  let newMark j := M.value 3 (w.val (j+1))
  apply (d.certificate_at M w k).mpr
  intro law
  have run := d.run_of_law M w k law
  have either (i : Fin 2) : i = 0 ∨ i = 1 := by omega
  have complement (j : Nat) (hj : k ≤ j) : pending j ↔ ¬ done j := by
    constructor
    · intro p q
      have eq := run.unique j hj 0 1 q p
      exact (by decide : (0 : Fin 2) ≠ 1) eq
    · intro h
      obtain ⟨i, hi⟩ := run.active j hj
      rcases either i with rfl | rfl
      · exact (h hi).elim
      · exact hi
  have step (j : Nat) (hj : k ≤ j) : done (j+1) ↔ done j ∨ x j := by
    let bs : BitVec 1 := if x j then 1 else 0
    have inp : ∀ l : Fin 1, M.value (d.x l) (w.val j) ↔ bs.getLsbD l.val = true := by
      intro l
      have eq : l = 0 := by omega
      subst l
      change x j ↔ bs.getLsbD 0 = true
      by_cases h : x j <;> simp [bs, h]
    by_cases cur : done j
    · have next : done (j+1) := run.step j hj 0 bs cur inp
      simp [cur, next]
    · have next := run.step j hj 1 bs ((complement j hj).mpr cur) inp
      by_cases hx : x j
      · have yes : done (j+1) := by simpa [d, data, bs, hx, done] using next
        simp [hx, yes]
      · have zero : bs = 0 := by simp [bs, hx]
        rw [zero] at next
        have wait : pending (j+1) := next
        simp [cur, hx, (complement (j+1) (by omega)).mp wait]
  have parity : M.Holds d.parity w k ↔ ∀ j, k ≤ j → ∃ t, j ≤ t ∧ done t := by
    rw [d.holds_parity]
    constructor
    · rintro ⟨i, hi, inf, _⟩
      rcases either i with rfl | rfl
      · exact inf
      · cases hi
    · exact fun h => ⟨0, rfl, h, fun i lt => (Nat.not_lt_zero _ (show i.val < 0 from lt)).elim⟩
  have follows : M.Holds d.followLaw w k ↔
      ∀ j, k ≤ j → (done j → newMark j) ∧ (¬ done j → old j) := by
    rw [d.holds_followLaw]
    constructor
    · exact fun h j hj => ⟨h j hj 0, fun nd => h j hj 1 ((complement j hj).mpr nd)⟩
    · intro h j hj i
      rcases either i with rfl | rfl
      · exact (h j hj).1
      · exact fun wait => (h j hj).2 ((complement j hj).mp wait)
  intro i hi
  rw [parity, follows]
  rcases either i with rfl | rfl
  · have stable (j : Nat) (hj : k ≤ j) : done j := by
      induction j with
      | zero => have eq : k=0 := by omega
                exact eq ▸ hi
      | succ j ih =>
        by_cases eq : k = j+1
        · exact eq ▸ hi
        · exact (step j (by omega)).mpr (Or.inl (ih (by omega)))
    constructor
    · exact ⟨fun _ j hj => ⟨j, Nat.le_refl _, stable j hj⟩, fun _ => M.holds_top w k⟩
    · change M.Holds (always (atom 3)) w (k+1) ↔ _
      rw [M.holds_always, shift_all]
      exact ⟨fun h j hj => ⟨fun _ => h j hj, fun nd => (nd (stable j hj)).elim⟩,
        fun h j hj => (h j hj).1 (stable j hj)⟩
  · have result := waiting x done old newMark ((complement k (Nat.le_refl _)).mp hi) step
    constructor
    · exact (M.holds_eventually _ w k).trans result.1
    · apply Iff.trans _ result.2
      let earlier : Formula n := conj (neg (atom 0)) (nextTime (atom 4))
      change M.Holds (disj (untilF earlier (conj (atom 0)
        (conj (nextTime (atom 4)) (nextTime (nextTime (always (atom 3))))))) (always earlier)) w k ↔ _
      have mark (t : Nat) : (∀ l, (t+1)+1 ≤ l → M.value 3 (w.val l)) ↔
          ∀ j, t < j → newMark j := by
        exact shift_all (fun l => M.value 3 (w.val l)) (t+1)
      simp only [M.holds_disj, M.holds_always, CGS.Holds, earlier]
      constructor
      · rintro (⟨t, ht, ⟨xt, ot, future⟩, mid⟩ | forever)
        · exact Or.inl ⟨t, ht, ⟨xt, ot, (mark t).mp future⟩, mid⟩
        · exact Or.inr forever
      · rintro (⟨t, ht, ⟨xt, ot, future⟩, mid⟩ | forever)
        · exact Or.inl ⟨t, ht, ⟨xt, ot, (mark t).mpr future⟩, mid⟩
        · exact Or.inr forever

end EventuallyCertificate
end ATLstar
