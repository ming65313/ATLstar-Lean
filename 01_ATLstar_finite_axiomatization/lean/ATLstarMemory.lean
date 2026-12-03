import ATLstarProjection

/-! The memory rule M_f. A copied state records a subset of the finite set of
memory letters. All updates read the same old subset. -/
namespace ATLstar
universe u
open Formula
variable {n : Nat}

theorem CGS.holds_andList (M : CGS.{u} n) (fs : List (Formula n)) (w : M.Path) (k : Nat) :
    M.Holds (andList fs) w k ↔ ∀ f ∈ fs, M.Holds f w k := by
  induction fs with
  | nil => simp [andList, M.holds_top]
  | cons a rest ih =>
    cases rest with
    | nil => simp [andList]
    | cons b bs =>
      change M.Holds (conj a (andList (b :: bs))) w k ↔ _
      simp only [M.holds_conj, ih, List.forall_mem_cons]

private theorem avoids_iff (a : Formula n) (bits : List Nat) :
    avoids a bits = true ↔ ∀ p ∈ a.letters, p ∉ bits := by simp [avoids]

namespace Memory
variable (M : CGS.{u} n) (updates : List (Nat × Formula n))
private abbrev bits := updates.map Prod.fst
private abbrev Register := ULift.{u} {v : Nat → Prop // ∀ p, v p → p ∈ bits updates}

private def readAtom (s : M.State) (reg : Register.{u} updates) (p : Nat) : Prop :=
  if p ∈ bits updates then reg.down.val p else M.value p s

private def evaluate (s : M.State) (reg : Register.{u} updates) : Formula n → Prop
  | .atom p => readAtom M updates s reg p
  | .bot => False
  | .neg a => ¬ evaluate s reg a
  | .conj a b => evaluate s reg a ∧ evaluate s reg b
  | .can c a => M.StateHolds (.can c a) s
  | .nextTime _ | .untilF _ _ => False

private def copies : CGS.CopyData M (Register.{u} updates) where
  initial := ⟨⟨fun _ => False, fun _ h => h.elim⟩⟩
  value := fun p (s, reg) => readAtom M updates s reg p
  update := fun s reg _ => ⟨⟨fun p => ∃ f, (p, f) ∈ updates ∧ evaluate M updates s reg f,
    fun p ⟨f, hf, _⟩ => List.mem_map.mpr ⟨(p,f), hf, rfl⟩⟩⟩

private theorem project {a : Formula n} (fresh : avoids a (bits updates) = true)
    (w : (copies M updates).model.Path) (k : Nat) :
    (copies M updates).model.Holds a w k ↔ M.Holds a ((copies M updates).project w) k := by
  apply (copies M updates).holds_project (fun p => p ∉ bits updates) _ a ((avoids_iff ..).mp fresh)
  intro p hp z
  simp [copies, readAtom, hp]

private theorem test_correct (a : Formula n) (ok : memoryTest (bits updates) a = true)
    (w : (copies M updates).model.Path) (k : Nat) :
    (copies M updates).model.Holds a w k ↔ evaluate M updates (w.val k).1 (w.val k).2 a := by
  induction a with
  | atom p => rfl
  | bot => rfl
  | neg a ih => exact not_congr (ih ok)
  | conj a b ia ib =>
    have h := Bool.and_eq_true_iff.mp ok
    exact and_congr (ia h.1) (ib h.2)
  | can c a ih =>
    exact (project M updates ok w k).trans (M.holds_at_state (a := can c a) rfl _ _)
  | nextTime a ih => cases ok
  | untilF a b ia ib => cases ok

private theorem unique_update (distinct : (bits updates).Nodup) {p : Nat} {f g : Formula n}
    (hf : (p,f) ∈ updates) (hg : (p,g) ∈ updates) : f = g := by
  induction updates with
  | nil => cases hf
  | cons entry rest ih =>
    obtain ⟨q, h⟩ := entry
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp hf with eq | hft <;> rcases List.mem_cons.mp hg with eq' | hgt
    · exact congrArg Prod.snd (eq.trans eq'.symm)
    · have same : p = q := congrArg Prod.fst eq
      exact (fresh (List.mem_map.mpr ⟨(p,g), hgt, same⟩)).elim
    · have same : p = q := congrArg Prod.fst eq'
      exact (fresh (List.mem_map.mpr ⟨(p,f), hft, same⟩)).elim
    · exact ih tail hft hgt

private theorem next_bit (distinct : (bits updates).Nodup) {p : Nat} {f : Formula n}
    (hf : (p,f) ∈ updates) (v : (copies M updates).model.Path) :
    (copies M updates).model.Holds (atom p) v 1 ↔
    evaluate M updates (v.val 0).1 (v.val 0).2 f := by
  have hp : p ∈ bits updates := List.mem_map.mpr ⟨_, hf, rfl⟩
  obtain ⟨j, he⟩ := v.property 0
  change readAtom M updates (v.val 1).1 (v.val 1).2 p ↔ _
  rw [← he]
  simp only [readAtom, hp, ite_true]
  change (∃ g, (p,g) ∈ updates ∧ evaluate M updates _ _ g) ↔ _
  constructor
  · rintro ⟨g, hg, ev⟩
    exact unique_update updates distinct hg hf ▸ ev
  · exact fun h => ⟨f, hf, h⟩

private theorem condition_at_start (distinct : (bits updates).Nodup)
    (tests : ∀ e ∈ updates, memoryTest (bits updates) e.2 = true) (s : M.State) :
    let D := copies M updates
    D.model.StateHolds (memoryCondition updates) (s, D.initial) := by
  let D := copies M updates
  let w := D.model.fromState (s, D.initial)
  constructor
  · apply (D.model.holds_andList _ w 0).mpr
    intro f hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    change ¬ readAtom M updates s D.initial p
    simp [readAtom, hp, D, copies]
  · apply (D.model.holds_allPaths _ w 0).mpr
    intro v _
    apply (D.model.holds_always _ v 0).mpr
    intro k _
    apply (D.model.holds_andList _ v k).mpr
    intro law hlaw
    obtain ⟨⟨p,f⟩, hf, rfl⟩ := List.mem_map.mp hlaw
    have eqv (z : D.model.Path) (hz : z.val 0 = v.val k) :
        D.model.Holds (atom p) z 1 ↔ D.model.Holds f v k := by
      rw [next_bit M updates distinct hf, test_correct M updates f (tests _ hf), hz]
    constructor
    · apply (D.model.holds_imp _ _ v k).mpr
      intro holds
      exact (D.model.holds_allPaths _ v k).mpr (fun z hz => (eqv z hz).mpr holds)
    · apply (D.model.holds_imp _ _ v k).mpr
      intro no
      exact (D.model.holds_allPaths _ v k).mpr (fun z hz h => no ((eqv z hz).mp h))
end Memory

theorem valid_memory (updates : List (Nat × Formula n)) {a : Formula n}
    (distinct : (updates.map Prod.fst).Nodup) (ha : a.isState = true)
    (fresh : avoids a (updates.map Prod.fst) = true)
    (tests : ∀ e ∈ updates, memoryTest (updates.map Prod.fst) e.2 = true)
    (premise : Valid.{u} (imp (memoryCondition updates) a)) : Valid.{u} a := by
  intro M w k
  let D := Memory.copies M updates
  let v := D.model.fromState (w.val k, D.initial)
  have h := (D.model.holds_imp _ _ v 0).mp (premise D.model v 0)
    (Memory.condition_at_start M updates distinct tests (w.val k))
  exact (M.holds_state_congr a ha (D.project v) w 0 k rfl).mp ((Memory.project M updates fresh v 0).mp h)

end ATLstar
