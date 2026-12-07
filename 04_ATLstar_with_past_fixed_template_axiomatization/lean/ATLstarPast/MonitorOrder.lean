import Std

/-! Two finite-order facts used by the paper model construction. This file is
    independent of its pending semantic realization and completeness theorem. -/
namespace ATLstarPast.MonitorOrder

universe u
variable {State : Type u} [DecidableEq State]

/-- Keep old representatives in place and append unseen states in read order. -/
def scan (seen : List State) : List State → List State
  | [] => seen
  | a :: rest => scan (if a ∈ seen then seen else seen ++ [a]) rest

theorem scan_append (seen first last : List State) :
    scan seen (first ++ last) = scan (scan seen first) last := by
  induction first generalizing seen with
  | nil => rfl
  | cons a first ih => simp only [List.cons_append, scan, ih]

theorem scan_extends (seen rest : List State) :
    ∃ suffix, scan seen rest = seen ++ suffix := by
  induction rest generalizing seen with
  | nil => exact ⟨[], by simp [scan]⟩
  | cons a rest ih =>
    by_cases known : a ∈ seen
    · simpa [scan, known] using ih seen
    · obtain ⟨suffix, hs⟩ := ih (seen ++ [a])
      exact ⟨a :: suffix, by simpa [scan, known, List.append_assoc] using hs⟩

theorem scan_length_le (seen rest : List State) :
    (scan seen rest).length ≤ seen.length + rest.length := by
  induction rest generalizing seen with
  | nil => simp [scan]
  | cons a rest ih =>
    by_cases known : a ∈ seen
    · have bound := ih seen
      simp only [scan, ite_eq_left known, List.length_cons]
      omega
    · simpa [scan, known, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (seen ++ [a])

theorem mem_scan {a : State} (seen rest : List State) (h : a ∈ seen ∨ a ∈ rest) :
    a ∈ scan seen rest := by
  induction rest generalizing seen with
  | nil => simpa [scan] using h
  | cons x rest ih =>
    rw [scan]
    apply ih
    rcases h with wasSeen | wasPending
    · left
      split <;> simp [wasSeen]
    · rcases List.mem_cons.mp wasPending with rfl | pending
      · left
        split <;> simp_all
      · exact Or.inr pending

/-- Apply a deterministic input step to the ordered representatives and then
    seed all states, keeping the earliest copy of each destination. -/
def nextOrder (delta : State → State) (ordered allStates : List State) : List State :=
  scan [] (ordered.map delta ++ allStates)

theorem nextOrder_rank_nonincreasing (delta : State → State) (ordered allStates : List State)
    {rank : Nat} {a : State} (atRank : ordered[rank]? = some a) :
    ∃ nextRank, nextRank ≤ rank ∧ (nextOrder delta ordered allStates)[nextRank]? = some (delta a) := by
  let read := (ordered.map delta).take (rank + 1)
  let unread := (ordered.map delta).drop (rank + 1)
  let processed := scan [] read
  have cutoff : read ++ unread = ordered.map delta := List.take_append_drop _ _
  have hit : read[rank]? = some (delta a) := by
    simp [read, List.getElem?_map, atRank]
  obtain ⟨hr, finds⟩ := List.getElem?_eq_some_iff.mp hit
  have inRead : delta a ∈ read := List.mem_of_getElem finds
  have inProcessed : delta a ∈ processed := mem_scan [] read (Or.inr inRead)
  obtain ⟨nextRank, hNext, nextHit⟩ := List.mem_iff_getElem.mp inProcessed
  have size : processed.length ≤ rank + 1 := by
    have scanSize := scan_length_le (State := State) [] read
    have readSize : read.length ≤ rank + 1 := by
      simp only [read, List.length_take, List.length_map]
      omega
    change (scan [] read).length ≤ rank + 1
    exact Nat.le_trans (by simpa only [List.length_nil, Nat.zero_add] using scanSize) readSize
  have orderEq : nextOrder delta ordered allStates = scan processed (unread ++ allStates) := by
    unfold nextOrder
    rw [← cutoff, List.append_assoc, scan_append]
  obtain ⟨suffix, hs⟩ := scan_extends processed (unread ++ allStates)
  refine ⟨nextRank, by omega, ?_⟩
  rw [orderEq, hs, List.getElem?_append_left hNext]
  exact List.getElem?_eq_some_iff.mpr ⟨hNext, nextHit⟩

theorem nextOrder_contains (delta : State → State) (ordered allStates : List State)
    {a : State} (ha : a ∈ allStates) : a ∈ nextOrder delta ordered allStates :=
  mem_scan [] _ (Or.inr (List.mem_append_right _ ha))

end ATLstarPast.MonitorOrder

namespace ATLstarPast.QueueOrder

universe u
variable {Item : Type u}

private theorem least_hit {p : Nat → Prop} (h : ∃ t, p t) :
    ∃ t, p t ∧ ∀ i, i < t → ¬ p i := by
  classical
  obtain ⟨t, ht⟩ := h
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h' : ∃ i, i < t ∧ p i
    · obtain ⟨i, hi, hp⟩ := h'
      exact ih i hi hp
    · exact ⟨t, ht, fun i hi hp => h' ⟨i, hi, hp⟩⟩

/-- Once a persistent item stops moving back, its list of predecessor items
    only loses entries. After finitely many such losses it becomes constant. -/
theorem eventually_constant_prefix (ahead : Nat → List Item) (start : Nat)
    (noNewPredecessors : ∀ t, start ≤ t → List.Sublist (ahead (t + 1)) (ahead t)) :
    ∃ stable, start ≤ stable ∧ ∀ t, stable ≤ t → ahead t = ahead stable := by
  let sizeOccurs (k : Nat) := ∃ t, start ≤ t ∧ (ahead t).length = k
  have nonempty : ∃ k, sizeOccurs k := ⟨_, start, Nat.le_refl _, rfl⟩
  obtain ⟨length, occurred, minimum⟩ := least_hit nonempty
  obtain ⟨stable, ht, hlen⟩ := occurred
  refine ⟨stable, ht, ?_⟩
  have go (t : Nat) (h : stable ≤ t) : List.Sublist (ahead t) (ahead stable) := by
    induction t with
    | zero =>
      have eq : stable = 0 := by omega
      exact eq ▸ List.Sublist.refl _
    | succ t ih =>
      by_cases eq : stable = t + 1
      · exact eq ▸ List.Sublist.refl _
      · have le : stable ≤ t := by omega
        exact (noNewPredecessors t (Nat.le_trans ht le)).trans (ih le)
  intro t h
  have notShorter : length ≤ (ahead t).length := Nat.le_of_not_gt
    (fun smaller => minimum _ smaller ⟨t, Nat.le_trans ht h, rfl⟩)
  exact (go t h).eq_of_length_le (by simpa [hlen] using notShorter)

end ATLstarPast.QueueOrder


