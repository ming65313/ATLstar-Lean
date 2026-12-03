import ATLstarMarkProjection

/-! Correctness of projecting a single position. A trial that merges with
an older one still has the same future states. Its current rank decreases
weakly and therefore stabilizes, yielding the fixed Muller witness. -/
namespace ATLstar.Automata.MarkProjection
open Ordered
variable {A Q : Type}
section
variable (M : Table (A × Bool)) (w : Nat → A)

abbrev RunState := Carrier M.State M.states.length

noncomputable def history (k : Nat) : RunState M := (project M).runFrom (project M).initial w k

def marked (t : Nat) (k : Nat) := (w k, decide (k=t))
def trial (t : Nat) := M.runFrom M.initial (marked w t)

theorem history_succ (k) : (history M w (k+1)).val =
    @update A M.State (Classical.typeDecidableEq _) (fun q a => M.step q (a,false))
      (fun q a => M.step q (a,true)) (history M w k).val (w k) := rfl

theorem before_mark (t k) (h : k ≤ t) :
    trial M w t k = (history M w k).val.background := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change M.step (trial M w t k) (marked w t k) = _
    rw [history_succ,ih (by omega)]
    simp [marked,update,show k ≠ t by omega]

theorem at_mark (k) : trial M w k (k+1) =
    M.step (history M w k).val.background (w k,true) := by
  change M.step (trial M w k k) (marked w k k) = _
  simp [before_mark,marked]

theorem past_mark {t k} (h : t<k) : trial M w t (k+1) = M.step (trial M w t k) (w k,false) := by
  change M.step _ (marked w t k) = _
  simp [marked,show k ≠ t by omega,trial]

theorem history_items (k) (q : M.State) :
    q ∈ (history M w k).val.items ↔ ∃ t, t<k ∧ trial M w t k=q := by
  classical
  induction k generalizing q with
  | zero => simp [history,project,Table.runFrom]
  | succ k ih =>
    rw [history_succ]
    simp only [update,mem_uniq,List.mem_append,List.mem_map,List.mem_singleton]
    constructor
    · rintro (⟨r,hr,rfl⟩ | eq)
      · obtain ⟨t,ht,eq⟩ := (ih r).mp hr
        exact ⟨t,by omega,by rw [past_mark M w ht,eq]⟩
      · exact ⟨k,by omega,(at_mark M w k).trans eq.symm⟩
    · rintro ⟨t,ht,rfl⟩
      by_cases eq : t=k
      · exact Or.inr (eq ▸ at_mark M w k)
      · have lt : t<k := by omega
        exact Or.inl ⟨_,(ih _).mpr ⟨t,lt,rfl⟩,(past_mark M w lt).symm⟩

end
private theorem get_rank [DecidableEq Q] {xs : List Q} {q : Q} (h : q∈xs) :
    xs[xs.idxOf q]?=some q :=
  List.getElem?_eq_some_iff.mpr ⟨List.idxOf_lt_length_of_mem h,List.getElem_idxOf _⟩

private theorem mapped_rank [DecidableEq Q] (f : Q → Q) (xs : List Q) (tail : List Q)
    {j q} (get : xs[j]?=some q) : (uniq (xs.map f ++ tail)).idxOf (f q) ≤ j := by
  obtain ⟨hj,hq⟩ := List.getElem?_eq_some_iff.mp get
  let l := xs.take j
  let r := xs.drop (j+1)
  have eq : xs = l ++ q :: r := by
    change xs = xs.take j ++ q :: xs.drop (j+1)
    conv => lhs; rw [← List.take_append_drop j xs,List.drop_eq_getElem_cons hj,hq]
  rw [eq]
  simp only [List.map_append,List.map_cons,List.append_assoc,List.cons_append]
  simpa [l,Nat.min_eq_left (Nat.le_of_lt hj)] using (rank_bound (l.map f) (f q) (r.map f ++ tail))

private theorem stabilizes (r : Nat → Nat) (start) (down : ∀ k, start≤k → r (k+1) ≤ r k) :
    ∃ K, start≤K ∧ ∀ k, K≤k → r k=r K := by
  have travel {k l} (hk : start≤k) (hl : k≤l) : r l≤r k := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hl
    clear hl
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => exact Nat.le_trans (down (k+i) (by omega)) ih
  suffices aux : ∀ z k, start≤k → r k=z → ∃ K, start≤K ∧ ∀ j, K≤j → r j=r K by
    exact aux _ start (by omega) rfl
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro k hk hr
    classical
    by_cases lower : ∃ j, k≤j ∧ r j<z
    · obtain ⟨j,hj,lt⟩ := lower
      exact ih _ lt j (by omega) rfl
    · exact ⟨k,hk,fun j hj => by
        have bound := travel hk hj
        have nlt : ¬ r j<z := fun lt => lower ⟨j,hj,lt⟩
        omega⟩

section
variable (M : Table (A × Bool)) (w : Nat → A)

private theorem follows (t) :
    ∃ j K, (∀ k, K≤k → (history M w k).val.items[j]?=some (trial M w t k)) ∧
      ∀ k, K<k → Matches (history M w k).val j := by
  classical
  let r := fun k => (history M w k).val.items.idxOf (trial M w t k)
  have pos (k) (h : t<k) : (history M w k).val.items[r k]? = some (trial M w t k) :=
    get_rank ((history_items M w k _).mpr ⟨t,h,rfl⟩)
  have down (k) (h : t+1≤k) : r (k+1) ≤ r k := by
    change (history M w (k+1)).val.items.idxOf _ ≤ _
    rw [history_succ,past_mark M w (by omega : t<k)]
    exact mapped_rank (fun q => M.step q (w k,false)) _ _ (pos k (by omega))
  obtain ⟨K,hK,same⟩ := stabilizes r (t+1) down
  have slot (k) (hk : K≤k) : (history M w k).val.items[r K]?=some (trial M w t k) := by
    rw [← same k hk]
    exact pos k (by omega)
  refine ⟨r K,K,slot,?_⟩
  intro k hk
  cases k with
  | zero => omega
  | succ k =>
    refine ⟨_,slot _ (by omega),?_⟩
    rw [history_succ,past_mark M w (by omega : t<k)]
    simp [update,slot k (by omega)]

private theorem from_slot {j K} (stays : ∀ k, K≤k → Matches (history M w k).val j) :
    ∃ t, ∀ k, K≤k → (history M w k).val.items[j]?=some (trial M w t k) := by
  obtain ⟨q,here,_⟩ := stays K (by omega)
  obtain ⟨t,lt,eq⟩ := (history_items M w K q).mp (List.mem_of_getElem? here)
  refine ⟨t,fun k hk => ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => simpa [eq] using here
  | succ d ih =>
    obtain ⟨v,slot,img⟩ := stays (K+d+1) (by omega)
    rw [history_succ] at img
    simp only [update,List.getElem?_map,ih,Option.map_some] at img
    change (history M w (K+d+1)).val.items[j]?=some (trial M w t (K+d+1))
    rw [past_mark M w (by omega : t<K+d)]
    exact slot.trans img.symm

private theorem slot_set {j K t : Nat} (followsSlot : ∀ k, K≤k →
      (history M w k).val.items[j]?=some (trial M w t k)) :
    (fun q => ∃ s, Inf (history M w) s ∧ s.val.items[j]?=some q) = Inf (trial M w t) := by
  funext q
  apply propext
  refine ((often_iff (project M).states (project M).full (history M w)
    (fun s => s.val.items[j]?=some q)).symm).trans ?_
  constructor
  · intro h k
    obtain ⟨l,hl,eq⟩ := h (max k K)
    exact ⟨l,by omega,Option.some.inj ((followsSlot l (by omega)).symm.trans eq)⟩
  · intro h k
    obtain ⟨l,hl,eq⟩ := h (max k K)
    exact ⟨l,by omega,(followsSlot l (by omega)).trans (congrArg some eq)⟩

/-- Erasing the track accepts precisely when one actual position can be marked. -/
theorem project_accepts : (project M).Accepts w ↔ ∃ t, M.Accepts (marked w t) := by
  change (∃ j, (∀ s, Inf (history M w) s → Matches s.val j) ∧
    M.accept (fun q => ∃ s, Inf (history M w) s ∧ s.val.items[j]?=some q)) ↔ _
  constructor
  · rintro ⟨j,hj,ha⟩
    obtain ⟨K,stays⟩ := (eventual_iff (project M).states (project M).full (history M w)
      (fun s => Matches s.val j)).mpr hj
    obtain ⟨t,followsSlot⟩ := from_slot M w stays
    exact ⟨t,Eq.mp (congrArg M.accept (slot_set M w followsSlot)) ha⟩
  · rintro ⟨t,ha⟩
    obtain ⟨j,K,followsSlot,matchesSlot⟩ := follows M w t
    refine ⟨j,(eventual_iff (project M).states (project M).full (history M w)
      (fun s => Matches s.val j)).mp ⟨K+1,fun k hk => matchesSlot k (by omega)⟩,?_⟩
    rw [slot_set M w followsSlot]
    exact ha

end
end ATLstar.Automata.MarkProjection
