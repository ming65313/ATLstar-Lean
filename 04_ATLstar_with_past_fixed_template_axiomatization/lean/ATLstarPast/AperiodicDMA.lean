import ATLstarPast.AperiodicPast
import ATLstarPast.MonitorOrder

/-!
# Appendix A.1–A.2: `FO[<]` → Aperiodic DMA → Aperiodic DPA via LAR (`AperiodicDMA.lean`)

We formalize:
1. First-order logic `FO k` over `LinearWords.Word`, and the translation from
   `PastMonitor.Future` formulas into closed `FO 0` sentences (at position `0`).
2. Reusable `scan_iter_aperiodic` lemma (proving aperiodicity of `L ↦ scan [] (L.map g ++ B)`
   whenever `g` is aperiodic — used for BOTH `FO.ex` and the Section 6 order monitor!).
3. Aperiodic Deterministic Muller Automata (`ADMA m`) closed under atomic `FO k`,
   `not`, `and`, and `ex` (the `(h, L, p)` construction of Appendix A.1).
4. Aperiodic Deterministic Parity Automata (`ADPA m`) obtained from `ADMA m` via
   Latest Appearance Record (LAR, Appendix A.2), preserving acceptance and aperiodicity.
-/

namespace ATLstarPast.AperiodicDMA

open Expr LinearWords PastMonitor AperiodicPast MonitorOrder

/-! ### 1. Finite Product, List, and `scan` Helpers -/

section FinListHelpers

/-- Product encoding `Fin A × Fin B → Fin (A * B)`. -/
def finProd {A B : Nat} (a : Fin A) (b : Fin B) : Fin (A * B) :=
  ⟨a.val * B + b.val, by
    have ha := a.isLt; have hb := b.isLt
    have h1 : (a.val + 1) * B ≤ A * B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt ha)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

def finFst {A B : Nat} (hB : 0 < B) (x : Fin (A * B)) : Fin A :=
  ⟨x.val / B, Nat.div_lt_of_lt_mul (Nat.mul_comm A B ▸ x.isLt)⟩

def finSnd {A B : Nat} (hB : 0 < B) (x : Fin (A * B)) : Fin B :=
  ⟨x.val % B, Nat.mod_lt x.val hB⟩

@[simp] theorem finFst_finProd {A B : Nat} (hB : 0 < B) (a : Fin A) (b : Fin B) :
    finFst hB (finProd a b) = a := by
  apply Fin.ext
  simp only [finFst, finProd]
  rw [Nat.mul_comm a.val B, Nat.mul_add_div hB, Nat.div_eq_of_lt b.isLt, Nat.add_zero]

@[simp] theorem finSnd_finProd {A B : Nat} (hB : 0 < B) (a : Fin A) (b : Fin B) :
    finSnd hB (finProd a b) = b := by
  apply Fin.ext
  simp only [finSnd, finProd]
  rw [Nat.mul_comm a.val B, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]

@[simp] theorem finProd_eta {A B : Nat} (hB : 0 < B) (x : Fin (A * B)) :
    finProd (finFst hB x) (finSnd hB x) = x := by
  apply Fin.ext
  simp only [finProd, finFst, finSnd]
  rw [Nat.mul_comm (x.val / B) B, Nat.div_add_mod]

/-- Decidable `Nodup` check on `List α`. -/
def isNodup {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | a :: t => !decide (a ∈ t) && isNodup t

theorem isNodup_iff {α : Type} [DecidableEq α] (xs : List α) :
    isNodup xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [isNodup]
  | cons a t ih =>
    simp only [isNodup, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ih, List.nodup_cons]

/-- All lists of length `len` over `Fin Q`. -/
def allLists (Q : Nat) : Nat → List (List (Fin Q))
  | 0 => [[]]
  | k + 1 => (List.finRange Q).flatMap fun q => (allLists Q k).map (fun xs => q :: xs)

theorem mem_allLists (Q : Nat) : ∀ (k : Nat) (xs : List (Fin Q)),
    xs.length = k → xs ∈ allLists Q k := by
  intro k
  induction k with
  | zero => intro xs h; rw [List.eq_nil_of_length_eq_zero h]; simp [allLists]
  | succ k ih =>
    intro xs h
    cases xs with
    | nil => simp at h
    | cons q rest =>
      simp only [List.length_cons] at h
      exact List.mem_flatMap.mpr ⟨q, List.mem_finRange q,
        List.mem_map.mpr ⟨rest, ih rest (by omega), rfl⟩⟩

/-- All permutations of `Fin Q` (as `Nodup` lists of length `Q`). -/
def allPerms (Q : Nat) : List (List (Fin Q)) :=
  (allLists Q Q).filter isNodup

theorem mem_allPerms (Q : Nat) (xs : List (Fin Q)) :
    xs ∈ allPerms Q ↔ xs.length = Q ∧ xs.Nodup := by
  simp only [allPerms, List.mem_filter, isNodup_iff]
  constructor
  · rintro ⟨hL, hNd⟩
    have hLen : ∀ k (ys : List (Fin Q)), ys ∈ allLists Q k → ys.length = k := by
      intro k
      induction k with
      | zero => intro ys h; simp [allLists] at h; simp [h]
      | succ k ih =>
        intro ys h
        obtain ⟨q, _, hm⟩ := List.mem_flatMap.mp h
        obtain ⟨rest, hr, rfl⟩ := List.mem_map.mp hm
        simp [ih rest hr]
    exact ⟨hLen Q xs hL, hNd⟩
  · rintro ⟨hLen, hNd⟩
    exact ⟨mem_allLists Q Q xs hLen, hNd⟩

theorem allPerms_pos (Q : Nat) : 0 < (allPerms Q).length :=
  List.length_pos_of_mem ((mem_allPerms Q (List.finRange Q)).mpr ⟨List.length_finRange, List.nodup_finRange Q⟩)

/-- All `Nodup` lists over `Fin Q` (every such list has length `≤ Q`). -/
def allNodupLists (Q : Nat) : List (List (Fin Q)) :=
  dedup ((List.range (Q + 1)).flatMap fun len => (allLists Q len).filter isNodup)

theorem mem_allNodupLists (Q : Nat) (xs : List (Fin Q)) :
    xs ∈ allNodupLists Q ↔ xs.Nodup := by
  simp only [allNodupLists, mem_dedup, List.mem_flatMap, List.mem_range, List.mem_filter, isNodup_iff]
  constructor
  · rintro ⟨_, _, _, hNd⟩; exact hNd
  · intro hNd
    have hLe : xs.length ≤ Q := by
      have := nodup_length_le_of_subset hNd (fun x _ => List.mem_finRange x)
      simpa [List.length_finRange] using this
    exact ⟨xs.length, by omega, mem_allLists Q xs.length xs rfl, hNd⟩

theorem allNodupLists_pos (Q : Nat) : 0 < (allNodupLists Q).length :=
  List.length_pos_of_mem ((mem_allNodupLists Q []).mpr List.nodup_nil)

/-- Lookup index of `x ∈ L` in `Fin L.length`. -/
def listIdxOf {α : Type} [DecidableEq α] : (L : List α) → (x : α) → x ∈ L → Fin L.length
  | [], _, h => False.elim (List.not_mem_nil h)
  | a :: t, x, h =>
    if hEq : a = x then ⟨0, Nat.zero_lt_succ _⟩
    else
      let i := listIdxOf t x (by rcases List.mem_cons.mp h with rfl | ht; exact (hEq rfl).elim; exact ht)
      ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem listIdxOf_getElem {α : Type} [DecidableEq α] :
    ∀ (L : List α) (x : α) (h : x ∈ L), L[(listIdxOf L x h).val] = x
  | [], _, h => False.elim (List.not_mem_nil h)
  | a :: t, x, h => by
    unfold listIdxOf
    split
    · rename_i hEq; exact hEq
    · exact listIdxOf_getElem t x _

theorem listIdxOf_unique {α : Type} [DecidableEq α] {L : List α} (hNd : L.Nodup)
    (i : Fin L.length) : listIdxOf L L[i] (List.getElem_mem i.isLt) = i := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    rw [List.nodup_cons] at hNd
    cases i using Fin.cases with
    | zero =>
      simp [listIdxOf]
    | succ j =>
      have hne : a ≠ t[j] := fun hEq => hNd.1 (hEq ▸ List.getElem_mem j.isLt)
      apply Fin.ext
      change (listIdxOf (a :: t) t[j] _).val = j.val + 1
      unfold listIdxOf
      simp only [hne, ↓reduceDIte, Fin.val_succ]
      exact congrArg Nat.succ (congrArg Fin.val (ih hNd.2 j))

theorem listIdxOf_eq_of_getElem {α : Type} [DecidableEq α] {L : List α} (hNd : L.Nodup)
    {i : Nat} (hi : i < L.length) {x : α} (hx : x ∈ L) (hEq : L[i]'hi = x) :
    (listIdxOf L x hx).val = i := by
  subst hEq
  exact congrArg Fin.val (listIdxOf_unique hNd ⟨i, hi⟩)

theorem nodup_filter {α : Type} (p : α → Bool) {L : List α} (hNd : L.Nodup) :
    (L.filter p).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hNd
    simp only [List.filter_cons]
    split
    · rw [List.nodup_cons]
      exact ⟨fun h => hNd.1 (List.mem_filter.mp h).1, ih hNd.2⟩
    · exact ih hNd.2

theorem nodup_singleton {α : Type} (a : α) : ([a] : List α).Nodup := by
  simp

theorem list_snoc_ind {α : Type} {P : List α → Prop}
    (hNil : P []) (hSnoc : ∀ (ys : List α) (a : α), P ys → P (ys ++ [a])) :
    ∀ xs : List α, P xs := by
  intro xs
  have hRev : ∀ rs : List α, P rs.reverse := by
    intro rs
    induction rs with
    | nil => exact hNil
    | cons a r ih =>
      rw [List.reverse_cons]
      exact hSnoc r.reverse a ih
  have := hRev xs.reverse
  simpa using this

theorem mem_of_nodup_length_eq {Q : Nat} {perm : List (Fin Q)}
    (hLen : perm.length = Q) (hNd : perm.Nodup) (q : Fin Q) : q ∈ perm := by
  exact Classical.byContradiction (fun hNot => by
    have hSub : ∀ z ∈ perm, z ∈ (List.finRange Q).filter (fun z => decide (z ≠ q)) := fun z hz =>
      List.mem_filter.mpr ⟨List.mem_finRange z, decide_eq_true (fun hEq => hNot (hEq ▸ hz))⟩
    have hLe := nodup_length_le_of_subset hNd hSub
    have hLt := filter_ne_length_lt (List.mem_finRange q)
    rw [List.length_finRange] at hLt
    omega)

private def maxOver {α : Type} (base : Nat) (f : α → Nat) : List α → Nat
  | [] => base
  | a :: t => max (f a) (maxOver base f t)

private theorem le_maxOver {α : Type} (base : Nat) (f : α → Nat) :
    ∀ (xs : List α) (x : α), x ∈ xs → f x ≤ maxOver base f xs
  | [], _, h => False.elim (List.not_mem_nil h)
  | a :: t, x, h => by
    rcases List.mem_cons.mp h with rfl | ht
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_maxOver base f t x ht) (Nat.le_max_right _ _)

private theorem base_le_maxOver {α : Type} (base : Nat) (f : α → Nat) :
    ∀ xs : List α, base ≤ maxOver base f xs
  | [] => Nat.le_refl _
  | _ :: t => Nat.le_trans (base_le_maxOver base f t) (Nat.le_max_right _ _)

theorem allPerms_nodup (Q : Nat) : (allPerms Q).Nodup := by
  have hAllNd : ∀ k, (allLists Q k).Nodup := by
    intro k
    induction k with
    | zero => simp [allLists]
    | succ k ih =>
      unfold allLists
      -- `flatMap` of disjoint `Nodup` lists is `Nodup`
      have hFlat : ∀ (qs : List (Fin Q)), qs.Nodup →
          (qs.flatMap fun q => (allLists Q k).map (fun xs => q :: xs)).Nodup := by
        intro qs hqNd
        induction qs with
        | nil => exact List.nodup_nil
        | cons q rest ihr =>
          rw [List.nodup_cons] at hqNd
          rw [List.flatMap_cons, List.nodup_append]
          refine ⟨?_, ihr hqNd.2, ?_⟩
          · -- `(allLists Q k).map (q :: ·)` is `Nodup`
            clear ihr hqNd rest
            generalize allLists Q k = L at ih ⊢
            induction L with
            | nil => exact List.nodup_nil
            | cons x xs ihx =>
              rw [List.nodup_cons] at ih
              simp only [List.map_cons, List.nodup_cons]
              refine ⟨fun hm => ih.1 ?_, ihx ih.2⟩
              obtain ⟨y, hy, hEq⟩ := List.mem_map.mp hm
              injection hEq with _ htl; exact htl ▸ hy
          · intro a ha b hb hEq
            subst hEq
            obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
            obtain ⟨q', hq', hm'⟩ := List.mem_flatMap.mp hb
            obtain ⟨y, _, hEq'⟩ := List.mem_map.mp hm'
            injection hEq' with hqEq _
            exact hqNd.1 (hqEq ▸ hq')
      exact hFlat (List.finRange Q) (List.nodup_finRange Q)
  exact nodup_filter isNodup (hAllNd Q)

/-! ### 2. `MonitorOrder.scan` Properties & Shared `scan_iter_aperiodic` Lemma -/

theorem scan_nodup {α : Type} [DecidableEq α] (seen rest : List α) (hSeen : seen.Nodup) :
    (scan seen rest).Nodup := by
  induction rest generalizing seen with
  | nil => exact hSeen
  | cons a rest ih =>
    unfold scan
    split
    · exact ih seen hSeen
    · rename_i hna
      apply ih
      rw [List.nodup_append]
      exact ⟨hSeen, nodup_singleton a, fun x hx y hy hEq => by
        simp only [List.mem_singleton] at hy; subst hy; subst hEq; exact hna hx⟩

theorem mem_scan_iff {α : Type} [DecidableEq α] {a : α} (seen rest : List α) :
    a ∈ scan seen rest ↔ a ∈ seen ∨ a ∈ rest := by
  constructor
  · intro h
    induction rest generalizing seen with
    | nil => exact Or.inl h
    | cons x rest ih =>
      unfold scan at h
      split at h
      · rcases ih seen h with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      · rcases ih (seen ++ [x]) h with h1 | h2
        · rcases List.mem_append.mp h1 with hs | hx
          · exact Or.inl hs
          · simp only [List.mem_singleton] at hx; exact Or.inr (hx ▸ List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem _ h2)
  · exact mem_scan seen rest

theorem scan_eq_self_of_nodup {α : Type} [DecidableEq α] (seen rest : List α)
    (hNd : rest.Nodup) (hDisj : ∀ x ∈ rest, x ∉ seen) :
    scan seen rest = seen ++ rest := by
  induction rest generalizing seen with
  | nil => simp [scan]
  | cons a rest ih =>
    rw [List.nodup_cons] at hNd
    have hna : a ∉ seen := hDisj a List.mem_cons_self
    simp only [scan, hna, ↓reduceIte]
    rw [ih (seen ++ [a]) hNd.2 (fun x hx hIn => by
      rcases List.mem_append.mp hIn with hs | ha
      · exact hDisj x (List.mem_cons_of_mem _ hx) hs
      · simp only [List.mem_singleton] at ha; exact hNd.1 (ha ▸ hx))]
    simp [List.append_assoc]

theorem scan_drop_subset {α : Type} [DecidableEq α] (seen xs : List α)
    (hSub : ∀ x ∈ xs, x ∈ seen) : scan seen xs = seen := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [scan, hSub a List.mem_cons_self, ↓reduceIte]
    exact ih (fun x hx => hSub x (List.mem_cons_of_mem _ hx))

theorem scan_dup_block {α : Type} [DecidableEq α] (A X C : List α) :
    scan [] (A ++ X ++ X ++ C) = scan [] (A ++ X ++ C) := by
  rw [List.append_assoc (A ++ X) X C, scan_append, scan_append, scan_append]
  have hSub : ∀ x ∈ X, x ∈ scan (scan [] A) X := fun x hx =>
    (mem_scan_iff _ _).mpr (Or.inr hx)
  rw [scan_drop_subset _ X hSub, ← scan_append, ← scan_append, List.append_assoc]

/-- Mapping a function `g` after `scan` is identical to mapping `g` before `scan`! -/
theorem scan_map_scan {α β : Type} [DecidableEq α] [DecidableEq β] (g : α → β) :
    ∀ (seen rest : List α),
      scan (scan [] (seen.map g)) ((scan seen rest).map g) =
        scan (scan [] (seen.map g)) (rest.map g) := by
  intro seen rest
  induction rest generalizing seen with
  | nil =>
    simp only [scan, List.map_nil]
    exact scan_drop_subset _ _ (fun y hy => (mem_scan_iff [] (seen.map g)).mpr (Or.inr hy))
  | cons a rest ih =>
    by_cases ha : a ∈ seen
    · have hga : g a ∈ scan [] (seen.map g) :=
        (mem_scan_iff [] _).mpr (Or.inr (List.mem_map.mpr ⟨a, ha, rfl⟩))
      simp only [scan, List.map_cons, ha, hga, ↓reduceIte]
      exact ih seen
    · have hBase : scan [] ((seen ++ [a]).map g) = scan (scan [] (seen.map g)) [g a] := by
        rw [List.map_append, List.map_singleton, scan_append]
      have hStep := ih (seen ++ [a])
      rw [hBase] at hStep
      have hLhs : scan seen (a :: rest) = scan (seen ++ [a]) rest := by
        simp only [scan, ha, ↓reduceIte]
      have hRhs : scan (scan [] (seen.map g)) ((a :: rest).map g) =
          scan (scan (scan [] (seen.map g)) [g a]) (rest.map g) := rfl
      rw [hLhs, hRhs, ← hStep]
      obtain ⟨suf, hSuf⟩ := scan_extends (seen ++ [a]) rest
      rw [hSuf, List.map_append, List.map_append, List.map_singleton]
      rw [scan_append, scan_append, scan_append, scan_append]
      have hDrop1 : scan (scan [] (seen.map g)) (seen.map g) = scan [] (seen.map g) :=
        scan_drop_subset _ _ (fun y hy => (mem_scan_iff [] _).mpr (Or.inr hy))
      have hDrop2 : scan (scan (scan [] (seen.map g)) [g a]) (seen.map g) =
          scan (scan [] (seen.map g)) [g a] :=
        scan_drop_subset _ _ (fun y hy => (mem_scan_iff _ _).mpr (Or.inl ((mem_scan_iff [] _).mpr (Or.inr hy))))
      have hDrop3 : scan (scan (scan [] (seen.map g)) [g a]) [g a] =
          scan (scan [] (seen.map g)) [g a] :=
        scan_drop_subset _ _ (fun y hy => (mem_scan_iff _ _).mpr (Or.inr hy))
      rw [hDrop1, hDrop2, hDrop3]

theorem scan_map_comm {α β : Type} [DecidableEq α] [DecidableEq β]
    (g : α → β) (xs : List α) (ys : List β) :
    scan [] ((scan [] xs).map g ++ ys) = scan [] (xs.map g ++ ys) := by
  rw [scan_append, scan_append]
  have h := scan_map_scan g [] xs
  simp only [List.map_nil, scan] at h
  rw [h]

private def tailB {α : Type} (g : α → α) (B : List α) : Nat → List α
  | 0 => []
  | k + 1 => B.map (iter g k) ++ tailB g B k

/-- Shared aperiodicity lemma for `L ↦ scan [] (L.map g ++ B)`:
    if `g` is aperiodic with `iter g (N + 2) = iter g (N + 1)`, then `stepList` is aperiodic
    with `iter stepList (N + 3) L = iter stepList (N + 2) L`!
    Used for BOTH `FO.ex` (Appendix A.1) AND the order monitor (Lemma 6.1)! -/
theorem scan_iter_aperiodic {α : Type} [DecidableEq α] (g : α → α) (B : List α) (N : Nat)
    (hAp : ∀ x, iter g (N + 2) x = iter g (N + 1) x) :
    let stepList (L : List α) := scan [] (L.map g ++ B)
    ∀ L : List α, iter stepList (N + 3) L = iter stepList (N + 2) L := by
  intro stepList
  have hTailMap : ∀ k, (tailB g B k).map g ++ B = tailB g B (k + 1) := by
    intro k
    induction k with
    | zero =>
      simp only [tailB, List.map_nil, List.nil_append, List.append_nil]
      exact (List.map_id B).symm
    | succ k ih =>
      simp only [tailB, List.map_append, List.append_assoc, ih]
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro x _; rfl
  have hIterForm : ∀ k L, iter stepList (k + 1) L = scan [] (L.map (iter g (k + 1)) ++ tailB g B (k + 1)) := by
    intro k
    induction k with
    | zero =>
      intro L
      simp only [iter, stepList, tailB, List.append_nil]
      have h1 : L.map (fun x => g x) = L.map g := rfl
      have h2 : B.map (fun x => x) = B := List.map_id B
      rw [h1, h2]
    | succ k ih =>
      intro L
      change stepList (iter stepList (k + 1) L) = _
      rw [ih L]
      simp only [stepList]
      rw [scan_map_comm, List.map_append, List.append_assoc, hTailMap (k + 1)]
      congr 2
      rw [List.map_map]
      apply List.map_congr_left
      intro x _; rfl
  intro L
  rw [hIterForm (N + 2) L, hIterForm (N + 1) L]
  have hAp3 : ∀ x, iter g (N + 3) x = iter g (N + 2) x := fun x => by
    change g (iter g (N + 2) x) = g (iter g (N + 1) x)
    rw [hAp x]
  have hL : L.map (iter g (N + 3)) = L.map (iter g (N + 2)) :=
    List.map_congr_left (fun x _ => hAp3 x)
  have hB : B.map (iter g (N + 2)) = B.map (iter g (N + 1)) :=
    List.map_congr_left (fun x _ => hAp x)
  have hTail3 : tailB g B (N + 2 + 1) = B.map (iter g (N + 2)) ++ (B.map (iter g (N + 1)) ++ tailB g B (N + 1)) := rfl
  have hTail2 : tailB g B (N + 1 + 1) = B.map (iter g (N + 1)) ++ tailB g B (N + 1) := rfl
  rw [hTail3, hTail2, hL, hB]
  simpa only [List.append_assoc] using
    scan_dup_block (L.map (iter g (N + 2))) (B.map (iter g (N + 1))) (tailB g B (N + 1))

end FinListHelpers

/-! ### 3. First-Order Logic `FO k` over `LinearWords.Word` -/

inductive FO : Nat → Type where
  | varEq {k : Nat} (x y : Fin k) : FO k
  | varLt {k : Nat} (x y : Fin k) : FO k
  | propAt {k : Nat} (p : Nat) (x : Fin k) : FO k
  | not {k : Nat} (f : FO k) : FO k
  | and {k : Nat} (f g : FO k) : FO k
  | ex {k : Nat} (f : FO (k + 1)) : FO k

namespace FO

def snoc {k : Nat} (env : Fin k → Nat) (pos : Nat) : Fin (k + 1) → Nat :=
  fun i => if h : i.val < k then env ⟨i.val, h⟩ else pos

@[simp] theorem snoc_castSucc {k : Nat} (env : Fin k → Nat) (pos : Nat) (i : Fin k) :
    snoc env pos i.castSucc = env i := by
  simp [snoc, i.isLt]

@[simp] theorem snoc_last {k : Nat} (env : Fin k → Nat) (pos : Nat) :
    snoc env pos (Fin.last k) = pos := by
  simp [snoc]

def holds (w : Word) : ∀ {k : Nat}, (Fin k → Nat) → FO k → Prop
  | _, env, .varEq x y => env x = env y
  | _, env, .varLt x y => env x < env y
  | _, env, .propAt p x => w (env x) p
  | _, env, .not f => ¬ holds w env f
  | _, env, .and f g => holds w env f ∧ holds w env g
  | _, env, .ex f => ∃ pos : Nat, holds w (snoc env pos) f

def substVar {k k' : Nat} (σ : Fin k → Fin k') : FO k → FO k'
  | .varEq x y => .varEq (σ x) (σ y)
  | .varLt x y => .varLt (σ x) (σ y)
  | .propAt p x => .propAt p (σ x)
  | .not f => .not (substVar σ f)
  | .and f g => .and (substVar σ f) (substVar σ g)
  | .ex f =>
    let σ' : Fin (k + 1) → Fin (k' + 1) := fun i =>
      if h : i.val < k then (σ ⟨i.val, h⟩).castSucc else Fin.last k'
    .ex (substVar σ' f)

theorem holds_substVar (w : Word) :
    ∀ {k k' : Nat} (σ : Fin k → Fin k') (env : Fin k' → Nat) (f : FO k),
      holds w env (substVar σ f) ↔ holds w (fun i => env (σ i)) f := by
  intro k k' σ env f
  induction f generalizing k' with
  | varEq x y => exact Iff.rfl
  | varLt x y => exact Iff.rfl
  | propAt p x => exact Iff.rfl
  | not f ih => exact not_congr (ih σ env)
  | and f g ia ib => exact and_congr (ia σ env) (ib σ env)
  | @ex k0 f ih =>
    simp only [substVar, holds]
    apply exists_congr; intro pos
    rw [ih]
    have hEnv : (fun i : Fin (k0 + 1) =>
        snoc env pos (if h : i.val < k0 then (σ ⟨i.val, h⟩).castSucc else Fin.last k')) =
        snoc (fun i => env (σ i)) pos := by
      funext i
      by_cases h : i.val < k0
      · simp only [h, ↓reduceDIte, snoc_castSucc]
        simp only [snoc, h, ↓reduceDIte]
      · simp only [h, ↓reduceDIte, snoc_last]
        simp only [snoc, h, ↓reduceDIte]
    rw [hEnv]

def PropsBound (numAtoms : Nat) : ∀ {k : Nat}, FO k → Prop
  | _, .varEq _ _ => True
  | _, .varLt _ _ => True
  | _, .propAt p _ => p < numAtoms
  | _, .not f => PropsBound numAtoms f
  | _, .and f g => PropsBound numAtoms f ∧ PropsBound numAtoms g
  | _, .ex f => PropsBound numAtoms f

theorem propsBound_substVar {numAtoms k k' : Nat} (σ : Fin k → Fin k') {f : FO k}
    (hb : PropsBound numAtoms f) : PropsBound numAtoms (substVar σ f) := by
  induction f generalizing k' with
  | varEq | varLt => trivial
  | propAt => exact hb
  | not _ ih => exact ih σ hb
  | and _ _ ia ib => exact ⟨ia σ hb.1, ib σ hb.2⟩
  | ex _ ih => exact ih _ hb

/-- Translate any `PastMonitor.Future` formula into an `FO 1` formula evaluated at `env 0`. -/
def futureToFO {n : Nat} : Formula n → FO 1
  | .atom p => .propAt p ⟨0, by omega⟩
  | .bot => .not (.varEq ⟨0, by omega⟩ ⟨0, by omega⟩)
  | .neg a => .not (futureToFO a)
  | .conj a b => .and (futureToFO a) (futureToFO b)
  | .nextTime a =>
    let x0 : Fin 2 := ⟨0, by omega⟩
    let x1 : Fin 2 := ⟨1, by omega⟩
    let y0 : Fin 3 := ⟨0, by omega⟩
    let y1 : Fin 3 := ⟨1, by omega⟩
    let y2 : Fin 3 := ⟨2, by omega⟩
    .ex (.and (.and (.varLt x0 x1) (.not (.ex (.and (.varLt y0 y2) (.varLt y2 y1)))))
              (substVar (fun _ => x1) (futureToFO a)))
  | .untilF a b =>
    let x0 : Fin 2 := ⟨0, by omega⟩
    let x1 : Fin 2 := ⟨1, by omega⟩
    let y0 : Fin 3 := ⟨0, by omega⟩
    let y1 : Fin 3 := ⟨1, by omega⟩
    let y2 : Fin 3 := ⟨2, by omega⟩
    .ex (.and (.not (.varLt x1 x0))
              (.and (substVar (fun _ => x1) (futureToFO b))
                    (.not (.ex (.and (.not (.varLt y2 y0))
                                     (.and (.varLt y2 y1)
                                           (.not (substVar (fun _ => y2) (futureToFO a)))))))))
  | _ => .not (.varEq ⟨0, by omega⟩ ⟨0, by omega⟩)

theorem futureToFO_propsBound {n numAtoms : Nat} {f : Formula n} (hf : PastMonitor.Future f)
    (hb : ∀ p ∈ LinearWords.atoms f, p < numAtoms) :
    PropsBound numAtoms (futureToFO f) := by
  induction hf with
  | atom p => exact hb p (by simp [LinearWords.atoms])
  | bot => trivial
  | neg _ ih => exact ih hb
  | conj _ _ ia ib =>
    exact ⟨ia (fun p hp => hb p (List.mem_append_left _ hp)),
           ib (fun p hp => hb p (List.mem_append_right _ hp))⟩
  | next _ ih =>
    exact ⟨⟨trivial, ⟨trivial, trivial⟩⟩, propsBound_substVar _ (ih hb)⟩
  | untilCase _ _ ia ib =>
    exact ⟨trivial, propsBound_substVar _ (ib (fun p hp => hb p (List.mem_append_right _ hp))),
      ⟨trivial, trivial, propsBound_substVar _ (ia (fun p hp => hb p (List.mem_append_left _ hp)))⟩⟩

theorem futureToFO_correct {n : Nat} (w : Word) {f : Formula n} (hf : PastMonitor.Future f) :
    ∀ t : Nat, LinearWords.holds w f t ↔ holds w (fun _ => t) (futureToFO f) := by
  induction hf with
  | atom p => intro t; exact Iff.rfl
  | bot => intro t; simp [LinearWords.holds, futureToFO, holds]
  | neg _ ih => intro t; exact not_congr (ih t)
  | conj _ _ ia ib => intro t; exact and_congr (ia t) (ib t)
  | @next a _ ih =>
    intro t
    simp only [LinearWords.holds, futureToFO, holds, holds_substVar]
    simp only [snoc, show (0 : Nat) < 1 by omega, show ¬ ((1 : Nat) < 1) by omega,
      show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega, show ¬ ((2 : Nat) < 2) by omega, ↓reduceDIte]
    constructor
    · intro h
      refine ⟨t + 1, ⟨by omega, ?_⟩, ?_⟩
      · rintro ⟨z, hz1, hz2⟩; omega
      · exact (ih (t + 1)).mp h
    · rintro ⟨j, ⟨htj, hNoMid⟩, hAj⟩
      have hjEq : j = t + 1 := Classical.byContradiction (fun hne => hNoMid ⟨t + 1, by omega, by omega⟩)
      subst hjEq
      exact (ih (t + 1)).mpr hAj
  | @untilCase a b _ _ ia ib =>
    intro t
    simp only [LinearWords.holds, futureToFO, holds, holds_substVar]
    simp only [snoc, show (0 : Nat) < 1 by omega, show ¬ ((1 : Nat) < 1) by omega,
      show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega, show ¬ ((2 : Nat) < 2) by omega, ↓reduceDIte]
    constructor
    · rintro ⟨j, htj, hbj, ha⟩
      refine ⟨j, by omega, (ib j).mp hbj, ?_⟩
      rintro ⟨z, hz1, hz2, hnaz⟩
      exact hnaz ((ia z).mp (ha z (by omega) hz2))
    · rintro ⟨j, htj, hbj, hNoBad⟩
      refine ⟨j, by omega, (ib j).mpr hbj, fun i hi1 hi2 => ?_⟩
      exact (ia i).mpr (Classical.byContradiction (fun hna => hNoBad ⟨i, by omega, hi2, hna⟩))

/-- Close an `FO 1` formula at position `0` (the unique minimal element of `ℕ`). -/
def closeAtZero (f : FO 1) : FO 0 :=
  .ex (.and (.not (.ex (.varLt ⟨1, by omega⟩ ⟨0, by omega⟩))) f)

theorem closeAtZero_propsBound {numAtoms : Nat} {f : FO 1} (hb : PropsBound numAtoms f) :
    PropsBound numAtoms (closeAtZero f) :=
  ⟨trivial, hb⟩

theorem closeAtZero_correct (w : Word) (f : FO 1) (env0 : Fin 0 → Nat) :
    holds w env0 (closeAtZero f) ↔ holds w (fun _ => 0) f := by
  simp only [closeAtZero, holds]
  constructor
  · rintro ⟨pos, hMin, hf⟩
    have hPos0 : pos = 0 := Classical.byContradiction (fun hne => hMin ⟨0, by simp [snoc]; omega⟩)
    subst hPos0
    have hEq : snoc env0 0 = (fun _ => 0) := by
      funext i; simp [snoc, show ¬ i.val < 0 by omega]
    rwa [hEq] at hf
  · intro hf
    refine ⟨0, fun ⟨z, hz⟩ => by simp [snoc] at hz, ?_⟩
    have hEq : snoc env0 0 = (fun _ => 0) := by
      funext i; simp [snoc, show ¬ i.val < 0 by omega]
    rwa [hEq]

end FO

/-! ### 4. Runs, Infinity Sets, and Aperiodic DMA (`ADMA m`) -/

/-- Run of a deterministic transition system `D` from `q0` on `w`:
    `runAt D q0 w 0 = q0`, `runAt D q0 w (k + 1) = D.step (runAt D q0 w k) (w k)`. -/
def runAt {m : Nat} (D : AperiodicDFA m) (q0 : Fin D.numStates) (w : Nat → Fin m) :
    Nat → Fin D.numStates
  | 0 => q0
  | k + 1 => D.step (runAt D q0 w k) (w k)

theorem runAt_succ_eq_runPrefix {m : Nat} (D : AperiodicDFA m) (q0 : Fin D.numStates)
    (w : Nat → Fin m) (k : Nat) :
    runAt D q0 w (k + 1) = D.runPrefix q0 w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change D.step (runAt D q0 w (k + 1)) (w (k + 1)) = D.step (D.runPrefix q0 w k) (w (k + 1))
    rw [ih]

theorem runAt_shift {m : Nat} (D : AperiodicDFA m) (q0 : Fin D.numStates)
    (w : Nat → Fin m) (t d : Nat) :
    runAt D q0 w (t + d) = runAt D (runAt D q0 w t) (fun i => w (t + i)) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ]
    change D.step (runAt D q0 w (t + d)) (w (t + d)) =
      D.step (runAt D (runAt D q0 w t) (fun i => w (t + i)) d) (w (t + d))
    rw [ih]

/-- Infinity set of a sequence `seq : Nat → Fin Q`. -/
noncomputable def infSet {Q : Nat} (seq : Nat → Fin Q) : Fin Q → Bool := by
  classical
  exact fun q => decide (∀ N : Nat, ∃ t, N ≤ t ∧ seq t = q)

theorem infSet_iff {Q : Nat} (seq : Nat → Fin Q) (q : Fin Q) :
    infSet seq q = true ↔ ∀ N : Nat, ∃ t, N ≤ t ∧ seq t = q := by
  classical
  unfold infSet; simp

theorem infSet_eventually {Q : Nat} (seq : Nat → Fin Q) :
    ∃ T : Nat, ∀ t, T ≤ t → infSet seq (seq t) = true := by
  classical
  -- For each `q` NOT in `infSet seq`, there is a bound `B q` after which `seq t ≠ q`.
  have hBound : ∀ q : Fin Q, ∃ B : Nat, infSet seq q = false → ∀ t, B ≤ t → seq t ≠ q := by
    intro q
    by_cases h : infSet seq q = true
    · exact ⟨0, fun hF => by rw [h] at hF; cases hF⟩
    · have hNot : ¬ ∀ N, ∃ t, N ≤ t ∧ seq t = q := fun hAll => h ((infSet_iff seq q).mpr hAll)
      have hEx : ∃ B, ∀ t, B ≤ t → seq t ≠ q := Classical.byContradiction (fun hno => hNot fun N =>
        Classical.byContradiction (fun hno2 => hno ⟨N, fun t ht hEq => hno2 ⟨t, ht, hEq⟩⟩))
      obtain ⟨B, hB⟩ := hEx
      exact ⟨B, fun _ => hB⟩
  refine ⟨maxOver 0 (fun q => Classical.choose (hBound q)) (List.finRange Q), fun t ht => ?_⟩
  cases h : infSet seq (seq t)
  · exfalso
    have hGe := le_maxOver 0 (fun q => Classical.choose (hBound q)) (List.finRange Q) (seq t) (List.mem_finRange _)
    exact Classical.choose_spec (hBound (seq t)) h t (Nat.le_trans hGe ht) rfl
  · rfl

theorem infSet_nonempty {Q : Nat} (seq : Nat → Fin Q) : ∃ q : Fin Q, infSet seq q = true := by
  obtain ⟨T, hT⟩ := infSet_eventually seq
  exact ⟨seq T, hT T (Nat.le_refl _)⟩

theorem infSet_tail_eq {Q : Nat} (seq : Nat → Fin Q) (k : Nat) :
    infSet (fun t => seq (t + k)) = infSet seq := by
  funext q
  apply Bool.eq_iff_iff.mpr
  simp only [infSet_iff]
  constructor
  · intro h N
    obtain ⟨t, ht, hEq⟩ := h N
    exact ⟨t + k, by omega, hEq⟩
  · intro h N
    obtain ⟨t, ht, hEq⟩ := h (N + k)
    refine ⟨t - k, by omega, ?_⟩
    simpa only [show t - k + k = t by omega] using hEq

theorem infSet_of_eventually_eq {Q : Nat} {s1 s2 : Nat → Fin Q} (T : Nat)
    (hEq : ∀ t, T ≤ t → s1 t = s2 t) : infSet s1 = infSet s2 := by
  funext q
  apply Bool.eq_iff_iff.mpr
  simp only [infSet_iff]
  constructor
  · intro h N
    obtain ⟨t, ht, htq⟩ := h (max N T)
    exact ⟨t, Nat.le_trans (Nat.le_max_left _ _) ht, (hEq t (Nat.le_trans (Nat.le_max_right _ _) ht)).symm.trans htq⟩
  · intro h N
    obtain ⟨t, ht, htq⟩ := h (max N T)
    exact ⟨t, Nat.le_trans (Nat.le_max_left _ _) ht, (hEq t (Nat.le_trans (Nat.le_max_right _ _) ht)).trans htq⟩

/-- Aperiodic Deterministic Muller Automaton over alphabet `Fin m`. -/
structure ADMA (m : Nat) where
  dfa : AperiodicDFA m
  q0 : Fin dfa.numStates
  accept : (Fin dfa.numStates → Bool) → Bool

def ADMA.accepts {m : Nat} (M : ADMA m) (w : Nat → Fin m) : Prop :=
  M.accept (infSet (runAt M.dfa M.q0 w)) = true

/-- Marked word encoding `w : Word` together with variable positions `env : Fin k → Nat`
    in atoms `numAtoms .. numAtoms + k - 1`. -/
def markedWord (numAtoms : Nat) (w : Word) {k : Nat} (env : Fin k → Nat) : Word :=
  fun t p =>
    if p < numAtoms then w t p
    else if h : p - numAtoms < k then t = env ⟨p - numAtoms, h⟩
    else False

noncomputable def markedLetters (numAtoms : Nat) (w : Word) {k : Nat} (env : Fin k → Nat) :
    Nat → Fin (2 ^ (numAtoms + k)) :=
  wordLetter (numAtoms + k) (markedWord numAtoms w env)

theorem bitOf_markedLetters_prop (numAtoms : Nat) (w : Word) {k : Nat} (env : Fin k → Nat)
    (t p : Nat) (hp : p < numAtoms) :
    bitOf (markedLetters numAtoms w env t).val p = true ↔ w t p := by
  unfold markedLetters
  rw [bitOf_wordLetter (numAtoms + k) _ t p (by omega)]
  simp [markedWord, hp]

theorem bitOf_markedLetters_var (numAtoms : Nat) (w : Word) {k : Nat} (env : Fin k → Nat)
    (t : Nat) (x : Fin k) :
    bitOf (markedLetters numAtoms w env t).val (numAtoms + x.val) = true ↔ t = env x := by
  unfold markedLetters
  rw [bitOf_wordLetter (numAtoms + k) _ t (numAtoms + x.val) (by omega)]
  have hNotLt : ¬ (numAtoms + x.val < numAtoms) := by omega
  have hSub : numAtoms + x.val - numAtoms = x.val := by omega
  simp [markedWord, hNotLt, hSub, x.isLt]

/-! ### 5. Closure of `ADMA` under `FO k` (Appendix A.1) -/

/-- Helper: 2-state monotone "eventually sees predicate `P`" ADMA (aperiodic with `N = 0`!). -/
private def eventuallyBitADMA (m : Nat) (P : Fin m → Bool) : ADMA m :=
  { dfa :=
      { numStates := 2
        numStates_pos := by omega
        step := fun q a => if q.val = 1 || P a then ⟨1, by omega⟩ else ⟨0, by omega⟩
        aperiodic := ⟨0, fun u _ q => by
          let step0 (q : Fin 2) (a : Fin m) : Fin 2 := if q.val = 1 || P a then ⟨1, by omega⟩ else ⟨0, by omega⟩
          let runU (x : Fin 2) : Fin 2 := u.foldl step0 x
          have hStep1 : ∀ (v : List (Fin m)), v.foldl step0 ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
            intro v; induction v with | nil => rfl | cons a r ih => simpa [step0] using ih
          have hCases : ∀ (x : Fin 2), x = ⟨0, by omega⟩ ∨ x = ⟨1, by omega⟩ := fun x => by
            have hx := x.isLt
            cases hv : x.val with
            | zero => left; exact Fin.ext hv
            | succ k => right; exact Fin.ext (show x.val = 1 by omega)
          rcases hCases (runU q) with h0 | h1
          · have hq0 : q = ⟨0, by omega⟩ := by
              rcases hCases q with rfl | rfl
              · rfl
              · have h1u : runU ⟨1, by omega⟩ = ⟨1, by omega⟩ := hStep1 u
                rw [h1u] at h0; cases h0
            change runU (runU q) = runU q
            rw [h0]
            exact (congrArg runU hq0.symm).trans h0
          · change runU (runU q) = runU q
            rw [h1]
            exact hStep1 u⟩ }
    q0 := ⟨0, by show 0 < 2; omega⟩
    accept := fun I => I ⟨1, by show 1 < 2; omega⟩ }

private theorem eventuallyBitADMA_accepts (m : Nat) (P : Fin m → Bool) (w : Nat → Fin m) :
    (eventuallyBitADMA m P).accepts w ↔ ∃ t : Nat, P (w t) = true := by
  let D := (eventuallyBitADMA m P).dfa
  let q0 : Fin D.numStates := ⟨0, by show 0 < 2; omega⟩
  let q1 : Fin D.numStates := ⟨1, by show 1 < 2; omega⟩
  have hStay1 : ∀ t d, runAt D q0 w t = q1 → runAt D q0 w (t + d) = q1 := by
    intro t d
    induction d with
    | zero => exact id
    | succ d ih =>
      intro h1
      rw [Nat.add_succ]
      change D.step (runAt D q0 w (t + d)) (w (t + d)) = q1
      rw [ih h1]; rfl
  have hHit : ∀ t, P (w t) = true → runAt D q0 w (t + 1) = q1 := by
    intro t hP
    change (if (runAt D q0 w t).val = 1 || P (w t) then q1 else q0) = q1
    simp [hP]
  have hZero : ∀ t, (∀ i, i < t → P (w i) = false) → runAt D q0 w t = q0 := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro hAll
      have hPrev := ih (fun i hi => hAll i (by omega))
      have hPt := hAll t (Nat.lt_succ_self t)
      change (if (runAt D q0 w t).val = 1 || P (w t) then q1 else q0) = q0
      rw [hPrev, hPt]; rfl
  simp only [ADMA.accepts, eventuallyBitADMA, infSet_iff]
  constructor
  · intro hInf
    exact Classical.byContradiction (fun hno => by
      have hAllF : ∀ i, P (w i) = false := fun i => by
        cases hP : P (w i)
        · rfl
        · exact (hno ⟨i, hP⟩).elim
      obtain ⟨t, _, ht1⟩ := hInf 0
      have hZ := hZero t (fun i _ => hAllF i)
      change runAt D q0 w t = q1 at ht1
      rw [hZ] at ht1
      have hVal : (0 : Nat) = 1 := congrArg Fin.val ht1
      omega)
  · rintro ⟨t0, hPt0⟩ N
    refine ⟨max N (t0 + 1), Nat.le_max_left _ _, ?_⟩
    have hEq : max N (t0 + 1) = (t0 + 1) + (max N (t0 + 1) - (t0 + 1)) := by omega
    rw [hEq]
    exact hStay1 (t0 + 1) _ (hHit t0 hPt0)

/-- 3-state monotone "sees `Px` strictly before `Py`" ADMA (aperiodic with `N = 0`!). -/
private def ltBitADMA (m : Nat) (Px Py : Fin m → Bool) : ADMA m :=
  let stepFn (q : Fin 3) (a : Fin m) : Fin 3 :=
    if q.val = 0 then
      if Py a then ⟨2, by omega⟩ else if Px a then ⟨1, by omega⟩ else ⟨0, by omega⟩
    else q
  { dfa :=
      { numStates := 3
        numStates_pos := by omega
        step := stepFn
        aperiodic := ⟨0, fun u _ q => by
          have hStay : ∀ (v : List (Fin m)) (x : Fin 3), x.val ≠ 0 → v.foldl stepFn x = x := by
            intro v x hx
            induction v with
            | nil => rfl
            | cons a r ih =>
              simp only [List.foldl_cons]
              have h1 : stepFn x a = x := by
                show (if x.val = 0 then _ else x) = x
                simp [hx]
              rw [h1]; exact ih
          by_cases h0 : (u.foldl stepFn q).val = 0
          · have hq0 : q = ⟨0, by omega⟩ := by
              by_cases hqv : q.val = 0
              · exact Fin.ext hqv
              · rw [hStay u q hqv] at h0; exact (hqv h0).elim
            have hr0 : u.foldl stepFn q = ⟨0, by omega⟩ := Fin.ext h0
            change u.foldl stepFn (u.foldl stepFn q) = u.foldl stepFn q
            rw [hr0]
            exact (congrArg (fun x => u.foldl stepFn x) hq0.symm).trans hr0
          · simp only [iter, hStay u _ h0]⟩ }
    q0 := ⟨0, by show 0 < 3; omega⟩
    accept := fun I => I ⟨1, by show 1 < 3; omega⟩ }

private theorem ltBitADMA_accepts (m : Nat) (Px Py : Fin m → Bool) (w : Nat → Fin m)
    (tx ty : Nat)
    (hx : ∀ t, Px (w t) = true ↔ t = tx)
    (hy : ∀ t, Py (w t) = true ↔ t = ty) :
    (ltBitADMA m Px Py).accepts w ↔ tx < ty := by
  let D := (ltBitADMA m Px Py).dfa
  let q0 : Fin D.numStates := ⟨0, by show 0 < 3; omega⟩
  let q1 : Fin D.numStates := ⟨1, by show 1 < 3; omega⟩
  let q2 : Fin D.numStates := ⟨2, by show 2 < 3; omega⟩
  have hStay : ∀ t d (q : Fin D.numStates), q.val ≠ 0 → runAt D q0 w t = q →
      runAt D q0 w (t + d) = q := by
    intro t d q hq
    induction d with
    | zero => exact id
    | succ d ih =>
      intro h1
      rw [Nat.add_succ]
      change D.step (runAt D q0 w (t + d)) (w (t + d)) = q
      rw [ih h1]
      change (if q.val = 0 then _ else q) = q
      simp [hq]
  have hStay0 : ∀ t, t ≤ min tx ty → runAt D q0 w t = q0 := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro hle
      have hPrev := ih (by omega)
      have hnx : Px (w t) = false := Bool.eq_false_iff.mpr (fun h => by have := (hx t).mp h; omega)
      have hny : Py (w t) = false := Bool.eq_false_iff.mpr (fun h => by have := (hy t).mp h; omega)
      change D.step (runAt D q0 w t) (w t) = q0
      rw [hPrev]
      change (if (0 : Nat) = 0 then if Py (w t) then q2 else if Px (w t) then q1 else q0 else q0) = q0
      rw [hny, hnx]; rfl
  simp only [ADMA.accepts, ltBitADMA, infSet_iff]
  by_cases hlt : tx < ty
  · have hAtTx : runAt D q0 w tx = q0 := hStay0 tx (by omega)
    have hHit1 : runAt D q0 w (tx + 1) = q1 := by
      have hpx : Px (w tx) = true := (hx tx).mpr rfl
      have hny : Py (w tx) = false := Bool.eq_false_iff.mpr (fun h => by have := (hy tx).mp h; omega)
      change D.step (runAt D q0 w tx) (w tx) = q1
      rw [hAtTx]
      change (if (0 : Nat) = 0 then if Py (w tx) then q2 else if Px (w tx) then q1 else q0 else q0) = q1
      rw [hny, hpx]; rfl
    simp only [hlt, iff_true]
    intro N
    refine ⟨max N (tx + 1), Nat.le_max_left _ _, ?_⟩
    rw [show max N (tx + 1) = (tx + 1) + (max N (tx + 1) - (tx + 1)) by omega]
    exact hStay (tx + 1) _ q1 (by show (1 : Nat) ≠ 0; omega) hHit1
  · have hAtTy : runAt D q0 w ty = q0 := hStay0 ty (by omega)
    have hHit2 : runAt D q0 w (ty + 1) = q2 := by
      have hpy : Py (w ty) = true := (hy ty).mpr rfl
      change D.step (runAt D q0 w ty) (w ty) = q2
      rw [hAtTy]
      change (if (0 : Nat) = 0 then if Py (w ty) then q2 else if Px (w ty) then q1 else q0 else q0) = q2
      rw [hpy]; rfl
    simp only [hlt, iff_false]
    intro hInf
    obtain ⟨t, ht, ht1⟩ := hInf (ty + 1)
    have h2 := hStay (ty + 1) (t - (ty + 1)) q2 (by show (2 : Nat) ≠ 0; omega) hHit2
    rw [show ty + 1 + (t - (ty + 1)) = t by omega] at h2
    change runAt D q0 w t = q1 at ht1
    rw [ht1] at h2
    have hVal : (1 : Nat) = 2 := congrArg Fin.val h2
    omega

/-- Complementation of `ADMA`. -/
def ADMA.neg {m : Nat} (M : ADMA m) : ADMA m :=
  { dfa := M.dfa, q0 := M.q0, accept := fun I => !(M.accept I) }

theorem ADMA.neg_accepts {m : Nat} (M : ADMA m) (w : Nat → Fin m) :
    M.neg.accepts w ↔ ¬ M.accepts w := by
  simp [ADMA.accepts, ADMA.neg]

/-- Product (conjunction) of two `ADMA`s. -/
def ADMA.and {m : Nat} (M1 M2 : ADMA m) : ADMA m :=
  let Q1 := M1.dfa.numStates
  let Q2 := M2.dfa.numStates
  let hQ2 : 0 < Q2 := M2.dfa.numStates_pos
  let stepFn (q : Fin (Q1 * Q2)) (a : Fin m) : Fin (Q1 * Q2) :=
    finProd (M1.dfa.step (finFst hQ2 q) a) (M2.dfa.step (finSnd hQ2 q) a)
  { dfa :=
      { numStates := Q1 * Q2
        numStates_pos := Nat.mul_pos M1.dfa.numStates_pos M2.dfa.numStates_pos
        step := stepFn
        aperiodic := by
          obtain ⟨N1, hAp1⟩ := M1.dfa.aperiodic
          obtain ⟨N2, hAp2⟩ := M2.dfa.aperiodic
          let N := max N1 N2
          have hFold : ∀ (u : List (Fin m)) (q1 : Fin Q1) (q2 : Fin Q2),
              u.foldl stepFn (finProd q1 q2) = finProd (u.foldl M1.dfa.step q1) (u.foldl M2.dfa.step q2) := by
            intro u
            induction u with
            | nil => intro _ _; rfl
            | cons a r ih =>
              intro q1 q2
              simp only [List.foldl_cons, stepFn, finFst_finProd, finSnd_finProd]
              exact ih _ _
          have hIter : ∀ (u : List (Fin m)) (k : Nat) (q1 : Fin Q1) (q2 : Fin Q2),
              iter (fun x => u.foldl stepFn x) k (finProd q1 q2) =
                finProd (iter (fun x => u.foldl M1.dfa.step x) k q1)
                        (iter (fun x => u.foldl M2.dfa.step x) k q2) := by
            intro u k
            induction k with
            | zero => intro _ _; rfl
            | succ k ih =>
              intro q1 q2
              change u.foldl stepFn (iter (fun x => u.foldl stepFn x) k (finProd q1 q2)) = _
              rw [ih, hFold]; rfl
          have hApGe : ∀ {Q : Nat} (f : Fin Q → Fin Q) (N0 : Nat),
              (∀ x, iter f (N0 + 2) x = iter f (N0 + 1) x) →
              ∀ k, N0 ≤ k → ∀ x, iter f (k + 2) x = iter f (k + 1) x := by
            intro Q f N0 h0 k hk
            induction k with
            | zero =>
              have hZ : N0 = 0 := by omega
              subst hZ; exact h0
            | succ k ih =>
              by_cases hEq : N0 = k + 1
              · subst hEq; exact h0
              · intro x
                change f (iter f (k + 2) x) = f (iter f (k + 1) x)
                rw [ih (by omega) x]
          refine ⟨N, fun u hu q => ?_⟩
          dsimp only
          have hEta : q = finProd (finFst hQ2 q) (finSnd hQ2 q) := (finProd_eta hQ2 q).symm
          rw [hEta, hIter, hIter]
          congr 1
          · exact hApGe (fun x => u.foldl M1.dfa.step x) N1 (hAp1 u hu) N (Nat.le_max_left _ _) _
          · exact hApGe (fun x => u.foldl M2.dfa.step x) N2 (hAp2 u hu) N (Nat.le_max_right _ _) _ }
    q0 := finProd M1.q0 M2.q0
    accept := fun I =>
      let proj1 : Fin Q1 → Bool := fun q1 => (List.finRange Q2).any (fun q2 => I (finProd q1 q2))
      let proj2 : Fin Q2 → Bool := fun q2 => (List.finRange Q1).any (fun q1 => I (finProd q1 q2))
      M1.accept proj1 && M2.accept proj2 }

theorem ADMA.and_accepts {m : Nat} (M1 M2 : ADMA m) (w : Nat → Fin m) :
    (M1.and M2).accepts w ↔ M1.accepts w ∧ M2.accepts w := by
  let hQ2 := M2.dfa.numStates_pos
  have hRun : ∀ t, runAt (M1.and M2).dfa (M1.and M2).q0 w t =
      finProd (runAt M1.dfa M1.q0 w t) (runAt M2.dfa M2.q0 w t) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change finProd (M1.dfa.step (finFst hQ2 (runAt (M1.and M2).dfa (M1.and M2).q0 w t)) (w t))
                     (M2.dfa.step (finSnd hQ2 (runAt (M1.and M2).dfa (M1.and M2).q0 w t)) (w t)) = _
      rw [ih, finFst_finProd, finSnd_finProd]; rfl
  have hProj1 : (fun q1 => (List.finRange M2.dfa.numStates).any
      (fun q2 => infSet (runAt (M1.and M2).dfa (M1.and M2).q0 w) (finProd q1 q2))) =
      infSet (runAt M1.dfa M1.q0 w) := by
    funext q1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_finRange, true_and, infSet_iff]
    constructor
    · rintro ⟨q2, hInf⟩ N
      obtain ⟨t, ht, hEq⟩ := (infSet_iff _ _).mp hInf N
      rw [hRun t] at hEq
      exact ⟨t, ht, by simpa using congrArg (finFst hQ2) hEq⟩
    · intro hInf1
      obtain ⟨T, hT⟩ := infSet_eventually (runAt (M1.and M2).dfa (M1.and M2).q0 w)
      obtain ⟨t, ht, hEq1⟩ := hInf1 T
      have hInfT := hT t ht
      rw [hRun t, hEq1] at hInfT
      exact ⟨runAt M2.dfa M2.q0 w t, hInfT⟩
  have hProj2 : (fun q2 => (List.finRange M1.dfa.numStates).any
      (fun q1 => infSet (runAt (M1.and M2).dfa (M1.and M2).q0 w) (finProd q1 q2))) =
      infSet (runAt M2.dfa M2.q0 w) := by
    funext q2
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_finRange, true_and, infSet_iff]
    constructor
    · rintro ⟨q1, hInf⟩ N
      obtain ⟨t, ht, hEq⟩ := (infSet_iff _ _).mp hInf N
      rw [hRun t] at hEq
      exact ⟨t, ht, by simpa using congrArg (finSnd hQ2) hEq⟩
    · intro hInf2
      obtain ⟨T, hT⟩ := infSet_eventually (runAt (M1.and M2).dfa (M1.and M2).q0 w)
      obtain ⟨t, ht, hEq2⟩ := hInf2 T
      have hInfT := hT t ht
      rw [hRun t, hEq2] at hInfT
      exact ⟨runAt M1.dfa M1.q0 w t, hInfT⟩
  change (M1.accept (fun q1 => (List.finRange M2.dfa.numStates).any
            (fun q2 => infSet (runAt (M1.and M2).dfa (M1.and M2).q0 w) (finProd q1 q2))) &&
          M2.accept (fun q2 => (List.finRange M1.dfa.numStates).any
            (fun q1 => infSet (runAt (M1.and M2).dfa (M1.and M2).q0 w) (finProd q1 q2)))) = true ↔
         M1.accept (infSet (runAt M1.dfa M1.q0 w)) = true ∧
         M2.accept (infSet (runAt M2.dfa M2.q0 w)) = true
  rw [Bool.and_eq_true, hProj1, hProj2]

/-! #### Existential Quantifier Closure `FO.ex` (Appendix A.1 `(h, L, p)` construction) -/

/-- Length of the longest `Nodup` prefix of `xs`. -/
def stablePrefixAux {α : Type} [DecidableEq α] (seen : List α) : List α → Nat
  | [] => 0
  | x :: rest => if x ∈ seen then 0 else 1 + stablePrefixAux (x :: seen) rest

def stablePrefix {α : Type} [DecidableEq α] (xs : List α) : Nat :=
  stablePrefixAux [] xs

theorem stablePrefixAux_le {α : Type} [DecidableEq α] (seen xs : List α) :
    stablePrefixAux seen xs ≤ xs.length := by
  induction xs generalizing seen with
  | nil => simp [stablePrefixAux]
  | cons a t ih =>
    unfold stablePrefixAux
    split
    · exact Nat.zero_le _
    · have := ih (a :: seen); simp only [List.length_cons]; omega

theorem stablePrefix_le {α : Type} [DecidableEq α] (xs : List α) :
    stablePrefix xs ≤ xs.length :=
  stablePrefixAux_le [] xs

theorem lt_stablePrefixAux_iff {α : Type} [DecidableEq α] (seen xs : List α) (j : Nat) :
    j < stablePrefixAux seen xs ↔
      j < xs.length ∧ (xs.take (j + 1)).Nodup ∧ ∀ x ∈ xs.take (j + 1), x ∉ seen := by
  induction xs generalizing seen j with
  | nil => simp [stablePrefixAux]
  | cons a t ih =>
    unfold stablePrefixAux
    by_cases ha : a ∈ seen
    · simp only [ha, ↓reduceIte, Nat.not_lt_zero, false_iff]
      rintro ⟨_, _, hDisj⟩
      exact hDisj a (by simp) ha
    · simp only [ha, ↓reduceIte]
      cases j with
      | zero =>
        simp only [List.length_cons, List.take_succ_cons, List.take_zero, List.mem_singleton, forall_eq]
        exact ⟨fun _ => ⟨Nat.zero_lt_succ _, nodup_singleton a, ha⟩, fun _ => by omega⟩
      | succ j' =>
        simp only [List.length_cons, List.take_succ_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp]
        have hLt1 : j' + 1 < 1 + stablePrefixAux (a :: seen) t ↔ j' < stablePrefixAux (a :: seen) t := by omega
        have hLt2 : j' + 1 < t.length + 1 ↔ j' < t.length := by omega
        rw [hLt1, hLt2, ih (a :: seen) j']
        constructor
        · rintro ⟨hj', hNd, hDisj⟩
          refine ⟨hj', ⟨fun haIn => hDisj a haIn List.mem_cons_self, hNd⟩, ha,
            fun x hx hxs => hDisj x hx (List.mem_cons_of_mem _ hxs)⟩
        · rintro ⟨hj', ⟨hna, hNd⟩, _, hDisj⟩
          refine ⟨hj', hNd, fun x hx hIn => ?_⟩
          rcases List.mem_cons.mp hIn with rfl | hxs
          · exact hna hx
          · exact hDisj x hx hxs

theorem lt_stablePrefix_iff {α : Type} [DecidableEq α] (xs : List α) (j : Nat) :
    j < stablePrefix xs ↔ j < xs.length ∧ (xs.take (j + 1)).Nodup := by
  rw [stablePrefix, lt_stablePrefixAux_iff]
  simp

theorem scan_getElem_of_lt_stablePrefix {α : Type} [DecidableEq α] (xs ys : List α) (j : Nat)
    (hj : j < stablePrefix xs) :
    ∃ hLen : j < (scan [] (xs ++ ys)).length,
      (scan [] (xs ++ ys))[j]'hLen = xs[j]'(Nat.lt_of_lt_of_le hj (stablePrefix_le xs)) := by
  obtain ⟨hjLen, hNd⟩ := (lt_stablePrefix_iff xs j).mp hj
  have hTakeLen : (xs.take (j + 1)).length = j + 1 := by simp [List.length_take]; omega
  have hSplit : xs = xs.take (j + 1) ++ xs.drop (j + 1) := (List.take_append_drop _ _).symm
  have hScanTake : scan [] (xs.take (j + 1)) = xs.take (j + 1) :=
    scan_eq_self_of_nodup [] (xs.take (j + 1)) hNd (fun _ _ h => by cases h)
  obtain ⟨suf, hSuf⟩ := scan_extends (xs.take (j + 1)) (xs.drop (j + 1) ++ ys)
  have hEq : scan [] (xs ++ ys) = xs.take (j + 1) ++ suf := by
    conv => lhs; rw [hSplit, List.append_assoc, scan_append, hScanTake]
    exact hSuf
  refine ⟨by rw [hEq, List.length_append, hTakeLen]; omega, ?_⟩
  simp only [hEq]
  rw [List.getElem_append_left (by omega), List.getElem_take]

/-- If `xs` has a duplicate in `xs.take (j + 1)` (i.e. `¬ (j < stablePrefix xs)`),
    then `scan [] (xs.take (j + 1))` has length `≤ j` (so `xs[j]` lands at index `< j`!). -/
theorem scan_length_le_of_not_nodup {α : Type} [DecidableEq α] (xs : List α) (hNotNd : ¬ xs.Nodup) :
    (scan [] xs).length < xs.length := by
  have hAux : ∀ (seen rest : List α), (¬ rest.Nodup ∨ ∃ a ∈ rest, a ∈ seen) →
      (scan seen rest).length < seen.length + rest.length := by
    intro seen rest
    induction rest generalizing seen with
    | nil => rintro (h | ⟨a, ha, _⟩); exact (h List.nodup_nil).elim; cases ha
    | cons a t ih =>
      intro h
      by_cases ha : a ∈ seen
      · simp only [scan, ha, ↓reduceIte]
        have := scan_length_le seen t
        simp only [List.length_cons]; omega
      · simp only [scan, ha, ↓reduceIte]
        have hSub : ¬ t.Nodup ∨ ∃ b ∈ t, b ∈ seen ++ [a] := by
          rcases h with hNot | ⟨b, hb, hbs⟩
          · rw [List.nodup_cons] at hNot
            by_cases hat : a ∈ t
            · exact Or.inr ⟨a, hat, List.mem_append_right _ List.mem_cons_self⟩
            · exact Or.inl (fun ht => hNot ⟨hat, ht⟩)
          · rcases List.mem_cons.mp hb with rfl | hbt
            · exact (ha hbs).elim
            · exact Or.inr ⟨b, hbt, List.mem_append_left _ hbs⟩
        have := ih (seen ++ [a]) hSub
        simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
        omega
  have := hAux [] xs (Or.inl hNotNd)
  simpa using this

/-- Adding bit `0` or bit `1` at position `num` to a letter in `Fin (2^num)`. -/
def addBit0 (num : Nat) (a : Fin (2 ^ num)) : Fin (2 ^ (num + 1)) :=
  ⟨a.val, by have := a.isLt; rw [Nat.pow_succ]; omega⟩

def addBit1 (num : Nat) (a : Fin (2 ^ num)) : Fin (2 ^ (num + 1)) :=
  ⟨a.val + 2 ^ num, by have := a.isLt; rw [Nat.pow_succ]; omega⟩

theorem markedLetters_snoc (numAtoms : Nat) (w : Word) {k : Nat} (env : Fin k → Nat)
    (pos t : Nat) :
    markedLetters numAtoms w (FO.snoc env pos) t =
      if t = pos then addBit1 (numAtoms + k) (markedLetters numAtoms w env t)
      else addBit0 (numAtoms + k) (markedLetters numAtoms w env t) := by
  classical
  have hSubWord : ∀ m, m ≤ numAtoms + k →
      wordLetter m (markedWord numAtoms w (FO.snoc env pos)) t =
      wordLetter m (markedWord numAtoms w env) t := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      apply Fin.ext
      unfold wordLetter
      dsimp only
      have hPrev := congrArg Fin.val (ih (by omega))
      have hBit : markedWord numAtoms w (FO.snoc env pos) t m ↔ markedWord numAtoms w env t m := by
        unfold markedWord
        by_cases hlt : m < numAtoms
        · simp [hlt]
        · have hSub : m - numAtoms < k := by omega
          have hSub1 : m - numAtoms < k + 1 := by omega
          simp only [hlt, ↓reduceIte, hSub, hSub1, ↓reduceDIte]
          have hSnoc : FO.snoc env pos ⟨m - numAtoms, hSub1⟩ = env ⟨m - numAtoms, hSub⟩ := by
            simp [FO.snoc, hSub]
          rw [hSnoc]
      rw [hPrev]
      by_cases hw : markedWord numAtoms w env t m
      · have hw' : markedWord numAtoms w (FO.snoc env pos) t m := hBit.mpr hw
        simp [hw, hw']
      · have hw' : ¬ markedWord numAtoms w (FO.snoc env pos) t m := fun h => hw (hBit.mp h)
        simp [hw, hw']
  apply Fin.ext
  unfold markedLetters
  have hStepW : (wordLetter (numAtoms + (k + 1)) (markedWord numAtoms w (FO.snoc env pos)) t).val =
      (wordLetter (numAtoms + k) (markedWord numAtoms w (FO.snoc env pos)) t).val +
      (if markedWord numAtoms w (FO.snoc env pos) t (numAtoms + k) then 1 else 0) * 2 ^ (numAtoms + k) := rfl
  rw [hStepW, congrArg Fin.val (hSubWord (numAtoms + k) (Nat.le_refl _))]
  have hLast : markedWord numAtoms w (FO.snoc env pos) t (numAtoms + k) ↔ t = pos := by
    unfold markedWord
    have h1 : ¬ (numAtoms + k < numAtoms) := by omega
    have h2 : numAtoms + k - numAtoms = k := by omega
    have h3 : numAtoms + k - numAtoms < k + 1 := by omega
    simp only [h1, ↓reduceIte, h3, ↓reduceDIte]
    have hSnoc : FO.snoc env pos ⟨numAtoms + k - numAtoms, h3⟩ = pos := by
      simp [FO.snoc, h2]
    rw [hSnoc]
  by_cases ht : t = pos
  · have hT : markedWord numAtoms w (FO.snoc env pos) t (numAtoms + k) := hLast.mpr ht
    rw [if_pos hT, if_pos ht]
    simp only [Nat.one_mul, addBit1]
  · have hF : ¬ markedWord numAtoms w (FO.snoc env pos) t (numAtoms + k) := fun h => ht (hLast.mp h)
    rw [if_neg hF, if_neg ht]
    simp only [Nat.zero_mul, Nat.add_zero, addBit0]

private def spawnList {num : Nat} (M : ADMA (2 ^ (num + 1))) :
    List (Fin (2 ^ num)) → Fin M.dfa.numStates → List (Fin M.dfa.numStates)
  | [], _ => []
  | a :: r, h =>
    ((r.map (addBit0 num)).foldl M.dfa.step (M.dfa.step h (addBit1 num a))) ::
      spawnList M r (M.dfa.step h (addBit0 num a))

/-- Existential projection of `ADMA (2^(num + 1))` to `ADMA (2^num)` (Appendix A.1 `(h, L, p)` construction). -/
def ADMA.existsBit (num : Nat) (M : ADMA (2 ^ (num + 1))) : ADMA (2 ^ num) :=
  let Q := M.dfa.numStates
  let hQ : 0 < Q := M.dfa.numStates_pos
  let NL := allNodupLists Q
  let hNL : 0 < NL.length := allNodupLists_pos Q
  let hP : 0 < Q + 1 := Nat.zero_lt_succ Q
  let hLP : 0 < NL.length * (Q + 1) := Nat.mul_pos hNL hP
  let numSt := Q * (NL.length * (Q + 1))
  let pack (h : Fin Q) (L : List (Fin Q)) (hL : L.Nodup) (p : Fin (Q + 1)) : Fin numSt :=
    finProd h (finProd (listIdxOf NL L ((mem_allNodupLists Q L).mpr hL)) p)
  let getH (st : Fin numSt) : Fin Q := finFst hLP st
  let getLIdx (st : Fin numSt) : Fin NL.length := finFst hP (finSnd hLP st)
  let getL (st : Fin numSt) : List (Fin Q) := NL[(getLIdx st).val]
  let getP (st : Fin numSt) : Fin (Q + 1) := finSnd hP (finSnd hLP st)
  let f0 (q : Fin Q) (a : Fin (2 ^ num)) : Fin Q := M.dfa.step q (addBit0 num a)
  let f1 (q : Fin Q) (a : Fin (2 ^ num)) : Fin Q := M.dfa.step q (addBit1 num a)
  let stepFn (st : Fin numSt) (a : Fin (2 ^ num)) : Fin numSt :=
    let h := getH st
    let L := getL st
    let h' := f0 h a
    let mapped := L.map (fun q => f0 q a)
    let L' := scan [] (mapped ++ [f1 h a])
    let hL' : L'.Nodup := scan_nodup [] _ List.nodup_nil
    let pVal := stablePrefix mapped
    have hpLt : pVal < Q + 1 := by
      have h1 : pVal ≤ mapped.length := stablePrefix_le mapped
      have h2 : mapped.length = L.length := by simp [mapped]
      have hLNd : L.Nodup := (mem_allNodupLists Q L).mp (List.getElem_mem (getLIdx st).isLt)
      have h3 : L.length ≤ Q := by
        have := nodup_length_le_of_subset hLNd (fun x _ => List.mem_finRange x)
        simpa [List.length_finRange] using this
      omega
    pack h' L' hL' ⟨pVal, hpLt⟩
  { dfa :=
      { numStates := numSt
        numStates_pos := Nat.mul_pos hQ hLP
        step := stepFn
        aperiodic := by
          obtain ⟨N, hApM⟩ := M.dfa.aperiodic
          have hStepH : ∀ st a, getH (stepFn st a) = f0 (getH st) a := fun st a => by
            simp only [stepFn, pack, getH, finFst_finProd]
          have hStepL : ∀ st a, getL (stepFn st a) = scan [] ((getL st).map (fun q => f0 q a) ++ [f1 (getH st) a]) := fun st a => by
            simp only [stepFn, pack, getL, getLIdx, finSnd_finProd, finFst_finProd, listIdxOf_getElem]
          have hStepP : ∀ st a, (getP (stepFn st a)).val = stablePrefix ((getL st).map (fun q => f0 q a)) := fun st a => by
            simp only [stepFn, pack, getP, finSnd_finProd]
          -- Block action on `(h, L)`!
          let run0 (u : List (Fin (2 ^ num))) (q : Fin Q) : Fin Q :=
            (u.map (addBit0 num)).foldl M.dfa.step q
          have hFoldH : ∀ (u : List (Fin (2 ^ num))) (st : Fin numSt),
              getH (u.foldl stepFn st) = run0 u (getH st) := by
            intro u
            induction u with
            | nil => intro _; rfl
            | cons a r ih =>
              intro st
              simp only [List.foldl_cons, ih, hStepH, run0, List.map_cons]; rfl
          have hFoldL : ∀ (u : List (Fin (2 ^ num))) (st : Fin numSt),
              getL (u.foldl stepFn st) = scan [] ((getL st).map (run0 u) ++ spawnList M u (getH st)) := by
            intro u
            induction u with
            | nil =>
              intro st
              simp only [List.foldl_nil, spawnList, List.append_nil]
              have hId : (getL st).map (run0 []) = getL st := List.map_id _
              rw [hId]
              have hNd : (getL st).Nodup := (mem_allNodupLists Q _).mp (List.getElem_mem (getLIdx st).isLt)
              exact (scan_eq_self_of_nodup [] _ hNd (fun _ _ h => by cases h)).symm
            | cons a r ih =>
              intro st
              simp only [List.foldl_cons, ih, hStepL, hStepH, spawnList]
              rw [scan_map_comm, List.map_append, List.map_singleton, List.append_assoc]
              congr 2
              rw [List.map_map]
              apply List.map_congr_left
              intro q _; rfl
          -- Block action on `p` depends ONLY on `getH st` and `getL st` when `u ≠ []`!
          have hFoldP_eq : ∀ (u : List (Fin (2 ^ num))), u ≠ [] → ∀ (st1 st2 : Fin numSt),
              getH st1 = getH st2 → getL st1 = getL st2 →
              u.foldl stepFn st1 = u.foldl stepFn st2 := by
            intro u hu
            cases u with
            | nil => exact (hu rfl).elim
            | cons a r =>
              intro st1 st2 hH hL
              have hStepEq : stepFn st1 a = stepFn st2 a := by
                simp only [stepFn, hH, hL]
              simp only [List.foldl_cons, hStepEq]
          -- Now prove aperiodicity with bound `2 * N + 4`!
          refine ⟨2 * N + 4, fun u hu st => ?_⟩
          let runU (x : Fin numSt) := u.foldl stepFn x
          have hRun0Ap : ∀ q, iter (run0 u) (N + 2) q = iter (run0 u) (N + 1) q := fun q =>
            hApM (u.map (addBit0 num)) (by simp [hu]) q
          have hRun0Ge : ∀ k, N + 1 ≤ k → ∀ q, iter (run0 u) (k + 1) q = iter (run0 u) k q := by
            intro k hk
            induction k with
            | zero => omega
            | succ k ih =>
              by_cases hEq : k = N
              · subst hEq; exact hRun0Ap
              · intro q
                change run0 u (iter (run0 u) (k + 1) q) = run0 u (iter (run0 u) k q)
                rw [ih (by omega) q]
          have hIterH : ∀ k, getH (iter runU k st) = iter (run0 u) k (getH st) := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih =>
              change getH (u.foldl stepFn (iter runU k st)) = run0 u (iter (run0 u) k (getH st))
              rw [hFoldH, ih]
          -- From step `N + 1` onward, `getH` is constant (`hStar`)!
          let hStar := iter (run0 u) (N + 1) (getH st)
          have hHConst : ∀ k, N + 1 ≤ k → getH (iter runU k st) = hStar := by
            intro k hk
            rw [hIterH k]
            induction k with
            | zero => omega
            | succ k ih =>
              by_cases hEq : k = N
              · subst hEq; rfl
              · rw [hRun0Ge k (by omega), ih (by omega)]
          -- Therefore from step `N + 1` onward, `getL` iterates `stepL L := scan [] (L.map (run0 u) ++ spawnList u hStar)`!
          let B := spawnList M u hStar
          let stepL (L : List (Fin Q)) := scan [] (L.map (run0 u) ++ B)
          have hIterL : ∀ d, getL (iter runU (N + 1 + d) st) = iter stepL d (getL (iter runU (N + 1) st)) := by
            intro d
            induction d with
            | zero => rfl
            | succ d ih =>
              rw [show N + 1 + (d + 1) = (N + 1 + d) + 1 by omega]
              change getL (u.foldl stepFn (iter runU (N + 1 + d) st)) = stepL (iter stepL d _)
              rw [hFoldL, hHConst (N + 1 + d) (by omega), ih]
          -- By `scan_iter_aperiodic`, at `d = N + 3` vs `d = N + 2`, `getL` stabilizes!
          have hLStable : getL (iter runU (2 * N + 4) st) = getL (iter runU (2 * N + 3) st) := by
            rw [show 2 * N + 4 = N + 1 + (N + 3) by omega, show 2 * N + 3 = N + 1 + (N + 2) by omega]
            rw [hIterL (N + 3), hIterL (N + 2)]
            exact scan_iter_aperiodic (run0 u) B N hRun0Ap _
          have hHStable : getH (iter runU (2 * N + 4) st) = getH (iter runU (2 * N + 3) st) := by
            rw [hHConst (2 * N + 4) (by omega), hHConst (2 * N + 3) (by omega)]
          -- One more step (`2 * N + 5` vs `2 * N + 4`, wait: goal is `(2*N+4)+2` vs `(2*N+4)+1`!):
          have hSt54 : iter runU (2 * N + 5) st = iter runU (2 * N + 4) st := by
            change u.foldl stepFn (iter runU (2 * N + 4) st) = u.foldl stepFn (iter runU (2 * N + 3) st)
            exact hFoldP_eq u hu _ _ hHStable hLStable
          -- Apply `runU` once more to both sides!
          change runU (iter runU (2 * N + 5) st) = runU (iter runU (2 * N + 4) st)
          rw [hSt54] }
    q0 := pack M.q0 [] List.nodup_nil ⟨0, hP⟩
    accept := fun I =>
      (List.finRange Q).any fun j =>
        let allKeep := (List.finRange numSt).all fun st =>
          !I st || (decide (j.val < (getP st).val) && decide (j.val < (getL st).length))
        let projI : Fin Q → Bool := fun q =>
          (List.finRange numSt).any fun st =>
            I st && (if hlt : j.val < (getL st).length then decide ((getL st)[j.val]'hlt = q) else false)
        allKeep && M.accept projI }

theorem ADMA.existsBit_accepts (num : Nat) (M : ADMA (2 ^ (num + 1))) (w : Nat → Fin (2 ^ num)) :
    (ADMA.existsBit num M).accepts w ↔
      ∃ pos : Nat, M.accepts (fun t => if t = pos then addBit1 num (w t) else addBit0 num (w t)) := by
  classical
  let Q := M.dfa.numStates
  let NL := allNodupLists Q
  let hNL : 0 < NL.length := allNodupLists_pos Q
  let hP : 0 < Q + 1 := Nat.zero_lt_succ Q
  let hLP : 0 < NL.length * (Q + 1) := Nat.mul_pos hNL hP
  let numSt := Q * (NL.length * (Q + 1))
  let getH (st : Fin numSt) : Fin Q := finFst hLP st
  let getLIdx (st : Fin numSt) : Fin NL.length := finFst hP (finSnd hLP st)
  let getL (st : Fin numSt) : List (Fin Q) := NL[(getLIdx st).val]
  let getP (st : Fin numSt) : Fin (Q + 1) := finSnd hP (finSnd hLP st)
  let f0 (q : Fin Q) (a : Fin (2 ^ num)) : Fin Q := M.dfa.step q (addBit0 num a)
  let f1 (q : Fin Q) (a : Fin (2 ^ num)) : Fin Q := M.dfa.step q (addBit1 num a)
  let E := ADMA.existsBit num M
  let seq (t : Nat) : Fin numSt := runAt E.dfa E.q0 w t
  let wPos (pos : Nat) (t : Nat) : Fin (2 ^ (num + 1)) :=
    if t = pos then addBit1 num (w t) else addBit0 num (w t)
  let runPos (pos : Nat) (t : Nat) : Fin Q := runAt M.dfa M.q0 (wPos pos) t
  -- Basic step equations for `seq`:
  have hSeqH0 : getH (seq 0) = M.q0 := by
    dsimp only [seq, runAt, E, ADMA.existsBit, getH]
    exact finFst_finProd _ _ _
  have hSeqL0 : getL (seq 0) = [] := by
    have hIdx : getLIdx (seq 0) = listIdxOf NL [] ((mem_allNodupLists Q []).mpr List.nodup_nil) := by
      dsimp only [seq, runAt, E, ADMA.existsBit, getLIdx, NL, Q]
      rw [finSnd_finProd, finFst_finProd]
    exact (congrArg (fun i : Fin NL.length => NL[i.val]) hIdx).trans (listIdxOf_getElem _ _ _)
  have hSeqH_step : ∀ t, getH (seq (t + 1)) = f0 (getH (seq t)) (w t) := fun t => by
    dsimp only [seq, runAt, E, ADMA.existsBit, getH, f0]
    exact finFst_finProd _ _ _
  have hSeqL_step : ∀ t, getL (seq (t + 1)) = scan [] ((getL (seq t)).map (fun q => f0 q (w t)) ++ [f1 (getH (seq t)) (w t)]) := fun t => by
    have hIdx : getLIdx (seq (t + 1)) =
        listIdxOf NL (scan [] ((getL (seq t)).map (fun q => f0 q (w t)) ++ [f1 (getH (seq t)) (w t)]))
          ((mem_allNodupLists Q _).mpr (scan_nodup [] _ List.nodup_nil)) := by
      dsimp only [seq, runAt, E, ADMA.existsBit, getLIdx, getL, getH, f0, f1, NL, Q]
      rw [finSnd_finProd, finFst_finProd]
    exact (congrArg (fun i : Fin NL.length => NL[i.val]) hIdx).trans (listIdxOf_getElem _ _ _)
  have hSeqP_step : ∀ t, (getP (seq (t + 1))).val = stablePrefix ((getL (seq t)).map (fun q => f0 q (w t))) := fun t => by
    dsimp only [seq, runAt, E, ADMA.existsBit, getP, getL, getLIdx, f0, NL, Q]
    rw [finSnd_finProd, finSnd_finProd]
  -- Background `getH (seq t)` agrees with `runPos pos t` for all `t ≤ pos`!
  have hBgMatch : ∀ pos t, t ≤ pos → getH (seq t) = runPos pos t := by
    intro pos t
    induction t with
    | zero => intro _; exact hSeqH0
    | succ t ih =>
      intro hle
      rw [hSeqH_step t, ih (by omega)]
      simp only [runPos, runAt, wPos, show ¬ (t = pos) by omega, ↓reduceIte, f0]
  -- Spawn at `pos`: `f1 (getH (seq pos)) (w pos) = runPos pos (pos + 1)`!
  have hSpawnMatch : ∀ pos, f1 (getH (seq pos)) (w pos) = runPos pos (pos + 1) := by
    intro pos
    rw [hBgMatch pos pos (Nat.le_refl _)]
    simp only [runPos, runAt, wPos, ↓reduceIte, f1]
  -- After `pos`, `runPos pos` evolves by `f0`:
  have hRunPosAfter : ∀ pos t, pos < t → runPos pos (t + 1) = f0 (runPos pos t) (w t) := by
    intro pos t hlt
    simp only [runPos, runAt, wPos, show ¬ (t = pos) by omega, ↓reduceIte, f0]
  -- Key invariant: `getL (seq t) = scan [] ((List.range t).map (fun pos => runPos pos t))`!
  have hLInvariant : ∀ t, getL (seq t) = scan [] ((List.range t).map (fun pos => runPos pos t)) := by
    intro t
    induction t with
    | zero => exact hSeqL0
    | succ t ih =>
      rw [hSeqL_step t, ih, scan_map_comm, List.range_succ, List.map_append, List.map_singleton, hSpawnMatch t]
      congr 2
      rw [List.map_map]
      apply List.map_congr_left
      intro pos hpos
      have hlt : pos < t := List.mem_range.mp hpos
      exact (hRunPosAfter pos t hlt).symm
  -- Helper: every element of `getL (seq t)` comes from some `pos < t`!
  have hLMemPos : ∀ t q, q ∈ getL (seq t) → ∃ pos, pos < t ∧ runPos pos t = q := by
    intro t q hq
    rw [hLInvariant t, mem_scan_iff] at hq
    rcases hq with hNil | hMap
    · cases hNil
    · obtain ⟨pos, hpos, hEq⟩ := List.mem_map.mp hMap
      exact ⟨pos, List.mem_range.mp hpos, hEq⟩
  -- Unfold acceptance of `E` WITHOUT unfolding `seq`!
  change ((List.finRange Q).any fun j =>
      ((List.finRange numSt).all fun st =>
        !(infSet seq st) || (decide (j.val < (getP st).val) && decide (j.val < (getL st).length))) &&
      M.accept (fun q =>
        (List.finRange numSt).any fun st =>
          infSet seq st && (if hlt : j.val < (getL st).length then decide ((getL st)[j.val]'hlt = q) else false))) = true ↔
    ∃ pos : Nat, M.accepts (wPos pos)
  simp only [List.any_eq_true, List.mem_finRange, true_and, true_imp_iff,
    Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · -- Soundness (`E.accepts w → ∃ pos, M.accepts (wPos pos)`)
    rintro ⟨j, hAllKeep, hAccProj⟩
    obtain ⟨T, hT⟩ := infSet_eventually seq
    have hKeepFromT : ∀ t, T ≤ t →
        j.val < (getP (seq t)).val ∧ j.val < (getL (seq t)).length := by
      intro t ht
      have hInfT := hT t ht
      have hK := hAllKeep (seq t)
      rcases hK with hF | ⟨h1, h2⟩
      · rw [hInfT] at hF; cases hF
      · exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
    -- At time `T`, `qT := (getL (seq T))[j]` comes from some `pos < T`!
    have hjLenT : j.val < (getL (seq T)).length := (hKeepFromT T (Nat.le_refl _)).2
    obtain ⟨pos, hPosLt, hPosEqT⟩ := hLMemPos T _ (List.getElem_mem hjLenT)
    -- Prove by induction on `d` that `(getL (seq (T + d)))[j] = runPos pos (T + d)`!
    have hTrack : ∀ d, (getL (seq (T + d)))[j.val]'(hKeepFromT (T + d) (by omega)).2 =
        runPos pos (T + d) := by
      intro d
      induction d with
      | zero => exact hPosEqT.symm
      | succ d ih =>
        have hPNext : j.val < stablePrefix ((getL (seq (T + d))).map (fun q => f0 q (w (T + d)))) := by
          rw [← hSeqP_step (T + d)]
          exact (hKeepFromT (T + d + 1) (by omega)).1
        obtain ⟨hLen', hGet'⟩ := scan_getElem_of_lt_stablePrefix
          ((getL (seq (T + d))).map (fun q => f0 q (w (T + d)))) [f1 (getH (seq (T + d))) (w (T + d))] j.val hPNext
        have hEqL : getL (seq (T + d + 1)) =
            scan [] ((getL (seq (T + d))).map (fun q => f0 q (w (T + d))) ++ [f1 (getH (seq (T + d))) (w (T + d))]) :=
          hSeqL_step (T + d)
        have h1 : (getL (seq (T + d + 1)))[j.val]'(hKeepFromT (T + d + 1) (by omega)).2 =
            f0 ((getL (seq (T + d)))[j.val]'(hKeepFromT (T + d) (by omega)).2) (w (T + d)) := by
          simpa only [hEqL, List.getElem_map] using hGet'
        change (getL (seq (T + d + 1)))[j.val]'(hKeepFromT (T + d + 1) (by omega)).2 = runPos pos (T + d + 1)
        rw [h1, ih, hRunPosAfter pos (T + d) (by omega)]
    -- Show the projected infinity set equals `infSet (runPos pos)`!
    have hProjEq : (fun q => (List.finRange numSt).any fun st =>
        infSet seq st && (if hlt : j.val < (getL st).length then decide ((getL st)[j.val]'hlt = q) else false)) =
        infSet (runPos pos) := by
      funext q
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, infSet_iff]
      constructor
      · rintro ⟨st, hInfSt, hEqSt⟩ N
        split at hEqSt
        · rename_i hlt
          have hqEq : (getL st)[j.val]'hlt = q := of_decide_eq_true hEqSt
          obtain ⟨t, ht, hStEq⟩ := hInfSt (max N T)
          have htT : T ≤ t := Nat.le_trans (Nat.le_max_right _ _) ht
          have htN : N ≤ t := Nat.le_trans (Nat.le_max_left _ _) ht
          refine ⟨t, htN, ?_⟩
          have hTr := hTrack (t - T)
          simp only [show T + (t - T) = t by omega] at hTr
          rw [← hTr]
          simpa only [hStEq] using hqEq
        · cases hEqSt
      · intro hInfQ
        obtain ⟨t, ht, htq⟩ := hInfQ T
        refine ⟨seq t, (infSet_iff seq _).mp (hT t ht), ?_⟩
        have hlt := (hKeepFromT t ht).2
        simp only [hlt, ↓reduceDIte, decide_eq_true_eq]
        have hTr := hTrack (t - T)
        simp only [show T + (t - T) = t by omega] at hTr
        exact hTr.trans htq
    refine ⟨pos, ?_⟩
    change M.accept (infSet (runPos pos)) = true
    rwa [← hProjEq]
  · -- Completeness (`(∃ pos, M.accepts (wPos pos)) → E.accepts w`)
    rintro ⟨pos0, hAcc0⟩
    -- Take the LEAST `pos` such that `M.accepts (wPos pos)`!
    have hMinPos : ∃ pos, M.accepts (wPos pos) ∧ ∀ p', p' < pos → ¬ M.accepts (wPos p') := by
      induction pos0 using Nat.strongRecOn with
      | ind p ih =>
        by_cases hPrev : ∃ p', p' < p ∧ M.accepts (wPos p')
        · obtain ⟨p', hp', hAcc'⟩ := hPrev
          exact ih p' hp' hAcc'
        · exact ⟨p, hAcc0, fun p' hp' hAcc' => hPrev ⟨p', hp', hAcc'⟩⟩
    obtain ⟨pos, hAccPos, hMinPos⟩ := hMinPos
    -- For every `t ≥ pos + 1`, `runPos pos t` is in `getL (seq t)`!
    have hInL : ∀ t, pos < t → runPos pos t ∈ getL (seq t) := by
      intro t hlt
      rw [hLInvariant t, mem_scan_iff]
      exact Or.inr (List.mem_map.mpr ⟨pos, List.mem_range.mpr hlt, rfl⟩)
    -- Define `idx t` = index of `runPos pos t` in `getL (seq t)` (for `t > pos`).
    let idx (t : Nat) (hlt : pos < t) : Nat :=
      (listIdxOf (getL (seq t)) (runPos pos t) (hInL t hlt)).val
    have hIdxLt : ∀ t (hlt : pos < t), idx t hlt < (getL (seq t)).length := fun t hlt =>
      (listIdxOf _ _ _).isLt
    have hIdxGet : ∀ t (hlt : pos < t), (getL (seq t))[idx t hlt]'(hIdxLt t hlt) = runPos pos t :=
      fun t hlt => listIdxOf_getElem _ _ _
    -- Crucially: `idx` is NONINCREASING for `t > pos`!
    have hIdxNonInc : ∀ t (hlt : pos < t), idx (t + 1) (by omega) ≤ idx t hlt := by
      intro t hlt
      have hRank := nextOrder_rank_nonincreasing (fun q => f0 q (w t)) (getL (seq t)) [f1 (getH (seq t)) (w t)]
        (List.getElem?_eq_getElem (hIdxLt t hlt))
      obtain ⟨nextR, hLe, hNextAt⟩ := hRank
      have hEqL : nextOrder (fun q => f0 q (w t)) (getL (seq t)) [f1 (getH (seq t)) (w t)] = getL (seq (t + 1)) :=
        (hSeqL_step t).symm
      rw [hEqL, hIdxGet t hlt, ← hRunPosAfter pos t hlt] at hNextAt
      obtain ⟨hNextLt, hNextGet⟩ := List.getElem?_eq_some_iff.mp hNextAt
      have hNd : (getL (seq (t + 1))).Nodup := (mem_allNodupLists Q _).mp (List.getElem_mem (getLIdx (seq (t + 1))).isLt)
      have hIdxEq : nextR = idx (t + 1) (by omega) :=
        (listIdxOf_eq_of_getElem hNd hNextLt (hInL (t + 1) (by omega)) hNextGet).symm
      omega
    -- Moreover, `runPos pos t` NEVER merges with an earlier `p' < pos`!
    have hNoEarlierMerge : ∀ t (hlt : pos < t) (p' : Nat), p' < pos → runPos p' t ≠ runPos pos t := by
      intro t hlt p' hp' hEq
      -- If equal at `t > pos > p'`, they evolve identically by `f0` for all `d ≥ 0`!
      have hAllAfter : ∀ d, runPos p' (t + d) = runPos pos (t + d) := by
        intro d
        induction d with
        | zero => exact hEq
        | succ d ih =>
          rw [Nat.add_succ, hRunPosAfter p' (t + d) (by omega), hRunPosAfter pos (t + d) (by omega), ih]
      have hInfEq : infSet (runPos p') = infSet (runPos pos) :=
        infSet_of_eventually_eq t (fun u hu => by
          have := hAllAfter (u - t); simpa only [show t + (u - t) = u by omega] using this)
      apply hMinPos p' hp'
      change M.accept (infSet (runPos p')) = true
      rw [hInfEq]; exact hAccPos
    -- Since `idx t` is nonincreasing on `ℕ`, it attains a minimum value `jVal` at some `T0 > pos`!
    have hMinIdx : ∃ T0, ∃ hT0 : pos < T0, ∀ t (hlt : pos < t), T0 ≤ t → idx t hlt = idx T0 hT0 := by
      have hGen : ∀ k, (∃ t, ∃ hlt : pos < t, idx t hlt = k) →
          ∃ m, (∃ t, ∃ hlt : pos < t, idx t hlt = m) ∧
            ∀ m', m' < m → ¬ ∃ t, ∃ hlt : pos < t, idx t hlt = m' := by
        intro k
        induction k using Nat.strongRecOn with
        | ind m ih =>
          intro hExM
          by_cases hSm : ∃ m', m' < m ∧ ∃ t, ∃ hlt : pos < t, idx t hlt = m'
          · obtain ⟨m', hm', hEx'⟩ := hSm
            exact ih m' hm' hEx'
          · exact ⟨m, hExM, fun m' hm' hEx' => hSm ⟨m', hm', hEx'⟩⟩
      have hExMin := hGen (idx (pos + 1) (by omega)) ⟨pos + 1, by omega, rfl⟩
      obtain ⟨m, ⟨T0, hT0, hIdxT0⟩, hMin⟩ := hExMin
      refine ⟨T0, hT0, fun t hlt hT0Le => ?_⟩
      have hLe : idx t hlt ≤ m := by
        rw [← hIdxT0]
        have hMono : ∀ d, idx (T0 + d) (by omega) ≤ idx T0 hT0 := by
          intro d
          induction d with
          | zero => exact Nat.le_refl _
          | succ d ih => exact Nat.le_trans (hIdxNonInc (T0 + d) (by omega)) ih
        have := hMono (t - T0)
        simpa only [show T0 + (t - T0) = t by omega] using this
      by_cases hltM : idx t hlt < m
      · exact (hMin (idx t hlt) hltM ⟨t, hlt, rfl⟩).elim
      · omega
    obtain ⟨T0, hT0Pos, hIdxConst⟩ := hMinIdx
    let jVal := idx T0 hT0Pos
    have hjLtQ : jVal < Q := by
      have h1 := hIdxLt T0 hT0Pos
      have hNd : (getL (seq T0)).Nodup := (mem_allNodupLists Q _).mp (List.getElem_mem (getLIdx (seq T0)).isLt)
      have h2 : (getL (seq T0)).length ≤ Q := by
        have := nodup_length_le_of_subset hNd (fun x _ => List.mem_finRange x)
        simpa [List.length_finRange] using this
      omega
    -- Crucial step: for ALL `t ≥ T0`, `jVal < (getP (seq (t + 1))).val`!
    -- Proof: if `¬ jVal < stablePrefix ((getL (seq t)).map (f0 · (w t)))`, then `((getL (seq t)).map (f0 · (w t))).take (jVal + 1)`
    -- is NOT `Nodup`, so `scan []` of that prefix has length `≤ jVal`, forcing `f0 (runPos pos t) (w t)` to land at index `< jVal`!
    have hPStable : ∀ t, T0 ≤ t → jVal < (getP (seq (t + 1))).val := by
      intro t ht
      rw [hSeqP_step t]
      let mapped := (getL (seq t)).map (fun q => f0 q (w t))
      have hjt : idx t (by omega) = jVal := hIdxConst t (by omega) ht
      have hjLen : jVal < mapped.length := by simp only [mapped, List.length_map, ← hjt]; exact hIdxLt t (by omega)
      rw [lt_stablePrefix_iff]
      refine ⟨hjLen, Classical.byContradiction (fun hNotNd => ?_)⟩
      have hScanLt : (scan [] (mapped.take (jVal + 1))).length < (mapped.take (jVal + 1)).length :=
        scan_length_le_of_not_nodup _ hNotNd
      have hTakeLen : (mapped.take (jVal + 1)).length = jVal + 1 := by simp [List.length_take]; omega
      have hInTake : runPos pos (t + 1) ∈ mapped.take (jVal + 1) := by
        have hEq : (mapped.take (jVal + 1))[jVal]'(by omega) = runPos pos (t + 1) := by
          rw [List.getElem_take]
          simp only [mapped, List.getElem_map]
          have hGetJ : (getL (seq t))[jVal]'(by rw [← hjt]; exact hIdxLt t (by omega)) = runPos pos t := by
            have h := hIdxGet t (by omega)
            simpa only [hjt] using h
          rw [hGetJ, hRunPosAfter pos t (by omega)]
        rw [← hEq]; exact List.getElem_mem _
      have hInScan : runPos pos (t + 1) ∈ scan [] (mapped.take (jVal + 1)) :=
        (mem_scan_iff [] _).mpr (Or.inr hInTake)
      obtain ⟨r, hrLt, hrEq⟩ := List.getElem_of_mem hInScan
      obtain ⟨suf, hSuf⟩ := scan_extends (scan [] (mapped.take (jVal + 1))) (mapped.drop (jVal + 1) ++ [f1 (getH (seq t)) (w t)])
      have hLNext : getL (seq (t + 1)) = scan [] (mapped.take (jVal + 1)) ++ suf := by
        rw [hSeqL_step t]
        have hSplitM : (getL (seq t)).map (fun q => f0 q (w t)) ++ [f1 (getH (seq t)) (w t)] =
            mapped.take (jVal + 1) ++ (mapped.drop (jVal + 1) ++ [f1 (getH (seq t)) (w t)]) := by
          rw [← List.append_assoc, List.take_append_drop]
        rw [hSplitM, scan_append]; exact hSuf
      have hrLtNext : r < (getL (seq (t + 1))).length := by rw [hLNext, List.length_append]; omega
      have hrEqNext : (getL (seq (t + 1)))[r]'hrLtNext = runPos pos (t + 1) := by
        simp only [hLNext, List.getElem_append_left hrLt, hrEq]
      have hNdNext : (getL (seq (t + 1))).Nodup := (mem_allNodupLists Q _).mp (List.getElem_mem (getLIdx (seq (t + 1))).isLt)
      have hrEqIdx : r = idx (t + 1) (by omega) :=
        (listIdxOf_eq_of_getElem hNdNext hrLtNext (hInL (t + 1) (by omega)) hrEqNext).symm
      have hNextJ : idx (t + 1) (by omega) = jVal := hIdxConst (t + 1) (by omega) (by omega)
      omega
    -- Witness `j := ⟨jVal, hjLtQ⟩`!
    refine ⟨⟨jVal, hjLtQ⟩, ?_, ?_⟩
    · intro st
      by_cases hInf : infSet seq st = true
      · right
        obtain ⟨t, ht, hStEq⟩ := (infSet_iff seq st).mp hInf (T0 + 1)
        have hP := hPStable (t - 1) (by omega)
        rw [show t - 1 + 1 = t by omega, hStEq] at hP
        have hL : jVal < (getL st).length := by
          have h1 := hIdxLt t (by omega)
          rw [hIdxConst t (by omega) (by omega), hStEq] at h1
          exact h1
        exact ⟨decide_eq_true hP, decide_eq_true hL⟩
      · left; cases h : infSet seq st <;> simp_all
    · -- Projected infinity set equals `infSet (runPos pos)`!
      have hProjEq : (fun q => (List.finRange numSt).any fun st =>
          infSet seq st && (if hlt : jVal < (getL st).length then decide ((getL st)[jVal]'hlt = q) else false)) =
          infSet (runPos pos) := by
        funext q
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, infSet_iff]
        constructor
        · rintro ⟨st, hInfSt, hEqSt⟩ N
          split at hEqSt
          · rename_i hlt
            have hqEq : (getL st)[jVal]'hlt = q := of_decide_eq_true hEqSt
            obtain ⟨t, ht, hStEq⟩ := hInfSt (max N T0)
            have htT0 : T0 ≤ t := Nat.le_trans (Nat.le_max_right _ _) ht
            refine ⟨t, Nat.le_trans (Nat.le_max_left _ _) ht, ?_⟩
            have h1 := hIdxGet t (by omega)
            rw [← h1]
            have hIdxEq : idx t (by omega) = jVal := hIdxConst t (by omega) htT0
            simpa only [hIdxEq, hStEq] using hqEq
          · cases hEqSt
        · intro hInfQ
          obtain ⟨T1, hT1⟩ := infSet_eventually seq
          obtain ⟨t, ht, htq⟩ := hInfQ (max T0 T1)
          have htT0 : T0 ≤ t := Nat.le_trans (Nat.le_max_left _ _) ht
          have htT1 : T1 ≤ t := Nat.le_trans (Nat.le_max_right _ _) ht
          refine ⟨seq t, (infSet_iff seq _).mp (hT1 t htT1), ?_⟩
          have hIdxEq : idx t (by omega) = jVal := hIdxConst t (by omega) htT0
          have hlt : jVal < (getL (seq t)).length := hIdxEq ▸ hIdxLt t (by omega)
          simp only [hlt, ↓reduceDIte, decide_eq_true_eq]
          have h1 := hIdxGet t (by omega)
          simpa only [hIdxEq] using h1.trans htq
      rw [hProjEq]
      exact hAccPos

/-- Main theorem of Appendix A.1: every `FO k` formula with propositions `< numAtoms`
    has an equivalent `ADMA (2^(numAtoms + k))`. -/
theorem fo_to_adma (numAtoms : Nat) :
    ∀ {k : Nat} (f : FO k), FO.PropsBound numAtoms f →
      ∃ M : ADMA (2 ^ (numAtoms + k)),
        ∀ (w : Word) (env : Fin k → Nat),
          M.accepts (markedLetters numAtoms w env) ↔ FO.holds w env f := by
  intro k f
  induction f with
  | @varEq k x y =>
    intro _
    let P (a : Fin (2 ^ (numAtoms + k))) : Bool :=
      bitOf a.val (numAtoms + x.val) && bitOf a.val (numAtoms + y.val)
    refine ⟨eventuallyBitADMA _ P, fun w env => ?_⟩
    rw [eventuallyBitADMA_accepts]
    simp only [P, Bool.and_eq_true, bitOf_markedLetters_var, FO.holds]
    constructor
    · rintro ⟨t, rfl, h⟩; exact h
    · intro hEq; exact ⟨env x, rfl, hEq⟩
  | @varLt k x y =>
    intro _
    let Px (a : Fin (2 ^ (numAtoms + k))) : Bool := bitOf a.val (numAtoms + x.val)
    let Py (a : Fin (2 ^ (numAtoms + k))) : Bool := bitOf a.val (numAtoms + y.val)
    refine ⟨ltBitADMA _ Px Py, fun w env => ?_⟩
    exact ltBitADMA_accepts _ Px Py (markedLetters numAtoms w env) (env x) (env y)
      (fun t => bitOf_markedLetters_var numAtoms w env t x)
      (fun t => bitOf_markedLetters_var numAtoms w env t y)
  | @propAt k p x =>
    intro hp
    let P (a : Fin (2 ^ (numAtoms + k))) : Bool :=
      bitOf a.val (numAtoms + x.val) && bitOf a.val p
    refine ⟨eventuallyBitADMA _ P, fun w env => ?_⟩
    rw [eventuallyBitADMA_accepts]
    simp only [P, Bool.and_eq_true, bitOf_markedLetters_var, bitOf_markedLetters_prop numAtoms w env _ p hp, FO.holds]
    constructor
    · rintro ⟨t, rfl, hw⟩; exact hw
    · intro hw; exact ⟨env x, rfl, hw⟩
  | @not k f ih =>
    intro hb
    obtain ⟨M, hM⟩ := ih hb
    exact ⟨M.neg, fun w env => (M.neg_accepts _).trans (not_congr (hM w env))⟩
  | @and k f g ia ib =>
    intro hb
    obtain ⟨M1, hM1⟩ := ia hb.1
    obtain ⟨M2, hM2⟩ := ib hb.2
    exact ⟨M1.and M2, fun w env => (M1.and_accepts M2 _).trans (and_congr (hM1 w env) (hM2 w env))⟩
  | @ex k f ih =>
    intro hb
    obtain ⟨M, hM⟩ := ih hb
    refine ⟨ADMA.existsBit (numAtoms + k) M, fun w env => ?_⟩
    rw [ADMA.existsBit_accepts]
    simp only [FO.holds]
    apply exists_congr; intro pos
    have hW : (fun t => if t = pos then addBit1 (numAtoms + k) (markedLetters numAtoms w env t)
        else addBit0 (numAtoms + k) (markedLetters numAtoms w env t)) =
        markedLetters numAtoms w (FO.snoc env pos) := by
      funext t; exact (markedLetters_snoc numAtoms w env pos t).symm
    rw [hW]
    exact hM w (FO.snoc env pos)

/-! ### 6. Appendix A.2: LAR — Aperiodic DMA → Aperiodic DPA -/

/-- Aperiodic Deterministic Parity Automaton (min-parity acceptance). -/
structure ADPA (m : Nat) where
  dfa : AperiodicDFA m
  q0 : Fin dfa.numStates
  prio : Fin dfa.numStates → Nat
  prioBound : Nat
  prio_lt : ∀ q, prio q < prioBound

/-- Parity acceptance from any starting state `i`: there is an EVEN priority `c < prioBound`
    occurring infinitely often along `runAt A.dfa i w` such that no smaller priority occurs infinitely often. -/
def ADPA.acceptsFrom {m : Nat} (A : ADPA m) (i : Fin A.dfa.numStates) (w : Nat → Fin m) : Prop :=
  ∃ c : Nat, c < A.prioBound ∧ c % 2 = 0 ∧
    (∀ N, ∃ t, N ≤ t ∧ A.prio (runAt A.dfa i w t) = c) ∧
    (∀ c', c' < c → ∃ N, ∀ t, N ≤ t → A.prio (runAt A.dfa i w t) ≠ c')

def ADPA.accepts {m : Nat} (A : ADPA m) (w : Nat → Fin m) : Prop :=
  A.acceptsFrom A.q0 w

theorem ADPA.acceptsFrom_step {m : Nat} (A : ADPA m) (i : Fin A.dfa.numStates) (w : Nat → Fin m) :
    A.acceptsFrom i w ↔ A.acceptsFrom (A.dfa.step i (w 0)) (fun t => w (t + 1)) := by
  have hShift : ∀ t, runAt A.dfa (A.dfa.step i (w 0)) (fun u => w (u + 1)) t = runAt A.dfa i w (t + 1) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp only [runAt, ih]
  unfold ADPA.acceptsFrom
  apply exists_congr; intro c
  apply and_congr Iff.rfl; apply and_congr Iff.rfl
  constructor
  · rintro ⟨hInf, hSmall⟩
    refine ⟨fun N => ?_, fun c' hc' => ?_⟩
    · obtain ⟨t, ht, hEq⟩ := hInf (N + 1)
      refine ⟨t - 1, by omega, ?_⟩
      rw [hShift (t - 1), show t - 1 + 1 = t by omega]; exact hEq
    · obtain ⟨N, hN⟩ := hSmall c' hc'
      exact ⟨N, fun t ht => by rw [hShift t]; exact hN (t + 1) (by omega)⟩
  · rintro ⟨hInf, hSmall⟩
    refine ⟨fun N => ?_, fun c' hc' => ?_⟩
    · obtain ⟨t, ht, hEq⟩ := hInf N
      exact ⟨t + 1, by omega, by rw [← hShift t]; exact hEq⟩
    · obtain ⟨N, hN⟩ := hSmall c' hc'
      exact ⟨N + 1, fun t ht => by
        rw [show t = (t - 1) + 1 by omega, ← hShift (t - 1)]
        exact hN (t - 1) (by omega)⟩

/-- Move-to-front step on a list. -/
private def mtfOne {α : Type} [DecidableEq α] (q : α) (perm : List α) : List α :=
  q :: perm.filter (fun x => decide (x ≠ q))

private theorem mtfOne_nodup {α : Type} [DecidableEq α] {q : α} {perm : List α} (hNd : perm.Nodup) :
    (mtfOne q perm).Nodup := by
  unfold mtfOne
  rw [List.nodup_cons]
  refine ⟨fun h => ?_, nodup_filter _ hNd⟩
  have := of_decide_eq_true (List.mem_filter.mp h).2
  exact this rfl

private theorem mtfOne_mem {α : Type} [DecidableEq α] {q x : α} {perm : List α} (hq : q ∈ perm) :
    x ∈ mtfOne q perm ↔ x ∈ perm := by
  simp only [mtfOne, List.mem_cons, List.mem_filter, decide_eq_true_eq]
  by_cases hxq : x = q
  · subst hxq; simp [hq]
  · simp [hxq]

private theorem mtfOne_length {α : Type} [DecidableEq α] {q : α} {perm : List α}
    (hNd : perm.Nodup) (hq : q ∈ perm) :
    (mtfOne q perm).length = perm.length := by
  have h1 : (mtfOne q perm).length ≤ perm.length :=
    nodup_length_le_of_subset (mtfOne_nodup hNd) (fun x hx => (mtfOne_mem hq).mp hx)
  have h2 : perm.length ≤ (mtfOne q perm).length :=
    nodup_length_le_of_subset hNd (fun x hx => (mtfOne_mem hq).mpr hx)
  omega

/-- Closed form of iterating `mtfOne` over a sequence `xs`:
    `xs.foldl (fun p q => mtfOne q p) perm = front ++ perm.filter (· ∉ front)` where `front = scan [] xs.reverse`! -/
private theorem mtfSeq_closed {α : Type} [DecidableEq α] (xs perm : List α) :
    let front := scan [] xs.reverse
    xs.foldl (fun p q => mtfOne q p) perm = front ++ perm.filter (fun x => decide (x ∉ front)) := by
  have hScanCons : ∀ (q : α) (rest : List α),
      scan [] (q :: rest) = q :: (scan [] rest).filter (fun x => decide (x ≠ q)) := by
    intro q rest
    have hAux : ∀ (seen : List α) (r : List α), q ∉ seen →
        scan (q :: seen) r = q :: (scan seen r).filter (fun x => decide (x ≠ q)) := by
      intro seen r
      induction r generalizing seen with
      | nil =>
        intro hnq
        simp only [scan]
        congr 1
        symm
        apply List.filter_eq_self.mpr
        intro x hx; exact decide_eq_true (fun hEq => hnq (hEq ▸ hx))
      | cons a t ih =>
        intro hnq
        by_cases haq : a = q
        · subst haq
          simp only [scan, List.mem_cons_self, ↓reduceIte]
          have hna : a ∉ seen := hnq
          simp only [hna, ↓reduceIte]
          -- Need: `scan (a :: seen) t = a :: (scan (seen ++ [a]) t).filter (· ≠ a)`
          have hSame : ∀ (s1 s2 : List α) (r' : List α),
              (∀ x, x ∈ s1 ↔ x ∈ s2) → s1.filter (fun x => decide (x ≠ a)) = s2.filter (fun x => decide (x ≠ a)) →
              (scan s1 r').filter (fun x => decide (x ≠ a)) = (scan s2 r').filter (fun x => decide (x ≠ a)) := by
            intro s1 s2 r'
            induction r' generalizing s1 s2 with
            | nil => intro _ hF; exact hF
            | cons b u ihu =>
              intro hM hF
              simp only [scan, hM b]
              split
              · exact ihu s1 s2 hM hF
              · apply ihu (s1 ++ [b]) (s2 ++ [b])
                · intro x; simp [List.mem_append, hM x]
                · simp only [List.filter_append, hF]
          have hFilter : (scan (a :: seen) t).filter (fun x => decide (x ≠ a)) =
              (scan (seen ++ [a]) t).filter (fun x => decide (x ≠ a)) :=
            hSame (a :: seen) (seen ++ [a]) t
              (fun x => by simp [List.mem_cons, List.mem_append, or_comm])
              (by simp [List.filter_append])
          rw [← hFilter]
          obtain ⟨suf, hSuf⟩ := scan_extends (a :: seen) t
          have hNd := scan_nodup (a :: seen) t
          rw [hSuf]
          simp only [List.cons_append, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
            Bool.false_eq_true, ↓reduceIte]
          congr 1
          symm
          apply List.filter_eq_self.mpr
          intro x hx
          -- Since `a ∉ seen` and `scan (a :: seen) t = a :: seen ++ suf`
          have hSufNe : ∀ y ∈ suf, y ≠ a := by
            -- prove directly from `scan_extends`: every element appended to `seen'` was not in `seen'`!
            have hExt : ∀ (s r' : List α), a ∈ s →
                ∃ suf', scan s r' = s ++ suf' ∧ ∀ y ∈ suf', y ≠ a := by
              intro s r'
              induction r' generalizing s with
              | nil => intro _; exact ⟨[], by simp [scan], fun _ h => by cases h⟩
              | cons b u ihu =>
                intro haIn
                unfold scan
                split
                · exact ihu s haIn
                · rename_i hnb
                  obtain ⟨suf', h1, h2⟩ := ihu (s ++ [b]) (List.mem_append_left _ haIn)
                  refine ⟨b :: suf', by simpa [List.append_assoc] using h1, fun y hy => ?_⟩
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · exact fun hEq => hnb (hEq ▸ haIn)
                  · exact h2 y hy'
            obtain ⟨suf', h1, h2⟩ := hExt (a :: seen) t List.mem_cons_self
            have hEqSuf : suf = suf' := List.append_cancel_left (hSuf.symm.trans h1)
            exact hEqSuf ▸ h2
          rcases List.mem_append.mp hx with hs | hsf
          · exact decide_eq_true (fun hEq => hnq (hEq ▸ hs))
          · exact decide_eq_true (hSufNe x hsf)
        · by_cases has : a ∈ seen
          · simp only [scan, List.mem_cons, haq, has, or_true, ↓reduceIte]
            exact ih seen hnq
          · simp only [scan, List.mem_cons, haq, has, or_self, ↓reduceIte]
            have hComm : (q :: seen) ++ [a] = q :: (seen ++ [a]) := rfl
            rw [hComm]
            exact ih (seen ++ [a]) (fun h => by
              rcases List.mem_append.mp h with hs | ha'
              · exact hnq hs
              · simp only [List.mem_singleton] at ha'; exact haq ha'.symm)
    simpa [scan] using hAux [] rest (by simp)
  -- Now prove `mtfSeq_closed` by induction on `xs` from the right (`List.reverseRecOn`)!
  induction xs using list_snoc_ind with
  | hNil =>
    simp only [List.foldl_nil, List.reverse_nil, scan, List.nil_append, List.not_mem_nil,
      not_false_eq_true, decide_true]
    exact (List.filter_eq_self.mpr fun _ _ => rfl).symm
  | hSnoc ys q ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.reverse_append,
      List.reverse_singleton, List.singleton_append]
    rw [ih, hScanCons q ys.reverse]
    simp only [mtfOne, List.filter_append, List.filter_filter]
    congr 1
    change (scan [] ys.reverse).filter (fun x => decide (x ≠ q)) ++
        perm.filter (fun a => decide (a ≠ q) && decide (a ∉ scan [] ys.reverse)) =
      (scan [] ys.reverse).filter (fun x => decide (x ≠ q)) ++
        perm.filter (fun x => decide (x ∉ q :: (scan [] ys.reverse).filter (fun x => decide (x ≠ q))))
    congr 1
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp only [List.mem_cons, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hne, hNotIn⟩ hOr
      rcases hOr with rfl | ⟨hIn, _⟩
      · exact hne rfl
      · exact hNotIn hIn
    · intro hNot
      refine ⟨fun hEq => hNot (Or.inl hEq),
              fun hIn => hNot (Or.inr ⟨hIn, fun hEq => hNot (Or.inl hEq)⟩)⟩

private theorem mtfSeq_idem {α : Type} [DecidableEq α] (xs perm : List α) :
    xs.foldl (fun p q => mtfOne q p) (xs.foldl (fun p q => mtfOne q p) perm) =
      xs.foldl (fun p q => mtfOne q p) perm := by
  rw [mtfSeq_closed, mtfSeq_closed]
  congr 1
  rw [List.filter_append]
  have h1 : (scan [] xs.reverse).filter (fun x => decide (x ∉ scan [] xs.reverse)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx; simp [hx]
  rw [h1, List.nil_append, List.filter_filter]
  apply List.filter_congr
  intro x _; simp

private def visitSeq {m : Nat} (D : AperiodicDFA m) :
    List (Fin m) → Fin D.numStates → List (Fin D.numStates)
  | [], _ => []
  | a :: r, q => let q' := D.step q a; q' :: visitSeq D r q'

/-- Latest Appearance Record (LAR): converts any `ADMA m` into an equivalent `ADPA m`
    preserving aperiodicity (Appendix A.2). -/
def adma_to_adpa {m : Nat} (M : ADMA m) : ADPA m :=
  let Q := M.dfa.numStates
  let hQ : 0 < Q := M.dfa.numStates_pos
  let Perms := allPerms Q
  let hPerms : 0 < Perms.length := allPerms_pos Q
  let hK2 : 0 < Q * 2 := Nat.mul_pos hQ (by omega)
  let hPK2 : 0 < Perms.length * (Q * 2) := Nat.mul_pos hPerms hK2
  let numSt := Q * (Perms.length * (Q * 2))
  let pack (q : Fin Q) (perm : List (Fin Q)) (hPerm : perm.length = Q ∧ perm.Nodup)
      (k : Fin Q) (eps : Bool) : Fin numSt :=
    finProd q (finProd (listIdxOf Perms perm ((mem_allPerms Q perm).mpr hPerm))
      (finProd k ⟨if eps then 1 else 0, by split <;> omega⟩))
  let getQ (st : Fin numSt) : Fin Q := finFst hPK2 st
  let getPIdx (st : Fin numSt) : Fin Perms.length := finFst hK2 (finSnd hPK2 st)
  let getPerm (st : Fin numSt) : List (Fin Q) := Perms[(getPIdx st).val]
  let getK (st : Fin numSt) : Fin Q := finFst (by omega) (finSnd hK2 (finSnd hPK2 st))
  let getEps (st : Fin numSt) : Bool := (finSnd (by omega) (finSnd hK2 (finSnd hPK2 st))).val == 1
  let stepFrom (q : Fin Q) (perm : List (Fin Q)) (hPerm : perm.length = Q ∧ perm.Nodup) (a : Fin m) : Fin numSt :=
    let q' := M.dfa.step q a
    have hqMem : q' ∈ perm := mem_of_nodup_length_eq hPerm.1 hPerm.2 q'
    let kRaw := listIdxOf perm q' hqMem
    let k : Fin Q := ⟨kRaw.val, by have := kRaw.isLt; omega⟩
    let B := perm.take (k.val + 1)
    let eps := M.accept (fun x => decide (x ∈ B))
    let perm' := mtfOne q' perm
    have hPerm' : perm'.length = Q ∧ perm'.Nodup :=
      ⟨(mtfOne_length hPerm.2 hqMem).trans hPerm.1, mtfOne_nodup hPerm.2⟩
    pack q' perm' hPerm' k eps
  let stepFn (st : Fin numSt) (a : Fin m) : Fin numSt :=
    stepFrom (getQ st) (getPerm st) ((mem_allPerms Q _).mp (List.getElem_mem (getPIdx st).isLt)) a
  { dfa :=
      { numStates := numSt
        numStates_pos := Nat.mul_pos hQ hPK2
        step := stepFn
        aperiodic := by
          obtain ⟨N, hApM⟩ := M.dfa.aperiodic
          have hStepQ : ∀ st a, getQ (stepFn st a) = M.dfa.step (getQ st) a := fun st a => by
            simp only [stepFn, stepFrom, pack, getQ, finFst_finProd]
          have hStepPerm : ∀ st a, getPerm (stepFn st a) = mtfOne (M.dfa.step (getQ st) a) (getPerm st) := fun st a => by
            simp only [stepFn, stepFrom, pack, getPerm, getPIdx, finSnd_finProd, finFst_finProd, listIdxOf_getElem]
          have hFoldQ : ∀ (u : List (Fin m)) (st : Fin numSt),
              getQ (u.foldl stepFn st) = u.foldl M.dfa.step (getQ st) := by
            intro u; induction u with
            | nil => intro _; rfl
            | cons a r ih => intro st; simp only [List.foldl_cons, ih, hStepQ]
          have hFoldPerm : ∀ (u : List (Fin m)) (st : Fin numSt),
              getPerm (u.foldl stepFn st) = (visitSeq M.dfa u (getQ st)).foldl (fun p q => mtfOne q p) (getPerm st) := by
            intro u; induction u with
            | nil => intro _; rfl
            | cons a r ih =>
              intro st
              simp only [List.foldl_cons, visitSeq, ih, hStepPerm, hStepQ]
          have hFoldEq : ∀ (u : List (Fin m)), u ≠ [] → ∀ (st1 st2 : Fin numSt),
              getQ st1 = getQ st2 → getPerm st1 = getPerm st2 →
              u.foldl stepFn st1 = u.foldl stepFn st2 := by
            intro u hu
            cases u with
            | nil => exact (hu rfl).elim
            | cons a r =>
              intro st1 st2 hQEq hPEq
              have hStepFromEq : ∀ (q1 q2 : Fin Q) (p1 p2 : List (Fin Q)) h1 h2,
                  q1 = q2 → p1 = p2 → stepFrom q1 p1 h1 a = stepFrom q2 p2 h2 a := by
                rintro q1 _ p1 _ h1 h2 rfl rfl; rfl
              have h1 : stepFn st1 a = stepFn st2 a :=
                hStepFromEq _ _ _ _
                  ((mem_allPerms Q _).mp (List.getElem_mem (getPIdx st1).isLt))
                  ((mem_allPerms Q _).mp (List.getElem_mem (getPIdx st2).isLt))
                  hQEq hPEq
              simp only [List.foldl_cons, h1]
          refine ⟨N + 3, fun u hu st => ?_⟩
          let runU (x : Fin numSt) := u.foldl stepFn x
          have hIterQ : ∀ k, getQ (iter runU k st) = iter (fun q => u.foldl M.dfa.step q) k (getQ st) := by
            intro k; induction k with
            | zero => rfl
            | succ k ih => change getQ (u.foldl stepFn (iter runU k st)) = _; rw [hFoldQ, ih]; rfl
          have hQGe : ∀ k, N + 1 ≤ k →
              getQ (iter runU (k + 1) st) = getQ (iter runU k st) := by
            intro k hk
            rw [hIterQ (k + 1), hIterQ k]
            induction k with
            | zero => omega
            | succ k ih =>
              by_cases hEq : k = N
              · subst hEq; exact hApM u hu (getQ st)
              · change u.foldl M.dfa.step (iter (fun q => u.foldl M.dfa.step q) (k + 1) (getQ st)) =
                  u.foldl M.dfa.step (iter (fun q => u.foldl M.dfa.step q) k (getQ st))
                rw [ih (by omega)]
          let qStar := getQ (iter runU (N + 1) st)
          have hQConst : ∀ k, N + 1 ≤ k → getQ (iter runU k st) = qStar := by
            intro k hk
            induction k with
            | zero => omega
            | succ k ih =>
              by_cases hEq : k = N
              · subst hEq; rfl
              · rw [hQGe k (by omega), ih (by omega)]
          let xs := visitSeq M.dfa u qStar
          have hP1 : getPerm (iter runU (N + 2) st) = xs.foldl (fun p q => mtfOne q p) (getPerm (iter runU (N + 1) st)) := by
            change getPerm (u.foldl stepFn (iter runU (N + 1) st)) = _
            rw [hFoldPerm, hQConst (N + 1) (Nat.le_refl _)]
          have hP2 : getPerm (iter runU (N + 3) st) = getPerm (iter runU (N + 2) st) := by
            change getPerm (u.foldl stepFn (iter runU (N + 2) st)) = _
            rw [hFoldPerm, hQConst (N + 2) (by omega), hP1, mtfSeq_idem]
          have hSt43 : iter runU (N + 4) st = iter runU (N + 3) st := by
            change u.foldl stepFn (iter runU (N + 3) st) = u.foldl stepFn (iter runU (N + 2) st)
            exact hFoldEq u hu _ _ (by rw [hQConst (N + 3) (by omega), hQConst (N + 2) (by omega)]) hP2
          change runU (iter runU (N + 4) st) = runU (iter runU (N + 3) st)
          rw [hSt43] }
    q0 := pack M.q0 (List.finRange Q) ⟨List.length_finRange, List.nodup_finRange Q⟩ ⟨0, hQ⟩ false
    prio := fun st => 2 * (Q - 1 - (getK st).val) + (if getEps st then 0 else 1)
    prioBound := 2 * Q
    prio_lt := fun st => by
      have hk := (getK st).isLt
      split <;> omega }

/-- Correctness of LAR (`adma_to_adpa`): parity acceptance equals Muller acceptance (Appendix A.2). -/
theorem adma_to_adpa_accepts {m : Nat} (M : ADMA m) (w : Nat → Fin m) :
    (adma_to_adpa M).accepts w ↔ M.accepts w := by
  classical
  let Q := M.dfa.numStates
  let hQ : 0 < Q := M.dfa.numStates_pos
  let Perms := allPerms Q
  let hPerms : 0 < Perms.length := allPerms_pos Q
  let hK2 : 0 < Q * 2 := Nat.mul_pos hQ (by omega)
  let hPK2 : 0 < Perms.length * (Q * 2) := Nat.mul_pos hPerms hK2
  let numSt := Q * (Perms.length * (Q * 2))
  let getQ (st : Fin numSt) : Fin Q := finFst hPK2 st
  let getPIdx (st : Fin numSt) : Fin Perms.length := finFst hK2 (finSnd hPK2 st)
  let getPerm (st : Fin numSt) : List (Fin Q) := Perms[(getPIdx st).val]
  let getK (st : Fin numSt) : Fin Q := finFst (by omega) (finSnd hK2 (finSnd hPK2 st))
  let getEps (st : Fin numSt) : Bool := (finSnd (by omega) (finSnd hK2 (finSnd hPK2 st))).val == 1
  let A := adma_to_adpa M
  let seq (t : Nat) : Fin numSt := runAt A.dfa A.q0 w t
  let qSeq (t : Nat) : Fin Q := runAt M.dfa M.q0 w t
  -- Generic one-step projections on `A.dfa.step st a` (avoids unfolding `seq` in `whnf`!)
  have hStepQ : ∀ st a, getQ (A.dfa.step st a) = M.dfa.step (getQ st) a := fun st a => by
    dsimp only [A, adma_to_adpa, getQ]
    exact finFst_finProd _ _ _
  have hStepPerm : ∀ st a, getPerm (A.dfa.step st a) = mtfOne (M.dfa.step (getQ st) a) (getPerm st) := fun st a => by
    have hPermSt : (getPerm st).length = Q ∧ (getPerm st).Nodup :=
      (mem_allPerms Q _).mp (List.getElem_mem (getPIdx st).isLt)
    have hqMem := mem_of_nodup_length_eq hPermSt.1 hPermSt.2 (M.dfa.step (getQ st) a)
    have hPerm' : (mtfOne (M.dfa.step (getQ st) a) (getPerm st)).length = Q ∧
        (mtfOne (M.dfa.step (getQ st) a) (getPerm st)).Nodup :=
      ⟨(mtfOne_length hPermSt.2 hqMem).trans hPermSt.1, mtfOne_nodup hPermSt.2⟩
    have hIdx : getPIdx (A.dfa.step st a) =
        listIdxOf Perms (mtfOne (M.dfa.step (getQ st) a) (getPerm st)) ((mem_allPerms Q _).mpr hPerm') := by
      dsimp only [A, adma_to_adpa, getPIdx, getQ, getPerm, Perms, Q]
      rw [finSnd_finProd, finFst_finProd]
    exact (congrArg (fun i : Fin Perms.length => Perms[i.val]) hIdx).trans (listIdxOf_getElem _ _ _)
  have hStepK : ∀ st a, (getPerm st)[(getK (A.dfa.step st a)).val]'(by
      rw [((mem_allPerms Q _).mp (List.getElem_mem (getPIdx st).isLt)).1]
      exact (getK (A.dfa.step st a)).isLt) = M.dfa.step (getQ st) a := fun st a => by
    have hPermSt : (getPerm st).length = Q ∧ (getPerm st).Nodup :=
      (mem_allPerms Q _).mp (List.getElem_mem (getPIdx st).isLt)
    have hqMem := mem_of_nodup_length_eq hPermSt.1 hPermSt.2 (M.dfa.step (getQ st) a)
    have hKVal : (getK (A.dfa.step st a)).val = (listIdxOf (getPerm st) (M.dfa.step (getQ st) a) hqMem).val := by
      dsimp only [A, adma_to_adpa, getK, getQ, getPerm, getPIdx, Perms, Q]
      rw [finSnd_finProd, finSnd_finProd, finFst_finProd]
    simp only [hKVal]
    exact listIdxOf_getElem _ _ _
  have hStepEps : ∀ st a, getEps (A.dfa.step st a) =
      M.accept (fun x => decide (x ∈ (getPerm st).take ((getK (A.dfa.step st a)).val + 1))) := fun st a => by
    have hPermSt : (getPerm st).length = Q ∧ (getPerm st).Nodup :=
      (mem_allPerms Q _).mp (List.getElem_mem (getPIdx st).isLt)
    have hqMem := mem_of_nodup_length_eq hPermSt.1 hPermSt.2 (M.dfa.step (getQ st) a)
    have hKVal : (getK (A.dfa.step st a)).val = (listIdxOf (getPerm st) (M.dfa.step (getQ st) a) hqMem).val := by
      dsimp only [A, adma_to_adpa, getK, getQ, getPerm, getPIdx, Perms, Q]
      rw [finSnd_finProd, finSnd_finProd, finFst_finProd]
    have hEpsVal : getEps (A.dfa.step st a) =
        M.accept (fun x => decide (x ∈ (getPerm st).take ((listIdxOf (getPerm st) (M.dfa.step (getQ st) a) hqMem).val + 1))) := by
      dsimp only [A, adma_to_adpa, getEps, getQ, getPerm, getPIdx, Perms, Q]
      rw [finSnd_finProd, finSnd_finProd, finSnd_finProd]
      cases M.accept (fun x => decide (x ∈ (getPerm st).take ((listIdxOf (getPerm st) (M.dfa.step (getQ st) a) hqMem).val + 1))) <;> rfl
    rw [hEpsVal, hKVal]
  have hQMatch : ∀ t, getQ (seq t) = qSeq t := by
    intro t; induction t with
    | zero =>
      dsimp only [seq, qSeq, runAt, A, adma_to_adpa, getQ]
      exact finFst_finProd _ _ _
    | succ t ih =>
      change getQ (A.dfa.step (seq t) (w t)) = M.dfa.step (qSeq t) (w t)
      rw [hStepQ, ih]
  have hPermProp : ∀ t, (getPerm (seq t)).length = Q ∧ (getPerm (seq t)).Nodup := fun t =>
    (mem_allPerms Q _).mp (List.getElem_mem (getPIdx (seq t)).isLt)
  have hPermStep : ∀ t, getPerm (seq (t + 1)) = mtfOne (qSeq (t + 1)) (getPerm (seq t)) := fun t => by
    change getPerm (A.dfa.step (seq t) (w t)) = mtfOne (M.dfa.step (qSeq t) (w t)) (getPerm (seq t))
    rw [hStepPerm, hQMatch t]
  have hKStep : ∀ t, (getPerm (seq t))[(getK (seq (t + 1))).val]'(by rw [(hPermProp t).1]; exact (getK (seq (t + 1))).isLt) = qSeq (t + 1) := fun t =>
    (hStepK (seq t) (w t)).trans (by rw [hQMatch t]; rfl)
  have hEpsStep : ∀ t, getEps (seq (t + 1)) =
      M.accept (fun x => decide (x ∈ (getPerm (seq t)).take ((getK (seq (t + 1))).val + 1))) := fun t => by
    exact hStepEps (seq t) (w t)
  -- Let `I := infSet qSeq` and `IList := (List.finRange Q).filter I` (size `r ≥ 1`)!
  let I := infSet qSeq
  let IList := (List.finRange Q).filter I
  have hINd : IList.Nodup := nodup_filter I (List.nodup_finRange Q)
  have hIPos : 0 < IList.length := by
    obtain ⟨q0, hq0⟩ := infSet_nonempty qSeq
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange q0, hq0⟩)
  have hILeQ : IList.length ≤ Q := by
    have := List.length_filter_le I (List.finRange Q)
    simpa [List.length_finRange] using this
  -- Choose `T1` after which ONLY states in `I` appear in `qSeq`, and `T2 ≥ T1` after which EVERY state in `I`
  -- has appeared at least once since `T1`!
  obtain ⟨T1, hT1⟩ := infSet_eventually qSeq
  have hAllSeen : ∃ T2, T1 ≤ T2 ∧ ∀ q : Fin Q, I q = true → ∃ t, T1 < t ∧ t ≤ T2 ∧ qSeq t = q := by
    have hOne : ∀ q : Fin Q, ∃ B, I q = true → ∃ t, T1 < t ∧ t ≤ B ∧ qSeq t = q := by
      intro q
      by_cases hq : I q = true
      · obtain ⟨t, ht, hEq⟩ := (infSet_iff qSeq q).mp hq (T1 + 1)
        exact ⟨t, fun _ => ⟨t, by omega, Nat.le_refl _, hEq⟩⟩
      · exact ⟨T1, fun h => (hq h).elim⟩
    refine ⟨maxOver T1 (fun q => Classical.choose (hOne q)) (List.finRange Q),
      base_le_maxOver T1 _ _, fun q hq => ?_⟩
    obtain ⟨t, ht1, ht2, hEq⟩ := Classical.choose_spec (hOne q) hq
    exact ⟨t, ht1, Nat.le_trans ht2 (le_maxOver T1 (fun q => Classical.choose (hOne q)) (List.finRange Q) q (List.mem_finRange q)), hEq⟩
  obtain ⟨T2, hT1LeT2, hSeen⟩ := hAllSeen
  -- Key LAR invariant: for EVERY `t ≥ T2`, the first `r = IList.length` elements of `getPerm (seq t)` are EXACTLY `I`!
  let r := IList.length
  have hPrefixI : ∀ t, T2 ≤ t → ∀ x : Fin Q, x ∈ (getPerm (seq t)).take r ↔ I x = true := by
    -- Express `getPerm (seq t)` via `mtfSeq_closed` from `T1` to `t`!
    intro t ht
    let visits := (List.range (t - T1)).map (fun d => qSeq (T1 + 1 + d))
    have hPermFromT1 : ∀ d, getPerm (seq (T1 + d)) =
        ((List.range d).map (fun i => qSeq (T1 + 1 + i))).foldl (fun p q => mtfOne q p) (getPerm (seq T1)) := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [Nat.add_succ, hPermStep (T1 + d), ih, List.range_succ, List.map_append, List.map_singleton,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        congr 1; congr 1; omega
    have hFrontMem : ∀ x, x ∈ scan [] visits.reverse ↔ I x = true := by
      intro x
      rw [mem_scan_iff]
      simp only [List.not_mem_nil, false_or, List.mem_reverse, visits, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨d, _, rfl⟩
        exact hT1 (T1 + 1 + d) (by omega)
      · intro hIx
        obtain ⟨u, hu1, hu2, hEq⟩ := hSeen x hIx
        exact ⟨u - (T1 + 1), by omega, by rw [show T1 + 1 + (u - (T1 + 1)) = u by omega]; exact hEq⟩
    have hFrontNd : (scan [] visits.reverse).Nodup := scan_nodup [] _ List.nodup_nil
    have hFrontLen : (scan [] visits.reverse).length = r := by
      have h1 : (scan [] visits.reverse).length ≤ r :=
        nodup_length_le_of_subset hFrontNd (fun x hx => List.mem_filter.mpr ⟨List.mem_finRange x, (hFrontMem x).mp hx⟩)
      have h2 : r ≤ (scan [] visits.reverse).length :=
        nodup_length_le_of_subset hINd (fun x hx => (hFrontMem x).mpr (List.mem_filter.mp hx).2)
      omega
    have hEqPerm := hPermFromT1 (t - T1)
    rw [show T1 + (t - T1) = t by omega] at hEqPerm
    rw [hEqPerm, mtfSeq_closed]
    have hTake : ((scan [] visits.reverse) ++ (getPerm (seq T1)).filter (fun x => decide (x ∉ scan [] visits.reverse))).take r =
        scan [] visits.reverse := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rw [hTake]
    exact hFrontMem
  -- Consequence 1: for all `t ≥ T2`, `(getK (seq (t + 1))).val < r` (so priority `≥ 2 * (Q - r)`)!
  have hKBound : ∀ t, T2 ≤ t → (getK (seq (t + 1))).val < r := by
    intro t ht
    have hInI : I (qSeq (t + 1)) = true := hT1 (t + 1) (by omega)
    have hInTake : qSeq (t + 1) ∈ (getPerm (seq t)).take r := (hPrefixI t ht _).mpr hInI
    obtain ⟨idx, hIdxLt, hIdxGet⟩ := List.getElem_of_mem hInTake
    have hIdxLtPerm : idx < (getPerm (seq t)).length := by
      rw [List.length_take] at hIdxLt; omega
    have hGet1 : (getPerm (seq t))[idx]'hIdxLtPerm = qSeq (t + 1) := by
      simpa only [List.getElem_take] using hIdxGet
    have hGet2 := hKStep t
    have hEq : idx = (getK (seq (t + 1))).val := by
      have hNd := (hPermProp t).2
      have h1 := listIdxOf_eq_of_getElem hNd hIdxLtPerm (hGet1 ▸ List.getElem_mem hIdxLtPerm) hGet1
      have h2 := listIdxOf_eq_of_getElem hNd (by rw [(hPermProp t).1]; exact (getK (seq (t + 1))).isLt) (hGet1 ▸ List.getElem_mem hIdxLtPerm) hGet2
      exact h1.symm.trans h2
    rw [List.length_take] at hIdxLt
    omega
  -- Consequence 2: `(getK (seq (t + 1))).val = r - 1` happens INFINITELY OFTEN!
  -- Proof: for any `N ≥ T2`, let `x* := (getPerm (seq N))[r - 1]`. Since `x* ∈ I`, `x*` appears at some least `t > N`;
  -- until `t`, `x*` is never moved to front and only elements in `I` (all `< r`) are moved to front,
  -- so `x*` stays at index `r - 1` until `t`, giving `(getK (seq t)).val = r - 1`!
  have hKHitInf : ∀ N, ∃ t, N ≤ t ∧ (getK (seq (t + 1))).val = r - 1 ∧
      getEps (seq (t + 1)) = M.accept I := by
    intro N
    let N0 := max N T2
    have hRLtQ : r - 1 < (getPerm (seq N0)).length := by rw [(hPermProp N0).1]; omega
    let xStar := (getPerm (seq N0))[r - 1]'hRLtQ
    have hxStarI : I xStar = true := by
      apply (hPrefixI N0 (Nat.le_max_right _ _) xStar).mp
      have h1 : xStar = ((getPerm (seq N0)).take r)[r - 1]'(by rw [List.length_take, (hPermProp N0).1]; omega) := by
        rw [List.getElem_take]
      rw [h1]; exact List.getElem_mem _
    -- Find the LEAST `d ≥ 0` such that `qSeq (N0 + 1 + d) = xStar`!
    obtain ⟨tHit, htHit, hHitEq⟩ := (infSet_iff qSeq xStar).mp hxStarI (N0 + 1)
    have hExD : ∃ d, qSeq (N0 + 1 + d) = xStar ∧ ∀ d', d' < d → qSeq (N0 + 1 + d') ≠ xStar := by
      have h0 : qSeq (N0 + 1 + (tHit - (N0 + 1))) = xStar := by
        rw [show N0 + 1 + (tHit - (N0 + 1)) = tHit by omega]; exact hHitEq
      generalize tHit - (N0 + 1) = d0 at h0
      induction d0 using Nat.strongRecOn with
      | ind d ih =>
        by_cases hSm : ∃ d', d' < d ∧ qSeq (N0 + 1 + d') = xStar
        · obtain ⟨d', hd', hEq'⟩ := hSm; exact ih d' hd' hEq'
        · exact ⟨d, h0, fun d' hd' hEq' => hSm ⟨d', hd', hEq'⟩⟩
    obtain ⟨d, hdEq, hdMin⟩ := hExD
    -- Prove by induction on `i ≤ d` that `(getPerm (seq (N0 + i)))[r - 1] = xStar`!
    have hStayLast : ∀ i, i ≤ d →
        (getPerm (seq (N0 + i)))[r - 1]'(by rw [(hPermProp (N0 + i)).1]; omega) = xStar := by
      intro i
      induction i with
      | zero => intro _; exact rfl
      | succ i ih =>
        intro hle
        have hPrev := ih (by omega)
        have hNe : qSeq (N0 + 1 + i) ≠ xStar := hdMin i (by omega)
        have hKPrev : (getK (seq (N0 + i + 1))).val < r := hKBound (N0 + i) (by omega)
        -- `qSeq (N0 + i + 1) = (getPerm (seq (N0 + i)))[k]` with `k < r`, and `≠ xStar` (at `r - 1`), so `k < r - 1`!
        have hKStep' := hKStep (N0 + i)
        have hkLtR1 : (getK (seq (N0 + i + 1))).val < r - 1 := by
          by_cases hEqK : (getK (seq (N0 + i + 1))).val = r - 1
          · exfalso; apply hNe
            rw [show N0 + 1 + i = N0 + i + 1 by omega, ← hKStep']
            simpa only [hEqK] using hPrev
          · omega
        -- Moving an element `y` at index `k < r - 1` to the front leaves index `r - 1` UNCHANGED!
        have hMtfStay : ∀ (L : List (Fin Q)) (y : Fin Q) (k0 : Nat)
            (hNd : L.Nodup) (hk0 : k0 < r - 1) (hrL : r - 1 < L.length) (hy : L[k0]'(by omega) = y),
            (mtfOne y L)[r - 1]'(by rw [mtfOne_length hNd (hy ▸ List.getElem_mem (by omega))]; omega) = L[r - 1]'hrL := by
          intro L y k0 hNd hk0 hrL hy
          -- Split `L = L.take (r - 1) ++ [L[r - 1]] ++ L.drop r`!
          have hSplit : L = L.take (r - 1) ++ (L[r - 1] :: L.drop r) := by
            have h1 := (List.take_append_drop (r - 1) L).symm
            have hDrop := List.drop_eq_getElem_cons hrL
            rw [show (r - 1) + 1 = r by omega] at hDrop
            rw [← hDrop]; exact h1
          have hyInTake : y ∈ L.take (r - 1) := by
            have hGetT : (L.take (r - 1))[k0]'(by rw [List.length_take]; omega) = y := by
              rw [List.getElem_take, hy]
            rw [← hGetT]; exact List.getElem_mem _
          have hNdTake : (L.take (r - 1)).Nodup := by
            have hNd' : (L.take (r - 1) ++ (L[r - 1] :: L.drop r)).Nodup := hSplit ▸ hNd
            exact (List.nodup_append.mp hNd').1
          have hFiltLen : ((L.take (r - 1)).filter (fun z => decide (z ≠ y))).length = r - 2 := by
            have hTakeLen : (L.take (r - 1)).length = r - 1 := by rw [List.length_take]; omega
            have hFiltLt := filter_ne_length_lt hyInTake
            have hAddBack : ∀ (xs : List (Fin Q)), xs.Nodup → y ∈ xs →
                (xs.filter (fun z => decide (z ≠ y))).length + 1 = xs.length := by
              intro xs
              induction xs with
              | nil => intro _ h; cases h
              | cons a t iht =>
                intro hN hM
                rw [List.nodup_cons] at hN
                simp only [List.filter_cons, List.length_cons]
                by_cases hay : a = y
                · subst hay
                  have hF : decide (a ≠ a) = false := decide_eq_false (fun h => h rfl)
                  rw [hF]; simp only [Bool.false_eq_true, ↓reduceIte]
                  have hAll : t.filter (fun z => decide (z ≠ a)) = t :=
                    List.filter_eq_self.mpr (fun z hz => decide_eq_true (fun hEq => hN.1 (hEq ▸ hz)))
                  rw [hAll]
                · have hT : decide (a ≠ y) = true := decide_eq_true hay
                  rw [hT]; simp only [↓reduceIte, List.length_cons]
                  rcases List.mem_cons.mp hM with rfl | ht
                  · exact (hay rfl).elim
                  · have := iht hN.2 ht; omega
            have := hAddBack (L.take (r - 1)) hNdTake hyInTake
            omega
          have hNeLast : L[r - 1] ≠ y := by
            intro hEq
            have hNd' : (L.take (r - 1) ++ (L[r - 1] :: L.drop r)).Nodup := hSplit ▸ hNd
            have hDisj := (List.nodup_append.mp hNd').2.2
            exact hDisj y hyInTake (L[r - 1]) List.mem_cons_self hEq.symm
          have hMtfEq : mtfOne y L = (y :: (L.take (r - 1)).filter (fun z => decide (z ≠ y))) ++
              (L[r - 1] :: (L.drop r).filter (fun z => decide (z ≠ y))) := by
            unfold mtfOne
            conv => lhs; rw [hSplit]
            simp only [List.filter_append, List.filter_cons, decide_eq_true hNeLast, ↓reduceIte, List.cons_append]
          have hPrefLen : (y :: (L.take (r - 1)).filter (fun z => decide (z ≠ y))).length = r - 1 := by
            simp only [List.length_cons, hFiltLen]; omega
          simp only [hMtfEq]
          rw [List.getElem_append_right (by omega)]
          simp only [hPrefLen, Nat.sub_self, List.getElem_cons_zero]
        have hStepEq : getPerm (seq (N0 + (i + 1))) = mtfOne (qSeq (N0 + i + 1)) (getPerm (seq (N0 + i))) := by
          rw [← Nat.add_assoc]; exact hPermStep (N0 + i)
        have hRes := hMtfStay (getPerm (seq (N0 + i))) (qSeq (N0 + i + 1)) (getK (seq (N0 + i + 1))).val
          (hPermProp (N0 + i)).2 hkLtR1 (by rw [(hPermProp (N0 + i)).1]; omega) hKStep'
        rw [hPrev] at hRes
        simpa only [hStepEq] using hRes
    -- At `t := N0 + d`, `qSeq (t + 1) = xStar = (getPerm (seq t))[r - 1]`!
    have hKD_eq : (getK (seq (N0 + d + 1))).val = r - 1 := by
      have hAtD := hStayLast d (Nat.le_refl d)
      have hKD := hKStep (N0 + d)
      have hEqQ : qSeq (N0 + d + 1) = xStar := by rw [show N0 + d + 1 = N0 + 1 + d by omega]; exact hdEq
      rw [hEqQ] at hKD
      have hNd := (hPermProp (N0 + d)).2
      have h1 := listIdxOf_eq_of_getElem hNd (by rw [(hPermProp (N0 + d)).1]; exact (getK (seq (N0 + d + 1))).isLt) (hAtD ▸ List.getElem_mem _) hKD
      have h2 := listIdxOf_eq_of_getElem hNd (by rw [(hPermProp (N0 + d)).1]; omega) (hAtD ▸ List.getElem_mem _) hAtD
      exact h1.symm.trans h2
    refine ⟨N0 + d, by omega, hKD_eq, ?_⟩
    rw [hEpsStep (N0 + d)]
    congr 1; funext x
    rw [hKD_eq, show r - 1 + 1 = r by omega]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact hPrefixI (N0 + d) (by omega) x
  -- Now compare `A.accepts w` with `M.accept I = true`!
  -- Every `t ≥ T2 + 1` has `k < r`, so `A.prio (seq t) ≥ 2 * (Q - r)`;
  -- and whenever `k = r - 1` (for `t ≥ T2 + 1`), `getEps (seq t) = M.accept I`, so `A.prio (seq t) = 2 * (Q - r) + (if M.accept I then 0 else 1)`!
  have hPrioGe : ∀ t, T2 + 1 ≤ t → 2 * (Q - r) + (if M.accept I then 0 else 1) ≤ A.prio (seq t) := by
    intro t ht
    have hK := hKBound (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega] at hK
    change 2 * (Q - r) + (if M.accept I then 0 else 1) ≤ 2 * (Q - 1 - (getK (seq t)).val) + (if getEps (seq t) then 0 else 1)
    by_cases hEqK : (getK (seq t)).val = r - 1
    · have hEps : getEps (seq t) = M.accept I := by
        rw [show t = (t - 1) + 1 by omega, hEpsStep (t - 1)]
        congr 1; funext x
        rw [show t - 1 + 1 = t by omega, hEqK, show r - 1 + 1 = r by omega]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        exact hPrefixI (t - 1) (by omega) x
      rw [hEqK, hEps]
      omega
    · split <;> split <;> omega
  -- Main equivalence!
  have hPB : A.prioBound = 2 * Q := rfl
  change A.acceptsFrom A.q0 w ↔ M.accept I = true
  unfold ADPA.acceptsFrom
  cases hAcc : M.accept I
  · -- `M.accept I = false`: minimum infinitely-often priority is `2 * (Q - r) + 1` (ODD)!
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨c, _, hcEven, hInfC, hNoSmall⟩
    have hGe : 2 * (Q - r) + 1 ≤ c := by
      obtain ⟨t, ht, hEq⟩ := hInfC (T2 + 1)
      change A.prio (seq t) = c at hEq
      have h1 := hPrioGe t ht
      simp only [hAcc, Bool.false_eq_true, ↓reduceIte] at h1
      omega
    have hGt : 2 * (Q - r) + 1 < c := by omega
    obtain ⟨N, hN⟩ := hNoSmall (2 * (Q - r) + 1) hGt
    obtain ⟨t, ht, hK, hEps⟩ := hKHitInf N
    apply hN (t + 1) (by omega)
    change 2 * (Q - 1 - (getK (seq (t + 1))).val) + (if getEps (seq (t + 1)) then 0 else 1) = 2 * (Q - r) + 1
    rw [hK, hEps, hAcc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · -- `M.accept I = true`: minimum infinitely-often priority is `2 * (Q - r)` (EVEN)!
    simp only [iff_true]
    refine ⟨2 * (Q - r), by rw [hPB]; omega, by omega, ?_, ?_⟩
    · intro N
      obtain ⟨t, ht, hK, hEps⟩ := hKHitInf N
      refine ⟨t + 1, by omega, ?_⟩
      change 2 * (Q - 1 - (getK (seq (t + 1))).val) + (if getEps (seq (t + 1)) then 0 else 1) = 2 * (Q - r)
      rw [hK, hEps, hAcc]
      simp only [↓reduceIte]
      omega
    · intro c' hc'
      refine ⟨T2 + 1, fun t ht hEq => ?_⟩
      change A.prio (seq t) = c' at hEq
      have h1 := hPrioGe t ht
      simp only [hAcc, ↓reduceIte] at h1
      omega

/-- Combined Appendix A.1–A.2 theorem: every `PastMonitor.Future` formula with atoms `< numAtoms`
    has an equivalent `ADPA (2^numAtoms)` (recognizing truth at position `0`). -/
theorem future_to_adpa {n : Nat} (numAtoms : Nat) {f : Formula n} (hf : PastMonitor.Future f)
    (hb : ∀ p ∈ LinearWords.atoms f, p < numAtoms) :
    ∃ A : ADPA (2 ^ numAtoms), ∀ w : Word,
      A.accepts (wordLetter numAtoms w) ↔ LinearWords.holds w f 0 := by
  let fo0 := FO.closeAtZero (FO.futureToFO f)
  have hB0 : FO.PropsBound numAtoms fo0 := FO.closeAtZero_propsBound (FO.futureToFO_propsBound hf hb)
  obtain ⟨M, hM⟩ := fo_to_adma numAtoms fo0 hB0
  refine ⟨adma_to_adpa M, fun w => ?_⟩
  rw [adma_to_adpa_accepts, FO.futureToFO_correct w hf 0, ← FO.closeAtZero_correct w (FO.futureToFO f) Fin.elim0]
  have hWordEq : markedLetters numAtoms w Fin.elim0 = wordLetter numAtoms w := by
    funext t
    apply Fin.ext
    unfold markedLetters
    have hSub : ∀ m, m ≤ numAtoms →
        wordLetter m (markedWord numAtoms w Fin.elim0) t = wordLetter m w t := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        apply Fin.ext
        unfold wordLetter; dsimp only
        rw [congrArg Fin.val (ih (by omega))]
        have hBit : markedWord numAtoms w Fin.elim0 t m ↔ w t m := by
          simp [markedWord, show m < numAtoms by omega]
        by_cases hw : w t m
        · simp [hw, hBit.mpr hw]
        · simp [hw, show ¬ markedWord numAtoms w Fin.elim0 t m from fun h => hw (hBit.mp h)]
    simpa only [Nat.add_zero] using congrArg Fin.val (hSub numAtoms (Nat.le_refl _))
  rw [← hWordEq]
  exact hM w Fin.elim0

end ATLstarPast.AperiodicDMA
